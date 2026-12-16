use std::{collections::BTreeMap, path::Path};

use serde::Deserialize;

use crate::{
    ErrorCode, Result, VerificationError,
    oracle_pins::{COMPILER_COMMIT, verify_oracle_pins},
    schema::{
        LOCKFILE_PATH, SourcePin, TYPESCRIPT_NPM_INTEGRITY, TYPESCRIPT_NPM_SOURCE,
        TYPESCRIPT_RELEASE, TYPESCRIPT_VERSION, load_sources, parse_json, read_bytes,
        required_source,
    },
};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AuthorityReport {
    pub release: String,
    pub checks: usize,
}

#[derive(Debug, Deserialize)]
struct PackageLock {
    packages: BTreeMap<String, LockedPackage>,
}

#[derive(Debug, Deserialize)]
struct LockedPackage {
    #[serde(default)]
    version: Option<String>,
    #[serde(default)]
    integrity: Option<String>,
    #[serde(default)]
    resolved: Option<String>,
}

pub fn verify_authority(root: &Path, release: &str) -> Result<AuthorityReport> {
    if release != TYPESCRIPT_RELEASE {
        return Err(VerificationError::new(
            ErrorCode::Schema,
            format!("unsupported authority release `{release}`"),
        ));
    }

    let (sources, _) = load_sources(root)?;
    let primary = required_source(&sources, TYPESCRIPT_NPM_SOURCE)?;
    let lock = load_lockfile(root)?;
    let typescript = lock
        .packages
        .get("node_modules/typescript")
        .ok_or_else(|| {
            VerificationError::new(
                ErrorCode::Schema,
                format!("{LOCKFILE_PATH}: missing `node_modules/typescript`"),
            )
        })?;

    let package_checks = check_primary_pin(primary)? + check_lockfile(primary, typescript)?;
    verify_oracle_pins(root)?;

    Ok(AuthorityReport {
        release: release.to_owned(),
        checks: package_checks + 1,
    })
}

fn check_primary_pin(primary: &SourcePin) -> Result<usize> {
    if primary.pin != TYPESCRIPT_VERSION {
        return Err(VerificationError::new(
            ErrorCode::Schema,
            format!(
                "source `{TYPESCRIPT_NPM_SOURCE}` pin `{}` is not `{TYPESCRIPT_VERSION}`",
                primary.pin
            ),
        ));
    }
    if primary.commit.as_deref() != Some(COMPILER_COMMIT) {
        return Err(VerificationError::new(
            ErrorCode::Digest,
            format!(
                "source `{TYPESCRIPT_NPM_SOURCE}` commit is not the TypeScript Go release commit"
            ),
        ));
    }
    if primary.digest_algorithm != "sha512" || primary.digest != TYPESCRIPT_NPM_INTEGRITY {
        return Err(VerificationError::new(
            ErrorCode::Digest,
            format!(
                "source `{TYPESCRIPT_NPM_SOURCE}` digest is not the published TypeScript {TYPESCRIPT_VERSION} integrity"
            ),
        ));
    }
    let expected_url =
        format!("https://registry.npmjs.org/typescript/-/typescript-{TYPESCRIPT_VERSION}.tgz");
    if primary.url != expected_url {
        return Err(VerificationError::new(
            ErrorCode::Schema,
            format!(
                "source `{TYPESCRIPT_NPM_SOURCE}` url is not the TypeScript {TYPESCRIPT_VERSION} tarball"
            ),
        ));
    }
    Ok(4)
}

fn check_lockfile(primary: &SourcePin, typescript: &LockedPackage) -> Result<usize> {
    if typescript.version.as_deref() != Some(TYPESCRIPT_VERSION) {
        return Err(VerificationError::new(
            ErrorCode::Schema,
            format!("{LOCKFILE_PATH}: typescript version is not `{TYPESCRIPT_VERSION}`"),
        ));
    }
    let integrity = typescript.integrity.as_deref().ok_or_else(|| {
        VerificationError::new(
            ErrorCode::Digest,
            format!("{LOCKFILE_PATH}: typescript is missing integrity"),
        )
    })?;
    let expected = format!("sha512-{}", primary.digest);
    if integrity != expected {
        return Err(VerificationError::new(
            ErrorCode::Digest,
            format!(
                "{LOCKFILE_PATH}: typescript integrity does not match `{TYPESCRIPT_NPM_SOURCE}`"
            ),
        ));
    }
    if let Some(resolved) = typescript.resolved.as_deref()
        && resolved != primary.url
    {
        return Err(VerificationError::new(
            ErrorCode::Schema,
            format!(
                "{LOCKFILE_PATH}: typescript resolved url does not match `{TYPESCRIPT_NPM_SOURCE}`"
            ),
        ));
    }
    Ok(3)
}

fn load_lockfile(root: &Path) -> Result<PackageLock> {
    let path = root.join(LOCKFILE_PATH);
    let bytes = read_bytes(&path)?;
    parse_json(&path, &bytes)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::oracle_pins::SUITE_COMMIT;
    use crate::schema::{
        MANIFEST_PATH, SOURCES_PATH, TYPESCRIPT_COMPILER_SOURCE, TYPESCRIPT_SUITE_SOURCE,
        VerificationManifest, upstream_source_name, validate_catalog_cross_pin,
    };
    use std::{
        fs,
        path::{Path, PathBuf},
        process,
        sync::atomic::{AtomicUsize, Ordering},
    };

    static NEXT: AtomicUsize = AtomicUsize::new(0);

    struct Fixture {
        root: PathBuf,
    }

    impl Drop for Fixture {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.root);
        }
    }

    fn workspace_root() -> PathBuf {
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
    }

    fn fixture_from_workspace() -> Fixture {
        let root = std::env::temp_dir().join(format!(
            "bamts-authority-{}-{}",
            process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(root.join("vendor/libuv-1.52.1")).unwrap();
        fs::create_dir_all(root.join("node_modules/typescript")).unwrap();
        let workspace = workspace_root();
        for relative in [
            SOURCES_PATH,
            LOCKFILE_PATH,
            "package.json",
            "node_modules/typescript/package.json",
        ] {
            fs::copy(workspace.join(relative), root.join(relative)).unwrap();
        }
        Fixture { root }
    }

    #[test]
    fn published_tarball_matches_lock() {
        let report = verify_authority(&workspace_root(), TYPESCRIPT_RELEASE).unwrap();
        assert_eq!(report.release, TYPESCRIPT_RELEASE);
        let fixture = fixture_from_workspace();
        let lock = fixture.root.join(LOCKFILE_PATH);
        let altered = fs::read_to_string(&lock)
            .unwrap()
            .replace(TYPESCRIPT_NPM_INTEGRITY, "invalid");
        fs::write(lock, altered).unwrap();
        let error = verify_authority(&fixture.root, TYPESCRIPT_RELEASE).unwrap_err();
        assert_eq!(error.code(), ErrorCode::Digest);
    }

    #[test]
    fn release_sources_bind_distinct_oracle_roles() {
        let (sources, _) = load_sources(&workspace_root()).unwrap();
        let npm = required_source(&sources, TYPESCRIPT_NPM_SOURCE).unwrap();
        let compiler = required_source(&sources, TYPESCRIPT_COMPILER_SOURCE).unwrap();
        let suite = required_source(&sources, TYPESCRIPT_SUITE_SOURCE).unwrap();
        assert_eq!(npm.commit.as_deref(), Some(COMPILER_COMMIT));
        assert_eq!(compiler.commit.as_deref(), Some(COMPILER_COMMIT));
        assert_eq!(suite.commit.as_deref(), Some(SUITE_COMMIT));
        assert_eq!(suite.pin, SUITE_COMMIT);
    }

    #[test]
    fn stable_release_cross_pin_agrees() {
        let root = workspace_root();
        let (sources, _) = load_sources(&root).unwrap();
        let path = root.join(MANIFEST_PATH);
        let manifest: VerificationManifest =
            parse_json(&path, &read_bytes(&path).unwrap()).unwrap();
        let catalog = manifest
            .catalogs
            .iter()
            .find(|catalog| catalog.id == TYPESCRIPT_RELEASE)
            .unwrap();
        let source_name = upstream_source_name(TYPESCRIPT_RELEASE).unwrap();
        validate_catalog_cross_pin(
            &path,
            catalog,
            required_source(&sources, source_name).unwrap(),
        )
        .unwrap();
    }

    #[test]
    fn rejects_stale_or_mutated_authority() {
        let fixture = fixture_from_workspace();
        let mut sources = fs::read_to_string(fixture.root.join(SOURCES_PATH)).unwrap();
        sources = sources.replacen("pin = \"7.0.2\"", "pin = \"0.0.0\"", 1);
        fs::write(fixture.root.join(SOURCES_PATH), sources).unwrap();
        let error = verify_authority(&fixture.root, TYPESCRIPT_RELEASE).unwrap_err();
        assert_eq!(error.code(), ErrorCode::Schema);

        let fixture = fixture_from_workspace();
        let mut sources = fs::read_to_string(fixture.root.join(SOURCES_PATH)).unwrap();
        sources = sources.replace(
            TYPESCRIPT_NPM_INTEGRITY,
            "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA==",
        );
        fs::write(fixture.root.join(SOURCES_PATH), sources).unwrap();
        let error = verify_authority(&fixture.root, TYPESCRIPT_RELEASE).unwrap_err();
        assert_eq!(error.code(), ErrorCode::Digest);
    }
}
