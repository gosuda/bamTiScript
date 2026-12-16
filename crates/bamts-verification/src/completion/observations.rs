use std::{collections::BTreeSet, env, fs::File, io::Read, path::Path, time::Duration};

use serde::Deserialize;
use sha2::{Digest, Sha256, digest::Output};

use super::obligations::Selection;
use super::{CompletionFailure, assignments::OBSERVED_CHECKS, ownership::open_artifact};
use crate::{
    ErrorCode, Result, VerificationError,
    corpus::{NODE_VERSION_OUTPUT, OracleLimits},
    evidence::{ExecutionBinding, RunBinding, WorkingDirectoryPolicy},
    oracles::{CorpusProcessBoundary, ProcessBoundary, ProcessInvocation, pinned_environment},
    rebuild::release_index_kind,
    schema::{self, MANIFEST_PATH, TYPESCRIPT_RELEASE},
    suite::completion::current_run_bindings,
};

mod commands;
mod index;
mod native;
mod package;
mod performance;

const PRIMARY: &str = "aarch64-apple-darwin";
const INDEX: &str = "release-evidence";
const MAX_REPORT_BYTES: u64 = 16 * 1024 * 1024;

#[derive(Debug, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
struct Capture {
    release: String,
    package_version: String,
    source_sha: String,
    run_id: String,
    run_attempt: u32,
    host: String,
    source_ledger_sha256: String,
    manifest_sha256: String,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct CapturedCheck {
    capture: Capture,
    name: String,
    binding: RunBinding,
    commands: Vec<CommandRecord>,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct CommandRecord {
    host: String,
    cell: String,
    argv: Vec<String>,
    working_directory: WorkingDirectoryPolicy,
    exit_code: i32,
    output: Artifact,
}

#[derive(Debug, Deserialize, PartialEq, Eq, PartialOrd, Ord)]
#[serde(deny_unknown_fields)]
struct Artifact {
    path: String,
    sha256: String,
}

fn invalid(detail: impl Into<String>) -> VerificationError {
    VerificationError::new(ErrorCode::SetMismatch, detail)
}

pub(crate) fn source_revision(root: &Path) -> Result<String> {
    let outcome = CorpusProcessBoundary.invoke(&ProcessInvocation {
        program: "git".into(),
        argv: ["rev-parse", "--verify", "HEAD"].map(Into::into).into(),
        cwd: root.to_owned(),
        environment: pinned_environment(),
        limits: OracleLimits {
            timeout: Duration::from_secs(10),
            max_output_bytes: 128,
        },
    })?;
    let revision = String::from_utf8_lossy(&outcome.stdout);
    if !outcome.is_reliable()
        || outcome.exit_code != Some(0)
        || !schema::is_lower_hex(revision.trim(), 40)
    {
        return Err(invalid(
            "release evidence requires a resolved source commit",
        ));
    }
    Ok(revision.trim().to_owned())
}

impl Capture {
    fn assigned(root: &Path) -> Result<Option<Self>> {
        let run = env::var_os("BAMTS_RELEASE_RUN_ID");
        let attempt = env::var_os("BAMTS_RELEASE_RUN_ATTEMPT");
        if run.is_none() && attempt.is_none() {
            return Ok(None);
        }
        let run_id = run
            .and_then(|s| s.into_string().ok())
            .filter(|s| {
                !s.is_empty()
                    && s.bytes()
                        .all(|b| b.is_ascii_alphanumeric() || b == b'-' || b == b'_')
            })
            .ok_or_else(|| invalid("missing or invalid BAMTS_RELEASE_RUN_ID"))?;
        let run_attempt = attempt
            .as_deref()
            .and_then(|s| s.to_str())
            .and_then(|s| s.parse::<u32>().ok())
            .filter(|&n| n != 0)
            .ok_or_else(|| invalid("expected a positive BAMTS_RELEASE_RUN_ATTEMPT"))?;
        let (_, source_ledger_sha256) = schema::load_sources(root)?;
        Ok(Some(Self {
            release: TYPESCRIPT_RELEASE.into(),
            package_version: env!("CARGO_PKG_VERSION").into(),
            source_sha: source_revision(root)?,
            run_id,
            run_attempt,
            host: bamts_platform::host_triple(),
            source_ledger_sha256,
            manifest_sha256: file_digest(root, MANIFEST_PATH)?,
        }))
    }

    fn directory(&self) -> String {
        format!(
            "verification/evidence/attempts/{}/{}/{}",
            self.source_sha, self.run_id, self.run_attempt
        )
    }
}

pub(super) fn assigned_bh1_compiler(root: &Path) -> Result<crate::perf::ScorecardCompiler> {
    let capture = Capture::assigned(root)?.ok_or_else(|| {
        invalid("BH1 scorecard requires BAMTS_RELEASE_RUN_ID and BAMTS_RELEASE_RUN_ATTEMPT")
    })?;
    if capture.host != performance::BH1_HOST {
        return Err(invalid(
            "BH1 scorecard requires an x86_64-unknown-linux-gnu producer",
        ));
    }
    performance::candidate_compiler(root, &capture, &capture.directory())
}

fn runtime(binding: &RunBinding) -> String {
    format!(
        "node-{NODE_VERSION_OUTPUT};rust-{}",
        binding.toolchain().rustc_version()
    )
}

fn expected_execution(
    capture: &Capture,
    job: &str,
    binding: &RunBinding,
) -> Result<ExecutionBinding> {
    ExecutionBinding::new(
        "Justfile",
        &capture.run_id,
        capture.run_attempt,
        &capture.source_sha,
        job,
        &capture.host,
        runtime(binding),
    )
}

pub(crate) fn formal_execution(
    root: &Path,
    binding: &RunBinding,
) -> Result<(ExecutionBinding, std::path::PathBuf)> {
    use crate::{ledger_wiring::FORMAL_CATALOGS, suite::completion::resolve_runner};
    for catalog in FORMAL_CATALOGS {
        index::require_adapter(root, resolve_runner(catalog, "")?)?;
    }
    if let Some(capture) = Capture::assigned(root)? {
        index::require_primary(root, &capture.host)?;
        return Ok((
            expected_execution(&capture, "formal", binding)?,
            Path::new(&capture.directory()).join("formal"),
        ));
    }
    let source = source_revision(root)?;
    let epoch = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map_err(|error| invalid(format!("cannot identify local formal run: {error}")))?;
    let run = format!("local-{}-{}", std::process::id(), epoch.as_nanos());
    let execution = ExecutionBinding::new(
        "bamts-verification",
        &run,
        1,
        &source,
        "formal",
        bamts_platform::host_triple(),
        runtime(binding),
    )?;
    Ok((
        execution,
        Path::new("target/evidence-local/formal")
            .join(source)
            .join(run),
    ))
}

fn raw_file_digest(mut file: File, relative: &str) -> Result<Output<Sha256>> {
    let mut hash = Sha256::new();
    let mut buf = [0u8; 64 * 1024];
    let mut empty = true;
    loop {
        let n = file
            .read(&mut buf)
            .map_err(|e| schema::io_error(Path::new(relative), e))?;
        if n == 0 {
            break;
        }
        empty = false;
        hash.update(&buf[..n]);
    }
    if empty {
        return Err(invalid(format!("empty release artifact `{relative}`")));
    }
    Ok(hash.finalize())
}

fn file_digest(root: &Path, relative: &str) -> Result<String> {
    let file = open_artifact(root, relative)?;
    Ok(format!("{:x}", raw_file_digest(file, relative)?))
}

impl Artifact {
    fn require_digest(&self, file: File) -> Result<Output<Sha256>> {
        let digest = raw_file_digest(file, &self.path)?;
        if self.sha256 != format!("{digest:x}") {
            return Err(invalid(format!("wrong digest for `{}`", self.path)));
        }
        Ok(digest)
    }
}

fn require_artifact(
    root: &Path,
    artifact: &Artifact,
    expected_path: &str,
) -> Result<Output<Sha256>> {
    if artifact.path != expected_path {
        return Err(invalid(format!(
            "wrong artifact path for `{expected_path}`"
        )));
    }
    artifact.require_digest(open_artifact(root, expected_path)?)
}

fn report_bytes(root: &Path, relative: &str) -> Result<Vec<u8>> {
    let mut bytes = Vec::new();
    open_artifact(root, relative)?
        .take(MAX_REPORT_BYTES + 1)
        .read_to_end(&mut bytes)
        .map_err(|e| schema::io_error(Path::new(relative), e))?;
    let size =
        u64::try_from(bytes.len()).map_err(|_| invalid("observation size is not representable"))?;
    if size == 0 || size > MAX_REPORT_BYTES {
        return Err(invalid(format!(
            "empty or oversized observation `{relative}`"
        )));
    }
    Ok(bytes)
}

fn observed_bytes(root: &Path, attempt: &str, artifact: &Artifact) -> Result<Vec<u8>> {
    if !artifact
        .path
        .strip_prefix(attempt)
        .is_some_and(|suffix| suffix.starts_with('/'))
    {
        return Err(invalid(format!(
            "observation `{}` is outside the assigned attempt",
            artifact.path
        )));
    }
    let bytes = report_bytes(root, &artifact.path)?;
    if schema::sha256_hex(&bytes) != artifact.sha256 {
        return Err(invalid(format!(
            "observation digest differs for `{}`",
            artifact.path
        )));
    }
    Ok(bytes)
}

fn verify_check(
    root: &Path,
    name: &str,
    capture: &Capture,
    binding: &RunBinding,
) -> Result<Artifact> {
    let attempt = capture.directory();
    let relative = format!("{attempt}/checks/{name}.json");
    let bytes = report_bytes(root, &relative)?;
    let check: CapturedCheck = schema::parse_json(Path::new(&relative), &bytes)?;
    if check.name != name || check.capture != *capture || check.binding != *binding {
        return Err(invalid(format!(
            "{name} does not belong to the current capture"
        )));
    }
    commands::verify(root, &attempt, &check)?;
    Ok(Artifact {
        path: relative,
        sha256: schema::sha256_hex(&bytes),
    })
}

struct Required<'a> {
    checks: &'a BTreeSet<&'a str>,
    ledger: Option<&'a Selection>,
}

fn verify_capture(
    root: &Path,
    capture: &Capture,
    required: Required<'_>,
    failures: &mut Vec<CompletionFailure>,
) -> Result<()> {
    let checks = required.checks;
    let release = checks.contains(INDEX);
    let selected = OBSERVED_CHECKS
        .into_iter()
        .filter(|&name| name != INDEX && (release || checks.contains(name)));
    let mut ids: BTreeSet<_> = selected.clone().map(str::to_owned).collect();
    let mut verified = Vec::with_capacity(ids.len());
    if release {
        ids.extend(index::catalog_ids().map(str::to_owned));
    } else if let Some(ledger) = required.ledger {
        ids.extend(ledger.catalogs.keys().cloned());
    }
    let bindings = current_run_bindings(root, &ids).map_err(|error| {
        invalid(format!(
            "cannot sample current bindings for {ids:?}: {error}"
        ))
    })?;
    let mut samples = bindings.iter();
    if let Some((first_id, first)) = samples.next()
        && let Some((id, _)) = samples.find(|(_, current)| current.toolchain() != first.toolchain())
    {
        return Err(invalid(format!(
            "current toolchain differs between `{first_id}` and `{id}`"
        )));
    }
    for name in selected {
        let binding = bindings
            .get(name)
            .ok_or_else(|| invalid(format!("missing current binding for check `{name}`")))?;
        match verify_check(root, name, capture, binding) {
            Ok(artifact) => verified.push(artifact),
            Err(error) => failures.push(CompletionFailure::CheckFailed {
                id: name.into(),
                reason: error.to_string(),
            }),
        }
    }
    if let Some(ledger) = required.ledger {
        if ledger.manifest_sha256 != capture.manifest_sha256
            || ledger.source_ledger_sha256 != capture.source_ledger_sha256
        {
            return Err(invalid(
                "source pins or catalog changed after reading the ledger",
            ));
        }
        let session = index::Verification {
            root,
            capture,
            bindings: &bindings,
            ledger,
        };
        session.verify_index(release.then_some(verified.as_slice()))?;
    } else if release {
        return Err(invalid(
            "release index is missing the complete ledger projection",
        ));
    }
    if source_revision(root)? != capture.source_sha {
        return Err(invalid(
            "source revision changed while checking observations",
        ));
    }
    Ok(())
}

pub(super) fn verify(
    root: &Path,
    checks: &BTreeSet<&str>,
    ledger: Option<&Selection>,
    failures: &mut Vec<CompletionFailure>,
) -> bool {
    if checks.is_empty()
        && let Some(selection) = ledger
        && matches!(release_index_kind(root), Ok(None))
    {
        failures.extend(
            selection
                .catalogs
                .keys()
                .cloned()
                .map(|id| CompletionFailure::MissingReceipt { id }),
        );
        return false;
    }
    let has_index = checks.contains(INDEX)
        && match release_index_kind(root) {
            Ok(Some(kind)) if kind.is_file() => true,
            Ok(None) => {
                failures.push(CompletionFailure::MissingReceipt { id: "F3.2".into() });
                false
            }
            _ => {
                failures.push(CompletionFailure::StaleEvidence { id: "F3.2".into() });
                false
            }
        };
    let result = match Capture::assigned(root) {
        Ok(Some(capture)) => verify_capture(root, &capture, Required { checks, ledger }, failures),
        Ok(None) => {
            failures.extend(
                checks
                    .iter()
                    .copied()
                    .filter(|&name| name != INDEX)
                    .map(|name| CompletionFailure::MissingReceipt { id: name.into() }),
            );
            if has_index {
                failures.push(CompletionFailure::StaleEvidence { id: "F3.2".into() });
            }
            if let Some(ledger) = ledger {
                failures.extend(
                    ledger
                        .catalogs
                        .keys()
                        .cloned()
                        .map(|id| CompletionFailure::MissingReceipt { id }),
                );
            }
            return false;
        }
        Err(error) => Err(error),
    };
    if let Err(error) = result {
        if has_index {
            failures.push(CompletionFailure::StaleEvidence { id: "F3.2".into() });
        }
        failures.push(CompletionFailure::CheckFailed {
            id: "capture".into(),
            reason: error.to_string(),
        });
        return false;
    }
    true
}
