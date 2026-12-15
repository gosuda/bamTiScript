use std::{
    collections::{BTreeMap, BTreeSet},
    env,
    io::{self, BufReader, BufWriter, Read},
    path::Path,
};

use serde::Deserialize;
use sha2::{Digest, Sha256};

use super::{
    Artifact, Capture, INDEX, OBSERVED_CHECKS, PRIMARY, expected_execution, invalid, open_artifact,
    report_bytes, require_artifact,
};
use crate::{
    Result,
    evidence::{EvidenceReader, EvidenceWriter, RunBinding, TerminalState},
    ledger_wiring::{FORMAL_CATALOGS, assert_locked_p07_inventory, p07_universe},
    rebuild::{LEDGER_PATH, RELEASE_INDEX_PATH, discover_receipts},
    schema,
    shard::{ShardIdentity, ShardSpec, digest_obligation_set, hex_digest},
    suite::completion::{LogicalObligation, SuiteRunner, materialize_obligations},
};

const VERIFIER: &str = "target/release/bamts-verification";
const COMPILER: &str = "target/release/ts_lane_worker";
const RUNTIME: &str = "target/release/runtime_lane_worker";
const RECEIPTS: [(&str, SuiteRunner); 9] = [
    ("typescript-7.0.2", SuiteRunner::Compiler),
    ("typescript-6.0.2", SuiteRunner::Compiler),
    ("typescript-5.9.3", SuiteRunner::Compiler),
    ("test262", SuiteRunner::Interpreter),
    ("test262", SuiteRunner::Jit),
    ("test262", SuiteRunner::Aot),
    ("formal-lean", SuiteRunner::Lean),
    ("formal-quint", SuiteRunner::Quint),
    ("formal-redex", SuiteRunner::Redex),
];

pub(super) fn catalog_ids() -> impl Iterator<Item = &'static str> {
    RECEIPTS.into_iter().map(|(catalog, _)| catalog)
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct ReleaseIndex {
    schema: String,
    capture: Capture,
    candidate_tree_digest: String,
    checks: Vec<Artifact>,
    tools: Vec<Artifact>,
    ledger: Artifact,
    receipts: Vec<Receipt>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Receipt {
    catalog: String,
    runner: String,
    binding: RunBinding,
    artifact: Artifact,
}

fn require_producers(root: &Path) -> Result<()> {
    let base = root
        .canonicalize()
        .map_err(|error| schema::io_error(root, error))?;
    let harness =
        env::current_exe().map_err(|error| schema::io_error(Path::new(VERIFIER), error))?;
    if harness != base.join(VERIFIER) {
        return Err(invalid(format!(
            "release verification requires `{VERIFIER}`"
        )));
    }
    for (runner, executable) in [
        ("COMPILER", COMPILER),
        ("INTERPRETER", RUNTIME),
        ("JIT", RUNTIME),
        ("AOT", RUNTIME),
    ] {
        let name = format!("BAMTS_SUITE_{runner}_ADAPTER");
        if !env::var_os(&name).is_some_and(|path| base.join(path) == base.join(executable)) {
            return Err(invalid(format!(
                "`{name}` must select the frozen `{executable}`"
            )));
        }
    }
    for runner in ["LEAN", "QUINT", "REDEX"] {
        let name = format!("BAMTS_SUITE_{runner}_ADAPTER");
        if env::var_os(&name).is_some_and(|value| !value.is_empty()) {
            return Err(invalid(format!("formal proofs cannot use `{name}`")));
        }
    }
    Ok(())
}

fn release_manifest(root: &Path, capture: &Capture) -> Result<schema::VerificationManifest> {
    let (sources, source_ledger_sha256) = schema::load_sources(root)?;
    if source_ledger_sha256 != capture.source_ledger_sha256 {
        return Err(invalid("release source ledger changed during verification"));
    }
    let path = root.join(schema::MANIFEST_PATH);
    let mut bytes = Vec::new();
    open_artifact(root, schema::MANIFEST_PATH)?
        .read_to_end(&mut bytes)
        .map_err(|error| schema::io_error(&path, error))?;
    if schema::sha256_hex(&bytes) != capture.manifest_sha256 {
        return Err(invalid("release manifest changed during verification"));
    }
    let manifest = schema::parse_json(&path, &bytes)?;
    drop(bytes);
    schema::validate_manifest(&manifest, &path, &source_ledger_sha256, &sources)?;
    Ok(manifest)
}

struct DigestReader<R> {
    input: R,
    digest: Sha256,
}

impl<R: Read> Read for DigestReader<R> {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        let n = self.input.read(buf)?;
        self.digest.update(&buf[..n]);
        Ok(n)
    }
}

fn verify_stream(
    root: &Path,
    capture: &Capture,
    receipt: &Receipt,
    obligations: &[LogicalObligation],
) -> Result<()> {
    let path = &receipt.artifact.path;
    let mut source = DigestReader {
        input: open_artifact(root, path)?,
        digest: Sha256::new(),
    };
    let mut reader = EvidenceReader::from_reader(BufReader::new(&mut source))?;
    let header = reader.header();
    if let Some(field) = receipt.binding.first_mismatch_field(header.binding()) {
        return Err(invalid(format!(
            "`{path}` header differs from the index at `{field}`"
        )));
    }
    let formal = FORMAL_CATALOGS.contains(&receipt.catalog.as_str());
    let job = if formal { "formal" } else { "sweep" };
    let execution = expected_execution(capture, job, &receipt.binding)?;
    if let Some(field) = execution.first_mismatch_field(header.execution()) {
        return Err(invalid(format!(
            "`{path}` has stale execution field `{field}`"
        )));
    }
    let digest = digest_obligation_set(obligations.iter().map(|obligation| &obligation.key));
    let count = obligations.len();
    let planned =
        ShardIdentity::from_parts(ShardSpec::unsharded(), digest.clone(), count, count, digest)?;
    if *header.shard() != planned {
        return Err(invalid(format!(
            "`{path}` does not match the complete unsharded catalog"
        )));
    }
    let mut canonical = Sha256::new();
    let mut writer = EvidenceWriter::new(BufWriter::new(&mut canonical), header.clone())?;
    for obligation in obligations {
        let row = reader.next_row()?.ok_or_else(|| {
            invalid(format!(
                "`{path}` is missing obligation `{}`",
                obligation.key
            ))
        })?;
        let key = row.key();
        if key != &obligation.key
            || row.observables().len() != 1
            || row.observables() != &obligation.observables
        {
            return Err(invalid(format!(
                "`{path}` row `{key}` does not match obligation `{}` and its observable",
                obligation.key
            )));
        }
        let eligible = row.state().is_pass()
            || (!formal
                && matches!(
                    row.state(),
                    TerminalState::InapplicableLanguageService
                        | TerminalState::InapplicableOutOfScopeHostFeature
                        | TerminalState::InapplicableV8Internal
                ));
        if !eligible {
            return Err(invalid(format!(
                "`{path}` contains ineligible {} row `{key}`",
                row.state().as_str()
            )));
        }
        writer.write_row(&row)?;
    }
    reader.finish()?;
    writer.finish()?;
    if hex_digest(source.digest) != receipt.artifact.sha256 {
        return Err(invalid(format!("wrong receipt digest for `{path}`")));
    }
    if hex_digest(canonical) != receipt.artifact.sha256 {
        return Err(invalid(format!("noncanonical release receipt `{path}`")));
    }
    Ok(())
}

pub(super) fn verify(
    root: &Path,
    capture: &Capture,
    checks: &[Artifact],
    bindings: &BTreeMap<String, RunBinding>,
) -> Result<()> {
    let bytes = report_bytes(root, RELEASE_INDEX_PATH)?;
    if !bytes.trim_ascii_start().starts_with(b"{") {
        return Err(invalid("release index must be a JSON object"));
    }
    let index: ReleaseIndex = schema::parse_json(&root.join(RELEASE_INDEX_PATH), &bytes)?;
    if index.schema != "bamti.release-evidence/v1" || index.capture != *capture {
        return Err(invalid("release index does not match the assigned capture"));
    }
    if capture.host != PRIMARY || bamts_platform::host_triple() != PRIMARY {
        return Err(invalid(format!(
            "release evidence requires primary host `{PRIMARY}`"
        )));
    }
    verify_checks(&index, checks)?;
    verify_tools(root, &index, bindings)?;
    require_artifact(root, &index.ledger, LEDGER_PATH)?;
    verify_receipts(root, &index, bindings)
}

fn verify_checks(index: &ReleaseIndex, checks: &[Artifact]) -> Result<()> {
    if checks.len() != OBSERVED_CHECKS.len() - 1 || index.checks.len() != checks.len() {
        return Err(invalid(
            "release index has incomplete or extra named checks",
        ));
    }
    let attempt = index.capture.directory();
    for name in OBSERVED_CHECKS.into_iter().filter(|&name| name != INDEX) {
        let path = format!("{attempt}/checks/{name}.json");
        let check = checks
            .iter()
            .find(|entry| entry.path == path)
            .ok_or_else(|| invalid(format!("missing release check `{path}`")))?;
        if !index.checks.contains(check) {
            return Err(invalid(format!(
                "release index differs from validated check `{path}`"
            )));
        }
    }
    Ok(())
}

fn verify_tools(
    root: &Path,
    index: &ReleaseIndex,
    bindings: &BTreeMap<String, RunBinding>,
) -> Result<()> {
    if index.tools.len() != 4 {
        return Err(invalid("release index has incomplete or extra tools"));
    }
    require_producers(root)?;
    let tool_digest = |path: &str| {
        let tool = index
            .tools
            .iter()
            .find(|entry| entry.path == path)
            .ok_or_else(|| invalid(format!("missing release tool `{path}`")))?;
        let file = open_artifact(root, path)?;
        #[cfg(unix)]
        {
            use std::os::unix::fs::MetadataExt;

            let metadata = file
                .metadata()
                .map_err(|error| schema::io_error(Path::new(path), error))?;
            if !metadata.is_file() || metadata.mode() & 0o111 == 0 {
                return Err(invalid(format!(
                    "release tool `{path}` is not an executable file"
                )));
            }
        }
        tool.require_digest(file)
    };
    let harness = schema::sha256_hex(&tool_digest(VERIFIER)?);
    let compiler = schema::sha256_hex(&tool_digest(COMPILER)?);
    let runtime = schema::sha256_hex(&tool_digest(RUNTIME)?);
    tool_digest("target/release/ts_conformance")?;

    for (id, current) in bindings {
        let worker = match RECEIPTS.iter().find(|(catalog, _)| *catalog == id.as_str()) {
            Some((_, SuiteRunner::Compiler)) => &compiler,
            Some((_, SuiteRunner::Interpreter | SuiteRunner::Jit | SuiteRunner::Aot)) => &runtime,
            Some((_, SuiteRunner::Lean | SuiteRunner::Quint | SuiteRunner::Redex)) | None => {
                &harness
            }
        };
        let indexed = RunBinding::new(
            current.authority_digest(),
            &index.candidate_tree_digest,
            worker,
            &harness,
            current.toolchain().clone(),
        )?;
        if indexed != *current {
            return Err(invalid(format!(
                "indexed candidate tree or tools differ from current binding for `{id}`"
            )));
        }
    }
    Ok(())
}

fn verify_receipts(
    root: &Path,
    index: &ReleaseIndex,
    bindings: &BTreeMap<String, RunBinding>,
) -> Result<()> {
    let capture = &index.capture;
    if index.receipts.len() != RECEIPTS.len() {
        return Err(invalid("release index has incomplete or extra receipts"));
    }
    let discovered = discover_receipts(root)?;
    if discovered.len() != RECEIPTS.len() {
        return Err(invalid(
            "release receipt directory does not match the nine indexed streams",
        ));
    }
    let manifest = release_manifest(root, capture)?;
    let proofs = p07_universe(&manifest)?;
    assert_locked_p07_inventory(&proofs)?;
    let identifiers: BTreeMap<_, _> = manifest
        .catalogs
        .into_iter()
        .map(|catalog| (catalog.id, catalog.identifiers))
        .collect();
    let catalogs: BTreeSet<_> = catalog_ids().collect();
    if identifiers.keys().map(String::as_str).ne(catalogs) {
        return Err(invalid("manifest does not match the release catalog set"));
    }
    for (catalog, runner) in RECEIPTS {
        let path = format!(
            "verification/evidence/release/{catalog}-{}-{PRIMARY}.jsonl",
            runner.as_str()
        );
        let receipt = index
            .receipts
            .iter()
            .find(|entry| entry.catalog == catalog && entry.runner == runner.as_str())
            .ok_or_else(|| invalid(format!("missing indexed receipt `{path}`")))?;
        if receipt.artifact.path != path || !discovered.contains(&root.join(&path)) {
            return Err(invalid(format!(
                "missing canonical release receipt `{path}`"
            )));
        }
        if bindings.get(catalog) != Some(&receipt.binding) {
            return Err(invalid(format!("stale release run binding for `{path}`")));
        }
        let obligations = if FORMAL_CATALOGS.contains(&catalog) {
            proofs
                .iter()
                .filter(|proof| proof.catalog() == catalog)
                .map(|proof| LogicalObligation {
                    key: proof.key().clone(),
                    observables: BTreeSet::from(["proof".to_owned()]),
                })
                .collect()
        } else {
            materialize_obligations(catalog, &identifiers[catalog], runner, PRIMARY)?
        };
        verify_stream(root, capture, receipt, &obligations)?;
    }
    Ok(())
}
