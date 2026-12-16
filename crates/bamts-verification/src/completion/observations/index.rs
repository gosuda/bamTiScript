use std::{
    collections::{BTreeMap, BTreeSet},
    env,
    io::{BufReader, BufWriter},
    path::Path,
};

use serde::Deserialize;
use sha2::{Digest, Sha256};

use super::{
    Artifact, Capture, INDEX, OBSERVED_CHECKS, PRIMARY, Selection, expected_execution, invalid,
    open_artifact, report_bytes,
};
use crate::{
    Result,
    completion::DigestReader,
    evidence::{EvidenceHeader, EvidenceReader, EvidenceWriter, RunBinding, TerminalState},
    ledger_wiring::FORMAL_CATALOGS,
    rebuild::{LEDGER_PATH, RELEASE_INDEX_PATH, discover_receipts},
    schema,
    shard::{ShardIdentity, ShardSpec, digest_obligation_set, hex_digest},
    suite::completion::{LogicalObligation, SuiteRunner, materialize_obligations},
};

const VERIFIER: &str = "target/release/bamts-verification";
const COMPILER: &str = "target/release/ts_lane_worker";
const RUNTIME: &str = "target/release/runtime_lane_worker";
const CONFORMANCE: &str = "target/release/ts_conformance";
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

pub(super) struct Verification<'a> {
    pub root: &'a Path,
    pub capture: &'a Capture,
    pub bindings: &'a BTreeMap<String, RunBinding>,
    pub ledger: &'a Selection,
}

fn receipt_path(catalog: &str, runner: SuiteRunner, host: &str) -> String {
    format!(
        "verification/evidence/release/{catalog}-{}-{host}.jsonl",
        runner.as_str()
    )
}

fn producer(runner: SuiteRunner) -> Option<&'static str> {
    match runner {
        SuiteRunner::Compiler => Some(COMPILER),
        SuiteRunner::Interpreter | SuiteRunner::Jit | SuiteRunner::Aot => Some(RUNTIME),
        SuiteRunner::Lean | SuiteRunner::Quint | SuiteRunner::Redex => None,
    }
}

pub(super) fn require_adapter(base: &Path, runner: SuiteRunner) -> Result<()> {
    let name = format!(
        "BAMTS_SUITE_{}_ADAPTER",
        runner.as_str().to_ascii_uppercase()
    );
    let configured = env::var_os(&name)
        .filter(|s| !s.is_empty())
        .map(|s| base.join(s));
    if configured != producer(runner).map(|path| base.join(path)) {
        return Err(invalid(format!(
            "`{name}` does not match the required producer"
        )));
    }
    Ok(())
}

pub(super) fn require_primary(root: &Path, host: &str) -> Result<std::path::PathBuf> {
    if host != PRIMARY || bamts_platform::host_triple() != PRIMARY {
        return Err(invalid(format!(
            "catalog evidence requires primary host `{PRIMARY}`"
        )));
    }
    let base = root
        .canonicalize()
        .map_err(|error| schema::io_error(root, error))?;
    let harness =
        env::current_exe().map_err(|error| schema::io_error(Path::new(VERIFIER), error))?;
    if harness != base.join(VERIFIER) {
        return Err(invalid(format!(
            "catalog verification requires `{VERIFIER}`"
        )));
    }
    Ok(base)
}

impl Receipt {
    fn verify_header(
        &self,
        capture: &Capture,
        header: &EvidenceHeader,
        obligations: &[LogicalObligation],
    ) -> Result<()> {
        let path = &self.artifact.path;
        if let Some(field) = self.binding.first_mismatch_field(header.binding()) {
            return Err(invalid(format!(
                "`{path}` header differs from the current binding at `{field}`"
            )));
        }
        let job = if FORMAL_CATALOGS.contains(&self.catalog.as_str()) {
            "formal"
        } else {
            "sweep"
        };
        let execution = expected_execution(capture, job, &self.binding)?;
        if let Some(field) = execution.first_mismatch_field(header.execution()) {
            return Err(invalid(format!(
                "`{path}` has stale execution field `{field}`"
            )));
        }
        let digest = digest_obligation_set(obligations.iter().map(|obligation| &obligation.key));
        let count = obligations.len();
        let planned = ShardIdentity::from_parts(
            ShardSpec::unsharded(),
            digest.clone(),
            count,
            count,
            digest,
        )?;
        if *header.shard() != planned {
            return Err(invalid(format!(
                "`{path}` does not match the complete unsharded catalog"
            )));
        }
        Ok(())
    }

    fn verify(&self, session: &Verification<'_>, obligations: &[LogicalObligation]) -> Result<()> {
        let path = &self.artifact.path;
        let mut source = DigestReader::open(session.root, path)?;
        let mut reader = EvidenceReader::from_reader(BufReader::new(&mut source))?;
        self.verify_header(session.capture, reader.header(), obligations)?;
        let mut canonical = Sha256::new();
        let mut writer =
            EvidenceWriter::new(BufWriter::new(&mut canonical), reader.header().clone())?;
        for obligation in obligations {
            let row = reader
                .next_row()?
                .ok_or_else(|| invalid(format!("`{path}` is missing `{}`", obligation.key)))?;
            if row.key() != &obligation.key || row.observables() != &obligation.observables {
                return Err(invalid(format!(
                    "`{path}` does not match `{}` and its observable",
                    obligation.key
                )));
            }
            if !matches!(
                row.state(),
                TerminalState::Pass
                    | TerminalState::InapplicableLanguageService
                    | TerminalState::InapplicableOutOfScopeHostFeature
                    | TerminalState::InapplicableV8Internal
            ) {
                return Err(invalid(format!(
                    "`{path}` contains ineligible {} row `{}`",
                    row.state().as_str(),
                    row.key()
                )));
            }
            session.ledger.index.verify_observation(&row)?;
            writer.write_row(&row)?;
        }
        reader.finish()?;
        writer.finish()?;
        if source.sha256() != self.artifact.sha256 {
            return Err(invalid(format!("wrong receipt digest for `{path}`")));
        }
        if hex_digest(canonical) != self.artifact.sha256 {
            return Err(invalid(format!("noncanonical release receipt `{path}`")));
        }
        Ok(())
    }
}

impl Verification<'_> {
    fn lanes(&self) -> impl Iterator<Item = (&'static str, SuiteRunner)> {
        RECEIPTS
            .into_iter()
            .filter(|(catalog, _)| self.ledger.catalogs.contains_key(*catalog))
    }

    pub(super) fn verify_index(&self, checks: Option<&[Artifact]>) -> Result<()> {
        let base = require_primary(self.root, &self.capture.host)?;
        for (_, runner) in self.lanes() {
            require_adapter(&base, runner)?;
        }
        let bytes = report_bytes(self.root, RELEASE_INDEX_PATH)?;
        if !bytes.trim_ascii_start().starts_with(b"{") {
            return Err(invalid("release index must be a JSON object"));
        }
        let index: ReleaseIndex = schema::parse_json(&self.root.join(RELEASE_INDEX_PATH), &bytes)?;
        if index.schema != "bamti.release-evidence/v1" || index.capture != *self.capture {
            return Err(invalid("release index does not match the assigned capture"));
        }
        if let Some(observed) = checks {
            self.verify_release(&index, observed)?;
        }
        self.verify_tools(&index)?;
        self.verify_catalogs(&index.receipts)
    }

    fn verify_release(&self, index: &ReleaseIndex, checks: &[Artifact]) -> Result<()> {
        verify_checks(index, checks)?;
        if index.ledger.path != LEDGER_PATH || index.ledger.sha256 != self.ledger.ledger_sha256 {
            return Err(invalid("release index does not bind the verified ledger"));
        }
        if index.tools.len() != 4 {
            return Err(invalid("release index has incomplete or extra tools"));
        }
        tool_digest(self.root, &index.tools, CONFORMANCE)?;
        let actual: BTreeSet<_> = discover_receipts(self.root)?.into_iter().collect();
        let expected: BTreeSet<_> = RECEIPTS
            .into_iter()
            .map(|(catalog, runner)| self.root.join(receipt_path(catalog, runner, PRIMARY)))
            .collect();
        if actual != expected
            || index.receipts.len() != RECEIPTS.len()
            || self.ledger.catalogs.len() != schema::CATALOG_NAMES.len()
        {
            return Err(invalid(
                "release requires exactly the nine canonical catalog receipts",
            ));
        }
        Ok(())
    }

    fn verify_tools(&self, index: &ReleaseIndex) -> Result<()> {
        let harness = tool_digest(self.root, &index.tools, VERIFIER)?;
        let mut workers = BTreeMap::new();
        for path in self.lanes().filter_map(|(_, runner)| producer(runner)) {
            if let std::collections::btree_map::Entry::Vacant(entry) = workers.entry(path) {
                entry.insert(tool_digest(self.root, &index.tools, path)?);
            }
        }
        for (catalog, runner) in self.lanes() {
            let worker = producer(runner).map_or(&harness, |path| &workers[path]);
            let current = self
                .bindings
                .get(catalog)
                .ok_or_else(|| invalid(format!("missing current binding for `{catalog}`")))?;
            let indexed = RunBinding::new(
                current.authority_digest(),
                &index.candidate_tree_digest,
                worker.as_str(),
                &harness,
                current.toolchain().clone(),
            )?;
            if &indexed != current {
                return Err(invalid(format!(
                    "indexed candidate tree or tools differ from current binding for `{catalog}`"
                )));
            }
        }
        Ok(())
    }

    fn verify_catalogs(&self, entries: &[Receipt]) -> Result<()> {
        let selected = entries
            .iter()
            .filter(|entry| self.ledger.catalogs.contains_key(&entry.catalog));
        if selected.clone().count() != self.lanes().count() {
            return Err(invalid("missing or extra receipt for a selected catalog"));
        }
        for (catalog, runner) in self.lanes() {
            let path = receipt_path(catalog, runner, &self.capture.host);
            let entry = selected
                .clone()
                .find(|r| r.catalog == catalog && r.runner == runner.as_str())
                .ok_or_else(|| invalid(format!("missing indexed receipt `{path}`")))?;
            if entry.artifact.path != path || self.bindings.get(catalog) != Some(&entry.binding) {
                return Err(invalid(format!(
                    "stale receipt path or binding for `{path}`"
                )));
            }
            let obligations = materialize_obligations(
                catalog,
                &self.ledger.catalogs[catalog],
                runner,
                &self.capture.host,
            )?;
            entry.verify(self, &obligations)?;
        }
        Ok(())
    }
}

fn tool_digest(root: &Path, tools: &[Artifact], path: &str) -> Result<String> {
    let mut matching = tools.iter().filter(|entry| entry.path == path);
    let (Some(tool), None) = (matching.next(), matching.next()) else {
        return Err(invalid(format!(
            "missing or duplicate release tool `{path}`"
        )));
    };
    let file = open_artifact(root, path)?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        let metadata = file
            .metadata()
            .map_err(|error| schema::io_error(Path::new(path), error))?;
        if metadata.mode() & 0o111 == 0 {
            return Err(invalid(format!(
                "release tool `{path}` is not an executable file"
            )));
        }
    }
    Ok(schema::sha256_hex(&tool.require_digest(file)?))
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
