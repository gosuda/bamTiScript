//! Suite run/merge engine behind `suite run` and `suite merge`.
//!
//! A run loads the current locked manifest, converts every logical
//! identifier of the selected catalog into an exact obligation key plus its
//! declared observable, strides the canonical catalog by the requested
//! shard, executes each selected obligation through the real repository
//! path behind [`LaneExecutor`], and streams one strict receipt.  Only the
//! parent lane ([`derive_row`]) can record `PASS`; this module never
//! decides or reclassifies a case.  Blocking per-case outcomes are recorded
//! and the loop continues.
//!
//! A merge discovers JSONL shard documents below a receipts root, rejects
//! wrong catalog/runner/platform, absent/duplicate/stale rows, mixed run
//! bindings, and foreign shard matrices, then stages the bounded k-way
//! merge through `stage_shards`, validates the closed staged image, and
//! only then publishes it.
//!
//! Runner bindings between the parsed key mode and the workflow-declared
//! runner follow the matrix the four workflows declare:
//! TypeScript→compiler, test262→interpreter|jit|aot, formal-quint→quint,
//! formal-lean→lean, formal-redex→redex.

use std::{
    collections::{BTreeMap, BTreeSet},
    fs::{self, File},
    io::{self, BufWriter},
    path::{Path, PathBuf},
    sync::LazyLock,
    time::Duration,
};

use serde::Deserialize;
use sha2::{Digest, Sha256};

use crate::{
    ErrorCode, Result, VerificationError,
    classification::{self, LockedPolicy},
    evidence::{
        EvidenceHeader, EvidenceReader, EvidenceRow, EvidenceWriter, ExecutionBinding, PublishMode,
        RunBinding, ToolchainPin, WorkingDirectoryPolicy, admit_merge_row, stage_shards,
    },
    fsync,
    lane::{
        LaneBinding, LaneExecutor, LaneProcessResult, LaneRequest, ProcessExecutor,
        ProcessObservation, ServingExecutor, derive_row,
    },
    ledger_wiring::{FORMAL_CATALOGS, PROOF_OBSERVABLE, formal_obligation},
    rebuild::RELEASE_INDEX_PATH,
    schema,
    shard::{ObligationKey, ShardIdentity, ShardSpec, require_token, validate_catalog},
    suite::{DEFAULT_SNAPSHOT_REL, verify_snapshot},
    sweep_report::ReportRow,
};

#[cfg(test)]
use crate::{
    lane::{LaneOutcome, LaneResponse},
    sweep_report::read_receipt,
};

/// Per-obligation wall-clock bound handed to the lane.
const CASE_TIMEOUT_MS: u64 = 30_000;
/// Manifest schema tag produced by `catalog regenerate`.
const MANIFEST_SCHEMA: &str = "bamti.verification-manifest/v1";
const PROBE_OUTPUT_BYTES: usize = 1 << 16;

/// CLIs and workers take this API verbatim.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SuiteRunRequest {
    pub catalog: String,
    pub shard: ShardSpec,
    pub receipt: PathBuf,
    pub runner: String,
    pub platform: String,
    pub execution: ExecutionBinding,
}

/// Inputs for a deterministic receipt merge.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SuiteMergeRequest {
    pub catalog: String,
    pub receipts: PathBuf,
    pub out: PathBuf,
    pub publish: PublishMode,
}

/// Counted outcome of a run or a merge.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SuiteReport {
    pub catalog: String,
    pub runner: String,
    pub platform: String,
    pub obligations: usize,
    pub rows: usize,
    pub states: BTreeMap<String, usize>,
    pub obligation_set_digest: String,
    pub out: PathBuf,
    /// Run shard, or the unsharded identity a merge published.
    pub shard: ShardSpec,
    /// Shard documents consumed (0 for a run).
    pub documents: usize,
}

/// Closed runner set declared by the workflows.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum SuiteRunner {
    Compiler,
    Interpreter,
    Jit,
    Aot,
    Quint,
    Lean,
    Redex,
}

impl SuiteRunner {
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Compiler => "compiler",
            Self::Interpreter => "interpreter",
            Self::Jit => "jit",
            Self::Aot => "aot",
            Self::Quint => "quint",
            Self::Lean => "lean",
            Self::Redex => "redex",
        }
    }

    /// Key mode this runner binds.
    #[must_use]
    pub const fn execution_mode(self) -> crate::shard::ExecutionMode {
        match self {
            Self::Interpreter | Self::Quint | Self::Lean | Self::Redex => {
                crate::shard::ExecutionMode::Interpreter
            }
            Self::Jit => crate::shard::ExecutionMode::Jit,
            Self::Compiler | Self::Aot => crate::shard::ExecutionMode::Aot,
        }
    }
}

/// Workflow-declared runner allowlist for one catalog.
fn allowed_runners(catalog: &str) -> Result<&'static [SuiteRunner]> {
    match catalog {
        schema::TYPESCRIPT_RELEASE => Ok(&[SuiteRunner::Compiler]),
        "test262" => Ok(&[SuiteRunner::Interpreter, SuiteRunner::Jit, SuiteRunner::Aot]),
        "formal-quint" => Ok(&[SuiteRunner::Quint]),
        "formal-lean" => Ok(&[SuiteRunner::Lean]),
        "formal-redex" => Ok(&[SuiteRunner::Redex]),
        _ => Err(VerificationError::new(
            ErrorCode::Usage,
            format!("unknown catalog `{catalog}`"),
        )),
    }
}

/// Resolves the requested runner against the workflow-declared mapping.
///
/// An empty runner selects the catalog's sole declared runner; catalogs
/// with several declared runners require an explicit `BAMTS_MODE`.
pub fn resolve_runner(catalog: &str, runner: &str) -> Result<SuiteRunner> {
    let allowed = allowed_runners(catalog)?;
    if runner.is_empty() {
        return match allowed {
            [sole] => Ok(*sole),
            _ => Err(VerificationError::new(
                ErrorCode::Usage,
                format!(
                    "catalog `{catalog}` declares runners [{}]; `BAMTS_MODE` must choose one",
                    allowed
                        .iter()
                        .map(|entry| entry.as_str())
                        .collect::<Vec<_>>()
                        .join(", ")
                ),
            )),
        };
    }
    allowed
        .iter()
        .find(|entry| entry.as_str() == runner)
        .copied()
        .ok_or_else(|| {
            VerificationError::new(
                ErrorCode::Schema,
                format!(
                    "runner `{runner}` is not workflow-declared for catalog `{catalog}` (allowed: [{}])",
                    allowed
                        .iter()
                        .map(|entry| entry.as_str())
                        .collect::<Vec<_>>()
                        .join(", ")
                ),
            )
        })
}

/// Recovers the runner a receipt row's key mode binds for `catalog`.
///
/// Returns `None` when the pair is not workflow-declared; merges reject it.
fn runner_for_mode(catalog: &str, mode: crate::shard::ExecutionMode) -> Option<SuiteRunner> {
    allowed_runners(catalog)
        .ok()?
        .iter()
        .copied()
        .find(|runner| runner.execution_mode() == mode)
}

/// Selected catalog plus the digests that name the current manifest image.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CatalogManifest {
    pub catalog: String,
    pub identifiers: Vec<String>,
    pub manifest_path: PathBuf,
    pub manifest_sha256: String,
    pub source_ledger_sha256: String,
    pub identifiers_sha256: String,
}

/// Loads the locked manifest and proves the selected catalog's identity:
/// schema tag, sources-ledger pin, identifier count, digest, order.
pub fn load_catalog_manifest(root: &Path, catalog: &str) -> Result<CatalogManifest> {
    if !schema::CATALOG_NAMES.contains(&catalog) {
        return Err(VerificationError::new(
            ErrorCode::Usage,
            format!("unknown catalog `{catalog}`"),
        ));
    }
    let manifest_path = root.join(schema::MANIFEST_PATH);
    let bytes = schema::read_bytes(&manifest_path)?;
    let manifest_sha256 = schema::sha256_hex(&bytes);
    schema::reject_duplicate_json_keys(&manifest_path, &bytes)?;
    let manifest: schema::VerificationManifest = schema::parse_json(&manifest_path, &bytes)?;
    if manifest.schema != MANIFEST_SCHEMA {
        return Err(schema::schema_error(
            &manifest_path,
            format!(
                "expected schema `{MANIFEST_SCHEMA}`, found `{}`",
                manifest.schema
            ),
        ));
    }
    let sources_bytes = schema::read_bytes(&root.join(schema::SOURCES_PATH))?;
    let source_ledger_sha256 = schema::sha256_hex(&sources_bytes);
    if manifest.source_ledger_sha256 != source_ledger_sha256 {
        return Err(schema::schema_error(
            &manifest_path,
            "manifest source ledger digest does not match the current sources pin",
        ));
    }
    let selected = manifest
        .catalogs
        .iter()
        .find(|entry| entry.id == catalog)
        .ok_or_else(|| {
            schema::schema_error(
                &manifest_path,
                format!("manifest has no catalog `{catalog}`"),
            )
        })?;
    if selected.identifier_count != selected.identifiers.len() {
        return Err(schema::schema_error(
            &manifest_path,
            format!(
                "catalog `{catalog}` declares {} identifiers but carries {}",
                selected.identifier_count,
                selected.identifiers.len()
            ),
        ));
    }
    let identifiers_sha256 = schema::identifiers_sha256(&selected.identifiers);
    if selected.identifiers_sha256 != identifiers_sha256 {
        return Err(schema::schema_error(
            &manifest_path,
            format!("catalog `{catalog}` identifier digest does not match its list"),
        ));
    }
    for pair in selected.identifiers.windows(2) {
        if pair[0] >= pair[1] {
            return Err(schema::schema_error(
                &manifest_path,
                format!("catalog `{catalog}` identifiers are not strictly increasing"),
            ));
        }
    }
    Ok(CatalogManifest {
        catalog: catalog.to_owned(),
        identifiers: selected.identifiers.clone(),
        manifest_path,
        manifest_sha256,
        source_ledger_sha256,
        identifiers_sha256,
    })
}

/// One exact obligation: canonical lane key plus its declared observables.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LogicalObligation {
    pub key: ObligationKey,
    pub observables: BTreeSet<String>,
}

/// Converts every logical identifier of the catalog into an exact
/// obligation key and declared observable set, in canonical sorted order.
pub fn materialize_obligations(
    catalog: &str,
    identifiers: &[String],
    runner: SuiteRunner,
    platform: &str,
) -> Result<Vec<LogicalObligation>> {
    require_token("obligation platform", platform)?;
    if !allowed_runners(catalog)?.contains(&runner) {
        return Err(VerificationError::new(
            ErrorCode::Schema,
            format!(
                "runner `{}` is not workflow-declared for catalog `{catalog}`",
                runner.as_str()
            ),
        ));
    }
    let mode = runner.execution_mode();
    let mut obligations = identifiers
        .iter()
        .map(|identifier| logical_obligation(catalog, identifier, mode, platform))
        .collect::<Result<Vec<_>>>()?;
    obligations.sort_by(|left, right| left.key.cmp(&right.key));
    validate_catalog(
        &obligations
            .iter()
            .map(|entry| entry.key.clone())
            .collect::<Vec<_>>(),
    )?;
    Ok(obligations)
}

/// The lane key that proves one manifest identifier in `mode`,
/// with its declared observables. This is the one mapping between the two
/// names of an obligation: receipts carry the key, the manifest the identifier.
pub(crate) fn logical_obligation(
    catalog: &str,
    identifier: &str,
    mode: crate::shard::ExecutionMode,
    platform: &str,
) -> Result<LogicalObligation> {
    if FORMAL_CATALOGS.contains(&catalog) {
        let proof = formal_obligation(catalog, identifier)?;
        if proof.key().mode() != mode {
            return Err(VerificationError::new(
                ErrorCode::Schema,
                format!("mode `{mode:?}` does not match the proof key for `{catalog}`"),
            ));
        }
        return Ok(LogicalObligation {
            key: proof.key().clone(),
            observables: BTreeSet::from([PROOF_OBSERVABLE.to_owned()]),
        });
    }

    let reject = || {
        VerificationError::new(
            ErrorCode::Schema,
            format!("catalog `{catalog}` has a malformed logical identifier `{identifier}`"),
        )
    };
    if !matches!(catalog, schema::TYPESCRIPT_RELEASE | "test262") {
        return Err(reject());
    }
    let (path, configuration) = identifier.split_once('#').ok_or_else(reject)?;
    let (authority, case) = path.split_once('/').ok_or_else(reject)?;
    let (config, observable) = configuration.split_once('#').ok_or_else(reject)?;
    if case.is_empty() || config.is_empty() || observable.is_empty() || observable.contains('#') {
        return Err(reject());
    }
    if authority != catalog {
        return Err(VerificationError::new(
            ErrorCode::Schema,
            format!("logical identifier `{identifier}` does not name the `{catalog}` authority"),
        ));
    }
    Ok(LogicalObligation {
        key: ObligationKey::new(catalog, case, configuration, mode, platform)?,
        observables: BTreeSet::from([observable.to_owned()]),
    })
}

/// The modes every identifier of `catalog` must be proven in: one per runner
/// the catalog declares.
pub(crate) fn required_modes(catalog: &str) -> Result<Vec<crate::shard::ExecutionMode>> {
    Ok(allowed_runners(catalog)?
        .iter()
        .map(|runner| runner.execution_mode())
        .collect())
}

fn load_locked_policies(
    root: &Path,
    catalog: &CatalogManifest,
    runner: SuiteRunner,
    platform: &str,
) -> Result<BTreeMap<ObligationKey, LockedPolicy>> {
    if FORMAL_CATALOGS.contains(&catalog.catalog.as_str()) {
        let path = root
            .join(schema::CLASSIFICATION_DIR)
            .join(format!("{}.toml", catalog.catalog));
        return match fs::symlink_metadata(&path) {
            Ok(_) => Err(VerificationError::new(
                ErrorCode::SetMismatch,
                format!("formal proofs cannot use policy {}", path.display()),
            )),
            Err(error) if error.kind() == io::ErrorKind::NotFound => Ok(BTreeMap::new()),
            Err(error) => Err(io_path(&path, error)),
        };
    }
    let mut policies = BTreeMap::new();
    for (id, policy) in
        classification::catalog_policies(root, &catalog.catalog, &catalog.identifiers)?
    {
        let obligation =
            logical_obligation(&catalog.catalog, &id, runner.execution_mode(), platform)?;
        if policies.insert(obligation.key, policy).is_some() {
            return Err(VerificationError::new(
                ErrorCode::Duplicate,
                format!("duplicate policy key `{id}`"),
            ));
        }
    }
    Ok(policies)
}

/// Executor backing: an internal adapter, an injected lane worker, or a typed
/// unavailable adapter. An unavailable adapter is evidence, not a suite abort.
enum SuiteAdapter {
    External(Box<dyn LaneExecutor>),
    Missing(String),
}

/// The environment variable naming one runner's out-of-process lane worker.
fn lane_adapter_variable(runner: SuiteRunner) -> String {
    format!(
        "BAMTS_SUITE_{}_ADAPTER",
        runner.as_str().to_ascii_uppercase().replace('-', "_")
    )
}

/// Resolves one runner's configured lane worker. The single resolution rule
/// shared by capture and by binding computation: two copies could drift, and
/// a receipt would then content-address a binary the verifier never resolved.
/// A relative path resolves against `root`; a path naming no file is unset.
fn lane_program(root: &Path, runner: SuiteRunner) -> Option<PathBuf> {
    let configured =
        std::env::var_os(lane_adapter_variable(runner)).filter(|value| !value.is_empty())?;
    let program = PathBuf::from(configured);
    let program = if program.is_absolute() {
        program
    } else {
        root.join(program)
    };
    program.is_file().then_some(program)
}

impl SuiteAdapter {
    fn build(root: &Path, _catalog: &str, runner: SuiteRunner) -> Result<Self> {
        let variable = lane_adapter_variable(runner);
        let Some(configured) = std::env::var_os(&variable).filter(|value| !value.is_empty()) else {
            return Ok(Self::Missing(format!(
                "runner `{}` has no registered adapter; set `{variable}` to an explicit lane-worker executable",
                runner.as_str()
            )));
        };
        let Some(program) = lane_program(root, runner) else {
            let attempted = PathBuf::from(configured);
            let attempted = if attempted.is_absolute() {
                attempted
            } else {
                root.join(attempted)
            };
            return Ok(Self::Missing(format!(
                "runner `{}` adapter `{}` is not a file",
                runner.as_str(),
                attempted.display()
            )));
        };
        let work_dir = root.join("target/suite-lanes");
        // The compiler worker serves many requests from one process, so it
        // authenticates and parses the snapshot once instead of once per case.
        // The other lane workers answer one request per process.
        let executor: Box<dyn LaneExecutor> = if runner == SuiteRunner::Compiler {
            Box::new(
                ServingExecutor::new(program, Vec::new(), root, work_dir)
                    .with_max_output_bytes(PROBE_OUTPUT_BYTES),
            )
        } else {
            Box::new(
                ProcessExecutor::new(program, Vec::new(), root, work_dir)
                    .with_max_output_bytes(PROBE_OUTPUT_BYTES),
            )
        };
        Ok(Self::External(executor))
    }
}

struct SuiteExecutor {
    adapter: SuiteAdapter,
    policies: BTreeMap<ObligationKey, LockedPolicy>,
    binding: LaneBinding,
}

impl SuiteExecutor {
    fn observe(&mut self, id: u64, obligation: &LogicalObligation) -> Result<EvidenceRow> {
        let key = &obligation.key;
        let argv = vec![
            "bamts-verification::suite::worker".to_owned(),
            key.to_string(),
        ];
        let cwd = WorkingDirectoryPolicy::RepositoryRoot;
        let obs = &obligation.observables;
        if let Some(policy) = self.policies.get(key) {
            let facet = obs.first().ok_or_else(|| {
                VerificationError::new(ErrorCode::Schema, format!("missing observable for `{key}`"))
            })?;
            if policy.state.is_pass() || obs.len() != 1 {
                return Err(VerificationError::new(
                    ErrorCode::Schema,
                    format!("invalid policy for `{key}`"),
                ));
            }
            let artifacts = BTreeMap::from([(facet.clone(), policy.evidence_sha256.clone())]);
            return EvidenceRow::new(
                key.clone(),
                argv,
                cwd,
                obs.clone(),
                artifacts,
                policy.state,
                0,
                policy.detail(),
            );
        }
        let executor = match &mut self.adapter {
            SuiteAdapter::External(executor) => executor,
            SuiteAdapter::Missing(detail) => {
                return EvidenceRow::new(
                    key.clone(),
                    argv,
                    cwd,
                    obs.clone(),
                    BTreeMap::new(),
                    crate::evidence::TerminalState::BlockingFail,
                    0,
                    detail.clone(),
                );
            }
        };
        let request = LaneRequest::new(
            self.binding.clone(),
            id,
            key.clone(),
            obs.clone(),
            argv,
            cwd,
            CASE_TIMEOUT_MS,
        )?;
        let process = executor
            .run(&request)
            .unwrap_or_else(|error| LaneProcessResult {
                observation: ProcessObservation::Exited { code: 1 },
                response_body: None,
                duration_ms: 0,
                detail: error.to_string(),
            });
        let row = derive_row(&request, process)?;
        classification::validate_policy_row(None, &row)?;
        Ok(row)
    }
}

/// Runs one catalog shard and publishes a strict current receipt.
///
/// Abort error (manifest, adapter, digests, writer) leaves no receipt
/// behind; per-obligation blocking outcomes never abort the loop.
/// The requested platform, or the host's when none is given.
fn canonical_platform(requested: &str) -> Result<String> {
    let platform = if requested.is_empty() {
        bamts_platform::host_triple()
    } else {
        requested.to_owned()
    };
    if platform.trim() != platform || platform.is_empty() {
        return Err(VerificationError::new(
            ErrorCode::Usage,
            "suite platform must be a nonempty canonical token",
        ));
    }
    Ok(platform)
}

/// A fresh run identity; the compiler lane also binds the verified snapshot.
fn fresh_lane_binding(root: &Path, runner: SuiteRunner) -> Result<LaneBinding> {
    let run = LaneBinding::fresh()?;
    if runner == SuiteRunner::Compiler {
        let verified = verify_snapshot(&root.join(DEFAULT_SNAPSHOT_REL))?;
        verified.bind_compiler_lane(run)
    } else {
        Ok(run)
    }
}

pub fn run_suite(root: &Path, request: &SuiteRunRequest) -> Result<SuiteReport> {
    let runner = resolve_runner(&request.catalog, &request.runner)?;
    let platform = canonical_platform(&request.platform)?;
    let catalog = load_catalog_manifest(root, &request.catalog)?;
    let obligations =
        materialize_obligations(&request.catalog, &catalog.identifiers, runner, &platform)?;
    let policies = load_locked_policies(root, &catalog, runner, &platform)?;
    let adapter = SuiteAdapter::build(root, &request.catalog, runner)?;
    let keys: Vec<ObligationKey> = obligations.iter().map(|entry| entry.key.clone()).collect();
    let shard = ShardIdentity::plan(request.shard, &keys)?;
    let binding = current_run_binding(root, &request.catalog)?;
    let header = EvidenceHeader::new(shard.clone(), binding, request.execution.clone())?;
    let members: Vec<usize> = request.shard.member_indices(keys.len()).collect();
    let lane_binding = fresh_lane_binding(root, runner)?;

    let executor = SuiteExecutor {
        adapter,
        policies,
        binding: lane_binding,
    };
    let temp = temp_sibling(&request.receipt);
    if let Some(parent) = request
        .receipt
        .parent()
        .filter(|parent| !parent.as_os_str().is_empty())
    {
        fs::create_dir_all(parent).map_err(|error| io_path(parent, error))?;
    }
    let mut states: BTreeMap<String, usize> = BTreeMap::new();
    let outcome = (|| {
        let file = File::create(&temp).map_err(|error| io_path(&temp, error))?;
        let mut writer = EvidenceWriter::new(BufWriter::new(file), header)?;
        let mut executor = executor;
        for (id, index) in (1..).zip(&members) {
            let obligation = &obligations[*index];
            let row = executor.observe(id, obligation)?;
            *states.entry(row.state().as_str().to_owned()).or_default() += 1;
            writer.write_row(&row)?;
        }
        writer.finish()?;
        fsync::sync_file(&temp).map_err(|error| io_path(&temp, error))
    })();
    match outcome {
        Ok(()) => {
            fs::rename(&temp, &request.receipt)
                .map_err(|error| io_path(&request.receipt, error))?;
            Ok(SuiteReport {
                catalog: request.catalog.clone(),
                runner: runner.as_str().to_owned(),
                platform: keys[0].platform().to_owned(),
                obligations: keys.len(),
                rows: members.len(),
                states,
                obligation_set_digest: shard.obligation_set_digest().to_owned(),
                out: request.receipt.clone(),
                shard: request.shard,
                documents: 0,
            })
        }
        Err(error) => {
            let _ = fs::remove_file(&temp);
            Err(error)
        }
    }
}

/// Which baseline rows a recount reruns: one failure family plus a passing
/// guard sample, or every passing row in one case directory.
///
/// The enum keeps the two modes exclusive: a request names a family or a
/// directory, never both and never neither.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SuiteRecountSelector {
    /// Rerun the rows of one failure family, plus `guard` evenly spaced
    /// passing rows. A family holds only failing rows, so these are the
    /// rows a fix can regress.
    Family { family: String, guard: usize },
    /// Rerun every baseline `PASS` row in one case directory, with no
    /// sampling and no guard.
    Directory { directory: String },
}

/// Reruns the obligations of one failure family named by an earlier receipt,
/// or every passing row of one case directory.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SuiteRecountRequest {
    pub catalog: String,
    pub runner: String,
    pub baseline: PathBuf,
    pub selector: SuiteRecountSelector,
}

/// The rerun rows before and after, in baseline order: the family then the
/// passing guard sample, or every passing row of the directory.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SuiteRecount {
    pub before: Vec<ReportRow>,
    pub after: Vec<ReportRow>,
}

/// `count` of `rows`, spread evenly so a sample reaches every part of a catalog
/// and the same receipt always gives the same sample.
fn evenly_spaced(rows: Vec<ReportRow>, count: usize) -> Vec<ReportRow> {
    let total = rows.len();
    if count >= total {
        return rows;
    }
    rows.into_iter()
        .enumerate()
        .filter(|(index, _)| (index + 1) * count / total != index * count / total)
        .map(|(_, row)| row)
        .collect()
}

/// Canonicalizes a `--directory` selector. One trailing `/` is stripped;
/// everything else must already be canonical. Matching is a byte prefix on
/// `directory + '/'`, so `Foo` never matches `FooBar`. Segments are never
/// resolved through the host filesystem: absolute paths, `.`/`..` segments,
/// empty segments, and `\` separators are rejected. Comparison stays
/// case-sensitive.
pub fn normalize_recount_directory(raw: &str) -> Result<String> {
    if raw.contains('\\') {
        return Err(VerificationError::new(
            ErrorCode::Usage,
            "suite recount `--directory` must be a canonical case directory like \
             `compiler/tests/cases/compiler`, not a host path",
        ));
    }
    let canonical = raw.strip_suffix('/').unwrap_or(raw);
    let well_formed = !canonical.is_empty()
        && !canonical.starts_with('/')
        && canonical
            .split('/')
            .all(|segment| !segment.is_empty() && segment != "." && segment != "..");
    if !well_formed {
        return Err(VerificationError::new(
            ErrorCode::Usage,
            "suite recount `--directory` must be a canonical case directory like \
             `compiler/tests/cases/compiler`, not a host path",
        ));
    }
    Ok(canonical.to_owned())
}

/// Every baseline `PASS` row whose case sits under `directory`: a byte
/// prefix on `directory + '/'`, so a sibling like `FooBar` never matches
/// `Foo`.
fn select_directory_rows(rows: Vec<ReportRow>, directory: &str) -> Vec<ReportRow> {
    let prefix = format!("{directory}/");
    rows.into_iter()
        .filter(|row| row.state().is_pass() && row.key().case().starts_with(&prefix))
        .collect()
}

fn checked_baseline(
    row: &EvidenceRow,
    obligations: &[LogicalObligation],
    policies: &BTreeMap<ObligationKey, LockedPolicy>,
) -> Result<ReportRow> {
    let index = obligations
        .binary_search_by(|entry| entry.key.cmp(row.key()))
        .map_err(|_| {
            VerificationError::new(
                ErrorCode::SetMismatch,
                format!("the catalog does not contain `{}`", row.key()),
            )
        })?;
    if row.observables() != &obligations[index].observables {
        return Err(VerificationError::new(
            ErrorCode::SetMismatch,
            format!("baseline row `{}` has an unbound facet", row.key()),
        ));
    }
    classification::validate_policy_row(policies.get(row.key()), row)?;
    Ok(ReportRow::from_evidence(row))
}

/// Reruns the selected rows on the platform the baseline recorded: the rows
/// of `family` plus a sample of the passing rows, or every passing row of
/// `directory`.
///
/// This answers one question for a repair loop: did the fix convert rows and
/// regress none. Only a full sweep proves none regressed; the sample catches a
/// broad regression between sweeps. It writes no receipt. Every state comes from
/// the same lane executor and `derive_row` as a sweep, so a rerun cannot mint a
/// `PASS` that a sweep could not.
pub fn recount_suite(root: &Path, request: &SuiteRecountRequest) -> Result<SuiteRecount> {
    let runner = resolve_runner(&request.catalog, &request.runner)?;
    let mut reader = EvidenceReader::open(&request.baseline)?;
    let first = reader
        .next_row()?
        .ok_or_else(|| VerificationError::new(ErrorCode::Schema, "empty baseline"))?;
    let platform = canonical_platform(first.key().platform())?;
    let catalog = load_catalog_manifest(root, &request.catalog)?;
    let obligations =
        materialize_obligations(&request.catalog, &catalog.identifiers, runner, &platform)?;
    let policies = load_locked_policies(root, &catalog, runner, &platform)?;
    let mut rows = vec![checked_baseline(&first, &obligations, &policies)?];
    while let Some(row) = reader.next_row()? {
        rows.push(checked_baseline(&row, &obligations, &policies)?);
    }
    reader.finish()?;
    let before = match &request.selector {
        SuiteRecountSelector::Family { family, guard } => {
            let (mut selected, others): (Vec<_>, Vec<_>) = rows
                .into_iter()
                .partition(|row| row.family().as_deref() == Some(family.as_str()));
            if selected.is_empty() {
                return Err(VerificationError::new(
                    ErrorCode::Usage,
                    format!(
                        "{}: no row belongs to family `{family}`",
                        request.baseline.display()
                    ),
                ));
            }
            let passing = others
                .into_iter()
                .filter(|row| row.state().is_pass())
                .collect();
            selected.extend(evenly_spaced(passing, *guard));
            selected
        }
        SuiteRecountSelector::Directory { directory } => {
            let directory = normalize_recount_directory(directory)?;
            let selected = select_directory_rows(rows, &directory);
            if selected.is_empty() {
                return Err(VerificationError::new(
                    ErrorCode::Usage,
                    format!(
                        "{}: no baseline row is a PASS in directory `{directory}`",
                        request.baseline.display()
                    ),
                ));
            }
            selected
        }
    };
    let adapter = SuiteAdapter::build(root, &request.catalog, runner)?;
    let lane_binding = fresh_lane_binding(root, runner)?;
    let mut executor = SuiteExecutor {
        adapter,
        policies,
        binding: lane_binding,
    };
    let mut after = Vec::with_capacity(before.len());
    for (id, row) in (1..).zip(&before) {
        // The catalog is strictly increasing by key, so a search finds the row.
        let index = obligations
            .binary_search_by(|entry| entry.key.cmp(row.key()))
            .expect("checked_baseline validated all keys in this immutable catalog");
        let obligation = &obligations[index];
        let row = executor.observe(id, obligation)?;
        after.push(ReportRow::from_evidence(&row));
    }
    Ok(SuiteRecount { before, after })
}

/// Merges every shard document below `receipts_root` for the catalog.
///
/// Discovery is bounded and rejects wrong catalog, mixed runner/platform,
/// stale or wrong shard identities, mixed run bindings, and empty receipts.
/// The ordered interleave is staged by `stage_shards`, which keeps one
/// live row per shard and rejects missing/extra/duplicate rows.
pub fn merge_suite(root: &Path, request: &SuiteMergeRequest) -> Result<SuiteReport> {
    let catalog = request.catalog.as_str();
    let receipts_root = request.receipts.as_path();
    let out = request.out.as_path();
    let mode = request.publish;
    let _ = allowed_runners(catalog)?;
    let mut paths = Vec::new();
    discover_jsonl(receipts_root, &mut paths)?;
    paths.sort();
    if paths.is_empty() {
        return Err(VerificationError::new(
            ErrorCode::Io,
            format!(
                "{}: no `.jsonl` receipts found below the receipts root",
                receipts_root.display()
            ),
        ));
    }

    struct ShardProbe {
        path: PathBuf,
        header: EvidenceHeader,
        first_row: EvidenceRow,
    }

    let mut probes: Vec<ShardProbe> = Vec::new();
    for path in &paths {
        let mut reader = EvidenceReader::open(path)?;
        let Some(first_row) = reader.next_row()? else {
            return Err(VerificationError::new(
                ErrorCode::Schema,
                format!("{}: receipt carries no obligation rows", path.display()),
            ));
        };
        if first_row.key().catalog() != catalog {
            admit_merge_row(&first_row, first_row.key())?;
            while let Some(row) = reader.next_row()? {
                admit_merge_row(&row, first_row.key())?;
            }
            reader.finish()?;
            continue;
        }
        probes.push(ShardProbe {
            path: path.clone(),
            header: reader.header().clone(),
            first_row,
        });
    }
    if probes.is_empty() {
        return Err(VerificationError::new(
            ErrorCode::Schema,
            format!(
                "{}: no receipts for catalog `{catalog}`",
                receipts_root.display()
            ),
        ));
    }

    let modes: BTreeSet<crate::shard::ExecutionMode> = probes
        .iter()
        .map(|probe| probe.first_row.key().mode())
        .collect();
    let platforms: BTreeSet<String> = probes
        .iter()
        .map(|probe| probe.first_row.key().platform().to_owned())
        .collect();
    if modes.len() != 1 || platforms.len() != 1 {
        return Err(VerificationError::new(
            ErrorCode::SetMismatch,
            format!(
                "receipts for catalog `{catalog}` mix runner modes or platforms ({modes:?}, {platforms:?})"
            ),
        ));
    }
    let mode_value = *modes.iter().next().expect("nonempty mode set");
    let platform = platforms.iter().next().expect("nonempty platform set");
    let runner = runner_for_mode(catalog, mode_value).ok_or_else(|| {
        VerificationError::new(
            ErrorCode::Schema,
            format!(
                "receipts bind runner mode `{mode_value:?}` for catalog `{catalog}`, which no workflow declares"
            ),
        )
    })?;

    let binding = probes[0].header.binding().clone();
    for probe in &probes[1..] {
        if binding != *probe.header.binding() {
            return Err(VerificationError::new(
                ErrorCode::Digest,
                format!(
                    "{}: run binding differs from sibling shard receipts (mixed authority, candidate, or harness digests)",
                    probe.path.display()
                ),
            ));
        }
    }

    let manifest = load_catalog_manifest(root, catalog)?;
    let obligations = materialize_obligations(catalog, &manifest.identifiers, runner, platform)?;
    let policies = load_locked_policies(root, &manifest, runner, platform)?;
    let current_binding = current_run_binding(root, catalog)?;
    if binding != current_binding {
        return Err(VerificationError::new(
            ErrorCode::Digest,
            "shard receipts are stale for the current authority, candidate, or harness binding",
        ));
    }
    let keys: Vec<ObligationKey> = obligations.iter().map(|entry| entry.key.clone()).collect();
    let mut shard_count = None;
    let mut shard_indices = BTreeSet::new();
    for probe in &probes {
        let spec = probe.header.shard().spec();
        match shard_count {
            None => shard_count = Some(spec.count()),
            Some(count) if count != spec.count() => {
                return Err(VerificationError::new(
                    ErrorCode::SetMismatch,
                    "shard receipts do not share one matrix count",
                ));
            }
            Some(_) => {}
        }
        if !shard_indices.insert(spec.index()) {
            return Err(VerificationError::new(
                ErrorCode::Duplicate,
                format!("duplicate shard index {}", spec.index()),
            ));
        }
        let expected = ShardIdentity::plan(spec, &keys)?;
        if expected != *probe.header.shard() {
            return Err(VerificationError::new(
                ErrorCode::SetMismatch,
                format!(
                    "{}: shard identity is stale or foreign to the current catalog `{catalog}`",
                    probe.path.display()
                ),
            ));
        }
    }
    let count = shard_count.expect("nonempty probes have a count");
    if probes.len() != count as usize || shard_indices.len() != count as usize {
        return Err(VerificationError::new(
            ErrorCode::SetMismatch,
            "merge requires every shard index exactly once",
        ));
    }

    let shard_paths: Vec<PathBuf> = probes.iter().map(|probe| probe.path.clone()).collect();
    let staged = stage_shards(&shard_paths, &keys, out)?;

    let mut reader = staged.open()?;
    if *reader.header().binding() != current_binding {
        return Err(VerificationError::new(
            ErrorCode::Digest,
            "staged merge run binding differs from the current binding",
        ));
    }
    if reader.header().execution() != probes[0].header.execution() {
        return Err(VerificationError::new(
            ErrorCode::Digest,
            "staged merge execution binding differs from the probed shard execution",
        ));
    }
    let mut states: BTreeMap<String, usize> = BTreeMap::new();
    for (index, obligation) in obligations.iter().enumerate() {
        let Some(row) = reader.next_row()? else {
            return Err(VerificationError::new(
                ErrorCode::SetMismatch,
                format!(
                    "staged merge is missing row {index} for `{}`",
                    obligation.key
                ),
            ));
        };
        if row.key() != &obligation.key {
            return Err(VerificationError::new(
                ErrorCode::SetMismatch,
                format!(
                    "staged merge row {index} is `{}`, expected `{}`",
                    row.key(),
                    obligation.key
                ),
            ));
        }
        if row.observables() != &obligation.observables {
            return Err(VerificationError::new(
                ErrorCode::SetMismatch,
                format!(
                    "staged merge row `{}` observables {:?} do not equal the declared observables {:?}",
                    row.key(),
                    row.observables(),
                    obligation.observables
                ),
            ));
        }
        classification::validate_policy_row(policies.get(row.key()), &row)?;
        *states.entry(row.state().as_str().to_owned()).or_default() += 1;
    }
    let footer = reader.finish()?;
    if footer.row_count() != keys.len() {
        return Err(VerificationError::new(
            ErrorCode::SetMismatch,
            format!(
                "merged receipt records {} rows for a catalog of {}",
                footer.row_count(),
                keys.len()
            ),
        ));
    }
    let obligation_set_digest = footer.obligation_set_digest().to_owned();
    let platform = keys[0].platform().to_owned();
    staged.publish(mode)?;
    Ok(SuiteReport {
        catalog: catalog.to_owned(),
        runner: runner.as_str().to_owned(),
        platform,
        obligations: keys.len(),
        rows: footer.row_count(),
        states,
        obligation_set_digest,
        out: out.to_path_buf(),
        shard: ShardSpec::unsharded(),
        documents: shard_paths.len(),
    })
}

/// Authority directories under `target/authority` that this catalog reads.
fn authority_dirs(catalog: &str) -> &'static [&'static str] {
    match catalog {
        schema::TYPESCRIPT_RELEASE => &["typescript-7.0.2", "typescript-7.0.2-tests"],
        "test262" => &["test262"],
        _ => &[],
    }
}

#[derive(Debug, Deserialize)]
struct SourceMarker {
    name: String,
    tree_digest: String,
}

/// Binds the locked authority materialization and classification policy.
fn authority_digest(root: &Path, catalog: &str) -> Result<String> {
    let dirs = authority_dirs(catalog);
    let mut records: Vec<(String, String)> = Vec::with_capacity(dirs.len());
    for dir in dirs {
        let marker_path = root
            .join("target")
            .join("authority")
            .join(dir)
            .join(".bamti-source.json");
        let bytes = schema::read_bytes(&marker_path).map_err(|error| {
            VerificationError::new(
                ErrorCode::ToolMissing,
                format!(
                    "authority `{dir}` is not materialized under target/authority ({error}); run `source fetch {dir} --dest target/authority/{dir}` first"
                ),
            )
        })?;
        let marker: SourceMarker = serde_json::from_slice(&bytes).map_err(|error| {
            VerificationError::new(
                ErrorCode::Json,
                format!("{}: invalid source marker: {error}", marker_path.display()),
            )
        })?;
        records.push((marker.name, marker.tree_digest));
    }
    records.sort();
    let mut hasher = Sha256::new();
    for (name, tree_digest) in records {
        hasher.update(name.as_bytes());
        hasher.update([0]);
        hasher.update(tree_digest.as_bytes());
        hasher.update([0x0a]);
    }
    let policy = root
        .join(schema::CLASSIFICATION_DIR)
        .join(format!("{catalog}.toml"));
    hasher.update(b"classification\x00");
    if policy.exists() {
        hasher.update(file_sha256(&policy)?.as_bytes());
    } else {
        hasher.update(schema::sha256_hex(b"").as_bytes());
    }
    hasher.update([0x0a]);
    Ok(schema::sha256_hex(&hasher.finalize()))
}

/// SHA-256 of one file, streamed in 64 KiB chunks.
fn file_sha256(path: &Path) -> Result<String> {
    use std::io::BufReader;
    let file = File::open(path).map_err(|error| {
        VerificationError::new(ErrorCode::Io, format!("{}: {error}", path.display()))
    })?;
    let mut reader = BufReader::with_capacity(64 * 1024, file);
    let mut hasher = Sha256::new();
    let mut buffer = vec![0u8; 64 * 1024];
    loop {
        let read = std::io::Read::read(&mut reader, &mut buffer).map_err(|error| {
            VerificationError::new(ErrorCode::Io, format!("{}: {error}", path.display()))
        })?;
        if read == 0 {
            break;
        }
        hasher.update(&buffer[..read]);
    }
    Ok(schema::sha256_hex(&hasher.finalize()))
}

/// Bounded runtime for host-identity probes.
const PROBE_TIMEOUT: Duration = Duration::from_secs(10);

/// `sha256("bamti-candidate-source/v2\0" + stream)` binds sorted paths,
/// modes, types and object IDs from the committed tree. Only regular blobs
/// at generated ledger, receipt and release-index paths are omitted. Links
/// stay bound as source; parent tree IDs would also bind the omitted files.
///
/// Capture requires a stable `HEAD` tree and matching worktree probes. Each
/// probe checks the release index directly because Git can ignore its path
/// even when a link or directory replaces the generated file.
fn candidate_tree_digest(root: &Path) -> Result<String> {
    let tree = resolve_head_tree(root)?;
    candidate_tree_digest_against(root, &tree)
}

/// Projects one committed tree, already resolved from `HEAD`, through the
/// dirty gate and the digest, and refuses unless `HEAD` still resolves to
/// that same tree once the gate completes. Split from
/// [`candidate_tree_digest`] so tests can replay a capture whose tree was
/// displaced mid-flight.
fn candidate_tree_digest_against(root: &Path, tree: &str) -> Result<String> {
    let status = capture_worktree_status(root)?;
    let listing = git_probe_bounded(
        root,
        &["ls-tree", "-r", "-z", "--full-tree", tree],
        TREE_PROBE_OUTPUT_BYTES,
    )?;
    let records = parse_tree_records(&listing)?;
    refuse_dirty_source(root, &status, &records)?;
    let settled = resolve_head_tree(root)?;
    if settled != tree {
        return Err(VerificationError::new(
            ErrorCode::Digest,
            format!(
                "the candidate snapshot is not coherent; `HEAD` moved from tree {tree} to {settled} during the capture"
            ),
        ));
    }
    let restatus = capture_worktree_status(root)?;
    worktree_status_stable(&status, &restatus)?;
    let mut hasher = Sha256::new();
    hasher.update(CANDIDATE_SOURCE_NAMESPACE);
    hasher.update(b"\x00");
    hasher.update(committed_source_stream(&records));
    Ok(schema::sha256_hex(&hasher.finalize()))
}

#[derive(Debug, PartialEq, Eq)]
struct WorktreeStatus {
    porcelain: Vec<u8>,
    release_index: Option<fs::FileType>,
}

fn capture_worktree_status(root: &Path) -> Result<WorktreeStatus> {
    let porcelain = git_probe(
        root,
        &[
            "-c",
            "core.ignorecase=false",
            "status",
            "--porcelain=v1",
            "-z",
            "--untracked-files=all",
            "--ignore-submodules=none",
        ],
    )?;
    let release_index = crate::rebuild::release_index_kind(root)
        .map_err(|error| io_path(&root.join(RELEASE_INDEX_PATH), error))?;
    Ok(WorktreeStatus {
        porcelain,
        release_index,
    })
}

fn worktree_status_stable(before: &WorktreeStatus, after: &WorktreeStatus) -> Result<()> {
    if before == after {
        return Ok(());
    }
    Err(VerificationError::new(
        ErrorCode::Digest,
        "the candidate snapshot is not coherent; the worktree status changed during the capture",
    ))
}

/// Domain separator of the committed-source projection algorithm. A change
/// to the exclusion policy or to the stream encoding must bump the version.
const CANDIDATE_SOURCE_NAMESPACE: &[u8] = b"bamti-candidate-source/v2";

/// Bounded window for the recursive committed-tree enumeration. The 64-KiB
/// probe window would silently truncate the `ls-tree` listing of any
/// real-world repository, and a truncated enumeration must never feed the
/// digest, so the tree probe uses an explicitly justified larger window:
/// a full recursive listing of a large monorepo stays in the low megabytes,
/// and the boundary still fails closed through `stdout_truncated`.
const TREE_PROBE_OUTPUT_BYTES: usize = 64 << 20;

/// Runs `git` through the bounded corpus process boundary with the default
/// 64-KiB probe window.
fn git_probe(root: &Path, args: &[&str]) -> Result<Vec<u8>> {
    git_probe_bounded(root, args, PROBE_OUTPUT_BYTES)
}

/// Runs `git` through the bounded corpus process boundary, pinned
/// environment included, and refuses any output that outgrew its window: a
/// truncated prefix is a non-answer, never a digest input.
fn git_probe_bounded(root: &Path, args: &[&str], max_output_bytes: usize) -> Result<Vec<u8>> {
    use crate::oracles::{self, ProcessBoundary};
    let invocation = oracles::ProcessInvocation {
        program: PathBuf::from("git"),
        argv: args.iter().map(|arg| (*arg).into()).collect(),
        cwd: root.to_path_buf(),
        environment: oracles::pinned_environment(),
        limits: crate::corpus::OracleLimits {
            timeout: PROBE_TIMEOUT,
            max_output_bytes,
        },
    };
    let outcome = oracles::CorpusProcessBoundary
        .invoke(&invocation)
        .map_err(|error| {
            VerificationError::new(
                ErrorCode::ToolFailed,
                format!("git probe `git {}` failed: {error}", args.join(" ")),
            )
        })?;
    if outcome.stdout_truncated {
        return Err(VerificationError::new(
            ErrorCode::ToolFailed,
            format!(
                "git probe `git {}` output exceeded the bounded {max_output_bytes}-byte window",
                args.join(" ")
            ),
        ));
    }
    if outcome.exit_code != Some(0) {
        return Err(VerificationError::new(
            ErrorCode::ToolFailed,
            format!(
                "git probe `git {}` exited {:?}",
                args.join(" "),
                outcome.exit_code
            ),
        ));
    }
    Ok(outcome.stdout)
}

/// Resolves `HEAD` once to its committed tree ID. An unborn `HEAD`, a
/// malformed object ID, or a failed resolution is a refusal, never an empty
/// projection.
fn resolve_head_tree(root: &Path) -> Result<String> {
    let tree_bytes = git_probe(root, &["rev-parse", "HEAD^{tree}"])?;
    let tree = String::from_utf8_lossy(&tree_bytes).trim().to_owned();
    if !matches!(tree.len(), 40 | 64)
        || !tree
            .bytes()
            .all(|byte| byte.is_ascii_hexdigit() && !byte.is_ascii_uppercase())
    {
        return Err(VerificationError::new(
            ErrorCode::Digest,
            format!("git reported a malformed tree digest `{tree}`"),
        ));
    }
    Ok(tree)
}

/// One committed Git tree entry as `git ls-tree -r -z` enumerates it.
#[derive(Debug, Clone, PartialEq, Eq)]
struct TreeRecord {
    mode: String,
    kind: String,
    object: String,
    path: Vec<u8>,
}

/// Parses the raw `-z` listing. `mode SP kind SP object TAB path NUL` per
/// record; paths are raw bytes and may contain any byte except NUL. Every
/// deviation — a missing tab, an unknown mode or kind, a malformed object ID,
/// an unterminated record — is a refusal, so a truncated or corrupted
/// listing can never contribute a partial projection.
fn parse_tree_records(listing: &[u8]) -> Result<Vec<TreeRecord>> {
    let malformed = |detail: String| {
        VerificationError::new(
            ErrorCode::ToolFailed,
            format!("git ls-tree enumeration is malformed: {detail}"),
        )
    };
    let mut records = Vec::new();
    let mut rest = listing;
    while !rest.is_empty() {
        let Some(tab) = rest.iter().position(|byte| *byte == b'\t') else {
            return Err(malformed("record has no path separator".to_owned()));
        };
        let meta = std::str::from_utf8(&rest[..tab])
            .map_err(|_| malformed("record metadata is not UTF-8".to_owned()))?;
        let mut fields = meta.split(' ');
        let (mode, kind, object) =
            match (fields.next(), fields.next(), fields.next(), fields.next()) {
                (Some(mode), Some(kind), Some(object), None) => (mode, kind, object),
                _ => {
                    return Err(malformed(format!(
                        "record metadata `{meta}` is not three fields"
                    )));
                }
            };
        if !matches!(
            (mode, kind),
            ("100644" | "100755" | "120000", "blob") | ("160000", "commit")
        ) {
            return Err(malformed(format!("invalid mode/type pair `{mode} {kind}`")));
        }
        if !matches!(object.len(), 40 | 64)
            || !object
                .bytes()
                .all(|byte| byte.is_ascii_hexdigit() && !byte.is_ascii_uppercase())
        {
            return Err(malformed(format!("record object `{object}` is malformed")));
        }
        let path_bytes = &rest[tab + 1..];
        let Some(nul) = path_bytes.iter().position(|byte| *byte == b'\0') else {
            return Err(malformed("record path is not NUL-terminated".to_owned()));
        };
        if nul == 0 {
            return Err(malformed("record path is empty".to_owned()));
        }
        records.push(TreeRecord {
            mode: mode.to_owned(),
            kind: kind.to_owned(),
            object: object.to_owned(),
            path: path_bytes[..nul].to_vec(),
        });
        rest = &path_bytes[nul + 1..];
    }
    Ok(records)
}

/// Encodes the deterministic committed-source stream: every record except
/// exact generated run outputs, sorted by exact path bytes (then mode and
/// object for a total order), each contributing
/// `mode SP kind SP object TAB path NUL`. Exclusion applies only to regular
/// blobs; a symlink or submodule at an output path stays in the stream.
fn committed_source_stream(records: &[TreeRecord]) -> Vec<u8> {
    let mut retained: Vec<&TreeRecord> = records
        .iter()
        .filter(|record| {
            !(record.kind == "blob"
                && matches!(record.mode.as_str(), "100644" | "100755")
                && crate::rebuild::is_generated_run_output(&record.path))
        })
        .collect();
    retained.sort_by(|left, right| {
        (&left.path, &left.mode, &left.object).cmp(&(&right.path, &right.mode, &right.object))
    });
    let mut stream = Vec::new();
    for record in retained {
        stream.extend_from_slice(record.mode.as_bytes());
        stream.push(b' ');
        stream.extend_from_slice(record.kind.as_bytes());
        stream.push(b' ');
        stream.extend_from_slice(record.object.as_bytes());
        stream.push(b'\t');
        stream.extend_from_slice(&record.path);
        stream.push(b'\0');
    }
    stream
}

/// One `git status --porcelain=v1 -z` record: the XY state pair plus one
/// raw path (and the original path of a rename or copy).
#[derive(Debug, Clone, PartialEq, Eq)]
struct StatusRecord {
    index_state: u8,
    worktree_state: u8,
    path: Vec<u8>,
    orig_path: Option<Vec<u8>>,
}

impl StatusRecord {
    /// The closed unmerged vocabulary. `DD` (both deleted) and `AA`
    /// (both added) carry no `U`, so they are matched explicitly.
    fn is_unmerged(&self) -> bool {
        matches!(
            (self.index_state, self.worktree_state),
            (b'D', b'D') | (b'A', b'A')
        ) || self.index_state == b'U'
            || self.worktree_state == b'U'
    }

    /// Whether the record takes the path out of the worktree, in which case
    /// no worktree file kind can be observed.
    fn removes_from_worktree(&self) -> bool {
        self.index_state == b'D' || self.worktree_state == b'D'
    }
}

/// Parses the raw `-z` status: `XY SP path NUL` per record, and rename/copy
/// records carry the original path as one further NUL-delimited field. Any
/// deviation — a short record, a missing state separator, an empty path, a
/// record that is not NUL-terminated — is a refusal.
fn parse_status_records(status: &[u8]) -> Result<Vec<StatusRecord>> {
    let malformed = |detail: String| {
        VerificationError::new(
            ErrorCode::ToolFailed,
            format!("git status enumeration is malformed: {detail}"),
        )
    };
    let mut records = Vec::new();
    let mut rest = status;
    while !rest.is_empty() {
        if rest.len() < 4 || rest[2] != b' ' {
            return Err(malformed("record is shorter than `XY SP path`".to_owned()));
        }
        let (index_state, worktree_state) = (rest[0], rest[1]);
        if !matches!(
            index_state,
            b' ' | b'M' | b'T' | b'A' | b'D' | b'R' | b'C' | b'U' | b'?'
        ) || !matches!(
            worktree_state,
            b' ' | b'M' | b'T' | b'A' | b'D' | b'R' | b'C' | b'U' | b'?'
        ) || ((index_state == b'?') != (worktree_state == b'?'))
            || (index_state == b' ' && worktree_state == b' ')
        {
            return Err(malformed("invalid status state pair".to_owned()));
        }
        let path_bytes = &rest[3..];
        let Some(nul) = path_bytes.iter().position(|byte| *byte == b'\0') else {
            return Err(malformed("record path is not NUL-terminated".to_owned()));
        };
        let path = path_bytes[..nul].to_vec();
        rest = &path_bytes[nul + 1..];
        let orig_path =
            if matches!(index_state, b'R' | b'C') || matches!(worktree_state, b'R' | b'C') {
                let Some(nul) = rest.iter().position(|byte| *byte == b'\0') else {
                    return Err(malformed("rename record has no original path".to_owned()));
                };
                let orig_path = rest[..nul].to_vec();
                rest = &rest[nul + 1..];
                if orig_path.is_empty() {
                    return Err(malformed(
                        "rename record has an empty original path".to_owned(),
                    ));
                }
                Some(orig_path)
            } else {
                None
            };
        if path.is_empty() {
            return Err(malformed("record path is empty".to_owned()));
        }
        records.push(StatusRecord {
            index_state,
            worktree_state,
            path,
            orig_path,
        });
    }
    Ok(records)
}

/// Addresses one raw Git path against the repository root. On Unix the bytes
/// pass through exactly.
#[cfg(unix)]
fn worktree_path(root: &Path, path: &[u8]) -> Result<PathBuf> {
    use std::os::unix::ffi::OsStrExt;
    Ok(root.join(std::ffi::OsStr::from_bytes(path)))
}

#[cfg(not(unix))]
fn worktree_path(root: &Path, path: &[u8]) -> Result<PathBuf> {
    let text = std::str::from_utf8(path).map_err(|_| {
        VerificationError::new(
            ErrorCode::Schema,
            "non-UTF-8 Git path cannot be addressed on this platform",
        )
    })?;
    Ok(root.join(text))
}

fn dirty_source(detail: String) -> VerificationError {
    VerificationError::new(
        ErrorCode::Schema,
        format!("candidate tree is dirty; a v2 receipt requires a clean committed tree: {detail}"),
    )
}

/// The dirty gate. Mirrors the exact generated-output policy of the
/// committed-source projection: every status record must name only generated
/// run outputs, unmerged records are refused even at output names, a rename
/// or copy is refused when either end leaves the output boundary, and an
/// untracked or modified output is tolerated only while the worktree entry
/// is a regular file. Existing HEAD and index entries must also be regular:
/// deleting or replacing a source-bound symlink is still a source change.
fn refuse_dirty_source(
    root: &Path,
    status: &WorktreeStatus,
    committed: &[TreeRecord],
) -> Result<()> {
    if let Some(kind) = status.release_index
        && !kind.is_file()
        && !committed.iter().any(|entry| {
            let suffix = entry.path.strip_prefix(RELEASE_INDEX_PATH.as_bytes());
            match (suffix, entry.mode.as_str()) {
                (Some([]), "120000") => kind.is_symlink(),
                (Some([]), "160000") | (Some([b'/', _, ..]), _) => kind.is_dir(),
                _ => false,
            }
        })
    {
        return Err(dirty_source(format!(
            "`{RELEASE_INDEX_PATH}` is not a regular generated file"
        )));
    }
    let changes = parse_status_records(&status.porcelain)?;
    if changes.is_empty() {
        return Ok(());
    }
    let index = git_probe_bounded(
        root,
        &["ls-files", "--stage", "-z"],
        TREE_PROBE_OUTPUT_BYTES,
    )?;
    let mut index_modes = BTreeMap::new();
    for entry in index
        .split(|byte| *byte == 0)
        .filter(|entry| !entry.is_empty())
    {
        let Some((metadata, path)) = entry
            .iter()
            .position(|byte| *byte == b'\t')
            .map(|tab| entry.split_at(tab))
        else {
            return Err(dirty_source("malformed index enumeration".to_owned()));
        };
        let fields: Vec<_> = metadata.split(|byte| *byte == b' ').collect();
        if fields.len() != 3 || fields.last().copied() != Some(b"0".as_slice()) {
            return Err(dirty_source("unmerged or malformed index".to_owned()));
        }
        let mode = fields.first().copied().unwrap_or_default();
        index_modes.insert(path.strip_prefix(b"\t").unwrap_or_default(), mode);
    }
    if !index.is_empty() && !index.ends_with(b"\0") {
        return Err(dirty_source("truncated index enumeration".to_owned()));
    }
    let committed_modes: BTreeMap<_, _> = committed
        .iter()
        .map(|entry| (entry.path.as_slice(), entry.mode.as_bytes()))
        .collect();
    for record in changes {
        if record.is_unmerged() {
            return Err(dirty_source(format!(
                "unmerged index record at `{}`",
                String::from_utf8_lossy(&record.path)
            )));
        }
        let mut paths: Vec<&[u8]> = vec![&record.path];
        if let Some(orig_path) = &record.orig_path {
            paths.push(orig_path);
        }
        for path in paths {
            if !crate::rebuild::is_generated_run_output(path) {
                return Err(dirty_source(format!(
                    "`{}` is candidate source, not a generated run output",
                    String::from_utf8_lossy(path)
                )));
            }
            for modes in [&committed_modes, &index_modes] {
                if modes
                    .get(path)
                    .is_some_and(|mode| !matches!(*mode, b"100644" | b"100755"))
                {
                    return Err(dirty_source(
                        "generated path has a source-bound file kind".to_owned(),
                    ));
                }
            }
        }
        // Even a staged deletion may have been recreated in the worktree.
        // A recreated symlink or directory must not inherit the deletion exemption.
        let kind = if record.path == RELEASE_INDEX_PATH.as_bytes() {
            status.release_index
        } else {
            worktree_path(root, &record.path)?
                .symlink_metadata()
                .ok()
                .map(|meta| meta.file_type())
        };
        if !kind.map_or(record.removes_from_worktree(), |kind| kind.is_file()) {
            return Err(dirty_source(format!(
                "`{}` stands at a generated output path but is not a regular file",
                String::from_utf8_lossy(&record.path)
            )));
        }
    }
    Ok(())
}

/// Toolchain pin: the `rustc` version string and the SHA-256 of
/// `rust-toolchain.toml` at the repository root.
fn toolchain_pin(root: &Path) -> Result<ToolchainPin> {
    let rustc_version = rustc_version_string()?;
    let toml_path = root.join("rust-toolchain.toml");
    let toml_digest = file_sha256(&toml_path)?;
    ToolchainPin::new(rustc_version, toml_digest)
}

/// Returns the `rustc --version` output as a trimmed string with spaces
/// replaced by hyphens, so it is a valid token for [`ToolchainPin`].
fn rustc_version_string() -> Result<String> {
    let output = std::process::Command::new("rustc")
        .arg("--version")
        .stdin(std::process::Stdio::null())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .output()
        .map_err(|error| {
            VerificationError::new(
                ErrorCode::ToolFailed,
                format!("rustc --version probe failed: {error}"),
            )
        })?;
    if !output.status.success() {
        return Err(VerificationError::new(
            ErrorCode::ToolFailed,
            format!("rustc --version exited {}", output.status),
        ));
    }
    Ok(String::from_utf8_lossy(&output.stdout)
        .trim()
        .replace(' ', "-"))
}

/// Cached harness binary path and SHA-256 digest.  The executing binary
/// does not change during one process lifetime, so the expensive
/// `file_sha256` of a potentially multi-hundred-MB test binary is computed
/// at most once per process and reused by every `current_run_binding` call.
static HARNESS_EXE: LazyLock<Result<(PathBuf, String), VerificationError>> = LazyLock::new(|| {
    let exe = std::env::current_exe().map_err(|error| {
        VerificationError::new(
            ErrorCode::Io,
            format!("cannot resolve the harness binary: {error}"),
        )
    })?;
    let digest = file_sha256(&exe)?;
    Ok((exe, digest))
});

/// Returns the harness binary path and its SHA-256 digest, computing and
/// caching them on the first call.
fn harness_exe_digest() -> Result<&'static (PathBuf, String)> {
    HARNESS_EXE.as_ref().map_err(VerificationError::clone)
}

#[derive(Debug)]
struct RunSnapshot {
    candidate_tree_digest: String,
    /// Path of the harness binary (`std::env::current_exe`), kept so
    /// `binding_from_snapshot` can skip re-hashing when the candidate
    /// binary is the harness itself.
    harness_path: PathBuf,
    harness_digest: String,
}

fn current_run_snapshot(root: &Path) -> Result<RunSnapshot> {
    let candidate_tree_digest = candidate_tree_digest(root)?;
    let (harness_path, harness_digest) = harness_exe_digest()?;
    Ok(RunSnapshot {
        candidate_tree_digest,
        harness_path: harness_path.clone(),
        harness_digest: harness_digest.clone(),
    })
}

/// The binary that executes one catalog's obligations. An in-process runner
/// executes inside this harness, so the harness names itself. An
/// out-of-process runner executes inside its lane worker, and the receipt has
/// to content-address that worker: hashing the harness instead would name a
/// binary that did no measuring, so a changed worker under an unchanged
/// harness would leave stale receipts verifying.
///
/// A catalog whose runners resolve to different workers has no single
/// executing binary, so this refuses rather than silently choosing one.
/// Only declared in-process runners use the harness as their executable.
fn candidate_binary(root: &Path, catalog: &str) -> Result<PathBuf> {
    let programs: BTreeSet<PathBuf> = allowed_runners(catalog)?
        .iter()
        .filter_map(|runner| lane_program(root, *runner))
        .collect();
    select_candidate_binary(catalog, programs)
}

/// Chooses the one executing binary from a catalog's resolved lane workers.
/// Separated from environment lookup so the rule itself is directly testable.
fn select_candidate_binary(catalog: &str, programs: BTreeSet<PathBuf>) -> Result<PathBuf> {
    let mut programs = programs.into_iter();
    let Some(program) = programs.next() else {
        let (exe, _) = harness_exe_digest()?;
        return Ok(exe.clone());
    };
    if let Some(second) = programs.next() {
        return Err(VerificationError::new(
            ErrorCode::Usage,
            format!(
                "catalog `{catalog}` resolves two lane workers, `{}` and `{}`, so no single binary executes it",
                program.display(),
                second.display()
            ),
        ));
    }
    Ok(program)
}

fn binding_from_snapshot(root: &Path, catalog: &str, snapshot: &RunSnapshot) -> Result<RunBinding> {
    let candidate = candidate_binary(root, catalog)?;
    // When the candidate binary is the harness itself (the in-process
    // runner case), reuse the already-computed digest instead of hashing
    // the same multi-hundred-MB file a second time.
    let candidate_digest = if candidate == snapshot.harness_path {
        snapshot.harness_digest.clone()
    } else {
        file_sha256(&candidate)?
    };
    RunBinding::new(
        authority_digest(root, catalog)?,
        snapshot.candidate_tree_digest.clone(),
        candidate_digest,
        snapshot.harness_digest.clone(),
        toolchain_pin(root)?,
    )
}

/// The four digests + normalized environment the header binds.
pub fn current_run_binding(root: &Path, catalog: &str) -> Result<RunBinding> {
    binding_from_snapshot(root, catalog, &current_run_snapshot(root)?)
}

/// Current bindings for every catalog, sharing one exact run snapshot.
pub fn current_run_bindings(
    root: &Path,
    catalogs: &BTreeSet<String>,
) -> Result<BTreeMap<String, RunBinding>> {
    let snapshot = current_run_snapshot(root)?;
    catalogs
        .iter()
        .map(|catalog| {
            binding_from_snapshot(root, catalog, &snapshot)
                .map(|binding| (catalog.clone(), binding))
        })
        .collect()
}

/// Destination-sibling temp path used before the atomic rename.
fn temp_sibling(dest: &Path) -> PathBuf {
    let mut name = dest
        .file_name()
        .map(|name| name.to_os_string())
        .unwrap_or_else(|| "receipt".into());
    name.push(format!(".tmp-{}", std::process::id()));
    dest.with_file_name(name)
}

fn io_path(path: &Path, error: std::io::Error) -> VerificationError {
    VerificationError::new(ErrorCode::Io, format!("{}: {error}", path.display()))
}

/// Collects `.jsonl` files below `root`, recursively, deterministic order.
fn discover_jsonl(root: &Path, found: &mut Vec<PathBuf>) -> Result<()> {
    let entries = fs::read_dir(root).map_err(|error| io_path(root, error))?;
    let mut entries = entries
        .collect::<std::result::Result<Vec<_>, _>>()
        .map_err(|error| io_path(root, error))?;
    entries.sort_by_key(std::fs::DirEntry::file_name);
    for entry in entries {
        let path = entry.path();
        let file_type = entry.file_type().map_err(|error| io_path(&path, error))?;
        if file_type.is_dir() {
            discover_jsonl(&path, found)?;
        } else if file_type.is_file()
            && path
                .extension()
                .is_some_and(|extension| extension == "jsonl")
        {
            found.push(path);
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{evidence::TerminalState, shard::ExecutionMode};

    const FORMAL_POLICY_PLATFORM: &str = "x86_64-unknown-linux-gnu";
    const DARWIN_PRODUCER: &str = "aarch64-apple-darwin";

    struct Scratch {
        root: PathBuf,
    }

    impl Scratch {
        fn new(label: &str) -> Self {
            static COUNTER: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
            let root = std::env::temp_dir().join(format!(
                "bamts-suite-test-{}-{label}-{}",
                std::process::id(),
                COUNTER.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
            ));
            fs::create_dir_all(&root).expect("scratch root");
            Self { root }
        }

        fn write(&self, relative: &str, bytes: &[u8]) -> PathBuf {
            let path = self.root.join(relative);
            if let Some(parent) = path.parent() {
                fs::create_dir_all(parent).expect("scratch parent");
            }
            fs::write(&path, bytes).expect("scratch write");
            path
        }
    }

    impl Drop for Scratch {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.root);
        }
    }

    fn hex(byte: u8) -> String {
        std::iter::repeat_n(char::from_digit(byte as u32, 16).expect("hex digit"), 64).collect()
    }

    fn manifest_bytes(
        catalog: &str,
        identifiers: &[&str],
        source_ledger: &str,
        identifiers_sha256: &str,
    ) -> Vec<u8> {
        let mut sorted: Vec<String> = identifiers
            .iter()
            .map(|entry| (*entry).to_owned())
            .collect();
        sorted.sort();
        let list = sorted
            .iter()
            .map(|entry| format!("\"{entry}\""))
            .collect::<Vec<_>>()
            .join(", ");
        format!(
            "{{\"schema\": \"{MANIFEST_SCHEMA}\", \"source_ledger_sha256\": \"{source_ledger}\", \
             \"catalogs\": [{{\"extractor\": {{}}, \"id\": \"{catalog}\", \
             \"identifier_count\": {}, \"identifiers\": [{}], \
             \"identifiers_sha256\": \"{}\", \
             \"source\": {{\"pin\": \"p\", \"url\": \"u\", \"digest_algorithm\": \"sha256\", \
             \"digest\": \"{}\"}}}}]}}",
            sorted.len(),
            list,
            identifiers_sha256,
            hex(3)
        )
        .into_bytes()
    }

    fn manifest_root(label: &str, identifiers: &[&str]) -> (Scratch, Vec<String>) {
        manifest_root_with(label, identifiers, "formal-redex", |_| {})
    }

    fn manifest_root_with(
        label: &str,
        identifiers: &[&str],
        catalog: &str,
        prepare: impl FnOnce(&Scratch),
    ) -> (Scratch, Vec<String>) {
        let scratch = Scratch::new(label);
        let sources = b"[[source]]\n";
        let source_ledger = schema::sha256_hex(sources);
        let mut sorted: Vec<String> = identifiers
            .iter()
            .map(|entry| (*entry).to_owned())
            .collect();
        sorted.sort();
        let digest = schema::identifiers_sha256(&sorted);
        scratch.write("vendor/sources.toml", sources);
        scratch.write(
            "verification/manifest.lock.json",
            &manifest_bytes(catalog, identifiers, &source_ledger, &digest),
        );
        scratch.write(
            "rust-toolchain.toml",
            b"[toolchain]\nchannel = \"1.97.1\"\n",
        );
        scratch.write(
            ".gitignore",
            b"receipts/\npartial/\nstale/\nextra/\nwrong-mode/\ntwo/\nduplicate/\n*.jsonl\nout*.jsonl\n",
        );
        prepare(&scratch);
        let run_git = |args: &[&str]| {
            let status = std::process::Command::new("git")
                .args(args)
                .current_dir(&scratch.root)
                .status()
                .expect("run git");
            assert!(status.success(), "git {args:?}");
        };
        run_git(&["init", "-q"]);
        run_git(&["add", "."]);
        run_git(&[
            "-c",
            "user.name=bamts-suite-test",
            "-c",
            "user.email=suite@example.invalid",
            "commit",
            "-qm",
            "fixture",
        ]);
        (scratch, sorted)
    }

    #[test]
    fn current_run_bindings_scope_authority_but_share_run_identity() {
        let (scratch, _) = manifest_root("binding-map", &["jit.a"]);
        scratch.write(
            "verification/classification/formal-lean.toml",
            b"catalog = \"formal-lean\"\n",
        );
        scratch.write(
            "verification/classification/formal-quint.toml",
            b"catalog = \"formal-quint\"\n",
        );
        let run_git = |args: &[&str]| {
            let status = std::process::Command::new("git")
                .args(args)
                .current_dir(&scratch.root)
                .status()
                .expect("run git");
            assert!(status.success(), "git {args:?}");
        };
        run_git(&["add", "."]);
        run_git(&[
            "-c",
            "user.name=bamts-suite-test",
            "-c",
            "user.email=suite@example.invalid",
            "commit",
            "-qm",
            "classification fixtures",
        ]);
        let catalogs = BTreeSet::from(["formal-quint".to_owned(), "formal-lean".to_owned()]);

        let bindings = current_run_bindings(&scratch.root, &catalogs).expect("bindings");
        assert_eq!(
            bindings.keys().map(String::as_str).collect::<Vec<_>>(),
            ["formal-lean", "formal-quint"]
        );
        let first = &bindings["formal-lean"];
        let second = &bindings["formal-quint"];
        assert_ne!(first.authority_digest(), second.authority_digest());
        assert!(first.same_run_as(second));
    }

    /// A receipt has to content-address the binary that measured it. Hashing
    /// the harness for both digests -- the prior behavior -- meant a lane
    /// worker could change under an unchanged harness while stale receipts
    /// kept verifying. `RunSnapshot` now carries no candidate field at all,
    /// so that reuse is unrepresentable; these cover the selection rule.
    #[test]
    fn an_external_lane_worker_names_itself_as_the_candidate_binary() {
        let worker = PathBuf::from("/nonexistent/lane-worker");
        let chosen = select_candidate_binary("formal-redex", BTreeSet::from([worker.clone()]))
            .expect("one worker selects");
        assert_eq!(chosen, worker);

        let harness = select_candidate_binary("formal-quint", BTreeSet::new())
            .expect("no worker falls back to the harness");
        assert_eq!(
            harness,
            std::env::current_exe().expect("current exe"),
            "a catalog with no lane worker runs in process, so the harness names itself"
        );
        assert_ne!(chosen, harness);
    }

    #[test]
    fn a_catalog_resolving_two_lane_workers_is_refused() {
        let error = select_candidate_binary(
            "test262",
            BTreeSet::from([PathBuf::from("/one"), PathBuf::from("/two")]),
        )
        .expect_err("two workers cannot both have measured one catalog");
        assert_eq!(error.code(), ErrorCode::Usage);
        assert!(
            error.to_string().contains("no single binary executes it"),
            "unexpected message: {error}"
        );
    }

    /// The adapter variable name is part of the operator contract: it appears
    /// in workflow environments, the release gate, and the typed message a
    /// missing adapter records into a receipt. Renaming a runner silently
    /// renames the variable, so pin both spellings a workflow relies on.
    #[test]
    fn each_runner_names_its_own_adapter_variable() {
        assert_eq!(
            lane_adapter_variable(SuiteRunner::Compiler),
            "BAMTS_SUITE_COMPILER_ADAPTER"
        );
        assert_eq!(
            lane_adapter_variable(SuiteRunner::Redex),
            "BAMTS_SUITE_REDEX_ADAPTER"
        );
        assert_eq!(
            lane_adapter_variable(SuiteRunner::Interpreter),
            "BAMTS_SUITE_INTERPRETER_ADAPTER"
        );
    }

    #[test]
    fn tracked_deletions_bind_status_and_path_without_file_bytes() {
        for (label, staged, expected_status) in [
            ("worktree-deletion", false, b" D tracked.txt\0"),
            ("index-deletion", true, b"D  tracked.txt\0"),
        ] {
            let (scratch, _) = manifest_root(label, &["jit.a"]);
            let tracked = scratch.write("tracked.txt", b"tracked bytes");
            let run_git = |args: &[&str]| {
                let status = std::process::Command::new("git")
                    .args(args)
                    .current_dir(&scratch.root)
                    .status()
                    .expect("run git");
                assert!(status.success(), "git {args:?}");
            };
            run_git(&["add", "tracked.txt"]);
            run_git(&[
                "-c",
                "user.name=bamts-suite-test",
                "-c",
                "user.email=suite@example.invalid",
                "commit",
                "-qm",
                "tracked deletion fixture",
            ]);
            let _ = candidate_tree_digest(&scratch.root).expect("clean candidate digest");

            if staged {
                run_git(&["rm", "-q", "tracked.txt"]);
            } else {
                fs::remove_file(&tracked).expect("delete tracked file");
            }
            assert!(!tracked.exists(), "deleted path must have no bytes to hash");
            let status = git_probe(
                &scratch.root,
                &["status", "--porcelain=v1", "-z", "--untracked-files=all"],
            )
            .expect("deletion status");
            assert_eq!(status, expected_status.as_slice());

            let error =
                candidate_tree_digest(&scratch.root).expect_err("dirty tree must be rejected");
            assert_eq!(error.code(), ErrorCode::Schema);
        }
    }

    #[test]
    fn embedded_git_directory_contributes_status_without_file_bytes() {
        let (scratch, _) = manifest_root("embedded-git", &["jit.a"]);
        let _ = candidate_tree_digest(&scratch.root).expect("clean candidate digest");
        let embedded = scratch.root.join(".references/bun");
        fs::create_dir_all(&embedded).expect("create embedded repository");
        let status = std::process::Command::new("git")
            .args(["init", "-q"])
            .current_dir(&embedded)
            .status()
            .expect("initialize embedded repository");
        assert!(status.success());

        let status = git_probe(
            &scratch.root,
            &["status", "--porcelain=v1", "-z", "--untracked-files=all"],
        )
        .expect("embedded repository status");
        assert!(String::from_utf8_lossy(&status).contains(".references/bun/"));

        let error = candidate_tree_digest(&scratch.root)
            .expect_err("dirty tree with embedded git must be rejected");
        assert_eq!(error.code(), ErrorCode::Schema);
    }

    #[test]
    fn manifest_identity_parsing_is_strict() {
        let (scratch, sorted) = manifest_root("identity", &["jit.c", "jit.a", "jit.b"]);
        let loaded = load_catalog_manifest(&scratch.root, "formal-redex").expect("loads");
        assert_eq!(loaded.catalog, "formal-redex");
        assert_eq!(loaded.identifiers, sorted);
        assert_eq!(
            loaded.identifiers_sha256,
            schema::identifiers_sha256(&sorted)
        );
        assert_eq!(loaded.manifest_sha256.len(), 64);

        // Sources-ledger drift is rejected as stale, not parsed over.
        scratch.write("vendor/sources.toml", b"[[source]]\n# drift\n");
        let error = load_catalog_manifest(&scratch.root, "formal-redex")
            .expect_err("stale sources ledger must fail");
        assert_eq!(error.code(), ErrorCode::Schema);

        let (mutated, _) = manifest_root("identity-dup", &["jit.a", "jit.b"]);
        let bytes = fs::read(mutated.root.join(schema::MANIFEST_PATH)).expect("read");
        let text = String::from_utf8(bytes)
            .expect("utf8")
            .replacen("\"jit.b\"", "\"jit.a\"", 1);
        // Duplicate JSON keys are caught by the structural check; the
        // duplicate identifier itself is caught by the digest.
        assert!(text.contains("\"jit.a\", \"jit.a\""));
        fs::write(mutated.root.join(schema::MANIFEST_PATH), text).expect("write");
        assert!(load_catalog_manifest(&mutated.root, "formal-redex").is_err());

        let (bad_tag, _) = manifest_root("identity-tag", &["jit.a"]);
        let bytes = fs::read(bad_tag.root.join(schema::MANIFEST_PATH)).expect("read");
        let text = String::from_utf8(bytes)
            .expect("utf8")
            .replace(MANIFEST_SCHEMA, "bamti.other/v9");
        fs::write(bad_tag.root.join(schema::MANIFEST_PATH), text).expect("write");
        assert!(load_catalog_manifest(&bad_tag.root, "formal-redex").is_err());
    }

    #[test]
    fn compiler_selection_rejects_every_unpinned_release_before_reading_inputs() {
        for catalog in [
            "typescript-5.9.3",
            "typescript-6.0.2",
            "typescript-7.0.1",
            "typescript-7.0.2-extra",
        ] {
            for runner in ["", "compiler"] {
                let error = resolve_runner(catalog, runner).expect_err("unbound compiler release");
                assert_eq!(error.code(), ErrorCode::Usage, "{catalog}/{runner}");
            }
            let error = load_catalog_manifest(Path::new(""), catalog)
                .expect_err("unbound catalog must not reach the manifest");
            assert_eq!(error.code(), ErrorCode::Usage, "{catalog}");
            let request = SuiteRecountRequest {
                catalog: catalog.to_owned(),
                runner: "compiler".to_owned(),
                baseline: PathBuf::new(),
                selector: SuiteRecountSelector::Directory {
                    directory: "compiler".to_owned(),
                },
            };
            let error = recount_suite(Path::new(""), &request)
                .expect_err("unbound catalog must not open the baseline");
            assert_eq!(error.code(), ErrorCode::Usage, "{catalog}");
        }
    }

    #[test]
    fn runner_allowlist_accepts_declared_and_rejects_mismatch() {
        let declared = [
            ("typescript-7.0.2", "compiler", SuiteRunner::Compiler),
            ("test262", "interpreter", SuiteRunner::Interpreter),
            ("test262", "jit", SuiteRunner::Jit),
            ("test262", "aot", SuiteRunner::Aot),
            ("formal-quint", "quint", SuiteRunner::Quint),
            ("formal-lean", "lean", SuiteRunner::Lean),
            ("formal-redex", "redex", SuiteRunner::Redex),
        ];
        for (catalog, runner, expected) in declared {
            assert_eq!(
                resolve_runner(catalog, runner).expect("declared"),
                expected,
                "{catalog}/{runner}"
            );
        }
        for (catalog, runner) in [
            ("typescript-7.0.2", "aot"),
            ("typescript-7.0.2", "interpreter"),
            ("test262", "compiler"),
            ("test262", "quint"),
            ("formal-quint", "lean"),
            ("formal-lean", "quint"),
            ("formal-redex", "compiler"),
        ] {
            let error = resolve_runner(catalog, runner).expect_err("undeclared runner must fail");
            assert_eq!(error.code(), ErrorCode::Schema, "{catalog}/{runner}");
            let text = error.to_string();
            assert!(text.contains(catalog) && text.contains(runner), "{text}");
        }
        assert_eq!(
            resolve_runner("formal-redex", "").expect("sole runner"),
            SuiteRunner::Redex
        );
        assert!(resolve_runner("test262", "").is_err());
        assert_eq!(
            resolve_runner("node-24", "compiler")
                .expect_err("foreign catalog")
                .code(),
            ErrorCode::Usage
        );
        assert_eq!(
            resolve_runner("formal-redex", "Redex")
                .expect_err("case mismatch")
                .code(),
            ErrorCode::Schema
        );
    }

    #[test]
    fn shard_membership_partitions_the_canonical_catalog() {
        let identifiers = [
            "jit.a", "jit.b", "jit.c", "jit.d", "jit.e", "jit.f", "jit.g",
        ];
        let obligations = materialize_obligations(
            "formal-redex",
            &identifiers
                .iter()
                .map(|entry| (*entry).to_owned())
                .collect::<Vec<_>>(),
            SuiteRunner::Redex,
            DARWIN_PRODUCER,
        )
        .expect("obligations");
        assert_eq!(obligations.len(), 7);
        for count in [1usize, 2, 3, 5, 7] {
            let mut seen: BTreeSet<usize> = BTreeSet::new();
            for index in 0..count {
                let spec = ShardSpec::new(index as u32, count as u32).expect("spec");
                for member in spec.member_indices(obligations.len()) {
                    assert!(spec.owns(member));
                    assert!(seen.insert(member), "shards must be disjoint");
                }
            }
            assert_eq!(seen.len(), obligations.len(), "shards must cover");
        }
        let keys: Vec<ObligationKey> = obligations.into_iter().map(|entry| entry.key).collect();
        let head = ShardIdentity::plan(ShardSpec::new(0, 3).expect("spec"), &keys).expect("plan");
        let tail = ShardIdentity::plan(ShardSpec::new(2, 3).expect("spec"), &keys).expect("plan");
        assert_eq!(head.catalog_digest(), tail.catalog_digest());
        assert_ne!(head.obligation_set_digest(), tail.obligation_set_digest());
        assert_eq!(
            head.expected_count() + tail.expected_count() + 3,
            keys.len() + 1
        );
    }

    #[test]
    fn formal_materialization_preserves_proof_identity_across_producer_hosts() {
        for (catalog, runner, identifier) in [
            (
                "formal-lean",
                SuiteRunner::Lean,
                "Bamti/Abi.lean::generation_never_wraps",
            ),
            (
                "formal-quint",
                SuiteRunner::Quint,
                "bytecode_cache_keys.qnt::CacheFieldIsolation",
            ),
            (
                "formal-redex",
                SuiteRunner::Redex,
                "ecmascript/modules.rkt::rule::dynamic_import",
            ),
        ] {
            let identifiers = [identifier.to_owned()];
            for host in [DARWIN_PRODUCER, FORMAL_POLICY_PLATFORM] {
                let obligations = materialize_obligations(catalog, &identifiers, runner, host)
                    .expect("formal proof obligation");
                assert_eq!(obligations.len(), 1, "{catalog}/{identifier} on {host}");
                let obligation = &obligations[0];
                assert_eq!(obligation.key.catalog(), catalog);
                assert_eq!(obligation.key.case(), identifier);
                assert_eq!(obligation.key.configuration(), "default");
                assert_eq!(obligation.key.mode(), ExecutionMode::Interpreter);
                assert_eq!(obligation.key.platform(), FORMAL_POLICY_PLATFORM);
                assert_eq!(obligation.observables, BTreeSet::from(["proof".to_owned()]));
            }
            assert_eq!(runner.execution_mode(), ExecutionMode::Interpreter);
            assert_eq!(
                required_modes(catalog).expect("formal mode"),
                [ExecutionMode::Interpreter]
            );
            assert_eq!(
                runner_for_mode(catalog, ExecutionMode::Interpreter),
                Some(runner)
            );
            for mode in [ExecutionMode::Aot, ExecutionMode::Jit] {
                assert_eq!(runner_for_mode(catalog, mode), None, "{catalog}/{mode:?}");
            }
        }
    }

    #[test]
    fn runtime_modes_and_compiler_mode_recover_only_declared_runners() {
        assert_eq!(
            required_modes("test262").expect("runtime modes"),
            [
                ExecutionMode::Interpreter,
                ExecutionMode::Jit,
                ExecutionMode::Aot
            ]
        );
        for (mode, runner) in [
            (ExecutionMode::Interpreter, SuiteRunner::Interpreter),
            (ExecutionMode::Jit, SuiteRunner::Jit),
            (ExecutionMode::Aot, SuiteRunner::Aot),
        ] {
            assert_eq!(runner_for_mode("test262", mode), Some(runner));
        }
        let catalog = schema::TYPESCRIPT_RELEASE;
        assert_eq!(
            required_modes(catalog).expect("compiler mode"),
            [ExecutionMode::Aot]
        );
        assert_eq!(
            runner_for_mode(catalog, ExecutionMode::Aot),
            Some(SuiteRunner::Compiler)
        );
        for mode in [ExecutionMode::Interpreter, ExecutionMode::Jit] {
            assert_eq!(runner_for_mode(catalog, mode), None, "{catalog}/{mode:?}");
        }
    }

    fn redex_key(case: &str) -> ObligationKey {
        ObligationKey::new(
            "formal-redex",
            case,
            "default",
            ExecutionMode::Interpreter,
            FORMAL_POLICY_PLATFORM,
        )
        .expect("formal Redex key")
    }

    #[test]
    fn suite_never_mints_pass_without_exact_observables() {
        let declared = BTreeSet::from(["proof".to_owned()]);
        let binding = LaneBinding::unbound(
            "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
        )
        .expect("binding");
        let request = LaneRequest::new(
            binding.clone(),
            7,
            redex_key("ecmascript/modules.rkt::rule::dynamic_import"),
            declared,
            vec!["bamts-verification::suite::worker".to_owned()],
            WorkingDirectoryPolicy::RepositoryRoot,
            CASE_TIMEOUT_MS,
        )
        .expect("request");
        let response_completed = |artifacts: BTreeMap<String, String>, request_id: u64| {
            serde_json::to_vec(
                &LaneResponse::new(
                    binding.clone(),
                    request_id,
                    request.key().clone(),
                    LaneOutcome::Completed { artifacts },
                )
                .expect("response"),
            )
            .expect("encode")
        };
        // Claimed completion with the exact declared artifact set, correct
        // binding, request_id, and key: only the parent derivation may turn this into PASS.
        let exact = BTreeMap::from([("proof".to_owned(), hex(9))]);
        let row = derive_row(
            &request,
            LaneProcessResult {
                observation: ProcessObservation::Exited { code: 0 },
                response_body: Some(response_completed(exact.clone(), 7)),
                duration_ms: 1,
                detail: String::new(),
            },
        )
        .expect("derive");
        assert_eq!(row.state(), TerminalState::Pass);
        // Same claim with a wrong request_id, a wrong observable, or an extra
        // artifact is protocol evidence, never PASS.
        let mut extra = exact.clone();
        extra.insert("stderr".to_owned(), hex(4));
        for body in [
            response_completed(exact.clone(), 8),
            response_completed(
                BTreeMap::from([("rule::dynamic_import".to_owned(), hex(9))]),
                7,
            ),
            response_completed(extra, 7),
        ] {
            let row = derive_row(
                &request,
                LaneProcessResult {
                    observation: ProcessObservation::Exited { code: 0 },
                    response_body: Some(body),
                    duration_ms: 1,
                    detail: String::new(),
                },
            )
            .expect("derive");
            assert_eq!(row.state(), TerminalState::ProtocolError);
            assert!(!row.state().is_pass());
        }
    }

    fn binding_for_tests(path: &Path) -> RunBinding {
        let repository = path
            .ancestors()
            .find(|candidate| candidate.join(".git").is_dir())
            .expect("fixture git repository");
        current_run_binding(repository, "formal-redex").expect("current binding")
    }

    fn write_shard(root: &Path, name: &str, keys: &[ObligationKey], spec: ShardSpec) -> PathBuf {
        let obligations: Vec<EvidenceRow> = spec
            .member_indices(keys.len())
            .map(|index| {
                let key = &keys[index];
                EvidenceRow::new(
                    key.clone(),
                    vec!["bamts-verification::suite::worker".to_owned()],
                    WorkingDirectoryPolicy::RepositoryRoot,
                    BTreeSet::from(["proof".to_owned()]),
                    BTreeMap::new(),
                    TerminalState::BlockingFail,
                    1,
                    "synthetic blocking outcome",
                )
                .expect("row")
            })
            .collect();
        let header = EvidenceHeader::new(
            ShardIdentity::plan(spec, keys).expect("plan"),
            binding_for_tests(root),
            ExecutionBinding::local_for_tests(),
        )
        .expect("header");
        let path = root.join(name);
        if let Some(parent) = path.parent() {
            fs::create_dir_all(parent).expect("shard parent");
        }
        let file = File::create(&path).expect("shard file");
        let mut writer = EvidenceWriter::new(file, header).expect("writer");
        for row in &obligations {
            writer.write_row(row).expect("write");
        }
        writer.finish().expect("finish");
        path
    }

    fn merge_for_tests(
        root: &Path,
        catalog: &str,
        receipts: &Path,
        out: &Path,
        publish: PublishMode,
    ) -> Result<SuiteReport> {
        merge_suite(
            root,
            &SuiteMergeRequest {
                catalog: catalog.to_owned(),
                receipts: receipts.to_path_buf(),
                out: out.to_path_buf(),
                publish,
            },
        )
    }

    #[test]
    fn merge_closure_rejects_missing_extra_and_stale_rows() {
        let (scratch, sorted) = manifest_root(
            "merge",
            &[
                "control::bytecode/simulation.rkt::src~bc::deterministic-examples",
                "ecmascript/modules.rkt::rule::dynamic_import",
                "jit.c",
                "jit.d",
                "jit.e",
                "jit.f",
            ],
        );
        let root = scratch.root.clone();
        let keys: Vec<ObligationKey> = sorted.iter().map(|case| redex_key(case)).collect();
        let receipts = root.join("receipts");
        for index in 0..3u32 {
            write_shard(
                &receipts,
                &format!("shard-{index}.jsonl"),
                &keys,
                ShardSpec::new(index, 3).expect("spec"),
            );
        }
        let out = root.join("merged.jsonl");
        let report = merge_for_tests(&root, "formal-redex", &receipts, &out, PublishMode::Replace)
            .expect("complete merge");
        assert_eq!(report.rows, keys.len());
        assert_eq!(report.documents, 3);
        assert_eq!(report.platform, FORMAL_POLICY_PLATFORM);
        assert_eq!(report.runner, "redex");
        assert_eq!(report.states.get("BLOCKING_FAIL"), Some(&keys.len()));
        assert_eq!(
            report.obligation_set_digest,
            crate::shard::digest_obligation_set(keys.iter())
        );

        // A missing shard aborts the merge.
        let partial = root.join("partial");
        fs::create_dir_all(&partial).expect("partial dir");
        for index in 0..2u32 {
            write_shard(
                &partial,
                &format!("shard-{index}.jsonl"),
                &keys,
                ShardSpec::new(index, 3).expect("spec"),
            );
        }
        assert_eq!(
            merge_for_tests(
                &root,
                "formal-redex",
                &partial,
                &root.join("out.jsonl"),
                PublishMode::Replace
            )
            .expect_err("missing shard must be rejected")
            .code(),
            ErrorCode::SetMismatch
        );

        // A stale run binding (other authority digest) aborts the merge.
        let stale = root.join("stale");
        fs::create_dir_all(&stale).expect("stale dir");
        for index in 0..3u32 {
            {
                // Resolve shard rows with a divergent binding.
                let obligations: Vec<EvidenceRow> = ShardSpec::new(index, 3)
                    .expect("spec")
                    .member_indices(keys.len())
                    .map(|case| {
                        EvidenceRow::new(
                            keys[case].clone(),
                            vec![],
                            WorkingDirectoryPolicy::RepositoryRoot,
                            BTreeSet::from(["proof".to_owned()]),
                            BTreeMap::new(),
                            TerminalState::BlockingFail,
                            1,
                            "synthetic blocking outcome",
                        )
                        .expect("row")
                    })
                    .collect();
                let binding = if index == 2 {
                    RunBinding::new(
                        hex(9),
                        hex(2),
                        hex(3),
                        hex(4),
                        ToolchainPin::new("rustc-1.97.1", hex(5)).expect("toolchain pin"),
                    )
                    .expect("binding")
                } else {
                    binding_for_tests(&root)
                };
                let header = EvidenceHeader::new(
                    ShardIdentity::plan(ShardSpec::new(index, 3).expect("spec"), &keys)
                        .expect("plan"),
                    binding,
                    ExecutionBinding::local_for_tests(),
                )
                .expect("header");
                let file =
                    File::create(stale.join(format!("shard-{index}.jsonl"))).expect("shard file");
                let mut writer = EvidenceWriter::new(file, header).expect("writer");
                for row in &obligations {
                    writer.write_row(row).expect("write");
                }
                writer.finish().expect("finish");
            };
        }
        let error = merge_for_tests(
            &root,
            "formal-redex",
            &stale,
            &root.join("out2.jsonl"),
            PublishMode::Replace,
        )
        .expect_err("mixed authority binding must fail");
        assert_eq!(error.code(), ErrorCode::Digest);

        // An extra, foreign obligation row breaks closure.
        let extra = root.join("extra");
        fs::create_dir_all(&extra).expect("extra dir");
        for index in 0..3u32 {
            write_shard(
                &extra,
                &format!("shard-{index}.jsonl"),
                &keys,
                ShardSpec::new(index, 3).expect("spec"),
            );
        }
        let foreign = redex_key("aaa.foreign");
        let mut foreign_keys = keys.clone();
        foreign_keys[0] = foreign;
        write_shard(
            &extra,
            "shard-0.jsonl",
            &foreign_keys,
            ShardSpec::new(0, 3).expect("spec"),
        );
        assert_eq!(
            merge_for_tests(
                &root,
                "formal-redex",
                &extra,
                &root.join("out3.jsonl"),
                PublishMode::Replace
            )
            .expect_err("extra row must be rejected")
            .code(),
            ErrorCode::SetMismatch
        );

        let invalid = root.join("wrong-mode");
        for (mode, platform, error) in [
            (
                ExecutionMode::Jit,
                FORMAL_POLICY_PLATFORM,
                ErrorCode::Schema,
            ),
            (
                ExecutionMode::Aot,
                FORMAL_POLICY_PLATFORM,
                ErrorCode::Schema,
            ),
            (
                ExecutionMode::Interpreter,
                DARWIN_PRODUCER,
                ErrorCode::SetMismatch,
            ),
        ] {
            let mut wrong_keys = Vec::with_capacity(sorted.len());
            for identifier in &sorted {
                wrong_keys.push(
                    ObligationKey::new("formal-redex", identifier, "default", mode, platform)
                        .expect("well-formed but foreign formal key"),
                );
            }
            write_shard(&invalid, "only.jsonl", &wrong_keys, ShardSpec::unsharded());
            assert_eq!(
                merge_for_tests(
                    &root,
                    "formal-redex",
                    &invalid,
                    &root.join("out4.jsonl"),
                    PublishMode::Replace
                )
                .expect_err("foreign formal mode or policy platform must fail")
                .code(),
                error,
                "{mode:?}/{platform}"
            );
        }
    }

    fn replace_second_proof_with_diagnostics(path: &Path) -> String {
        let text = fs::read_to_string(path).expect("receipt");
        let line = text.lines().nth(2).expect("second row after header");
        let forged = text.replacen(line, &line.replace("\"proof\"", "\"diagnostics\""), 1);
        fs::write(path, &forged).expect("edited receipt");
        forged
    }

    #[test]
    fn merge_rejects_a_later_diagnostics_pass_in_place_of_formal_proof() {
        let (scratch, _) = manifest_root("merge-facet", &["jit.a", "jit.b"]);
        let request = SuiteMergeRequest {
            catalog: "formal-redex".to_owned(),
            receipts: scratch.root.join("receipts"),
            out: scratch.root.join("merged.jsonl"),
            publish: PublishMode::Replace,
        };
        let keys = [redex_key("jit.a"), redex_key("jit.b")];
        let header = EvidenceHeader::new(
            ShardIdentity::plan(ShardSpec::unsharded(), &keys).expect("plan"),
            binding_for_tests(&scratch.root),
            ExecutionBinding::local_for_tests(),
        )
        .expect("header");
        let mut bytes = Vec::new();
        let mut writer = EvidenceWriter::new(&mut bytes, header).expect("writer");
        for key in keys {
            let row = EvidenceRow::new(
                key,
                vec!["bamts-verification::suite::worker".to_owned()],
                WorkingDirectoryPolicy::RepositoryRoot,
                BTreeSet::from(["proof".to_owned()]),
                BTreeMap::from([("proof".to_owned(), hex(9))]),
                TerminalState::Pass,
                1,
                "matched",
            )
            .expect("proof row");
            writer.write_row(&row).expect("write proof");
        }
        writer.finish().expect("complete shard");
        let shard = scratch.write("receipts/only.jsonl", &bytes);
        let report = merge_suite(&scratch.root, &request).expect("valid proof merge");
        assert_eq!(report.states.get("PASS"), Some(&2));
        let published = fs::read(&request.out).expect("published receipt");

        replace_second_proof_with_diagnostics(&shard);
        let rows = read_receipt(&shard).expect("internally valid diagnostics pass");
        assert_eq!(rows[1].key(), &redex_key("jit.b"));
        assert_eq!(rows[1].facet(), "diagnostics");
        assert!(rows[1].state().is_pass());
        let error =
            merge_suite(&scratch.root, &request).expect_err("diagnostics cannot prove jit.b");
        assert_eq!(error.code(), ErrorCode::SetMismatch);
        assert_eq!(fs::read(&request.out).expect("retained receipt"), published);
    }

    #[test]
    fn merge_cannot_ignore_a_selected_row_after_a_foreign_one() {
        let (scratch, _) = manifest_root("foreign-first", &["jit.a", "jit.b"]);
        let keys = [redex_key("jit.a"), redex_key("jit.b")];
        let foreign = ObligationKey::new(
            "formal-lean",
            "Bamti/Abi.lean::generation_never_wraps",
            "default",
            ExecutionMode::Interpreter,
            FORMAL_POLICY_PLATFORM,
        )
        .expect("Lean key");
        let receipts = scratch.root.join("receipts");
        let out = scratch.root.join("merged.jsonl");
        let merge = || {
            merge_for_tests(
                &scratch.root,
                "formal-redex",
                &receipts,
                &out,
                PublishMode::Replace,
            )
        };
        let spec = ShardSpec::unsharded();
        write_shard(&receipts, "redex.jsonl", &keys, spec);
        write_shard(
            &receipts,
            "other.jsonl",
            std::slice::from_ref(&foreign),
            spec,
        );
        let report = merge().expect("independent catalog");
        assert_eq!((report.rows, report.documents), (2, 1));
        let published = fs::read(&out).expect("published evidence");
        write_shard(&receipts, "other.jsonl", &[foreign, keys[0].clone()], spec);
        assert_eq!(
            merge().expect_err("hidden row").code(),
            ErrorCode::SetMismatch
        );
        assert_eq!(fs::read(&out).expect("retained evidence"), published);
    }

    #[test]
    fn two_half_merge_is_deterministic_and_failure_preserves_output() {
        let (scratch, sorted) = manifest_root("two-half", &["jit.a", "jit.b", "jit.c", "jit.d"]);
        let root = scratch.root.clone();
        let obligations =
            materialize_obligations("formal-redex", &sorted, SuiteRunner::Redex, DARWIN_PRODUCER)
                .expect("obligations");
        let keys: Vec<ObligationKey> = obligations.into_iter().map(|entry| entry.key).collect();
        let receipts = root.join("two");
        for index in 0..2 {
            write_shard(
                &receipts,
                &format!("shard-{index}.jsonl"),
                &keys,
                ShardSpec::new(index, 2).expect("spec"),
            );
        }
        let out = root.join("two-halves.jsonl");
        let report = merge_for_tests(&root, "formal-redex", &receipts, &out, PublishMode::Replace)
            .expect("two-half closure");
        assert_eq!(report.documents, 2);
        assert_eq!(report.platform, FORMAL_POLICY_PLATFORM);
        assert_eq!(report.rows, keys.len());
        let canonical = fs::read(&out).expect("canonical output");
        merge_for_tests(&root, "formal-redex", &receipts, &out, PublishMode::Replace)
            .expect("deterministic replacement");
        assert_eq!(fs::read(&out).expect("replacement"), canonical);

        let duplicate = root.join("duplicate");
        fs::create_dir_all(&duplicate).expect("duplicate root");
        let shard0 = fs::read_to_string(receipts.join("shard-0.jsonl")).expect("shard 0");
        let mut lines: Vec<&str> = shard0.lines().collect();
        lines.insert(2, lines[1]);
        fs::write(
            duplicate.join("shard-0.jsonl"),
            format!("{}\n", lines.join("\n")),
        )
        .expect("tampered duplicate row");
        fs::copy(
            receipts.join("shard-1.jsonl"),
            duplicate.join("shard-1.jsonl"),
        )
        .expect("shard 1");
        assert_eq!(
            merge_for_tests(
                &root,
                "formal-redex",
                &duplicate,
                &out,
                PublishMode::Replace
            )
            .expect_err("duplicate row must be rejected")
            .code(),
            ErrorCode::Duplicate
        );
        assert_eq!(
            fs::read(&out).expect("preserved output"),
            canonical,
            "failed merge must not mutate the published output"
        );
    }

    #[test]
    fn formal_sweeps_reject_an_unmatched_policy_before_writing() {
        let (scratch, _) =
            manifest_root_with("formal-policy", &["jit.a"], "formal-redex", |scratch| {
                scratch.write(
                    "verification/classification/formal-redex.toml",
                    b"schema = 'bamti.cell-classification/v1'\n",
                );
            });
        let receipt = scratch.root.join("receipt.jsonl");
        let result = run_suite(
            &scratch.root,
            &SuiteRunRequest {
                catalog: "formal-redex".into(),
                shard: ShardSpec::unsharded(),
                receipt: receipt.clone(),
                runner: "redex".into(),
                platform: bamts_platform::host_triple(),
                execution: ExecutionBinding::local_for_tests(),
            },
        );
        assert_eq!(
            result.expect_err("no policy can supersede a proof").code(),
            ErrorCode::SetMismatch
        );
        assert!(!receipt.exists());
    }

    #[test]
    fn missing_adapter_records_typed_blocking_rows_and_continues() {
        assert!(
            std::env::var_os("BAMTS_SUITE_REDEX_ADAPTER").is_none(),
            "test requires no injected redex adapter"
        );
        let (scratch, _) = manifest_root("closed", &["jit.a", "jit.b"]);
        let receipt = scratch.root.join("receipt.jsonl");
        let report = run_suite(
            &scratch.root,
            &SuiteRunRequest {
                catalog: "formal-redex".to_owned(),
                shard: ShardSpec::unsharded(),
                receipt: receipt.clone(),
                runner: "redex".to_owned(),
                platform: bamts_platform::host_triple(),
                execution: ExecutionBinding::local_for_tests(),
            },
        )
        .expect("missing adapter is blocking evidence, not an abort");
        assert_eq!(report.rows, 2);
        assert_eq!(report.states.get("BLOCKING_FAIL"), Some(&2));

        let mut reader = EvidenceReader::open(&receipt).expect("receipt");
        let mut rows = 0;
        while let Some(row) = reader.next_row().expect("row") {
            assert_eq!(row.state(), TerminalState::BlockingFail);
            assert_eq!(row.key().mode(), ExecutionMode::Interpreter);
            assert_eq!(row.key().platform(), FORMAL_POLICY_PLATFORM);
            assert_eq!(row.observables(), &BTreeSet::from(["proof".to_owned()]));
            rows += 1;
        }
        assert_eq!(reader.finish().expect("footer").row_count(), rows);
        assert_eq!(rows, 2);
    }

    /// A baseline from a run with no adapter, with the detail of the middle row
    /// changed so the rows fall into two failure families.
    fn two_family_baseline(identifiers: &[&str]) -> (Scratch, PathBuf, String, String) {
        let (scratch, _) = manifest_root("recount", identifiers);
        let baseline = scratch.root.join("baseline.jsonl");
        run_suite(
            &scratch.root,
            &SuiteRunRequest {
                catalog: "formal-redex".to_owned(),
                shard: ShardSpec::unsharded(),
                receipt: baseline.clone(),
                runner: "redex".to_owned(),
                platform: bamts_platform::host_triple(),
                execution: ExecutionBinding::local_for_tests(),
            },
        )
        .expect("baseline run");
        let text = fs::read_to_string(&baseline).expect("baseline text");
        let detail = text
            .lines()
            .find_map(|line| {
                let value: serde_json::Value = serde_json::from_str(line).ok()?;
                value["body"]["detail"].as_str().map(str::to_owned)
            })
            .expect("a row detail");
        let first = text.find(&detail).expect("first detail");
        let second = first
            + text[first + detail.len()..]
                .find(&detail)
                .expect("second detail")
            + detail.len();
        let edited = format!(
            "{}beta failure{}",
            &text[..second],
            &text[second + detail.len()..]
        );
        fs::write(&baseline, edited).expect("edited baseline");
        let rows = crate::sweep_report::read_receipt(&baseline).expect("readable baseline");
        assert!(rows.iter().all(|row| row.facet() == "proof"));
        let family_of = |index: usize| rows[index].family().expect("failing row");
        let (alpha, beta) = (family_of(0), family_of(1));
        assert_ne!(alpha, beta);
        assert_eq!(family_of(2), alpha);
        (scratch, baseline, alpha, beta)
    }

    fn recount_request(baseline: &Path, family: &str) -> SuiteRecountRequest {
        SuiteRecountRequest {
            catalog: "formal-redex".to_owned(),
            runner: "redex".to_owned(),
            baseline: baseline.to_owned(),
            selector: SuiteRecountSelector::Family {
                family: family.to_owned(),
                guard: 0,
            },
        }
    }

    #[test]
    fn recount_reruns_only_the_rows_of_the_named_family() {
        let (scratch, baseline, alpha, beta) = two_family_baseline(&["jit.a", "jit.b", "jit.c"]);

        let one = recount_suite(&scratch.root, &recount_request(&baseline, &beta))
            .expect("recount of the one-row family");
        assert_eq!(one.before.len(), 1);
        assert_eq!(one.after.len(), 1);
        assert_eq!(one.before[0].key(), one.after[0].key());
        assert_eq!(one.after[0].key(), &redex_key("jit.b"));
        assert_eq!(one.after[0].facet(), "proof");

        let two = recount_suite(&scratch.root, &recount_request(&baseline, &alpha))
            .expect("recount of the two-row family");
        let cases: Vec<&str> = two.after.iter().map(|row| row.key().case()).collect();
        assert_eq!(cases, ["jit.a", "jit.c"]);
        assert!(two.after.iter().all(|row| !row.state().is_pass()));
    }

    #[test]
    fn recount_reruns_passing_rows_so_a_regression_can_be_seen() {
        let (scratch, baseline, _, beta) = two_family_baseline(&["jit.a", "jit.b", "jit.c"]);
        // These lanes fail every row, so a row recorded as passing regresses.
        let edited: Vec<String> = fs::read_to_string(&baseline)
            .expect("baseline text")
            .lines()
            .map(|line| {
                let mut value: serde_json::Value = serde_json::from_str(line).expect("json line");
                let is_row = value["body"]["key"].to_string().contains("jit.c");
                if is_row {
                    value["body"]["state"] = serde_json::Value::from("PASS");
                    value["body"]["artifacts"] = serde_json::json!({"proof": "0".repeat(64)});
                }
                value.to_string()
            })
            .collect();
        fs::write(&baseline, edited.join("\n") + "\n").expect("edited baseline");

        let mut request = recount_request(&baseline, &beta);
        let unguarded = recount_suite(&scratch.root, &request).expect("recount without a guard");
        let (_, regressions) = crate::sweep_report::render_recount(
            format_args!("family `{beta}`"),
            &unguarded.before,
            &unguarded.after,
            5,
        );
        assert_eq!(unguarded.after.len(), 1);
        assert_eq!(regressions, 0);

        request.selector = SuiteRecountSelector::Family {
            family: beta.clone(),
            guard: 5,
        };
        let guarded = recount_suite(&scratch.root, &request).expect("recount with a guard");
        let (report, regressions) = crate::sweep_report::render_recount(
            format_args!("family `{beta}`"),
            &guarded.before,
            &guarded.after,
            5,
        );
        assert_eq!(guarded.after.len(), 2, "{report}");
        assert_eq!(regressions, 1, "{report}");
    }

    #[test]
    fn an_even_sample_has_the_exact_size_and_reaches_both_halves() {
        let rows: Vec<ReportRow> = (0..10)
            .map(|index| {
                ReportRow::new(
                    redex_key(&format!("case-{index}")),
                    "proof",
                    TerminalState::Pass,
                    "",
                )
            })
            .collect();
        for count in 0..=12 {
            let sample = evenly_spaced(rows.clone(), count);
            assert_eq!(sample.len(), count.min(10));
        }
        let cases: Vec<String> = evenly_spaced(rows, 2)
            .iter()
            .map(|row| row.key().case().to_owned())
            .collect();
        assert_eq!(cases, ["case-4", "case-9"]);
    }

    #[test]
    fn recount_of_an_unknown_family_is_a_usage_error() {
        let (scratch, baseline, ..) = two_family_baseline(&["jit.a", "jit.b", "jit.c"]);
        let error = recount_suite(
            &scratch.root,
            &recount_request(&baseline, "perf/no-such-family"),
        )
        .expect_err("unknown family");
        assert_eq!(error.code(), ErrorCode::Usage);
    }

    #[test]
    fn recount_rejects_a_selected_formal_failure_with_a_diagnostics_facet() {
        let (scratch, baseline, ..) = two_family_baseline(&["jit.a", "jit.b", "jit.c"]);
        let original = replace_second_proof_with_diagnostics(&baseline);
        let rows = read_receipt(&baseline).expect("well-formed baseline");
        assert_eq!(rows[1].key(), &redex_key("jit.b"));
        assert_eq!(rows[1].facet(), "diagnostics");
        let family = rows[1].family().expect("selected failure family");

        let error = recount_suite(&scratch.root, &recount_request(&baseline, &family))
            .expect_err("diagnostics cannot replace a proof failure");
        assert_eq!(error.code(), ErrorCode::SetMismatch);
        assert_eq!(
            fs::read(&baseline).expect("retained baseline"),
            original.as_bytes()
        );
    }

    #[test]
    fn recount_refuses_a_baseline_the_catalog_no_longer_contains() {
        let (_scratch, baseline, _, beta) = two_family_baseline(&["jit.a", "jit.b", "jit.c"]);
        let (smaller, _) = manifest_root("recount-smaller", &["jit.a", "jit.c"]);
        let error = recount_suite(&smaller.root, &recount_request(&baseline, &beta))
            .expect_err("jit.b is gone from the catalog");
        assert_eq!(error.code(), ErrorCode::SetMismatch);
    }

    #[test]
    fn directory_selection_has_no_sample_cap() {
        fn row(case: &str, state: TerminalState) -> ReportRow {
            ReportRow::new(redex_key(case), "proof", state, "")
        }
        let mut rows = Vec::new();
        for index in 0..251 {
            rows.push(row(&format!("stress/case-{index:04}"), TerminalState::Pass));
        }
        rows.push(row("stress/zz-fail", TerminalState::BlockingFail));
        rows.push(row("stress", TerminalState::Pass));
        rows.push(row("stress-sibling/one", TerminalState::Pass));
        rows.push(row("other/two", TerminalState::Pass));
        rows.push(row("Stress/one", TerminalState::Pass));
        for index in 251..502 {
            rows.push(row(&format!("stress/case-{index:04}"), TerminalState::Pass));
        }
        let selected = select_directory_rows(rows, "stress");
        let actual: Vec<String> = selected
            .iter()
            .map(|selected| selected.key().case().to_owned())
            .collect();
        let expected: Vec<String> = (0..502)
            .map(|index| format!("stress/case-{index:04}"))
            .collect();
        assert_eq!(actual, expected);
    }

    #[test]
    fn recount_directory_rejects_non_canonical_identifiers() {
        for directory in [
            "", "/", "a//b", "/abs", "a/../b", "../b", "./b", "a/./b", ".", "..", "a\\b",
        ] {
            let error = normalize_recount_directory(directory).expect_err("non-canonical");
            assert_eq!(error.code(), ErrorCode::Usage, "{directory:?}");
        }
        assert_eq!(
            normalize_recount_directory("alpha/").expect("trailing slash"),
            "alpha"
        );
        assert_eq!(
            normalize_recount_directory("alpha/one").expect("canonical"),
            "alpha/one"
        );
    }

    #[test]
    fn recount_suite_rejects_a_non_canonical_directory() {
        let (scratch, baseline, ..) = two_family_baseline(&["jit.a", "jit.b", "jit.c"]);
        let error = recount_suite(
            &scratch.root,
            &SuiteRecountRequest {
                catalog: "formal-redex".to_owned(),
                runner: "redex".to_owned(),
                baseline,
                selector: SuiteRecountSelector::Directory {
                    directory: "a/../b".to_owned(),
                },
            },
        )
        .expect_err("non-canonical directory");
        assert_eq!(error.code(), ErrorCode::Usage);
    }

    #[test]
    fn recount_directory_without_a_passing_baseline_row_is_a_usage_error() {
        let (scratch, baseline, ..) = two_family_baseline(&["jit/a", "jit/b", "jit/c"]);
        let error = recount_suite(
            &scratch.root,
            &SuiteRecountRequest {
                catalog: "formal-redex".to_owned(),
                runner: "redex".to_owned(),
                baseline,
                selector: SuiteRecountSelector::Directory {
                    directory: "jit".to_owned(),
                },
            },
        )
        .expect_err("every row of the directory failed in the baseline");
        assert_eq!(error.code(), ErrorCode::Usage);
        assert!(
            error
                .to_string()
                .contains("no baseline row is a PASS in directory `jit`"),
            "{error}"
        );
    }

    #[test]
    fn fourslash_directory_exclusion_is_rejected_at_run_merge_and_recount() {
        const INTERNAL_ID: &str =
            "typescript-7.0.2/fourslash/tests/cases/fourslash/internalGoToMarker.ts#default#parse";
        const PUBLIC_ID: &str = "typescript-7.0.2/fourslash/tests/cases/fourslash/publicNumberOfErrors.ts#default#diagnostics";
        let (scratch, _) = manifest_root_with(
            "fourslash-public",
            &[INTERNAL_ID, PUBLIC_ID],
            "typescript-7.0.2",
            |scratch| {
                scratch.write(
                    "target/authority/typescript-7.0.2-tests/tests/cases/fourslash/internalGoToMarker.ts",
                    b"//// /*1*/const n: number = 42;\n\ngoTo.marker(\"1\");\n",
                );
                scratch.write(
                    "target/authority/typescript-7.0.2-tests/tests/cases/fourslash/publicNumberOfErrors.ts",
                    b"//// /*1*/const n: number = 42;\n\ngoTo.marker(\"1\");\nverify.numberOfErrorsInCurrentFile(1);\n",
                );
                scratch.write(
                    "target/authority/typescript-7.0.2-tests/LICENSE",
                    b"Apache-2.0\n",
                );
                scratch.write(
                    "target/authority/typescript-7.0.2/.bamti-source.json",
                    format!(
                        "{{\"name\": \"typescript-7.0.2\", \"tree_digest\": \"{}\"}}\n",
                        hex(1)
                    )
                    .as_bytes(),
                );
                scratch.write(
                    "target/authority/typescript-7.0.2-tests/.bamti-source.json",
                    format!(
                        "{{\"name\": \"typescript-7.0.2-tests\", \"tree_digest\": \"{}\"}}\n",
                        hex(2)
                    )
                    .as_bytes(),
                );
                let gitignore =
                    fs::read_to_string(scratch.root.join(".gitignore")).expect("fixture gitignore");
                scratch.write(
                    ".gitignore",
                    format!("{gitignore}target/\nverification/ts-suite/\n").as_bytes(),
                );
                scratch.write(
                    "verification/classification/test262.toml",
                    b"catalog = \"test262\"\n",
                );
                let repo = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
                let code_map = fs::read(repo.join("verification/diagnostic-code-map.json"))
                    .expect("repository diagnostic code map");
                scratch.write("verification/diagnostic-code-map.json", &code_map);
                let authority = scratch.root.join("target/authority/typescript-7.0.2-tests");
                fs::create_dir_all(scratch.root.join(DEFAULT_SNAPSHOT_REL)).expect("snapshot root");
                crate::suite::materialize_from_extracted(
                    &scratch.root.join(DEFAULT_SNAPSHOT_REL),
                    &authority,
                )
                .expect("tiny typescript snapshot");
            },
        );

        fn read_rows(path: &Path) -> Vec<EvidenceRow> {
            let mut reader = EvidenceReader::open(path).expect("receipt");
            let mut rows = Vec::new();
            while let Some(row) = reader.next_row().expect("row") {
                rows.push(row);
            }
            reader.finish().expect("footer");
            rows
        }
        fn by_case<'a>(rows: &'a [EvidenceRow], name: &str) -> &'a EvidenceRow {
            rows.iter()
                .find(|row| row.key().case().ends_with(name))
                .expect("row for case")
        }

        let receipts = scratch.root.join("receipts");
        let receipt = receipts.join("shard-0.jsonl");
        let report = run_suite(
            &scratch.root,
            &SuiteRunRequest {
                catalog: "typescript-7.0.2".to_owned(),
                shard: ShardSpec::unsharded(),
                receipt: receipt.clone(),
                runner: "compiler".to_owned(),
                platform: bamts_platform::host_triple(),
                execution: ExecutionBinding::local_for_tests(),
            },
        )
        .expect("real compiler run");
        assert_eq!(report.rows, 2);
        let run_rows = read_rows(&receipt);
        assert_eq!(run_rows.len(), 2);
        let internal = by_case(&run_rows, "internalGoToMarker.ts");
        let public_row = by_case(&run_rows, "publicNumberOfErrors.ts");
        assert_eq!(
            internal.state(),
            TerminalState::InapplicableLanguageService,
            "internal DSL-only case is the exact exclusion"
        );
        assert_eq!(
            public_row.state(),
            TerminalState::BlockingFail,
            "public operation must reach the lane, not the directory exclusion: {}",
            public_row.detail()
        );

        let case_bytes = fs::read(scratch.root.join(
            "target/authority/typescript-7.0.2-tests/tests/cases/fourslash/internalGoToMarker.ts",
        ))
        .expect("internal case bytes");
        let expected_digest = {
            use sha2::{Digest as _, Sha256};
            format!("{:x}", Sha256::digest(&case_bytes))
        };
        assert_eq!(internal.artifacts().get("parse"), Some(&expected_digest));

        let merged = scratch.root.join("merged.jsonl");
        let merge_report = merge_suite(
            &scratch.root,
            &SuiteMergeRequest {
                catalog: "typescript-7.0.2".to_owned(),
                receipts: receipts.clone(),
                out: merged.clone(),
                publish: PublishMode::Replace,
            },
        )
        .expect("merge");
        assert_eq!(merge_report.rows, 2);
        assert_eq!(merge_report.states.get("BLOCKING_FAIL"), Some(&1));
        assert_eq!(
            merge_report.states.get("INAPPLICABLE_LANGUAGE_SERVICE"),
            Some(&1)
        );
        let merged_rows = read_rows(&merged);
        assert_eq!(merged_rows, run_rows);

        let report_rows = crate::sweep_report::read_receipt(&merged).expect("merged report rows");
        let public_report = report_rows
            .iter()
            .find(|row| row.key().case().ends_with("publicNumberOfErrors.ts"))
            .expect("public report row");
        let family = public_report.family().expect("public blocking family");
        let recount = recount_suite(
            &scratch.root,
            &SuiteRecountRequest {
                catalog: "typescript-7.0.2".to_owned(),
                runner: "compiler".to_owned(),
                baseline: merged.clone(),
                selector: SuiteRecountSelector::Family { family, guard: 0 },
            },
        )
        .expect("public family recount");
        assert_eq!(recount.before.len(), 1);
        assert_eq!(recount.after.len(), 1);
        assert_eq!(recount.after[0].key(), public_row.key());
        assert_eq!(recount.after[0].state(), TerminalState::BlockingFail);
    }

    mod release_index {
        use super::*;

        const INDEX: &str = "verification/release/typescript-7.0.2.json";

        fn candidate(label: &str) -> Scratch {
            let (scratch, _) = manifest_root(label, &["jit.a"]);
            git_probe(
                &scratch.root,
                &["config", "--local", "user.name", "bamts-suite-test"],
            )
            .expect("set fixture author");
            git_probe(
                &scratch.root,
                &["config", "--local", "user.email", "suite@example.invalid"],
            )
            .expect("set fixture email");
            scratch
        }

        fn commit_path(root: &Path, path: &str) {
            git_probe(root, &["add", "-f", "--", path]).expect("stage fixture path");
            git_probe(root, &["commit", "-qm", path]).expect("commit fixture path");
        }

        #[test]
        fn only_the_exact_regular_index_preserves_candidate_identity() {
            let scratch = candidate("release-index");
            let root = &scratch.root;
            let baseline = candidate_tree_digest(root).expect("clean candidate");
            scratch.write(INDEX, br#"{"attempt":1}"#);
            assert_eq!(
                candidate_tree_digest(root).expect("untracked index"),
                baseline
            );
            commit_path(root, INDEX);
            assert_eq!(
                candidate_tree_digest(root).expect("committed index"),
                baseline
            );
            scratch.write(INDEX, br#"{"attempt":2}"#);
            assert_eq!(
                candidate_tree_digest(root).expect("modified index"),
                baseline
            );

            install_index_rules(&scratch);
            let mut previous = candidate_tree_digest(root).expect("candidate with index rules");
            for path in [
                "verification/release/typescript-7.0.3.json",
                "verification/release/history/typescript-7.0.2.json",
            ] {
                scratch.write(path, br#"{"attempt":1}"#);
                let error = candidate_tree_digest(root).expect_err("untracked source");
                assert_eq!(error.code(), ErrorCode::Schema, "{path}");
                commit_path(root, path);
                let current = candidate_tree_digest(root).expect("committed source");
                assert_ne!(current, previous, "{path}");
                previous = current;
            }
        }

        const CASE_VARIANT: &str = "verification/release/TypeScript-7.0.2.json";

        fn install_index_rules(scratch: &Scratch) {
            scratch.write(
                ".gitignore",
                include_bytes!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../.gitignore")),
            );
            commit_path(&scratch.root, ".gitignore");
        }

        fn enable_case_folding(root: &Path) {
            git_probe(root, &["config", "--local", "core.ignoreCase", "true"])
                .expect("enable case folding in fixture");
        }

        fn assert_dirty_source(root: &Path, path: &str) {
            let error = candidate_tree_digest(root).expect_err("dirty source");
            assert_eq!(error.code(), ErrorCode::Schema, "{path}");
        }

        fn assert_source_commit(root: &Path, path: &str, baseline: &RunBinding) {
            let untracked =
                current_run_binding(root, "formal-redex").expect_err("untracked source");
            assert_eq!(untracked.code(), ErrorCode::Schema, "{path}");
            commit_path(root, path);
            let committed = current_run_binding(root, "formal-redex").expect("committed source");
            assert_eq!(
                baseline.first_mismatch_field(&committed),
                Some("candidate_tree_digest"),
                "{path}"
            );
        }

        #[test]
        fn children_of_a_directory_at_the_index_path_are_source() {
            let scratch = candidate("release-index-directory");
            let root = &scratch.root;
            install_index_rules(&scratch);
            let baseline = current_run_binding(root, "formal-redex").expect("clean candidate");
            let child = format!("{INDEX}/child.ts");
            scratch.write(&child, b"export const value = 1;");
            assert_source_commit(root, &child, &baseline);

            let sibling = format!("{INDEX}/other.ts");
            let untracked = scratch.write(&sibling, b"export const other = 2;");
            assert_dirty_source(root, &sibling);
            fs::remove_file(untracked).expect("remove untracked sibling");

            scratch.write(&child, b"export const value = 42;");
            assert_dirty_source(root, &child);
        }

        #[test]
        fn regular_file_at_the_release_directory_path_is_source() {
            let scratch = candidate("release-index-file-ancestor");
            let root = &scratch.root;
            install_index_rules(&scratch);
            let baseline = candidate_tree_digest(root).expect("clean candidate");
            let path = "verification/release";
            scratch.write(path, b"source");
            commit_path(root, path);
            assert_ne!(
                candidate_tree_digest(root).expect("committed ordinary file"),
                baseline
            );
            scratch.write(path, b"edited source");
            assert_dirty_source(root, path);
        }

        #[cfg(unix)]
        #[test]
        fn symlinked_checkout_preserves_candidate_identity_and_rejects_an_ignored_index_link() {
            let scratch = candidate("release-index-root");
            let root = &scratch.root;
            let parent = Scratch::new("release-index-root-parent");
            let checkout = parent.root.join("checkout");
            std::os::unix::fs::symlink(root, &checkout).expect("link to fixture checkout");
            install_index_rules(&scratch);
            assert_eq!(
                candidate_tree_digest(&checkout).expect("clean symlinked checkout"),
                candidate_tree_digest(root).expect("clean physical checkout")
            );

            fs::create_dir_all(root.join("verification/release")).expect("release directory");
            std::os::unix::fs::symlink("../manifest.lock.json", root.join(INDEX))
                .expect("link to regular file");
            git_probe(root, &["check-ignore", "-q", "--", INDEX]).expect("Git ignores the link");
            assert_dirty_source(root, INDEX);
            assert_dirty_source(&checkout, INDEX);
        }

        #[cfg(unix)]
        #[test]
        fn committed_symlink_ancestor_cannot_redirect_the_release_index() {
            let scratch = candidate("release-index-link-ancestor");
            let root = &scratch.root;
            install_index_rules(&scratch);
            let baseline = current_run_binding(root, "formal-redex").expect("clean candidate");
            let path = "verification/release";
            let link = root.join(path);
            std::os::unix::fs::symlink("../vendor", &link).expect("link to fixture directory");
            assert_source_commit(root, path, &baseline);

            fs::remove_file(&link).expect("remove fixture link");
            std::os::unix::fs::symlink("..", &link).expect("retarget link to fixture root");
            assert_dirty_source(root, path);
        }

        #[test]
        fn case_variant_ignored_by_git_still_binds_as_source() {
            let scratch = candidate("release-index-case");
            let root = &scratch.root;
            enable_case_folding(root);
            install_index_rules(&scratch);
            let baseline = current_run_binding(root, "formal-redex").expect("clean candidate");
            scratch.write(CASE_VARIANT, br#"{"attempt":1}"#);
            git_probe(root, &["check-ignore", "-q", "--", CASE_VARIANT])
                .expect("Git ignores the alias");
            assert_source_commit(root, CASE_VARIANT, &baseline);
        }

        #[test]
        fn case_variant_directory_child_is_source_even_when_git_folds_case() {
            let scratch = candidate("release-index-case-directory");
            let root = &scratch.root;
            enable_case_folding(root);
            install_index_rules(&scratch);
            let baseline = candidate_tree_digest(root).expect("clean candidate");
            let child = format!("{CASE_VARIANT}/child.ts");
            scratch.write(&child, b"export const value = 1;");
            assert_dirty_source(root, &child);
            commit_path(root, &child);
            assert_ne!(
                candidate_tree_digest(root).expect("committed child"),
                baseline
            );
        }

        #[cfg(unix)]
        #[test]
        fn ignored_index_symlink_is_dirty_until_committed_as_source() {
            for path in [INDEX, CASE_VARIANT] {
                let scratch = candidate("release-index-symlink");
                let root = &scratch.root;
                install_index_rules(&scratch);
                if path == CASE_VARIANT {
                    enable_case_folding(root);
                }
                let baseline = candidate_tree_digest(root).expect("clean candidate");
                let index = scratch.write(INDEX, br#"{"attempt":1}"#);
                assert_eq!(
                    candidate_tree_digest(root).expect("ignored index"),
                    baseline
                );
                fs::remove_file(index).expect("remove regular index");
                std::os::unix::fs::symlink("../manifest.lock.json", root.join(path))
                    .expect("link to regular file");
                git_probe(root, &["check-ignore", "-q", "--", path]).expect("Git ignores the link");
                assert_dirty_source(root, path);
                commit_path(root, path);
                assert_ne!(
                    candidate_tree_digest(root).expect("committed link"),
                    baseline,
                    "{path}"
                );
            }
        }
    }

    /// Landing a generated receipt through every lifecycle phase — untracked,
    /// staged, committed, modified, deleted, and re-added — never perturbs the
    /// projected candidate-source digest. Only the receipt changes; the
    /// candidate identity it is bound to must not.
    #[test]
    fn receipt_landing_transaction_is_tree_invariant() {
        let (scratch, _) = manifest_root("landing-invariance", &["jit.a"]);
        let run_git = |args: &[&str]| {
            let status = std::process::Command::new("git")
                .args(args)
                .current_dir(&scratch.root)
                .status()
                .expect("run git");
            assert!(status.success(), "git {args:?}");
        };
        let commit = |message: &str| {
            run_git(&[
                "-c",
                "user.name=bamts-suite-test",
                "-c",
                "user.email=suite@example.invalid",
                "commit",
                "-qm",
                message,
            ]);
        };
        // The shared fixture's `.gitignore` hides `*.jsonl` so unrelated tests
        // can scatter scratch receipts; this test needs the real project
        // policy, which ignores only build output, so a fresh receipt is
        // genuinely untracked and visible to `git status`.
        scratch.write(".gitignore", b"/target/\n");
        run_git(&["add", "-A"]);
        commit("realistic gitignore");

        let baseline = candidate_tree_digest(&scratch.root).expect("clean baseline digest");

        // Untracked.
        let receipt = scratch.write("verification/receipts/a.jsonl", b"receipt-v1");
        assert_eq!(
            candidate_tree_digest(&scratch.root).expect("untracked output digest"),
            baseline,
            "an untracked generated output must not perturb the projection"
        );

        // Staged.
        run_git(&["add", "verification/receipts/a.jsonl"]);
        assert_eq!(
            candidate_tree_digest(&scratch.root).expect("staged output digest"),
            baseline,
            "a staged generated output must not perturb the projection"
        );

        // Committed.
        commit("land receipt");
        assert_eq!(
            candidate_tree_digest(&scratch.root).expect("committed output digest"),
            baseline,
            "a committed generated output must not perturb the projection"
        );

        // Modified, untracked.
        fs::write(&receipt, b"receipt-v2").expect("rewrite receipt");
        assert_eq!(
            candidate_tree_digest(&scratch.root).expect("modified output digest"),
            baseline,
            "an untracked modification to a generated output must not perturb the projection"
        );

        // Deleted, untracked.
        fs::remove_file(&receipt).expect("delete receipt");
        assert_eq!(
            candidate_tree_digest(&scratch.root).expect("deleted output digest"),
            baseline,
            "an untracked deletion of a generated output must not perturb the projection"
        );

        // Deletion committed.
        run_git(&["add", "-A"]);
        commit("remove receipt");
        assert_eq!(
            candidate_tree_digest(&scratch.root).expect("committed deletion digest"),
            baseline,
            "committing the removal of a generated output must not perturb the projection"
        );

        // Re-added as output only, committed.
        scratch.write("verification/receipts/a.jsonl", b"receipt-v3");
        run_git(&["add", "-A"]);
        commit("re-land receipt");
        assert_eq!(
            candidate_tree_digest(&scratch.root).expect("re-landed output digest"),
            baseline,
            "re-landing a generated output must not perturb the projection"
        );
    }

    /// A source file staged in the index — never committed — dirties the tree
    /// and is refused; a v2 receipt requires a clean committed tree.
    #[test]
    fn staged_source_file_is_rejected_by_dirty_gate() {
        let (scratch, _) = manifest_root("staged-source", &["jit.a"]);
        let run_git = |args: &[&str]| {
            let status = std::process::Command::new("git")
                .args(args)
                .current_dir(&scratch.root)
                .status()
                .expect("run git");
            assert!(status.success(), "git {args:?}");
        };
        candidate_tree_digest(&scratch.root).expect("clean baseline");

        scratch.write("src/feature.ts", b"// new source");
        run_git(&["add", "src/feature.ts"]);
        let error =
            candidate_tree_digest(&scratch.root).expect_err("staged source must be refused");
        assert_eq!(error.code(), ErrorCode::Schema);
    }

    /// A new source file that is merely untracked — never staged — dirties the
    /// tree exactly the same way a staged one does.
    #[test]
    fn untracked_source_file_is_rejected_by_dirty_gate() {
        let (scratch, _) = manifest_root("untracked-source", &["jit.a"]);
        candidate_tree_digest(&scratch.root).expect("clean baseline");

        scratch.write("src/feature.ts", b"// untracked source");
        let error =
            candidate_tree_digest(&scratch.root).expect_err("untracked source must be refused");
        assert_eq!(error.code(), ErrorCode::Schema);
    }

    /// A real, committed source change permanently moves the candidate
    /// identity, so a binding captured beforehand is provably stale afterward:
    /// `first_mismatch_field` names exactly `candidate_tree_digest`, with
    /// every other bound field — authority, harness, binary, toolchain —
    /// unchanged.
    #[test]
    fn committed_source_change_produces_stale_binding() {
        let (scratch, _) = manifest_root("committed-source", &["jit.a"]);
        let run_git = |args: &[&str]| {
            let status = std::process::Command::new("git")
                .args(args)
                .current_dir(&scratch.root)
                .status()
                .expect("run git");
            assert!(status.success(), "git {args:?}");
        };
        let commit = |message: &str| {
            run_git(&[
                "-c",
                "user.name=bamts-suite-test",
                "-c",
                "user.email=suite@example.invalid",
                "commit",
                "-qm",
                message,
            ]);
        };
        let stale_binding =
            current_run_binding(&scratch.root, "formal-redex").expect("binding before change");

        scratch.write("src/feature.ts", b"// source changed");
        run_git(&["add", "src/feature.ts"]);
        commit("source change");

        let fresh_binding =
            current_run_binding(&scratch.root, "formal-redex").expect("binding after change");
        assert_eq!(
            stale_binding.first_mismatch_field(&fresh_binding),
            Some("candidate_tree_digest"),
            "a receipt captured before the source change must be rejected as stale"
        );
    }

    /// The capture must be an atomic snapshot of one committed tree: if
    /// `HEAD` moves while the dirty gate and enumeration run, the torn read
    /// must be refused, never digested. Replaying a capture against a tree
    /// that a later commit displaced is that torn read, made deterministic.
    #[test]
    fn head_move_during_capture_is_refused() {
        let (scratch, _) = manifest_root("moved-head", &["jit.a"]);
        let run_git = |args: &[&str]| {
            let status = std::process::Command::new("git")
                .args(args)
                .current_dir(&scratch.root)
                .status()
                .expect("run git");
            assert!(status.success(), "git {args:?}");
        };
        let commit = |message: &str| {
            run_git(&[
                "-c",
                "user.name=bamts-suite-test",
                "-c",
                "user.email=suite@example.invalid",
                "commit",
                "-qm",
                message,
            ]);
        };
        let stale_tree = resolve_head_tree(&scratch.root).expect("resolve committed tree");

        scratch.write("src/feature.ts", b"// source");
        run_git(&["add", "src/feature.ts"]);
        commit("head moves mid-capture");

        let error = candidate_tree_digest_against(&scratch.root, &stale_tree)
            .expect_err("a capture overtaken by a commit must be refused");
        assert_eq!(error.code(), ErrorCode::Digest);

        let fresh_tree = resolve_head_tree(&scratch.root).expect("resolve moved tree");
        candidate_tree_digest_against(&scratch.root, &fresh_tree)
            .expect("a capture over one stable tree succeeds");
    }

    /// A worktree write between the status probe and the end of the capture
    /// must be refused even when HEAD never moves: the re-probe compares
    /// full status bytes, so any dirt the first probe missed fails closed.
    /// Replays the torn read deterministically through two captures.
    #[test]
    fn worktree_dirt_between_probes_is_refused() {
        let (scratch, _) = manifest_root("dirt-between-probes", &["jit.a"]);
        let before = capture_worktree_status(&scratch.root).expect("capture clean status");
        scratch.write("src/late.ts", b"// late write");
        let after = capture_worktree_status(&scratch.root).expect("capture dirty status");
        assert_ne!(
            before, after,
            "a mid-capture write must change the status bytes"
        );
        assert!(
            worktree_status_stable(&before, &after).is_err(),
            "changed status bytes must refuse the snapshot"
        );
        let steady = capture_worktree_status(&scratch.root).expect("recapture status");
        worktree_status_stable(&after, &steady).expect("stable status must accept");
    }

    /// A rename whose original path is candidate source is refused even though
    /// its destination lands at an eligible output path: the projection reads
    /// both sides of a rename record, and cannot let a source edit disguise
    /// itself as a generated output by walking through one.
    #[test]
    fn rename_source_to_output_path_is_rejected() {
        let (scratch, _) = manifest_root("rename-source-to-output", &["jit.a"]);
        let run_git = |args: &[&str]| {
            let status = std::process::Command::new("git")
                .args(args)
                .current_dir(&scratch.root)
                .status()
                .expect("run git");
            assert!(status.success(), "git {args:?}");
        };
        let commit = |message: &str| {
            run_git(&[
                "-c",
                "user.name=bamts-suite-test",
                "-c",
                "user.email=suite@example.invalid",
                "commit",
                "-qm",
                message,
            ]);
        };
        scratch.write(".gitignore", b"/target/\n");
        run_git(&["add", "-A"]);
        commit("realistic gitignore");
        scratch.write("src/feature.ts", b"// source");
        run_git(&["add", "src/feature.ts"]);
        commit("add source");
        candidate_tree_digest(&scratch.root).expect("clean before rename");

        // `git mv` never creates the destination directory itself.
        fs::create_dir_all(scratch.root.join("verification/receipts"))
            .expect("create destination directory");
        run_git(&[
            "mv",
            "src/feature.ts",
            "verification/receipts/feature.jsonl",
        ]);
        let error = candidate_tree_digest(&scratch.root)
            .expect_err("a rename from source to an output-eligible path must be refused");
        assert_eq!(error.code(), ErrorCode::Schema);
    }

    /// A rename whose destination is candidate source is refused even though
    /// its original path was a generated output: an output cannot walk itself
    /// out of the exclusion set and start masquerading as source either.
    #[test]
    fn rename_output_to_source_path_is_rejected() {
        let (scratch, _) = manifest_root("rename-output-to-source", &["jit.a"]);
        let run_git = |args: &[&str]| {
            let status = std::process::Command::new("git")
                .args(args)
                .current_dir(&scratch.root)
                .status()
                .expect("run git");
            assert!(status.success(), "git {args:?}");
        };
        let commit = |message: &str| {
            run_git(&[
                "-c",
                "user.name=bamts-suite-test",
                "-c",
                "user.email=suite@example.invalid",
                "commit",
                "-qm",
                message,
            ]);
        };
        scratch.write(".gitignore", b"/target/\n");
        run_git(&["add", "-A"]);
        commit("realistic gitignore");
        scratch.write("verification/receipts/feature.jsonl", b"{}");
        run_git(&["add", "verification/receipts/feature.jsonl"]);
        commit("add output");
        candidate_tree_digest(&scratch.root).expect("clean before rename");

        // `git mv` never creates the destination directory itself.
        fs::create_dir_all(scratch.root.join("src")).expect("create destination directory");
        run_git(&[
            "mv",
            "verification/receipts/feature.jsonl",
            "src/feature.txt",
        ]);
        let error = candidate_tree_digest(&scratch.root)
            .expect_err("a rename from an output-eligible path to source must be refused");
        assert_eq!(error.code(), ErrorCode::Schema);
    }

    /// A staged rename between two output-eligible paths stays on the exempt
    /// side of the boundary on both ends, so it must not dirty the tree. This
    /// is the contrasting case to the two tests above: only a boundary
    /// crossing is refused, not every rename record that touches an output.
    #[test]
    fn rename_within_output_set_is_invariant() {
        let (scratch, _) = manifest_root("rename-within-output", &["jit.a"]);
        let run_git = |args: &[&str]| {
            let status = std::process::Command::new("git")
                .args(args)
                .current_dir(&scratch.root)
                .status()
                .expect("run git");
            assert!(status.success(), "git {args:?}");
        };
        let commit = |message: &str| {
            run_git(&[
                "-c",
                "user.name=bamts-suite-test",
                "-c",
                "user.email=suite@example.invalid",
                "commit",
                "-qm",
                message,
            ]);
        };
        scratch.write(".gitignore", b"/target/\n");
        run_git(&["add", "-A"]);
        commit("realistic gitignore");
        scratch.write("verification/receipts/old.jsonl", b"{}");
        run_git(&["add", "verification/receipts/old.jsonl"]);
        commit("add output");
        let baseline = candidate_tree_digest(&scratch.root).expect("clean baseline");

        run_git(&[
            "mv",
            "verification/receipts/old.jsonl",
            "verification/receipts/new.jsonl",
        ]);
        let digest = candidate_tree_digest(&scratch.root)
            .expect("a rename between two output-eligible paths must not dirty the tree");
        assert_eq!(
            digest, baseline,
            "renaming within the output set must not perturb the projection"
        );
    }

    /// A symlink standing at an eligible output path is source-kind, not a
    /// generated output: uncommitted, it fails the regular-file worktree
    /// check; committed, it stays retained in the projection stream instead of
    /// being excluded, so it cannot use its path to hide from candidate
    /// identity.
    #[test]
    #[cfg(unix)]
    fn symlink_at_output_path_is_retained_as_source() {
        let (scratch, _) = manifest_root("symlink-output", &["jit.a"]);
        let run_git = |args: &[&str]| {
            let status = std::process::Command::new("git")
                .args(args)
                .current_dir(&scratch.root)
                .status()
                .expect("run git");
            assert!(status.success(), "git {args:?}");
        };
        let commit = |message: &str| {
            run_git(&[
                "-c",
                "user.name=bamts-suite-test",
                "-c",
                "user.email=suite@example.invalid",
                "commit",
                "-qm",
                message,
            ]);
        };
        scratch.write(".gitignore", b"/target/\n");
        run_git(&["add", "-A"]);
        commit("realistic gitignore");
        let baseline = candidate_tree_digest(&scratch.root).expect("clean baseline");

        // `symlink` does not create the directory its link path names, unlike
        // `Scratch::write`, so the receipt-set parent must exist first.
        fs::create_dir_all(scratch.root.join("verification/receipts"))
            .expect("create output directory");

        std::os::unix::fs::symlink(
            "/tmp",
            scratch.root.join("verification/receipts/link.jsonl"),
        )
        .expect("create symlink");

        // Uncommitted: an untracked symlink at an eligible output path is
        // refused — it is not a regular file, so the untracked-output
        // exemption does not apply.
        let error = candidate_tree_digest(&scratch.root)
            .expect_err("an untracked symlink at an output path must be refused");
        assert_eq!(error.code(), ErrorCode::Schema);

        run_git(&["add", "verification/receipts/link.jsonl"]);
        commit("land symlink");

        // Committed: the symlink is retained in the projection stream, not
        // excluded, so the digest changes even though its path matches the
        // output allowlist.
        let after = candidate_tree_digest(&scratch.root)
            .expect("a clean commit containing a symlink must still project");
        assert_ne!(
            after, baseline,
            "a symlink at an output path must remain bound in candidate identity"
        );
    }

    /// The mirror case of the symlink test: an executable-mode regular file is
    /// still a regular file, so it stays exempt at an eligible output path
    /// exactly like a non-executable one.
    #[test]
    #[cfg(unix)]
    fn executable_bit_generated_output_remains_exempt() {
        let (scratch, _) = manifest_root("executable-output", &["jit.a"]);
        let run_git = |args: &[&str]| {
            let status = std::process::Command::new("git")
                .args(args)
                .current_dir(&scratch.root)
                .status()
                .expect("run git");
            assert!(status.success(), "git {args:?}");
        };
        let commit = |message: &str| {
            run_git(&[
                "-c",
                "user.name=bamts-suite-test",
                "-c",
                "user.email=suite@example.invalid",
                "commit",
                "-qm",
                message,
            ]);
        };
        scratch.write(".gitignore", b"/target/\n");
        run_git(&["add", "-A"]);
        commit("realistic gitignore");
        let baseline = candidate_tree_digest(&scratch.root).expect("clean baseline");

        let output = scratch.write("verification/receipts/tool.jsonl", b"{}");
        use std::os::unix::fs::PermissionsExt;
        let mut perms = fs::metadata(&output).expect("stat output").permissions();
        perms.set_mode(0o755);
        fs::set_permissions(&output, perms).expect("chmod +x");
        run_git(&["add", "verification/receipts/tool.jsonl"]);
        commit("land executable output");

        let after = candidate_tree_digest(&scratch.root)
            .expect("an executable generated output must still project cleanly");
        assert_eq!(
            after, baseline,
            "an executable-mode generated output is still a regular file and stays exempt"
        );
    }

    /// Spaces, a leading dash, and other unusual-but-valid path bytes must
    /// neither break the `ls-tree`/`status` parsers nor confuse exact-path
    /// matching: an odd-byte output stays exempt, an odd-byte source stays
    /// bound, and neither is ever conflated with the other.
    #[test]
    fn unusual_path_bytes_are_handled_exactly() {
        let (scratch, _) = manifest_root("odd-path-bytes", &["jit.a"]);
        let run_git = |args: &[&str]| {
            let status = std::process::Command::new("git")
                .args(args)
                .current_dir(&scratch.root)
                .status()
                .expect("run git");
            assert!(status.success(), "git {args:?}");
        };
        let commit = |message: &str| {
            run_git(&[
                "-c",
                "user.name=bamts-suite-test",
                "-c",
                "user.email=suite@example.invalid",
                "commit",
                "-qm",
                message,
            ]);
        };
        scratch.write(".gitignore", b"/target/\n");
        run_git(&["add", "-A"]);
        commit("realistic gitignore");

        scratch.write("-weird source name.txt", b"v1");
        scratch.write("verification/receipts/name with space.jsonl", b"{}");
        run_git(&["add", "-A"]);
        commit("odd path bytes");
        let baseline = candidate_tree_digest(&scratch.root)
            .expect("odd path bytes must not break the ls-tree/status parsers");

        // Modifying the odd-byte OUTPUT path, untracked, must remain exempt.
        fs::write(
            scratch
                .root
                .join("verification/receipts/name with space.jsonl"),
            b"{}\n",
        )
        .expect("mutate output");
        assert_eq!(
            candidate_tree_digest(&scratch.root).expect("modified odd-path output digest"),
            baseline,
            "an odd-byte generated-output path must still be recognized by exact matching"
        );
        run_git(&[
            "checkout",
            "--",
            "verification/receipts/name with space.jsonl",
        ]);

        // Modifying the odd-byte SOURCE path, staged only, must still dirty
        // the tree.
        fs::write(scratch.root.join("-weird source name.txt"), b"v2").expect("mutate source");
        run_git(&["add", "--", "-weird source name.txt"]);
        let error = candidate_tree_digest(&scratch.root)
            .expect_err("an odd-byte source path must still be recognized as candidate source");
        assert_eq!(error.code(), ErrorCode::Schema);
    }

    /// A binding computed under the retired full-tree algorithm — the
    /// `sha256("git-tree\0" + HEAD^{tree})` digest the projection replaced —
    /// is permanently stale against the current namespaced projection, even
    /// though nothing else about the run changed: authority, candidate
    /// binary, harness, and toolchain all still match. The version bump in
    /// `CANDIDATE_SOURCE_NAMESPACE` is exactly what a legacy receipt cannot
    /// satisfy, and `first_mismatch_field` must name the one field that
    /// carries that version, `candidate_tree_digest`, and nothing else.
    #[test]
    fn domain_version_change_rejects_legacy_namespace_digest() {
        let (scratch, _) = manifest_root("legacy-namespace", &["jit.a"]);

        let mut snapshot = current_run_snapshot(&scratch.root).expect("current snapshot");
        let real_binding =
            binding_from_snapshot(&scratch.root, "formal-redex", &snapshot).expect("real binding");

        let tree_bytes = git_probe(&scratch.root, &["rev-parse", "HEAD^{tree}"])
            .expect("resolve committed tree");
        let tree = String::from_utf8_lossy(&tree_bytes).trim().to_owned();
        let legacy_digest = schema::sha256_hex(format!("git-tree\0{tree}").as_bytes());
        assert_ne!(
            legacy_digest, snapshot.candidate_tree_digest,
            "the legacy full-tree digest must differ from the current projection"
        );

        snapshot.candidate_tree_digest = legacy_digest;
        let legacy_binding = binding_from_snapshot(&scratch.root, "formal-redex", &snapshot)
            .expect("legacy-namespace binding");

        assert_eq!(
            legacy_binding.first_mismatch_field(&real_binding),
            Some("candidate_tree_digest"),
            "a receipt captured under the retired full-tree algorithm must be rejected as stale"
        );
    }
}
