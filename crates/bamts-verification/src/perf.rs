//! Performance harness schemas and the `perf_budget` measurement/comparison
//! logic (U0.8 / PB-1).
//!
//! This module owns three schema records — the pinned host fingerprint
//! ([`HostManifest`]), the benchmark manifest ([`BenchmarkManifest`]), and the
//! budget policy ([`BudgetPolicy`]) — plus the [`MeasureResult`] the runner
//! writes and `compare` re-reads.
//!
//! Host identity is matched strictly: the immutable hardware/OS fields in
//! [`HostFingerprint`] must equal the live machine or the run is
//! [`PerfErrorCode::InvalidHost`]. Runtime conditions are read from the live
//! process, matched exactly before work starts, and serialized into every
//! measurement or scorecard. Drift yields [`PerfErrorCode::InvalidConditions`].
//!
//! For S0 the measurement drives [`crate::suite::run_suite_with_telemetry`] for
//! the requested slice. `total` is the measured seam wall; the `parse`, `bind`,
//! `check`, and `emit` keys (plus the optional `scan`) carry the real frontend
//! phase telemetry aggregated across every check-backend compile the runner
//! performs. A successful run whose result omits any required phase key is a
//! [`PerfErrorCode::HarnessError`] (see [`measure`]).

use std::{
    collections::{BTreeMap, BTreeSet},
    fmt, fs,
    io::{self, Read},
    path::{Path, PathBuf},
    process::{Child, Command, ExitStatus, Stdio},
    thread,
    time::{Duration, Instant},
};

use bamts_compiler::telemetry::Phase;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

use crate::corpus::{NodeOracle, OracleLimits};
use crate::fixtures::checked_root_path;
use crate::oracle_pins;
use crate::oracles::{
    CorpusProcessBoundary, ProcessBoundary, ProcessInvocation, pinned_environment,
};
use crate::suite::{BackendFilter, RunFilterOptions, StatusFilter, run_suite_with_telemetry};

/// Schema version accepted by every perf schema loader.
pub const PERF_SCHEMA_VERSION: u32 = 2;
/// Default repeats when a benchmark omits the field.
pub const DEFAULT_REPEATS: u32 = 3;
/// Phase keys every measured result must carry (U0.9 fills real telemetry).
pub const PHASE_KEYS: [&str; 5] = ["parse", "bind", "check", "emit", "total"];

/// Terminal `perf_budget` failure code.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PerfErrorCode {
    /// The current machine does not match the pinned host identity.
    InvalidHost,
    /// A baseline was requested but is missing.
    NoBaseline,
    /// A budget threshold was exceeded.
    BudgetBreach,
    /// The fixture tree differs from the pinned manifest.
    FixtureMismatch,
    /// Runtime tuning does not satisfy the baseline-capture contract.
    InvalidConditions,
    /// The harness could not complete measurement.
    HarnessError,
    /// Command-line usage error.
    Usage,
}

impl PerfErrorCode {
    /// Stable token printed to stderr and matched by callers.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::InvalidHost => "INVALID_HOST",
            Self::NoBaseline => "NO_BASELINE",
            Self::BudgetBreach => "BUDGET_BREACH",
            Self::FixtureMismatch => "FIXTURE_MISMATCH",
            Self::InvalidConditions => "INVALID_CONDITIONS",
            Self::HarnessError => "HARNESS_ERROR",
            Self::Usage => "USAGE",
        }
    }

    /// Process exit code for this failure.
    #[must_use]
    pub const fn exit_code(self) -> i32 {
        match self {
            Self::Usage => 2,
            Self::InvalidHost => 3,
            Self::NoBaseline => 4,
            Self::BudgetBreach => 5,
            Self::HarnessError => 6,
            Self::FixtureMismatch => 7,
            Self::InvalidConditions => 8,
        }
    }
}

/// A `perf_budget` error carrying a terminal [`PerfErrorCode`] and detail.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PerfError {
    /// The terminal failure class.
    pub code: PerfErrorCode,
    /// Human-readable detail.
    pub detail: String,
}

impl PerfError {
    /// Builds a new error.
    #[must_use]
    pub fn new(code: PerfErrorCode, detail: impl Into<String>) -> Self {
        Self {
            code,
            detail: detail.into(),
        }
    }

    /// Convenience constructor for [`PerfErrorCode::HarnessError`].
    #[must_use]
    pub fn harness(detail: impl Into<String>) -> Self {
        Self::new(PerfErrorCode::HarnessError, detail)
    }

    /// Convenience constructor for [`PerfErrorCode::Usage`].
    #[must_use]
    pub fn usage(detail: impl Into<String>) -> Self {
        Self::new(PerfErrorCode::Usage, detail)
    }
}

impl fmt::Display for PerfError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code.as_str(), self.detail)
    }
}

impl std::error::Error for PerfError {}

/// Module-local result type.
pub type Result<T, E = PerfError> = std::result::Result<T, E>;

// ---------------------------------------------------------------------------
// Host fingerprint schema
// ---------------------------------------------------------------------------

/// A pinned benchmark host manifest (`perf/hosts/bh1.toml`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct HostManifest {
    /// Schema version.
    pub schema: u32,
    /// Host identifier (for example `BH1`).
    pub host: String,
    /// Immutable hardware/OS identity, matched strictly.
    pub fingerprint: HostFingerprint,
    /// Runtime measurement conditions, matched strictly.
    pub conditions: HostConditions,
    /// Evidence source for each field.
    pub source: BTreeMap<String, String>,
}

impl HostManifest {
    /// Confirms the immutable hardware/OS identity matches the machine.
    ///
    /// Runtime conditions are validated separately and yield
    /// [`PerfErrorCode::InvalidConditions`] when they drift.
    ///
    /// # Errors
    /// Returns [`PerfErrorCode::InvalidHost`] naming every mismatched identity field.
    pub fn require_match(&self, machine: &MachineFingerprint) -> Result<()> {
        require_no_host_mismatches(self.fingerprint.identity_mismatches(machine))
    }
}

/// The immutable hardware/OS identity of a benchmark host.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct HostFingerprint {
    /// `uname -r` kernel release, for example `7.0.0-28-generic`.
    pub kernel_release: String,
    /// Kernel build version tag (advisory; compared leniently).
    pub kernel_version: String,
    /// CPU architecture, for example `x86_64`.
    pub arch: String,
    /// CPU model name from `/proc/cpuinfo`.
    pub cpu_model: String,
    /// Distinct physical CPU sockets.
    pub sockets: u32,
    /// Physical cores per socket.
    pub cores_per_socket: u32,
    /// CPU microcode revision.
    pub microcode: String,
}

impl HostFingerprint {
    /// Verifies the immutable identity fields against a live machine reading.
    ///
    /// Returns the list of mismatched field names; empty means a match.
    /// `kernel_version` is compared leniently (substring) because the live
    /// string carries a build timestamp.
    #[must_use]
    pub fn identity_mismatches(&self, machine: &MachineFingerprint) -> Vec<String> {
        let mut diffs = Vec::new();
        if self.kernel_release != machine.kernel_release {
            diffs.push("kernel_release".to_owned());
        }
        if self.arch != machine.arch {
            diffs.push("arch".to_owned());
        }
        if self.cpu_model != machine.cpu_model {
            diffs.push("cpu_model".to_owned());
        }
        if self.sockets != machine.sockets {
            diffs.push("sockets".to_owned());
        }
        if self.cores_per_socket != machine.cores_per_socket {
            diffs.push("cores_per_socket".to_owned());
        }
        if self.microcode != machine.microcode {
            diffs.push("microcode".to_owned());
        }
        if !machine.kernel_version.contains(&self.kernel_version) {
            diffs.push("kernel_version".to_owned());
        }
        diffs
    }

    /// Confirms the machine matches this identity, or returns `INVALID_HOST`.
    ///
    /// # Errors
    /// Returns [`PerfErrorCode::InvalidHost`] naming the mismatched fields.
    pub fn require_match(&self, machine: &MachineFingerprint) -> Result<()> {
        require_no_host_mismatches(self.identity_mismatches(machine))
    }
}

fn require_no_host_mismatches(diffs: Vec<String>) -> Result<()> {
    if diffs.is_empty() {
        Ok(())
    } else {
        Err(PerfError::new(
            PerfErrorCode::InvalidHost,
            format!("host fingerprint mismatch on: {}", diffs.join(", ")),
        ))
    }
}

/// Runtime measurement conditions required by the pinned host manifest.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct HostConditions {
    /// Required CPU frequency governor string, matched exactly.
    pub governor: String,
    /// Required total swap in KiB, matched exactly.
    pub swap_total_kib: u64,
    /// Required calling-thread CPU affinity list, matched exactly.
    pub cpu_affinity: String,
    /// Required calling-thread NUMA policy, matched exactly.
    pub memory_policy: String,
    /// Required calling-thread NUMA node list, matched exactly.
    pub memory_nodes: String,
}

/// Conditions observed on the live process at measurement time.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ObservedConditions {
    /// Live CPU governor.
    pub governor: String,
    /// Live total swap in KiB.
    pub swap_total_kib: u64,
    /// Calling-thread CPU affinity list.
    pub cpu_affinity: String,
    /// Calling-thread NUMA policy.
    pub memory_policy: String,
    /// Calling-thread NUMA node list.
    pub memory_nodes: String,
}

impl ObservedConditions {
    /// Whether observed conditions satisfy every manifest precondition exactly.
    #[must_use]
    pub fn satisfies(&self, expected: &HostConditions) -> bool {
        self.governor == expected.governor
            && self.swap_total_kib == expected.swap_total_kib
            && self.cpu_affinity == expected.cpu_affinity
            && self.memory_policy == expected.memory_policy
            && self.memory_nodes == expected.memory_nodes
    }
}

/// A live machine fingerprint read from the host.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MachineFingerprint {
    /// `uname -r` kernel release.
    pub kernel_release: String,
    /// Kernel build version tail (from `#` onward).
    pub kernel_version: String,
    /// CPU architecture.
    pub arch: String,
    /// CPU model name.
    pub cpu_model: String,
    /// Distinct physical sockets.
    pub sockets: u32,
    /// Physical cores per socket.
    pub cores_per_socket: u32,
    /// CPU microcode revision.
    pub microcode: String,
    /// Live governor.
    pub governor: String,
    /// Live total swap (KiB).
    pub swap_total_kib: u64,
}

fn read_observed_conditions(machine: &MachineFingerprint) -> Result<ObservedConditions> {
    let placement = bamts_platform::thread_placement().map_err(platform_error)?;
    Ok(ObservedConditions {
        governor: machine.governor.clone(),
        swap_total_kib: machine.swap_total_kib,
        cpu_affinity: placement.cpu_affinity,
        memory_policy: placement.memory_policy,
        memory_nodes: placement.memory_nodes,
    })
}

fn platform_error(error: bamts_platform::PlatformError) -> PerfError {
    PerfError::harness(error.to_string())
}

fn require_conditions(observed: &ObservedConditions, expected: &HostConditions) -> Result<()> {
    if observed.satisfies(expected) {
        Ok(())
    } else {
        Err(invalid_conditions(observed, expected))
    }
}

fn read_validated_host(host: &HostManifest) -> Result<(MachineFingerprint, ObservedConditions)> {
    let machine = read_machine_fingerprint()?;
    host.require_match(&machine)?;
    let observed = read_observed_conditions(&machine)?;
    require_conditions(&observed, &host.conditions)?;
    Ok((machine, observed))
}

/// Reads the live machine fingerprint from the host.
///
/// # Errors
/// Returns [`PerfErrorCode::HarnessError`] if any host fact cannot be read
/// or parsed.
pub fn read_machine_fingerprint() -> Result<MachineFingerprint> {
    let facts = bamts_platform::machine_facts().map_err(platform_error)?;
    Ok(MachineFingerprint {
        kernel_release: facts.kernel_release,
        kernel_version: facts.kernel_version,
        arch: std::env::consts::ARCH.to_owned(),
        cpu_model: facts.cpu_model,
        sockets: facts.sockets,
        cores_per_socket: facts.cores_per_socket,
        microcode: facts.microcode,
        governor: facts.governor,
        swap_total_kib: facts.swap_total_kib,
    })
}

// ---------------------------------------------------------------------------
// Benchmark manifest schema
// ---------------------------------------------------------------------------

/// The benchmark manifest (`perf/benchmarks.toml`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct BenchmarkManifest {
    /// Schema version.
    pub schema: u32,
    /// Benchmarks, one or more per slice.
    #[serde(rename = "benchmark")]
    pub benchmarks: Vec<Benchmark>,
    /// Pinned workload inputs and generated boundaries.
    #[serde(default, rename = "fixture")]
    pub fixtures: Vec<Fixture>,
}

/// A workload fixture pinned by the performance manifest.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Fixture {
    pub id: String,
    pub group: FixtureGroup,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub path: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub sha256: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub bytes: Option<u64>,
    pub origin: FixtureOrigin,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub source_archive: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub source_path: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub spec: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub tree_sha256: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub file_count: Option<u64>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub input_fixture: Option<String>,
    #[serde(default)]
    pub argv: Vec<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub generator: Option<String>,
    #[serde(default)]
    pub params: BTreeMap<String, u64>,
}

/// Closed workload role for a fixture.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum FixtureGroup {
    Bench,
    CliStartup,
    Corpus,
    Boundary,
}

/// Provenance class for a workload fixture.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum FixtureOrigin {
    Generated,
    TypescriptSuite,
    Corpus,
}

impl BenchmarkManifest {
    /// Finds the first benchmark owned by `slice` (case-insensitive).
    #[must_use]
    pub fn find_slice(&self, slice: &str) -> Option<&Benchmark> {
        let needle = slice.to_ascii_lowercase();
        self.benchmarks
            .iter()
            .find(|entry| entry.slice.to_ascii_lowercase() == needle)
    }
}

/// One benchmark entry.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Benchmark {
    /// Stable benchmark id.
    pub id: String,
    /// Owning slice id (`s0`…`s11`).
    pub slice: String,
    /// Input path relative to the materialized suite root.
    pub input: String,
    /// Measured facets.
    pub facets: Vec<String>,
    /// Measured backends.
    pub backends: Vec<String>,
    /// Baseline-artifact path.
    pub expected: String,
    /// Whether this slice is selected for the budget gate.
    #[serde(default)]
    pub selected: bool,
    /// Independent runs per measurement.
    #[serde(default = "default_repeats")]
    pub repeats: u32,
    /// Per-run timeout in milliseconds.
    pub timeout_ms: u64,
}

const fn default_repeats() -> u32 {
    DEFAULT_REPEATS
}

// ---------------------------------------------------------------------------
// Budget policy schema
// ---------------------------------------------------------------------------

/// The budget policy (`perf/budgets.toml`).
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct BudgetPolicy {
    /// Schema version.
    pub schema: u32,
    /// Wall-time ratio thresholds (candidate/base).
    pub wall_ratio: WallRatioPolicy,
    /// Peak RSS budgets.
    pub rss: RssPolicy,
    /// Release scorecard comparator.
    pub release: ReleasePolicy,
}

/// Wall-time ratio thresholds.
#[derive(Debug, Clone, Copy, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct WallRatioPolicy {
    /// p50 ratio ceiling.
    pub p50: f64,
    /// p95 ratio ceiling.
    pub p95: f64,
    /// p99 ratio ceiling.
    pub p99: f64,
}

/// Peak RSS budgets: `C <= B + max(abs, rel * B)`.
#[derive(Debug, Clone, Copy, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RssPolicy {
    /// p50 absolute floor (bytes).
    pub p50_abs_bytes: u64,
    /// p50 relative fraction.
    pub p50_rel: f64,
    /// p95 absolute floor (bytes).
    pub p95_abs_bytes: u64,
    /// p95 relative fraction.
    pub p95_rel: f64,
}

/// Artifact-byte budgets: `C <= B + max(abs, rel * B)`.
///
/// Not currently wired into [`BudgetPolicy`] or [`evaluate_budgets`]: the
/// harness does not yet measure emitted artifact size, so the budget is
/// removed from the policy to avoid advertising a gate it cannot perform.
/// Retained as a pub type so downstream re-exports remain valid until the
/// measurement lands and it can be re-wired.
#[derive(Debug, Clone, Copy, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ArtifactPolicy {
    /// p50 absolute floor (bytes).
    pub p50_abs_bytes: u64,
    /// p50 relative fraction.
    pub p50_rel: f64,
}

/// Release scorecard comparator vs official upstream TypeScript.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ReleasePolicy {
    /// Upstream comparator id, for example `typescript@7.0.2`.
    pub comparator: String,
    /// p95 wall ratio ceiling vs upstream.
    pub p95_ratio: f64,
    /// Geomean ratio ceiling vs upstream.
    pub geomean_ratio: f64,
}

// ---------------------------------------------------------------------------
// Measured result
// ---------------------------------------------------------------------------

/// Nearest-rank quantiles for one metric.
#[derive(Debug, Clone, Copy, PartialEq, Serialize, Deserialize)]
pub struct Quantiles {
    /// 50th percentile.
    pub p50: f64,
    /// 95th percentile.
    pub p95: f64,
    /// 99th percentile.
    pub p99: f64,
}

impl Quantiles {
    /// All-zero placeholder quantiles.
    #[must_use]
    pub const fn zero() -> Self {
        Self {
            p50: 0.0,
            p95: 0.0,
            p99: 0.0,
        }
    }

    /// Computes nearest-rank quantiles over `samples`.
    #[must_use]
    pub fn from_samples(samples: &[f64]) -> Self {
        Self {
            p50: nearest_rank(samples, 0.50),
            p95: nearest_rank(samples, 0.95),
            p99: nearest_rank(samples, 0.99),
        }
    }
}

/// Nearest-rank quantile over an unsorted sample slice.
#[must_use]
pub fn nearest_rank(samples: &[f64], q: f64) -> f64 {
    if samples.is_empty() {
        return 0.0;
    }
    let mut sorted = samples.to_vec();
    sorted.sort_by(|a, b| a.partial_cmp(b).unwrap_or(std::cmp::Ordering::Equal));
    let count = sorted.len();
    let rank = (q * count as f64).ceil() as usize;
    let index = rank.saturating_sub(1).min(count - 1);
    sorted[index]
}

/// A baseline embedded in a measured result for comparison.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Baseline {
    /// Source path or comparator id.
    pub source: String,
    /// Base total wall time (ms) quantiles.
    pub wall_ms: Quantiles,
    /// Base peak RSS (bytes) quantiles.
    pub rss_bytes: Quantiles,
    /// Optional release comparator baseline.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub release: Option<ReleaseBaseline>,
}

/// A release-comparator baseline (candidate vs upstream TypeScript).
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct ReleaseBaseline {
    /// Upstream comparator id.
    pub comparator: String,
    /// Candidate/upstream wall p95 ratio.
    pub wall_p95_ratio: f64,
    /// Candidate/upstream geomean ratio.
    pub geomean_ratio: f64,
}

/// The measurement result written by `measure` and read by `compare`.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct MeasureResult {
    /// Schema version.
    pub schema: u32,
    /// Host id.
    pub host: String,
    /// Measured slice.
    pub slice: String,
    /// Benchmark id.
    pub benchmark_id: String,
    /// Host identity captured at measurement (re-checked by `compare`).
    pub fingerprint: HostFingerprint,
    /// Expected runtime conditions (re-checked by `compare`).
    pub conditions_expected: HostConditions,
    /// Live conditions observed at measurement.
    pub conditions_observed: ObservedConditions,
    /// Whether observed conditions satisfied the manifest preconditions.
    pub conditions_match: bool,
    /// Independent runs performed.
    pub repeats: u32,
    /// Phase wall-time quantiles (ms) keyed by [`PHASE_KEYS`].
    pub phases: BTreeMap<String, Quantiles>,
    /// Peak RSS (bytes) quantiles.
    pub rss_bytes: Quantiles,
    /// Optional baseline for ratio comparison.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub baseline: Option<Baseline>,
    /// Whether this slice is selected for the budget gate.
    #[serde(default)]
    pub selected: bool,
}

/// Compiler measurements captured under a pinned host contract.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Scorecard {
    pub schema: u32,
    pub comparator: String,
    pub node_version: String,
    pub host: String,
    pub fingerprint: HostFingerprint,
    pub conditions_expected: HostConditions,
    pub conditions_observed: ObservedConditions,
    pub conditions_match: bool,
    pub repeats: u32,
    pub fixtures: BTreeMap<String, FixtureScore>,
}

/// Comparator measurements and their retained raw evidence for one pinned fixture.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct FixtureScore {
    pub wall_ms: Quantiles,
    #[serde(default)]
    pub wall_ms_max: f64,
    #[serde(default)]
    pub wall_ms_samples: Vec<f64>,
    pub rss_bytes: Quantiles,
    #[serde(default)]
    pub rss_bytes_max: u64,
    #[serde(default)]
    pub rss_bytes_samples: Vec<u64>,
    pub argv: Vec<String>,
    pub exit_code: i32,
}

/// Inputs to [`capture_scorecard`].
#[derive(Debug, Clone)]
pub struct ScorecardOptions {
    pub host_path: PathBuf,
    pub manifest_path: PathBuf,
    pub out_path: PathBuf,
    pub workspace_root: PathBuf,
}

#[derive(Clone, Copy)]
struct ScorecardFixture {
    id: &'static str,
    path: &'static str,
    exit_code: i32,
}

const SCORECARD_REPEATS: usize = 30;
const SCORECARD_TIMEOUT: Duration = Duration::from_secs(120);
const CANDIDATE_PROGRAM: &str = "target/release/bamts";

pub(crate) enum ScorecardCompiler {
    TypeScript,
    Candidate(sha2::digest::Output<Sha256>),
}

pub(crate) struct ScorecardInputs<'a> {
    pub(crate) root: PathBuf,
    host: HostManifest,
    manifest: BenchmarkManifest,
    out_path: &'a Path,
}

const SCORECARD_FIXTURES: [ScorecardFixture; 5] = [
    ScorecardFixture {
        id: "bench-checker-ts",
        path: "perf/fixtures/upstream/checker.ts",
        exit_code: 1,
    },
    ScorecardFixture {
        id: "bench-dom-dts",
        path: "perf/fixtures/upstream/dom.generated.d.ts",
        exit_code: 2,
    },
    ScorecardFixture {
        id: "bench-empty-ts",
        path: "perf/fixtures/upstream/empty.ts",
        exit_code: 0,
    },
    ScorecardFixture {
        id: "bench-herebyfile",
        path: "perf/fixtures/upstream/Herebyfile.mjs",
        exit_code: 1,
    },
    ScorecardFixture {
        id: "bench-jsx-complexity",
        path: "perf/fixtures/upstream/jsxComplexSignatureHasApplicabilityError.tsx",
        exit_code: 1,
    },
];

// ---------------------------------------------------------------------------
// Loading
// ---------------------------------------------------------------------------

/// Loads and validates a host manifest.
///
/// # Errors
/// Returns [`PerfErrorCode::HarnessError`] on read, parse, or schema failure.
pub fn load_host(path: &Path) -> Result<HostManifest> {
    let manifest: HostManifest = load_toml(path)?;
    require_schema(path, manifest.schema)?;
    Ok(manifest)
}

/// Loads and validates a benchmark manifest.
///
/// # Errors
/// Returns [`PerfErrorCode::HarnessError`] on read, parse, or schema failure.
pub fn load_manifest(path: &Path) -> Result<BenchmarkManifest> {
    let manifest: BenchmarkManifest = load_toml(path)?;
    require_schema(path, manifest.schema)?;
    let mut ids = BTreeSet::new();
    for fixture in &manifest.fixtures {
        if !ids.insert(fixture.id.as_str()) {
            return Err(PerfError::harness(format!(
                "{}: duplicate fixture id `{}`",
                path.display(),
                fixture.id
            )));
        }
    }
    Ok(manifest)
}

/// Loads and validates a budget policy.
///
/// # Errors
/// Returns [`PerfErrorCode::HarnessError`] on read, parse, or schema failure.
pub fn load_policy(path: &Path) -> Result<BudgetPolicy> {
    let policy: BudgetPolicy = load_toml(path)?;
    require_schema(path, policy.schema)?;
    Ok(policy)
}

fn load_toml<T: for<'de> Deserialize<'de>>(path: &Path) -> Result<T> {
    let text = fs::read_to_string(path)
        .map_err(|error| PerfError::harness(format!("{}: {error}", path.display())))?;
    toml::from_str(&text)
        .map_err(|error| PerfError::harness(format!("{}: {error}", path.display())))
}

fn require_schema(path: &Path, schema: u32) -> Result<()> {
    if schema == PERF_SCHEMA_VERSION {
        Ok(())
    } else {
        Err(PerfError::harness(format!(
            "{}: unsupported schema {schema}, expected {PERF_SCHEMA_VERSION}",
            path.display()
        )))
    }
}

// ---------------------------------------------------------------------------
// Measurement
// ---------------------------------------------------------------------------

/// Options for [`measure`].
#[derive(Debug, Clone)]
pub struct MeasureOptions {
    /// Path to the host manifest.
    pub host_path: PathBuf,
    /// Path to the benchmark manifest.
    pub manifest_path: PathBuf,
    /// Slice id to measure.
    pub slice: String,
    /// Output result path.
    pub out_path: PathBuf,
    /// Optional baseline artifact path.
    pub baseline_path: Option<PathBuf>,
    /// Workspace root (for the suite seam).
    pub workspace_root: PathBuf,
    /// Materialized suite root (for the suite seam).
    pub snapshot_root: PathBuf,
}

/// Runs the requested slice's benchmark and writes a [`MeasureResult`].
///
/// # Errors
/// - [`PerfErrorCode::InvalidHost`] if the machine does not match the host.
/// - [`PerfErrorCode::NoBaseline`] if a baseline is requested but missing.
/// - [`PerfErrorCode::HarnessError`] on load/seam/serialization failure.
pub fn measure(options: &MeasureOptions) -> Result<MeasureResult> {
    let host = load_host(&options.host_path)?;
    let _ = read_validated_host(&host)?;

    let manifest = load_manifest(&options.manifest_path)?;
    let benchmark = manifest
        .find_slice(&options.slice)
        .ok_or_else(|| PerfError::harness(format!("no benchmark for slice `{}`", options.slice)))?;

    let baseline = load_baseline(options.baseline_path.as_deref(), &host)?;

    // S0 seam: drive the suite for the slice `repeats` times, timing the whole
    // seam wall as `total` and aggregating real frontend phase telemetry from
    // every check-backend compile the runner performs.
    let repeats = benchmark.repeats.max(1);
    let mut wall_samples = Vec::with_capacity(repeats as usize);
    let mut scan_samples = Vec::with_capacity(repeats as usize);
    let mut parse_samples = Vec::with_capacity(repeats as usize);
    let mut bind_samples = Vec::with_capacity(repeats as usize);
    let mut check_samples = Vec::with_capacity(repeats as usize);
    let mut emit_samples = Vec::with_capacity(repeats as usize);
    let mut rss_samples = Vec::with_capacity(repeats as usize);
    // Open a peak-memory window around every repeat so each sample measures only
    // that run's allocation peak, not the cumulative peak of every prior repeat
    // and the harness. The wall time is taken inside the window, so it spans the
    // same work it always did.
    for _ in 0..repeats {
        let ((telemetry, wall_ms), peak) = measure_peak(|| {
            let started = Instant::now();
            let (_report, telemetry) = run_suite_with_telemetry(
                &options.workspace_root,
                &options.snapshot_root,
                &RunFilterOptions {
                    status: StatusFilter::All,
                    slice: Some(options.slice.clone()),
                    backends: BackendFilter::All,
                    shards: None,
                },
            )
            .map_err(|error| PerfError::harness(format!("run_suite seam failed: {error}")))?;
            Ok((telemetry, started.elapsed().as_secs_f64() * 1_000.0))
        })?;
        wall_samples.push(wall_ms);
        scan_samples.push(telemetry.millis(Phase::Scan));
        parse_samples.push(telemetry.millis(Phase::Parse));
        bind_samples.push(telemetry.millis(Phase::Bind));
        check_samples.push(telemetry.millis(Phase::Check));
        emit_samples.push(telemetry.millis(Phase::Emit));
        rss_samples.push(peak as f64);
    }

    // `total` is the whole measured seam wall; the phase split is the compiler's
    // own scan/parse/bind/check/emit telemetry. `scan` is emitted as an optional
    // key alongside the five required keys; zero-duration phases stay 0.0.
    let mut phases = BTreeMap::new();
    phases.insert("scan".to_owned(), Quantiles::from_samples(&scan_samples));
    phases.insert("parse".to_owned(), Quantiles::from_samples(&parse_samples));
    phases.insert("bind".to_owned(), Quantiles::from_samples(&bind_samples));
    phases.insert("check".to_owned(), Quantiles::from_samples(&check_samples));
    phases.insert("emit".to_owned(), Quantiles::from_samples(&emit_samples));
    phases.insert("total".to_owned(), Quantiles::from_samples(&wall_samples));
    require_phase_keys(&phases)?;

    let rss_bytes = Quantiles::from_samples(&rss_samples);
    let (_machine, conditions_observed) = read_validated_host(&host)?;

    let result = MeasureResult {
        schema: PERF_SCHEMA_VERSION,
        host: host.host,
        slice: options.slice.clone(),
        benchmark_id: benchmark.id.clone(),
        fingerprint: host.fingerprint,
        conditions_expected: host.conditions,
        conditions_observed,
        conditions_match: true,
        repeats,
        phases,
        rss_bytes,
        baseline,
        selected: benchmark.selected,
    };

    write_result(&options.out_path, &result)?;
    Ok(result)
}

/// Ensures a measured phase map carries every required phase key.
///
/// A successful run whose result omits any of [`PHASE_KEYS`] is a
/// [`PerfErrorCode::HarnessError`]: the backend produced a result the budget
/// comparator cannot evaluate.
fn require_phase_keys(phases: &BTreeMap<String, Quantiles>) -> Result<()> {
    for key in PHASE_KEYS {
        if !phases.contains_key(key) {
            return Err(PerfError::harness(format!(
                "measured result is missing required phase key `{key}`"
            )));
        }
    }
    Ok(())
}

fn load_baseline(path: Option<&Path>, host: &HostManifest) -> Result<Option<Baseline>> {
    let Some(path) = path else {
        return Ok(None);
    };
    if !path.exists() {
        return Err(PerfError::new(
            PerfErrorCode::NoBaseline,
            format!("baseline not found: {}", path.display()),
        ));
    }
    let text = fs::read_to_string(path)
        .map_err(|error| PerfError::harness(format!("{}: {error}", path.display())))?;
    let base: MeasureResult = serde_json::from_str(&text)
        .map_err(|error| PerfError::harness(format!("{}: {error}", path.display())))?;
    if base.schema != PERF_SCHEMA_VERSION {
        return Err(PerfError::new(
            PerfErrorCode::NoBaseline,
            format!(
                "baseline schema must be {PERF_SCHEMA_VERSION}, found {}",
                base.schema
            ),
        ));
    }
    if base.host != host.host {
        return Err(PerfError::new(
            PerfErrorCode::NoBaseline,
            format!(
                "baseline host `{}` does not match `{}`",
                base.host, host.host
            ),
        ));
    }
    if !base.conditions_match || !base.conditions_observed.satisfies(&host.conditions) {
        return Err(PerfError::new(
            PerfErrorCode::NoBaseline,
            "baseline captured under unmatched runtime conditions",
        ));
    }
    if base.fingerprint != host.fingerprint || base.conditions_expected != host.conditions {
        return Err(PerfError::new(
            PerfErrorCode::NoBaseline,
            "baseline host fingerprint or expected conditions mismatch",
        ));
    }
    let wall_ms = base.phases.get("total").copied().ok_or_else(|| {
        PerfError::new(
            PerfErrorCode::NoBaseline,
            format!("{}: baseline has no `total` phase", path.display()),
        )
    })?;
    Ok(Some(Baseline {
        source: path.display().to_string(),
        wall_ms,
        rss_bytes: base.rss_bytes,
        release: None,
    }))
}

/// Runs `work` and returns its output with the peak memory of this process
/// across it, in bytes.
///
/// The peak is the resident-set peak on Linux, reset when the window opens, and
/// the sampled physical-footprint peak on macOS, which can miss a spike shorter
/// than a millisecond. A window cannot overlap another on Linux.
/// The window opens before `work` runs: when it cannot start, `work` never
/// runs and the setup error is returned. On Linux the reset needs a writable
/// `/proc/self/clear_refs`, which a sandbox may deny while `VmHWM` stays
/// readable; that denial surfaces as [`PerfErrorCode::HarnessError`].
fn measure_peak<T>(work: impl FnOnce() -> Result<T>) -> Result<(T, u64)> {
    let window = bamts_platform::PeakWindow::start().map_err(platform_error)?;
    let output = work()?;
    let peak = window.finish().map_err(platform_error)?;
    Ok((output, peak))
}

fn write_result(path: &Path, result: &MeasureResult) -> Result<()> {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent)
            .map_err(|error| PerfError::harness(format!("{}: {error}", parent.display())))?;
    }
    let json = serde_json::to_string_pretty(result)
        .map_err(|error| PerfError::harness(format!("serialize result: {error}")))?;
    fs::write(path, json)
        .map_err(|error| PerfError::harness(format!("{}: {error}", path.display())))
}

/// Writes a measured result as a blessed baseline only after strict live validation.
pub fn bless_baseline(host_path: &Path, result_path: &Path, out_path: &Path) -> Result<()> {
    let host = load_host(host_path)?;
    let (machine, observed) = read_validated_host(&host)?;
    bless_baseline_with_evidence(&host, &machine, &observed, result_path, out_path)
}

fn bless_baseline_with_evidence(
    host: &HostManifest,
    machine: &MachineFingerprint,
    observed: &ObservedConditions,
    result_path: &Path,
    out_path: &Path,
) -> Result<()> {
    host.require_match(machine)?;
    if !observed.satisfies(&host.conditions) {
        return Err(invalid_conditions(observed, &host.conditions));
    }
    let result = load_result(result_path)?;
    if result.schema != PERF_SCHEMA_VERSION
        || result.host != host.host
        || result.fingerprint != host.fingerprint
    {
        return Err(PerfError::new(
            PerfErrorCode::InvalidHost,
            "result schema or immutable host identity does not match the host manifest",
        ));
    }
    if result.conditions_expected != host.conditions {
        return Err(PerfError::new(
            PerfErrorCode::InvalidConditions,
            "result expected conditions do not match the host manifest",
        ));
    }
    if !result.conditions_match || !result.conditions_observed.satisfies(&host.conditions) {
        return Err(invalid_conditions(
            &result.conditions_observed,
            &host.conditions,
        ));
    }
    let json = serde_json::to_string_pretty(&result)
        .map_err(|error| PerfError::harness(format!("serialize baseline: {error}")))?;
    write_text(out_path, &json)
}

/// Validates a committed baseline against the pinned host and live identity.
pub fn check_baseline(host_path: &Path, baseline_path: &Path) -> Result<()> {
    let host = load_host(host_path)?;
    let _ = read_validated_host(&host)?;
    load_baseline(Some(baseline_path), &host).map(|_| ())
}

mod scorecard;
#[allow(unused_imports)]
use self::scorecard::*;
pub(crate) use self::scorecard::{
    capture_compiler_scorecard, measured_millis, require_candidate_digest, scorecard_inputs,
};
pub use self::scorecard::{
    capture_scorecard, compare, evaluate_budgets, load_result, load_scorecard, validate_scorecard,
    validate_scorecard_on_machine,
};

#[cfg(test)]
#[path = "../../bamts-platform/src/peak_window_probe.rs"]
mod peak_window_probe;
#[cfg(test)]
mod tests;
