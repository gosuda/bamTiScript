use std::{env, path::Path};

use serde::Deserialize;

use super::{
    Artifact, Capture, commands::Commands, file_digest, invalid, observed_bytes, require_artifact,
};
use crate::{
    Result, fixtures,
    oracle_pins::NPM_SPECIFIER,
    perf,
    schema::{is_lower_hex, parse_json, read_bytes},
};

pub(super) const BH1_HOST: &str = "x86_64-unknown-linux-gnu";
const HOST: &str = "perf/hosts/bh1.toml";
const MANIFEST: &str = "perf/benchmarks.toml";
const POLICY: &str = "perf/budgets.toml";
const BASELINE: &str = "perf/baselines/s0.json";

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Bh1Build {
    source_sha: String,
    run_id: String,
    run_attempt: u32,
    host: String,
    cargo_lock_sha256: String,
    rust_toolchain_toml_sha256: String,
    binary: Artifact,
}

fn perf_error(error: perf::PerfError) -> crate::VerificationError {
    invalid(error.to_string())
}

pub(super) fn candidate_compiler(
    root: &Path,
    capture: &Capture,
    attempt: &str,
) -> Result<perf::ScorecardCompiler> {
    let directory = format!("{attempt}/performance");
    let report = Artifact {
        path: format!("{directory}/build.json"),
        sha256: env::var("BAMTS_RELEASE_BH1_BUILD_SHA256")
            .ok()
            .filter(|value| is_lower_hex(value, 64))
            .ok_or_else(|| invalid("missing or invalid BAMTS_RELEASE_BH1_BUILD_SHA256"))?,
    };
    let bytes = observed_bytes(root, attempt, &report)?;
    let build: Bh1Build = parse_json(Path::new(&report.path), &bytes)?;
    if build.source_sha != capture.source_sha
        || build.run_id != capture.run_id
        || build.run_attempt != capture.run_attempt
        || build.host != BH1_HOST
    {
        return Err(invalid("BH1 build does not belong to the current capture"));
    }
    if build.cargo_lock_sha256 != file_digest(root, "Cargo.lock")?
        || build.rust_toolchain_toml_sha256 != file_digest(root, "rust-toolchain.toml")?
    {
        return Err(invalid(
            "BH1 build differs from the current lock or toolchain",
        ));
    }
    let digest = require_artifact(root, &build.binary, &format!("{directory}/bamts"))?;
    perf::require_candidate_digest(&build.binary.sha256).map_err(perf_error)?;
    Ok(perf::ScorecardCompiler::Candidate(digest))
}

fn matches_host(sample: &perf::MeasureResult, host: &perf::HostManifest) -> bool {
    sample.schema == perf::PERF_SCHEMA_VERSION
        && sample.host == host.host
        && sample.fingerprint == host.fingerprint
        && sample.conditions_expected == host.conditions
        && sample.conditions_match
        && sample.conditions_observed.satisfies(&host.conditions)
}

fn attainable(
    q: &perf::Quantiles,
    [rank50, rank95, rank99]: [u64; 3],
    valid_sample: impl Fn(f64) -> bool,
) -> bool {
    q.p50 <= q.p95
        && q.p95 <= q.p99
        && (rank50 != rank95 || q.p50 == q.p95)
        && (rank95 != rank99 || q.p95 == q.p99)
        && [q.p50, q.p95, q.p99].into_iter().all(valid_sample)
}

fn valid_metrics(sample: &perf::MeasureResult) -> bool {
    let ranks = [50_u64, 95, 99].map(|p| (u64::from(sample.repeats) * p).div_ceil(100));
    perf::PHASE_KEYS
        .iter()
        .all(|&name| sample.phases.contains_key(name))
        && sample.phases.iter().all(|(name, q)| {
            (name == "scan" || perf::PHASE_KEYS.contains(&name.as_str()))
                && attainable(q, ranks, |ms| {
                    (name != "total" && ms == 0.0) || perf::measured_millis(ms).is_some()
                })
        })
        && attainable(&sample.rss_bytes, ranks, |bytes| {
            (1.0..2.0_f64.powi(64)).contains(&bytes) && bytes.fract() == 0.0
        })
}

fn validate_measurement(
    sample: &perf::MeasureResult,
    host: &perf::HostManifest,
    benchmark: &perf::Benchmark,
) -> Result<()> {
    if !matches_host(sample, host) {
        return Err(invalid("invalid BH1 measurement host or conditions"));
    }
    if !sample.selected
        || sample.benchmark_id != benchmark.id
        || sample.slice != "s0"
        || sample.repeats == 0
        || sample.repeats != benchmark.repeats
    {
        return Err(invalid("invalid BH1 benchmark or repeats"));
    }
    if !valid_metrics(sample) {
        return Err(invalid("invalid BH1 wall or memory observations"));
    }
    Ok(())
}

fn release_ratios(
    mut upstream: perf::Scorecard,
    mut candidate: perf::Scorecard,
) -> Result<perf::ReleaseBaseline> {
    for score in upstream
        .fixtures
        .values_mut()
        .chain(candidate.fixtures.values_mut())
    {
        score.wall_ms_samples.sort_unstable_by(f64::total_cmp);
    }
    let mut worst_p95 = 0.0_f64;
    let mut log_ratio = 0.0;
    for (id, reference) in &upstream.fixtures {
        let score = &candidate.fixtures[id];
        if upstream
            .fixtures
            .values()
            .any(|other| score.wall_ms_samples == other.wall_ms_samples)
        {
            return Err(invalid(format!("{id}: reused comparator samples")));
        }
        worst_p95 = worst_p95.max(score.wall_ms.p95 / reference.wall_ms.p95);
        log_ratio += (score.wall_ms.p50 / reference.wall_ms.p50).ln();
    }
    let count =
        u32::try_from(upstream.fixtures.len()).map_err(|_| invalid("too many BH1 fixtures"))?;
    Ok(perf::ReleaseBaseline {
        comparator: upstream.comparator,
        wall_p95_ratio: worst_p95,
        geomean_ratio: (log_ratio / f64::from(count)).exp(),
    })
}

fn validate_configuration(
    host: &perf::HostManifest,
    benchmark: &perf::Benchmark,
    policy: &perf::BudgetPolicy,
) -> Result<()> {
    if host.host != "BH1"
        || !benchmark.selected
        || benchmark.expected != BASELINE
        || policy.release.comparator != NPM_SPECIFIER
    {
        return Err(invalid("unexpected BH1 host, benchmark or comparator"));
    }
    if [
        policy.wall_ratio.p50,
        policy.wall_ratio.p95,
        policy.wall_ratio.p99,
        policy.rss.p50_rel,
        policy.rss.p95_rel,
        policy.release.p95_ratio,
        policy.release.geomean_ratio,
    ]
    .iter()
    .any(|limit| !limit.is_finite() || *limit < 0.0)
    {
        return Err(invalid("invalid BH1 budget thresholds"));
    }
    Ok(())
}

fn validate_baseline<'a>(
    result: &'a mut perf::MeasureResult,
    baseline: &perf::MeasureResult,
) -> Result<&'a mut perf::Baseline> {
    if result.phases["total"] == baseline.phases["total"] && result.rss_bytes == baseline.rss_bytes
    {
        return Err(invalid(
            "BH1 candidate reused the committed baseline measurements",
        ));
    }
    let base = result
        .baseline
        .as_mut()
        .ok_or_else(|| invalid("missing embedded BH1 baseline"))?;
    if baseline.baseline.is_some()
        || base.source != BASELINE
        || base.wall_ms != baseline.phases["total"]
        || base.rss_bytes != baseline.rss_bytes
        || base.release.is_some()
    {
        return Err(invalid(
            "substituted BH1 baseline or unobserved release ratios",
        ));
    }
    Ok(base)
}

pub(super) fn verify(commands: &mut Commands<'_>) -> Result<()> {
    macro_rules! run {
        ($cell:literal, $($arg:expr),+ $(,)?) => {
            commands.output("bh1", $cell, &[
                "numactl", "--physcpubind=0-19", "--membind=0", "target/release/perf_budget",
                $cell, $($arg),+
            ])
        };
    }
    let root = commands.root;
    let host = perf::load_host(&root.join(HOST)).map_err(perf_error)?;
    let manifest = perf::load_manifest(&root.join(MANIFEST)).map_err(perf_error)?;
    let policy = perf::load_policy(&root.join(POLICY)).map_err(perf_error)?;
    let benchmark = manifest
        .find_slice("s0")
        .ok_or_else(|| invalid("missing BH1 benchmark s0"))?;
    validate_configuration(&host, benchmark, &policy)?;

    let directory = format!("{}/performance", commands.attempt);
    let result_path = format!("{directory}/result.json");
    let measured = run!(
        "measure",
        "--host",
        HOST,
        "--manifest",
        MANIFEST,
        "--slice",
        "s0",
        "--baseline",
        BASELINE,
        "--out",
        &result_path,
    )?;
    let mut result: perf::MeasureResult = parse_json(Path::new(&result_path), &measured)?;
    let baseline_path = root.join(BASELINE);
    let baseline: perf::MeasureResult = parse_json(&baseline_path, &read_bytes(&baseline_path)?)?;
    for sample in [&baseline, &result] {
        validate_measurement(sample, &host, benchmark)?;
    }
    let base = validate_baseline(&mut result, &baseline)?;
    let comparator = candidate_compiler(root, commands.capture, commands.attempt)?.comparator();

    let verified = run!("verify-fixtures", "--manifest", MANIFEST)?;
    let fixtures = fixtures::verify_fixtures(root, &manifest).map_err(perf_error)?;
    if fixtures.fixtures.is_empty()
        || std::str::from_utf8(&verified)
            .map_err(|error| invalid(error.to_string()))?
            .split_inclusive('\n')
            .ne(fixtures
                .fixtures
                .iter()
                .map(|fixture| format!("ok {} {}\n", fixture.id, fixture.sha256)))
    {
        return Err(invalid("BH1 fixture inventory or digest mismatch"));
    }
    let compared = run!(
        "compare",
        "--host",
        HOST,
        "--policy",
        POLICY,
        "--result",
        &result_path
    )?;
    if compared != format!("budget_ok host=BH1 slice=s0 benchmark={}\n", benchmark.id).as_bytes() {
        return Err(invalid(
            "BH1 compare did not evaluate the selected benchmark",
        ));
    }

    let card_path = format!("{directory}/scorecard.json");
    let captured = run!(
        "capture-scorecard",
        "--host",
        HOST,
        "--manifest",
        MANIFEST,
        "--out",
        &card_path
    )?;
    let upstream: perf::Scorecard = parse_json(Path::new(&card_path), &captured)?;
    perf::validate_scorecard(&upstream, &host, &policy.release.comparator).map_err(perf_error)?;
    let checked = run!(
        "check-scorecard",
        "--host",
        HOST,
        "--policy",
        POLICY,
        "--scorecard",
        &card_path
    )?;
    if checked != format!("scorecard_ok path={card_path}\n").as_bytes() {
        return Err(invalid("BH1 check-scorecard did not check this attempt"));
    }

    let candidate_path = format!("{directory}/candidate.json");
    let captured = run!(
        "capture-candidate-scorecard",
        "--host",
        HOST,
        "--manifest",
        MANIFEST,
        "--out",
        &candidate_path,
    )?;
    let candidate: perf::Scorecard = parse_json(Path::new(&candidate_path), &captured)?;
    perf::validate_scorecard(&candidate, &host, &comparator).map_err(perf_error)?;
    base.release = Some(release_ratios(upstream, candidate)?);
    perf::evaluate_budgets(&result, &policy).map_err(perf_error)
}
