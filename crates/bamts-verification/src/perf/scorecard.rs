use super::*;
/// Loads a scorecard JSON.
pub fn load_scorecard(path: &Path) -> Result<Scorecard> {
    let text = fs::read_to_string(path)
        .map_err(|error| PerfError::harness(format!("{}: {error}", path.display())))?;
    serde_json::from_str(&text)
        .map_err(|error| PerfError::harness(format!("{}: {error}", path.display())))
}

/// Validates a scorecard against its host, comparator, and raw-evidence contracts.
pub fn validate_scorecard(card: &Scorecard, host: &HostManifest, comparator: &str) -> Result<()> {
    if card.schema != PERF_SCHEMA_VERSION {
        return Err(PerfError::harness(format!(
            "scorecard schema must be {PERF_SCHEMA_VERSION}, found {}",
            card.schema
        )));
    }
    if card.comparator != comparator {
        return Err(PerfError::harness(format!(
            "scorecard comparator `{}` does not match `{comparator}`",
            card.comparator
        )));
    }
    if card.node_version != crate::corpus::NODE_VERSION_OUTPUT {
        return Err(PerfError::harness(format!(
            "scorecard Node version must be `{}`, found `{}`",
            crate::corpus::NODE_VERSION_OUTPUT,
            card.node_version
        )));
    }
    if card.host != host.host || card.fingerprint != host.fingerprint {
        return Err(PerfError::new(
            PerfErrorCode::InvalidHost,
            "scorecard immutable host identity does not match the host manifest",
        ));
    }
    if card.conditions_expected != host.conditions {
        return Err(PerfError::new(
            PerfErrorCode::InvalidConditions,
            "scorecard expected conditions do not match the host manifest",
        ));
    }
    if !card.conditions_match || !card.conditions_observed.satisfies(&host.conditions) {
        return Err(invalid_conditions(
            &card.conditions_observed,
            &host.conditions,
        ));
    }
    if card.repeats as usize != SCORECARD_REPEATS {
        return Err(PerfError::harness(format!(
            "scorecard repeats must be {SCORECARD_REPEATS}, found {}",
            card.repeats
        )));
    }
    let actual_ids: Vec<_> = card.fixtures.keys().map(String::as_str).collect();
    let expected_ids: Vec<_> = SCORECARD_FIXTURES
        .iter()
        .map(|fixture| fixture.id)
        .collect();
    if actual_ids != expected_ids {
        return Err(PerfError::harness(format!(
            "scorecard fixture IDs must be [{}], found [{}]",
            expected_ids.join(", "),
            actual_ids.join(", ")
        )));
    }
    for fixture in SCORECARD_FIXTURES {
        let score = &card.fixtures[fixture.id];
        let expected_argv = canonical_scorecard_argv(fixture.path);
        if score.argv != expected_argv {
            return Err(PerfError::harness(format!(
                "scorecard fixture `{}` argv must be {:?}, found {:?}",
                fixture.id, expected_argv, score.argv
            )));
        }
        if score.exit_code != fixture.exit_code {
            return Err(PerfError::harness(format!(
                "scorecard fixture `{}` exit code must be {}, found {}",
                fixture.id, fixture.exit_code, score.exit_code
            )));
        }
        validate_positive_quantiles(fixture.id, "wall_ms", score.wall_ms)?;
        validate_positive_quantiles(fixture.id, "rss_bytes", score.rss_bytes)?;
        validate_scorecard_raw_evidence(fixture.id, score)?;
    }
    Ok(())
}

pub(super) fn canonical_scorecard_argv(path: &str) -> Vec<String> {
    vec![
        "--noEmit".to_owned(),
        "--pretty".to_owned(),
        "false".to_owned(),
        "--allowJs".to_owned(),
        "--jsx".to_owned(),
        "preserve".to_owned(),
        path.to_owned(),
    ]
}

pub(super) fn validate_positive_quantiles(id: &str, name: &str, values: Quantiles) -> Result<()> {
    for (quantile, value) in [
        ("p50", values.p50),
        ("p95", values.p95),
        ("p99", values.p99),
    ] {
        if !value.is_finite() || value <= 0.0 {
            return Err(PerfError::harness(format!(
                "scorecard fixture `{id}` {name}.{quantile} must be finite and positive, found {value}"
            )));
        }
    }
    if values.p50 > values.p95 || values.p95 > values.p99 {
        return Err(PerfError::harness(format!(
            "scorecard fixture `{id}` {name} quantiles must satisfy p50 <= p95 <= p99, found {}, {}, {}",
            values.p50, values.p95, values.p99
        )));
    }
    Ok(())
}

/// Maximum of a raw sample set (`f64::NEG_INFINITY` when empty).
#[must_use]
pub(super) fn sample_max(samples: &[f64]) -> f64 {
    samples.iter().copied().fold(f64::NEG_INFINITY, f64::max)
}

pub(crate) fn measured_millis(value: f64) -> Option<Duration> {
    let duration = Duration::try_from_secs_f64(value / 1_000.0).ok()?;
    let measured = duration.as_secs_f64() * 1_000.0;
    (!duration.is_zero() && (measured - value).abs() <= 4.0 * f64::EPSILON * value)
        .then_some(duration)
}

/// Validates the retained raw sample matrix for one fixture and requires the
/// authored derived values to be exactly the nearest-rank statistics of that
/// evidence.
pub(super) fn validate_scorecard_raw_evidence(id: &str, score: &FixtureScore) -> Result<()> {
    if score.wall_ms_samples.len() != SCORECARD_REPEATS
        || score.rss_bytes_samples.len() != SCORECARD_REPEATS
    {
        return Err(PerfError::harness(format!(
            "scorecard fixture `{id}` must retain exactly {SCORECARD_REPEATS} raw wall and \
             {SCORECARD_REPEATS} raw RSS samples, found {} wall and {} RSS",
            score.wall_ms_samples.len(),
            score.rss_bytes_samples.len()
        )));
    }
    for (index, sample) in score.wall_ms_samples.iter().enumerate() {
        if measured_millis(*sample).is_none_or(|duration| duration >= SCORECARD_TIMEOUT) {
            return Err(PerfError::harness(format!(
                "scorecard fixture `{id}` wall_ms_samples[{index}] must be a positive nanosecond measurement below the timeout, found {sample}"
            )));
        }
    }
    for (index, sample) in score.rss_bytes_samples.iter().enumerate() {
        if *sample == 0 {
            return Err(PerfError::harness(format!(
                "scorecard fixture `{id}` rss_bytes_samples[{index}] must be positive, found {sample}"
            )));
        }
    }
    let wall_quantiles = Quantiles::from_samples(&score.wall_ms_samples);
    if score.wall_ms != wall_quantiles {
        return Err(PerfError::harness(format!(
            "scorecard fixture `{id}` wall_ms quantiles must be the nearest-rank quantiles of the retained raw samples, found {:?}, expected {:?}",
            score.wall_ms, wall_quantiles
        )));
    }
    let wall_max = sample_max(&score.wall_ms_samples);
    if score.wall_ms_max != wall_max {
        return Err(PerfError::harness(format!(
            "scorecard fixture `{id}` wall_ms_max must be the maximum of the retained raw samples, found {}, expected {wall_max}",
            score.wall_ms_max
        )));
    }
    let rss_view: Vec<f64> = score
        .rss_bytes_samples
        .iter()
        .map(|&bytes| bytes as f64)
        .collect();
    let rss_quantiles = Quantiles::from_samples(&rss_view);
    if score.rss_bytes != rss_quantiles {
        return Err(PerfError::harness(format!(
            "scorecard fixture `{id}` rss_bytes quantiles must be the nearest-rank quantiles of the retained raw samples, found {:?}, expected {:?}",
            score.rss_bytes, rss_quantiles
        )));
    }
    let rss_max = score
        .rss_bytes_samples
        .iter()
        .copied()
        .max()
        .unwrap_or_default();
    if score.rss_bytes_max != rss_max {
        return Err(PerfError::harness(format!(
            "scorecard fixture `{id}` rss_bytes_max must be the maximum of the retained raw samples, found {}, expected {rss_max}",
            score.rss_bytes_max
        )));
    }
    Ok(())
}

/// Validates a scorecard against the supplied live machine identity and conditions.
///
/// # Errors
/// Returns an invalid-host or invalid-conditions error when the live machine
/// differs from the pinned contract, or a harness error for an invalid scorecard.
pub fn validate_scorecard_on_machine(
    card: &Scorecard,
    host: &HostManifest,
    comparator: &str,
    machine: &MachineFingerprint,
) -> Result<()> {
    let observed = read_observed_conditions(machine)?;
    validate_scorecard_with_conditions(card, host, comparator, machine, &observed)
}

pub(super) fn validate_scorecard_with_conditions(
    card: &Scorecard,
    host: &HostManifest,
    comparator: &str,
    machine: &MachineFingerprint,
    observed: &ObservedConditions,
) -> Result<()> {
    host.require_match(machine)?;
    require_conditions(observed, &host.conditions)?;
    validate_scorecard(card, host, comparator)
}

pub(super) fn require_positive_peak_rss(id: &str, peak: u64) -> Result<u64> {
    if peak == 0 {
        Err(PerfError::harness(format!(
            "RSS sampler captured zero bytes for fixture `{id}`"
        )))
    } else {
        Ok(peak)
    }
}

/// Captures the pinned official TypeScript scorecard under valid BH1 conditions.
pub fn capture_scorecard(options: &ScorecardOptions) -> Result<Scorecard> {
    capture_compiler_scorecard(scorecard_inputs(options)?, ScorecardCompiler::TypeScript)
}

pub(crate) fn scorecard_inputs(options: &ScorecardOptions) -> Result<ScorecardInputs<'_>> {
    let root = &options.workspace_root;
    let host = load_host(&options.host_path)?;
    if host.host != "BH1" || host != load_host(&checked_root_path(root, "perf/hosts/bh1.toml")?)? {
        return Err(PerfError::new(
            PerfErrorCode::InvalidHost,
            "scorecard requires the workspace BH1 host manifest",
        ));
    }
    let manifest = load_manifest(&options.manifest_path)?;
    if manifest != load_manifest(&checked_root_path(root, "perf/benchmarks.toml")?)? {
        return Err(PerfError::new(
            PerfErrorCode::FixtureMismatch,
            "scorecard requires the workspace benchmark manifest",
        ));
    }
    read_validated_host(&host)?;
    let root = root
        .canonicalize()
        .map_err(|error| PerfError::harness(format!("{}: {error}", root.display())))?;
    verify_bench_fixture_hashes(&root, &manifest)?;
    Ok(ScorecardInputs {
        root,
        host,
        manifest,
        out_path: &options.out_path,
    })
}

impl ScorecardCompiler {
    pub(crate) fn comparator(&self) -> String {
        match self {
            Self::TypeScript => oracle_pins::NPM_SPECIFIER.to_owned(),
            Self::Candidate(digest) => format!("{CANDIDATE_PROGRAM}#sha256:{digest:x}"),
        }
    }
}

pub(crate) fn require_candidate_digest(sha256: &str) -> Result<()> {
    if sha256 == oracle_pins::TYPESCRIPT_LINUX_X64.sha256 {
        return Err(PerfError::harness(
            "BH1 candidate must not be the official TypeScript Linux x64 executable",
        ));
    }
    Ok(())
}

pub(crate) fn capture_compiler_scorecard(
    inputs: ScorecardInputs<'_>,
    compiler: ScorecardCompiler,
) -> Result<Scorecard> {
    let ScorecardInputs {
        root,
        host,
        manifest,
        out_path,
    } = inputs;
    let root = root.as_path();
    let pins = oracle_pins::verify_oracle_pins(root)
        .map_err(|error| PerfError::harness(error.to_string()))?;
    let program = match compiler {
        ScorecardCompiler::TypeScript => oracle_pins::TYPESCRIPT_LINUX_X64
            .program(root, &pins.compiler_commit)
            .map_err(|error| PerfError::harness(error.to_string()))?,
        ScorecardCompiler::Candidate(_) => root.join(CANDIDATE_PROGRAM),
    };
    let digest = scorecard_compiler_digest(&program)?;
    match &compiler {
        ScorecardCompiler::TypeScript => {
            if format!("{digest:x}") != oracle_pins::TYPESCRIPT_LINUX_X64.sha256 {
                return Err(PerfError::harness(format!(
                    "{} does not match the pinned TypeScript Linux x64 executable",
                    program.display()
                )));
            }
        }
        ScorecardCompiler::Candidate(assigned) => {
            require_candidate_digest(&format!("{digest:x}"))?;
            if &digest != assigned {
                return Err(PerfError::harness(format!(
                    "{} does not match the assigned BH1 build digest",
                    program.display()
                )));
            }
        }
    }
    NodeOracle::discover(root).map_err(|error| PerfError::harness(error.to_string()))?;
    verify_scorecard_version(root, &program)?;
    let fixtures = measure_scorecard_fixtures(root, &program, &manifest)?;
    let (_, observed) = read_validated_host(&host)?;
    let final_digest = scorecard_compiler_digest(&program)?;
    if final_digest != digest {
        return Err(PerfError::harness(format!(
            "scorecard compiler changed during capture: {}",
            program.display()
        )));
    }
    let repeats = u32::try_from(SCORECARD_REPEATS)
        .map_err(|_| PerfError::harness("scorecard repeat count exceeds u32"))?;
    let card = Scorecard {
        schema: PERF_SCHEMA_VERSION,
        comparator: compiler.comparator(),
        node_version: crate::corpus::NODE_VERSION_OUTPUT.to_owned(),
        host: host.host.clone(),
        fingerprint: host.fingerprint.clone(),
        conditions_expected: host.conditions.clone(),
        conditions_observed: observed,
        conditions_match: true,
        repeats,
        fixtures,
    };
    validate_scorecard(&card, &host, &compiler.comparator())?;
    let json = serde_json::to_string_pretty(&card)
        .map_err(|error| PerfError::harness(format!("serialize scorecard: {error}")))?;
    write_text(out_path, &json)?;
    Ok(card)
}

pub(super) fn measure_scorecard_fixtures(
    root: &Path,
    program: &Path,
    manifest: &BenchmarkManifest,
) -> Result<BTreeMap<String, FixtureScore>> {
    let mut fixtures = BTreeMap::new();
    for fixture in manifest
        .fixtures
        .iter()
        .filter(|fixture| fixture.group == FixtureGroup::Bench)
    {
        let contract = SCORECARD_FIXTURES
            .iter()
            .find(|contract| contract.id == fixture.id)
            .ok_or_else(|| {
                PerfError::harness(format!(
                    "bench fixture `{}` has no scorecard contract",
                    fixture.id
                ))
            })?;
        if fixture.path.as_deref() != Some(contract.path) {
            return Err(PerfError::harness(format!(
                "bench fixture `{}` path must be `{}`",
                fixture.id, contract.path
            )));
        }
        fixtures.insert(
            fixture.id.clone(),
            measure_fixture(root, program, contract)?,
        );
    }

    Ok(fixtures)
}

pub(super) fn verify_scorecard_version(root: &Path, program: &Path) -> Result<()> {
    let version = CorpusProcessBoundary
        .invoke(&ProcessInvocation {
            program: program.to_owned(),
            argv: vec!["--version".into()],
            cwd: root.to_owned(),
            environment: pinned_environment(),
            limits: OracleLimits {
                timeout: Duration::from_secs(10),
                max_output_bytes: 128,
            },
        })
        .map_err(|error| PerfError::harness(error.to_string()))?;
    let expected = format!("Version {}\n", oracle_pins::NPM_VERSION);
    if !version.is_reliable()
        || version.exit_code != Some(0)
        || version.stdout != expected.as_bytes()
        || !version.stderr.is_empty()
    {
        return Err(PerfError::harness(format!(
            "{} --version must exit 0 and print {expected:?}",
            program.display()
        )));
    }
    Ok(())
}

pub(super) fn require_scorecard_file(path: &Path) -> Result<()> {
    let failure = |error: io::Error| PerfError::harness(format!("{}: {error}", path.display()));
    if !path.symlink_metadata().map_err(failure)?.is_file()
        || path.canonicalize().map_err(failure)? != path
    {
        return Err(PerfError::harness(format!(
            "{} must be a canonical regular file without symlinks",
            path.display()
        )));
    }
    Ok(())
}

pub(super) fn scorecard_compiler_digest(program: &Path) -> Result<sha2::digest::Output<Sha256>> {
    const ELF64_LE: &[u8] = b"\x7fELF\x02\x01";
    const EM_X86_64: u16 = 62;

    require_scorecard_file(program)?;
    let failure = |error: io::Error| PerfError::harness(format!("{}: {error}", program.display()));
    let mut binary = fs::File::open(program).map_err(failure)?;
    let mut header = [0; 20];
    binary.read_exact(&mut header).map_err(failure)?;
    if !header.starts_with(ELF64_LE) || header[18..] != EM_X86_64.to_le_bytes() {
        return Err(PerfError::harness(format!(
            "{} must be a native BH1 x86_64 ELF executable",
            program.display()
        )));
    }
    let mut digest = Sha256::new();
    digest.update(header);
    io::copy(&mut binary, &mut digest).map_err(failure)?;
    Ok(digest.finalize())
}

pub(super) fn measure_fixture(
    root: &Path,
    program: &Path,
    fixture: &ScorecardFixture,
) -> Result<FixtureScore> {
    let argv = canonical_scorecard_argv(fixture.path);
    let mut command = Command::new(program);
    command
        .args(&argv)
        .current_dir(root)
        .env_clear()
        .envs(pinned_environment())
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::null());
    #[cfg(unix)]
    {
        use std::os::unix::process::CommandExt;
        command.process_group(0);
    }
    let mut wall = Vec::with_capacity(SCORECARD_REPEATS);
    let mut rss = Vec::with_capacity(SCORECARD_REPEATS);
    let mut exit_code = None;
    for _ in 0..SCORECARD_REPEATS {
        let (status, elapsed, peak) = scorecard_sample(&mut command, fixture.id)?;
        exit_code = status.code();
        if exit_code != Some(fixture.exit_code) {
            return Err(PerfError::harness(format!(
                "{} exit drift for fixture `{}`: expected {}, found {status}",
                program.display(),
                fixture.id,
                fixture.exit_code
            )));
        }
        wall.push(elapsed.as_secs_f64() * 1_000.0);
        rss.push(peak);
    }
    let rss_view: Vec<f64> = rss.iter().map(|&bytes| bytes as f64).collect();
    Ok(FixtureScore {
        wall_ms: Quantiles::from_samples(&wall),
        wall_ms_max: sample_max(&wall),
        wall_ms_samples: wall,
        rss_bytes: Quantiles::from_samples(&rss_view),
        rss_bytes_max: rss
            .iter()
            .copied()
            .max()
            .ok_or_else(|| PerfError::harness("empty RSS series"))?,
        rss_bytes_samples: rss,
        argv,
        exit_code: exit_code.ok_or_else(|| PerfError::harness("no scorecard samples"))?,
    })
}

pub(super) fn scorecard_sample(
    command: &mut Command,
    id: &str,
) -> Result<(ExitStatus, Duration, u64)> {
    if !cfg!(all(target_os = "linux", target_pointer_width = "64")) {
        return Err(PerfError::new(
            PerfErrorCode::InvalidHost,
            "BH1 measurements require 64-bit Linux",
        ));
    }
    let started = Instant::now();
    let mut child = command
        .spawn()
        .map_err(|error| PerfError::harness(format!("spawn for fixture `{id}`: {error}")))?;
    collect_scorecard_sample(&mut child, id, started).map_err(|mut failure| {
        match child.try_wait() {
            Ok(None) => {
                if let Err(error) = crate::corpus::terminate_process_group(&mut child, id) {
                    failure.detail.push_str(&format!("; kill failed: {error}"));
                }
                let grace = Instant::now() + Duration::from_secs(5);
                if let Err(error) = wait_for_scorecard_exit(&mut child, grace) {
                    failure.detail.push_str(&format!("; reap failed: {error}"));
                }
            }
            Ok(Some(_)) => {}
            Err(error) => failure.detail.push_str(&format!("; reap failed: {error}")),
        }
        failure
    })
}

pub(super) fn collect_scorecard_sample(
    child: &mut Child,
    id: &str,
    started: Instant,
) -> Result<(ExitStatus, Duration, u64)> {
    let deadline = started + SCORECARD_TIMEOUT;
    let timeout = || PerfError::harness(format!("RSS sampling timed out for fixture `{id}`"));
    let peak = loop {
        let remaining = deadline.saturating_duration_since(Instant::now());
        if remaining.is_zero() {
            return Err(timeout());
        }
        if let Some(peak) =
            bamts_platform::exited_child_peak_bytes(child).map_err(platform_error)?
        {
            break require_positive_peak_rss(id, peak)?;
        }
        thread::sleep(remaining.min(Duration::from_micros(250)));
    };
    let status = child
        .try_wait()
        .map_err(|error| PerfError::harness(format!("scorecard fixture `{id}`: {error}")))?
        .ok_or_else(|| PerfError::harness(format!("missing exit status for fixture `{id}`")))?;
    let finished = Instant::now();
    if finished >= deadline {
        return Err(timeout());
    }
    if status.code().is_none() {
        return Err(PerfError::harness(format!(
            "scorecard fixture `{id}` terminated without an exit code: {status}"
        )));
    }
    Ok((status, finished - started, peak))
}

pub(super) fn wait_for_scorecard_exit(
    child: &mut Child,
    deadline: Instant,
) -> io::Result<ExitStatus> {
    loop {
        if Instant::now() >= deadline {
            return Err(io::ErrorKind::TimedOut.into());
        }
        if let Some(status) = child.try_wait()? {
            return Ok(status);
        }
        thread::sleep(Duration::from_micros(250));
    }
}

pub(super) fn verify_bench_fixture_hashes(root: &Path, manifest: &BenchmarkManifest) -> Result<()> {
    let mut mismatches = Vec::new();
    for fixture in manifest
        .fixtures
        .iter()
        .filter(|fixture| fixture.group == FixtureGroup::Bench)
    {
        let Some(relative) = fixture.path.as_deref() else {
            mismatches.push(format!("{}: missing path", fixture.id));
            continue;
        };
        let path = match checked_root_path(root, relative) {
            Ok(path) => path,
            Err(error) => {
                mismatches.push(format!("{}: {}", fixture.id, error.detail));
                continue;
            }
        };
        let bytes = match fs::read(&path) {
            Ok(bytes) => bytes,
            Err(error) => {
                mismatches.push(format!("{}: {error}", fixture.id));
                continue;
            }
        };
        let actual = crate::schema::sha256_hex(&bytes);
        if fixture.sha256.as_deref() != Some(actual.as_str())
            || fixture.bytes != Some(bytes.len() as u64)
        {
            mismatches.push(format!("{}: hash or byte count mismatch", fixture.id));
        }
    }
    if mismatches.is_empty() {
        Ok(())
    } else {
        Err(PerfError::new(
            PerfErrorCode::FixtureMismatch,
            mismatches.join("; "),
        ))
    }
}

pub(super) fn invalid_conditions(
    observed: &ObservedConditions,
    expected: &HostConditions,
) -> PerfError {
    PerfError::new(
        PerfErrorCode::InvalidConditions,
        format!(
            "observed governor=`{}`, swap_total_kib={}, cpu_affinity=`{}`, memory_policy=`{}`, memory_nodes=`{}`; expected governor=`{}`, swap_total_kib={}, cpu_affinity=`{}`, memory_policy=`{}`, memory_nodes=`{}`",
            observed.governor,
            observed.swap_total_kib,
            observed.cpu_affinity,
            observed.memory_policy,
            observed.memory_nodes,
            expected.governor,
            expected.swap_total_kib,
            expected.cpu_affinity,
            expected.memory_policy,
            expected.memory_nodes,
        ),
    )
}

pub(super) fn write_text(path: &Path, text: &str) -> Result<()> {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent)
            .map_err(|error| PerfError::harness(format!("{}: {error}", parent.display())))?;
    }
    fs::write(path, text)
        .map_err(|error| PerfError::harness(format!("{}: {error}", path.display())))
}

// ---------------------------------------------------------------------------
// Comparison
// ---------------------------------------------------------------------------

/// Loads a measured result JSON.
///
/// # Errors
/// Returns [`PerfErrorCode::HarnessError`] on read or parse failure.
pub fn load_result(path: &Path) -> Result<MeasureResult> {
    let text = fs::read_to_string(path)
        .map_err(|error| PerfError::harness(format!("{}: {error}", path.display())))?;
    serde_json::from_str(&text)
        .map_err(|error| PerfError::harness(format!("{}: {error}", path.display())))
}

/// Evaluates a measured result against the budget policy, re-checking that the
/// live machine still matches the result's host identity.
///
/// # Errors
/// - [`PerfErrorCode::InvalidHost`] if the machine no longer matches.
/// - [`PerfErrorCode::NoBaseline`] if the baseline is missing or degenerate.
/// - [`PerfErrorCode::BudgetBreach`] if any threshold is exceeded.
/// - [`PerfErrorCode::HarnessError`] if the result is missing the required `total` phase
///   or contains non-finite values.
pub fn compare(
    result: &MeasureResult,
    policy: &BudgetPolicy,
    host: &HostManifest,
    machine: &MachineFingerprint,
) -> Result<()> {
    let observed = read_observed_conditions(machine)?;
    compare_with_conditions(result, policy, host, machine, &observed)
}

pub(super) fn compare_with_conditions(
    result: &MeasureResult,
    policy: &BudgetPolicy,
    host: &HostManifest,
    machine: &MachineFingerprint,
    observed: &ObservedConditions,
) -> Result<()> {
    host.require_match(machine)?;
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
    require_conditions(observed, &host.conditions)?;
    evaluate_budgets(result, policy)
}

/// Evaluates only the budget thresholds (host identity assumed checked).
///
/// # Errors
/// - [`PerfErrorCode::NoBaseline`] if the baseline is missing or degenerate.
/// - [`PerfErrorCode::BudgetBreach`] naming the first exceeded threshold.
/// - [`PerfErrorCode::HarnessError`] if the result is missing the required `total` phase
///   or contains non-finite values.
pub fn evaluate_budgets(result: &MeasureResult, policy: &BudgetPolicy) -> Result<()> {
    if result.selected && result.baseline.is_none() {
        return Err(PerfError::new(
            PerfErrorCode::NoBaseline,
            format!(
                "selected slice `{}` (benchmark `{}`) is missing a baseline for the budget gate",
                result.slice, result.benchmark_id
            ),
        ));
    }

    let Some(baseline) = &result.baseline else {
        // Unselected informational slice: nothing to ratio-gate.
        return Ok(());
    };

    // A measured result used for the budget gate must carry the `total` phase.
    // Do not fall back to zero: a missing `total` would silently pass every
    // wall-time budget.
    let candidate_wall = result.phases.get("total").copied().ok_or_else(|| {
        PerfError::harness(format!(
            "measured result for slice `{}` (benchmark `{}`) is missing required `total` phase",
            result.slice, result.benchmark_id
        ))
    })?;

    check_ratio(
        "wall.p50",
        candidate_wall.p50,
        baseline.wall_ms.p50,
        policy.wall_ratio.p50,
    )?;
    check_ratio(
        "wall.p95",
        candidate_wall.p95,
        baseline.wall_ms.p95,
        policy.wall_ratio.p95,
    )?;
    check_ratio(
        "wall.p99",
        candidate_wall.p99,
        baseline.wall_ms.p99,
        policy.wall_ratio.p99,
    )?;

    check_abs_rel(
        "rss.p50",
        result.rss_bytes.p50,
        baseline.rss_bytes.p50,
        policy.rss.p50_abs_bytes as f64,
        policy.rss.p50_rel,
    )?;
    check_abs_rel(
        "rss.p95",
        result.rss_bytes.p95,
        baseline.rss_bytes.p95,
        policy.rss.p95_abs_bytes as f64,
        policy.rss.p95_rel,
    )?;

    if let Some(release) = &baseline.release {
        if !release.wall_p95_ratio.is_finite()
            || !release.geomean_ratio.is_finite()
            || release.wall_p95_ratio <= 0.0
            || release.geomean_ratio <= 0.0
        {
            return Err(PerfError::new(
                PerfErrorCode::NoBaseline,
                "baseline release ratios are degenerate; cannot compare".to_owned(),
            ));
        }
        if release.wall_p95_ratio > policy.release.p95_ratio {
            return Err(budget_breach(
                "release.p95",
                release.wall_p95_ratio,
                policy.release.p95_ratio,
            ));
        }
        if release.geomean_ratio > policy.release.geomean_ratio {
            return Err(budget_breach(
                "release.geomean",
                release.geomean_ratio,
                policy.release.geomean_ratio,
            ));
        }
    }

    Ok(())
}

pub(super) fn check_ratio(name: &str, candidate: f64, base: f64, ceiling: f64) -> Result<()> {
    if !base.is_finite() || base <= 0.0 {
        return Err(PerfError::new(
            PerfErrorCode::NoBaseline,
            format!("{name}: baseline value is degenerate ({base}); cannot compare"),
        ));
    }
    if !candidate.is_finite() || candidate < 0.0 {
        return Err(PerfError::harness(format!(
            "{name}: candidate value is non-finite ({candidate}); cannot compare"
        )));
    }
    let ratio = candidate / base;
    if ratio > ceiling {
        Err(budget_breach(name, ratio, ceiling))
    } else {
        Ok(())
    }
}

pub(super) fn check_abs_rel(
    name: &str,
    candidate: f64,
    base: f64,
    abs_floor: f64,
    rel: f64,
) -> Result<()> {
    if !base.is_finite() || base < 0.0 {
        return Err(PerfError::new(
            PerfErrorCode::NoBaseline,
            format!("{name}: baseline value is degenerate ({base}); cannot compare"),
        ));
    }
    if !candidate.is_finite() || candidate < 0.0 {
        return Err(PerfError::harness(format!(
            "{name}: candidate value is non-finite ({candidate}); cannot compare"
        )));
    }
    let allowance = abs_floor.max(rel * base);
    let limit = base + allowance;
    if !limit.is_finite() {
        return Err(PerfError::harness(format!(
            "{name}: computed budget limit is non-finite ({limit})"
        )));
    }
    if candidate > limit {
        Err(PerfError::new(
            PerfErrorCode::BudgetBreach,
            format!(
                "{name}: candidate {candidate} exceeds limit {limit} (base {base} + max({abs_floor}, {rel}*base))"
            ),
        ))
    } else {
        Ok(())
    }
}

pub(super) fn budget_breach(name: &str, ratio: f64, ceiling: f64) -> PerfError {
    PerfError::new(
        PerfErrorCode::BudgetBreach,
        format!("{name}: ratio {ratio:.4} exceeds ceiling {ceiling:.4}"),
    )
}
