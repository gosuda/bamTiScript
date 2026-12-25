pub(super) use super::*;

pub(super) fn bh1_toml() -> &'static str {
    include_str!("../../../../perf/hosts/bh1.toml")
}

pub(super) fn sample_machine() -> MachineFingerprint {
    MachineFingerprint {
        kernel_release: "7.0.0-28-generic".to_owned(),
        kernel_version: "#28-Ubuntu SMP PREEMPT_DYNAMIC Sun Jun 21 01:01:36 UTC 2026".to_owned(),
        arch: "x86_64".to_owned(),
        cpu_model: "Intel(R) Xeon(R) Gold 6138 CPU @ 2.00GHz".to_owned(),
        sockets: 2,
        cores_per_socket: 20,
        microcode: "0x2007006".to_owned(),
        governor: "performance".to_owned(),
        swap_total_kib: 0,
    }
}

pub(super) fn sample_conditions() -> HostConditions {
    HostConditions {
        governor: "performance".to_owned(),
        swap_total_kib: 0,
        cpu_affinity: "0-19".to_owned(),
        memory_policy: "bind".to_owned(),
        memory_nodes: "0".to_owned(),
    }
}

pub(super) fn sample_observed_conditions() -> ObservedConditions {
    ObservedConditions {
        governor: "performance".to_owned(),
        swap_total_kib: 0,
        cpu_affinity: "0-19".to_owned(),
        memory_policy: "bind".to_owned(),
        memory_nodes: "0".to_owned(),
    }
}

pub(super) fn budget_policy() -> BudgetPolicy {
    BudgetPolicy {
        schema: PERF_SCHEMA_VERSION,
        wall_ratio: WallRatioPolicy {
            p50: 1.05,
            p95: 1.10,
            p99: 1.15,
        },
        rss: RssPolicy {
            p50_abs_bytes: 16 << 20,
            p50_rel: 0.05,
            p95_abs_bytes: 32 << 20,
            p95_rel: 0.10,
        },
        release: ReleasePolicy {
            comparator: "typescript@7.0.2".to_owned(),
            p95_ratio: 1.25,
            geomean_ratio: 1.00,
        },
    }
}

pub(super) fn result_with_baseline(base: Quantiles, candidate: Quantiles) -> MeasureResult {
    let mut phases = BTreeMap::new();
    for key in PHASE_KEYS {
        let value = if key == "total" {
            candidate
        } else {
            Quantiles::zero()
        };
        phases.insert(key.to_owned(), value);
    }
    MeasureResult {
        schema: PERF_SCHEMA_VERSION,
        host: "BH1".to_owned(),
        slice: "s0".to_owned(),
        benchmark_id: "s0-conformance-foundation".to_owned(),
        fingerprint: host_fingerprint_from_machine(&sample_machine()),
        conditions_expected: sample_conditions(),
        conditions_observed: sample_observed_conditions(),
        conditions_match: true,
        repeats: 3,
        phases,
        rss_bytes: Quantiles {
            p50: 100_000_000.0,
            p95: 100_000_000.0,
            p99: 100_000_000.0,
        },
        baseline: Some(Baseline {
            source: "perf/baselines/s0.json".to_owned(),
            wall_ms: base,
            rss_bytes: Quantiles {
                p50: 100_000_000.0,
                p95: 100_000_000.0,
                p99: 100_000_000.0,
            },
            release: None,
        }),
        selected: false,
    }
}

pub(super) fn host_fingerprint_from_machine(machine: &MachineFingerprint) -> HostFingerprint {
    HostFingerprint {
        kernel_release: machine.kernel_release.clone(),
        kernel_version: "#28-Ubuntu SMP PREEMPT_DYNAMIC".to_owned(),
        arch: machine.arch.clone(),
        cpu_model: machine.cpu_model.clone(),
        sockets: machine.sockets,
        cores_per_socket: machine.cores_per_socket,
        microcode: machine.microcode.clone(),
    }
}

pub(super) fn sample_host() -> HostManifest {
    HostManifest {
        schema: PERF_SCHEMA_VERSION,
        host: "BH1".to_owned(),
        fingerprint: host_fingerprint_from_machine(&sample_machine()),
        conditions: sample_conditions(),
        source: BTreeMap::new(),
    }
}

pub(super) fn sample_wall_samples() -> Vec<f64> {
    (0..SCORECARD_REPEATS)
        .map(|index| 100.0 + index as f64)
        .collect()
}

pub(super) fn sample_rss_samples() -> Vec<u64> {
    (1..=SCORECARD_REPEATS as u64).collect()
}

pub(super) fn sample_scorecard(host: &HostManifest) -> Scorecard {
    let wall = sample_wall_samples();
    let rss = sample_rss_samples();
    let rss_view: Vec<f64> = rss.iter().map(|&bytes| bytes as f64).collect();
    let wall_ms = Quantiles::from_samples(&wall);
    let rss_bytes = Quantiles::from_samples(&rss_view);
    let wall_ms_max = sample_max(&wall);
    let rss_bytes_max = rss.iter().copied().max().unwrap_or_default();
    let fixtures = SCORECARD_FIXTURES
        .iter()
        .map(|fixture| {
            (
                fixture.id.to_owned(),
                FixtureScore {
                    wall_ms,
                    wall_ms_max,
                    wall_ms_samples: wall.clone(),
                    rss_bytes,
                    rss_bytes_max,
                    rss_bytes_samples: rss.clone(),
                    argv: canonical_scorecard_argv(fixture.path),
                    exit_code: fixture.exit_code,
                },
            )
        })
        .collect();
    Scorecard {
        schema: PERF_SCHEMA_VERSION,
        comparator: "typescript@7.0.2".to_owned(),
        node_version: "v24.18.0".to_owned(),
        host: host.host.clone(),
        fingerprint: host.fingerprint.clone(),
        conditions_expected: host.conditions.clone(),
        conditions_observed: sample_observed_conditions(),
        conditions_match: true,
        repeats: SCORECARD_REPEATS as u32,
        fixtures,
    }
}

#[test]
pub(super) fn benchmark_manifest_without_fixtures_still_parses() {
    let manifest: BenchmarkManifest = toml::from_str(
        "schema = 2\n[[benchmark]]\nid = 'b'\nslice = 's0'\ninput = 'index.json'\nfacets = []\nbackends = []\nexpected = 'out.json'\ntimeout_ms = 1\n",
    )
    .unwrap();
    assert!(manifest.fixtures.is_empty());
}

#[test]
pub(super) fn load_baseline_rejects_unmatched_conditions_and_host() {
    let temp = crate::suite::TempDir::new("perf-baseline-validation").unwrap();
    let path = temp.path().join("baseline.json");
    let host = sample_host();
    let mut result = result_with_baseline(Quantiles::zero(), Quantiles::zero());
    result.conditions_match = false;
    fs::write(&path, serde_json::to_vec(&result).unwrap()).unwrap();
    assert_eq!(
        load_baseline(Some(&path), &host).unwrap_err().code,
        PerfErrorCode::NoBaseline
    );
    result.conditions_match = true;
    result.conditions_observed.cpu_affinity = "0-18".to_owned();
    fs::write(&path, serde_json::to_vec(&result).unwrap()).unwrap();
    assert_eq!(
        load_baseline(Some(&path), &host).unwrap_err().code,
        PerfErrorCode::NoBaseline
    );
    result.conditions_observed = sample_observed_conditions();
    result.host = "other".to_owned();
    fs::write(&path, serde_json::to_vec(&result).unwrap()).unwrap();
    assert_eq!(
        load_baseline(Some(&path), &host).unwrap_err().code,
        PerfErrorCode::NoBaseline
    );
}

pub(super) fn compiler_free_scorecard_workspace(root: &Path) -> ScorecardOptions {
    let host_path = root.join("perf/hosts/bh1.toml");
    let manifest_path = root.join("perf/benchmarks.toml");
    fs::create_dir_all(root.join("perf/hosts")).unwrap();
    fs::write(&host_path, bh1_toml()).unwrap();
    fs::write(
        &manifest_path,
        include_str!("../../../../perf/benchmarks.toml"),
    )
    .unwrap();
    ScorecardOptions {
        host_path,
        manifest_path,
        out_path: root.join("scorecard.json"),
        workspace_root: root.to_owned(),
    }
}

pub(super) fn assert_capture_rejected(options: &ScorecardOptions, expected: PerfErrorCode) {
    let codes = [
        capture_scorecard,
        crate::completion::capture_candidate_scorecard,
    ]
    .map(|capture| {
        let result = capture(options);
        assert!(!options.out_path.try_exists().unwrap());
        result.unwrap_err().code
    });
    assert_eq!(codes, [expected; 2]);
}

#[test]
pub(super) fn scorecard_capture_rejects_substituted_bench_hash_before_host_probe() {
    let temp = crate::suite::TempDir::new("perf-scorecard-workload").unwrap();
    let mut options = compiler_free_scorecard_workspace(temp.path());
    let mut manifest = load_manifest(&options.manifest_path).unwrap();
    let fixture = manifest
        .fixtures
        .iter_mut()
        .find(|fixture| fixture.group == FixtureGroup::Bench)
        .unwrap();
    fixture.sha256 = Some(crate::schema::sha256_hex(b"substituted workload"));
    options.manifest_path = temp.path().join("alternate.toml");
    fs::write(&options.manifest_path, toml::to_string(&manifest).unwrap()).unwrap();
    assert_eq!(load_manifest(&options.manifest_path).unwrap(), manifest);
    assert_capture_rejected(&options, PerfErrorCode::FixtureMismatch);
}

#[test]
pub(super) fn scorecard_capture_rejects_substituted_bh1_even_when_it_matches_the_machine() {
    let temp = crate::suite::TempDir::new("perf-scorecard-host").unwrap();
    let mut options = compiler_free_scorecard_workspace(temp.path());
    let mut host = load_host(&options.host_path).unwrap();
    let mut machine = sample_machine();
    machine.cpu_model = "Portable Non-BH1 Test CPU".to_owned();
    let alternate = host_fingerprint_from_machine(&machine);
    assert_ne!(alternate, host.fingerprint);
    host.fingerprint = alternate;
    options.host_path = temp.path().join("alternate.toml");
    fs::write(&options.host_path, toml::to_string(&host).unwrap()).unwrap();
    load_host(&options.host_path)
        .unwrap()
        .require_match(&machine)
        .unwrap();
    assert_capture_rejected(&options, PerfErrorCode::InvalidHost);
}

#[test]
pub(super) fn validate_scorecard_rejects_conditions_and_fingerprint_drift() {
    let host = sample_host();
    let mut card = sample_scorecard(&host);
    card.conditions_observed = ObservedConditions {
        governor: "powersave".to_owned(),
        ..sample_observed_conditions()
    };
    card.conditions_match = false;
    assert_eq!(
        validate_scorecard(&card, &host, "typescript@7.0.2")
            .unwrap_err()
            .code,
        PerfErrorCode::InvalidConditions
    );
    card.conditions_match = true;
    card.conditions_observed = sample_observed_conditions();
    card.conditions_observed.cpu_affinity = "0-18".to_owned();
    assert_eq!(
        validate_scorecard(&card, &host, "typescript@7.0.2")
            .unwrap_err()
            .code,
        PerfErrorCode::InvalidConditions
    );
    card.conditions_observed = sample_observed_conditions();
    card.conditions_observed.memory_nodes = "0-1".to_owned();
    assert_eq!(
        validate_scorecard(&card, &host, "typescript@7.0.2")
            .unwrap_err()
            .code,
        PerfErrorCode::InvalidConditions
    );
    card.conditions_observed = sample_observed_conditions();
    card.fingerprint.cpu_model = "different".to_owned();
    assert_eq!(
        validate_scorecard(&card, &host, "typescript@7.0.2")
            .unwrap_err()
            .code,
        PerfErrorCode::InvalidHost
    );
}

#[test]
pub(super) fn validate_scorecard_rejects_incomplete_and_degenerate_measurements() {
    let host = sample_host();
    let mut card = sample_scorecard(&host);
    validate_scorecard(&card, &host, "typescript@7.0.2").unwrap();

    card.fixtures.remove("bench-checker-ts");
    assert!(validate_scorecard(&card, &host, "typescript@7.0.2").is_err());
    card = sample_scorecard(&host);
    card.repeats = 0;
    assert!(validate_scorecard(&card, &host, "typescript@7.0.2").is_err());
    card = sample_scorecard(&host);
    card.fixtures.get_mut("bench-dom-dts").unwrap().argv.clear();
    assert!(validate_scorecard(&card, &host, "typescript@7.0.2").is_err());
    card = sample_scorecard(&host);
    card.fixtures
        .get_mut("bench-empty-ts")
        .unwrap()
        .rss_bytes
        .p95 = 0.0;
    assert!(validate_scorecard(&card, &host, "typescript@7.0.2").is_err());
    card = sample_scorecard(&host);
    card.fixtures
        .get_mut("bench-herebyfile")
        .unwrap()
        .wall_ms
        .p99 = f64::NAN;
    assert!(validate_scorecard(&card, &host, "typescript@7.0.2").is_err());
}

#[test]
pub(super) fn validate_scorecard_rejects_node_and_quantile_order_drift() {
    let host = sample_host();
    let mut card = sample_scorecard(&host);
    card.node_version = "v24.17.0".to_owned();
    assert!(validate_scorecard(&card, &host, "typescript@7.0.2").is_err());

    let mut card = sample_scorecard(&host);
    let wall = &mut card.fixtures.get_mut("bench-checker-ts").unwrap().wall_ms;
    wall.p50 = wall.p95 + 1.0;
    assert!(validate_scorecard(&card, &host, "typescript@7.0.2").is_err());

    let mut card = sample_scorecard(&host);
    let rss = &mut card.fixtures.get_mut("bench-dom-dts").unwrap().rss_bytes;
    rss.p95 = rss.p99 + 1.0;
    assert!(validate_scorecard(&card, &host, "typescript@7.0.2").is_err());
}

#[test]
pub(super) fn scorecard_rejects_fixture_exit_drift() {
    let host = sample_host();
    let mut card = sample_scorecard(&host);
    card.fixtures.get_mut("bench-checker-ts").unwrap().exit_code = 0;
    assert!(validate_scorecard(&card, &host, "typescript@7.0.2").is_err());
}

#[test]
pub(super) fn validate_scorecard_requires_exact_raw_sample_matrices() {
    let host = sample_host();
    let mut card = sample_scorecard(&host);
    validate_scorecard(&card, &host, "typescript@7.0.2").unwrap();

    card.fixtures
        .get_mut("bench-checker-ts")
        .unwrap()
        .wall_ms_samples
        .truncate(SCORECARD_REPEATS - 1);
    assert!(validate_scorecard(&card, &host, "typescript@7.0.2").is_err());

    let mut card = sample_scorecard(&host);
    card.fixtures
        .get_mut("bench-dom-dts")
        .unwrap()
        .wall_ms_samples
        .push(999.0);
    assert!(validate_scorecard(&card, &host, "typescript@7.0.2").is_err());

    let mut card = sample_scorecard(&host);
    card.fixtures
        .get_mut("bench-empty-ts")
        .unwrap()
        .rss_bytes_samples
        .truncate(SCORECARD_REPEATS - 1);
    assert!(validate_scorecard(&card, &host, "typescript@7.0.2").is_err());

    let mut card = sample_scorecard(&host);
    card.fixtures
        .get_mut("bench-herebyfile")
        .unwrap()
        .rss_bytes_samples
        .push(1);
    assert!(validate_scorecard(&card, &host, "typescript@7.0.2").is_err());

    let mut card = sample_scorecard(&host);
    for score in card.fixtures.values_mut() {
        score.wall_ms_samples.clear();
        score.rss_bytes_samples.clear();
    }
    assert!(validate_scorecard(&card, &host, "typescript@7.0.2").is_err());
}

#[test]
pub(super) fn scorecard_without_raw_samples_fails_closed() {
    let host = sample_host();
    let card = sample_scorecard(&host);
    let mut value = serde_json::to_value(&card).unwrap();
    for fixture in value["fixtures"].as_object_mut().unwrap().values_mut() {
        let fixture = fixture.as_object_mut().unwrap();
        for field in [
            "wall_ms_max",
            "wall_ms_samples",
            "rss_bytes_max",
            "rss_bytes_samples",
        ] {
            fixture.remove(field);
        }
    }
    let legacy: Scorecard = serde_json::from_value(value).unwrap();
    assert_eq!(
        validate_scorecard(&legacy, &host, "typescript@7.0.2")
            .unwrap_err()
            .code,
        PerfErrorCode::HarnessError
    );
}

pub(super) fn validate_constant_wall_ms(ms: f64) -> Result<(), PerfErrorCode> {
    let host = sample_host();
    let mut card = sample_scorecard(&host);
    let score = card.fixtures.get_mut("bench-checker-ts").unwrap();
    score.wall_ms_samples.fill(ms);
    score.wall_ms = Quantiles {
        p50: ms,
        p95: ms,
        p99: ms,
    };
    score.wall_ms_max = ms;
    validate_scorecard(&card, &host, "typescript@7.0.2").map_err(|error| error.code)
}

#[test]
pub(super) fn validate_scorecard_accepts_wall_times_from_one_nanosecond_until_deadline() {
    for elapsed in [
        Duration::from_nanos(1),
        Duration::from_millis(125),
        Duration::new(119, 999_999_999),
    ] {
        let ms = elapsed.as_secs_f64() * 1_000.0;
        assert_eq!(validate_constant_wall_ms(ms), Ok(()), "{elapsed:?}");
    }
}

#[test]
pub(super) fn validate_scorecard_rejects_positive_subnanosecond_wall_time() {
    let tick_ms = Duration::from_nanos(1).as_secs_f64() * 1_000.0;
    assert_eq!(
        validate_constant_wall_ms(tick_ms / 2.0),
        Err(PerfErrorCode::HarnessError)
    );
}

#[test]
pub(super) fn a_millisecond_float_that_rounds_to_the_deadline_cannot_be_a_completed_sample() {
    let deadline = Duration::from_secs(120);
    let rounded_down = (deadline.as_secs_f64() * 1_000.0).next_down();
    assert_eq!(Duration::from_secs_f64(rounded_down / 1_000.0), deadline);
    assert_eq!(
        validate_constant_wall_ms(rounded_down),
        Err(PerfErrorCode::HarnessError)
    );
}

#[test]
pub(super) fn validate_scorecard_rejects_wall_time_at_deadline() {
    let ms = Duration::from_secs(120).as_secs_f64() * 1_000.0;
    assert_eq!(
        validate_constant_wall_ms(ms),
        Err(PerfErrorCode::HarnessError)
    );
}

#[test]
pub(super) fn validate_scorecard_rejects_wall_time_after_deadline() {
    let ms = Duration::new(120, 1).as_secs_f64() * 1_000.0;
    assert_eq!(
        validate_constant_wall_ms(ms),
        Err(PerfErrorCode::HarnessError)
    );
}

#[test]
pub(super) fn validate_scorecard_rejects_invalid_and_tampered_raw_evidence() {
    let host = sample_host();

    let mut card = sample_scorecard(&host);
    card.fixtures
        .get_mut("bench-checker-ts")
        .unwrap()
        .wall_ms_samples[0] = f64::NAN;
    assert!(validate_scorecard(&card, &host, "typescript@7.0.2").is_err());

    let mut card = sample_scorecard(&host);
    card.fixtures
        .get_mut("bench-checker-ts")
        .unwrap()
        .wall_ms_samples[0] = -1.0;
    assert!(validate_scorecard(&card, &host, "typescript@7.0.2").is_err());

    let mut card = sample_scorecard(&host);
    card.fixtures
        .get_mut("bench-dom-dts")
        .unwrap()
        .wall_ms_samples[0] = 0.0;
    assert!(validate_scorecard(&card, &host, "typescript@7.0.2").is_err());

    let mut card = sample_scorecard(&host);
    card.fixtures
        .get_mut("bench-empty-ts")
        .unwrap()
        .rss_bytes_samples[0] = 0;
    assert!(validate_scorecard(&card, &host, "typescript@7.0.2").is_err());

    let mut card = sample_scorecard(&host);
    card.fixtures
        .get_mut("bench-herebyfile")
        .unwrap()
        .wall_ms
        .p95 += 0.5;
    assert!(validate_scorecard(&card, &host, "typescript@7.0.2").is_err());

    let mut card = sample_scorecard(&host);
    card.fixtures
        .get_mut("bench-jsx-complexity")
        .unwrap()
        .wall_ms_max += 1.0;
    assert!(validate_scorecard(&card, &host, "typescript@7.0.2").is_err());

    let mut card = sample_scorecard(&host);
    card.fixtures
        .get_mut("bench-checker-ts")
        .unwrap()
        .rss_bytes
        .p50 -= 1.0;
    assert!(validate_scorecard(&card, &host, "typescript@7.0.2").is_err());

    let mut card = sample_scorecard(&host);
    card.fixtures
        .get_mut("bench-dom-dts")
        .unwrap()
        .rss_bytes_max += 1;
    assert!(validate_scorecard(&card, &host, "typescript@7.0.2").is_err());
}

#[test]
pub(super) fn zero_peak_rss_is_rejected_before_scorecard_capture() {
    assert!(require_positive_peak_rss("bench-empty-ts", 0).is_err());
    assert_eq!(require_positive_peak_rss("bench-empty-ts", 1).unwrap(), 1);
}

#[test]
pub(super) fn live_scorecard_validation_rejects_identity_and_condition_drift() {
    let host = sample_host();
    let card = sample_scorecard(&host);
    validate_scorecard_with_conditions(
        &card,
        &host,
        "typescript@7.0.2",
        &sample_machine(),
        &sample_observed_conditions(),
    )
    .unwrap();

    let mut machine = sample_machine();
    machine.cpu_model = "different".to_owned();
    assert_eq!(
        validate_scorecard_with_conditions(
            &card,
            &host,
            "typescript@7.0.2",
            &machine,
            &sample_observed_conditions(),
        )
        .unwrap_err()
        .code,
        PerfErrorCode::InvalidHost
    );
    let mut observed = sample_observed_conditions();
    observed.memory_policy = "default".to_owned();
    assert_eq!(
        validate_scorecard_with_conditions(
            &card,
            &host,
            "typescript@7.0.2",
            &sample_machine(),
            &observed,
        )
        .unwrap_err()
        .code,
        PerfErrorCode::InvalidConditions
    );
}

#[test]
pub(super) fn bless_baseline_refuses_unmatched_conditions_before_writing() {
    let machine = sample_machine();
    let fixture_conditions = sample_observed_conditions();
    let temp = crate::suite::TempDir::new("perf-bless-conditions").unwrap();
    let host = HostManifest {
        schema: PERF_SCHEMA_VERSION,
        host: "fixture-host".to_owned(),
        fingerprint: host_fingerprint_from_machine(&machine),
        conditions: HostConditions {
            governor: fixture_conditions.governor.clone(),
            swap_total_kib: fixture_conditions.swap_total_kib,
            cpu_affinity: fixture_conditions.cpu_affinity.clone(),
            memory_policy: fixture_conditions.memory_policy.clone(),
            memory_nodes: fixture_conditions.memory_nodes.clone(),
        },
        source: BTreeMap::new(),
    };
    let mut result = result_with_baseline(Quantiles::zero(), Quantiles::zero());
    result.host = host.host.clone();
    result.fingerprint = host.fingerprint.clone();
    result.conditions_expected = host.conditions.clone();
    result.conditions_observed = fixture_conditions.clone();
    result.conditions_match = false;
    let host_path = temp.path().join("host.toml");
    let result_path = temp.path().join("result.json");
    let out_path = temp.path().join("baseline.json");
    fs::write(&host_path, toml::to_string(&host).unwrap()).unwrap();
    fs::write(&result_path, serde_json::to_vec(&result).unwrap()).unwrap();
    let error = bless_baseline_with_evidence(
        &host,
        &machine,
        &fixture_conditions,
        &result_path,
        &out_path,
    )
    .unwrap_err();
    assert_eq!(error.code, PerfErrorCode::InvalidConditions);
    assert!(!out_path.exists());

    result.conditions_match = true;
    result.conditions_expected.cpu_affinity = "0-18".to_owned();
    fs::write(&result_path, serde_json::to_vec(&result).unwrap()).unwrap();
    assert_eq!(
        bless_baseline_with_evidence(
            &host,
            &machine,
            &fixture_conditions,
            &result_path,
            &out_path,
        )
        .unwrap_err()
        .code,
        PerfErrorCode::InvalidConditions
    );
    assert!(!out_path.exists());

    result.conditions_expected = host.conditions.clone();
    fs::write(&result_path, serde_json::to_vec(&result).unwrap()).unwrap();
    bless_baseline_with_evidence(
        &host,
        &machine,
        &fixture_conditions,
        &result_path,
        &out_path,
    )
    .unwrap();
    assert_eq!(load_result(&out_path).unwrap(), result);
}

#[test]
pub(super) fn host_read_parses_committed_manifest() {
    let host = toml::from_str::<HostManifest>(bh1_toml()).expect("parse bh1.toml");
    assert_eq!(host.schema, PERF_SCHEMA_VERSION);
    assert_eq!(host.host, "BH1");
    assert_eq!(host.fingerprint.kernel_release, "7.0.0-30-generic");
    assert_eq!(host.fingerprint.arch, "x86_64");
    assert_eq!(
        host.fingerprint.cpu_model,
        "Intel(R) Xeon(R) Gold 6138 CPU @ 2.00GHz"
    );
    assert_eq!(host.fingerprint.sockets, 2);
    assert_eq!(host.fingerprint.cores_per_socket, 20);
    assert_eq!(host.conditions.governor, "powersave");
    assert_eq!(host.conditions.swap_total_kib, 403_979_000);
    assert_eq!(
        host.source.get("governor").map(String::as_str),
        Some(bamts_platform::LINUX_GOVERNOR_SOURCE)
    );
    assert_eq!(host.conditions.cpu_affinity, "0-19");
    assert_eq!(host.conditions.memory_policy, "bind");
    assert_eq!(host.conditions.memory_nodes, "0");
}

mod portable;
