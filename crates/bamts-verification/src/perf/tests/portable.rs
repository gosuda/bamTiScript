use super::*;

#[cfg(target_os = "linux")]
#[test]
#[ignore = "requires live host /proc/cpuinfo microcode metadata"]
fn host_read_reads_live_proc_and_sys_evidence() {
    let machine = read_machine_fingerprint().expect("read live host evidence");
    assert!(!machine.kernel_release.is_empty());
    assert!(!machine.cpu_model.is_empty());
    assert!(machine.sockets >= 1);
    assert!(machine.cores_per_socket >= 1);
    assert!(!machine.governor.is_empty());
}

#[test]
fn fingerprint_matches_identical_identity() {
    let machine = sample_machine();
    let fingerprint = host_fingerprint_from_machine(&machine);
    assert!(fingerprint.identity_mismatches(&machine).is_empty());
    assert!(fingerprint.require_match(&machine).is_ok());
}

#[test]
fn fingerprint_mismatch_is_invalid_host() {
    let machine = sample_machine();
    let mut fingerprint = host_fingerprint_from_machine(&machine);
    fingerprint.cpu_model = "Intel(R) Xeon(R) Gold 9999 CPU @ 9.00GHz".to_owned();
    let diffs = fingerprint.identity_mismatches(&machine);
    assert_eq!(diffs, vec!["cpu_model".to_owned()]);
    let error = fingerprint.require_match(&machine).unwrap_err();
    assert_eq!(error.code, PerfErrorCode::InvalidHost);
}

#[test]
fn runtime_condition_mismatch_is_advisory_not_invalid_host() {
    let machine = sample_machine();
    let fingerprint = host_fingerprint_from_machine(&machine);
    // Identity still matches even when governor/swap differ.
    assert!(fingerprint.require_match(&machine).is_ok());
    let untuned = HostConditions {
        governor: "powersave".to_owned(),
        swap_total_kib: 4096,
        ..sample_conditions()
    };
    let observed = sample_observed_conditions();
    // Observed (performance/0) does not satisfy an untuned expectation.
    assert!(!observed.satisfies(&untuned));
    // But a matching expectation is satisfied.
    let tuned = sample_conditions();
    assert!(observed.satisfies(&tuned));
}

#[test]
fn compare_passes_when_within_budget() {
    let base = Quantiles {
        p50: 100.0,
        p95: 100.0,
        p99: 100.0,
    };
    let candidate = Quantiles {
        p50: 103.0,
        p95: 108.0,
        p99: 110.0,
    };
    let result = result_with_baseline(base, candidate);
    assert!(evaluate_budgets(&result, &budget_policy()).is_ok());
    assert!(
        compare_with_conditions(
            &result,
            &budget_policy(),
            &sample_host(),
            &sample_machine(),
            &sample_observed_conditions(),
        )
        .is_ok()
    );
}

#[test]
fn compare_fails_on_wall_ratio_breach() {
    let base = Quantiles {
        p50: 100.0,
        p95: 100.0,
        p99: 100.0,
    };
    let candidate = Quantiles {
        p50: 100.0,
        p95: 150.0,
        p99: 100.0,
    };
    let result = result_with_baseline(base, candidate);
    let error = evaluate_budgets(&result, &budget_policy()).unwrap_err();
    assert_eq!(error.code, PerfErrorCode::BudgetBreach);
    assert!(error.detail.contains("wall.p95"));
}

#[test]
fn compare_without_baseline_passes() {
    let base = Quantiles::zero();
    let candidate = Quantiles::zero();
    let mut result = result_with_baseline(base, candidate);
    result.baseline = None;
    assert!(evaluate_budgets(&result, &budget_policy()).is_ok());
}

#[test]
fn perf_budget_rejects_slice_without_baseline() {
    let manifest: BenchmarkManifest =
        toml::from_str(include_str!("../../../../../perf/benchmarks.toml"))
            .expect("parse benchmarks fixture");
    let s11 = manifest
        .find_slice("s11")
        .expect("s11 placeholder fixture must exist");
    assert!(
        s11.selected,
        "s11 placeholder must be selected for the budget gate"
    );

    let mut phases = BTreeMap::new();
    for key in PHASE_KEYS {
        phases.insert(key.to_owned(), Quantiles::zero());
    }

    let result = MeasureResult {
        schema: PERF_SCHEMA_VERSION,
        host: "BH1".to_owned(),
        slice: s11.slice.clone(),
        benchmark_id: s11.id.clone(),
        fingerprint: host_fingerprint_from_machine(&sample_machine()),
        conditions_expected: sample_conditions(),
        conditions_observed: sample_observed_conditions(),
        conditions_match: true,
        repeats: 3,
        phases,
        rss_bytes: Quantiles::zero(),
        baseline: None,
        selected: true,
    };

    let error = compare_with_conditions(
        &result,
        &budget_policy(),
        &sample_host(),
        &sample_machine(),
        &sample_observed_conditions(),
    )
    .expect_err("selected slice without baseline must fail the budget gate");
    assert_eq!(error.code, PerfErrorCode::NoBaseline);
    assert_eq!(error.code.exit_code(), 4);
    assert!(error.detail.contains("s11"), "error must name the slice");
    assert!(
        error.detail.contains("s11-language-service"),
        "error must name the benchmark"
    );
    assert!(
        error.detail.contains("baseline"),
        "error must name the missing baseline"
    );
}

#[test]
fn compare_detects_stale_host_identity() {
    let base = Quantiles::zero();
    let result = result_with_baseline(base, base);
    let mut machine = sample_machine();
    machine.cpu_model = "Different CPU".to_owned();
    let error = compare_with_conditions(
        &result,
        &budget_policy(),
        &sample_host(),
        &machine,
        &sample_observed_conditions(),
    )
    .unwrap_err();
    assert_eq!(error.code, PerfErrorCode::InvalidHost);
}

#[test]
fn nearest_rank_uses_ceil_rank() {
    let samples = [10.0, 20.0, 30.0, 40.0];
    assert_eq!(nearest_rank(&samples, 0.50), 20.0);
    assert_eq!(nearest_rank(&samples, 0.95), 40.0);
    assert_eq!(nearest_rank(&[], 0.5), 0.0);
}

#[test]
fn measured_result_carries_all_required_phase_keys_with_positive_total() {
    let candidate = Quantiles {
        p50: 12.5,
        p95: 18.0,
        p99: 20.0,
    };
    let result = result_with_baseline(Quantiles::zero(), candidate);
    // Every required phase key is present in the measured result.
    for key in PHASE_KEYS {
        assert!(
            result.phases.contains_key(key),
            "measured result must carry phase key `{key}`"
        );
    }
    // The gate accepts a complete result, and total wall is positive.
    require_phase_keys(&result.phases).expect("complete phase map passes the gate");
    assert!(result.phases["total"].p50 > 0.0, "total wall is positive");
}

#[test]
fn require_phase_keys_rejects_a_missing_key_as_harness_error() {
    let mut result = result_with_baseline(Quantiles::zero(), Quantiles::zero());
    result.phases.remove("check");
    let error =
        require_phase_keys(&result.phases).expect_err("a result missing `check` must be rejected");
    assert_eq!(error.code, PerfErrorCode::HarnessError);
    assert_eq!(error.code.exit_code(), 6);
    assert!(error.detail.contains("check"));
}

#[test]
fn load_baseline_rejects_missing_total_phase() {
    // A baseline JSON that parsed successfully but has no `total` phase key
    // must fail loudly with NoBaseline, not silently fall back to zero and
    // pass every wall-time budget.
    let mut result = result_with_baseline(Quantiles::zero(), Quantiles::zero());
    result.phases.remove("total");
    let json = serde_json::to_string_pretty(&result).expect("serialize baseline");
    let dir = std::env::temp_dir();
    let path = dir.join("bamts_perf_baseline_no_total.json");
    std::fs::write(&path, &json).expect("write temp baseline");
    let error = load_baseline(
        Some(&path),
        &HostManifest {
            schema: PERF_SCHEMA_VERSION,
            host: "BH1".to_owned(),
            fingerprint: HostFingerprint {
                kernel_release: "7.0.0-28-generic".to_owned(),
                kernel_version: "#28-Ubuntu SMP PREEMPT_DYNAMIC".to_owned(),
                arch: "x86_64".to_owned(),
                cpu_model: "Intel(R) Xeon(R) Gold 6138 CPU @ 2.00GHz".to_owned(),
                sockets: 2,
                cores_per_socket: 20,
                microcode: "0x2007006".to_owned(),
            },
            conditions: sample_conditions(),
            source: BTreeMap::new(),
        },
    )
    .expect_err("baseline missing `total` must be rejected")
    .code;
    assert_eq!(error, PerfErrorCode::NoBaseline);
    assert_eq!(error.exit_code(), 4);
    let _ = std::fs::remove_file(&path);
}

fn assert_reset_denied_before_work(source: &str, denial: &std::io::Error) {
    let error = measure_peak::<()>(|| panic!("work ran despite a denied peak reset"))
        .expect_err("a denied peak reset must prevent measurement");
    let expected = bamts_platform::PlatformError::Read {
        source: source.to_owned(),
        detail: denial.to_string(),
    };
    assert_eq!(error.code, PerfErrorCode::HarnessError);
    assert_eq!(error.detail, expected.to_string());
}

#[test]
fn the_peak_window_reports_a_touched_allocation() {
    const BYTES: usize = 64 * 1024 * 1024;
    const BEFORE_BYTES: usize = 256 * 1024 * 1024;
    const HOLD_FOR_SAMPLER: Duration = Duration::from_millis(150);
    const TEST_NAME: &str = "perf::tests::portable::the_peak_window_reports_a_touched_allocation";
    const CHILD: &str = "BAMTS_PEAK_WINDOW_TEST_CHILD";
    if std::env::var_os(CHILD).is_none() {
        let output = Command::new(std::env::current_exe().expect("test executable"))
            .args(["--exact", TEST_NAME, "--test-threads=1"])
            .env(CHILD, "1")
            .output()
            .expect("start isolated peak-window test");
        let stdout = String::from_utf8_lossy(&output.stdout);
        assert!(
            output.status.success() && stdout.contains("1 passed; 0 failed"),
            "isolated {TEST_NAME} did not pass: {}\n{stdout}\n{}",
            output.status,
            String::from_utf8_lossy(&output.stderr)
        );
        return;
    }
    if let Some((source, denial)) = peak_window_probe::reset_denial() {
        assert_reset_denied_before_work(source, &denial);
    } else {
        {
            let block = vec![1_u8; BEFORE_BYTES];
            assert_eq!(
                block.iter().filter(|byte| **byte == 1).count(),
                BEFORE_BYTES
            );
        }
        let (marker, peak) = measure_peak(|| {
            let block = vec![1_u8; BYTES];
            thread::sleep(HOLD_FOR_SAMPLER);
            assert_eq!(block.iter().filter(|byte| **byte == 1).count(), BYTES);
            Ok("done")
        })
        .unwrap();
        assert_eq!(marker, "done");
        assert!(peak >= BYTES as u64, "peak {peak} is below the allocation");
        assert!(
            peak < BEFORE_BYTES as u64,
            "peak {peak} still includes the allocation made before the window"
        );
    }
}

#[test]
fn a_failed_measurement_returns_the_work_error() {
    if let Some((source, denial)) = peak_window_probe::reset_denial() {
        assert_reset_denied_before_work(source, &denial);
    } else {
        let error = measure_peak::<()>(|| Err(PerfError::harness("work failed"))).unwrap_err();
        assert_eq!(error.code, PerfErrorCode::HarnessError);
        assert_eq!(error.detail, "work failed");
    }
}

#[cfg(all(target_os = "linux", target_pointer_width = "64"))]
#[test]
fn a_reaped_child_peak_is_a_scorecard_harness_error() {
    let mut child = Command::new(std::env::current_exe().expect("test executable"))
        .arg("--help")
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .spawn()
        .expect("start finite child");
    let deadline = Instant::now() + Duration::from_secs(5);
    let status = wait_for_scorecard_exit(&mut child, deadline).unwrap_or_else(|error| {
        let _ = child.kill();
        wait_for_scorecard_exit(&mut child, Instant::now() + Duration::from_secs(5))
            .expect("reap failed probe");
        panic!("wait for probe: {error}");
    });
    assert_eq!(status.code(), Some(0));

    let error = bamts_platform::exited_child_peak_bytes(&child)
        .expect_err("a reaped child has no waitable peak");
    assert_eq!(
        error,
        bamts_platform::PlatformError::ProcessGone(child.id())
    );
    let failure = collect_scorecard_sample(&mut child, "reaped probe", Instant::now())
        .expect_err("a reaped child cannot supply a scorecard sample");
    assert_eq!(failure.code, PerfErrorCode::HarnessError);
    assert_eq!(failure.detail, error.to_string());
}

#[test]
fn scorecard_sample_measures_a_successful_compiler_child() {
    use std::io::Write;

    use crate::corpus::{BamtsRunner, ExecutionMode, load_corpus};

    const CASE: &str = "tiny-invariant";
    const REPORT: &str = "BAMTS_SCORECARD_CHILD_EXIT_REPORT";
    if !cfg!(all(target_os = "linux", target_pointer_width = "64")) {
        let error = scorecard_sample(&mut Command::new(""), CASE)
            .expect_err("unsupported hosts must refuse before spawning");
        assert_eq!(error.code, PerfErrorCode::InvalidHost);
        return;
    }
    if let Some(path) = std::env::var_os(REPORT) {
        let root = Path::new(env!("CARGO_MANIFEST_DIR"))
            .ancestors()
            .nth(2)
            .expect("workspace root");
        let corpus = load_corpus(root).expect("validated corpus");
        let case = corpus.case(CASE).expect("compiler workload");
        let outcome = BamtsRunner::new(root)
            .run_case(case, ExecutionMode::Interpreter)
            .expect("compile and run case");
        assert!(outcome.is_reliable());
        let code = outcome.exit_code.expect("case exited normally");
        fs::File::create_new(path)
            .expect("create case exit report")
            .write_all(&code.to_le_bytes())
            .expect("report case exit");
        return;
    }

    let temp = crate::suite::TempDir::new("scorecard-child").expect("case report directory");
    let report = temp.path().join("exit-code");
    let mut command = Command::new(std::env::current_exe().expect("test executable"));
    command
        .args([
            "--exact",
            "perf::tests::portable::scorecard_sample_measures_a_successful_compiler_child",
        ])
        .env(REPORT, &report)
        .stdin(Stdio::null())
        .stdout(Stdio::null());
    #[cfg(unix)]
    {
        use std::os::unix::process::CommandExt;
        command.process_group(0);
    }

    let (status, elapsed, peak) = scorecard_sample(&mut command, CASE).expect("child sample");
    assert_eq!(status.code(), Some(0));
    let case_exit = fs::read(report).expect("child must have run the selected case");
    assert_eq!(case_exit, 0_i32.to_le_bytes());
    assert!(!elapsed.is_zero());
    assert!(peak > 0, "missing compiler peak");
}

#[test]
fn evaluate_budgets_rejects_missing_total_phase() {
    let base = Quantiles {
        p50: 100.0,
        p95: 100.0,
        p99: 100.0,
    };
    let candidate = Quantiles {
        p50: 100.0,
        p95: 100.0,
        p99: 100.0,
    };
    let mut result = result_with_baseline(base, candidate);
    result.selected = true;
    result.phases.remove("total");
    let error = evaluate_budgets(&result, &budget_policy()).unwrap_err();
    assert_eq!(error.code, PerfErrorCode::HarnessError);
    assert!(
        error.detail.contains("total"),
        "error must name the missing phase"
    );
    assert!(
        error.detail.contains(&result.slice),
        "error must name the slice"
    );
}

#[test]
fn evaluate_budgets_rejects_zero_baseline_wall() {
    let mut result = result_with_baseline(
        Quantiles::zero(),
        Quantiles {
            p50: 100.0,
            p95: 100.0,
            p99: 100.0,
        },
    );
    result.selected = true;
    let error = evaluate_budgets(&result, &budget_policy()).unwrap_err();
    assert_eq!(error.code, PerfErrorCode::NoBaseline);
    assert!(
        error.detail.contains("wall.p50"),
        "error must name the field"
    );
    assert!(
        error.detail.contains("degenerate"),
        "error must identify the baseline as degenerate"
    );
}

#[test]
fn evaluate_budgets_rejects_nan_baseline_wall() {
    let mut base = Quantiles {
        p50: 100.0,
        p95: 100.0,
        p99: 100.0,
    };
    base.p95 = f64::NAN;
    let candidate = Quantiles {
        p50: 100.0,
        p95: 100.0,
        p99: 100.0,
    };
    let mut result = result_with_baseline(base, candidate);
    result.selected = true;
    let error = evaluate_budgets(&result, &budget_policy()).unwrap_err();
    assert_eq!(error.code, PerfErrorCode::NoBaseline);
    assert!(
        error.detail.contains("wall.p95"),
        "error must name the field"
    );
    assert!(error.detail.contains("NaN") || error.detail.contains("degenerate"));
}

#[test]
fn evaluate_budgets_rejects_infinite_baseline_wall() {
    let mut result = result_with_baseline(
        Quantiles {
            p50: f64::INFINITY,
            p95: 100.0,
            p99: 100.0,
        },
        Quantiles {
            p50: 100.0,
            p95: 100.0,
            p99: 100.0,
        },
    );
    result.selected = true;
    let error = evaluate_budgets(&result, &budget_policy()).unwrap_err();
    assert_eq!(error.code, PerfErrorCode::NoBaseline);
    assert!(
        error.detail.contains("wall.p50"),
        "error must name the field"
    );
    assert!(error.detail.contains("degenerate"));
}

#[test]
fn evaluate_budgets_rejects_nan_candidate_wall() {
    let base = Quantiles {
        p50: 100.0,
        p95: 100.0,
        p99: 100.0,
    };
    let mut candidate = Quantiles {
        p50: 100.0,
        p95: 100.0,
        p99: 100.0,
    };
    candidate.p99 = f64::NAN;
    let mut result = result_with_baseline(base, candidate);
    result.selected = true;
    let error = evaluate_budgets(&result, &budget_policy()).unwrap_err();
    assert_eq!(error.code, PerfErrorCode::HarnessError);
    assert!(
        error.detail.contains("wall.p99"),
        "error must name the field"
    );
    assert!(error.detail.contains("non-finite"));
}

#[test]
fn evaluate_budgets_rejects_infinite_candidate_rss() {
    let base = Quantiles {
        p50: 100.0,
        p95: 100.0,
        p99: 100.0,
    };
    let candidate = Quantiles {
        p50: 100.0,
        p95: 100.0,
        p99: 100.0,
    };
    let mut result = result_with_baseline(base, candidate);
    result.selected = true;
    result.rss_bytes.p95 = f64::INFINITY;
    let error = evaluate_budgets(&result, &budget_policy()).unwrap_err();
    assert_eq!(error.code, PerfErrorCode::HarnessError);
    assert!(
        error.detail.contains("rss.p95"),
        "error must name the field"
    );
    assert!(error.detail.contains("non-finite"));
}

#[test]
fn evaluate_budgets_rejects_nan_release_ratio() {
    let base = Quantiles {
        p50: 100.0,
        p95: 100.0,
        p99: 100.0,
    };
    let candidate = Quantiles {
        p50: 100.0,
        p95: 100.0,
        p99: 100.0,
    };
    let mut result = result_with_baseline(base, candidate);
    result.selected = true;
    result.baseline.as_mut().unwrap().release = Some(ReleaseBaseline {
        comparator: "typescript@7.0.2".to_owned(),
        wall_p95_ratio: f64::NAN,
        geomean_ratio: 0.95,
    });
    let error = evaluate_budgets(&result, &budget_policy()).unwrap_err();
    assert_eq!(error.code, PerfErrorCode::NoBaseline);
    assert!(
        error.detail.contains("release"),
        "error must mention release ratios"
    );
}

#[test]
fn evaluate_budgets_passes_valid_selected_baseline() {
    let base = Quantiles {
        p50: 100.0,
        p95: 100.0,
        p99: 100.0,
    };
    let candidate = Quantiles {
        p50: 103.0,
        p95: 108.0,
        p99: 110.0,
    };
    let mut result = result_with_baseline(base, candidate);
    result.selected = true;
    assert!(
        evaluate_budgets(&result, &budget_policy()).is_ok(),
        "valid selected baseline must pass the budget gate"
    );
}

#[test]
fn schema_v2_pins_process_placement() {
    assert_eq!(PERF_SCHEMA_VERSION, 2);
    assert!(require_schema(Path::new("v1.toml"), 1).is_err());

    let host = sample_host();
    let mut result = result_with_baseline(Quantiles::zero(), Quantiles::zero());
    result.schema = 1;
    assert_eq!(
        compare_with_conditions(
            &result,
            &budget_policy(),
            &host,
            &sample_machine(),
            &sample_observed_conditions(),
        )
        .unwrap_err()
        .code,
        PerfErrorCode::InvalidHost
    );
    let mut card = sample_scorecard(&host);
    card.schema = 1;
    assert_eq!(
        validate_scorecard(&card, &host, "typescript@7.0.2")
            .unwrap_err()
            .code,
        PerfErrorCode::HarnessError
    );
}

#[test]
fn recorded_expected_condition_drift_is_invalid_conditions() {
    let host = sample_host();
    let mut result = result_with_baseline(Quantiles::zero(), Quantiles::zero());
    result.conditions_expected.memory_policy = "default".to_owned();
    assert_eq!(
        compare_with_conditions(
            &result,
            &budget_policy(),
            &host,
            &sample_machine(),
            &sample_observed_conditions(),
        )
        .unwrap_err()
        .code,
        PerfErrorCode::InvalidConditions
    );

    let mut card = sample_scorecard(&host);
    card.conditions_expected.memory_nodes = "0-1".to_owned();
    assert_eq!(
        validate_scorecard(&card, &host, "typescript@7.0.2")
            .unwrap_err()
            .code,
        PerfErrorCode::InvalidConditions
    );
}

#[test]
fn observed_conditions_match_every_field_exactly() {
    let expected = sample_conditions();
    let observed = sample_observed_conditions();
    assert!(observed.satisfies(&expected));

    let mismatches = [
        ObservedConditions {
            governor: "powersave".to_owned(),
            ..observed.clone()
        },
        ObservedConditions {
            swap_total_kib: 1,
            ..observed.clone()
        },
        ObservedConditions {
            cpu_affinity: "0-18".to_owned(),
            ..observed.clone()
        },
        ObservedConditions {
            memory_policy: "default".to_owned(),
            ..observed.clone()
        },
        ObservedConditions {
            memory_nodes: "0-1".to_owned(),
            ..observed
        },
    ];
    for mismatch in mismatches {
        assert!(!mismatch.satisfies(&expected));
    }
}
