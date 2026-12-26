use super::*;

#[test]
fn interpreter_runner_judges_async_done_fixture() {
    let harness = runner_scratch("async-harness");
    let scratch = runner_scratch("async-scratch");
    write_harness(&harness, "assert.js", ASSERT_JS);
    write_harness(&harness, "sta.js", STA_JS);
    write_harness(&harness, "doneprintHandle.js", DONEPRINT_JS);
    let source = wrap(
        "description: an async test completes through $DONE\nflags: [async]",
        "$DONE();",
    );
    let parsed = parse_test(&source).unwrap();
    assert!(parsed.frontmatter.has(Flag::Async));
    let plan = plan_execution(&parsed.frontmatter, &harness).unwrap();
    let sources = load_harness_sources(&plan, &FileHarnessLoader).unwrap();
    let runner = backend_runner(ExecutionMode::Interpreter, &scratch).unwrap();
    for variant in &plan.variants {
        run_variant(&runner, &parsed, &plan, &sources, variant).unwrap();
    }
}

/// An async request expecting `negative`, with the deadline the trace
/// helpers below share.
fn negative_async_request(negative: Option<Negative>) -> RunRequest {
    RunRequest {
        mode: ExecutionMode::Interpreter,
        variant: ExecutionVariant {
            kind: SourceKind::ScriptNonStrict,
        },
        script: ComposedScript {
            bytes: Vec::new(),
            test_offset: 0,
            kind: SourceKind::ScriptNonStrict,
            untouched: false,
        },
        negative,
        async_done: true,
        can_block: true,
        deadline: Duration::from_millis(100),
    }
}

/// An async outcome whose single `$DONE` event carries `failure_value`.
fn async_done_outcome(kind: DoneEventKind, failure_value: Option<&str>) -> RunOutcome {
    RunOutcome::Async(AsyncTrace {
        events: vec![DoneEvent {
            kind,
            at: Duration::from_millis(1),
        }],
        failure_value: failure_value.map(str::to_owned),
        exited_at: None,
        deadline: Duration::from_millis(100),
    })
}

#[test]
fn an_async_done_failure_satisfies_a_matching_runtime_negative() {
    let request = negative_async_request(Some(Negative {
        phase: NegativePhase::Runtime,
        error_type: NegativeType::Test262Error,
    }));
    let outcome = async_done_outcome(DoneEventKind::Error, Some("Test262Error: expected failure"));

    assert_eq!(judge_run(&request, &outcome), Ok(()));
}

#[test]
fn an_async_done_failure_with_the_wrong_type_is_a_mismatch() {
    let request = negative_async_request(Some(Negative {
        phase: NegativePhase::Runtime,
        error_type: NegativeType::TypeError,
    }));
    let outcome = async_done_outcome(
        DoneEventKind::Error,
        Some("Test262Error: a different class"),
    );

    assert!(matches!(
        judge_run(&request, &outcome),
        Err(OracleError::ExpectationMismatch { .. })
    ));
}

#[test]
fn an_async_done_failure_demands_the_runtime_phase() {
    let request = negative_async_request(Some(Negative {
        phase: NegativePhase::Parse,
        error_type: NegativeType::Test262Error,
    }));
    let outcome = async_done_outcome(
        DoneEventKind::Error,
        Some("Test262Error: not a parse error"),
    );

    assert!(matches!(
        judge_run(&request, &outcome),
        Err(OracleError::ExpectationMismatch { .. })
    ));
}

#[test]
fn an_async_done_failure_still_fails_a_positive_request() {
    let request = negative_async_request(None);
    let outcome = async_done_outcome(DoneEventKind::Error, Some("Test262Error: unexpected"));

    assert_eq!(
        judge_run(&request, &outcome),
        Err(OracleError::Done(DoneFailure::Error(
            "Test262Error: unexpected".to_owned()
        )))
    );
}
#[test]
fn async_done_error_detail_carries_name_and_message() {
    let request = negative_async_request(None);
    let first = async_done_outcome(DoneEventKind::Error, Some("TypeError: bad length"));
    let second = async_done_outcome(DoneEventKind::Error, Some("ReferenceError: missing"));
    let first_detail = match judge_run(&request, &first) {
        Err(error) => failure_detail(&error),
        Ok(()) => panic!("first async error must fail"),
    };
    let second_detail = match judge_run(&request, &second) {
        Err(error) => failure_detail(&error),
        Ok(()) => panic!("second async error must fail"),
    };
    assert_ne!(first_detail, second_detail);
    assert!(
        first_detail.contains("TypeError: bad length"),
        "{first_detail}"
    );
    assert!(
        second_detail.contains("ReferenceError: missing"),
        "{second_detail}"
    );
}

#[test]
fn an_async_completion_cannot_satisfy_a_negative() {
    let request = negative_async_request(Some(Negative {
        phase: NegativePhase::Runtime,
        error_type: NegativeType::Test262Error,
    }));
    let outcome = async_done_outcome(DoneEventKind::Success, None);

    assert!(matches!(
        judge_run(&request, &outcome),
        Err(OracleError::ExpectationMismatch { .. })
    ));
}

#[test]
fn a_malformed_async_trace_stays_blocking_under_a_negative() {
    let request = negative_async_request(Some(Negative {
        phase: NegativePhase::Runtime,
        error_type: NegativeType::Test262Error,
    }));
    let duplicate = RunOutcome::Async(AsyncTrace {
        events: vec![
            DoneEvent {
                kind: DoneEventKind::Error,
                at: Duration::from_millis(1),
            },
            DoneEvent {
                kind: DoneEventKind::Success,
                at: Duration::from_millis(2),
            },
        ],
        failure_value: Some("Test262Error: first".to_owned()),
        exited_at: None,
        deadline: Duration::from_millis(100),
    });

    assert_eq!(
        judge_run(&request, &duplicate),
        Err(OracleError::Done(DoneFailure::Duplicate))
    );
}
#[test]
fn an_async_late_failure_dominates_a_negative_request() {
    let request = negative_async_request(Some(Negative {
        phase: NegativePhase::Runtime,
        error_type: NegativeType::Test262Error,
    }));
    let late = RunOutcome::Async(AsyncTrace {
        events: vec![DoneEvent {
            kind: DoneEventKind::Error,
            at: Duration::from_millis(101),
        }],
        failure_value: Some("Test262Error: too slow".to_owned()),
        exited_at: None,
        deadline: Duration::from_millis(100),
    });

    assert_eq!(
        judge_run(&request, &late),
        Err(OracleError::Done(DoneFailure::Late))
    );
}

#[test]
fn an_async_missing_failure_dominates_a_negative_request() {
    let request = negative_async_request(Some(Negative {
        phase: NegativePhase::Runtime,
        error_type: NegativeType::Test262Error,
    }));
    let missing = RunOutcome::Async(AsyncTrace {
        events: vec![],
        failure_value: None,
        exited_at: None,
        deadline: Duration::from_millis(100),
    });

    assert_eq!(
        judge_run(&request, &missing),
        Err(OracleError::Done(DoneFailure::Missing))
    );
}

#[test]
fn an_async_early_exit_dominates_a_negative_request() {
    let request = negative_async_request(Some(Negative {
        phase: NegativePhase::Runtime,
        error_type: NegativeType::Test262Error,
    }));
    let early = RunOutcome::Async(AsyncTrace {
        events: vec![],
        failure_value: None,
        exited_at: Some(Duration::from_millis(1)),
        deadline: Duration::from_millis(100),
    });

    assert_eq!(
        judge_run(&request, &early),
        Err(OracleError::Done(DoneFailure::EarlyExit))
    );
}

#[test]
fn an_async_done_failure_with_an_unknown_constructor_is_a_mismatch() {
    let request = negative_async_request(Some(Negative {
        phase: NegativePhase::Runtime,
        error_type: NegativeType::Test262Error,
    }));
    let outcome = async_done_outcome(DoneEventKind::Error, Some("CustomError: not a known type"));

    match judge_run(&request, &outcome) {
        Err(OracleError::ExpectationMismatch {
            expected, actual, ..
        }) => {
            assert_eq!(expected, "Runtime/Test262Error");
            assert_eq!(actual, "Runtime/CustomError: not a known type");
        }
        other => panic!("expected ExpectationMismatch, got {other:?}"),
    }
}

#[test]
fn the_internal_marker_captures_the_done_argument_for_negative_matching() {
    let trace = observed_done_trace(
        b"$DONE(Test262Error: expected failure)\n",
        &[],
        Duration::from_millis(1),
        Duration::from_millis(100),
    );
    assert_eq!(
        trace.failure_value.as_deref(),
        Some("Test262Error: expected failure")
    );
    let request = negative_async_request(Some(Negative {
        phase: NegativePhase::Runtime,
        error_type: NegativeType::Test262Error,
    }));

    assert_eq!(judge_run(&request, &RunOutcome::Async(trace)), Ok(()));
}

#[test]
fn the_canonical_failure_marker_captures_the_thrown_type() {
    let trace = observed_done_trace(
        b"Test262:AsyncTestFailure: TypeError: nope\n",
        &[],
        Duration::from_millis(1),
        Duration::from_millis(100),
    );
    assert_eq!(trace.failure_value.as_deref(), Some("TypeError: nope"));
    let request = negative_async_request(Some(Negative {
        phase: NegativePhase::Runtime,
        error_type: NegativeType::TypeError,
    }));

    assert_eq!(judge_run(&request, &RunOutcome::Async(trace)), Ok(()));
}

#[test]
fn interpreter_runner_judges_async_negative_done_fixture() {
    let harness = runner_scratch("async-negative-harness");
    let scratch = runner_scratch("async-negative-scratch");
    write_harness(&harness, "assert.js", ASSERT_JS);
    write_harness(&harness, "sta.js", STA_JS);
    write_harness(&harness, "doneprintHandle.js", DONEPRINT_JS);
    let source = wrap(
        "description: an async negative test fails through $DONE\n\
         flags: [async]\n\
         negative:\n  phase: runtime\n  type: TypeError",
        "$DONE(new TypeError('expected failure'));",
    );
    let parsed = parse_test(&source).unwrap();
    assert_eq!(
        parsed.frontmatter.negative,
        Some(Negative {
            phase: NegativePhase::Runtime,
            error_type: NegativeType::TypeError,
        })
    );
    let plan = plan_execution(&parsed.frontmatter, &harness).unwrap();
    let sources = load_harness_sources(&plan, &FileHarnessLoader).unwrap();
    let runner = backend_runner(ExecutionMode::Interpreter, &scratch).unwrap();
    for variant in &plan.variants {
        run_variant(&runner, &parsed, &plan, &sources, variant).unwrap();
    }
}

#[test]
fn interpreter_runner_fails_a_positive_async_done_error_fixture() {
    let harness = runner_scratch("async-positive-error-harness");
    let scratch = runner_scratch("async-positive-error-scratch");
    write_harness(&harness, "assert.js", ASSERT_JS);
    write_harness(&harness, "sta.js", STA_JS);
    write_harness(&harness, "doneprintHandle.js", DONEPRINT_JS);
    let source = wrap(
        "description: an async test fails through $DONE\nflags: [async]",
        "$DONE(new Test262Error('unexpected failure'));",
    );
    let parsed = parse_test(&source).unwrap();
    assert!(parsed.frontmatter.negative.is_none());
    let plan = plan_execution(&parsed.frontmatter, &harness).unwrap();
    let sources = load_harness_sources(&plan, &FileHarnessLoader).unwrap();
    let runner = backend_runner(ExecutionMode::Interpreter, &scratch).unwrap();
    for variant in &plan.variants {
        assert!(matches!(
            run_variant(&runner, &parsed, &plan, &sources, variant),
            Err(OracleError::Done(DoneFailure::Error(_)))
        ));
    }
}

#[test]
fn guest_throw_is_classified_not_blocked() {
    let harness = runner_scratch("guest-harness");
    let scratch = runner_scratch("guest-scratch");
    write_harness(&harness, "assert.js", ASSERT_JS);
    write_harness(&harness, "sta.js", STA_JS);
    let source = wrap(
        "description: a guest throw is classified by constructor name",
        "throw new Test262Error('unmatched');",
    );
    let parsed = parse_test(&source).unwrap();
    let plan = plan_execution(&parsed.frontmatter, &harness).unwrap();
    let sources = load_harness_sources(&plan, &FileHarnessLoader).unwrap();
    let runner = backend_runner(ExecutionMode::Interpreter, &scratch).unwrap();
    for variant in &plan.variants {
        let result = run_variant(&runner, &parsed, &plan, &sources, variant);
        // The runtime boundary now resolves the thrown value's
        // constructor name (Test262Error) so the oracle classifies it
        // as Runtime/Test262Error. Since the test expects success,
        // this is an ExpectationMismatch, not a BlockedRun.
        assert!(
            matches!(&result,
                Err(OracleError::ExpectationMismatch { expected, actual, .. })
                    if expected == "success" && actual == "Runtime/Test262Error"
            ),
            "a guest throw with a known constructor must be classified, not blocked: {result:?}"
        );
    }
}

#[test]
fn a_failed_run_reads_as_what_it_expected_and_what_the_throw_said() {
    let mismatch = |message: &str| OracleError::ExpectationMismatch {
        expected: "success".to_owned(),
        actual: "Runtime/Test262Error".to_owned(),
        message: message.to_owned(),
    };
    assert_eq!(
        failure_detail(&mismatch("Expected SameValue(«1», «2»)")),
        "expected success, got Runtime/Test262Error: Expected SameValue(«1», «2»)"
    );
    assert_eq!(
        failure_detail(&mismatch("")),
        "expected success, got Runtime/Test262Error"
    );
    let blocked = OracleError::BlockedRun {
        detail: "no verdict".to_owned(),
    };
    assert!(failure_detail(&blocked).contains("no verdict"));
}

#[test]
fn a_thrown_message_never_changes_a_verdict() {
    let request = negative_async_request(Some(Negative {
        phase: NegativePhase::Runtime,
        error_type: NegativeType::TypeError,
    }));
    for message in ["", "anything at all"] {
        let outcome = RunOutcome::Completed {
            thrown: Some(ThrownError {
                phase: NegativePhase::Runtime,
                error_type: NegativeType::TypeError,
                message: message.to_owned(),
            }),
        };
        assert!(judge_run(&request, &outcome).is_ok());
    }
}

#[test]
fn fuel_exhaustion_blocks_the_run() {
    let harness = runner_scratch("fuel-harness");
    let scratch = runner_scratch("fuel-scratch");
    write_harness(&harness, "assert.js", ASSERT_JS);
    write_harness(&harness, "sta.js", STA_JS);
    let source = wrap(
        "description: an endless loop never completes",
        "for (;;) {}",
    );
    let parsed = parse_test(&source).unwrap();
    let plan = plan_execution(&parsed.frontmatter, &harness).unwrap();
    let sources = load_harness_sources(&plan, &FileHarnessLoader).unwrap();
    let runner = backend_runner(ExecutionMode::Interpreter, &scratch).unwrap();
    for variant in &plan.variants {
        let script = compose_script(&parsed, &plan, variant, &sources).unwrap();
        let request = RunRequest {
            mode: ExecutionMode::Interpreter,
            variant: variant.clone(),
            script,
            negative: plan.negative.clone(),
            async_done: plan.async_done,
            can_block: plan.can_block,
            deadline: Duration::from_millis(1),
        };
        let outcome = runner.run(&request);
        assert!(matches!(
            judge_run(&request, &outcome),
            Err(OracleError::TimedOut { .. })
        ));
    }
}

#[test]
fn all_backends_resolve_successfully() {
    let scratch = runner_scratch("all-backends");
    for mode in ExecutionMode::ALL {
        let runner = backend_runner(mode, &scratch)
            .unwrap_or_else(|reason| panic!("backend_runner({mode:?}) should succeed: {reason}"));
        // The runner is the same type for all modes; it dispatches
        // internally on the request's mode field.
        let _ = runner.run(&RunRequest {
            mode,
            variant: ExecutionVariant {
                kind: SourceKind::ScriptNonStrict,
            },
            script: ComposedScript {
                bytes: b"// empty\n".to_vec(),
                test_offset: 0,
                kind: SourceKind::ScriptNonStrict,
                untouched: false,
            },
            negative: None,
            async_done: false,
            can_block: true,
            deadline: Duration::from_millis(100),
        });
    }
}

#[test]
fn trivially_passing_fixture_passes_in_all_modes() {
    let harness = runner_scratch("pass-harness");
    let scratch = runner_scratch("pass-scratch");
    write_harness(&harness, "assert.js", ASSERT_JS);
    write_harness(&harness, "sta.js", STA_JS);
    let source = wrap(
        "description: a trivially passing test",
        "assert.sameValue(1, 1);",
    );
    let parsed = parse_test(&source).unwrap();
    let plan = plan_execution(&parsed.frontmatter, &harness).unwrap();
    let sources = load_harness_sources(&plan, &FileHarnessLoader).unwrap();
    for mode in ExecutionMode::ALL {
        let runner = backend_runner(mode, &scratch).unwrap();
        let report = evaluate_in_mode(
            &runner,
            mode,
            &parsed,
            &plan,
            &sources,
            Duration::from_secs(5),
        );
        assert!(
            report.is_ok(),
            "trivially passing fixture should PASS in {mode:?}: {report:?}"
        );
    }
}

#[test]
fn endless_loop_times_out_in_all_modes() {
    let harness = runner_scratch("timeout-harness");
    let scratch = runner_scratch("timeout-scratch");
    write_harness(&harness, "assert.js", ASSERT_JS);
    write_harness(&harness, "sta.js", STA_JS);
    let source = wrap(
        "description: an endless loop never completes",
        "for (;;) {}",
    );
    let parsed = parse_test(&source).unwrap();
    let plan = plan_execution(&parsed.frontmatter, &harness).unwrap();
    let sources = load_harness_sources(&plan, &FileHarnessLoader).unwrap();
    for mode in ExecutionMode::ALL {
        let runner = backend_runner(mode, &scratch).unwrap();
        let result = evaluate_in_mode(
            &runner,
            mode,
            &parsed,
            &plan,
            &sources,
            Duration::from_millis(1),
        );
        assert!(
            matches!(
                &result,
                Err(OracleError::ModeFailure(failure)) if failure.cause == FailureCause::Timeout
            ),
            "endless loop should time out in {mode:?}: {result:?}"
        );
    }
}

#[test]
fn failing_assertion_yields_blocking_fail() {
    let harness = runner_scratch("fail-harness");
    let scratch = runner_scratch("fail-scratch");
    write_harness(&harness, "assert.js", ASSERT_JS);
    write_harness(&harness, "sta.js", STA_JS);
    let source = wrap(
        "description: a failing assertion",
        "assert.sameValue(1, 2);",
    );
    let parsed = parse_test(&source).unwrap();
    let plan = plan_execution(&parsed.frontmatter, &harness).unwrap();
    let sources = load_harness_sources(&plan, &FileHarnessLoader).unwrap();
    let runner = backend_runner(ExecutionMode::Interpreter, &scratch).unwrap();
    let result = evaluate_in_mode(
        &runner,
        ExecutionMode::Interpreter,
        &parsed,
        &plan,
        &sources,
        Duration::from_secs(5),
    );
    // assert.sameValue(1, 2) throws a Test262Error via the harness.
    // The runtime boundary now resolves the constructor name, so the
    // oracle classifies it as Runtime/Test262Error. Since the test
    // expects success, this is an ExpectationMismatch wrapped in
    // ModeFailure by evaluate_in_mode.
    assert!(
        matches!(&result,
            Err(OracleError::ModeFailure(failure))
                if failure.detail.contains("Runtime/Test262Error")
        ),
        "failing assertion should yield ModeFailure with Runtime/Test262Error: {result:?}"
    );
}

#[test]
fn timeout_and_fuel_keywords_in_assertions_and_done_stay_assertion_failures() {
    let sync_request = RunRequest {
        mode: ExecutionMode::Interpreter,
        variant: ExecutionVariant {
            kind: SourceKind::ScriptNonStrict,
        },
        script: ComposedScript {
            bytes: b"// sync".to_vec(),
            test_offset: 0,
            kind: SourceKind::ScriptNonStrict,
            untouched: true,
        },
        negative: None,
        async_done: false,
        can_block: true,
        deadline: Duration::from_millis(500),
    };
    let async_request = RunRequest {
        async_done: true,
        ..sync_request.clone()
    };
    for keyword in ["timeout", "Timeout", "FuelExhausted", "fuel exhausted"] {
        let thrown_outcome = RunOutcome::Completed {
            thrown: Some(ThrownError {
                phase: NegativePhase::Runtime,
                error_type: NegativeType::Test262Error,
                message: keyword.to_owned(),
            }),
        };
        let sync_err = judge_run(&sync_request, &thrown_outcome).unwrap_err();
        assert_eq!(
            failure_cause(&sync_err),
            FailureCause::Assertion,
            "{keyword}"
        );

        let done_outcome = RunOutcome::Async(AsyncTrace {
            events: vec![DoneEvent {
                kind: DoneEventKind::Error,
                at: Duration::from_millis(10),
            }],
            failure_value: Some(format!("Error: {keyword}")),
            exited_at: Some(Duration::from_millis(10)),
            deadline: Duration::from_millis(500),
        });
        let async_err = judge_run(&async_request, &done_outcome).unwrap_err();
        assert_eq!(
            failure_cause(&async_err),
            FailureCause::Assertion,
            "{keyword}"
        );
    }

    let late_outcome = RunOutcome::Async(AsyncTrace {
        events: vec![DoneEvent {
            kind: DoneEventKind::Success,
            at: Duration::from_millis(501),
        }],
        failure_value: None,
        exited_at: Some(Duration::from_millis(501)),
        deadline: Duration::from_millis(500),
    });
    let late_err = judge_run(&async_request, &late_outcome).unwrap_err();
    assert_eq!(failure_cause(&late_err), FailureCause::Timeout);
}
