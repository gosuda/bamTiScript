use super::*;
use std::fs;
use std::path::Path;
use std::sync::atomic::{AtomicU64, Ordering};

use super::super::test262_harness::{FileHarnessLoader, load_harness_sources};

pub(super) static SCRATCH_COUNTER: AtomicU64 = AtomicU64::new(0);

/// A unique per-test scratch directory for harness files and materialized
/// composed scripts.
pub(super) fn runner_scratch(tag: &str) -> PathBuf {
    let unique = SCRATCH_COUNTER.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "bamts-test262-{tag}-{}-{unique}",
        std::process::id()
    ));
    fs::create_dir_all(&dir).expect("create runner scratch dir");
    dir
}

pub(super) fn write_harness(root: &Path, name: &str, contents: &str) {
    fs::write(root.join(name), contents).expect("write harness include");
}

/// Minimal clean-room stand-ins for the canonical Test262 harness files:
/// enough of `assert`, `$ERROR`, `Test262Error`, and `$DONE` for these
/// fixtures, with none of the upstream bodies.
pub(super) const ASSERT_JS: &str = "var assert;\n\
(function () {\n\
  assert = {\n\
sameValue: function (actual, expected, message) {\n\
  if (actual !== expected) {\n\
    $ERROR(message);\n\
  }\n\
},\n\
  };\n\
})();\n";

pub(super) const STA_JS: &str = "function Test262Error(message) {\n\
  this.message = message;\n\
}\n\
function $ERROR(message) {\n\
  throw new Test262Error(message);\n\
}\n";

pub(super) const DONEPRINT_JS: &str = "function $DONE(failure) {\n\
  if (failure) {\n\
console.log('$DONE(' + String(failure) + ')');\n\
  } else {\n\
console.log('$DONE()');\n\
  }\n\
}\n";

/// The production interpreter flow for one variant: compose, request,
/// run in-process, and judge. Returns the judge verdict.
pub(super) fn run_variant(
    runner: &InterpreterRunner,
    parsed: &ParsedTest,
    plan: &ExecutionPlan,
    sources: &[HarnessSource],
    variant: &ExecutionVariant,
) -> Result<(), OracleError> {
    run_variant_in(
        ExecutionMode::Interpreter,
        runner,
        parsed,
        plan,
        sources,
        variant,
    )
}

pub(super) fn run_variant_in(
    mode: ExecutionMode,
    runner: &InterpreterRunner,
    parsed: &ParsedTest,
    plan: &ExecutionPlan,
    sources: &[HarnessSource],
    variant: &ExecutionVariant,
) -> Result<(), OracleError> {
    // These real-engine fixtures check completion/error classification,
    // not host scheduling latency. Deadline policy is tested below with
    // explicit timestamps; retain a finite budget under parallel CI load.
    const SEMANTIC_FIXTURE_DEADLINE: Duration = Duration::from_secs(10);
    let script = compose_script(parsed, plan, variant, sources)?;
    let request = RunRequest {
        mode,
        variant: variant.clone(),
        script,
        negative: plan.negative.clone(),
        async_done: plan.async_done,
        can_block: plan.can_block,
        deadline: SEMANTIC_FIXTURE_DEADLINE,
    };
    let outcome = runner.run(&request);
    judge_run(&request, &outcome)
}

pub(super) fn wrap(yaml: &str, body: &str) -> String {
    format!("{FRONTMATTER_OPEN}\n{yaml}\n{FRONTMATTER_CLOSE}\n{body}")
}

/// Runs `body` as a module test named `case.js` beside `value_FIXTURE.js`.
pub(super) fn run_module_beside_fixture(name: &str, body: &str) -> (RunOutcome, usize) {
    let root = std::env::temp_dir().join(format!("bamts-test262-{}-{name}", std::process::id()));
    let _ = fs::remove_dir_all(&root);
    let tests = root.join("tests");
    let scratch = root.join("scratch");
    fs::create_dir_all(&tests).expect("tests directory");
    fs::write(tests.join("value_FIXTURE.js"), "export const value = 42;\n").expect("fixture");
    fs::write(tests.join("unrelated.js"), "throw 1;\n").expect("sibling");

    let runner = InterpreterRunner::new(&scratch).for_test_file(tests.join("case.js"));
    let request = RunRequest {
        mode: ExecutionMode::Interpreter,
        variant: ExecutionVariant {
            kind: SourceKind::Module,
        },
        script: ComposedScript {
            bytes: body.as_bytes().to_vec(),
            test_offset: 0,
            kind: SourceKind::Module,
            untouched: true,
        },
        negative: None,
        async_done: false,
        can_block: true,
        deadline: Duration::from_secs(10),
    };
    let outcome = runner.run(&request);
    let left = fs::read_dir(&scratch).map_or(0, |entries| entries.count());
    fs::remove_dir_all(root).expect("remove scratch");
    (outcome, left)
}

/// Runs every variant of `source` against the small fixture harness.
fn run_fixture(label: &str, source: &str) -> Result<(), OracleError> {
    run_fixture_in(ExecutionMode::Interpreter, label, source)
}

fn run_fixture_in(mode: ExecutionMode, label: &str, source: &str) -> Result<(), OracleError> {
    let harness = runner_scratch(&format!("{label}-harness"));
    let scratch = runner_scratch(&format!("{label}-scratch"));
    write_harness(&harness, "assert.js", ASSERT_JS);
    write_harness(&harness, "sta.js", STA_JS);
    write_harness(&harness, "doneprintHandle.js", DONEPRINT_JS);
    let parsed = parse_test(source).unwrap();
    let plan = plan_execution(&parsed.frontmatter, &harness).unwrap();
    let sources = load_harness_sources(&plan, &FileHarnessLoader).unwrap();
    let runner = backend_runner(mode, &scratch).unwrap();
    for variant in &plan.variants {
        run_variant_in(mode, &runner, &parsed, &plan, &sources, variant)?;
    }
    Ok(())
}

mod part1;
mod part2;
mod part3;

#[test]
fn dynamic_missing_import_rejects_at_run() {
    let harness = runner_scratch("dyn-missing-harness");
    let scratch = runner_scratch("dyn-missing-scratch");
    write_harness(
        &harness,
        "assert.js",
        "var assert;\n(function () {\n  assert = {\n    sameValue: function (actual, expected, message) {\n      if (actual !== expected) {\n        $ERROR(message);\n      }\n    },\n    notSameValue: function (actual, unexpected, message) {\n      if (actual === unexpected) {\n        $ERROR(message);\n      }\n    },\n  };\n})();\n",
    );
    write_harness(&harness, "sta.js", STA_JS);
    write_harness(&harness, "doneprintHandle.js", DONEPRINT_JS);
    let source = wrap(
        "description: missing dynamic import rejects at run\nfeatures: [dynamic-import]\nflags: [generated, async]",
        "let f = () => {\n  import('./THIS_FILE_DOES_NOT_EXIST.js').catch(error => {\n    assert.notSameValue(typeof error, 'undefined');\n  }).then($DONE, $DONE);\n};\n\nf();\n",
    );
    let parsed = parse_test(&source).expect("the missing-import case parses");
    let plan = plan_execution(&parsed.frontmatter, &harness).expect("the plan builds");
    let sources = load_harness_sources(&plan, &FileHarnessLoader).expect("the harness loads");
    let runner = backend_runner(ExecutionMode::Interpreter, &scratch).expect("the runner builds");
    let report = evaluate_in_mode(
        &runner,
        ExecutionMode::Interpreter,
        &parsed,
        &plan,
        &sources,
        Duration::from_secs(10),
    );
    assert!(
        report.is_ok(),
        "test/language/expressions/dynamic-import/catch/nested-arrow-import-catch-file-does-not-exist.js runs and passes: {report:?}"
    );
}

#[test]
fn valid_dynamic_import_syntax_passes() {
    let harness = runner_scratch("dyn-valid-harness");
    let scratch = runner_scratch("dyn-valid-scratch");
    write_harness(&harness, "assert.js", ASSERT_JS);
    write_harness(&harness, "sta.js", STA_JS);
    let source = wrap(
        "description: dynamic import is valid script code\nfeatures: [dynamic-import]\nflags: [generated]",
        "var smoosh; function smoosh() {}\n\n\nlet f = () => {\n  import('./empty_FIXTURE.js');\n};\n",
    );
    let parsed = parse_test(&source).expect("the valid case parses");
    let plan = plan_execution(&parsed.frontmatter, &harness).expect("the plan builds");
    let sources = load_harness_sources(&plan, &FileHarnessLoader).expect("the harness loads");
    let runner = backend_runner(ExecutionMode::Interpreter, &scratch).expect("the runner builds");
    let report = evaluate_in_mode(
        &runner,
        ExecutionMode::Interpreter,
        &parsed,
        &plan,
        &sources,
        Duration::from_secs(10),
    );
    assert!(
        report.is_ok(),
        "test/language/expressions/dynamic-import/syntax/valid/nested-arrow-script-code-valid.js passes: {report:?}"
    );
}

#[test]
fn static_parse_error_still_reports_parse_phase() {
    let harness = runner_scratch("dyn-static-parse-harness");
    let scratch = runner_scratch("dyn-static-parse-scratch");
    write_harness(&harness, "assert.js", ASSERT_JS);
    write_harness(&harness, "sta.js", STA_JS);
    let source = wrap(
        "description: static import-call assignment is a parse error\nfeatures: [dynamic-import]\nnegative:\n  phase: parse\n  type: SyntaxError",
        "$DONOTEVALUATE();\n\nimport('')++\n",
    );
    let parsed = parse_test(&source).expect("the negative case parses its frontmatter");
    let plan = plan_execution(&parsed.frontmatter, &harness).expect("the plan builds");
    let sources = load_harness_sources(&plan, &FileHarnessLoader).expect("the harness loads");
    let runner = backend_runner(ExecutionMode::Interpreter, &scratch).expect("the runner builds");
    let report = evaluate_in_mode(
        &runner,
        ExecutionMode::Interpreter,
        &parsed,
        &plan,
        &sources,
        Duration::from_secs(10),
    );
    assert!(
        report.is_ok(),
        "test/language/expressions/dynamic-import/syntax/invalid/invalid-assignmenttargettype-syntax-error-1-update-expression.js still reports parse: {report:?}"
    );
}

#[test]
fn dynamic_target_link_error_rejects_with_syntax_error() {
    let root = std::env::temp_dir().join(format!("bamts-test262-dyn-link-{}", std::process::id()));
    let _ = fs::remove_dir_all(&root);
    let tests = root.join("tests");
    let scratch = root.join("scratch");
    fs::create_dir_all(&tests).expect("tests directory");
    let fixture_header = "// Copyright (C) 2016 the V8 project authors. All rights reserved.\n\
         // This code is governed by the BSD license found in the LICENSE file.\n\n";
    fs::write(
        tests.join("instn-iee-err-ambiguous-export_FIXTURE.js"),
        format!("{fixture_header}export {{ x }} from './instn-iee-err-ambiguous_FIXTURE.js';\n"),
    )
    .expect("export fixture");
    fs::write(
        tests.join("instn-iee-err-ambiguous_FIXTURE.js"),
        format!(
            "{fixture_header}export * from './instn-iee-err-ambiguous-1_FIXTURE.js';\nexport * from './instn-iee-err-ambiguous-2_FIXTURE.js';\n"
        ),
    )
    .expect("star fixture");
    fs::write(
        tests.join("instn-iee-err-ambiguous-1_FIXTURE.js"),
        format!("{fixture_header}export var x;\n"),
    )
    .expect("star source one");
    fs::write(
        tests.join("instn-iee-err-ambiguous-2_FIXTURE.js"),
        format!("{fixture_header}export var x;\n"),
    )
    .expect("star source two");
    let harness = runner_scratch("dyn-link-harness");
    write_harness(&harness, "assert.js", ASSERT_JS);
    write_harness(&harness, "sta.js", STA_JS);
    write_harness(&harness, "doneprintHandle.js", DONEPRINT_JS);
    let source = wrap(
        "description: dynamic import of an ambiguously exporting module rejects\nfeatures: [dynamic-import]\nflags: [generated, async]",
        "async function f() {\n  await import('./instn-iee-err-ambiguous-export_FIXTURE.js').catch(error => {\n    assert.sameValue(error.name, 'SyntaxError');\n  }).then($DONE, $DONE);\n}\n\nf();\n",
    );
    let parsed = parse_test(&source).expect("the rejection case parses");
    let plan = plan_execution(&parsed.frontmatter, &harness).expect("the plan builds");
    let sources = load_harness_sources(&plan, &FileHarnessLoader).expect("the harness loads");
    let runner = InterpreterRunner::new(&scratch).for_test_file(tests.join("case.js"));
    let report = evaluate_in_mode(
        &runner,
        ExecutionMode::Interpreter,
        &parsed,
        &plan,
        &sources,
        Duration::from_secs(10),
    );
    fs::remove_dir_all(&root).expect("remove scratch");
    assert!(
        report.is_ok(),
        "test/language/expressions/dynamic-import/catch/nested-async-function-await-instn-iee-err-ambiguous-import.js passes on SyntaxError rejection: {report:?}"
    );
}

#[test]
fn a_composed_module_finds_the_fixtures_beside_its_test() {
    let (outcome, left) = run_module_beside_fixture(
        "fixture",
        "import { value } from './value_FIXTURE.js';\nif (value !== 42) { throw new Error('wrong'); }\n",
    );
    assert!(
        matches!(outcome, RunOutcome::Completed { thrown: None }),
        "{outcome:?}"
    );
    assert_eq!(left, 0, "a run leaves nothing behind");
}

#[test]
fn a_composed_module_can_import_itself_by_its_test_name() {
    let (outcome, _) = run_module_beside_fixture(
        "self",
        "import * as self from './case.js';\nexport const mine = 1;\nif (self.mine !== 1) { throw new Error('wrong'); }\n",
    );
    assert!(
        matches!(outcome, RunOutcome::Completed { thrown: None }),
        "{outcome:?}"
    );
}

fn harness_root() -> PathBuf {
    PathBuf::from("/pinned/harness")
}

fn harness_sources() -> Vec<HarnessSource> {
    vec![
        HarnessSource {
            name: HARNESS_ASSERT.to_owned(),
            bytes: b"/*assert*/\n".to_vec(),
        },
        HarnessSource {
            name: HARNESS_STA.to_owned(),
            bytes: b"/*sta*/\n".to_vec(),
        },
        HarnessSource {
            name: HARNESS_DONE.to_owned(),
            bytes: b"/*done*/\n".to_vec(),
        },
        HarnessSource {
            name: "propertyHelper.js".to_owned(),
            bytes: b"/*helper*/\n".to_vec(),
        },
    ]
}

struct PassRunner;

impl Test262Runner for PassRunner {
    fn run(&self, request: &RunRequest) -> RunOutcome {
        if request.async_done {
            RunOutcome::Async(AsyncTrace {
                events: vec![DoneEvent {
                    kind: DoneEventKind::Success,
                    at: Duration::from_millis(1),
                }],
                failure_value: None,
                exited_at: None,
                deadline: request.deadline,
            })
        } else if let Some(negative) = &request.negative {
            RunOutcome::Completed {
                thrown: Some(ThrownError {
                    phase: negative.phase,
                    error_type: negative.error_type,
                    message: String::new(),
                }),
            }
        } else {
            RunOutcome::Completed { thrown: None }
        }
    }
}

struct FailJitRunner;

impl Test262Runner for FailJitRunner {
    fn run(&self, request: &RunRequest) -> RunOutcome {
        if request.mode == ExecutionMode::Jit {
            RunOutcome::Completed {
                thrown: Some(ThrownError {
                    phase: NegativePhase::Runtime,
                    error_type: NegativeType::TypeError,
                    message: String::new(),
                }),
            }
        } else {
            PassRunner.run(request)
        }
    }
}

#[test]
fn frontmatter_is_strict_and_bounded() {
    let block = wrap(
        "description: block yaml\nflags: [noStrict]\ninfo: |\n  line one\n  line two",
        "void 0;",
    );
    let parsed = parse_test(&block).expect("block yaml");
    assert_eq!(
        parsed.frontmatter.description.as_deref(),
        Some("block yaml")
    );
    assert_eq!(
        parsed.frontmatter.info.as_deref().map(str::trim),
        Some("line one\nline two")
    );
    assert!(parsed.frontmatter.has(Flag::NoStrict));

    let flow = wrap(
        "{description: flow, flags: [onlyStrict, async], includes: [propertyHelper.js]}",
        "$DONE();",
    );
    let parsed = parse_test(&flow).expect("flow yaml");
    assert_eq!(parsed.frontmatter.description.as_deref(), Some("flow"));
    assert!(parsed.frontmatter.has(Flag::OnlyStrict));
    assert!(parsed.frontmatter.has(Flag::Async));
    assert_eq!(parsed.frontmatter.includes, ["propertyHelper.js"]);

    let quoted = wrap("description: \"quoted scalar\"\nauthor: 'nobody'", "");
    let parsed = parse_test(&quoted).expect("quoted scalars");
    assert_eq!(
        parsed.frontmatter.description.as_deref(),
        Some("quoted scalar")
    );
    assert_eq!(parsed.frontmatter.author.as_deref(), Some("nobody"));

    let duplicate = wrap("description: one\ndescription: two", "");
    match parse_test(&duplicate) {
        Err(OracleError::Yaml(_)) => {}
        other => panic!("duplicate keys must fail, got {other:?}"),
    }

    let unknown = wrap("description: x\nmystery: true", "");
    match parse_test(&unknown) {
        Err(OracleError::Yaml(_)) => {}
        other => panic!("unknown fields must fail, got {other:?}"),
    }

    assert!(matches!(
        extract_frontmatter("no delimiter here"),
        Err(OracleError::MissingDelimiter)
    ));
    assert!(matches!(
        extract_frontmatter("/*---\nbad: true\n"),
        Err(OracleError::UnterminatedFrontmatter)
    ));

    let huge = "x".repeat(MAX_FRONTMATTER_BYTES + 1);
    match extract_frontmatter(&format!("/*---\n{huge}\n---*/\n")) {
        Err(OracleError::OversizeFrontmatter { bytes }) => {
            assert!(bytes > MAX_FRONTMATTER_BYTES);
        }
        other => panic!("oversize must fail, got {other:?}"),
    }
}

#[test]
fn includes_are_confined_and_ordered() {
    let source = wrap(
        "description: includes\nincludes: [propertyHelper.js]",
        "void 0;",
    );
    let parsed = parse_test(&source).unwrap();
    let plan = plan_execution(&parsed.frontmatter, &harness_root()).unwrap();
    let HarnessPlan::Canonical { files, async_done } = plan.harness else {
        panic!("canonical harness required");
    };
    assert!(!async_done);
    let names: Vec<&str> = files.iter().map(|file| file.requested.as_str()).collect();
    assert_eq!(names, ["assert.js", "sta.js", "propertyHelper.js"]);
    for file in &files {
        assert!(file.confined.starts_with(harness_root()));
    }

    let traversal = wrap("description: traversal\nincludes: [../secret.js]", "");
    let parsed = parse_test(&traversal).unwrap();
    assert!(matches!(
        plan_execution(&parsed.frontmatter, &harness_root()),
        Err(OracleError::IncludeNotConfined { .. })
    ));

    let absolute = wrap("description: abs\nincludes: [/etc/passwd]", "");
    let parsed = parse_test(&absolute).unwrap();
    assert!(matches!(
        plan_execution(&parsed.frontmatter, &harness_root()),
        Err(OracleError::IncludeNotConfined { .. })
    ));

    assert!(matches!(
        confine_include(Path::new("/pinned/harness"), "..\\escape.js"),
        Err(OracleError::IncludeNotConfined { .. })
    ));
}

#[test]
fn early_negative_phase_and_type_are_exact() {
    for (phase, ty, yaml_phase, yaml_type) in [
        (
            NegativePhase::Parse,
            NegativeType::SyntaxError,
            "parse",
            "SyntaxError",
        ),
        (
            NegativePhase::Resolution,
            NegativeType::ReferenceError,
            "resolution",
            "ReferenceError",
        ),
        (
            NegativePhase::Runtime,
            NegativeType::TypeError,
            "runtime",
            "TypeError",
        ),
    ] {
        let flags = if phase == NegativePhase::Resolution {
            "flags: [module]\n"
        } else {
            "flags: [raw]\n"
        };
        let source = wrap(
            &format!(
                "description: negative\n{flags}negative:\n  phase: {yaml_phase}\n  type: {yaml_type}"
            ),
            "throw 1;",
        );
        let parsed = parse_test(&source).unwrap();
        let negative = parsed.frontmatter.negative.clone().expect("negative");
        assert_eq!(negative.phase, phase);
        assert_eq!(negative.error_type, ty);
        let plan = plan_execution(&parsed.frontmatter, &harness_root()).unwrap();
        let variant = &plan.variants[0];
        let script =
            compose_script(&parsed, &plan, variant, &harness_sources()).expect("compose negative");
        if phase.is_early() {
            // No harness, though a module case keeps what makes it a module.
            assert_eq!(script.untouched, variant.kind == SourceKind::Raw);
            assert!(script.bytes.starts_with(&parsed.source_bytes));
            assert_eq!(script.test_offset, 0);
        }
        let request = RunRequest {
            mode: ExecutionMode::Interpreter,
            variant: variant.clone(),
            script,
            negative: plan.negative.clone(),
            async_done: plan.async_done,
            can_block: plan.can_block,
            deadline: DEFAULT_ASYNC_DEADLINE,
        };
        let outcome = PassRunner.run(&request);
        judge_run(&request, &outcome).expect("exact negative match");
    }
}

#[test]
fn runtime_harness_preserves_observables() {
    let source = wrap(
        "description: runtime\nincludes: [propertyHelper.js]",
        "observable();",
    );
    let parsed = parse_test(&source).unwrap();
    let plan = plan_execution(&parsed.frontmatter, &harness_root()).unwrap();
    let variant = plan
        .variants
        .iter()
        .find(|variant| variant.kind == SourceKind::ScriptNonStrict)
        .expect("non-strict variant");
    let script =
        compose_script(&parsed, &plan, variant, &harness_sources()).expect("compose runtime");
    assert!(!script.untouched);
    let prefix = std::str::from_utf8(&script.bytes[..script.test_offset]).unwrap();
    assert!(prefix.contains("/*assert*/"));
    assert!(prefix.contains("/*sta*/"));
    assert!(prefix.contains("/*helper*/"));
    assert_eq!(
        &script.bytes[script.test_offset..],
        parsed.source_bytes.as_slice()
    );
    assert!(
        std::str::from_utf8(&script.bytes)
            .unwrap()
            .contains("observable();")
    );

    let strict = plan
        .variants
        .iter()
        .find(|variant| variant.kind == SourceKind::ScriptStrict)
        .expect("strict variant");
    let strict_script =
        compose_script(&parsed, &plan, strict, &harness_sources()).expect("compose strict");
    let before_test = &strict_script.bytes[..strict_script.test_offset];
    assert!(before_test.starts_with(STRICT_PREFIX.as_bytes()));
    assert_eq!(
        &strict_script.bytes[strict_script.test_offset..],
        parsed.source_bytes.as_slice()
    );
}

#[test]
fn done_protocol_is_exact() {
    let deadline = Duration::from_millis(10);
    let success = AsyncTrace {
        events: vec![DoneEvent {
            kind: DoneEventKind::Success,
            at: Duration::from_millis(1),
        }],
        failure_value: None,
        exited_at: None,
        deadline,
    };
    assert!(judge_done(&success).is_ok());

    let error = AsyncTrace {
        events: vec![DoneEvent {
            kind: DoneEventKind::Error,
            at: Duration::from_millis(1),
        }],
        failure_value: None,
        exited_at: None,
        deadline,
    };
    assert_eq!(judge_done(&error), Err(DoneFailure::Error(String::new())));

    let duplicate = AsyncTrace {
        events: vec![
            DoneEvent {
                kind: DoneEventKind::Success,
                at: Duration::from_millis(1),
            },
            DoneEvent {
                kind: DoneEventKind::Success,
                at: Duration::from_millis(2),
            },
        ],
        failure_value: None,
        exited_at: None,
        deadline,
    };
    assert_eq!(judge_done(&duplicate), Err(DoneFailure::Duplicate));

    let missing = AsyncTrace {
        events: vec![],
        failure_value: None,
        exited_at: None,
        deadline,
    };
    assert_eq!(judge_done(&missing), Err(DoneFailure::Missing));

    let late = AsyncTrace {
        events: vec![DoneEvent {
            kind: DoneEventKind::Success,
            at: Duration::from_millis(11),
        }],
        failure_value: None,
        exited_at: None,
        deadline,
    };
    assert_eq!(judge_done(&late), Err(DoneFailure::Late));

    let early = AsyncTrace {
        events: vec![],
        failure_value: None,
        exited_at: Some(Duration::from_millis(1)),
        deadline,
    };
    assert_eq!(judge_done(&early), Err(DoneFailure::EarlyExit));
}

#[test]
fn production_done_deadline_boundary_remains_exact() {
    assert_eq!(DEFAULT_ASYNC_DEADLINE, Duration::from_millis(500));
    for (kind, at_boundary) in [
        (DoneEventKind::Success, Ok(())),
        (DoneEventKind::Error, Err(DoneFailure::Error(String::new()))),
    ] {
        let mut trace = AsyncTrace {
            events: vec![DoneEvent {
                kind,
                at: DEFAULT_ASYNC_DEADLINE,
            }],
            failure_value: None,
            exited_at: None,
            deadline: DEFAULT_ASYNC_DEADLINE,
        };
        assert_eq!(judge_done(&trace), at_boundary);
        trace.events[0].at += Duration::from_nanos(1);
        assert_eq!(judge_done(&trace), Err(DoneFailure::Late));
    }
}

#[test]
fn flags_select_exact_plan() {
    let root = harness_root();
    let default = parse_test(&wrap("description: default", "")).unwrap();
    let plan = plan_execution(&default.frontmatter, &root).unwrap();
    assert_eq!(
        plan.variants
            .iter()
            .map(|variant| variant.kind)
            .collect::<Vec<_>>(),
        [SourceKind::ScriptNonStrict, SourceKind::ScriptStrict]
    );

    let only = parse_test(&wrap("description: s\nflags: [onlyStrict]", "")).unwrap();
    let plan = plan_execution(&only.frontmatter, &root).unwrap();
    assert_eq!(plan.variants[0].kind, SourceKind::ScriptStrict);

    let no = parse_test(&wrap("description: n\nflags: [noStrict]", "")).unwrap();
    let plan = plan_execution(&no.frontmatter, &root).unwrap();
    assert_eq!(plan.variants[0].kind, SourceKind::ScriptNonStrict);

    let module = parse_test(&wrap("description: m\nflags: [module]", "")).unwrap();
    let plan = plan_execution(&module.frontmatter, &root).unwrap();
    assert_eq!(plan.variants[0].kind, SourceKind::Module);
    assert!(matches!(plan.harness, HarnessPlan::Canonical { .. }));

    let raw = parse_test(&wrap("description: r\nflags: [raw]", "")).unwrap();
    let plan = plan_execution(&raw.frontmatter, &root).unwrap();
    assert_eq!(plan.variants[0].kind, SourceKind::Raw);
    assert_eq!(plan.harness, HarnessPlan::None);

    let async_mod = parse_test(&wrap("description: a\nflags: [async, module]", "")).unwrap();
    let plan = plan_execution(&async_mod.frontmatter, &root).unwrap();
    assert!(plan.async_done);
    let HarnessPlan::Canonical { files, async_done } = plan.harness else {
        panic!("async module uses harness");
    };
    assert!(async_done);
    let names: Vec<&str> = files.iter().map(|file| file.requested.as_str()).collect();
    assert_eq!(names, ["assert.js", "sta.js", "doneprintHandle.js"]);

    let raw_strict = parse_test(&wrap("description: bad\nflags: [raw, onlyStrict]", "")).unwrap();
    assert!(matches!(
        plan_execution(&raw_strict.frontmatter, &root),
        Err(OracleError::ConflictingFlags)
    ));
}
