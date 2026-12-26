use super::*;

#[test]
fn an_object_literal_defines_its_own_properties() {
    const CASES: [&str; 5] = [
        "Object.defineProperty(Object.prototype, 'x', { set() { throw new Error('set'); }, \
         configurable: true }); \
         var o = { x: 1 }; delete Object.prototype.x; \
         var d = Object.getOwnPropertyDescriptor(o, 'x'); \
         assert.sameValue(d.value, 1); assert.sameValue(d.enumerable, true); \
         assert.sameValue(d.writable, true); assert.sameValue(d.configurable, true);",
        "Object.defineProperty(Object.prototype, '0', { value: 9, writable: false, \
         configurable: true }); var o = { 0: true }; delete Object.prototype[0]; \
         assert.sameValue(o[0], true);",
        "var o = { get a() { return 1; }, a: 2 }; assert.sameValue(o.a, 2); \
         assert.sameValue(Object.getOwnPropertyDescriptor(o, 'a').writable, true);",
        "var p = {}; var o = { __proto__: p }; assert.sameValue(Object.getPrototypeOf(o), p); \
         assert.sameValue(Object.keys(o).length, 0);",
        "var p = {}; var o = { ['__proto__']: p }; \
         assert.sameValue(Object.getPrototypeOf(o), Object.prototype); \
         assert.sameValue(Object.keys(o)[0], '__proto__');",
    ];
    for mode in [
        ExecutionMode::Interpreter,
        ExecutionMode::Jit,
        ExecutionMode::Aot,
    ] {
        for (index, body) in CASES.iter().enumerate() {
            let source = wrap("description: object literal definition", body);
            let label = format!("object-literal-{mode:?}-{index}");
            if let Err(error) = run_fixture_in(mode, &label, &source) {
                panic!("{label}: {error:?}");
            }
        }
    }
}

#[test]
fn local_time_works_in_the_host() {
    let source = wrap(
        "description: local time",
        "assert.sameValue(new Date(0).getTimezoneOffset(), 0);\n\
         assert.sameValue(new Date(0).getHours(), 0);",
    );
    for mode in [
        ExecutionMode::Interpreter,
        ExecutionMode::Jit,
        ExecutionMode::Aot,
    ] {
        let label = format!("local-time-{mode:?}");
        if let Err(error) = run_fixture_in(mode, &label, &source) {
            panic!("{label}: {error:?}");
        }
    }
}

#[test]
fn an_array_elision_leaves_a_hole() {
    const CASES: [&str; 4] = [
        "var a = [0, , 2]; assert.sameValue(a.length, 3); \
         assert.sameValue(1 in a, false); assert.sameValue(a[2], 2);",
        "var a = [,]; assert.sameValue(a.length, 1); assert.sameValue(0 in a, false);",
        "var a = [1, , ]; assert.sameValue(a.length, 2); assert.sameValue(1 in a, false);",
        "var a = [...[1, 2], , 4]; assert.sameValue(a.length, 4); \
         assert.sameValue(2 in a, false); assert.sameValue(a[3], 4);",
    ];
    for mode in [
        ExecutionMode::Interpreter,
        ExecutionMode::Jit,
        ExecutionMode::Aot,
    ] {
        for (index, body) in CASES.iter().enumerate() {
            let source = wrap("description: array elisions", body);
            let label = format!("array-elision-{mode:?}-{index}");
            if let Err(error) = run_fixture_in(mode, &label, &source) {
                panic!("{label}: {error:?}");
            }
        }
    }
}

#[test]
fn a_template_substitution_is_converted_with_to_string() {
    const THROWS: &str = "function throws(kind, body) {\n\
        try { body(); } catch (error) { return error instanceof kind; }\n\
        return false;\n\
        }\n";
    const CASES: [&str; 4] = [
        "var o = { valueOf() { return 'V'; }, toString() { return 'T'; } }; \
         assert.sameValue(`${o}`, 'T');",
        "assert.sameValue(`${1}${'a'}${null}${undefined}`, '1anullundefined');",
        "assert.sameValue(throws(TypeError, function () { `${Symbol()}`; }), true);",
        "var log = ''; var part = function (name) { return { toString() { log += name; \
         return name; } }; }; assert.sameValue(`${part('a')}-${part('b')}`, 'a-b'); \
         assert.sameValue(log, 'ab');",
    ];
    for mode in [
        ExecutionMode::Interpreter,
        ExecutionMode::Jit,
        ExecutionMode::Aot,
    ] {
        for (index, body) in CASES.iter().enumerate() {
            let source = wrap("description: template literals", &format!("{THROWS}{body}"));
            let label = format!("template-literal-{mode:?}-{index}");
            if let Err(error) = run_fixture_in(mode, &label, &source) {
                panic!("{mode:?} {body}: {error:?}");
            }
        }
    }
}

#[test]
fn an_anonymous_function_takes_the_name_it_initializes() {
    const CASES: [&str; 20] = [
        "var f = function () {}; assert.sameValue(f.name, 'f');",
        "var a = () => {}; assert.sameValue(a.name, 'a');",
        "var c = class {}; assert.sameValue(c.name, 'c');",
        "var g = function* () {}; assert.sameValue(g.name, 'g');",
        "var { x = function () {} } = {}; assert.sameValue(x.name, 'x');",
        "var [y = () => {}] = []; assert.sameValue(y.name, 'y');",
        "function p(z = class {}) { return z; } assert.sameValue(p().name, 'z');",
        "var h; h = function () {}; assert.sameValue(h.name, 'h');",
        "var i; i ??= function () {}; assert.sameValue(i.name, 'i');",
        "var j; j ||= () => {}; assert.sameValue(j.name, 'j');",
        "var u; [u = function () {}] = []; assert.sameValue(u.name, 'u');",
        "var v; ({ v = function () {} } = {}); assert.sameValue(v.name, 'v');",
        "var o = { m: function () {}, 'n': () => {} }; assert.sameValue(o.m.name, 'm'); \
         assert.sameValue(o.n.name, 'n');",
        "var paren = (function () {}); assert.sameValue(paren.name, 'paren');",
        "var kept = function other() {}; assert.sameValue(kept.name, 'other');",
        "var cover = (0, function () {}); assert.sameValue(cover.name, '');",
        "var q; (q) = function () {}; assert.sameValue(q.name, '');",
        "var s = class { static name() {} }; assert.sameValue(typeof s.name, 'function');",
        "var inner = class { static c = class {}; }; assert.sameValue(inner.c.name, 'c');",
        "var calls = 0; var [w = (calls += 1, undefined)] = []; assert.sameValue(calls, 1);",
    ];
    for mode in [
        ExecutionMode::Interpreter,
        ExecutionMode::Jit,
        ExecutionMode::Aot,
    ] {
        for (index, body) in CASES.iter().enumerate() {
            let source = wrap("description: function names", body);
            let label = format!("function-names-{mode:?}-{index}");
            if let Err(error) = run_fixture_in(mode, &label, &source) {
                panic!("{mode:?} {body}: {error:?}");
            }
        }
    }
}

#[test]
fn negative_zero_survives_in_every_tier() {
    const CASES: [&str; 12] = [
        "assert.sameValue(1 / Math.round(-0), -Infinity);",
        "assert.sameValue(Math.round(0.49999999999999994), 0);",
        "assert.sameValue(Math.round(-0.5) === 0, true); assert.sameValue(Math.round(2.5), 3); \
         assert.sameValue(Math.round(-2.5), -2); assert.sameValue(Math.round(4503599627370495.5), 4503599627370496);",
        "assert.sameValue(1 / -0, -Infinity);",
        "assert.sameValue(Object.is(-0, 0), false);",
        "var z = 0; assert.sameValue(1 / -z, -Infinity);",
        "var z = 0; assert.sameValue(1 / (z * -1), -Infinity);",
        "var a = -1; var b = 0; assert.sameValue(1 / (a * b), -Infinity);",
        "assert.sameValue(1 / Math.round(-0.4), -Infinity);",
        "assert.sameValue(Object.is(Number('-0'), -0), true);",
        "assert.sameValue(String(-0), '0'); assert.sameValue(-0 === 0, true);",
        "var o = {}; o[-0] = 1; assert.sameValue(o['0'], 1);",
    ];
    for mode in [
        ExecutionMode::Interpreter,
        ExecutionMode::Jit,
        ExecutionMode::Aot,
    ] {
        for (index, body) in CASES.iter().enumerate() {
            let source = wrap("description: negative zero", body);
            let label = format!("negative-zero-{mode:?}-{index}");
            if let Err(error) = run_fixture_in(mode, &label, &source) {
                panic!("{mode:?} {body}: {error:?}");
            }
        }
    }
}

#[test]
fn indirect_eval_runs_in_the_global_scope() {
    const THROWS: &str = "function throws(kind, body) {\n\
        try { body(); } catch (error) { return error instanceof kind; }\n\
        return false;\n\
        }\n";
    const CASES: [&str; 12] = [
        "assert.sameValue((0, eval)('1 + 1'), 2);",
        "assert.sameValue((0, eval)(1), 1);",
        "assert.sameValue((0, eval)(), undefined);",
        "var x = 1; assert.sameValue((0, eval)('x'), 1);",
        "(0, eval)('var y = 2'); assert.sameValue(globalThis.y, 2);",
        "(0, eval)('function g() { return 3; }'); assert.sameValue(globalThis.g(), 3);",
        "assert.sameValue((0, eval)('this'), globalThis);",
        "assert.sameValue((0, eval)('if (true) { 4; } else { 5; }'), 4);",
        "assert.sameValue(throws(SyntaxError, function () { (0, eval)('('); }), true);",
        "assert.sameValue(throws(TypeError, function () { new eval('1'); }), true);",
        "assert.sameValue(throws(SyntaxError, function () { (0, eval)('\"use strict\"; with (a) {}'); }), true);",
        "assert.sameValue(throws(SyntaxError, function () { Function('\"use strict\"; var public;'); }), true);",
    ];
    for mode in [
        ExecutionMode::Interpreter,
        ExecutionMode::Jit,
        ExecutionMode::Aot,
    ] {
        for (index, body) in CASES.iter().enumerate() {
            let source = wrap("description: indirect eval", &format!("{THROWS}{body}"));
            let label = format!("indirect-eval-{mode:?}-{index}");
            if let Err(error) = run_fixture_in(mode, &label, &source) {
                panic!("{mode:?} {body}: {error:?}");
            }
        }
    }
}

#[test]
fn a_script_declares_on_the_global_object() {
    const CASES: [(&str, &str); 11] = [
        (
            "",
            "function f() { var x = 1; var x; return x; } assert.sameValue(f(), 1);",
        ),
        ("", "var x = 1; assert.sameValue(globalThis.x, 1);"),
        ("", "function f() {} assert.sameValue(globalThis.f, f);"),
        ("", "assert.sameValue(hoisted, undefined); var hoisted = 1;"),
        (
            "",
            "assert.sameValue(early(), 1); function early() { return 1; }",
        ),
        ("", "assert.sameValue(this, globalThis);"),
        ("", "var undefined; assert.sameValue(undefined, void 0);"),
        ("", "var Array; assert.sameValue(typeof Array, 'function');"),
        (
            "",
            "let y = 1; assert.sameValue(y, 1); assert.sameValue('y' in globalThis, false);",
        ),
        (
            "",
            "var v = 1; (function () { v = 2; })(); assert.sameValue(globalThis.v, 2);",
        ),
        (
            "flags: [module]",
            "var x = 1; assert.sameValue('x' in globalThis, false); assert.sameValue(this, undefined);",
        ),
    ];
    for mode in [
        ExecutionMode::Interpreter,
        ExecutionMode::Jit,
        ExecutionMode::Aot,
    ] {
        for (index, (flags, body)) in CASES.iter().enumerate() {
            let source = wrap(&format!("description: script goal\n{flags}"), body);
            let label = format!("script-goal-{mode:?}-{index}");
            if let Err(error) = run_fixture_in(mode, &label, &source) {
                panic!("{mode:?} {body}: {error:?}");
            }
        }
    }
}

#[test]
fn module_syntax_is_an_early_error_in_a_script() {
    for (index, body) in ["export var x;", "import './composed.js';", "import.meta;"]
        .iter()
        .enumerate()
    {
        let source = wrap(
            "description: module syntax in a script\n\
             negative:\n  phase: parse\n  type: SyntaxError",
            body,
        );
        run_fixture(&format!("script-goal-early-{index}"), &source)
            .unwrap_or_else(|error| panic!("{body}: {error:?}"));
    }
}

#[test]
fn a_lint_cannot_refuse_a_valid_program() {
    let source = wrap(
        "description: a with statement is valid in sloppy code\nflags: [noStrict]",
        "with ({ a: 1 }) { assert.sameValue(a, 1); }",
    );
    for mode in [
        ExecutionMode::Interpreter,
        ExecutionMode::Jit,
        ExecutionMode::Aot,
    ] {
        run_fixture_in(mode, &format!("with-{mode:?}"), &source).unwrap();
    }
}

#[test]
fn strict_and_sloppy_code_differ_the_same_way_in_every_tier() {
    const THROWS: &str = "function throws(kind, body) {\n\
        try { body(); } catch (error) { return error instanceof kind; }\n\
        return false;\n\
        }\n";
    const CASES: [(&str, &str); 18] = [
        (
            "noStrict",
            "assert.sameValue((function () { return this; })(), globalThis);",
        ),
        (
            "onlyStrict",
            "assert.sameValue((function () { return this; })(), undefined);",
        ),
        (
            "noStrict",
            "assert.sameValue((function () { return this; }).call(null), globalThis);",
        ),
        (
            "noStrict",
            "assert.sameValue(typeof (function () { return this; }).call(1), 'object');",
        ),
        (
            "noStrict",
            "var f = function () { return this === this; }; assert.sameValue(f.call(1), true);",
        ),
        (
            "onlyStrict",
            "assert.sameValue((function () { return this; }).call(1), 1);",
        ),
        (
            "noStrict",
            "assert.sameValue((function () { return (() => this)(); })(), globalThis);",
        ),
        (
            "noStrict",
            "function *g() { yield this; } assert.sameValue(g().next().value, globalThis);",
        ),
        (
            "noStrict",
            "function f() { 'use strict'; return this; } assert.sameValue(f(), undefined);",
        ),
        (
            "noStrict",
            "class C { m() { return this; } } var m = new C().m; assert.sameValue(m(), undefined);",
        ),
        (
            "noStrict",
            "var o = Object.freeze({ a: 1 }); o.a = 2; assert.sameValue(o.a, 1);",
        ),
        (
            "onlyStrict",
            "var o = Object.freeze({ a: 1 }); assert.sameValue(throws(TypeError, function () { o.a = 2; }), true);",
        ),
        (
            "noStrict",
            "'text'.x = 1; (1).x = 1; assert.sameValue((1).x, undefined);",
        ),
        (
            "onlyStrict",
            "assert.sameValue(throws(TypeError, function () { 'text'.x = 1; }), true);",
        ),
        (
            "noStrict",
            "undeclared = 1; assert.sameValue(undeclared, 1);",
        ),
        (
            "onlyStrict",
            "assert.sameValue(throws(ReferenceError, function () { undeclared = 1; }), true);",
        ),
        (
            "noStrict",
            "assert.sameValue(delete Object.prototype, false);",
        ),
        (
            "onlyStrict",
            "assert.sameValue(throws(TypeError, function () { delete Object.prototype; }), true);",
        ),
    ];
    for mode in [
        ExecutionMode::Interpreter,
        ExecutionMode::Jit,
        ExecutionMode::Aot,
    ] {
        for (index, (flag, body)) in CASES.iter().enumerate() {
            let source = wrap(
                &format!("description: strictness\nflags: [{flag}]"),
                &format!("{THROWS}{body}"),
            );
            let label = format!("strictness-{mode:?}-{index}");
            if let Err(error) = run_fixture_in(mode, &label, &source) {
                panic!("{mode:?} [{flag}] {body}: {error:?}");
            }
        }
    }
}

#[test]
fn a_composed_test_is_compiled_as_strict_code() {
    let source = wrap(
        "description: reserved in strict code only, so this must not compile\n\
         flags: [onlyStrict]",
        "var public;",
    );
    assert!(
        run_fixture("strict-compiled", &source).is_err(),
        "the directive reaches the test past the harness"
    );
}

#[test]
fn an_early_negative_is_parsed_under_its_own_flags() {
    let strict = wrap(
        "description: reserved in strict code only\n\
         flags: [onlyStrict]\n\
         negative:\n  phase: parse\n  type: SyntaxError",
        "var public;",
    );
    run_fixture("strict-parse", &strict).expect("rejected as strict code");
    let module = wrap(
        "description: reserved in module code only\n\
         flags: [module]\n\
         negative:\n  phase: parse\n  type: SyntaxError",
        "var await;",
    );
    run_fixture("module-parse", &module).expect("rejected as module code");
}

#[test]
fn a_module_case_without_imports_has_the_module_goal() {
    let source = wrap(
        "description: reserved in module code only, so this must not compile\n\
         flags: [module]",
        "var await;",
    );
    assert!(
        run_fixture("module-goal", &source).is_err(),
        "a test with no import or export is still a module"
    );
}

#[test]
fn interpreter_runner_judges_runtime_reference_error_fixture() {
    let harness = runner_scratch("neg-runtime-harness");
    let scratch = runner_scratch("neg-runtime-scratch");
    write_harness(&harness, "assert.js", ASSERT_JS);
    write_harness(&harness, "sta.js", STA_JS);
    let source = wrap(
        "description: unresolvable reference throws\n\
         negative:\n  phase: runtime\n  type: ReferenceError",
        "unresolvableReference;",
    );
    let parsed = parse_test(&source).unwrap();
    assert_eq!(
        parsed.frontmatter.negative,
        Some(Negative {
            phase: NegativePhase::Runtime,
            error_type: NegativeType::ReferenceError,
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
fn interpreter_runner_judges_parse_syntax_error_fixture() {
    let harness = runner_scratch("neg-parse-harness");
    let scratch = runner_scratch("neg-parse-scratch");
    write_harness(&harness, "assert.js", ASSERT_JS);
    write_harness(&harness, "sta.js", STA_JS);
    let source = wrap(
        "description: a numeric literal is not a binding target\n\
         negative:\n  phase: parse\n  type: SyntaxError",
        "var 1 = 1;",
    );
    let parsed = parse_test(&source).unwrap();
    let plan = plan_execution(&parsed.frontmatter, &harness).unwrap();
    let sources = load_harness_sources(&plan, &FileHarnessLoader).unwrap();
    let runner = backend_runner(ExecutionMode::Interpreter, &scratch).unwrap();
    for variant in &plan.variants {
        let script = compose_script(&parsed, &plan, variant, &sources).unwrap();
        assert_eq!(
            script.untouched,
            variant.kind == SourceKind::ScriptNonStrict,
            "an early negative takes no harness, only its strict directive"
        );
        assert_eq!(
            &script.bytes[script.test_offset..],
            parsed.source_bytes.as_slice()
        );
        run_variant(&runner, &parsed, &plan, &sources, variant).unwrap();
    }
}
#[test]
fn parse_negative_completion_says_not_reported() {
    let request = RunRequest {
        mode: ExecutionMode::Interpreter,
        variant: ExecutionVariant {
            kind: SourceKind::ScriptNonStrict,
        },
        script: ComposedScript {
            bytes: b"$DONOTEVALUATE();".to_vec(),
            test_offset: 0,
            kind: SourceKind::ScriptNonStrict,
            untouched: true,
        },
        negative: Some(Negative {
            phase: NegativePhase::Parse,
            error_type: NegativeType::SyntaxError,
        }),
        async_done: false,
        can_block: true,
        deadline: Duration::from_millis(100),
    };
    let outcome = RunOutcome::Completed { thrown: None };
    let detail = match judge_run(&request, &outcome) {
        Err(error) => failure_detail(&error),
        Ok(()) => panic!("a completed parse negative must fail"),
    };
    assert!(detail.contains("was not reported"), "{detail}");
}

#[test]
fn parse_negative_body_is_not_run() {
    let scratch = runner_scratch("parse-not-run-scratch");
    let runner = InterpreterRunner::new(&scratch);
    let request = RunRequest {
        mode: ExecutionMode::Interpreter,
        variant: ExecutionVariant {
            kind: SourceKind::ScriptNonStrict,
        },
        script: ComposedScript {
            bytes: b"$DONOTEVALUATE();".to_vec(),
            test_offset: 0,
            kind: SourceKind::ScriptNonStrict,
            untouched: true,
        },
        negative: Some(Negative {
            phase: NegativePhase::Parse,
            error_type: NegativeType::SyntaxError,
        }),
        async_done: false,
        can_block: true,
        deadline: Duration::from_secs(10),
    };
    assert_eq!(runner.run(&request), RunOutcome::Completed { thrown: None });
}
#[test]
fn resolution_load_failure_reports_resolution_syntax_error() {
    let root = std::env::temp_dir().join(format!(
        "bamts-test262-resolution-{}-{}",
        std::process::id(),
        SCRATCH_COUNTER.fetch_add(1, Ordering::Relaxed)
    ));
    let _ = fs::remove_dir_all(&root);
    let tests = root.join("tests");
    let scratch = root.join("scratch");
    fs::create_dir_all(&tests).expect("tests directory");
    let runner = InterpreterRunner::new(&scratch).for_test_file(tests.join("case.js"));
    let request = RunRequest {
        mode: ExecutionMode::Interpreter,
        variant: ExecutionVariant {
            kind: SourceKind::Module,
        },
        script: ComposedScript {
            bytes: b"import { value } from './THIS_FILE_DOES_NOT_EXIST.js';\n".to_vec(),
            test_offset: 0,
            kind: SourceKind::Module,
            untouched: false,
        },
        negative: Some(Negative {
            phase: NegativePhase::Resolution,
            error_type: NegativeType::SyntaxError,
        }),
        async_done: false,
        can_block: true,
        deadline: Duration::from_secs(10),
    };
    let outcome = runner.run(&request);
    match &outcome {
        RunOutcome::Completed {
            thrown: Some(thrown),
        } => {
            assert_eq!(thrown.phase, NegativePhase::Resolution);
            assert_eq!(thrown.error_type, NegativeType::SyntaxError);
        }
        other => {
            panic!("resolution load failure must report Resolution/SyntaxError, got {other:?}")
        }
    }
    assert_eq!(judge_run(&request, &outcome), Ok(()));
    fs::remove_dir_all(root).expect("remove scratch");
}
#[test]
fn dynamic_missing_import_is_not_resolution_syntax_error() {
    let root = std::env::temp_dir().join(format!(
        "bamts-test262-dynamic-{}-{}",
        std::process::id(),
        SCRATCH_COUNTER.fetch_add(1, Ordering::Relaxed)
    ));
    let _ = fs::remove_dir_all(&root);
    let tests = root.join("tests");
    let scratch = root.join("scratch");
    fs::create_dir_all(&tests).expect("tests directory");
    let runner = InterpreterRunner::new(&scratch).for_test_file(tests.join("case.js"));
    let request = RunRequest {
        mode: ExecutionMode::Interpreter,
        variant: ExecutionVariant {
            kind: SourceKind::Module,
        },
        script: ComposedScript {
            bytes: b"import('./THIS_FILE_DOES_NOT_EXIST.js');\n".to_vec(),
            test_offset: 0,
            kind: SourceKind::Module,
            untouched: false,
        },
        negative: None,
        async_done: false,
        can_block: true,
        deadline: Duration::from_secs(10),
    };
    let outcome = runner.run(&request);
    match &outcome {
        RunOutcome::Completed { thrown: None } => {}
        other => panic!(
            "import('./THIS_FILE_DOES_NOT_EXIST.js') (test/language/expressions/dynamic-import/catch/nested-arrow-import-catch-file-does-not-exist.js) must run instead of resolving, got {other:?}"
        ),
    }
    fs::remove_dir_all(root).expect("remove scratch");
}
#[test]
fn resolution_lower_link_failures_report_resolution_syntax_error() {
    let link = bamts_compiler::program::ProgramLowerError {
        module: PathBuf::from("case.js"),
        phase: bamts_compiler::program::ProgramLowerPhase::Metadata,
        kind: ProgramLowerErrorKind::MissingRuntimeEdge {
            specifier: "./dep.js".to_owned(),
        },
    };
    match resolution_lower_outcome(&link) {
        Some(RunOutcome::Completed {
            thrown: Some(thrown),
        }) => {
            assert_eq!(thrown.phase, NegativePhase::Resolution);
            assert_eq!(thrown.error_type, NegativeType::SyntaxError);
        }
        other => panic!("link failure must report Resolution/SyntaxError, got {other:?}"),
    }
    let instantiated = bamts_compiler::program::ProgramLowerError {
        module: PathBuf::from("case.js"),
        phase: bamts_compiler::program::ProgramLowerPhase::Link,
        kind: ProgramLowerErrorKind::Link(bamts_bytecode::ProgramVerifyError {
            module: None,
            kind: bamts_bytecode::ProgramVerifyErrorKind::DuplicateExport {
                first: 0,
                second: 1,
            },
        }),
    };
    match resolution_lower_outcome(&instantiated) {
        Some(RunOutcome::Completed {
            thrown: Some(thrown),
        }) => {
            assert_eq!(thrown.phase, NegativePhase::Resolution);
            assert_eq!(thrown.error_type, NegativeType::SyntaxError);
        }
        other => panic!("link failure must report Resolution/SyntaxError, got {other:?}"),
    }
    let capped = bamts_compiler::program::ProgramLowerError {
        module: PathBuf::from("case.js"),
        phase: bamts_compiler::program::ProgramLowerPhase::Link,
        kind: ProgramLowerErrorKind::Link(bamts_bytecode::ProgramVerifyError {
            module: None,
            kind: bamts_bytecode::ProgramVerifyErrorKind::EmptyProgram,
        }),
    };
    assert!(resolution_lower_outcome(&capped).is_none());
    let other = bamts_compiler::program::ProgramLowerError {
        module: PathBuf::from("case.js"),
        phase: bamts_compiler::program::ProgramLowerPhase::Metadata,
        kind: ProgramLowerErrorKind::IllFormedMetadataString,
    };
    assert!(resolution_lower_outcome(&other).is_none());
}
