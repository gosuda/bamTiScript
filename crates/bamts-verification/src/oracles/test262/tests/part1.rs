use super::*;

#[test]
fn requires_all_execution_modes() {
    let source = wrap("description: modes\nflags: [noStrict]", "void 0;");
    let parsed = parse_test(&source).unwrap();
    let plan = plan_execution(&parsed.frontmatter, &harness_root()).unwrap();
    let report = evaluate_in_all_modes(
        &PassRunner,
        &parsed,
        &plan,
        &harness_sources(),
        DEFAULT_ASYNC_DEADLINE,
    )
    .expect("all modes pass");
    assert_eq!(
        report.modes,
        [
            ExecutionMode::Interpreter,
            ExecutionMode::Jit,
            ExecutionMode::Aot
        ]
    );

    match evaluate_in_all_modes(
        &FailJitRunner,
        &parsed,
        &plan,
        &harness_sources(),
        DEFAULT_ASYNC_DEADLINE,
    ) {
        Err(OracleError::ModeFailure(failure)) => {
            assert_eq!(failure.mode, ExecutionMode::Jit);
        }
        other => panic!("JIT failure must be recorded, got {other:?}"),
    }
}

#[test]
fn interpreter_runner_passes_positive_same_value_fixture() {
    let harness = runner_scratch("pos-harness");
    let scratch = runner_scratch("pos-scratch");
    write_harness(&harness, "assert.js", ASSERT_JS);
    write_harness(&harness, "sta.js", STA_JS);
    let source = wrap(
        "description: assert.sameValue passes on identical primitives",
        "assert.sameValue(1, 1, 'one is one');",
    );
    let parsed = parse_test(&source).unwrap();
    let plan = plan_execution(&parsed.frontmatter, &harness).unwrap();
    let sources = load_harness_sources(&plan, &FileHarnessLoader).unwrap();

    // The strict variant opens with the directive, ahead of the harness.
    assert_eq!(plan.variants.len(), 2);
    let strict = compose_script(&parsed, &plan, &plan.variants[1], &sources).unwrap();
    assert_eq!(strict.kind, SourceKind::ScriptStrict);
    assert!(strict.bytes.starts_with(STRICT_PREFIX.as_bytes()));

    let runner = backend_runner(ExecutionMode::Interpreter, &scratch).unwrap();
    for variant in &plan.variants {
        run_variant(&runner, &parsed, &plan, &sources, variant).unwrap();
    }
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

#[test]
fn can_block_is_false_runs_on_an_agent_that_cannot_suspend() {
    let body = "var view = new Int32Array(new SharedArrayBuffer(8));\n\
                var threw = false;\n\
                try { Atomics.wait(view, 0, 0, 0); } catch (e) { threw = e instanceof TypeError; }\n\
                assert.sameValue(threw, true);\n";
    let source = wrap(
        "description: agent cannot block\nflags: [CanBlockIsFalse]",
        body,
    );
    for mode in ExecutionMode::ALL {
        run_fixture_in(mode, "can-block-false", &source).unwrap();
    }
}

#[test]
fn a_case_with_no_can_block_flag_runs_on_an_agent_that_can_suspend() {
    let body = "var view = new Int32Array(new SharedArrayBuffer(8));\n\
                assert.sameValue(Atomics.wait(view, 0, 0, 0), 'timed-out');\n";
    let source = wrap("description: agent can block", body);
    run_fixture("can-block-default", &source).unwrap();
}

#[test]
fn an_object_pattern_collects_what_is_left() {
    let source = wrap(
        "description: object rest in an assignment pattern",
        "var a, rest, holder = {};\n\
         ({ a, ...rest } = { a: 1, b: 2, c: 3 });\n\
         assert.sameValue(a, 1);\n\
         assert.sameValue(rest.a, undefined);\n\
         assert.sameValue(rest.b, 2);\n\
         assert.sameValue(rest.c, 3);\n\
         ({ ...holder.rest } = { d: 4 });\n\
         assert.sameValue(holder.rest.d, 4);",
    );
    for mode in [
        ExecutionMode::Interpreter,
        ExecutionMode::Jit,
        ExecutionMode::Aot,
    ] {
        run_fixture_in(mode, &format!("object-rest-{mode:?}"), &source).unwrap();
    }
}

#[test]
fn an_object_pattern_refuses_null_and_undefined() {
    const THROWS: &str = "function throws(kind, body) {\n\
        try { body(); } catch (error) { return error instanceof kind; }\n\
        return false;\n\
        }\n";
    const CASES: [(&str, &str); 3] = [
        (
            "",
            "assert.sameValue(throws(TypeError, function () { let {} = undefined; }), true);",
        ),
        (
            "",
            "var a; assert.sameValue(throws(TypeError, function () { ({} = null); }), true);",
        ),
        (
            "",
            "var read = 0; var key = function () { read += 1; return 'k'; }; assert.sameValue(throws(TypeError, function () { var { [key()]: x } = null; }), true); assert.sameValue(read, 0);",
        ),
    ];
    for mode in [
        ExecutionMode::Interpreter,
        ExecutionMode::Jit,
        ExecutionMode::Aot,
    ] {
        for (index, (flags, body)) in CASES.iter().enumerate() {
            let source = wrap(
                &format!("description: object patterns\n{flags}"),
                &format!("{THROWS}{body}"),
            );
            let label = format!("object-patterns-{mode:?}-{index}");
            if let Err(error) = run_fixture_in(mode, &label, &source) {
                panic!("{mode:?} {body}: {error:?}");
            }
        }
    }
}

#[test]
fn a_generator_binds_its_parameters_at_the_call() {
    const THROWS: &str = "function throws(kind, body) {\n\
        try { body(); } catch (error) { return error instanceof kind; }\n\
        return false;\n\
        }\n";
    const CASES: [(&str, &str); 9] = [
        (
            "",
            "function* g({}) {} assert.sameValue(throws(TypeError, function () { g(undefined); }), true);",
        ),
        (
            "",
            "async function* g({}) {} assert.sameValue(throws(TypeError, function () { g(undefined); }), true);",
        ),
        (
            "",
            "class C { static *m({}) {} } assert.sameValue(throws(TypeError, function () { C.m(undefined); }), true);",
        ),
        (
            "",
            "function* g(a = (function () { throw new Test262Error(); })()) {} assert.sameValue(throws(Test262Error, function () { g(); }), true);",
        ),
        (
            "",
            "var log = 0; function* g(a = log += 1) { log += 10; } var it = g(); assert.sameValue(log, 1); it.next(); assert.sameValue(log, 11);",
        ),
        (
            "",
            "function* g(a = 1) { yield a; } var it = g(); assert.sameValue(it.next(5).value, 1); assert.sameValue(it.next().done, true);",
        ),
        (
            "",
            "function* g(a = 1) { yield a; } var it = g(); assert.sameValue(it.return(7).value, 7); assert.sameValue(it.next().done, true);",
        ),
        (
            "",
            "function* g(a = 1) { yield a; } var it = g(); assert.sameValue(throws(Test262Error, function () { it.throw(new Test262Error()); }), true); assert.sameValue(it.next().done, true);",
        ),
        (
            "flags: [async]",
            "async function* g(a = 1) { yield a; } g().next().then(function (result) { assert.sameValue(result.value, 1); }).then($DONE, $DONE);",
        ),
    ];
    for mode in [
        ExecutionMode::Interpreter,
        ExecutionMode::Jit,
        ExecutionMode::Aot,
    ] {
        for (index, (flags, body)) in CASES.iter().enumerate() {
            let source = wrap(
                &format!("description: generator parameters\n{flags}"),
                &format!("{THROWS}{body}"),
            );
            let label = format!("generator-parameters-{mode:?}-{index}");
            if let Err(error) = run_fixture_in(mode, &label, &source) {
                panic!("{mode:?} {body}: {error:?}");
            }
        }
    }
}

#[test]
fn the_host_object_does_real_work() {
    const CASES: [&str; 5] = [
        "var b = new ArrayBuffer(8); assert.sameValue($262.detachArrayBuffer(b), null); \
         assert.sameValue(b.detached, true); assert.sameValue(b.byteLength, 0);",
        "var view = new Uint8Array(4); $262.detachArrayBuffer(view.buffer); \
         assert.sameValue(view.length, 0);",
        "assert.sameValue($262.global, globalThis);",
        "assert.sameValue($262.evalScript('1 + 2'), 3);",
        "var d = Object.getOwnPropertyDescriptor(globalThis, '$262'); \
         assert.sameValue(d.enumerable, false); assert.sameValue(d.writable, true); \
         assert.sameValue(d.configurable, true);",
    ];
    for mode in [
        ExecutionMode::Interpreter,
        ExecutionMode::Jit,
        ExecutionMode::Aot,
    ] {
        for (index, body) in CASES.iter().enumerate() {
            let source = wrap("description: the host object", body);
            let label = format!("host-object-{mode:?}-{index}");
            if let Err(error) = run_fixture_in(mode, &label, &source) {
                panic!("{mode:?} {body}: {error:?}");
            }
        }
    }
}

#[test]
fn wrapper_prototypes_report_their_own_primitive() {
    const THROWS: &str = "function throws(kind, body) {\n\
        try { body(); } catch (error) { return error instanceof kind; }\n\
        return false;\n\
        }\n";
    const CASES: [&str; 7] = [
        "assert.sameValue('a'.toString(), 'a');",
        "assert.sameValue('a'.valueOf(), 'a');",
        "assert.sameValue(new String('a').toString(), 'a');",
        "assert.sameValue(String.prototype.toString.call(new String('')), '');",
        "assert.sameValue(throws(TypeError, function () { String.prototype.toString.call(1); }), true);",
        "assert.sameValue(true.toString(), 'true'); assert.sameValue(new Boolean(false).toString(), 'false');",
        "assert.sameValue(throws(TypeError, function () { Boolean.prototype.toString.call('a'); }), true);",
    ];
    for (index, body) in CASES.iter().enumerate() {
        let source = wrap(
            "description: wrapper prototypes",
            &format!("{THROWS}{body}"),
        );
        if let Err(error) = run_fixture(&format!("wrapper-prototypes-{index}"), &source) {
            panic!("{body}: {error:?}");
        }
    }
}

#[test]
fn super_reads_above_the_home_object() {
    const CASES: [&str; 17] = [
        "class A { m() { return this.v; } } \
         class B extends A { v = 1; f() { return (() => super.m())(); } } \
         assert.sameValue(new B().f(), 1);",
        "class A { static s() { return 'A'; } static t = 1; } \
         class B extends A { static s() { return 'B'; } static x = super.s(); \
         static y = super.t; static z; static { this.z = super.s(); } } \
         assert.sameValue(B.x, 'A'); assert.sameValue(B.y, 1); assert.sameValue(B.z, 'A');",
        "class A {} class B extends A { m() { [super.x] = [1]; return this.x; } } \
         assert.sameValue(new B().m(), 1);",
        "class A {} class B extends A { m() { for (super.x of [2]); return this.x; } } \
         assert.sameValue(new B().m(), 2);",
        "class A {} class B extends A { m() { delete super.x; } } \
         var caught; try { new B().m(); } catch (error) { caught = error; } \
         assert.sameValue(caught instanceof ReferenceError, true);",
        "class A { constructor() { this.a = 1; } } \
         class B extends A { f = 2; constructor() { (() => super())(); this.c = 3; } } \
         var b = new B(); assert.sameValue(b.a, 1); assert.sameValue(b.f, 2); \
         assert.sameValue(b.c, 3);",
        "class A { m() { return 1; } } \
         class B extends A { *g() { yield super.m(); } async a() { return super.m(); } } \
         assert.sameValue(new B().g().next().value, 1);",
        "var o = { m() { return super.x; } }; Object.setPrototypeOf(o, null); \
         var caught; try { o.m(); } catch (error) { caught = error; } \
         assert.sameValue(caught instanceof TypeError, true);",
        "class A { m() { return 1; } } \
         class B extends A { m() { return super.m() + 1; } } \
         assert.sameValue(new B().m(), 2);",
        "class A { get g() { return this.v; } } \
         class B extends A { constructor() { super(); this.v = 5; } h() { return super.g; } } \
         assert.sameValue(new B().h(), 5);",
        "class A { m() { return 'a'; } } \
         class B extends A { constructor() { super(); this.r = super.m(); } } \
         assert.sameValue(new B().r, 'a');",
        "class A { static s() { return 1; } } \
         class B extends A { static s() { return super.s() + 1; } } \
         assert.sameValue(B.s(), 2);",
        "class A { m() { return 1; } } \
         class B extends A { m() { var f = () => super.m(); return f(); } } \
         assert.sameValue(new B().m(), 1);",
        "var p = { m() { return 'p'; } }; \
         var o = { __proto__: p, m() { return super.m(); } }; \
         assert.sameValue(o.m(), 'p');",
        "class A {} class B extends A { w() { super.x = 1; return this.x; } } \
         assert.sameValue(new B().w(), 1); \
         assert.sameValue(A.prototype.x, undefined);",
        "class A { get x() { return 1; } set x(v) { this.y = v; } } \
         class B extends A { u() { super.x += 1; return this.y; } } \
         assert.sameValue(new B().u(), 2);",
        "class A { m() { return 1; } } class B extends A { f = super.m(); } \
         assert.sameValue(new B().f, 1);",
    ];
    for mode in [
        ExecutionMode::Interpreter,
        ExecutionMode::Jit,
        ExecutionMode::Aot,
    ] {
        for (index, body) in CASES.iter().enumerate() {
            let source = wrap("description: super references", body);
            let label = format!("super-{mode:?}-{index}");
            if let Err(error) = run_fixture_in(mode, &label, &source) {
                panic!("{label}: {error:?}");
            }
        }
    }
}

#[test]
fn a_read_write_reference_converts_its_key_once() {
    const KEY: &str = "var n = 0;\n\
        var k = { toString() { n++; return 'a'; } };\n\
        function throws(kind, body) {\n\
        try { body(); } catch (error) { return error instanceof kind; }\n\
        return false;\n\
        }\n";
    const CASES: [&str; 6] = [
        "var o = { a: 1 }; o[k] += 1; assert.sameValue(n, 1); assert.sameValue(o.a, 2);",
        "var o = { a: 1 }; o[k]++; assert.sameValue(n, 1); assert.sameValue(o.a, 2);",
        "var o = { a: 0 }; o[k] ||= 5; assert.sameValue(n, 1); assert.sameValue(o.a, 5);",
        "var o = null; assert.sameValue(throws(TypeError, function () { o[k] += 1; }), true); \
         assert.sameValue(n, 0);",
        "var a = [1, 2]; a[1] += 1; a[0]--; assert.sameValue(a[1], 3); \
         assert.sameValue(a[0], 0);",
        "var s = Symbol(); var o = { [s]: 1 }; o[s]++; assert.sameValue(o[s], 2);",
    ];
    for mode in [
        ExecutionMode::Interpreter,
        ExecutionMode::Jit,
        ExecutionMode::Aot,
    ] {
        for (index, body) in CASES.iter().enumerate() {
            let source = wrap("description: one key conversion", &format!("{KEY}{body}"));
            let label = format!("key-once-{mode:?}-{index}");
            if let Err(error) = run_fixture_in(mode, &label, &source) {
                panic!("{label}: {error:?}");
            }
        }
    }
}

#[test]
fn super_called_in_an_arrow_finishes_the_constructor() {
    const SETUP: &str = "var fields = 0;\n\
        class A { m() { return 7; } }\n\
        function refused(body) {\n\
        try { body(); } catch (error) { return error instanceof ReferenceError; }\n\
        return false;\n\
        }\n";
    const CASES: [&str; 8] = [
        "class B extends A { f = () => { return super.m(); }; g = () => { return; }; \
         h = () => { return 3; }; }\n\
         var b = new B; assert.sameValue(b.f(), 7); assert.sameValue(b.g(), undefined); \
         assert.sameValue(b.h(), 3);",
        "class B extends A { constructor() { const init = () => { super(); return 5; }; \
         assert.sameValue(init(), 5); } }\n\
         new B;",
        "function m() { const y = 1; class B extends A { v = y; #p = y + 1; \
         get p() { return this.#p; } constructor() { (() => super())(); } } return new B; }\n\
         var b = m(); assert.sameValue(b.v, 1); assert.sameValue(b.p, 2);",
        "class B extends A { v = fields++; constructor() { super(); \
         assert.sameValue(refused(() => super()), true); } }\n\
         new B; assert.sameValue(fields, 1);",
        "class B extends A { v = fields++; constructor() { const init = () => super(); \
         init(); assert.sameValue(refused(init), true); } }\n\
         new B; assert.sameValue(fields, 1);",
        "var later; class B extends A { v = fields++; \
         constructor() { super(); later = () => super(); } }\n\
         new B; assert.sameValue(refused(later), true); assert.sameValue(fields, 1);",
        "class B extends A { constructor(a = (() => super())()) { \
         assert.sameValue(this instanceof A, true); } }\n\
         new B;",
        "class B extends A { v = fields++; constructor() { (() => super())(); \
         var caught; try { super(); } catch (error) { caught = error; } \
         assert.sameValue(caught instanceof ReferenceError, true); } }\n\
         new B; assert.sameValue(fields, 1);",
    ];
    for mode in [
        ExecutionMode::Interpreter,
        ExecutionMode::Jit,
        ExecutionMode::Aot,
    ] {
        for (index, body) in CASES.iter().enumerate() {
            let source = wrap("description: arrow super", &format!("{SETUP}{body}"));
            let label = format!("arrow-super-{mode:?}-{index}");
            if let Err(error) = run_fixture_in(mode, &label, &source) {
                panic!("{label}: {error:?}");
            }
        }
    }
}

#[test]
fn a_field_initializer_sees_the_class_scope() {
    const SETUP: &str = "function run() {\n\
        const y = 10;\n\
        class A {}\n";
    const CASES: [&str; 6] = [
        "class C { v = y; constructor(y) { assert.sameValue(this.v, 10); \
         assert.sameValue(y, 3); } } new C(3);",
        "class C { v = y; constructor() { var y = 2; assert.sameValue(this.v, 10); \
         assert.sameValue(y, 2); } } new C;",
        "class B extends A { v = y; constructor() { const y = 2; super(); \
         assert.sameValue(this.v, 10); assert.sameValue(y, 2); } } new B;",
        "class B extends A { v = y; constructor() { const y = 2; ((y) => super())(3); \
         assert.sameValue(this.v, 10); assert.sameValue(y, 2); } } new B;",
        "class B extends A { v = () => y; constructor(y) { super(); \
         assert.sameValue(this.v(), 10); assert.sameValue(y, 3); } } new B(3);",
        "class C { v = y; w = class { m() { return y; } }; constructor() { \
         assert.sameValue(new this.w().m(), 10); } } new C;",
    ];
    for mode in [
        ExecutionMode::Interpreter,
        ExecutionMode::Jit,
        ExecutionMode::Aot,
    ] {
        for (index, body) in CASES.iter().enumerate() {
            let source = wrap(
                "description: field scope",
                &format!("{SETUP}{body}\n}}\nrun();"),
            );
            let label = format!("field-scope-{mode:?}-{index}");
            if let Err(error) = run_fixture_in(mode, &label, &source) {
                panic!("{label}: {error:?}");
            }
        }
    }
}

#[test]
fn a_collection_during_a_callback_keeps_what_native_code_holds() {
    const SETUP: &str = "var sink; var warm = false;\n\
        function gc() { var n = warm ? 12 : 44; warm = true; \
        for (var i = 0; i < n; i++) { sink = 'x'.repeat(1 << 20) + i; } }\n\
        gc();\n\
        function* items() { yield { x: 1 }; gc(); yield { x: 2 }; }\n";
    const CASES: [&str; 12] = [
        "var many = []; for (var i = 0; i < 64; i++) { many.push({ toJSON() { \
         if (i === 63) { gc(); } return { v: 'a' + 'b' }; } }); } \
         assert.sameValue(JSON.stringify(many).length > 64, true);",
        "var strings = []; for (var i = 0; i < 64; i++) { strings.push(i); } \
         var doubled = Float64Array.from(strings, (v) => { if (v === 63) { gc(); } \
         return String(v) + '0'; }); assert.sameValue(doubled[1], 10);",
        "var text = ''; for (var i = 0; i < 2000; i++) { text += 'a line of text\\n'; } \
         var lines = text.split('\\n'); \
         var joined = lines.reduce((sum, line) => sum + line + '\\n', ''); \
         assert.sameValue(joined.length > 2000, true);",
        "var left = { valueOf() { return 'a' + 'b'; } }; \
         var right = { valueOf() { gc(); return 'y'; } }; \
         assert.sameValue(left + right, 'aby'); assert.sameValue(left < right, true);",
        "var list = new Proxy([{ a: 3 }, { a: 1 }], { get(t, k) { gc(); \
         var v = t[k]; return typeof v === 'object' ? { a: v.a } : v; } }); \
         var ordered = Array.prototype.toSorted.call(list, (p, q) => { gc(); \
         return p.a - q.a; }); assert.sameValue(ordered[0].a, 1);",
        "var seen = 0; Promise.resolve(1).then(() => { gc(); return { a: 1 }; })\
         .then((v) => { seen = v.a; });",
        "var sorted = [{ a: 3 }, { a: 1 }].toSorted((p, q) => { gc(); return p.a - q.a; }); \
         assert.sameValue(sorted[0].a, 1);",
        "var groups = Object.groupBy(items(), (v) => { gc(); return 'k' + v.x; }); \
         assert.sameValue(groups.k2[0].x, 2);",
        "var spread = [...items()]; assert.sameValue(spread[1].x, 2);",
        "function add(a, b) { return a.x + b.x; } \
         assert.sameValue(add(...items()), 3);",
        "var parsed = JSON.parse('{\"a\":{\"b\":1},\"c\":2}', function (k, v) { \
         gc(); return v; }); assert.sameValue(parsed.a.b, 1);",
        "var proxy = new Proxy({}, { get(t, k) { gc(); return { key: k }; } }); \
         assert.sameValue(proxy.a.key, 'a');",
    ];
    for mode in [
        ExecutionMode::Interpreter,
        ExecutionMode::Jit,
        ExecutionMode::Aot,
    ] {
        for (index, body) in CASES.iter().enumerate() {
            let source = wrap("description: native roots", &format!("{SETUP}{body}"));
            let label = format!("native-roots-{mode:?}-{index}");
            if let Err(error) = run_fixture_in(mode, &label, &source) {
                panic!("{label}: {error:?}");
            }
        }
    }
}

#[test]
fn a_class_is_constructed_only_with_new_and_defines_its_static_fields() {
    const SETUP: &str = "function refused(body) {\n\
        try { body(); } catch (error) { return error instanceof TypeError; }\n\
        return false;\n\
        }\n\
        class A {}\n\
        class B extends A {}\n\
        class C extends A { constructor() { super(); } }\n";
    const CASES: [&str; 5] = [
        "assert.sameValue(refused(() => A()), true);",
        "assert.sameValue(refused(() => B()), true);",
        "assert.sameValue(refused(() => C.call({})), true);",
        "class D { static name = 'x'; static length = 2; #p = 1; static #q = 3; \
         static q() { return D.#q; } get p() { return this.#p; } }\n\
         assert.sameValue(D.name, 'x'); assert.sameValue(D.length, 2); \
         assert.sameValue(D.q(), 3); assert.sameValue(new D().p, 1);",
        "assert.sameValue(Math.abs(new Number(-1)), 1); \
         assert.sameValue(Math.pow({ valueOf() { return 2; } }, 3), 8);",
    ];
    for mode in [
        ExecutionMode::Interpreter,
        ExecutionMode::Jit,
        ExecutionMode::Aot,
    ] {
        for (index, body) in CASES.iter().enumerate() {
            let source = wrap("description: class calls", &format!("{SETUP}{body}"));
            let label = format!("class-call-{mode:?}-{index}");
            if let Err(error) = run_fixture_in(mode, &label, &source) {
                panic!("{label}: {error:?}");
            }
        }
    }
}

#[test]
fn a_destructuring_target_is_evaluated_before_its_value() {
    const LOG: &str = "var log = [];\n\
        function source() { log.push('source'); return { get p() { log.push('get'); } }; }\n\
        function target() { log.push('target'); return { set q(v) { log.push('set'); } }; }\n\
        function key() { log.push('key'); return 'q'; }\n\
        function sourceKey() { log.push('source-key'); \
        return { toString() { log.push('source-string'); return 'p'; } }; }\n\
        var empty = { [Symbol.iterator]() { return { next() { log.push('next'); \
        return { done: true }; } }; } };\n";
    const CASES: [(&str, &str); 7] = [
        (
            "({ [sourceKey()]: target()[key()] } = source());",
            "source,source-key,source-string,target,key,get,set",
        ),
        (
            "var hits = 0, rest; var k = { toString() { hits++; return 'p'; } }; \
             ({ [k]: target().q, ...rest } = { p: 1, r: 2 }); log.push(hits, rest.r, rest.p);",
            "target,set,1,2,",
        ),
        (
            "({ p: target()[key()] } = source());",
            "source,target,key,get,set",
        ),
        (
            "({ p: target()[key()] = log.push('default') } = source());",
            "source,target,key,get,default,set",
        ),
        (
            "({ ...target()[key()] } = source());",
            "source,target,key,get,set",
        ),
        ("[target()[key()]] = empty;", "target,key,next,set"),
        ("[...target()[key()]] = empty;", "target,key,next,set"),
    ];
    for mode in [
        ExecutionMode::Interpreter,
        ExecutionMode::Jit,
        ExecutionMode::Aot,
    ] {
        for (index, (body, expected)) in CASES.iter().enumerate() {
            let source = wrap(
                "description: target before value",
                &format!("{LOG}{body}\nassert.sameValue(log.join(), '{expected}');"),
            );
            let label = format!("target-order-{mode:?}-{index}");
            if let Err(error) = run_fixture_in(mode, &label, &source) {
                panic!("{label}: {error:?}");
            }
        }
    }
}

#[test]
fn a_computed_literal_key_converts_before_its_value() {
    let source = wrap(
        "description: key order",
        "var log = []; var key = { toString() { log.push('key'); return 'k'; } }; \
         function value() { log.push('value'); return 1; } \
         var o = { [key]: value() }; \
         assert.sameValue(log.join(), 'key,value'); assert.sameValue(o.k, 1);",
    );
    for mode in [
        ExecutionMode::Interpreter,
        ExecutionMode::Jit,
        ExecutionMode::Aot,
    ] {
        let label = format!("key-order-{mode:?}");
        if let Err(error) = run_fixture_in(mode, &label, &source) {
            panic!("{label}: {error:?}");
        }
    }
}

#[test]
fn closing_an_iterator_checks_its_return_method() {
    const THROWS: &str = "function throws(kind, body) {\n\
        try { body(); } catch (error) { return error instanceof kind; }\n\
        return false;\n\
        }\n\
        function iterable(close) {\n\
        var it = { next() { return { done: false }; }, return: close };\n\
        return { [Symbol.iterator]() { return it; } };\n\
        }\n";
    const CASES: [&str; 3] = [
        "assert.sameValue(throws(TypeError, function () { \
         for (var x of iterable(1)) { break; } }), true);",
        "for (var x of iterable(null)) { break; }",
        "for (var x of iterable(undefined)) { break; }",
    ];
    for mode in [
        ExecutionMode::Interpreter,
        ExecutionMode::Jit,
        ExecutionMode::Aot,
    ] {
        for (index, body) in CASES.iter().enumerate() {
            let source = wrap("description: iterator close", &format!("{THROWS}{body}"));
            let label = format!("iterator-close-{mode:?}-{index}");
            if let Err(error) = run_fixture_in(mode, &label, &source) {
                panic!("{label}: {error:?}");
            }
        }
    }
}

#[test]
fn construction_behaves_the_same_in_every_tier() {
    const THROWS: &str = "function throws(kind, body) {\n\
        try { body(); } catch (error) { return error instanceof kind; }\n\
        return false;\n\
        }\n";
    const CASES: [&str; 7] = [
        "assert.sameValue(throws(TypeError, function () { new (() => {}); }), true);",
        "function* g() {} assert.sameValue(throws(TypeError, function () { new g(); }), true);",
        "var o = { m() {} }; assert.sameValue(throws(TypeError, function () { new o.m(); }), true);",
        "function F() { this.args = arguments; } \
         var r = Reflect.construct(F, [1, 2, 3]); \
         assert.sameValue(r instanceof F, true); assert.sameValue(r.args.length, 3);",
        "function F() { return { x: 1 }; } \
         assert.sameValue(Reflect.construct(F, []).x, 1);",
        "function F() { this.x = 1; } var B = F.bind(null); \
         assert.sameValue(new B().x, 1); \
         assert.sameValue(Reflect.construct(B, []).x, 1);",
        "function F() { throw new RangeError('no'); } \
         assert.sameValue(throws(RangeError, function () { \
         Reflect.construct(F, []); }), true);",
    ];
    for mode in [
        ExecutionMode::Interpreter,
        ExecutionMode::Jit,
        ExecutionMode::Aot,
    ] {
        for (index, body) in CASES.iter().enumerate() {
            let source = wrap("description: construction", &format!("{THROWS}{body}"));
            let label = format!("construction-{mode:?}-{index}");
            if let Err(error) = run_fixture_in(mode, &label, &source) {
                panic!("{label}: {error:?}");
            }
        }
    }
}
