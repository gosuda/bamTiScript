use std::sync::Arc;

use crate::{
    checker::{
        ProgramCheckInput, ProgramCheckOptions, ResolvedModuleEdge, check_program,
        check_program_with_options, check_with_lints,
    },
    lint::{LintProfile, LintTable},
    parser, scanner,
    source::{ScriptKind, SourceId, SourceText},
    syntax::SourceFile,
};
fn parsed(
    source_id: u32,
    source: &str,
    kind: ScriptKind,
) -> crate::diagnostic::Recovered<SourceFile> {
    parser::parse(scanner::scan(
        SourceId::new(source_id),
        kind,
        Arc::new(SourceText::new(source).expect("test source fits the per-file budget")),
    ))
}

fn codes(source: &str) -> Vec<&'static str> {
    let parsed = parsed(0, source, ScriptKind::TypeScript);
    check_with_lints(&parsed, &LintTable::new(LintProfile::Pedantic))
        .diagnostics()
        .iter()
        .map(|diagnostic| diagnostic.code().as_str())
        .collect()
}

#[test]
fn implicit_any_ranges_stay_ordered_after_non_ascii_prefixes() {
    let source = "const café = call(); function plain(value) {}";
    let parsed = parsed(0, source, ScriptKind::TypeScript);
    let result = check_with_lints(&parsed, &LintTable::new(LintProfile::Pedantic));
    let diagnostic = result
        .diagnostics()
        .iter()
        .find(|diagnostic| diagnostic.code().as_str() == "BAMTS-W018")
        .expect("untyped parameter is diagnosed");
    let expected_start = parsed
        .product()
        .source_text()
        .byte_to_utf16(source.find("value").expect("parameter is present"))
        .expect("parameter starts on a UTF-8 boundary");
    assert_eq!(diagnostic.range().start(), expected_start);
    assert!(diagnostic.range().start() <= diagnostic.range().end());
}

#[test]
fn unary_non_number_enum_initializer_is_not_a_numeric_enum() {
    let source = "enum E { A = -C } let e: E = E.A; let n: number = e;";
    assert!(
        !codes(source).contains(&"BAMTS-W045"),
        "a nonnumeric enum initializer must not create a numeric-enum hazard"
    );
}

#[test]
fn accessor_types_compare_by_canonical_checker_identity() {
    let equivalent = "type Value = number|string; class C { get x(): Value { return 1; } set x(value: number | string) {} }";
    assert!(
        !codes(equivalent).contains(&"BAMTS-W011"),
        "aliases and formatting must not make equivalent accessor types diverge"
    );

    let different = "class C { get x(): number { return 1; } set x(value: string) {} }";
    assert!(
        codes(different).contains(&"BAMTS-W011"),
        "different accessor types must still diverge"
    );
}

#[test]
fn static_and_instance_accessor_pairs_do_not_diverge() {
    let static_get_instance_set =
        "class C { static get x(): number { return 1; } set x(value: string) {} }";
    assert!(
        !codes(static_get_instance_set).contains(&"BAMTS-W011"),
        "static and instance accessors are independent and must not be compared"
    );

    let static_get_static_set_divergent =
        "class C { static get x(): number { return 1; } static set x(value: string) {} }";
    assert!(
        codes(static_get_static_set_divergent).contains(&"BAMTS-W011"),
        "same-staticness divergent accessor pairs must still report divergence"
    );
}

#[test]
fn every_single_file_rule_has_a_trigger_and_high_risk_near_miss() {
    let cases = [
        (
            "BAMTS-W008",
            "interface D {[key: string]: number} declare const d:D; declare const k:string; const n=d[k];",
            "const colors: Record<'red', number>={red:1}; const n=colors['red'];",
        ),
        (
            "BAMTS-W009",
            "const o: {p?: number} = {p: undefined};",
            "const o: {p?: number | undefined} = {p: undefined};",
        ),
        ("BAMTS-W010", "const f = obj.method; f();", "obj.method();"),
        (
            "BAMTS-W011",
            "class C { get x(): number {return 1} set x(v: string | number) {} }",
            "class C { get x(): number {return 1} set x(v: number) {} }",
        ),
        (
            "BAMTS-W012",
            "const m={x:1}; const r:{readonly x:number}=m; m.x=2;",
            "const m={x:1}; const r:{readonly x:number}=m; publishReadonly(m); m.x=2;",
        ),
        (
            "BAMTS-W013",
            "const f: (x:number,y:string)=>void = () => {};",
            "const f: (x:number,y:string)=>void = (x,y) => {};",
        ),
        (
            "BAMTS-W014",
            "const f: () => void = () => 42;",
            "const f: () => void = () => { consume(42); };",
        ),
        (
            "BAMTS-W015",
            "const ks = Object.keys(x) as (keyof typeof x)[];",
            "const ks = Object.keys(x);",
        ),
        (
            "BAMTS-W016",
            "interface D {[key:string]: number} declare const d:D; d.username;",
            "interface D {[key:string]: number} declare const d:D; d['username'];",
        ),
        (
            "BAMTS-W018",
            "function f(value) { return value; }",
            "function f(value: unknown) { return value; }",
        ),
        (
            "BAMTS-W019",
            "const user = value as User;",
            "if (isUser(value)) { const user: User = value; }",
        ),
        (
            "BAMTS-W038",
            "class B { constructor(){ this.init() } init(){} }",
            "class B { constructor(){ initializeDirectly() } init(){} }",
        ),
        (
            "BAMTS-W040",
            "class B { get data():number{return 1} } class D extends B { data = 1; }",
            "class B { get data():number{return 1} } class D extends B { declare data:number; }",
        ),
        (
            "BAMTS-W041",
            "class B { run(){} } class D extends B { run(){} }",
            "class B { run(){} } class D extends B { override run(){} }",
        ),
        (
            "BAMTS-W045",
            "enum E { A } let e:E=E.A; let n:number=e;",
            "enum E { A } const e=E.A;",
        ),
        (
            "BAMTS-W048",
            "enum E { A } const name=E[E.A];",
            "enum E { A } const value=E.A;",
        ),
        (
            "BAMTS-W063",
            "type S={kind:'a'}|{kind:'b'}; declare const s:S; switch (s.kind) { case 'a': break; }",
            "type S={kind:'a'}|{kind:'b'}; declare const s:S; switch (s.kind) { case 'a': break; case 'b': break; }",
        ),
        ("BAMTS-W071", "(42).toString(1);", "(42).toString(36);"),
        (
            "BAMTS-W072",
            "Object.keys({ b: 1, \"2\": 2 });",
            "Object.keys({ b: 1, \"2\": 2 }).sort();",
        ),
        (
            "BAMTS-W073",
            "JSON.stringify(10n);",
            "JSON.stringify(10n, (_key, value) => typeof value === 'bigint' ? String(value) : value);",
        ),
        (
            "BAMTS-W074",
            "const user: User = JSON.parse(text);",
            "const raw: unknown = JSON.parse(text);",
        ),
        (
            "BAMTS-W075",
            "[10, 2, 5].sort();",
            "[10, 2, 5].sort((a,b)=>a-b);",
        ),
        ("BAMTS-W076", "\"0\" == false;", "\"0\" === String(false);"),
        (
            "BAMTS-W077",
            "\"key_\" + Object.create(null);",
            "\"key_\" + String(Object.create(null));",
        ),
        (
            "BAMTS-W078",
            "`ID: ${Symbol('x')}`;",
            "tag`ID: ${Symbol('x')}`;",
        ),
        (
            "BAMTS-W080",
            "const tagged = { [Symbol.toStringTag]: 123 };",
            "const tagged = { [Symbol.toStringTag]: 'Widget' };",
        ),
        (
            "BAMTS-W081",
            "class B { get data():number{return 1} } class D extends B { data:number; }",
            "class B { get data():number{return 1} } class D extends B { declare data:number; }",
        ),
    ];
    for (code, trigger, safe) in cases {
        assert!(
            codes(trigger).contains(&code),
            "{code} did not fire for {trigger}"
        );
        assert!(
            !codes(safe).contains(&code),
            "{code} fired for near miss {safe}"
        );
    }
}

#[test]
fn program_rules_use_resolved_edges_and_type_value_origins() {
    let levels = LintTable::new(LintProfile::Pedantic);
    for (code, from, to, safe_from, safe_to) in [
        (
            "BAMTS-W028",
            "import { make } from './types.js'; export const value = make();",
            "export const make = () => ({x:1});",
            "export const value: {x:number} = {x:1};",
            "export const make = () => ({x:1});",
        ),
        (
            "BAMTS-W031",
            "import { User } from './types.js'; let user: User;",
            "export interface User { id:number }",
            "import { User } from './types.js'; new User();",
            "export class User { id=1 }",
        ),
        (
            "BAMTS-W032",
            "export { User } from './types.js';",
            "export interface User { id:number }",
            "export { User } from './types.js';",
            "export class User { id=1 }",
        ),
    ] {
        let files = [
            parsed(0, from, ScriptKind::TypeScript),
            parsed(1, to, ScriptKind::TypeScript),
        ];
        let edge = [ResolvedModuleEdge {
            from: SourceId::new(0),
            specifier: files[0].product().statements()[0].id(),
            to: SourceId::new(1),
        }];
        let result = check_program(
            ProgramCheckInput {
                files: &files,
                edges: &edge,
            },
            &levels,
        );
        assert!(
            result
                .diagnostics()
                .iter()
                .any(|diagnostic| diagnostic.code().as_str() == code),
            "{code} did not fire"
        );

        let safe_files = [
            parsed(0, safe_from, ScriptKind::TypeScript),
            parsed(1, safe_to, ScriptKind::TypeScript),
        ];
        let safe = check_program(
            ProgramCheckInput {
                files: &safe_files,
                edges: &[ResolvedModuleEdge {
                    from: SourceId::new(0),
                    specifier: safe_files[0].product().statements()[0].id(),
                    to: SourceId::new(1),
                }],
            },
            &levels,
        );
        assert!(
            safe.diagnostics()
                .iter()
                .all(|diagnostic| diagnostic.code().as_str() != code),
            "{code} fired for the dual-namespace or local-inference near miss"
        );
    }
}

#[test]
fn javascript_only_keeps_spec_footguns_as_warnings() {
    let parsed = parsed(
        0,
        "(42).toString(1); const x = value as User;",
        ScriptKind::JavaScript,
    );
    let result = check_with_lints(&parsed, &LintTable::new(LintProfile::Pedantic));
    assert!(result.diagnostics().iter().any(|diagnostic| {
        diagnostic.code().as_str() == "BAMTS-W071" && diagnostic.is_warning()
    }));
    assert!(
        result
            .diagnostics()
            .iter()
            .all(|diagnostic| diagnostic.code().as_str() != "BAMTS-W019")
    );
}

#[test]
fn user_shadow_of_module_global_is_not_treated_as_commonjs() {
    // In a CommonJS environment `module` is an intrinsic. A user-declared
    // `const module = ...` shadows it, so `module.exports.x = 1` must NOT
    // be classified as a CommonJS export — otherwise W037/W086 fire falsely.
    let files = [
        parsed(
            0,
            "const module = { exports: {} }; module.exports.x = 1;",
            ScriptKind::JavaScript,
        ),
        parsed(1, "export const y = 1;", ScriptKind::TypeScript),
    ];
    let edge = [ResolvedModuleEdge {
        from: SourceId::new(0),
        specifier: files[0].product().statements()[0].id(),
        to: SourceId::new(1),
    }];
    let result = check_program_with_options(
        ProgramCheckInput {
            files: &files,
            edges: &edge,
        },
        &LintTable::new(LintProfile::Pedantic),
        ProgramCheckOptions::commonjs(),
    );
    assert!(
        !result
            .diagnostics()
            .iter()
            .any(|diagnostic| diagnostic.code().as_str() == "BAMTS-W086"),
        "a user-shadowed `module` must not be treated as the CommonJS global"
    );
}

#[test]
fn sorted_object_keys_inside_loop_is_not_flagged_w072() {
    let source = "for (const _ of xs) { Object.keys({ b: 1, \"2\": 2 }).sort(); }";
    assert!(
        !codes(source).contains(&"BAMTS-W072"),
        "Object.keys(...).sort() inside a loop must not be flagged when keys are sorted"
    );
}

#[test]
fn detached_method_inside_try_block_is_detected_w010() {
    let source = "try { const f = obj.method; f(); } catch (e) {}";
    assert!(
        codes(source).contains(&"BAMTS-W010"),
        "a detached method call inside a try block must be detected by the call-collection walk"
    );
}
