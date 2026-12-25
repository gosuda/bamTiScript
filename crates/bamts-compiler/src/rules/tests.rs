use super::analyze;
use crate::{
    diagnostic::DiagnosticSeverity,
    lint::{LintLevel, LintOverride, LintProfile, LintTable, rule_by_code},
    parser, scanner,
    source::{ScriptKind, SourceId, SourceText},
};
use std::sync::Arc;

fn codes(source: &str, kind: ScriptKind) -> Vec<&'static str> {
    let parsed = parser::parse(scanner::scan(
        SourceId::new(0),
        kind,
        Arc::new(SourceText::new(source).expect("test source fits the per-file budget")),
    ));
    let mut levels = LintTable::new(LintProfile::Pedantic);
    levels
        .apply_cli(["BAMTS-W033", "BAMTS-W034"].into_iter().map(|code| {
            LintOverride::rule(
                rule_by_code(code).expect("test rule is registered").id(),
                LintLevel::Warn,
                "syntax rule test",
            )
        }))
        .expect("test overrides cannot lower forbid rules");
    analyze(parsed.product(), &levels)
        .iter()
        .map(|diagnostic| diagnostic.code().as_str())
        .collect()
}

fn fires(code: &str, trigger: &str, safe: &str) {
    assert!(
        codes(trigger, ScriptKind::TypeScript).contains(&code),
        "{code} did not fire for {trigger:?}"
    );
    assert!(
        !codes(safe, ScriptKind::TypeScript).contains(&code),
        "{code} fired for {safe:?}"
    );
}

macro_rules! rule_test {
    ($name:ident, $code:literal, $trigger:literal, $safe:literal) => {
        #[test]
        fn $name() {
            fires($code, $trigger, $safe);
        }
    };
}

rule_test!(
    w017_explicit_any,
    "BAMTS-W017",
    "let value: any = 1; value;",
    "let value: unknown = 1; value;"
);
rule_test!(
    w020_double_assertion,
    "BAMTS-W020",
    "value as unknown as number;",
    "value as number;"
);
rule_test!(w021_non_null, "BAMTS-W021", "value!.name;", "value.name;");
rule_test!(
    w022_definite_assignment,
    "BAMTS-W022",
    "class C { value!: string; }",
    "class C { value: string = ''; }"
);
rule_test!(
    w023_suppression,
    "BAMTS-W023",
    "// @ts-ignore\nvalue;",
    "// ordinary comment\nvalue;"
);
rule_test!(
    w024_runtime_namespace,
    "BAMTS-W024",
    "namespace N { export const x = 1; }",
    "namespace N { export interface X {} }"
);
rule_test!(
    w025_parameter_property,
    "BAMTS-W025",
    "class C { constructor(public x: number) {} }",
    "class C { constructor(x: number) {} }"
);
rule_test!(
    w026_decorator,
    "BAMTS-W026",
    "@sealed class C {}",
    "class C {}"
);
rule_test!(
    w027_angle_assertion,
    "BAMTS-W027",
    "const n = <number>value; n;",
    "const n = value as number; n;"
);
rule_test!(
    w030_import_equals,
    "BAMTS-W030",
    "import fs = require('fs'); fs;",
    "import * as fs from 'fs'; fs;"
);
rule_test!(
    w033_commonjs_esm,
    "BAMTS-W033",
    "export const x = require('x');",
    "const x = require('x'); x;"
);
rule_test!(
    w034_implicit_script,
    "BAMTS-W034",
    "const x = 1; x;",
    "export const x = 1;"
);
rule_test!(
    w036_extensionless_import,
    "BAMTS-W036",
    "import { x } from './util'; x;",
    "import { x } from './util.js'; x;"
);
rule_test!(
    w039_uninitialized_field,
    "BAMTS-W039",
    "class C { value: string; }",
    "class C { value: string = ''; }"
);
rule_test!(
    w042_private_field,
    "BAMTS-W042",
    "class C { private value = 1; }",
    "class C { #value = 1; }"
);
rule_test!(
    w043_runtime_enum,
    "BAMTS-W043",
    "enum Color { Red }",
    "const enum Color { Red }"
);
rule_test!(
    w044_const_enum,
    "BAMTS-W044",
    "const enum Code { Ok = 200 }",
    "enum Code { Ok = 200 }"
);
rule_test!(
    w046_heterogeneous_enum,
    "BAMTS-W046",
    "enum Answer { No = 0, Yes = 'YES' }",
    "enum Answer { No = 0, Yes = 1 }"
);
rule_test!(
    w047_computed_enum,
    "BAMTS-W047",
    "enum E { X = getValue() }",
    "enum E { X = 1 }"
);
rule_test!(
    w049_interface_merge,
    "BAMTS-W049",
    "interface Box { x: number } interface Box { y: number }",
    "interface Box { x: number } interface Bag { y: number }"
);
rule_test!(
    w050_namespace_value_merge,
    "BAMTS-W050",
    "function f() {} namespace f { export const x = 1; }",
    "function f() {} namespace helpers { export const x = 1; }"
);
rule_test!(
    w051_global_augmentation,
    "BAMTS-W051",
    "declare global { interface Window { x: number } }",
    "declare namespace Local { interface X {} }"
);
rule_test!(
    w052_module_augmentation,
    "BAMTS-W052",
    "declare module 'lib' { interface X { y: number } }",
    "namespace lib { interface X { y: number } }"
);
rule_test!(
    w053_ambient_value,
    "BAMTS-W053",
    "declare const injected: string;",
    "declare interface Injected { value: string }"
);
rule_test!(
    w068_unused_label,
    "BAMTS-W068",
    "outer: while (true) { break; }",
    "outer: while (true) { break outer; }"
);
rule_test!(
    w069_unused_local,
    "BAMTS-W069",
    "function f() { const x = 1; } f();",
    "function f() { const x = 1; return x; } f();"
);
rule_test!(
    w069_exported_binding_crosses_the_module_boundary,
    "BAMTS-W069",
    "const x = 1;",
    "export const x = 1;"
);
rule_test!(
    w069_property_read_does_not_mark_next_binding_exported,
    "BAMTS-W069",
    "const settings = { export: true }\nconst enabled = settings.export\nconst unused = 1\nexport { enabled }",
    "export const kept = 1;"
);
rule_test!(
    w069_namespace_exports_cross_the_module_boundary,
    "BAMTS-W069",
    "export namespace Settings { const unused = true; }",
    "export namespace Settings { export const enabled = true; }"
);
rule_test!(
    w069_nested_namespace_exports_cross_the_module_boundary,
    "BAMTS-W069",
    "namespace Settings { namespace Flags { const unused = true; } }",
    "namespace Settings { export namespace Flags { export const enabled = true; } }"
);
rule_test!(
    w069_declare_namespace_exports_cross_the_module_boundary,
    "BAMTS-W069",
    "declare namespace API { const unused: number; }",
    "declare namespace API { export const value: number; }"
);
rule_test!(
    w069_declare_module_exports_cross_the_module_boundary,
    "BAMTS-W069",
    "declare module \"pkg\" { const unused: number; }",
    "declare module \"pkg\" { export const value: number; }"
);
rule_test!(
    w070_unused_parameter,
    "BAMTS-W070",
    "function f(value: number) { return 1; } f(1);",
    "function f(value: number) { return value; } f(1);"
);
rule_test!(
    w079_nan_comparison,
    "BAMTS-W079",
    "if (value === NaN) {}",
    "if (Number.isNaN(value)) {}"
);

#[test]
fn w029_jsx_transform_requires_react_source_kind() {
    assert!(codes("const el = <Widget />;", ScriptKind::TypeScriptReact).contains(&"BAMTS-W029"));
    assert!(!codes("const n = value as number;", ScriptKind::TypeScript).contains(&"BAMTS-W029"));
    assert!(!codes("if (a < b) {}", ScriptKind::TypeScriptReact).contains(&"BAMTS-W029"));
}

#[test]
fn javascript_is_limited_to_footgun_and_hygiene_warnings() {
    let diagnostics = codes("let value: any; value === NaN;", ScriptKind::JavaScript);
    assert!(diagnostics.contains(&"BAMTS-W079"));
    assert!(!diagnostics.contains(&"BAMTS-W017"));
}

#[test]
fn double_assertion_does_not_cross_expression_boundaries() {
    let diagnostics = codes(
        "const a = value as unknown; const b = other as string;",
        ScriptKind::TypeScript,
    );
    assert!(!diagnostics.contains(&"BAMTS-W020"));
}

#[test]
fn typed_local_inside_method_is_not_a_class_field() {
    let diagnostics = codes(
        "class C { method() { let value: string; value = ''; } }",
        ScriptKind::TypeScript,
    );
    assert!(!diagnostics.contains(&"BAMTS-W039"));
}

#[test]
fn strict_denies_runtime_enum_but_keeps_const_enum_as_a_warning() {
    let parsed = parser::parse(scanner::scan(
        SourceId::new(0),
        ScriptKind::TypeScript,
        Arc::new(
            SourceText::new("enum Runtime { Value } const enum Inlined { Value }")
                .expect("test source fits the per-file budget"),
        ),
    ));
    let diagnostics = analyze(parsed.product(), &LintTable::new(LintProfile::Strict));
    let runtime = diagnostics
        .iter()
        .find(|diagnostic| diagnostic.code().as_str() == "BAMTS-W043")
        .expect("runtime enum must be diagnosed");
    let inlined = diagnostics
        .iter()
        .find(|diagnostic| diagnostic.code().as_str() == "BAMTS-W044")
        .expect("const enum must be diagnosed");
    assert_eq!(runtime.severity(), DiagnosticSeverity::Error);
    assert_eq!(inlined.severity(), DiagnosticSeverity::Warning);
}

rule_test!(
    w059_mutable_array_function,
    "BAMTS-W059",
    "function f(xs: number[]) { return xs; }",
    "function f(xs: readonly number[]) { return xs; }"
);

rule_test!(
    w059_mutable_array_arrow,
    "BAMTS-W059",
    "const f = (xs: number[]) => xs;",
    "const f = (value: number) => value;"
);

rule_test!(
    w059_mutable_array_constructor,
    "BAMTS-W059",
    "class C { constructor(xs: number[]) {} }",
    "class C { constructor(value: number) {} }"
);

#[test]
fn arrow_signature_rejects_javascript_type_syntax() {
    let diagnostics = codes("const f = (x: number) => x;", ScriptKind::JavaScript);
    assert!(
        diagnostics.contains(&"BAMTS-W085"),
        "BAMTS-W085 must flag TypeScript-only parameter syntax on arrow functions in JavaScript"
    );
}

#[test]
fn w065_switch_returning_from_every_case_is_not_flagged() {
    let source = "function f(x: 1 | 2) { switch (x) { case 1: return 'a'; default: return 'b'; } }";
    assert!(
        !codes(source, ScriptKind::TypeScript).contains(&"BAMTS-W065"),
        "a function that returns from every switch case must not be flagged as missing a return"
    );
}

#[test]
fn w065_switch_grouped_empty_case_labels_are_not_flagged() {
    // `case 1:` has an empty consequent and falls through to `case 2:`.
    // Every reachable path returns, so W065 must not fire. The prior
    // implementation treated the empty consequent as a path that completes
    // normally, producing a false "missing return".
    let source = "function f(x: 1 | 2 | 3): string {\n  switch (x) {\n    case 1:\n    case 2:\n      return 'a';\n    default:\n      return 'b';\n  }\n}";
    assert!(
        !codes(source, ScriptKind::TypeScript).contains(&"BAMTS-W065"),
        "a function whose only empty case label falls through to a returning case must not be flagged as missing a return"
    );
}

#[test]
fn w085_fires_in_jsx_attribute_value() {
    assert!(
        codes(
            "<Foo onClick={(x: number) => x} />",
            ScriptKind::JavaScriptReact,
        )
        .contains(&"BAMTS-W085"),
        "BAMTS-W085 must fire for TypeScript-only arrow parameter syntax in a JSX attribute",
    );
}

#[test]
fn w085_fires_in_jsx_child_expression() {
    assert!(
        codes(
            "<Foo>{(x: number) => x}</Foo>;",
            ScriptKind::JavaScriptReact,
        )
        .contains(&"BAMTS-W085"),
        "BAMTS-W085 must fire for TypeScript-only arrow parameter syntax in a JSX child",
    );
}

#[test]
fn w085_fires_in_jsx_fragment_child() {
    assert!(
        codes("<>{(x: number) => x}</>;", ScriptKind::JavaScriptReact,).contains(&"BAMTS-W085"),
        "BAMTS-W085 must fire for TypeScript-only arrow parameter syntax in a JSX fragment",
    );
}

#[test]
fn w085_fires_in_jsx_spread_attribute() {
    assert!(
        codes(
            "<Foo {...((x: number) => x)} />",
            ScriptKind::JavaScriptReact,
        )
        .contains(&"BAMTS-W085"),
        "BAMTS-W085 must fire for TypeScript-only arrow parameter syntax in a JSX spread attribute",
    );
}

#[test]
fn w085_does_not_fire_in_tsx() {
    assert!(
        !codes(
            "<Foo onClick={(x: number) => x} />",
            ScriptKind::TypeScriptReact,
        )
        .contains(&"BAMTS-W085"),
        "BAMTS-W085 must not fire for TypeScript-only syntax in TSX",
    );
    assert!(
        !codes("<>{x as number}</>;", ScriptKind::TypeScriptReact).contains(&"BAMTS-W085"),
        "BAMTS-W085 must not fire for `as` assertions in TSX",
    );
}

#[test]
fn w087_debugger_in_jsx_attribute() {
    let diagnostics = codes(
        "<Foo onClick={() => { debugger; }} />",
        ScriptKind::TypeScriptReact,
    );
    assert!(
        diagnostics.contains(&"BAMTS-W087"),
        "BAMTS-W087 must fire for a debugger statement inside a JSX attribute arrow body",
    );
}

#[test]
fn w064_six_parameter_arrow_in_jsx_attribute() {
    let diagnostics = codes(
        "<Foo onClick={(a,b,c,d,e,f) => a} />",
        ScriptKind::TypeScriptReact,
    );
    assert!(
        diagnostics.contains(&"BAMTS-W064"),
        "BAMTS-W064 must fire for a six-parameter arrow inside a JSX attribute",
    );
}

#[test]
fn jsx_names_and_text_are_not_traversed_as_expressions() {
    let diagnostics = codes(
        "const el = <My.Component ns:attr=\"value\">text</My.Component>;",
        ScriptKind::TypeScriptReact,
    );
    assert!(
        !diagnostics.contains(&"BAMTS-W085"),
        "JSX names and text must not trigger TypeScript-only syntax rules",
    );
    assert!(
        !diagnostics.contains(&"BAMTS-W064"),
        "JSX names and text must not trigger the long-parameter-list rule",
    );
    assert!(
        !diagnostics.contains(&"BAMTS-W087"),
        "JSX names and text must not trigger the no-debugger rule",
    );
}

#[test]
fn jsx_expressions_are_visited_exactly_once() {
    let attribute = codes(
        "<Foo onClick={(a,b,c,d,e,f) => a} />",
        ScriptKind::TypeScriptReact,
    );
    assert_eq!(
        attribute.iter().filter(|c| **c == "BAMTS-W064").count(),
        1,
        "a single arrow attribute must produce exactly one W064",
    );

    let nested = codes(
        "<Foo>{<Bar onClick={(a,b,c,d,e,f) => a} />}</Foo>;",
        ScriptKind::TypeScriptReact,
    );
    assert_eq!(
        nested.iter().filter(|c| **c == "BAMTS-W064").count(),
        1,
        "a nested JSX element inside a child expression must produce exactly one W064",
    );

    let js = codes(
        "<Foo {...((x: number) => x)} />",
        ScriptKind::JavaScriptReact,
    );
    assert_eq!(
        js.iter().filter(|c| **c == "BAMTS-W085").count(),
        1,
        "a single spread expression must produce exactly one W085",
    );
}
#[test]
fn w065_suppressed_when_return_type_admits_absence() {
    let no_warn = [
        "function f(x: boolean): number | undefined { if (x) return 1; }",
        "function f(x: boolean): undefined | number { if (x) return 1; }",
        "function f(x: boolean): void { if (x) return 1; }",
        "function f(x: boolean): any { if (x) return 1; }",
        "function f(x: boolean): unknown { if (x) return 1; }",
        "function f(x: boolean): (number | undefined) { if (x) return 1; }",
        "function f(x: boolean): number | any { if (x) return 1; }",
    ];
    for source in no_warn {
        assert!(
            !codes(source, ScriptKind::TypeScript).contains(&"BAMTS-W065"),
            "W065 must not fire when the return type admits absence: {source:?}"
        );
    }
    assert!(
        codes(
            "function f(x: boolean): number { if (x) return 1; }",
            ScriptKind::TypeScript,
        )
        .contains(&"BAMTS-W065"),
        "W065 must fire for a non-optional return type"
    );
    assert!(
        codes(
            "function f(x: boolean) { if (x) return 1; }",
            ScriptKind::TypeScript,
        )
        .contains(&"BAMTS-W065"),
        "W065 must fire when no return type is declared"
    );
}
