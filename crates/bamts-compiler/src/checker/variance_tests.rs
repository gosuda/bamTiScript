use std::sync::Arc;
use std::time::Instant;

use super::{
    ARGUMENT_NOT_ASSIGNABLE, CANNOT_FIND_TYPE, ProgramCheckInput, TYPE_NOT_ASSIGNABLE,
    check_program, check_source,
};
use crate::lint::{LintProfile, LintTable};
use crate::parser::parse;
use crate::scanner::scan;
use crate::source::{ScriptKind, SourceId, SourceText};

fn checker_codes(source: &str) -> Vec<String> {
    let scanned = scan(
        SourceId::new(0),
        ScriptKind::TypeScript,
        Arc::new(SourceText::new(source).expect("test source fits")),
    );
    let parsed = parse(scanned);
    assert!(
        parsed.diagnostics().is_empty(),
        "unexpected parse diagnostics: {:?}",
        parsed.diagnostics()
    );
    let checked = check_source(parsed.product());
    checked
        .diagnostics()
        .iter()
        .filter(|diag| diag.code().as_str().starts_with("BAMTS-C"))
        .map(|diag| diag.code().as_str().to_owned())
        .collect()
}

#[test]
fn matching_keyof_sink_alias_inference_flips_variance_to_covariant() {
    let codes = checker_codes(
        "type KeySink<T> = (key: keyof T) => void;
         declare function choose<T>(a: KeySink<T>, b: KeySink<T>): T;
         declare const narrow: KeySink<{ a: number }>;
         declare const wide: KeySink<{ a: number; b: number }>;
         const accepted: { a: number } = choose(narrow, wide);
         const accepted_reversed: { a: number } = choose(wide, narrow);
         const rejected: { a: number; b: number } = choose(narrow, wide);",
    );
    assert_eq!(codes, vec![TYPE_NOT_ASSIGNABLE.as_str()]);
}

#[test]
fn matching_keyof_return_alias_inference_flips_variance_to_contravariant() {
    let codes = checker_codes(
        "type KeySource<T> = () => keyof T;
         declare function choose<T>(a: KeySource<T>, b: KeySource<T>): T;
         declare const narrow: KeySource<{ a: number }>;
         declare const wide: KeySource<{ a: number; b: number }>;
         const accepted: { a: number; b: number } = choose(narrow, wide);
         const accepted_reversed: { a: number; b: number } = choose(wide, narrow);",
    );
    assert!(codes.is_empty(), "unexpected diagnostics: {codes:?}");
}

#[test]
fn matching_record_key_alias_inference_flips_key_variance_to_contravariant() {
    let codes = checker_codes(
        "type Dict<K extends string> = Record<K, number>;
         declare function choose<K extends string>(a: Dict<K>, b: Dict<K>): K;
         declare const ab: Dict<\"a\" | \"b\">;
         declare const a: Dict<\"a\">;
         const accepted: \"a\" = choose(ab, a);
         const accepted_reversed: \"a\" = choose(a, ab);",
    );
    assert!(codes.is_empty(), "unexpected diagnostics: {codes:?}");
}

#[test]
fn matching_diamond_alias_inference_memoizes_nested_variance_tallies() {
    let mut source = String::from(
        "type A0<T> = (x: T) => void;\n\
         type B0<T> = (x: T) => void;\n",
    );
    for level in 1..=24 {
        let prev = level - 1;
        source.push_str(&format!(
            "type A{level}<T> = [A{prev}<T>, B{prev}<T>];\n\
             type B{level}<T> = [A{prev}<T>, B{prev}<T>];\n"
        ));
    }
    source.push_str(
        "declare function choose<T>(a: A24<T>, b: A24<T>): T;\n\
         declare const many: A24<number>;\n\
         declare const one: A24<1>;\n\
         const accepted: 1 = choose(many, one);\n\
         const rejected: \"no\" = choose(many, one);\n",
    );

    let started = Instant::now();
    let codes = checker_codes(&source);
    assert!(
        started.elapsed().as_secs() < 5,
        "diamond alias variance tallying took {:?}",
        started.elapsed()
    );
    assert_eq!(codes, vec![TYPE_NOT_ASSIGNABLE.as_str()]);
}

#[test]
fn conditional_variance_pass_preserves_missing_type_diagnostics_from_later_declarations() {
    let codes = checker_codes(
        "type Outer<T> = T extends unknown ? Bad : never;
         type Bad = Missing;",
    );
    assert_eq!(codes, vec![CANNOT_FIND_TYPE.as_str()]);
}

#[test]
fn conditional_variance_pass_preserves_transitive_merged_interface_and_constraint_diagnostics() {
    let codes = checker_codes(
        "type Outer<T> = T extends (infer U) ? [U, { nested: Mid }] : never;
         type Box<X extends number> = X;
         interface Mid { ok: number; }
         interface Mid { bad: Helper; }
         type Helper = [Missing, Box<string>];",
    );
    assert_eq!(
        codes,
        vec![CANNOT_FIND_TYPE.as_str(), ARGUMENT_NOT_ASSIGNABLE.as_str()]
    );
}

#[test]
fn conditional_variance_pass_respects_ts_expect_error_on_later_declarations() {
    let codes = checker_codes(
        "type Outer<T> = T extends unknown ? Bad : never;
         // @ts-expect-error -- testing preserved diagnostic consumption
         type Bad = Missing;",
    );
    assert!(codes.is_empty(), "unexpected diagnostics: {codes:?}");
}

#[test]
fn conditional_variance_pass_preserves_diagnostics_in_program_check() {
    let parsed = parse(scan(
        SourceId::new(0),
        ScriptKind::TypeScript,
        Arc::new(
            SourceText::new(
                "export type Outer<T> = T extends unknown ? Bad : never;\n\
                 export type Bad = Missing;",
            )
            .expect("test source fits"),
        ),
    ));
    let files = [parsed];
    let checked = check_program(
        ProgramCheckInput {
            files: &files,
            edges: &[],
        },
        &LintTable::new(LintProfile::Default),
    );
    let codes: Vec<String> = checked
        .diagnostics()
        .iter()
        .filter(|diag| diag.code().as_str().starts_with("BAMTS-C"))
        .map(|diag| diag.code().as_str().to_owned())
        .collect();
    assert_eq!(codes, vec![CANNOT_FIND_TYPE.as_str()]);
}

#[test]
fn matching_interface_consumer_wrapper_composes_double_flip_to_covariant() {
    let codes = checker_codes(
        "interface Consumer<X> { consume: (value: X) => void; }
         type Wrapped<T> = Consumer<(value: T) => void>;
         declare function choose<T>(a: Wrapped<T>, b: Wrapped<T>): T;
         declare const wide: Wrapped<number>;
         declare const narrow: Wrapped<1>;
         const accepted: number = choose(wide, narrow);
         const accepted_reversed: number = choose(narrow, wide);
         const rejected: 1 = choose(wide, narrow);",
    );
    assert_eq!(codes, vec![TYPE_NOT_ASSIGNABLE.as_str()]);
}

#[test]
fn matching_callback_taking_contravariant_interface_or_class_flips_to_covariant() {
    let codes = checker_codes(
        "interface Sink<T> { run: (x: T) => void; }
         type Wrapped<T> = (sink: Sink<T>) => void;
         declare function choose<T>(a: Wrapped<T>, b: Wrapped<T>): T;
         declare const wide: Wrapped<number>;
         declare const narrow: Wrapped<1>;
         const accepted: number = choose(wide, narrow);
         const accepted_reversed: number = choose(narrow, wide);
         const rejected: 1 = choose(wide, narrow);

         class ClassSink<U> { fnProp!: (x: U) => void; }
         type ClassWrapped<T> = (sink: ClassSink<T>) => void;
         declare function chooseClass<T>(a: ClassWrapped<T>, b: ClassWrapped<T>): T;
         declare const cWide: ClassWrapped<number>;
         declare const cNarrow: ClassWrapped<1>;
         const cAccepted: number = chooseClass(cWide, cNarrow);
         const cRejected: 1 = chooseClass(cWide, cNarrow);",
    );
    assert_eq!(
        codes,
        vec![TYPE_NOT_ASSIGNABLE.as_str(), TYPE_NOT_ASSIGNABLE.as_str()]
    );
}

#[test]
fn matching_conditional_nested_inside_object_signature_and_reference_preserves_variance() {
    let codes = checker_codes(
        "type Handler<T> = { run: T extends number ? (x: T) => void : never };
         declare function choose<T>(a: Handler<T>, b: Handler<T>): T;
         declare const many: Handler<number>;
         declare const one: Handler<1>;
         const accepted: 1 = choose(many, one);
         const accepted_reversed: 1 = choose(one, many);
         const rejected: \"bad\" = choose(many, one);

         interface Consumer<X> { consume: (x: X) => void; }
         type RefCond<T> = Consumer<T extends number ? T : never>;
         declare function chooseRef<T>(a: RefCond<T>, b: RefCond<T>): T;
         declare const rMany: RefCond<number>;
         declare const rOne: RefCond<1>;
         const rAccepted: 1 = chooseRef(rMany, rOne);
         const rRejected: \"bad\" = chooseRef(rMany, rOne);",
    );
    assert_eq!(
        codes,
        vec![TYPE_NOT_ASSIGNABLE.as_str(), TYPE_NOT_ASSIGNABLE.as_str()]
    );
}

#[test]
fn nested_conditional_property_preserves_forward_declaration_diagnostics() {
    let codes = checker_codes(
        "type Outer<T> = { run: T extends unknown ? Bad : never };
         type Bad = Missing;",
    );
    assert_eq!(codes, vec![CANNOT_FIND_TYPE.as_str()]);
}

#[test]
fn many_conditional_aliases_recover_in_subquadratic_time() {
    let mut source = String::new();
    for idx in 0..400 {
        source.push_str(&format!(
            "type C{idx}<T> = T extends unknown ? [T, number] : never;\n"
        ));
    }
    let started = Instant::now();
    let codes = checker_codes(&source);
    assert!(
        started.elapsed().as_secs() < 5,
        "400 conditional aliases took {:?}",
        started.elapsed()
    );
    assert!(codes.is_empty(), "unexpected diagnostics: {codes:?}");
}
