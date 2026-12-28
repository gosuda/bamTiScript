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
fn conditional_callback_in_either_branch_infers_the_common_input_in_both_orders() {
    let callback = "(arg: T) => void";
    for other in ["unknown", "any", "never"] {
        for (bound, yes, no) in [("number", callback, other), ("string", other, callback)] {
            let conditional = format!("T extends {bound} ? {yes} : {no}");
            for body in [format!("{{ run: {conditional} }}"), conditional] {
                let declarations = format!(
                    "type Callback<T> = {body};
                     declare function choose<T>(a: Callback<T>, b: Callback<T>): T;
                     declare const many: Callback<number>;
                     declare const one: Callback<1>;"
                );
                let accepted = checker_codes(&format!(
                    "{declarations}
                     const forward: 1 = choose(many, one);
                     const reversed: 1 = choose(one, many);"
                ));
                assert!(accepted.is_empty(), "{body}: {accepted:?}");

                let rejected = checker_codes(&format!(
                    "{declarations}
                     const forward: 2 = choose(many, one);
                     const reversed: 2 = choose(one, many);"
                ));
                assert_eq!(
                    rejected,
                    vec![TYPE_NOT_ASSIGNABLE.as_str(), TYPE_NOT_ASSIGNABLE.as_str()],
                    "{body}"
                );
            }
        }
    }
}

thread_local! {
    pub(super) static DEEP_CONDITIONAL_VISITS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

#[test]
fn deep_variance_classifies_reference_chains_in_linear_work() {
    for depth in [1, 4, 8, 16] {
        let source = format!(
            "interface Box<X> {{ value: X }}
             type Chain<T> = {}T extends number ? T : never{};
             type Trigger = number;",
            "Box<".repeat(depth),
            ">".repeat(depth),
        );
        DEEP_CONDITIONAL_VISITS.set(0);
        let codes = checker_codes(&source);
        assert!(codes.is_empty(), "depth {depth}: {codes:?}");
        let wrappers_and_branches = depth + 3;
        let visits = DEEP_CONDITIONAL_VISITS.get();
        assert!(
            (depth..=wrappers_and_branches).contains(&visits),
            "depth {depth}: {visits} subtree classifications"
        );
    }
}

#[test]
fn deep_variance_reclassifies_same_source_id_after_reparse() {
    for input in ["T | never | T | never", "T extends number ? T : never"] {
        let declarations = format!(
            "type Handler<T> = {{
                 run: (arg: {input}) => void;
                 tag: string extends string ? string : never;
             }};
             declare function choose<T>(a: Handler<T>, b: Handler<T>): T;
             declare const many: Handler<number>;
             declare const one: Handler<1>;"
        );
        DEEP_CONDITIONAL_VISITS.set(0);
        let codes = checker_codes(&format!(
            "{declarations}
             const accepted: 1 = choose(many, one);"
        ));
        assert!(codes.is_empty(), "{input}: {codes:?}");
        assert!(DEEP_CONDITIONAL_VISITS.get() > 0, "{input}");
        let codes = checker_codes(&format!(
            "{declarations}
             const rejected: 2 = choose(one, many);"
        ));
        assert_eq!(codes, vec![TYPE_NOT_ASSIGNABLE.as_str()], "{input}");
    }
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

#[test]
fn matching_interface_method_wrapper_preserves_method_bivariance_in_both_orders() {
    let codes = checker_codes(
        "interface Listener<T> { on(value: T): void; }
         type Wrapped<T> = { listener: Listener<T> };
         declare function choose<T>(a: Wrapped<T>, b: Wrapped<T>): T;
         declare const w1: Wrapped<1>;
         declare const w2: Wrapped<2>;
         const accepted: 1 | 2 = choose(w1, w2);
         const accepted_reversed: 1 | 2 = choose(w2, w1);
         const rejected: 1 = choose(w1, w2);",
    );
    assert_eq!(codes, vec![TYPE_NOT_ASSIGNABLE.as_str()]);
}

#[test]
fn recursive_interface_cycle_inference_is_independent_of_seed_argument_order() {
    let codes = checker_codes(
        "interface Animal { kind: string; }
         interface Dog extends Animal { bark: boolean; }
         interface A<T> { take: (x: T) => void; link: (b: B<T>) => void; }
         interface B<T> { link: (a: A<T>) => void; }
         type Seed<T> = { a: A<T> };
         type Compare<T> = (b: B<T>) => void;
         declare function seedFirst<T>(seed: Seed<number>, a: Compare<T>, b: Compare<T>): T;
         declare function seedLast<T>(a: Compare<T>, b: Compare<T>, seed: Seed<number>): T;
         declare const seed: Seed<number>;
         declare const animalCmp: Compare<Animal>;
         declare const dogCmp: Compare<Dog>;
         const r1: Dog = seedFirst(seed, animalCmp, dogCmp);
         const r2: Dog = seedLast(animalCmp, dogCmp, seed);
         const bad1: \"no\" = seedFirst(seed, animalCmp, dogCmp);
         const bad2: \"no\" = seedLast(animalCmp, dogCmp, seed);",
    );
    assert_eq!(
        codes,
        vec![TYPE_NOT_ASSIGNABLE.as_str(), TYPE_NOT_ASSIGNABLE.as_str()]
    );
}

#[test]
fn generator_and_iterator_aliases_with_conditional_arguments_preserve_next_input_variance() {
    let source = "type Feed<T> = { gen: Generator<T extends unknown ? string : never, void, T> };
         type StrictCallback<T> = (value: T) => void;
         type Probe<U> = [Feed<U>, Feed<number>, StrictCallback<U>, StrictCallback<1>];";
    let parsed = parse(scan(
        SourceId::new(0),
        ScriptKind::TypeScript,
        Arc::new(SourceText::new(source).expect("test source fits")),
    ));
    let checked = check_source(parsed.product());
    let model = checked.product();
    let probe_sym = model
        .symbols()
        .iter()
        .enumerate()
        .find_map(|(idx, sym)| {
            (sym.name() == "Probe").then(|| super::SymbolId::new(u32::try_from(idx).unwrap()))
        })
        .expect("Probe exists");
    let u_sym = model.types().alias_type_parameters(probe_sym)[0];
    let probe_tpl = model
        .types()
        .alias_template_raw(probe_sym)
        .expect("Probe template");
    let super::Type::Tuple(shape) = model.types().get(probe_tpl).clone() else {
        panic!("expected tuple template");
    };
    let (feed_u, feed_number, cb_u, cb_one) = (
        shape.prefix[0],
        shape.prefix[1],
        shape.prefix[2],
        shape.prefix[3],
    );
    for pairs in [
        [(feed_u, feed_number), (cb_u, cb_one)],
        [(cb_u, cb_one), (feed_u, feed_number)],
    ] {
        let mut table = model.types().clone();
        let params = [super::InferenceParameter::new(u_sym)];
        let mut ctx = super::InferenceContext::new(&mut table, &params);
        ctx.infer_from_argument(pairs[0].0, pairs[0].1, 0);
        ctx.infer_from_argument(pairs[1].0, pairs[1].1, 1);
        let inferred = ctx.resolve();
        let picked = inferred.get(u_sym).expect("U inferred");
        assert_eq!(table.get(picked), &super::Type::NumberLiteral("1".into()));
    }

    let codes = checker_codes(
        "type AsyncFeed<T> = { gen: AsyncGenerator<T extends unknown ? string : never, void, T> };
         declare function bindAsync<T>(a: AsyncFeed<T>, check: (value: T) => void): T;
         declare const aMany: AsyncFeed<number>;
         declare const checkOne: (value: 1) => void;
         const aAccepted: 1 = bindAsync(aMany, checkOne);
         const aRejected: \"no\" = bindAsync(aMany, checkOne);

         type IterFeed<T> = { it: Iterator<T extends unknown ? string : never, (value: T) => void, unknown> };
         declare function chooseIter<T>(a: IterFeed<T>, b: IterFeed<T>): T;
         declare const iMany: IterFeed<number>;
         declare const iOne: IterFeed<1>;
         const iAccepted: 1 = chooseIter(iMany, iOne);
         const iAcceptedRev: 1 = chooseIter(iOne, iMany);
         const iRejected: \"no\" = chooseIter(iMany, iOne);",
    );
    assert_eq!(
        codes,
        vec![TYPE_NOT_ASSIGNABLE.as_str(), TYPE_NOT_ASSIGNABLE.as_str()]
    );
}

#[test]
fn matching_diamond_over_recursive_leaf_memoizes_acyclic_wrappers_in_linear_time() {
    let mut source = String::from(
        "type Tree<T> = { value: T; children: Tree<T>[] };\n\
         type A0<T> = Tree<T>;\n\
         type B0<T> = Tree<T>;\n",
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
         declare const wide: A24<number>;\n\
         declare const narrow: A24<1>;\n\
         const accepted: number = choose(wide, narrow);\n\
         const rejected: 1 = choose(wide, narrow);\n",
    );

    let started = Instant::now();
    let codes = checker_codes(&source);
    assert!(
        started.elapsed().as_secs() < 5,
        "diamond over recursive leaf took {:?}",
        started.elapsed()
    );
    assert_eq!(codes, vec![TYPE_NOT_ASSIGNABLE.as_str()]);
}

#[test]
fn mixed_method_and_function_property_interface_prioritizes_strict_contravariance() {
    let codes = checker_codes(
        "interface MixedListener<T> { on(value: T): void; strict: (value: T) => void; }
         type Wrapped<T> = { listener: MixedListener<T> };
         declare function choose<T>(a: Wrapped<T>, b: Wrapped<T>): T;
         declare const wide: Wrapped<number>;
         declare const narrow: Wrapped<1>;
         const r1: 1 = choose(wide, narrow);
         const r2: 1 = choose(narrow, wide);
         const bad: \"no\" = choose(wide, narrow);",
    );
    assert_eq!(codes, vec![TYPE_NOT_ASSIGNABLE.as_str()]);
}

#[test]
fn object_type_alias_methods_preserve_bivariance_directly_and_nested() {
    let codes = checker_codes(
        "type Listener<T> = { on(value: T): void };
         declare function choose<T>(a: Listener<T>, b: Listener<T>): T;
         declare const l1: Listener<1>;
         declare const l2: Listener<2>;
         const direct1: 1 | 2 = choose(l1, l2);
         const direct2: 1 | 2 = choose(l2, l1);
         const directBad: 1 = choose(l1, l2);

         type Nested<T> = { inner: Listener<T> };
         declare function chooseNested<T>(a: Nested<T>, b: Nested<T>): T;
         declare const n1: Nested<1>;
         declare const n2: Nested<2>;
         const nested1: 1 | 2 = chooseNested(n1, n2);
         const nested2: 1 | 2 = chooseNested(n2, n1);
         const nestedBad: 1 = chooseNested(n1, n2);",
    );
    assert_eq!(
        codes,
        vec![TYPE_NOT_ASSIGNABLE.as_str(), TYPE_NOT_ASSIGNABLE.as_str()]
    );
}

#[test]
fn conditional_variance_pass_recovers_diagnostics_inside_statement_blocks() {
    let codes = checker_codes(
        "{
             type Outer<T> = T extends unknown ? [Bad, Mid] : never;
             type Bad = MissingA;
             interface Mid { ok: number; }
             interface Mid { broken: MissingB; }
         }",
    );
    assert_eq!(
        codes,
        vec![CANNOT_FIND_TYPE.as_str(), CANNOT_FIND_TYPE.as_str()]
    );
}

#[test]
fn bivariant_listeners_with_strict_callback_infer_union_satisfying_strict_bound() {
    let codes = checker_codes(
        "interface Listener<T> { on(value: T): void; }
         type Wrapped<T> = { listener: Listener<T> };
         declare function register<T>(a: Wrapped<T>, b: Wrapped<T>, check: (value: T) => void): T;
         declare const w1: Wrapped<1>;
         declare const w2: Wrapped<2>;
         declare const w3: Wrapped<3>;
         declare const check12: (value: 1 | 2) => void;
         const r1: 1 | 2 = register(w1, w2, check12);
         const r2: 1 | 2 = register(w2, w1, check12);
         const bad: void = register(w1, w3, check12);",
    );
    assert_eq!(codes, vec![ARGUMENT_NOT_ASSIGNABLE.as_str()]);
}

#[test]
fn constrained_listeners_infer_the_input_satisfying_both_bounds_in_either_order() {
    let codes = checker_codes(
        "interface A { a: string; }
         interface B { b: string; }
         interface Both { a: string; b: string; }
         interface Listener<T> { on(value: T): void; }
         type Wrapped<T> = { listener: Listener<T> };
         declare function register<T extends A>(x: Wrapped<T>, y: Wrapped<T>, check: (value: T) => void): T;
         declare function dependent<S, T extends S>(seed: S, x: Wrapped<T>, y: Wrapped<T>, check: (value: T) => void): T;
         declare const seed: A;
         declare const b: Wrapped<B>;
         declare const both: Wrapped<Both>;
         declare const checkB: (value: B) => void;
         const forward: Both = register(b, both, checkB);
         const reversed: Both = register(both, b, checkB);
         const earlier: Both = dependent(seed, b, both, checkB);
         const earlierReversed: Both = dependent(seed, both, b, checkB);
         const rejected: string = register(b, both, checkB);",
    );
    assert_eq!(codes, vec![TYPE_NOT_ASSIGNABLE.as_str()]);
}

#[test]
fn narrowing_to_a_strict_callback_keeps_every_original_listener_compatible() {
    let codes = checker_codes(
        "interface A { a: string; }
         interface B { b: string; }
         interface Both { a: string; b: string; }
         interface Listener<T> { on(value: T): void; }
         type Wrapped<T> = { listener: Listener<T> };
         declare function register<T>(x: Wrapped<T>, y: Wrapped<T>, z: Wrapped<T>, check: (value: T) => void): T;
         declare const a: Wrapped<A>;
         declare const b: Wrapped<B>;
         declare const both: Wrapped<Both>;
         declare const checkB: (value: B) => void;
         const forward: Both = register(a, b, both, checkB);
         const reversed: Both = register(both, b, a, checkB);
         const middle: Both = register(b, both, a, checkB);
         register(a, b, b, checkB);",
    );
    assert_eq!(codes, vec![ARGUMENT_NOT_ASSIGNABLE.as_str()]);
}

#[test]
fn same_argument_methods_infer_a_common_input_subtype_in_any_position() {
    let codes = checker_codes(
        "interface A { a: string; }
         interface B { b: string; }
         interface Both { a: string; b: string; }
         type Group<X, Y, Z> = { first(x: X): void; second(y: Y): void; third(z: Z): void; };
         declare function use<T>(group: Group<T, T, T>): T;
         declare const last: Group<A, B, Both>;
         declare const middle: Group<B, Both, A>;
         declare const first: Group<Both, B, A>;
         const fromLast: Both = use(last);
         const fromMiddle: Both = use(middle);
         const fromFirst: Both = use(first);
         const rejected: string = use(last);",
    );
    assert_eq!(codes, vec![TYPE_NOT_ASSIGNABLE.as_str()]);
}

#[test]
fn bivariant_listener_wrappers_preserve_common_supertype_for_returned_callbacks() {
    let codes = checker_codes(
        "interface Base { id: string; }
         interface Derived extends Base { extra: number; }
         interface Listener<T> { on(value: T): void; }
         type Wrapped<T> = { listener: Listener<T> };
         declare function makeSender<T>(a: Wrapped<T>, b: Wrapped<T>): (value: T) => void;
         declare const baseListener: Wrapped<Base>;
         declare const derivedListener: Wrapped<Derived>;
         declare const baseValue: Base;
         const send1 = makeSender(baseListener, derivedListener);
         const send2 = makeSender(derivedListener, baseListener);
         send1(baseValue);
         send2(baseValue);
         send1({ wrong: true });",
    );
    assert_eq!(codes, vec![ARGUMENT_NOT_ASSIGNABLE.as_str()]);
}

#[test]
fn conditional_tuple_spreads_preserve_callback_and_mixed_branch_variance() {
    let codes = checker_codes(
        "type Sink<T> = [...(T extends number ? [(value: T) => void] : never)];
         declare function choose<T>(a: Sink<T>, b: Sink<T>): T;
         declare const many: Sink<number>;
         declare const one: Sink<1>;
         const accepted: 1 = choose(many, one);
         const acceptedRev: 1 = choose(one, many);
         const rejected: \"no\" = choose(many, one);

         type MultiSpread<T> = [
             ...(T extends number ? [(value: T) => void] : ((value: T) => string)[]),
         ];
         declare function chooseMulti<T>(a: MultiSpread<T>, b: MultiSpread<T>): T;
         declare const mMany: MultiSpread<number>;
         declare const mOne: MultiSpread<1>;
         const mAccepted: 1 = chooseMulti(mMany, mOne);
         const mAcceptedRev: 1 = chooseMulti(mOne, mMany);
         const mRejected: \"no\" = chooseMulti(mMany, mOne);

         type InvariantSpread<T> = [...(T extends number ? [(value: T) => void] : [T])];
         declare function chooseInv<T>(a: InvariantSpread<T>, b: InvariantSpread<T>): T;
         declare const iMany: InvariantSpread<number>;
         declare const iOne: InvariantSpread<1>;
         const iAccepted: number = chooseInv(iMany, iOne);
         const iRejected: 1 = chooseInv(iMany, iOne);",
    );
    assert_eq!(
        codes,
        vec![
            TYPE_NOT_ASSIGNABLE.as_str(),
            TYPE_NOT_ASSIGNABLE.as_str(),
            TYPE_NOT_ASSIGNABLE.as_str(),
        ]
    );
}

#[test]
fn deep_variance_reference_pass_records_identifier_and_qualified_dependencies_for_recovery() {
    let codes = checker_codes(
        "type Outer<T> = { run: T extends unknown ? Bad<T extends unknown ? T : never> : never };
         type Trigger = number;
         type Bad<U> = MissingA;

         type OuterQualified<T> = {
             run: T extends unknown ? N.QBad<T extends unknown ? T : never> : never;
         };
         type TriggerQualified = number;
         namespace N {
             export type QBad<U> = MissingB;
         }
         type UseQBad = N.QBad<number>;",
    );
    assert_eq!(
        codes,
        vec![CANNOT_FIND_TYPE.as_str(), CANNOT_FIND_TYPE.as_str()]
    );
}

#[test]
fn deferred_nested_conditional_variance_drains_before_module_publication_in_linked_checks() {
    let mod_a = parse(scan(
        SourceId::new(0),
        ScriptKind::TypeScript,
        Arc::new(
            SourceText::new(
                "export type Sink<T> = { input: T extends unknown ? (x: T) => void : never };\n\
                 export type A<T> = { input: (x: T) => void; output: T extends unknown ? T : never };",
            )
            .expect("mod_a fits"),
        ),
    ));
    let mod_barrel = parse(scan(
        SourceId::new(1),
        ScriptKind::TypeScript,
        Arc::new(SourceText::new("export { Sink, A } from \"./a\";").expect("mod_barrel fits")),
    ));
    let mod_b = parse(scan(
        SourceId::new(2),
        ScriptKind::TypeScript,
        Arc::new(
            SourceText::new(
                "import type { Sink, A } from \"./a\";\n\
                 import type { Sink as BarrelSink, A as BarrelA } from \"./barrel\";\n\
                 declare function chooseSink<T>(x: Sink<T>, y: Sink<T>): T;\n\
                 declare function chooseBarrelSink<T>(x: BarrelSink<T>, y: BarrelSink<T>): T;\n\
                 declare const sWide: Sink<number>;\n\
                 declare const sNarrow: Sink<1>;\n\
                 declare const bsWide: BarrelSink<number>;\n\
                 declare const bsNarrow: BarrelSink<1>;\n\
                 export const okSink: 1 = chooseSink(sWide, sNarrow);\n\
                 export const okBarrelSink: 1 = chooseBarrelSink(bsWide, bsNarrow);\n\
                 declare function chooseA<T>(x: A<T>, y: A<T>): T;\n\
                 declare function chooseBarrelA<T>(x: BarrelA<T>, y: BarrelA<T>): T;\n\
                 declare const aWide: A<number>;\n\
                 declare const aNarrow: A<1>;\n\
                 declare const baWide: BarrelA<number>;\n\
                 declare const baNarrow: BarrelA<1>;\n\
                 chooseA(aWide, aNarrow);\n\
                 chooseBarrelA(baWide, baNarrow);",
            )
            .expect("mod_b fits"),
        ),
    ));
    let files = [mod_a, mod_barrel, mod_b];
    let edges = [
        super::ResolvedModuleEdge {
            from: SourceId::new(1),
            specifier: files[1].product().statements()[0].id(),
            to: SourceId::new(0),
        },
        super::ResolvedModuleEdge {
            from: SourceId::new(2),
            specifier: files[2].product().statements()[0].id(),
            to: SourceId::new(0),
        },
        super::ResolvedModuleEdge {
            from: SourceId::new(2),
            specifier: files[2].product().statements()[1].id(),
            to: SourceId::new(1),
        },
    ];
    let checked = check_program(
        ProgramCheckInput {
            files: &files,
            edges: &edges,
        },
        &LintTable::new(LintProfile::Default),
    );
    let codes: Vec<String> = checked
        .diagnostics()
        .iter()
        .filter(|diag| diag.code().as_str().starts_with("BAMTS-C"))
        .map(|diag| diag.code().as_str().to_owned())
        .collect();
    assert_eq!(
        codes,
        vec![
            ARGUMENT_NOT_ASSIGNABLE.as_str(),
            ARGUMENT_NOT_ASSIGNABLE.as_str(),
        ]
    );

    let script_a = parse(scan(
        SourceId::new(0),
        ScriptKind::TypeScript,
        Arc::new(
            SourceText::new(
                "type ScriptSink<T> = { input: T extends unknown ? (x: T) => void : never };\n\
                 type ScriptAlias<T> = { input: (x: T) => void; output: T extends unknown ? T : never };",
            )
            .expect("script_a fits"),
        ),
    ));
    let script_b = parse(scan(
        SourceId::new(1),
        ScriptKind::TypeScript,
        Arc::new(
            SourceText::new(
                "declare function chooseScriptSink<T>(x: ScriptSink<T>, y: ScriptSink<T>): T;\n\
                 declare const ssWide: ScriptSink<number>;\n\
                 declare const ssNarrow: ScriptSink<1>;\n\
                 const okScriptSink: 1 = chooseScriptSink(ssWide, ssNarrow);\n\
                 declare function chooseScript<T>(x: ScriptAlias<T>, y: ScriptAlias<T>): T;\n\
                 declare const sWide: ScriptAlias<number>;\n\
                 declare const sNarrow: ScriptAlias<1>;\n\
                 chooseScript(sWide, sNarrow);",
            )
            .expect("script_b fits"),
        ),
    ));
    let script_files = [script_a, script_b];
    let checked_scripts = check_program(
        ProgramCheckInput {
            files: &script_files,
            edges: &[],
        },
        &LintTable::new(LintProfile::Default),
    );
    let script_codes: Vec<String> = checked_scripts
        .diagnostics()
        .iter()
        .filter(|diag| diag.code().as_str().starts_with("BAMTS-C"))
        .map(|diag| diag.code().as_str().to_owned())
        .collect();
    assert_eq!(script_codes, vec![ARGUMENT_NOT_ASSIGNABLE.as_str()]);
}

#[test]
fn sibling_script_with_multiple_error_typed_conditional_aliases_preserves_variance() {
    let types_script = parse(scan(
        SourceId::new(0),
        ScriptKind::TypeScript,
        Arc::new(
            SourceText::new(
                "type Pair<A, B extends string> = [A, B];\n\
                 type Left<T> = T extends unknown ? (x: T) => void : never;\n\
                 type Right<U> = U extends unknown ? (x: U) => void : never;",
            )
            .expect("types_script fits"),
        ),
    ));
    let unused_script = parse(scan(
        SourceId::new(1),
        ScriptKind::TypeScript,
        Arc::new(SourceText::new("const bystander = 42;").expect("unused_script fits")),
    ));
    let consumer_script = parse(scan(
        SourceId::new(2),
        ScriptKind::TypeScript,
        Arc::new(
            SourceText::new(
                "declare function chooseLeft<T>(a: Left<T>, b: Left<T>): T;\n\
                 declare function chooseRight<U>(a: Right<U>, b: Right<U>): U;\n\
                 declare const lWide: Left<number>;\n\
                 declare const lNarrow: Left<1>;\n\
                 declare const rWide: Right<string>;\n\
                 declare const rNarrow: Right<\"ok\">;\n\
                 const okLeft: 1 = chooseLeft(lWide, lNarrow);\n\
                 const okRight: \"ok\" = chooseRight(rWide, rNarrow);\n\
                 const okPair: Pair<number, \"s\"> = [1, \"s\"];\n\
                 const badLeft: \"no\" = chooseLeft(lWide, lNarrow);\n\
                 const badRight: 0 = chooseRight(rWide, rNarrow);",
            )
            .expect("consumer_script fits"),
        ),
    ));
    let files = [types_script, unused_script, consumer_script];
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
    assert_eq!(
        codes,
        vec![TYPE_NOT_ASSIGNABLE.as_str(), TYPE_NOT_ASSIGNABLE.as_str()]
    );
}

#[test]
fn chained_imported_conditional_aliases_propagate_transitive_variance_across_four_modules() {
    let mod_leaf = parse(scan(
        SourceId::new(0),
        ScriptKind::TypeScript,
        Arc::new(
            SourceText::new("export type Sink<T> = T extends unknown ? (x: T) => void : never;")
                .expect("mod_leaf fits"),
        ),
    ));
    let mod_wrap = parse(scan(
        SourceId::new(1),
        ScriptKind::TypeScript,
        Arc::new(
            SourceText::new(
                "import type { Sink } from \"./leaf\";\n\
                 export type Wrap<T> = T extends unknown ? Sink<T> : never;",
            )
            .expect("mod_wrap fits"),
        ),
    ));
    let mod_outer = parse(scan(
        SourceId::new(2),
        ScriptKind::TypeScript,
        Arc::new(
            SourceText::new(
                "import type { Wrap } from \"./wrap\";\n\
                 export type Outer<T> = T extends unknown ? Wrap<T> : never;",
            )
            .expect("mod_outer fits"),
        ),
    ));
    let mod_consumer = parse(scan(
        SourceId::new(3),
        ScriptKind::TypeScript,
        Arc::new(
            SourceText::new(
                "import type { Outer } from \"./outer\";\n\
                 declare function choose<T>(a: Outer<T>, b: Outer<T>): T;\n\
                 declare const wide: Outer<number>;\n\
                 declare const narrow: Outer<1>;\n\
                 export const ok: 1 = choose(wide, narrow);\n\
                 export const okRev: 1 = choose(narrow, wide);\n\
                 export const bad: \"no\" = choose(wide, narrow);",
            )
            .expect("mod_consumer fits"),
        ),
    ));
    let files = [mod_leaf, mod_wrap, mod_outer, mod_consumer];
    let edges = [
        super::ResolvedModuleEdge {
            from: SourceId::new(1),
            specifier: files[1].product().statements()[0].id(),
            to: SourceId::new(0),
        },
        super::ResolvedModuleEdge {
            from: SourceId::new(2),
            specifier: files[2].product().statements()[0].id(),
            to: SourceId::new(1),
        },
        super::ResolvedModuleEdge {
            from: SourceId::new(3),
            specifier: files[3].product().statements()[0].id(),
            to: SourceId::new(2),
        },
    ];
    let checked = check_program(
        ProgramCheckInput {
            files: &files,
            edges: &edges,
        },
        &LintTable::new(LintProfile::Default),
    );
    let codes: Vec<String> = checked
        .diagnostics()
        .iter()
        .filter(|diag| diag.code().as_str().starts_with("BAMTS-C"))
        .map(|diag| diag.code().as_str().to_owned())
        .collect();
    assert_eq!(codes, vec![TYPE_NOT_ASSIGNABLE.as_str()]);
}

#[test]
fn chained_sibling_scripts_without_imports_propagate_variance_in_any_file_order() {
    let sources = [
        "type ChainSink<T> = T extends unknown ? (x: T) => void : never;",
        "type ChainWrap<T> = T extends unknown ? ChainSink<T> : never;",
        "declare function chooseChain<T>(a: ChainWrap<T>, b: ChainWrap<T>): T;\n\
         declare const cWide: ChainWrap<number>;\n\
         declare const cNarrow: ChainWrap<1>;\n\
         const okForward: 1 = chooseChain(cWide, cNarrow);\n\
         const okReverse: 1 = chooseChain(cNarrow, cWide);\n\
         const badChain: \"no\" = chooseChain(cWide, cNarrow);",
    ];
    for order in [[0_usize, 1, 2], [2, 1, 0]] {
        let files: Vec<_> = order
            .into_iter()
            .enumerate()
            .map(|(slot, src_idx)| {
                parse(scan(
                    SourceId::new(u32::try_from(slot).expect("slot fits")),
                    ScriptKind::TypeScript,
                    Arc::new(SourceText::new(sources[src_idx]).expect("script fits")),
                ))
            })
            .collect();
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
        assert_eq!(codes, vec![TYPE_NOT_ASSIGNABLE.as_str()]);
    }
}

#[test]
fn many_deep_variance_references_deduplicate_in_linear_time_and_respect_cancellation() {
    let count = 400_usize;
    let mut src = String::from("interface Box<T> { value: T; }\n");
    for idx in 0..count {
        src.push_str(&format!(
            "type C_{idx}<T> = {{ p: Box<T extends unknown ? (x: T) => void : never> }};\n"
        ));
    }
    src.push_str(
        "declare function chooseLast<T>(a: C_399<T>, b: C_399<T>): T;\n\
         declare const wide: C_399<number>;\n\
         declare const narrow: C_399<1>;\n\
         const ok: 1 = chooseLast(wide, narrow);\n\
         const bad: \"no\" = chooseLast(wide, narrow);",
    );
    let parsed = parse(scan(
        SourceId::new(0),
        ScriptKind::TypeScript,
        Arc::new(SourceText::new(src.as_str()).expect("400 aliases fit")),
    ));
    let checked = super::check(&parsed);
    let model = checked.product();
    let box_symbol = model
        .symbols()
        .iter()
        .enumerate()
        .find_map(|(index, symbol)| {
            (symbol.name() == "Box")
                .then(|| super::SymbolId::new(u32::try_from(index).expect("symbol fits")))
        })
        .expect("Box symbol exists");
    let box_refs: Vec<_> = model
        .symbol_references()
        .iter()
        .copied()
        .filter(|&(_, sym)| sym == box_symbol)
        .collect();
    let unique_box_refs: std::collections::HashSet<_> = box_refs.iter().copied().collect();
    assert_eq!(box_refs.len(), count);
    assert_eq!(
        unique_box_refs.len(),
        box_refs.len(),
        "deep variance pass must not push duplicate type symbol_references entries"
    );
    let codes: Vec<String> = checked
        .diagnostics()
        .iter()
        .filter(|diag| diag.code().as_str().starts_with("BAMTS-C"))
        .map(|diag| diag.code().as_str().to_owned())
        .collect();
    assert_eq!(codes, vec![TYPE_NOT_ASSIGNABLE.as_str()]);

    let token = bamts_cancel::CancellationToken::new();
    token.cancel();
    let cancelled = super::check_source_with_lints_with_cancel(
        parsed.product(),
        &LintTable::new(LintProfile::Default),
        token,
    );
    assert!(cancelled.is_err());
}

#[test]
fn wide_parameter_alias_tallies_variance_in_linear_time() {
    let param_count = 1024_usize;
    let params: Vec<String> = (0..param_count).map(|idx| format!("T{idx}")).collect();
    let param_list = params.join(", ");
    let members: Vec<String> = (0..param_count)
        .map(|idx| {
            if idx % 2 == 0 {
                format!("p{idx}: (x: T{idx}) => void")
            } else {
                format!("p{idx}: T{idx}")
            }
        })
        .collect();
    let wide_args: Vec<&str> = (0..param_count).map(|_| "number").collect();
    let narrow_args: Vec<&str> = (0..param_count)
        .map(|idx| if idx == 0 { "1" } else { "number" })
        .collect();
    let param_use: Vec<String> = (0..param_count)
        .map(|idx| {
            if idx == 0 {
                "U".to_owned()
            } else {
                "number".to_owned()
            }
        })
        .collect();
    let src = format!(
        "type Wide<{param_list}> = {{ {body} }};\n\
         declare function chooseWide<U>(a: Wide<{use_args}>, b: Wide<{use_args}>): U;\n\
         declare const w1: Wide<{w1_args}>;\n\
         declare const w2: Wide<{w2_args}>;\n\
         const ok: 1 = chooseWide(w1, w2);\n\
         const bad: \"no\" = chooseWide(w1, w2);",
        body = members.join("; "),
        use_args = param_use.join(", "),
        w1_args = wide_args.join(", "),
        w2_args = narrow_args.join(", "),
    );
    let codes = checker_codes(&src);
    assert_eq!(codes, vec![TYPE_NOT_ASSIGNABLE.as_str()]);
}

#[test]
fn sibling_script_conditional_typeof_generic_function_materializes_type_parameters() {
    let script_fn = parse(scan(
        SourceId::new(0),
        ScriptKind::TypeScript,
        Arc::new(
            SourceText::new("declare function select<A, B, C, D>(a: A, b: B, c: C, d: D): A;")
                .expect("script_fn fits"),
        ),
    ));
    let script_alias = parse(scan(
        SourceId::new(1),
        ScriptKind::TypeScript,
        Arc::new(
            SourceText::new(
                "type Selected<T> = { fn: T extends unknown ? typeof select : never; sink: T extends unknown ? (x: T) => void : never };",
            )
            .expect("script_alias fits"),
        ),
    ));
    let script_empty = parse(scan(
        SourceId::new(2),
        ScriptKind::TypeScript,
        Arc::new(SourceText::new(";").expect("script_empty fits")),
    ));
    let script_consumer = parse(scan(
        SourceId::new(3),
        ScriptKind::TypeScript,
        Arc::new(
            SourceText::new(
                "declare function chooseSelected<U>(x: Selected<U>, y: Selected<U>): U;\n\
                 declare const wideSel: Selected<number>;\n\
                 declare const narrowSel: Selected<1>;\n\
                 const okSel: 1 = chooseSelected(wideSel, narrowSel);\n\
                 const badSel: \"no\" = chooseSelected(wideSel, narrowSel);",
            )
            .expect("script_consumer fits"),
        ),
    ));
    let files = [script_fn, script_alias, script_empty, script_consumer];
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
    assert_eq!(codes, vec![TYPE_NOT_ASSIGNABLE.as_str()]);
}

#[test]
fn many_imported_generic_aliases_fingerprint_and_install_in_linear_time() {
    let alias_count = 2048_usize;
    let mut mod_a_src = String::new();
    let mut specs = Vec::with_capacity(alias_count);
    for idx in 0..alias_count {
        if idx % 2 == 0 {
            mod_a_src.push_str(&format!("export type A{idx}<T> = number;\n"));
        } else {
            mod_a_src.push_str(&format!(
                "export type A{idx}<T> = {{ fn: T extends unknown ? (x: T) => void : never }};\n"
            ));
        }
        specs.push(format!("A{idx}"));
    }
    let mod_b_src = format!(
        "import type {{ {} }} from \"./a\";\n\
         declare function chooseA1<U>(x: A1<U>, y: A1<U>): U;\n\
         declare const w1: A1<number>;\n\
         declare const n1: A1<1>;\n\
         export const ok: 1 = chooseA1(w1, n1);\n\
         export const bad: \"no\" = chooseA1(w1, n1);",
        specs.join(", ")
    );
    let mod_a = parse(scan(
        SourceId::new(0),
        ScriptKind::TypeScript,
        Arc::new(SourceText::new(mod_a_src.as_str()).expect("mod_a fits")),
    ));
    let mod_b = parse(scan(
        SourceId::new(1),
        ScriptKind::TypeScript,
        Arc::new(SourceText::new(mod_b_src.as_str()).expect("mod_b fits")),
    ));
    let files = [mod_a, mod_b];
    let edges = [super::ResolvedModuleEdge {
        from: SourceId::new(1),
        specifier: files[1].product().statements()[0].id(),
        to: SourceId::new(0),
    }];
    let started = Instant::now();
    let checked = check_program(
        ProgramCheckInput {
            files: &files,
            edges: &edges,
        },
        &LintTable::new(LintProfile::Default),
    );
    assert!(
        started.elapsed().as_secs() < 15,
        "many-alias import check should stay linear, took {:?}",
        started.elapsed()
    );
    let codes: Vec<String> = checked
        .diagnostics()
        .iter()
        .filter(|diag| diag.code().as_str().starts_with("BAMTS-C"))
        .map(|diag| diag.code().as_str().to_owned())
        .collect();
    assert_eq!(codes, vec![TYPE_NOT_ASSIGNABLE.as_str()]);

    let token = bamts_cancel::CancellationToken::new();
    token.cancel();
    let cancelled = super::check_program_with_options_and_cancel(
        ProgramCheckInput {
            files: &files,
            edges: &edges,
        },
        &LintTable::new(LintProfile::Default),
        super::ProgramCheckOptions::standard(),
        token,
    );
    assert!(cancelled.is_err());
}

#[test]
fn many_imported_aliases_sharing_wide_template_fingerprint_in_linear_time() {
    let count = 2048_usize;
    let tuple_elems: Vec<&str> = (0..count).map(|_| "number").collect();
    let mut mod_a_src = format!(
        "type Shared<T> = [{}, T extends unknown ? (x: T) => void : never];\n",
        tuple_elems.join(", ")
    );
    let mut specs = Vec::with_capacity(count);
    for idx in 0..count {
        mod_a_src.push_str(&format!("export type A{idx}<T> = Shared<T>;\n"));
        specs.push(format!("A{idx}"));
    }
    let mod_b_src = format!(
        "import type {{ {} }} from \"./a\";\n\
         declare function chooseShared<U>(x: A2047<U>, y: A2047<U>): U;\n\
         declare const wide: A2047<number>;\n\
         declare const narrow: A2047<1>;\n\
         export const ok: 1 = chooseShared(wide, narrow);\n\
         export const bad: \"no\" = chooseShared(wide, narrow);",
        specs.join(", ")
    );
    let mod_a = parse(scan(
        SourceId::new(0),
        ScriptKind::TypeScript,
        Arc::new(SourceText::new(mod_a_src.as_str()).expect("mod_a fits")),
    ));
    let mod_b = parse(scan(
        SourceId::new(1),
        ScriptKind::TypeScript,
        Arc::new(SourceText::new(mod_b_src.as_str()).expect("mod_b fits")),
    ));
    let files = [mod_a, mod_b];
    let edges = [super::ResolvedModuleEdge {
        from: SourceId::new(1),
        specifier: files[1].product().statements()[0].id(),
        to: SourceId::new(0),
    }];
    let started = Instant::now();
    let checked = check_program(
        ProgramCheckInput {
            files: &files,
            edges: &edges,
        },
        &LintTable::new(LintProfile::Default),
    );
    assert!(
        started.elapsed().as_secs() < 15,
        "shared-subgraph import fingerprinting must stay linear, took {:?}",
        started.elapsed()
    );
    let codes: Vec<String> = checked
        .diagnostics()
        .iter()
        .filter(|diag| diag.code().as_str().starts_with("BAMTS-C"))
        .map(|diag| diag.code().as_str().to_owned())
        .collect();
    assert_eq!(codes, vec![TYPE_NOT_ASSIGNABLE.as_str()]);
}

#[test]
fn high_arity_rotating_recursive_alias_propagates_variance_in_linear_time() {
    let arity = 2048_usize;
    let params: Vec<String> = (0..arity).map(|idx| format!("T{idx}")).collect();
    let mut rotated: Vec<String> = (1..arity).map(|idx| format!("T{idx}")).collect();
    rotated.push("T0".to_owned());
    let use_args: Vec<String> = (0..arity)
        .map(|idx| {
            if idx == arity - 1 {
                "U".to_owned()
            } else {
                "number".to_owned()
            }
        })
        .collect();
    let wide_args: Vec<&str> = (0..arity).map(|_| "number").collect();
    let narrow_args: Vec<&str> = (0..arity)
        .map(|idx| if idx == arity - 1 { "1" } else { "number" })
        .collect();
    let src = format!(
        "type Rot<{params}> = [(x: T0) => void, Rot<{rotated}>];\n\
         declare function chooseRot<U>(a: Rot<{use_args}>, b: Rot<{use_args}>): U;\n\
         declare const rw: Rot<{wide}>;\n\
         declare const rn: Rot<{narrow}>;\n\
         const ok: 1 = chooseRot(rw, rn);\n\
         const bad: \"no\" = chooseRot(rw, rn);",
        params = params.join(", "),
        rotated = rotated.join(", "),
        use_args = use_args.join(", "),
        wide = wide_args.join(", "),
        narrow = narrow_args.join(", "),
    );
    let started = Instant::now();
    let codes = checker_codes(&src);
    assert!(
        started.elapsed().as_secs() < 15,
        "rotating recursive variance must stay linear, took {:?}",
        started.elapsed()
    );
    assert_eq!(codes, vec![TYPE_NOT_ASSIGNABLE.as_str()]);
}

#[test]
fn multi_hop_imported_private_classes_distinguish_repeated_from_distinct_class_pairs() {
    let mod_c1 = parse(scan(
        SourceId::new(0),
        ScriptKind::TypeScript,
        Arc::new(
            SourceText::new("export class C { private brand: number = 0; }").expect("mod_c1 fits"),
        ),
    ));
    let mod_c2 = parse(scan(
        SourceId::new(1),
        ScriptKind::TypeScript,
        Arc::new(
            SourceText::new("export class C { private brand: number = 0; }").expect("mod_c2 fits"),
        ),
    ));
    let mod_m0 = parse(scan(
        SourceId::new(2),
        ScriptKind::TypeScript,
        Arc::new(SourceText::new("export const rawMarker: string = \"s\";").expect("mod_m0 fits")),
    ));
    let mod_m1 = parse(scan(
        SourceId::new(3),
        ScriptKind::TypeScript,
        Arc::new(
            SourceText::new(
                "import { rawMarker } from \"./m0\";\n                 export const midMarker = rawMarker;",
            )
            .expect("mod_m1 fits"),
        ),
    ));
    let mod_m2 = parse(scan(
        SourceId::new(4),
        ScriptKind::TypeScript,
        Arc::new(
            SourceText::new(
                "import { midMarker } from \"./m1\";\n                 export const marker = midMarker;",
            )
            .expect("mod_m2 fits"),
        ),
    ));
    let mod_pair = parse(scan(
        SourceId::new(5),
        ScriptKind::TypeScript,
        Arc::new(
            SourceText::new(
                "import { C as A } from \"./c1\";\n                 import { C as B } from \"./c2\";\n                 import { marker } from \"./m2\";\n                 declare function select(x: number): [A, A];\n                 declare function select(x: string): [A, B];\n                 export const pair = select(marker);",
            )
            .expect("mod_pair fits"),
        ),
    ));
    let mod_check = parse(scan(
        SourceId::new(6),
        ScriptKind::TypeScript,
        Arc::new(
            SourceText::new(
                "import { pair } from \"./pair\";\n                 declare function same<T>(p: [T, T]): number;\n                 declare function same(p: readonly [unknown, unknown]): string;\n                 export const verdict = same(pair);",
            )
            .expect("mod_check fits"),
        ),
    ));
    let mod_consumer = parse(scan(
        SourceId::new(7),
        ScriptKind::TypeScript,
        Arc::new(
            SourceText::new(
                "import { verdict } from \"./check\";\n                 export const ok: string = verdict;\n                 export const bad: number = verdict;",
            )
            .expect("mod_consumer fits"),
        ),
    ));
    let files = [
        mod_c1,
        mod_c2,
        mod_m0,
        mod_m1,
        mod_m2,
        mod_pair,
        mod_check,
        mod_consumer,
    ];
    let edges = [
        super::ResolvedModuleEdge {
            from: SourceId::new(3),
            specifier: files[3].product().statements()[0].id(),
            to: SourceId::new(2),
        },
        super::ResolvedModuleEdge {
            from: SourceId::new(4),
            specifier: files[4].product().statements()[0].id(),
            to: SourceId::new(3),
        },
        super::ResolvedModuleEdge {
            from: SourceId::new(5),
            specifier: files[5].product().statements()[0].id(),
            to: SourceId::new(0),
        },
        super::ResolvedModuleEdge {
            from: SourceId::new(5),
            specifier: files[5].product().statements()[1].id(),
            to: SourceId::new(1),
        },
        super::ResolvedModuleEdge {
            from: SourceId::new(5),
            specifier: files[5].product().statements()[2].id(),
            to: SourceId::new(4),
        },
        super::ResolvedModuleEdge {
            from: SourceId::new(6),
            specifier: files[6].product().statements()[0].id(),
            to: SourceId::new(5),
        },
        super::ResolvedModuleEdge {
            from: SourceId::new(7),
            specifier: files[7].product().statements()[0].id(),
            to: SourceId::new(6),
        },
    ];
    let checked = check_program(
        ProgramCheckInput {
            files: &files,
            edges: &edges,
        },
        &LintTable::new(LintProfile::Default),
    );
    let codes: Vec<String> = checked
        .diagnostics()
        .iter()
        .filter(|diag| diag.code().as_str().starts_with("BAMTS-C"))
        .map(|diag| diag.code().as_str().to_owned())
        .collect();
    assert_eq!(codes, vec![TYPE_NOT_ASSIGNABLE.as_str()]);
}

#[test]
fn normalized_method_overload_groups_preserve_bivariance_in_matching_alias_inference() {
    let codes = checker_codes(
        "type Listener<T> = {
             on(x: T): void;
             on(x: T, flag: boolean): void;
         };
         declare function choose<T>(a: Listener<T>, b: Listener<T>): T;
         declare const l1: Listener<1>;
         declare const l2: Listener<2>;
         const forward: 1 | 2 = choose(l1, l2);
         const reversed: 1 | 2 = choose(l2, l1);
         const rejected: 1 = choose(l1, l2);

         interface IListener<T> {
             on(x: T): void;
             on(x: T, flag: boolean): void;
         }
         type Wrapped<T> = { listener: IListener<T> };
         declare function chooseWrapped<T>(a: Wrapped<T>, b: Wrapped<T>): T;
         declare const w1: Wrapped<1>;
         declare const w2: Wrapped<2>;
         const wForward: 1 | 2 = chooseWrapped(w1, w2);
         const wReversed: 1 | 2 = chooseWrapped(w2, w1);
         const wRejected: 1 = chooseWrapped(w1, w2);",
    );
    assert_eq!(
        codes,
        vec![TYPE_NOT_ASSIGNABLE.as_str(), TYPE_NOT_ASSIGNABLE.as_str()]
    );
}

#[test]
fn deep_generic_reference_chains_in_conditional_branches_collect_leaves_in_single_pass() {
    std::thread::Builder::new()
        .stack_size(16 * 1024 * 1024)
        .spawn(|| {
            let depth = 180_usize;
            let chain_count = 32_usize;
            let mut nested = String::from("MissingLeaf");
            for _ in 0..depth {
                nested = format!("Box<{nested}>");
            }
            let mut src = String::from("interface Box<T> { v: T; }\n");
            for idx in 0..chain_count {
                src.push_str(&format!(
                    "type Chain{idx}<T> = T extends unknown ? {nested} : never;\n"
                ));
            }
            src.push_str("type MissingLeaf = NonExistentType;\n");

            let started = Instant::now();
            let codes = checker_codes(&src);
            assert!(
                started.elapsed().as_secs() < 5,
                "single-pass conditional leaf collection must stay linear, took {:?}",
                started.elapsed()
            );
            assert_eq!(codes, vec![CANNOT_FIND_TYPE.as_str()]);
        })
        .expect("spawn deep-chain test thread")
        .join()
        .expect("deep-chain test thread panicked");
}
