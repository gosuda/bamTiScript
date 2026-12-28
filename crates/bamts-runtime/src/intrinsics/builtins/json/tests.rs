use super::super::test_support::{TestHost, blank_program, ordinary_object};
use super::*;
use crate::intrinsics::{BuiltinDef, BuiltinHandler, native_function};
use crate::{ArrayElementKind, Limits, ThrowOrigin};

macro_rules! test_machine {
    ($program:ident, $host:ident, $machine:ident) => {
        let $program = blank_program("<json-edge>");
        let mut $host = TestHost;
        let mut $machine = Machine::new(&$program, &mut $host, Limits::default());
        install(
            &mut $machine.heap,
            &mut $machine.atoms,
            &mut $machine.shapes,
            &mut $machine.intrinsics.globals,
            &mut $machine.intrinsics.builtins,
        );
    };
}

fn global(machine: &mut Machine<'_, TestHost>, name: &str) -> Value {
    machine.intrinsics.global(name).expect("global exists")
}

fn method(machine: &mut Machine<'_, TestHost>, receiver: Value, name: &str) -> Value {
    machine
        .get_named_property(receiver, name)
        .expect("method exists")
}

fn text(machine: &mut Machine<'_, TestHost>, utf8: &str) -> Value {
    allocate_string(machine, EcmaString::encode(utf8)).expect("string allocation succeeds")
}

fn native(
    machine: &mut Machine<'_, TestHost>,
    name: &'static str,
    length: u32,
    handler: BuiltinHandler<TestHost>,
) -> Value {
    let id = machine.intrinsics.builtins.register(BuiltinDef {
        name,
        length,
        handler,
    });
    native_function(
        &mut machine.heap,
        &mut machine.atoms,
        &mut machine.shapes,
        id,
        name,
        length,
    )
}

fn json_parse(machine: &mut Machine<'_, TestHost>, args: &[Value]) -> Result<Value, EvalFailure> {
    let json = global(machine, "JSON");
    let parse = method(machine, json, "parse");
    machine.call_value(parse, json, args)
}

fn json_stringify(
    machine: &mut Machine<'_, TestHost>,
    args: &[Value],
) -> Result<Value, EvalFailure> {
    let json = global(machine, "JSON");
    let stringify = method(machine, json, "stringify");
    machine.call_value(stringify, json, args)
}

fn define_own(machine: &mut Machine<'_, TestHost>, object: Value, name: &str, value: Value) {
    let key = PropertyKey::Named(machine.intern_str(name));
    create_data_property(machine, object, key, value)
        .expect("own data property definition succeeds");
}

fn install_prototype_setter(
    machine: &mut Machine<'_, TestHost>,
    prototype: Value,
    name: &str,
    setter: Value,
) {
    let index = super::super::heap_index(prototype);
    let key = PropertyKey::Named(machine.intern_str(name));
    let properties = match &mut machine.heap[index] {
        HeapEntry::Object { properties, .. } | HeapEntry::Array { properties, .. } => properties,
        _ => panic!("prototype must be an ordinary object"),
    };
    properties.insert(
        &mut machine.shapes,
        key,
        Property::Accessor {
            getter: None,
            setter: Some(setter),
            enumerable: true,
            configurable: true,
        },
    );
}

fn failing_setter(
    _: &mut Machine<'_, TestHost>,
    _: Value,
    _: &[Value],
    _: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    Err(type_error("prototype setter must never be called by JSON"))
}

fn mark<H: Host>(machine: &mut Machine<'_, H>, name: &str) -> Result<(), EvalFailure> {
    let json = machine.intrinsics.global("JSON").expect("JSON exists");
    machine.set_data_property(json, name, Value::TRUE)
}

fn number_space_value_of(
    machine: &mut Machine<'_, TestHost>,
    _: Value,
    _: &[Value],
    _: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    mark(machine, "numberSpaceCoerced")?;
    Ok(BuiltinOutcome::Value(Value::int32(4)))
}

fn string_space_to_string(
    machine: &mut Machine<'_, TestHost>,
    _: Value,
    _: &[Value],
    _: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    mark(machine, "stringSpaceCoerced")?;
    Ok(BuiltinOutcome::Value(text(machine, "**")))
}

fn replacer_alpha_to_string(
    machine: &mut Machine<'_, TestHost>,
    _: Value,
    _: &[Value],
    _: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    mark(machine, "numberReplacerCoerced")?;
    Ok(BuiltinOutcome::Value(text(machine, "alpha")))
}

fn replacer_beta_to_string(
    machine: &mut Machine<'_, TestHost>,
    _: Value,
    _: &[Value],
    _: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    mark(machine, "stringReplacerCoerced")?;
    Ok(BuiltinOutcome::Value(text(machine, "beta")))
}

fn bigint_to_json(
    machine: &mut Machine<'_, TestHost>,
    _: Value,
    _: &[Value],
    _: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    Ok(BuiltinOutcome::Value(allocate_string(
        machine,
        EcmaString::encode("x"),
    )?))
}

fn descriptor_redefining_reviver(
    machine: &mut Machine<'_, TestHost>,
    holder: Value,
    args: &[Value],
    _: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    let key = machine
        .string_value(args[0])
        .expect("reviver key is a string")
        .to_utf8_lossy();
    if key == "a" {
        let b_key = PropertyKey::Named(machine.intern_str("b"));
        let index = super::super::heap_index(holder);
        let HeapEntry::Object { properties, .. } = &mut machine.heap[index] else {
            panic!("object member holder must be an object");
        };
        properties.insert(
            &mut machine.shapes,
            b_key,
            Property::Data {
                value: Value::int32(7),
                writable: false,
                enumerable: false,
                configurable: true,
            },
        );
    }
    Ok(BuiltinOutcome::Value(if key == "b" {
        Value::int32(9)
    } else {
        args.get(1).copied().unwrap_or(Value::UNDEFINED)
    }))
}

#[test]
fn installer_exposes_edge_surface_with_expected_descriptors() {
    test_machine!(program, host, machine);
    let json = global(&mut machine, "JSON");
    for (name, length) in [
        ("parse", 2),
        ("stringify", 3),
        ("rawJSON", 1),
        ("isRawJSON", 1),
    ] {
        let function = method(&mut machine, json, name);
        assert!(machine.is_callable(function).expect("name lookup succeeds"));
        assert_eq!(
            machine
                .get_named_property(function, "length")
                .expect("length lookup succeeds"),
            Value::int32(length)
        );
        assert_eq!(
            machine
                .get_named_property(function, "name")
                .map(|name_value| {
                    machine
                        .string_value(name_value)
                        .expect("builtin name is a string")
                })
                .expect("name lookup succeeds"),
            EcmaString::encode(name)
        );
    }
    // Namespace methods are writable, non-enumerable, configurable.
    let index = super::super::heap_index(json);
    let HeapEntry::Object { properties, .. } = &machine.heap[index] else {
        panic!("JSON is a namespace object");
    };
    for name in ["parse", "stringify", "rawJSON", "isRawJSON"] {
        let Some(Property::Data {
            writable: true,
            enumerable: false,
            configurable: true,
            ..
        }) = properties.get_ascii(&machine.shapes, &machine.atoms, name)
        else {
            panic!("{name} must keep builtin data-property attributes");
        };
    }
}

#[test]
fn parse_defines_own_properties_ignoring_prototype_setters() {
    test_machine!(program, host, machine);
    let setter = native(&mut machine, "hostileSetter", 1, failing_setter);
    let object_prototype = machine.intrinsics.object_prototype;
    install_prototype_setter(&mut machine, object_prototype, "x", setter);
    let source = text(&mut machine, "{\"x\":1}");
    let value = json_parse(&mut machine, &[source]).expect("prototype setter is bypassed");
    assert_eq!(
        machine
            .get_named_property(value, "x")
            .expect("own data property exists"),
        Value::int32(1)
    );
}

#[test]
fn reviver_writeback_defines_own_properties_ignoring_prototype_setters() {
    test_machine!(program, host, machine);
    let setter = native(&mut machine, "hostileSetter", 1, failing_setter);
    let array_prototype = machine.intrinsics.array_prototype;
    install_prototype_setter(&mut machine, array_prototype, "0", setter);
    let source = text(&mut machine, "[1]");
    let reviver = native(
        &mut machine,
        "identityReviver",
        2,
        |_: &mut Machine<'_, TestHost>, _: Value, args: &[Value], _: bool| {
            Ok(BuiltinOutcome::Value(
                args.get(1).copied().unwrap_or(Value::UNDEFINED),
            ))
        },
    );
    let value = json_parse(&mut machine, &[source, reviver])
        .expect("reviver write-back bypasses the setter");
    assert_eq!(
        machine
            .get_named_property(value, "0")
            .expect("element survives the write-back"),
        Value::int32(1)
    );
}

#[test]
fn reviver_writeback_redefines_configurable_own_descriptor() {
    test_machine!(program, host, machine);
    let source = text(&mut machine, "{\"a\":1,\"b\":2}");
    let reviver = native(
        &mut machine,
        "descriptorRedefiningReviver",
        2,
        descriptor_redefining_reviver,
    );
    let value = json_parse(&mut machine, &[source, reviver])
        .expect("reviver redefines the configurable property");
    let key = PropertyKey::Named(machine.intern_str("b"));
    let Some(Property::Data {
        value: replacement,
        writable,
        enumerable,
        configurable,
    }) = machine.own_descriptor(value, &key).unwrap()
    else {
        panic!("reviver write-back must create a data property");
    };
    assert_eq!(replacement, Value::int32(9));
    assert!(writable && enumerable && configurable);
}

#[test]
fn parse_reviver_receives_source_context_for_unmodified_primitives() {
    test_machine!(program, host, machine);
    let json = global(&mut machine, "JSON");
    let records = allocate_array(&mut machine, Vec::new()).expect("log array allocates");
    define_own(&mut machine, json, "edgeLog", records);
    let recorder = native(
        &mut machine,
        "sourceRecorder",
        3,
        |machine: &mut Machine<'_, TestHost>, _: Value, args: &[Value], _: bool| {
            let key = machine
                .string_value(args[0])
                .expect("reviver key is a string")
                .to_utf8_lossy();
            let context = args.get(2).copied().unwrap_or(Value::UNDEFINED);
            let source = machine
                .get_named_property(context, "source")
                .expect("context lookup succeeds");
            let entry = match machine.string_value(source) {
                Some(source) => format!("{key}<-{}", source.to_utf8_lossy()),
                None => key,
            };
            let entry = allocate_string(machine, EcmaString::encode(&entry))?;
            let json = machine.intrinsics.global("JSON").expect("JSON exists");
            let log = machine.get_named_property(json, "edgeLog")?;
            let index = machine.array_elements(log)?.expect("log is an array").len();
            machine.set_data_property(log, &index.to_string(), entry)?;
            Ok(BuiltinOutcome::Value(
                args.get(1).copied().unwrap_or(Value::UNDEFINED),
            ))
        },
    );
    let source = text(&mut machine, "{\"a\": [true, 0.5], \"b\": [1]}");
    let parse_function = method(&mut machine, json, "parse");
    let result = machine
        .call_value(parse_function, json, &[source, recorder])
        .expect("revived parse succeeds");
    let _ = result;
    let log = machine
        .get_named_property(json, "edgeLog")
        .expect("log exists");
    let entries: Vec<String> = machine
        .array_elements(log)
        .expect("log read succeeds")
        .expect("log is an array")
        .into_iter()
        .map(|entry| {
            machine
                .string_value(entry)
                .expect("entry is a string")
                .to_utf8_lossy()
        })
        .collect();
    // Post-order walk: leaves first, then their holders, root last.
    // Primitives carry their exact source span; objects and arrays do not.
    assert_eq!(
        entries,
        vec![
            "0<-true".to_owned(),
            "1<-0.5".to_owned(),
            "a".to_owned(),
            "0<-1".to_owned(),
            "b".to_owned(),
            "".to_owned()
        ]
    );
}

#[test]
fn parse_reviver_observes_modified_values_without_source() {
    test_machine!(program, host, machine);
    let json = global(&mut machine, "JSON");
    let records = allocate_array(&mut machine, Vec::new()).expect("log array allocates");
    define_own(&mut machine, json, "edgeLog", records);
    let recorder = native(
        &mut machine,
        "rewritingReviver",
        3,
        |machine: &mut Machine<'_, TestHost>, _: Value, args: &[Value], _: bool| {
            let key = machine
                .string_value(args[0])
                .expect("reviver key is a string")
                .to_utf8_lossy();
            let context = args.get(2).copied().unwrap_or(Value::UNDEFINED);
            let has_source = machine.get_named_property(context, "source")? != Value::UNDEFINED;
            let json = machine.intrinsics.global("JSON").expect("JSON exists");
            let log = machine.get_named_property(json, "edgeLog")?;
            let index = machine.array_elements(log)?.expect("log is an array").len();
            let entry =
                allocate_string(machine, EcmaString::encode(&format!("{key}:{has_source}")))?;
            machine.set_data_property(log, &index.to_string(), entry)?;
            // Replace numbers with a fresh value; the wrapper copy must
            // lose its source because it no longer parse-created.
            let value = args.get(1).copied().unwrap_or(Value::UNDEFINED);
            let primitive = machine.unbox_primitive_or_self(value)?;
            if matches!(
                primitive.decode(),
                Some(Decoded::Int32(_) | Decoded::Number(_))
            ) {
                return Ok(BuiltinOutcome::Value(Value::int32(99)));
            }
            Ok(BuiltinOutcome::Value(value))
        },
    );
    let source = text(&mut machine, "[7, 8]");
    let parse_function = method(&mut machine, json, "parse");
    machine
        .call_value(parse_function, json, &[source, recorder])
        .expect("revived parse succeeds");
    let log = machine
        .get_named_property(json, "edgeLog")
        .expect("log exists");
    let entries: Vec<String> = machine
        .array_elements(log)
        .expect("log read succeeds")
        .expect("log is an array")
        .into_iter()
        .map(|entry| {
            machine
                .string_value(entry)
                .expect("entry is a string")
                .to_utf8_lossy()
        })
        .collect();
    assert_eq!(
        entries,
        vec!["0:true", "1:true", ":false"]
            .into_iter()
            .map(str::to_owned)
            .collect::<Vec<_>>()
    );
}

#[test]
fn parse_uses_syntax_error_for_grammar_failures() {
    test_machine!(program, host, machine);
    let source = text(&mut machine, "{]");
    let error = json_parse(&mut machine, &[source]).expect_err("malformed JSON throws");
    let EvalFailure::ThrowValue(value) = error else {
        panic!("malformed JSON must throw a SyntaxError");
    };
    let syntax_error = global(&mut machine, "SyntaxError");
    let prototype = method(&mut machine, syntax_error, "prototype");
    assert!(
        machine
            .inherits_from_prototype(value, prototype)
            .expect("error has a valid prototype chain")
    );
}

#[test]
fn raw_json_validates_empty_and_leading_continuations() {
    test_machine!(program, host, machine);
    let json = global(&mut machine, "JSON");
    let raw = method(&mut machine, json, "rawJSON");
    for input in ["", "   ", "\t\n ", ",", "] 1", "}0", "tru", "[1]", "{}"] {
        let argument = text(&mut machine, input);
        let error = machine
            .call_value(raw, json, &[argument])
            .expect_err("invalid raw text throws");
        assert!(
            matches!(error, EvalFailure::ThrowValue(_)),
            "{input:?} must surface as an abrupt throw"
        );
    }
    for input in ["0", "null", "\"s\"", "true"] {
        let argument = text(&mut machine, input);
        let object = machine
            .call_value(raw, json, &[argument])
            .expect("raw text outside the rejection set is accepted");
        assert_eq!(
            machine
                .get_named_property(object, "rawJSON")
                .and_then(|value| {
                    machine
                        .string_value(value)
                        .ok_or_else(|| type_error("rawJSON text must be a string"))
                })
                .expect("rawJSON carries its text"),
            EcmaString::encode(input)
        );
    }
}

#[test]
fn stringify_rejects_primitive_bigint_and_serializes_wrappers() {
    test_machine!(program, host, machine);
    let bigint = machine
        .allocate(HeapEntry::BigInt("10".to_owned()))
        .expect("bigint allocation succeeds");
    let error =
        json_stringify(&mut machine, &[bigint]).expect_err("primitive BigInt cannot serialize");
    assert!(
        matches!(error, EvalFailure::Throw(ThrowOrigin::TypeError { .. })),
        "BigInt rejection is a TypeError"
    );
    let wrapped = machine
        .box_primitive(bigint)
        .expect("bigint wrapper boxing succeeds");
    let error = json_stringify(&mut machine, &[wrapped]).expect_err("boxed BigInt must also throw");
    assert!(
        matches!(error, EvalFailure::Throw(ThrowOrigin::TypeError { .. })),
        "boxed BigInt unboxes before rejection"
    );
    let holder = ordinary_object(&mut machine);
    define_own(&mut machine, holder, "v", bigint);
    assert!(
        json_stringify(&mut machine, &[holder]).is_err(),
        "nested primitive BigInt also throws"
    );
    let to_json = native(&mut machine, "toJSON", 1, bigint_to_json);
    let prototype = machine.intrinsics.builtins.bigint_prototype();
    machine
        .set_data_property(prototype, "toJSON", to_json)
        .expect("BigInt.prototype.toJSON installs");
    let output = json_stringify(&mut machine, &[bigint])
        .expect("toJSON overrides primitive BigInt rejection");
    assert!(
        machine
            .string_value(output)
            .expect("stringify returns text")
            .eq_ascii("\"x\""),
        "toJSON must run before primitive BigInt rejection"
    );
}

#[test]
fn raw_json_requires_a_complete_primitive_json_text() {
    test_machine!(program, host, machine);
    let json = global(&mut machine, "JSON");
    let raw = method(&mut machine, json, "rawJSON");
    for input in [
        "", "   ", "\t\n ", ",", "] 1", "}0", "tru", "0 1", "null x", "[1]", "{}", " 0", "\ttrue ",
        " 123", "123 ",
    ] {
        let argument = text(&mut machine, input);
        let error = machine
            .call_value(raw, json, &[argument])
            .expect_err("invalid, trailing, or structured raw JSON throws");
        assert!(
            matches!(error, EvalFailure::ThrowValue(_)),
            "{input:?} must surface as a SyntaxError object"
        );
    }
    for input in ["0", "null", "\"s\"", "true"] {
        let argument = text(&mut machine, input);
        let object = machine
            .call_value(raw, json, &[argument])
            .expect("a complete primitive JSON text is accepted");
        assert_eq!(
            machine
                .get_named_property(object, "rawJSON")
                .and_then(|value| {
                    machine
                        .string_value(value)
                        .ok_or_else(|| type_error("rawJSON text must be a string"))
                })
                .expect("rawJSON carries its text"),
            EcmaString::encode(input)
        );
    }
}

#[test]
fn is_raw_json_relies_on_the_internal_brand() {
    test_machine!(program, host, machine);
    let json = global(&mut machine, "JSON");
    let raw = method(&mut machine, json, "rawJSON");
    let is_raw = method(&mut machine, json, "isRawJSON");
    let argument = text(&mut machine, "1");
    let genuine = machine
        .call_value(raw, json, &[argument])
        .expect("raw JSON creation succeeds");
    assert_eq!(
        machine
            .call_value(is_raw, json, &[genuine])
            .expect("brand check succeeds"),
        Value::TRUE
    );
    // A structurally similar forgery without the private brand is rejected.
    let text_property = text(&mut machine, "1");
    let raw_json_key = PropertyKey::Named(machine.intern_str("rawJSON"));
    let mut forgery_properties = PropertyMap::default();
    forgery_properties.insert(
        &mut machine.shapes,
        raw_json_key,
        Property::Data {
            value: text_property,
            writable: false,
            enumerable: true,
            configurable: false,
        },
    );
    let forgery = machine
        .allocate(HeapEntry::Object {
            properties: forgery_properties,
            prototype: None,
            extensible: false,
            boxed_primitive: None,
        })
        .expect("forgery allocation succeeds");
    assert_eq!(
        machine
            .call_value(is_raw, json, &[forgery])
            .expect("brand check succeeds"),
        Value::FALSE
    );
    for probe in [Value::NULL, Value::UNDEFINED, Value::TRUE, Value::int32(1)] {
        assert_eq!(
            machine
                .call_value(is_raw, json, &[probe])
                .expect("brand check succeeds"),
            Value::FALSE
        );
    }
    assert_eq!(
        machine
            .call_value(is_raw, json, &[])
            .expect("missing argument is not an error"),
        Value::FALSE
    );
}

#[test]
fn raw_json_object_is_frozen_and_null_prototyped() {
    test_machine!(program, host, machine);
    let json = global(&mut machine, "JSON");
    let raw = method(&mut machine, json, "rawJSON");
    let argument = text(&mut machine, "1");
    let object = machine
        .call_value(raw, json, &[argument])
        .expect("raw JSON creation succeeds");
    let index = super::super::heap_index(object);
    let HeapEntry::Object {
        properties,
        prototype,
        extensible,
        ..
    } = &machine.heap[index]
    else {
        panic!("raw JSON is an ordinary object");
    };
    assert!(prototype.is_none(), "raw JSON has a null prototype");
    assert!(!extensible, "raw JSON is frozen");
    let Some(Property::Data {
        writable: false,
        enumerable: true,
        configurable: false,
        ..
    }) = properties.get_ascii(&machine.shapes, &machine.atoms, "rawJSON")
    else {
        panic!("rawJSON property must be frozen but enumerable");
    };
}

#[test]
fn stringify_injects_raw_json_verbatim() {
    test_machine!(program, host, machine);
    let json = global(&mut machine, "JSON");
    let raw = method(&mut machine, json, "rawJSON");
    let argument = text(&mut machine, "1e2");
    let raw_value = machine
        .call_value(raw, json, &[argument])
        .expect("raw JSON creation succeeds");
    let output = json_stringify(&mut machine, &[raw_value]).expect("raw value stringifies");
    assert_eq!(
        machine.string_value(output).expect("string result"),
        EcmaString::encode("1e2")
    );
    let holder = ordinary_object(&mut machine);
    define_own(&mut machine, holder, "v", raw_value);
    let output = json_stringify(&mut machine, &[holder]).expect("nested raw value stringifies");
    assert_eq!(
        machine.string_value(output).expect("string result"),
        EcmaString::encode("{\"v\":1e2}")
    );
}

#[test]
fn stringify_rejects_primitive_and_boxed_bigint_after_to_json() {
    test_machine!(program, host, machine);
    let bigint = machine
        .allocate(HeapEntry::BigInt("10".to_owned()))
        .expect("bigint allocation succeeds");
    let error =
        json_stringify(&mut machine, &[bigint]).expect_err("primitive BigInt cannot serialize");
    assert!(
        matches!(error, EvalFailure::Throw(ThrowOrigin::TypeError { .. })),
        "BigInt rejection is a TypeError"
    );
    let wrapped = machine
        .box_primitive(bigint)
        .expect("bigint wrapper boxing succeeds");
    let error = json_stringify(&mut machine, &[wrapped]).expect_err("boxed BigInt must also throw");
    assert!(
        matches!(error, EvalFailure::Throw(ThrowOrigin::TypeError { .. })),
        "boxed BigInt unboxes before rejection"
    );
    let holder = ordinary_object(&mut machine);
    define_own(&mut machine, holder, "v", bigint);
    assert!(
        json_stringify(&mut machine, &[holder]).is_err(),
        "nested primitive BigInt also throws"
    );
    let to_json = native(&mut machine, "toJSON", 1, bigint_to_json);
    machine
        .set_data_property(wrapped, "toJSON", to_json)
        .expect("wrapper toJSON installs");
    let output =
        json_stringify(&mut machine, &[wrapped]).expect("toJSON runs before wrapper unboxing");
    assert!(
        machine
            .string_value(output)
            .expect("stringify returns text")
            .eq_ascii("\"x\""),
        "toJSON must run before primitive BigInt rejection"
    );
}

#[test]
fn stringify_rejects_cycles_but_allows_shared_leaves() {
    test_machine!(program, host, machine);
    let first = ordinary_object(&mut machine);
    let second = ordinary_object(&mut machine);
    define_own(&mut machine, first, "peer", second);
    define_own(&mut machine, second, "peer", first);
    let error =
        json_stringify(&mut machine, &[first]).expect_err("cyclic structures cannot serialize");
    assert!(matches!(
        error,
        EvalFailure::Throw(ThrowOrigin::TypeError { .. })
    ));
    // A shared leaf visited twice is not a cycle.
    let leaf = ordinary_object(&mut machine);
    define_own(&mut machine, leaf, "n", Value::int32(7));
    let array_prototype = machine.intrinsics.array_prototype;
    let shared = machine
        .allocate(HeapEntry::Array {
            kind: ArrayElementKind::for_elements(&[leaf, leaf]),
            elements: vec![leaf, leaf],
            properties: PropertyMap::default(),
            prototype: Some(array_prototype),
            extensible: true,
            length_writable: true,
        })
        .expect("array allocation succeeds");
    let output = json_stringify(&mut machine, &[shared]).expect("diamond references serialize");
    assert_eq!(
        machine.string_value(output).expect("string result"),
        EcmaString::encode("[{\"n\":7},{\"n\":7}]")
    );
}

#[test]
fn stringify_maps_holes_undefined_and_functions_to_null_in_arrays() {
    test_machine!(program, host, machine);
    let json = global(&mut machine, "JSON");
    let stringify = method(&mut machine, json, "stringify");
    let function = native(
        &mut machine,
        "holeFn",
        0,
        |_: &mut Machine<'_, TestHost>, _: Value, _: &[Value], _: bool| {
            Ok(BuiltinOutcome::Value(Value::UNDEFINED))
        },
    );
    let array_prototype = machine.intrinsics.array_prototype;
    let sparse = machine
        .allocate(HeapEntry::Array {
            kind: ArrayElementKind::for_elements(&[
                Value::HOLE,
                Value::UNDEFINED,
                function,
                Value::int32(5),
            ]),
            elements: vec![Value::HOLE, Value::UNDEFINED, function, Value::int32(5)],
            properties: PropertyMap::default(),
            prototype: Some(array_prototype),
            extensible: true,
            length_writable: true,
        })
        .expect("sparse array allocation succeeds");
    let output = machine
        .call_value(stringify, json, &[sparse])
        .expect("sparse array stringifies");
    assert_eq!(
        machine.string_value(output).expect("string result"),
        EcmaString::encode("[null,null,null,5]")
    );
    let undefined_value = Value::UNDEFINED;
    let holder = ordinary_object(&mut machine);
    define_own(&mut machine, holder, "a", undefined_value);
    define_own(&mut machine, holder, "b", Value::int32(1));
    let output = machine
        .call_value(stringify, json, &[holder])
        .expect("undefined members are omitted");
    assert_eq!(
        machine.string_value(output).expect("string result"),
        EcmaString::encode("{\"b\":1}")
    );
}

#[test]
fn stringify_gap_coercion_and_truncation() {
    test_machine!(program, host, machine);
    let json = global(&mut machine, "JSON");
    let holder = ordinary_object(&mut machine);
    define_own(&mut machine, holder, "a", Value::int32(1));

    let output = json_stringify(&mut machine, &[holder, Value::UNDEFINED, Value::int32(3)])
        .expect("numeric gap stringifies");
    assert_eq!(
        machine.string_value(output).expect("string result"),
        EcmaString::encode("{\n   \"a\": 1\n}")
    );
    let output = json_stringify(&mut machine, &[holder, Value::UNDEFINED, Value::int32(12)])
        .expect("numeric gap is clamped to ten");
    assert_eq!(
        machine.string_value(output).expect("string result"),
        EcmaString::encode("{\n          \"a\": 1\n}")
    );
    let gap = text(&mut machine, "abcdefghiJKL");
    let output = json_stringify(&mut machine, &[holder, Value::UNDEFINED, gap])
        .expect("string gap truncates at ten units");
    assert_eq!(
        machine.string_value(output).expect("string result"),
        EcmaString::encode("{\nabcdefghiJ\"a\": 1\n}")
    );
    // Number wrappers run observable ToNumber before the clamp.
    let boxed = machine
        .box_primitive(Value::int32(2))
        .expect("number boxing succeeds");
    let value_of = native(&mut machine, "valueOf", 0, number_space_value_of);
    machine
        .set_data_property(boxed, "valueOf", value_of)
        .expect("number wrapper valueOf installs");
    let output = json_stringify(&mut machine, &[holder, Value::UNDEFINED, boxed])
        .expect("boxed number gap uses observable ToNumber");
    assert_eq!(
        machine.string_value(output).expect("string result"),
        EcmaString::encode("{\n    \"a\": 1\n}")
    );
    assert_eq!(
        machine
            .get_named_property(json, "numberSpaceCoerced")
            .unwrap(),
        Value::TRUE
    );
    let string_primitive = text(&mut machine, "ignored");
    let boxed_string = machine
        .box_primitive(string_primitive)
        .expect("string boxing succeeds");
    let to_string = native(&mut machine, "toString", 0, string_space_to_string);
    machine
        .set_data_property(boxed_string, "toString", to_string)
        .expect("string wrapper toString installs");
    let output = json_stringify(&mut machine, &[holder, Value::UNDEFINED, boxed_string])
        .expect("boxed string gap uses observable ToString");
    assert_eq!(
        machine.string_value(output).expect("string result"),
        EcmaString::encode("{\n**\"a\": 1\n}")
    );
    assert_eq!(
        machine
            .get_named_property(json, "stringSpaceCoerced")
            .unwrap(),
        Value::TRUE
    );
    let throwing_number = machine
        .box_primitive(Value::int32(1))
        .expect("number boxing succeeds");
    let throwing_value_of = native(&mut machine, "valueOf", 0, failing_setter);
    machine
        .set_data_property(throwing_number, "valueOf", throwing_value_of)
        .expect("throwing valueOf installs");
    assert!(
        json_stringify(&mut machine, &[holder, Value::UNDEFINED, throwing_number]).is_err(),
        "abrupt ToNumber completion propagates"
    );
    let throwing_string_primitive = text(&mut machine, "ignored");
    let throwing_string = machine
        .box_primitive(throwing_string_primitive)
        .expect("string boxing succeeds");
    let throwing_to_string = native(&mut machine, "toString", 0, failing_setter);
    machine
        .set_data_property(throwing_string, "toString", throwing_to_string)
        .expect("throwing toString installs");
    assert!(
        json_stringify(&mut machine, &[holder, Value::UNDEFINED, throwing_string]).is_err(),
        "abrupt ToString completion propagates"
    );
    // A plain object never observes a coercion at all.
    let invasive = ordinary_object(&mut machine);
    let output = json_stringify(&mut machine, &[holder, Value::UNDEFINED, invasive])
        .expect("plain object space leaves a compact gap");
    assert_eq!(
        machine.string_value(output).expect("string result"),
        EcmaString::encode("{\"a\":1}")
    );
}

#[test]
fn stringify_escapes_lone_surrogates_and_controls() {
    test_machine!(program, host, machine);
    let json = global(&mut machine, "JSON");
    let stringify = method(&mut machine, json, "stringify");
    let lone = allocate_string(&mut machine, EcmaString::from_units(&[0xD800]))
        .expect("string allocation succeeds");
    let output = machine
        .call_value(stringify, json, &[lone])
        .expect("lone surrogate stringifies");
    assert_eq!(
        machine.string_value(output).expect("string result"),
        EcmaString::encode("\"\\ud800\"")
    );
    let pair = allocate_string(&mut machine, EcmaString::from_units(&[0xD83D, 0xDE03]))
        .expect("string allocation succeeds");
    let output = machine
        .call_value(stringify, json, &[pair])
        .expect("well-formed pair stringifies");
    assert_eq!(
        machine
            .string_value(output)
            .expect("string result")
            .as_units(),
        &[0x0022, 0xD83D, 0xDE03, 0x0022]
    );
    let control = allocate_string(&mut machine, EcmaString::from_units(&[0x61, 0x0001, 0x62]))
        .expect("string allocation succeeds");
    let output = machine
        .call_value(stringify, json, &[control])
        .expect("control characters stringify");
    assert_eq!(
        machine.string_value(output).expect("string result"),
        EcmaString::encode("\"a\\u0001b\"")
    );
}

#[test]
fn replacer_array_enumerates_before_any_space_observation() {
    test_machine!(program, host, machine);
    let holder = ordinary_object(&mut machine);
    // Keys defined in reverse insertion order; the property list must win.
    define_own(&mut machine, holder, "gamma", Value::int32(3));
    define_own(&mut machine, holder, "alpha", Value::int32(1));
    define_own(&mut machine, holder, "beta", Value::int32(2));
    let json = global(&mut machine, "JSON");
    let alpha = machine
        .box_primitive(Value::int32(1))
        .expect("number wrapper allocates");
    let alpha_to_string = native(&mut machine, "toString", 0, replacer_alpha_to_string);
    machine
        .set_data_property(alpha, "toString", alpha_to_string)
        .expect("number wrapper toString installs");
    let beta_primitive = text(&mut machine, "ignored");
    let beta = machine
        .box_primitive(beta_primitive)
        .expect("string wrapper allocates");
    let beta_to_string = native(&mut machine, "toString", 0, replacer_beta_to_string);
    machine
        .set_data_property(beta, "toString", beta_to_string)
        .expect("string wrapper toString installs");
    let duplicate = text(&mut machine, "alpha");
    let array_prototype = machine.intrinsics.array_prototype;
    let list = machine
        .allocate(HeapEntry::Array {
            kind: ArrayElementKind::for_elements(&[alpha, beta, duplicate]),
            elements: vec![alpha, beta, duplicate],
            properties: PropertyMap::default(),
            prototype: Some(array_prototype),
            extensible: true,
            length_writable: true,
        })
        .expect("replacer array allocation succeeds");
    let stringify = method(&mut machine, json, "stringify");
    let output = machine
        .call_value(stringify, json, &[holder, list])
        .expect("property list drives key order and dedupes");
    assert_eq!(
        machine.string_value(output).expect("string result"),
        EcmaString::encode("{\"alpha\":1,\"beta\":2}")
    );
    assert_eq!(
        machine
            .get_named_property(json, "numberReplacerCoerced")
            .unwrap(),
        Value::TRUE
    );
    assert_eq!(
        machine
            .get_named_property(json, "stringReplacerCoerced")
            .unwrap(),
        Value::TRUE
    );
}

#[test]
fn evaluate_json_module_source_parses_and_rejects() {
    test_machine!(program, host, machine);
    let value = evaluate_json_module_source(&mut machine, &EcmaString::encode("[1,2]"))
        .expect("valid module source parses");
    let elements = machine
        .array_elements(value)
        .expect("array read succeeds")
        .expect("module tree is an array");
    assert_eq!(elements, vec![Value::int32(1), Value::int32(2)]);
    let error = evaluate_json_module_source(&mut machine, &EcmaString::encode("{]"))
        .expect_err("invalid module source throws");
    let EvalFailure::ThrowValue(thrown) = error else {
        panic!("module grammar failures must throw a SyntaxError");
    };
    let syntax_error = global(&mut machine, "SyntaxError");
    let prototype = method(&mut machine, syntax_error, "prototype");
    assert!(
        machine
            .inherits_from_prototype(thrown, prototype)
            .expect("error has a valid prototype chain")
    );
}

fn nested_text(depth: usize) -> String {
    format!("{}0{}", "[".repeat(depth), "]".repeat(depth))
}

fn nested_array(machine: &mut Machine<'_, TestHost>, depth: usize) -> Value {
    let mut value = Value::int32(0);
    for _ in 0..depth {
        value = allocate_array(machine, vec![value]).expect("array allocation succeeds");
    }
    value
}

fn is_stack_overflow(result: &Result<Value, EvalFailure>) -> bool {
    matches!(result, Err(EvalFailure::Throw(origin)) if *origin == crate::STACK_OVERFLOW)
}

fn identity_reviver(machine: &mut Machine<'_, TestHost>) -> Value {
    native(
        machine,
        "identityReviver",
        2,
        |_: &mut Machine<'_, TestHost>, _: Value, args: &[Value], _: bool| {
            Ok(BuiltinOutcome::Value(
                args.get(1).copied().unwrap_or(Value::UNDEFINED),
            ))
        },
    )
}

#[test]
fn a_recursive_walk_without_a_measured_stack_throws_range_error() {
    test_machine!(program, host, machine);
    let reviver = identity_reviver(&mut machine);
    let fits = text(&mut machine, &nested_text(UNMEASURED_JSON_DEPTH - 1));
    assert!(json_parse(&mut machine, &[fits, reviver]).is_ok());
    let deep = text(&mut machine, &nested_text(UNMEASURED_JSON_DEPTH + 1));
    assert!(is_stack_overflow(&json_parse(
        &mut machine,
        &[deep, reviver]
    )));
    let fits = nested_array(&mut machine, UNMEASURED_JSON_DEPTH - 1);
    assert!(json_stringify(&mut machine, &[fits]).is_ok());
    let deep = nested_array(&mut machine, UNMEASURED_JSON_DEPTH + 1);
    assert!(is_stack_overflow(&json_stringify(&mut machine, &[deep])));
}

#[test]
fn text_of_any_depth_parses_on_a_small_stack() {
    with_measured_stack(1 << 20, |machine| {
        let depth = 1 << 18;
        let mut source = "[{\"a\":".repeat(depth);
        source.push('0');
        source.push_str(&"}]".repeat(depth));
        let deep = text(machine, &source);
        let mut value = json_parse(machine, &[deep]).unwrap_or_else(|error| panic!("{error:?}"));
        for _ in 0..depth {
            let object = machine
                .get_named_property(value, "0")
                .expect("element exists");
            value = machine
                .get_named_property(object, "a")
                .expect("member exists");
        }
        assert_eq!(value, Value::int32(0));
    });
    test_machine!(program, host, machine);
    let deep = text(&mut machine, &nested_text(UNMEASURED_JSON_DEPTH + 1));
    assert!(json_parse(&mut machine, &[deep]).is_ok());
}

/// Runs `body` with a machine that measures its native stack, on a thread whose
/// stack holds `max_stack_bytes` and the slack past it.
fn with_measured_stack(max_stack_bytes: usize, body: fn(&mut Machine<'_, TestHost>)) {
    std::thread::Builder::new()
        .stack_size(max_stack_bytes + (8 << 20))
        .spawn(move || {
            let program = blank_program("<json-edge>");
            let mut host = TestHost;
            let limits = Limits {
                max_stack_bytes,
                ..Limits::default()
            };
            let mut machine = Machine::new(&program, &mut host, limits);
            install(
                &mut machine.heap,
                &mut machine.atoms,
                &mut machine.shapes,
                &mut machine.intrinsics.globals,
                &mut machine.intrinsics.builtins,
            );
            body(&mut machine);
        })
        .expect("the thread starts")
        .join()
        .expect("the body does not panic");
}

#[test]
fn a_measured_stack_holds_json_as_deep_as_it_fits() {
    with_measured_stack(64 << 20, |machine| {
        let deep = text(machine, &nested_text(4_000));
        assert!(json_parse(machine, &[deep]).is_ok());
        let deep = nested_array(machine, 4_000);
        let Ok(output) = json_stringify(machine, &[deep]) else {
            panic!("a nesting of 4,000 arrays fits the stack");
        };
        let output = machine
            .string_value(output)
            .expect("stringify gives a string");
        assert_eq!(output.to_utf8_lossy(), nested_text(4_000));
    });
}

#[test]
fn a_recursive_walk_past_a_measured_stack_throws_range_error() {
    with_measured_stack(1 << 20, |machine| {
        let reviver = identity_reviver(machine);
        let deep = text(machine, &nested_text(1 << 16));
        assert!(is_stack_overflow(&json_parse(machine, &[deep, reviver])));
        let deep = nested_array(machine, 1 << 16);
        assert!(is_stack_overflow(&json_stringify(machine, &[deep])));
    });
}

#[test]
fn an_indented_value_is_written_as_before() {
    test_machine!(program, host, machine);
    let script = r#"{"a":[1,[],{},[{"b":null}],"x"],"c":{},"d":{"e":[true]}}"#;
    let source = text(&mut machine, script);
    let Ok(value) = json_parse(&mut machine, &[source]) else {
        panic!("the text parses");
    };
    let gap = text(&mut machine, "--");
    let Ok(output) = json_stringify(&mut machine, &[value, Value::UNDEFINED, gap]) else {
        panic!("the value serializes");
    };
    let output = machine
        .string_value(output)
        .expect("stringify gives a string");
    assert_eq!(
        output.to_utf8_lossy(),
        "{\n--\"a\": [\n----1,\n----[],\n----{},\n----[\n------{\n--------\"b\": null\n------}\n----],\n----\"x\"\n--],\n--\"c\": {},\n--\"d\": {\n----\"e\": [\n------true\n----]\n--}\n}"
    );
}

fn force_gc_and_churn(machine: &mut Machine<'_, TestHost>) {
    machine.collect_garbage();
    for idx in 0..24 {
        let _ = allocate_string(machine, EcmaString::encode(&format!("churn_{idx}"))).unwrap();
        let obj = ordinary_object(machine);
        define_own(machine, obj, "pad", Value::int32(idx));
    }
    machine.collect_garbage();
}

#[test]
fn parse_reviver_roots_ephemeral_containers_and_parse_nodes_across_forced_gc() {
    test_machine!(program, host, machine);
    let source = text(&mut machine, r#"{"a":1,"b":"orig"}"#);
    let getter = native(
        &mut machine,
        "ephemeralGetter",
        0,
        |machine, _, _, _| -> Result<BuiltinOutcome, EvalFailure> {
            let fresh = ordinary_object(machine);
            define_own(machine, fresh, "x", Value::int32(10));
            define_own(machine, fresh, "y", Value::int32(20));
            Ok(BuiltinOutcome::Value(fresh))
        },
    );
    let json_ns = global(&mut machine, "JSON");
    machine
        .set_data_property(json_ns, "__ephemeralGetter", getter)
        .unwrap();
    let reviver = native(
        &mut machine,
        "gcReviver",
        3,
        |machine, this, args, _| -> Result<BuiltinOutcome, EvalFailure> {
            let key = machine
                .string_value(args[0])
                .expect("key string")
                .to_utf8_lossy();
            let value = args[1];
            let context = args[2];
            if key == "a" {
                let json_ns = global(machine, "JSON");
                let getter = machine
                    .get_named_property(json_ns, "__ephemeralGetter")
                    .unwrap();
                let b_key = PropertyKey::Named(machine.intern_str("b"));
                machine.define_descriptor(
                    this,
                    b_key,
                    Property::Accessor {
                        getter: Some(getter),
                        setter: None,
                        enumerable: true,
                        configurable: true,
                    },
                )?;
            }
            if key == "x" || key == "y" {
                let src = machine.get_named_property(context, "source")?;
                assert_eq!(
                    src,
                    Value::UNDEFINED,
                    "mutated descendant must not alias recycled parse-node source"
                );
            }
            machine.with_native_roots(&[value], |machine| {
                force_gc_and_churn(machine);
                Ok(BuiltinOutcome::Value(value))
            })
        },
    );
    let parsed =
        json_parse(&mut machine, &[source, reviver]).expect("parse with forced GC succeeds");
    let b = machine.get_named_property(parsed, "b").unwrap();
    assert_eq!(
        machine.get_named_property(b, "x").unwrap(),
        Value::int32(10)
    );
    assert_eq!(
        machine.get_named_property(b, "y").unwrap(),
        Value::int32(20)
    );
}

#[test]
fn stringify_roots_ephemeral_getter_values_to_json_and_containers_across_forced_gc() {
    test_machine!(program, host, machine);
    let to_json_fn = native(
        &mut machine,
        "toJSON",
        1,
        |machine, _, _, _| -> Result<BuiltinOutcome, EvalFailure> {
            force_gc_and_churn(machine);
            let inner = ordinary_object(machine);
            define_own(machine, inner, "first", Value::int32(7));
            define_own(machine, inner, "second", Value::int32(9));
            Ok(BuiltinOutcome::Value(inner))
        },
    );
    let json_ns = global(&mut machine, "JSON");
    machine
        .set_data_property(json_ns, "__toJsonFn", to_json_fn)
        .unwrap();
    let to_json_getter = native(
        &mut machine,
        "getToJSON",
        0,
        |machine, _, _, _| -> Result<BuiltinOutcome, EvalFailure> {
            let json_ns = global(machine, "JSON");
            let fn_val = machine.get_named_property(json_ns, "__toJsonFn")?;
            machine.with_native_roots(&[fn_val], |machine| {
                force_gc_and_churn(machine);
                Ok(BuiltinOutcome::Value(fn_val))
            })
        },
    );
    machine
        .set_data_property(json_ns, "__toJsonGetter", to_json_getter)
        .unwrap();
    let item_getter = native(
        &mut machine,
        "getItem",
        0,
        |machine, _, _, _| -> Result<BuiltinOutcome, EvalFailure> {
            let ephemeral = ordinary_object(machine);
            let json_ns = global(machine, "JSON");
            let getter = machine.get_named_property(json_ns, "__toJsonGetter")?;
            let tj_key = PropertyKey::Named(machine.intern_str("toJSON"));
            machine.define_descriptor(
                ephemeral,
                tj_key,
                Property::Accessor {
                    getter: Some(getter),
                    setter: None,
                    enumerable: false,
                    configurable: true,
                },
            )?;
            Ok(BuiltinOutcome::Value(ephemeral))
        },
    );
    let root = ordinary_object(&mut machine);
    let a_key = PropertyKey::Named(machine.intern_str("a"));
    machine
        .define_descriptor(
            root,
            a_key,
            Property::Accessor {
                getter: Some(item_getter),
                setter: None,
                enumerable: true,
                configurable: true,
            },
        )
        .unwrap();
    let replacer = native(
        &mut machine,
        "gcReplacer",
        2,
        |machine, this, args, _| -> Result<BuiltinOutcome, EvalFailure> {
            let key = machine
                .string_value(args[0])
                .expect("key string")
                .to_utf8_lossy();
            let val = args[1];
            if key.is_empty() {
                let empty_key = PropertyKey::Named(machine.intern_str(""));
                machine.internal_delete(this, &empty_key)?;
            }
            machine.with_native_roots(&[val], |machine| {
                force_gc_and_churn(machine);
                Ok(BuiltinOutcome::Value(val))
            })
        },
    );
    let out = json_stringify(&mut machine, &[root, replacer]).expect("stringify under GC succeeds");
    assert_eq!(
        machine.string_value(out).expect("string").to_utf8_lossy(),
        r#"{"a":{"first":7,"second":9}}"#
    );
}
