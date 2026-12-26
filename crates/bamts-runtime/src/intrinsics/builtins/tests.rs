use super::test_support::{TestHost, blank_program};
use super::*;
use crate::Limits;
fn inherited_message_getter<H: Host>(
    _machine: &mut Machine<'_, H>,
    _this: Value,
    _args: &[Value],
    _constructing: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    Err(type_error(
        "inherited message getter ran before derived fields",
    ))
}
#[test]
fn valita_style_message_getter_does_not_run_before_private_issue_field() {
    let module = blank_program("<test>");
    let mut host = TestHost;
    let mut machine = Machine::new(&module, &mut host, Limits::default());
    let getter = install_function(
        &mut machine.heap,
        &mut machine.atoms,
        &mut machine.shapes,
        &mut machine.intrinsics.builtins,
        crate::intrinsics::BuiltinDef {
            name: "inherited message getter",
            length: 0,
            handler: inherited_message_getter::<TestHost>,
        },
    );
    let mut properties = PropertyMap::default();
    let key = PropertyKey::Named(machine.intern_str("message"));
    properties.insert(
        &mut machine.shapes,
        key,
        Property::Accessor {
            getter: Some(getter),
            setter: None,
            enumerable: false,
            configurable: true,
        },
    );
    let error = machine.intrinsics.global("Error").expect("Error exists");
    let error_prototype = machine
        .get_named_property(error, "prototype")
        .expect("Error.prototype exists");
    let prototype = machine
        .allocate(HeapEntry::Object {
            properties,
            prototype: Some(error_prototype),
            extensible: true,
            boxed_primitive: None,
        })
        .expect("prototype allocation succeeds");
    let receiver = machine
        .allocate(HeapEntry::Object {
            properties: PropertyMap::default(),
            prototype: Some(prototype),
            extensible: true,
            boxed_primitive: None,
        })
        .expect("derived receiver allocation succeeds");
    let initialized = machine
        .call_value(error, receiver, &[])
        .expect("Error does not read the inherited message getter");
    assert_eq!(initialized, receiver);
    let stack = machine
        .get_named_property(receiver, "stack")
        .expect("Error creates stack on the existing receiver");
    assert!(
        machine
            .to_string(stack)
            .expect("stack is string")
            .eq_ascii("Error\n    at <bamts>")
    );
    let unrelated = machine
        .allocate(HeapEntry::Object {
            properties: PropertyMap::default(),
            prototype: Some(machine.intrinsics.object_prototype),
            extensible: true,
            boxed_primitive: None,
        })
        .expect("unrelated receiver allocation succeeds");
    assert_ne!(
        machine
            .call_value(error, unrelated, &[])
            .expect("Error allocates for an unrelated receiver"),
        unrelated
    );
    let receiver_with_message = machine
        .allocate(HeapEntry::Object {
            properties: PropertyMap::default(),
            prototype: Some(prototype),
            extensible: true,
            boxed_primitive: None,
        })
        .expect("second derived receiver allocation succeeds");
    let message = machine
        .allocate(HeapEntry::String(EcmaString::encode("issue")))
        .expect("message allocation succeeds");
    assert_eq!(
        machine
            .call_value(error, receiver_with_message, &[message])
            .expect("Error initializes the second derived receiver"),
        receiver_with_message
    );
    let stack = machine
        .get_named_property(receiver_with_message, "stack")
        .expect("Error creates the second stack");
    assert!(
        machine
            .to_string(stack)
            .expect("stack is string")
            .eq_ascii("Error: issue\n    at <bamts>")
    );
}
#[test]
fn global_infinity_descriptor_is_frozen_with_exact_value() {
    let module = blank_program("<test>");
    let mut host = TestHost;
    let mut machine = Machine::new(&module, &mut host, Limits::default());
    let global_this = machine
        .intrinsics
        .global("globalThis")
        .expect("globalThis is installed");
    let key = PropertyKey::Named(machine.intern_str("Infinity"));
    let descriptor = machine
        .own_descriptor(global_this, &key)
        .expect("descriptor lookup succeeds")
        .expect("Infinity is defined on globalThis");
    match descriptor {
        Property::Data {
            value,
            writable,
            enumerable,
            configurable,
        } => {
            assert!(!writable, "Infinity must be non-writable");
            assert!(!enumerable, "Infinity must be non-enumerable");
            assert!(!configurable, "Infinity must be non-configurable");
            assert!(
                value_number(value).is_infinite() && value_number(value).is_sign_positive(),
                "Infinity value must be +Infinity"
            );
        }
        Property::Accessor { .. } => panic!("Infinity must be a data property"),
    }
}
#[test]
fn global_nan_descriptor_is_frozen_with_exact_value() {
    let module = blank_program("<test>");
    let mut host = TestHost;
    let mut machine = Machine::new(&module, &mut host, Limits::default());
    let global_this = machine
        .intrinsics
        .global("globalThis")
        .expect("globalThis is installed");
    let key = PropertyKey::Named(machine.intern_str("NaN"));
    let descriptor = machine
        .own_descriptor(global_this, &key)
        .expect("descriptor lookup succeeds")
        .expect("NaN is defined on globalThis");
    match descriptor {
        Property::Data {
            value,
            writable,
            enumerable,
            configurable,
        } => {
            assert!(!writable, "NaN must be non-writable");
            assert!(!enumerable, "NaN must be non-enumerable");
            assert!(!configurable, "NaN must be non-configurable");
            assert!(value_number(value).is_nan(), "NaN value must be NaN");
        }
        Property::Accessor { .. } => panic!("NaN must be a data property"),
    }
}
#[test]
fn round_half_up_keeps_zero_signs_and_the_value_just_below_a_tie() {
    assert!(round_half_up(-0.0).is_sign_negative());
    assert!(round_half_up(-0.5).is_sign_negative());
    assert_eq!(round_half_up(-0.5), 0.0);
    assert!(round_half_up(0.2).is_sign_positive());
    assert_eq!(round_half_up(0.49999999999999994), 0.0);
    assert_eq!(round_half_up(2.5), 3.0);
    assert_eq!(round_half_up(-2.5), -2.0);
    assert_eq!(round_half_up(9007199254740991.0), 9007199254740991.0);
    assert!(round_half_up(f64::NAN).is_nan());
    assert_eq!(round_half_up(f64::NEG_INFINITY), f64::NEG_INFINITY);
}
#[test]
fn global_undefined_descriptor_is_frozen() {
    let module = blank_program("<test>");
    let mut host = TestHost;
    let mut machine = Machine::new(&module, &mut host, Limits::default());
    let global_this = machine
        .intrinsics
        .global("globalThis")
        .expect("globalThis is installed");
    let key = PropertyKey::Named(machine.intern_str("undefined"));
    let descriptor = machine
        .own_descriptor(global_this, &key)
        .expect("descriptor lookup succeeds")
        .expect("undefined is defined on globalThis");
    assert!(matches!(
        descriptor,
        Property::Data {
            value: Value::UNDEFINED,
            writable: false,
            enumerable: false,
            configurable: false,
        }
    ));
}
#[test]
fn global_infinity_and_nan_are_stable_across_reads() {
    let module = blank_program("<test>");
    let mut host = TestHost;
    let mut machine = Machine::new(&module, &mut host, Limits::default());
    let global_this = machine
        .intrinsics
        .global("globalThis")
        .expect("globalThis is installed");
    let first_infinity = machine
        .get_named_property(global_this, "Infinity")
        .expect("Infinity is readable");
    let second_infinity = machine
        .get_named_property(global_this, "Infinity")
        .expect("Infinity is readable on second read");
    assert_eq!(
        first_infinity, second_infinity,
        "Infinity must be stable across reads"
    );
    let first_nan = machine
        .get_named_property(global_this, "NaN")
        .expect("NaN is readable");
    let second_nan = machine
        .get_named_property(global_this, "NaN")
        .expect("NaN is readable on second read");
    assert_eq!(first_nan, second_nan, "NaN must be stable across reads");
}
#[test]
fn atomics_is_an_object_with_correct_to_string_tag() {
    let module = blank_program("<test>");
    let mut host = TestHost;
    let mut machine = Machine::new(&module, &mut host, Limits::default());
    let atomics = machine
        .intrinsics
        .global("Atomics")
        .expect("Atomics is installed");
    let object_to_string = machine.intrinsics.object_to_string();
    let result = machine
        .call_value(object_to_string, atomics, &[])
        .expect("Object.prototype.toString.call(Atomics) succeeds");
    assert!(
        machine
            .string_value(result)
            .is_some_and(|text| text.eq_ascii("[object Atomics]")),
        "Atomics must report [object Atomics]"
    );
}
#[test]
fn atomics_to_string_tag_descriptor_matches_namespace_tag() {
    let module = blank_program("<test>");
    let mut host = TestHost;
    let mut machine = Machine::new(&module, &mut host, Limits::default());
    let atomics = machine
        .intrinsics
        .global("Atomics")
        .expect("Atomics is installed");
    let tag_key =
        PropertyKey::Symbol(heap_index(machine.intrinsics.builtins.symbol_to_string_tag()) as u32);
    let descriptor = machine
        .own_descriptor(atomics, &tag_key)
        .expect("descriptor lookup succeeds")
        .expect("Atomics has Symbol.toStringTag");
    match descriptor {
        Property::Data {
            value,
            writable,
            enumerable,
            configurable,
        } => {
            assert!(!writable, "Atomics toStringTag must be non-writable");
            assert!(!enumerable, "Atomics toStringTag must be non-enumerable");
            assert!(configurable, "Atomics toStringTag must be configurable");
            assert!(
                machine
                    .string_value(value)
                    .is_some_and(|text| text.eq_ascii("Atomics")),
                "Atomics toStringTag value must be 'Atomics'"
            );
        }
        Property::Accessor { .. } => panic!("Atomics toStringTag must be a data property"),
    }
}
#[test]
fn atomics_global_binding_is_writable_and_configurable() {
    let module = blank_program("<test>");
    let mut host = TestHost;
    let mut machine = Machine::new(&module, &mut host, Limits::default());
    let global_this = machine
        .intrinsics
        .global("globalThis")
        .expect("globalThis is installed");
    let key = PropertyKey::Named(machine.intern_str("Atomics"));
    let descriptor = machine
        .own_descriptor(global_this, &key)
        .expect("descriptor lookup succeeds")
        .expect("Atomics is defined on globalThis");
    match descriptor {
        Property::Data {
            writable,
            enumerable,
            configurable,
            ..
        } => {
            assert!(writable, "Atomics global binding must be writable");
            assert!(!enumerable, "Atomics global binding must be non-enumerable");
            assert!(configurable, "Atomics global binding must be configurable");
        }
        Property::Accessor { .. } => panic!("Atomics global binding must be a data property"),
    }
}
#[test]
fn atomics_claims_exactly_the_methods_it_implements() {
    let module = blank_program("<test>");
    let mut host = TestHost;
    let mut machine = Machine::new(&module, &mut host, Limits::default());
    let atomics = machine
        .intrinsics
        .global("Atomics")
        .expect("Atomics is installed");
    let keys = machine
        .own_property_keys(atomics)
        .expect("Atomics is an object");
    let mut method_names: Vec<_> = keys
        .into_iter()
        .filter_map(|key| match key {
            PropertyKey::Named(name) => Some(machine.atoms.resolve(name).to_utf8_lossy()),
            _ => None,
        })
        .collect();
    method_names.sort();
    assert_eq!(
        method_names,
        [
            "add",
            "and",
            "compareExchange",
            "exchange",
            "isLockFree",
            "load",
            "notify",
            "or",
            "pause",
            "store",
            "sub",
            "wait",
            "waitAsync",
            "xor",
        ]
    );
}
#[test]
fn copied_globals_are_non_enumerable_and_still_readable() {
    let module = blank_program("<test>");
    let mut host = TestHost;
    let mut machine = Machine::new(&module, &mut host, Limits::default());
    let global_this = machine
        .intrinsics
        .global("globalThis")
        .expect("globalThis is installed");
    assert!(
        machine.enumerable_keys(global_this).unwrap().is_empty(),
        "fresh globalThis must not expose any copied globals to Object.keys/for...in"
    );
    for name in [
        "Atomics",
        "console",
        "process",
        "Object",
        "globalThis",
        "global",
    ] {
        assert!(
            machine.get_named_property(global_this, name).is_ok(),
            "{name} must still be directly accessible on globalThis"
        );
    }
}
#[test]
fn suppressed_error_constructor_keeps_both_errors_non_enumerable() {
    let module = blank_program("<test>");
    let mut host = TestHost;
    let mut machine = Machine::new(&module, &mut host, Limits::default());
    let constructor = machine
        .intrinsics
        .global("SuppressedError")
        .expect("SuppressedError exists");
    assert_eq!(
        machine.get_named_property(constructor, "length").unwrap(),
        Value::int32(3)
    );
    let error = Value::int32(11);
    let suppressed = Value::int32(22);
    let message = machine
        .allocate(HeapEntry::String(EcmaString::encode("outer")))
        .expect("message allocation succeeds");
    let result = machine
        .construct_value(constructor, &[error, suppressed, message])
        .expect("SuppressedError construction succeeds");
    assert_eq!(machine.get_named_property(result, "error").unwrap(), error);
    assert_eq!(
        machine.get_named_property(result, "suppressed").unwrap(),
        suppressed
    );
    let prototype = machine
        .get_named_property(constructor, "prototype")
        .unwrap();
    assert!(machine.inherits_from_prototype(result, prototype).unwrap());
    for (name, expected) in [("error", error), ("suppressed", suppressed)] {
        let key = PropertyKey::Named(machine.intern_str(name));
        let descriptor = machine
            .own_descriptor(result, &key)
            .unwrap()
            .expect("SuppressedError has an own error field");
        assert!(matches!(
            descriptor,
            Property::Data {
                value,
                writable: true,
                enumerable: false,
                configurable: true,
            } if value == expected
        ));
    }
}
#[test]
fn error_own_fields_are_non_enumerable() {
    let module = blank_program("<test>");
    let mut host = TestHost;
    let mut machine = Machine::new(&module, &mut host, Limits::default());
    let error_constructor = machine.intrinsics.global("Error").expect("Error exists");
    let message = machine
        .allocate(HeapEntry::String(EcmaString::encode("boom")))
        .expect("message allocation succeeds");
    let error = machine
        .construct_value(error_constructor, &[message])
        .expect("Error construction succeeds");
    assert!(
        machine.enumerable_keys(error).unwrap().is_empty(),
        "Error own fields must not appear in Object.keys / for...in"
    );
    let key = PropertyKey::Named(machine.intern_str("message"));
    let descriptor = machine
        .own_descriptor(error, &key)
        .expect("descriptor lookup succeeds")
        .expect("Error has an own message property");
    assert!(
        matches!(
            descriptor,
            Property::Data {
                writable: true,
                enumerable: false,
                configurable: true,
                ..
            }
        ),
        "message must be a non-enumerable writable configurable data property"
    );
    let key = PropertyKey::Named(machine.intern_str("stack"));
    let stack = machine
        .own_descriptor(error, &key)
        .expect("descriptor lookup succeeds")
        .expect("Error has an own stack property");
    assert!(
        matches!(
            stack,
            Property::Accessor {
                getter: Some(_),
                setter: Some(_),
                enumerable: false,
                configurable: true,
            }
        ),
        "stack must be a non-enumerable configurable accessor property"
    );
    let cause = machine
        .allocate(HeapEntry::Object {
            properties: PropertyMap::default(),
            prototype: Some(machine.intrinsics.object_prototype),
            extensible: true,
            boxed_primitive: None,
        })
        .expect("cause object allocation succeeds");
    let options = machine
        .allocate(HeapEntry::Object {
            properties: PropertyMap::default(),
            prototype: Some(machine.intrinsics.object_prototype),
            extensible: true,
            boxed_primitive: None,
        })
        .expect("options object allocation succeeds");
    machine
        .set_data_property(options, "cause", cause)
        .expect("options.cause set succeeds");
    let msg2 = machine
        .allocate(HeapEntry::String(EcmaString::encode("outer")))
        .expect("message allocation succeeds");
    let with_cause = machine
        .construct_value(error_constructor, &[msg2, options])
        .expect("Error with cause construction succeeds");
    let key = PropertyKey::Named(machine.intern_str("cause"));
    let cause_descriptor = machine
        .own_descriptor(with_cause, &key)
        .expect("descriptor lookup succeeds")
        .expect("Error has an own cause property");
    assert!(
        matches!(
            cause_descriptor,
            Property::Data {
                writable: true,
                enumerable: false,
                configurable: true,
                ..
            }
        ),
        "cause must be a non-enumerable writable configurable data property"
    );
    assert!(
        machine.enumerable_keys(with_cause).unwrap().is_empty(),
        "Error with cause must not expose any enumerable own fields"
    );
    let aggregate_constructor = machine
        .intrinsics
        .global("AggregateError")
        .expect("AggregateError exists");
    let errors_array = machine
        .allocate(HeapEntry::Array {
            kind: ArrayElementKind::for_elements(&[error]),
            elements: vec![error],
            properties: PropertyMap::default(),
            prototype: Some(machine.intrinsics.array_prototype),
            extensible: true,
            length_writable: true,
        })
        .expect("errors array allocation succeeds");
    let agg_message = machine
        .allocate(HeapEntry::String(EcmaString::encode("several")))
        .expect("message allocation succeeds");
    let aggregate = machine
        .construct_value(aggregate_constructor, &[errors_array, agg_message])
        .expect("AggregateError construction succeeds");
    assert!(
        machine.enumerable_keys(aggregate).unwrap().is_empty(),
        "AggregateError own fields must not appear in Object.keys / for...in"
    );
    for field in ["errors", "message"] {
        let key = PropertyKey::Named(machine.intern_str(field));
        let descriptor = machine
            .own_descriptor(aggregate, &key)
            .expect("descriptor lookup succeeds")
            .expect("AggregateError has an own {field} property");
        assert!(
            matches!(
                descriptor,
                Property::Data {
                    writable: true,
                    enumerable: false,
                    configurable: true,
                    ..
                }
            ),
            "{field} must be a non-enumerable writable configurable data property"
        );
    }
}
#[test]
fn define_descriptor_create_delete_refunds_property_charge() {
    let module = blank_program("<test>");
    let mut host = TestHost;
    let mut machine = Machine::new(&module, &mut host, Limits::default());
    let object = machine
        .allocate(HeapEntry::Object {
            properties: PropertyMap::default(),
            prototype: Some(machine.intrinsics.object_prototype),
            extensible: true,
            boxed_primitive: None,
        })
        .expect("object allocation succeeds");
    let index = machine
        .runtime_slot(object)
        .expect("object slot lookup succeeds")
        .expect("object has a runtime slot");
    let data_key = PropertyKey::Named(machine.intern_str("data"));
    let accessor_key = PropertyKey::Named(machine.intern_str("accessor"));
    let baseline_slot = machine.slot_bytes[index];
    let baseline_heap = machine.heap_bytes;
    for _ in 0..3 {
        machine
            .define_descriptor(
                object,
                data_key.clone(),
                Property::Data {
                    value: Value::int32(1),
                    writable: true,
                    enumerable: true,
                    configurable: true,
                },
            )
            .expect("data descriptor definition succeeds");
        assert!(
            machine
                .internal_delete(object, &data_key)
                .expect("delete succeeds"),
            "configurable data descriptor is removed"
        );
        machine
            .define_descriptor(
                object,
                accessor_key.clone(),
                Property::Accessor {
                    getter: Some(Value::int32(2)),
                    setter: None,
                    enumerable: true,
                    configurable: true,
                },
            )
            .expect("accessor descriptor definition succeeds");
        assert!(
            machine
                .internal_delete(object, &accessor_key)
                .expect("delete succeeds"),
            "configurable accessor descriptor is removed"
        );
        assert_eq!(machine.slot_bytes[index], baseline_slot);
        assert_eq!(machine.heap_bytes, baseline_heap);
        machine.assert_heap_ledger();
    }
}
#[test]
fn define_descriptor_fails_before_charging_when_heap_limit_is_exhausted() {
    let module = blank_program("<test>");
    let mut host = TestHost;
    let limits = Limits {
        max_heap_bytes: 2,
        ..Limits::default()
    };
    let mut machine = Machine::new(&module, &mut host, limits);
    let object = machine
        .allocate(HeapEntry::Object {
            properties: PropertyMap::default(),
            prototype: Some(machine.intrinsics.object_prototype),
            extensible: true,
            boxed_primitive: None,
        })
        .expect("object allocation succeeds");
    let index = machine
        .runtime_slot(object)
        .expect("object slot lookup succeeds")
        .expect("object has a runtime slot");
    let before_slot = machine.slot_bytes[index];
    let before_heap = machine.heap_bytes;
    let key = PropertyKey::Named(machine.intern_str("x"));
    assert!(matches!(
        machine.define_descriptor(
            object,
            key,
            Property::Data {
                value: Value::int32(1),
                writable: true,
                enumerable: true,
                configurable: true,
            },
        ),
        Err(EvalFailure::Runtime(
            crate::RuntimeErrorKind::HeapByteLimitExceeded { limit: 2 }
        ))
    ));
    assert_eq!(machine.slot_bytes[index], before_slot);
    assert_eq!(machine.heap_bytes, before_heap);
    machine.assert_heap_ledger();
}
#[test]
fn array_length_redefinition_failure_refunds_speculative_charge() {
    let module = blank_program("<test>");
    let mut host = TestHost;
    let mut machine = Machine::new(&module, &mut host, Limits::default());
    let array = machine
        .allocate(HeapEntry::Array {
            kind: ArrayElementKind::for_elements(&[
                Value::int32(1),
                Value::int32(2),
                Value::int32(3),
            ]),
            elements: vec![Value::int32(1), Value::int32(2), Value::int32(3)],
            properties: PropertyMap::default(),
            prototype: Some(machine.intrinsics.array_prototype),
            extensible: true,
            length_writable: true,
        })
        .expect("array allocation succeeds");
    let index = machine
        .runtime_slot(array)
        .expect("array slot lookup succeeds")
        .expect("array has a runtime slot");
    let length_key = PropertyKey::Named(machine.intern_str("length"));
    machine
        .define_descriptor(
            array,
            length_key.clone(),
            Property::Data {
                value: Value::int32(3),
                writable: false,
                enumerable: false,
                configurable: false,
            },
        )
        .expect("freezing array length succeeds");
    let baseline_slot = machine.slot_bytes[index];
    let baseline_heap = machine.heap_bytes;
    for _ in 0..10 {
        assert!(matches!(
            machine.define_descriptor(
                array,
                length_key.clone(),
                Property::Data {
                    value: Value::int32(1_000_000),
                    writable: false,
                    enumerable: false,
                    configurable: false,
                },
            ),
            Err(EvalFailure::Throw(ThrowOrigin::TypeError { .. }))
        ));
        assert_eq!(machine.slot_bytes[index], baseline_slot);
        assert_eq!(machine.heap_bytes, baseline_heap);
    }
    machine.assert_heap_ledger();
}
#[test]
fn load_own_descriptor_slot_covers_absent_data_accessor_and_shape_mismatch() {
    let module = blank_program("<test>");
    let mut host = TestHost;
    let mut machine = Machine::new(&module, &mut host, Limits::default());
    let object = machine
        .allocate(HeapEntry::Object {
            properties: PropertyMap::default(),
            prototype: Some(machine.intrinsics.object_prototype),
            extensible: true,
            boxed_primitive: None,
        })
        .expect("object allocation succeeds");
    let missing = allocate_string(&mut machine, EcmaString::encode("missing")).unwrap();
    let data_key = allocate_string(&mut machine, EcmaString::encode("data")).unwrap();
    let accessor_key = allocate_string(&mut machine, EcmaString::encode("accessor")).unwrap();
    let data_pk = PropertyKey::Named(machine.intern_str("data"));
    let accessor_pk = PropertyKey::Named(machine.intern_str("accessor"));
    let getter = Value::int32(1);
    let setter = Value::int32(2);
    assert_eq!(
        machine
            .load_own_descriptor_slot(object, missing, DescriptorSlot::Value)
            .unwrap(),
        Value::UNDEFINED,
        "absent property yields undefined"
    );
    machine
        .define_descriptor(
            object,
            data_pk.clone(),
            Property::Data {
                value: Value::int32(7),
                writable: false,
                enumerable: true,
                configurable: false,
            },
        )
        .unwrap();
    assert_eq!(
        machine
            .load_own_descriptor_slot(object, data_key, DescriptorSlot::Value)
            .unwrap(),
        Value::int32(7)
    );
    assert_eq!(
        machine
            .load_own_descriptor_slot(object, data_key, DescriptorSlot::Getter)
            .unwrap(),
        Value::UNDEFINED,
        "data/getter shape mismatch yields undefined"
    );
    machine
        .define_descriptor(
            object,
            accessor_pk,
            Property::Accessor {
                getter: Some(getter),
                setter: Some(setter),
                enumerable: false,
                configurable: true,
            },
        )
        .unwrap();
    assert_eq!(
        machine
            .load_own_descriptor_slot(object, accessor_key, DescriptorSlot::Getter)
            .unwrap(),
        getter
    );
    assert_eq!(
        machine
            .load_own_descriptor_slot(object, accessor_key, DescriptorSlot::Setter)
            .unwrap(),
        setter
    );
    assert_eq!(
        machine
            .load_own_descriptor_slot(object, accessor_key, DescriptorSlot::Value)
            .unwrap(),
        Value::UNDEFINED,
        "accessor/value shape mismatch yields undefined"
    );
}
#[test]
fn define_own_descriptor_slot_creates_absent_preserves_attrs_and_rejects_shape_mismatch() {
    let module = blank_program("<test>");
    let mut host = TestHost;
    let mut machine = Machine::new(&module, &mut host, Limits::default());
    let object = machine
        .allocate(HeapEntry::Object {
            properties: PropertyMap::default(),
            prototype: Some(machine.intrinsics.object_prototype),
            extensible: true,
            boxed_primitive: None,
        })
        .expect("object allocation succeeds");
    let data_key = allocate_string(&mut machine, EcmaString::encode("data")).unwrap();
    let accessor_key = allocate_string(&mut machine, EcmaString::encode("accessor")).unwrap();
    let missing = allocate_string(&mut machine, EcmaString::encode("missing")).unwrap();
    let missing_getter =
        allocate_string(&mut machine, EcmaString::encode("missingGetter")).unwrap();
    let data_pk = PropertyKey::Named(machine.intern_str("data"));
    let accessor_pk = PropertyKey::Named(machine.intern_str("accessor"));
    let missing_pk = PropertyKey::Named(machine.intern_str("missing"));
    let missing_getter_pk = PropertyKey::Named(machine.intern_str("missingGetter"));
    let getter = Value::int32(11);
    let setter = Value::int32(22);
    let next_getter = Value::int32(33);
    let next_value = Value::int32(44);
    machine
        .define_own_descriptor_slot(object, missing, next_value, DescriptorSlot::Value)
        .unwrap();
    assert!(matches!(
        machine.own_descriptor(object, &missing_pk).unwrap(),
        Some(Property::Data {
            value,
            writable: true,
            enumerable: false,
            configurable: true,
        }) if value == next_value
    ));
    machine
        .define_own_descriptor_slot(object, missing_getter, getter, DescriptorSlot::Getter)
        .unwrap();
    assert!(matches!(
        machine.own_descriptor(object, &missing_getter_pk).unwrap(),
        Some(Property::Accessor {
            getter: Some(g),
            setter: None,
            enumerable: false,
            configurable: true,
        }) if g == getter
    ));
    machine
        .define_descriptor(
            object,
            data_pk.clone(),
            Property::Data {
                value: Value::int32(1),
                writable: false,
                enumerable: true,
                configurable: false,
            },
        )
        .unwrap();
    assert!(matches!(
        machine.define_own_descriptor_slot(object, data_key, next_value, DescriptorSlot::Value),
        Err(EvalFailure::Throw(ThrowOrigin::TypeError {
            operation: "Cannot redefine property: cannot change value of non-writable property"
        }))
    ));
    assert!(matches!(
        machine.own_descriptor(object, &data_pk).unwrap(),
        Some(Property::Data {
            value,
            writable: false,
            enumerable: true,
            configurable: false,
        }) if value == Value::int32(1)
    ));
    assert!(matches!(
        machine.define_own_descriptor_slot(object, data_key, getter, DescriptorSlot::Getter),
        Err(EvalFailure::Throw(ThrowOrigin::TypeError {
            operation: "decorator replacement changes descriptor shape"
        }))
    ));
    machine
        .define_descriptor(
            object,
            accessor_pk.clone(),
            Property::Accessor {
                getter: Some(getter),
                setter: Some(setter),
                enumerable: false,
                configurable: true,
            },
        )
        .unwrap();
    machine
        .define_own_descriptor_slot(object, accessor_key, next_getter, DescriptorSlot::Getter)
        .unwrap();
    assert!(matches!(
        machine.own_descriptor(object, &accessor_pk).unwrap(),
        Some(Property::Accessor {
            getter: Some(g),
            setter: Some(s),
            enumerable: false,
            configurable: true,
        }) if g == next_getter && s == setter
    ));
    assert!(matches!(
        machine.define_own_descriptor_slot(object, accessor_key, next_value, DescriptorSlot::Value),
        Err(EvalFailure::Throw(ThrowOrigin::TypeError {
            operation: "decorator replacement changes descriptor shape"
        }))
    ));
}
#[test]
fn load_own_descriptor_slot_is_own_only_and_non_invoking() {
    let module = blank_program("<test>");
    let mut host = TestHost;
    let mut machine = Machine::new(&module, &mut host, Limits::default());
    let proto = machine
        .allocate(HeapEntry::Object {
            properties: PropertyMap::default(),
            prototype: Some(machine.intrinsics.object_prototype),
            extensible: true,
            boxed_primitive: None,
        })
        .unwrap();
    let object = machine
        .allocate(HeapEntry::Object {
            properties: PropertyMap::default(),
            prototype: Some(proto),
            extensible: true,
            boxed_primitive: None,
        })
        .unwrap();
    let inherited_key = allocate_string(&mut machine, EcmaString::encode("inherited")).unwrap();
    let accessor_key = allocate_string(&mut machine, EcmaString::encode("accessor")).unwrap();
    let inherited_pk = PropertyKey::Named(machine.intern_str("inherited"));
    let accessor_pk = PropertyKey::Named(machine.intern_str("accessor"));
    machine
        .define_descriptor(
            proto,
            inherited_pk,
            Property::Data {
                value: Value::int32(99),
                writable: true,
                enumerable: true,
                configurable: true,
            },
        )
        .unwrap();
    assert_eq!(
        machine
            .load_own_descriptor_slot(object, inherited_key, DescriptorSlot::Value)
            .unwrap(),
        Value::UNDEFINED,
        "inherited prototype data must not be visible to own-slot load"
    );
    let getter = install_function(
        &mut machine.heap,
        &mut machine.atoms,
        &mut machine.shapes,
        &mut machine.intrinsics.builtins,
        crate::intrinsics::BuiltinDef {
            name: "counting getter",
            length: 0,
            handler: |_machine, _this, _args, _constructing| {
                panic!("LoadOwnDescriptorSlot must not invoke accessors");
            },
        },
    );
    machine
        .define_descriptor(
            object,
            accessor_pk,
            Property::Accessor {
                getter: Some(getter),
                setter: None,
                enumerable: false,
                configurable: true,
            },
        )
        .unwrap();
    assert_eq!(
        machine
            .load_own_descriptor_slot(object, accessor_key, DescriptorSlot::Getter)
            .unwrap(),
        getter,
        "Getter slot returns the getter function without calling it"
    );
}
#[test]
fn descriptor_slot_helpers_coerce_key_objects_once_to_produced_property_key() {
    fn key_to_string<H: Host>(
        machine: &mut Machine<'_, H>,
        this: Value,
        _args: &[Value],
        _constructing: bool,
    ) -> Result<BuiltinOutcome, EvalFailure> {
        let calls = machine.get_named_property(this, "calls")?;
        let next = match calls.decode() {
            Some(Decoded::Int32(raw)) => raw.wrapping_add(1),
            _ => 1,
        };
        machine.set_data_property(this, "calls", Value::int32(next))?;
        let produced = machine.get_named_property(this, "produced")?;
        Ok(BuiltinOutcome::Value(produced))
    }
    let module = blank_program("<test>");
    let mut host = TestHost;
    let mut machine = Machine::new(&module, &mut host, Limits::default());
    let object = machine
        .allocate(HeapEntry::Object {
            properties: PropertyMap::default(),
            prototype: Some(machine.intrinsics.object_prototype),
            extensible: true,
            boxed_primitive: None,
        })
        .expect("object allocation succeeds");
    let produced = allocate_string(&mut machine, EcmaString::encode("produced-key")).unwrap();
    let produced_pk = PropertyKey::Named(machine.intern_str("produced-key"));
    machine
        .define_descriptor(
            object,
            produced_pk.clone(),
            Property::Data {
                value: Value::int32(7),
                writable: true,
                enumerable: false,
                configurable: true,
            },
        )
        .unwrap();
    let key_object = machine
        .allocate(HeapEntry::Object {
            properties: PropertyMap::default(),
            prototype: Some(machine.intrinsics.object_prototype),
            extensible: true,
            boxed_primitive: None,
        })
        .unwrap();
    machine
        .set_data_property(key_object, "calls", Value::int32(0))
        .unwrap();
    machine
        .set_data_property(key_object, "produced", produced)
        .unwrap();
    let to_string = install_function(
        &mut machine.heap,
        &mut machine.atoms,
        &mut machine.shapes,
        &mut machine.intrinsics.builtins,
        crate::intrinsics::BuiltinDef {
            name: "descriptor key toString",
            length: 0,
            handler: key_to_string::<TestHost>,
        },
    );
    machine
        .set_data_property(key_object, "toString", to_string)
        .unwrap();
    assert_eq!(
        machine
            .load_own_descriptor_slot(object, key_object, DescriptorSlot::Value)
            .unwrap(),
        Value::int32(7),
        "load must select the property key produced by key conversion"
    );
    assert_eq!(
        machine.get_named_property(key_object, "calls").unwrap(),
        Value::int32(1),
        "load must coerce the key object exactly once"
    );
    let define_key = machine
        .allocate(HeapEntry::Object {
            properties: PropertyMap::default(),
            prototype: Some(machine.intrinsics.object_prototype),
            extensible: true,
            boxed_primitive: None,
        })
        .unwrap();
    machine
        .set_data_property(define_key, "calls", Value::int32(0))
        .unwrap();
    machine
        .set_data_property(define_key, "produced", produced)
        .unwrap();
    machine
        .set_data_property(define_key, "toString", to_string)
        .unwrap();
    machine
        .define_own_descriptor_slot(object, define_key, Value::int32(99), DescriptorSlot::Value)
        .unwrap();
    assert_eq!(
        machine.get_named_property(define_key, "calls").unwrap(),
        Value::int32(1),
        "define must coerce the key object exactly once"
    );
    assert!(
        matches!(
            machine.own_descriptor(object, &produced_pk).unwrap(),
            Some(Property::Data {
                value,
                writable: true,
                enumerable: false,
                configurable: true,
            }) if value == Value::int32(99)
        ),
        "define must write through the produced property key"
    );
}
#[test]
fn define_descriptor_rejects_redefinition_of_non_configurable_property() {
    let module = blank_program("<test>");
    let mut host = TestHost;
    let mut machine = Machine::new(&module, &mut host, Limits::default());
    let object = machine
        .allocate(HeapEntry::Object {
            properties: PropertyMap::default(),
            prototype: Some(machine.intrinsics.object_prototype),
            extensible: true,
            boxed_primitive: None,
        })
        .expect("object allocation succeeds");
    let index = machine
        .runtime_slot(object)
        .expect("object slot lookup succeeds")
        .expect("object has a runtime slot");
    let key = PropertyKey::Named(machine.intern_str("x"));
    // Install a writable, configurable data property, then freeze so it
    // becomes non-writable and non-configurable.
    machine
        .define_descriptor(
            object,
            key.clone(),
            Property::Data {
                value: Value::int32(1),
                writable: true,
                enumerable: true,
                configurable: true,
            },
        )
        .unwrap();
    machine.mark_frozen(object).unwrap();
    let baseline_slot = machine.slot_bytes[index];
    let baseline_heap = machine.heap_bytes;
    // Redefining the frozen property's value through the internal
    assert!(matches!(
        machine.define_descriptor(
            object,
            key.clone(),
            Property::Data {
                value: Value::int32(2),
                writable: false,
                enumerable: true,
                configurable: false,
            },
        ),
        Err(EvalFailure::Throw(ThrowOrigin::TypeError {
            operation: "Cannot redefine property: cannot change value of non-writable property"
        }))
    ));
    assert_eq!(machine.slot_bytes[index], baseline_slot);
    assert_eq!(machine.heap_bytes, baseline_heap);
    assert_eq!(
        machine.get_named_property(object, "x").unwrap(),
        Value::int32(1),
        "frozen value must be unchanged"
    );
    assert!(matches!(
        machine.define_descriptor(
            object,
            key.clone(),
            Property::Accessor {
                getter: Some(Value::int32(9)),
                setter: None,
                enumerable: true,
                configurable: false,
            },
        ),
        Err(EvalFailure::Throw(ThrowOrigin::TypeError {
            operation: "Cannot redefine property: cannot convert non-configurable data property to accessor"
        }))
    ));
    assert_eq!(machine.slot_bytes[index], baseline_slot);
    let key_value = allocate_string(&mut machine, EcmaString::encode("x")).unwrap();
    assert!(matches!(
        machine.define_own_descriptor_slot(
            object,
            key_value,
            Value::int32(5),
            DescriptorSlot::Value
        ),
        Err(EvalFailure::Throw(ThrowOrigin::TypeError {
            operation: "Cannot redefine property: cannot change value of non-writable property"
        }))
    ));
    assert_eq!(
        machine.get_named_property(object, "x").unwrap(),
        Value::int32(1),
        "frozen value must be unchanged after slot write"
    );
    machine.assert_heap_ledger();
}
#[test]
fn bootstrap_installation_bypasses_descriptor_validation() {
    let module = blank_program("<test>");
    let mut host = TestHost;
    let mut machine = Machine::new(&module, &mut host, Limits::default());
    let object = machine
        .allocate(HeapEntry::Object {
            properties: PropertyMap::default(),
            prototype: Some(machine.intrinsics.object_prototype),
            extensible: true,
            boxed_primitive: None,
        })
        .expect("object allocation succeeds");
    define_data(
        &mut machine.heap,
        &mut machine.atoms,
        &mut machine.shapes,
        object,
        "bootstrap",
        Value::int32(42),
    );
    define_frozen_data(
        &mut machine.heap,
        &mut machine.atoms,
        &mut machine.shapes,
        object,
        "sealed",
        Value::int32(99),
    );
    assert_eq!(
        machine.get_named_property(object, "bootstrap").unwrap(),
        Value::int32(42)
    );
    assert_eq!(
        machine.get_named_property(object, "sealed").unwrap(),
        Value::int32(99)
    );
}
