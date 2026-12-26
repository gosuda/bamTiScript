use super::*;
use crate::intrinsics::builtins::test_support::{TestHost, blank_program, ordinary_object};
use crate::intrinsics::{BuiltinDef, native_function};
use crate::{Limits, ThrowOrigin};

fn with_machine(test: impl FnOnce(&mut Machine<'_, TestHost>)) {
    let program = blank_program("typed-array methods");
    let mut host = TestHost;
    let mut machine = Machine::new(&program, &mut host, Limits::default());
    test(&mut machine);
}

fn value(outcome: BuiltinOutcome) -> Value {
    let BuiltinOutcome::Value(value) = outcome else {
        panic!("TypedArray builtin did not complete with a value")
    };
    value
}

fn typed_array(machine: &mut Machine<'_, TestHost>, name: &str, values: &[Value]) -> Value {
    let constructor = machine
        .intrinsics
        .global(name)
        .expect("constructor is installed");
    let view = machine
        .construct_value(constructor, &[crate::number_value(values.len() as f64)])
        .expect("TypedArray construction succeeds");
    for (index, value) in values.iter().copied().enumerate() {
        assert!(write_element(machine, view, index, value).unwrap());
    }
    view
}

fn native(
    machine: &mut Machine<'_, TestHost>,
    name: &'static str,
    handler: BuiltinHandler<TestHost>,
) -> Value {
    let id = machine.intrinsics.builtins.register(BuiltinDef {
        name,
        length: 2,
        handler,
    });
    native_function(
        &mut machine.heap,
        &mut machine.atoms,
        &mut machine.shapes,
        id,
        name,
        2,
    )
}

fn decoded_numbers(machine: &mut Machine<'_, TestHost>, view: Value) -> Vec<f64> {
    typed_values(machine, view)
        .unwrap()
        .into_iter()
        .map(|value| match value.decode() {
            Some(Decoded::Int32(value)) => f64::from(value as i32),
            Some(Decoded::Number(value)) => value,
            _ => panic!("expected Number element"),
        })
        .collect()
}

fn compare_tens<H: Host>(
    machine: &mut Machine<'_, H>,
    _this: Value,
    args: &[Value],
    _constructing: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    let left = number(machine, args[0])?;
    let right = number(machine, args[1])?;
    Ok(BuiltinOutcome::Value(crate::number_value(
        (left / 10.0).trunc() - (right / 10.0).trunc(),
    )))
}

fn detach_sort_source<H: Host>(
    machine: &mut Machine<'_, H>,
    _this: Value,
    _args: &[Value],
    _constructing: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    let global = machine
        .intrinsics
        .global("globalThis")
        .expect("globalThis is installed");
    let source = machine.get_named_property(global, "typedArraySortSource")?;
    let buffer = view_fields(machine, source)?.buffer;
    ArrayBufferHandle::from_value(machine, buffer)?.detach(machine, Value::UNDEFINED)?;
    Ok(BuiltinOutcome::Value(Value::int32(0)))
}

fn mark_offset_coercion<H: Host>(
    machine: &mut Machine<'_, H>,
    _this: Value,
    _args: &[Value],
    _constructing: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    let global = machine
        .intrinsics
        .global("globalThis")
        .expect("globalThis is installed");
    machine.set_data_property(global, "typedArrayOffsetCoerced", Value::TRUE)?;
    Ok(BuiltinOutcome::Value(Value::int32(0)))
}

fn detach_fill_source<H: Host>(
    machine: &mut Machine<'_, H>,
    _this: Value,
    _args: &[Value],
    _constructing: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    let global = machine
        .intrinsics
        .global("globalThis")
        .expect("globalThis is installed");
    let source = machine.get_named_property(global, "typedArrayFillSource")?;
    let buffer = view_fields(machine, source)?.buffer;
    ArrayBufferHandle::from_value(machine, buffer)?.detach(machine, Value::UNDEFINED)?;
    Ok(BuiltinOutcome::Value(Value::int32(9)))
}

#[test]
fn sort_mutates_with_numeric_and_custom_stable_ordering() {
    with_machine(|machine| {
        let source = typed_array(
            machine,
            "Float64Array",
            &[
                crate::number_value(f64::NAN),
                crate::number_value(0.0),
                Value::number(-0.0),
                crate::number_value(2.0),
                crate::number_value(1.0),
            ],
        );
        assert_eq!(value(sort(machine, source, &[], false).unwrap()), source);
        let numbers = decoded_numbers(machine, source);
        assert!(numbers[0] == 0.0 && numbers[0].is_sign_negative());
        assert!(numbers[1] == 0.0 && numbers[1].is_sign_positive());
        assert_eq!(&numbers[2..4], &[1.0, 2.0]);
        assert!(numbers[4].is_nan());

        let source = typed_array(
            machine,
            "Int16Array",
            &[
                Value::int32(21),
                Value::int32(10),
                Value::int32(20),
                Value::int32(11),
                Value::int32(12),
            ],
        );
        let compare = native(machine, "compare tens", compare_tens::<TestHost>);
        sort(machine, source, &[compare], false).unwrap();
        assert_eq!(
            decoded_numbers(machine, source),
            vec![10.0, 11.0, 12.0, 21.0, 20.0]
        );
    });
}

#[test]
fn to_reversed_ignores_species_and_does_not_mutate_source() {
    with_machine(|machine| {
        let source = typed_array(
            machine,
            "Uint8Array",
            &[Value::int32(1), Value::int32(2), Value::int32(3)],
        );
        let species_holder = ordinary_object(machine);
        let species = machine.intrinsics.global("Int16Array").unwrap();
        let species_key =
            PropertyKey::Symbol(heap_index(machine.intrinsics.builtins.symbol_species()) as u32);
        machine
            .set_data_property_key(species_holder, species_key, species)
            .unwrap();
        machine
            .set_data_property(source, "constructor", species_holder)
            .unwrap();
        let reversed = value(to_reversed(machine, source, &[], false).unwrap());
        assert_ne!(reversed, source);
        assert_eq!(
            view_fields(machine, reversed).unwrap().kind,
            ElementKind::Uint8
        );
        assert_eq!(decoded_numbers(machine, reversed), vec![3.0, 2.0, 1.0]);
        assert_eq!(decoded_numbers(machine, source), vec![1.0, 2.0, 3.0]);
    });
}

#[test]
fn to_sorted_orders_bigints_and_uses_captured_values_after_detach() {
    with_machine(|machine| {
        let values = ["10", "-1", "2"].map(|text| {
            machine
                .allocate(HeapEntry::BigInt(text.to_owned()))
                .expect("BigInt allocation succeeds")
        });
        let source = typed_array(machine, "BigInt64Array", &values);
        let sorted = value(to_sorted(machine, source, &[], false).unwrap());
        assert_ne!(sorted, source);
        assert_eq!(
            debug_elements(machine, sorted, usize::MAX).unwrap().2,
            vec!["-1", "2", "10"]
        );
        assert_eq!(
            debug_elements(machine, source, usize::MAX).unwrap().2,
            vec!["10", "-1", "2"]
        );

        let source = typed_array(machine, "Uint8Array", &[Value::int32(2), Value::int32(1)]);
        let global = machine.intrinsics.global("globalThis").unwrap();
        machine
            .set_data_property(global, "typedArraySortSource", source)
            .unwrap();
        let compare = native(
            machine,
            "detach sort source",
            detach_sort_source::<TestHost>,
        );
        let copied = value(to_sorted(machine, source, &[compare], false).unwrap());
        assert_eq!(decoded_numbers(machine, copied), vec![2.0, 1.0]);
        let source_buffer = view_fields(machine, source).unwrap().buffer;
        assert!(
            ArrayBufferHandle::from_value(machine, source_buffer)
                .unwrap()
                .is_detached(machine)
        );
    });
}

#[test]
fn with_converts_before_range_check_and_ignores_species() {
    with_machine(|machine| {
        let one = machine
            .allocate(HeapEntry::BigInt("1".to_owned()))
            .expect("BigInt allocation succeeds");
        let two = machine
            .allocate(HeapEntry::BigInt("2".to_owned()))
            .expect("BigInt allocation succeeds");
        let source = typed_array(machine, "BigInt64Array", &[one, two]);
        assert!(matches!(
            with(machine, source, &[Value::int32(4), Value::int32(9)], false),
            Err(EvalFailure::Throw(ThrowOrigin::TypeError { .. }))
        ));

        let species_holder = ordinary_object(machine);
        let species = machine.intrinsics.global("Uint8Array").unwrap();
        let species_key =
            PropertyKey::Symbol(heap_index(machine.intrinsics.builtins.symbol_species()) as u32);
        machine
            .set_data_property_key(species_holder, species_key, species)
            .unwrap();
        machine
            .set_data_property(source, "constructor", species_holder)
            .unwrap();
        let nine = machine
            .allocate(HeapEntry::BigInt("9".to_owned()))
            .expect("BigInt allocation succeeds");
        let copied = value(with(machine, source, &[Value::int32(u32::MAX), nine], false).unwrap());
        assert_ne!(copied, source);
        assert_eq!(
            view_fields(machine, copied).unwrap().kind,
            ElementKind::BigInt64
        );
        assert_eq!(
            debug_elements(machine, copied, usize::MAX).unwrap().2,
            vec!["1", "9"]
        );
        assert_eq!(
            debug_elements(machine, source, usize::MAX).unwrap().2,
            vec!["1", "2"]
        );
    });
}

#[test]
fn debug_elements_returns_bounded_prefix_and_total_length() {
    with_machine(|machine| {
        let elements = vec![Value::int32(7); 150];
        let view = typed_array(machine, "Uint8Array", &elements);
        let (kind, total, prefix) = debug_elements(machine, view, 100).unwrap();
        assert_eq!(kind, ElementKind::Uint8);
        assert_eq!(total, 150);
        assert_eq!(prefix.len(), 100);
        assert!(prefix.iter().all(|value| value == "7"));
    });
}

#[test]
fn to_string_delegates_to_array_prototype_join() {
    with_machine(|machine| {
        let view = typed_array(machine, "Uint8Array", &[Value::int32(1), Value::int32(2)]);
        let to_string = machine.get_named_property(view, "toString").unwrap();
        let result = machine.call_value(to_string, view, &[]).unwrap();
        assert!(
            machine
                .string_value(result)
                .is_some_and(|text| text.eq_ascii("1,2"))
        );
    });
}

#[test]
fn base64_and_hex_methods_round_trip_uint8_data() {
    with_machine(|machine| {
        let constructor = machine.intrinsics.global("Uint8Array").unwrap();
        let source = allocate_string(machine, EcmaString::encode("SGVsbG8=")).unwrap();
        let decoded = value(from_base64(machine, constructor, &[source], false).unwrap());
        assert_eq!(
            decoded_numbers(machine, decoded),
            vec![72.0, 101.0, 108.0, 108.0, 111.0]
        );
        let encoded = value(to_base64(machine, decoded, &[], false).unwrap());
        assert!(
            machine
                .string_value(encoded)
                .is_some_and(|text| text.eq_ascii("SGVsbG8="))
        );

        let hex = value(to_hex(machine, decoded, &[], false).unwrap());
        assert!(
            machine
                .string_value(hex)
                .is_some_and(|text| text.eq_ascii("48656c6c6f"))
        );
        let decoded =
            value(from_hex(machine, constructor, &[hex], false).expect("valid hex decodes"));
        assert_eq!(
            decoded_numbers(machine, decoded),
            vec![72.0, 101.0, 108.0, 108.0, 111.0]
        );
    });
}

#[test]
fn encoding_methods_validate_strings_capacity_partial_errors_and_options() {
    with_machine(|machine| {
        let target = typed_array(machine, "Uint8Array", &[Value::int32(0), Value::int32(0)]);
        let source = allocate_string(machine, EcmaString::encode("AQI=")).unwrap();
        let result = value(set_from_base64(machine, target, &[source], false).unwrap());
        assert_eq!(
            machine.get_named_property(result, "read").unwrap(),
            crate::number_value(4.0)
        );
        assert_eq!(
            machine.get_named_property(result, "written").unwrap(),
            crate::number_value(2.0)
        );
        assert_eq!(decoded_numbers(machine, target), vec![1.0, 2.0]);

        let short = typed_array(machine, "Uint8Array", &[Value::int32(9)]);
        let full_chunk = allocate_string(machine, EcmaString::encode("TWFu")).unwrap();
        let result = value(set_from_base64(machine, short, &[full_chunk], false).unwrap());
        assert_eq!(
            machine.get_named_property(result, "read").unwrap(),
            crate::number_value(0.0)
        );
        assert_eq!(
            machine.get_named_property(result, "written").unwrap(),
            crate::number_value(0.0)
        );
        assert_eq!(decoded_numbers(machine, short), vec![9.0]);

        let padded = allocate_string(machine, EcmaString::encode("TQ==")).unwrap();
        let result = value(set_from_base64(machine, short, &[padded], false).unwrap());
        assert_eq!(
            machine.get_named_property(result, "read").unwrap(),
            crate::number_value(4.0)
        );
        assert_eq!(decoded_numbers(machine, short), vec![77.0]);

        let partial_target = typed_array(
            machine,
            "Uint8Array",
            &[
                Value::int32(0),
                Value::int32(0),
                Value::int32(0),
                Value::int32(0),
            ],
        );
        let invalid = allocate_string(machine, EcmaString::encode("TWFu$")).unwrap();
        let Err(EvalFailure::ThrowValue(error)) =
            set_from_base64(machine, partial_target, &[invalid], false)
        else {
            panic!("invalid base64 input throws SyntaxError after its valid prefix")
        };
        assert_eq!(
            decoded_numbers(machine, partial_target),
            vec![77.0, 97.0, 110.0, 0.0]
        );
        let syntax_error = machine
            .intrinsics
            .builtins
            .id_named("SyntaxError")
            .expect("SyntaxError is installed");
        assert_eq!(
            machine.internal_get_prototype_of(error).unwrap(),
            Some(machine.intrinsics.error_prototype(syntax_error))
        );

        let options = ordinary_object(machine);
        let strict = allocate_string(machine, EcmaString::encode("strict")).unwrap();
        machine
            .set_data_property(options, "lastChunkHandling", strict)
            .unwrap();
        let overflow = allocate_string(machine, EcmaString::encode("TR==")).unwrap();
        assert!(matches!(
            set_from_base64(machine, short, &[overflow, options], false),
            Err(EvalFailure::ThrowValue(_))
        ));

        let invalid_options = ordinary_object(machine);
        machine
            .set_data_property(invalid_options, "alphabet", Value::int32(1))
            .unwrap();
        let uint8_constructor = machine.intrinsics.global("Uint8Array").unwrap();
        assert!(matches!(
            from_base64(
                machine,
                uint8_constructor,
                &[padded, invalid_options],
                false,
            ),
            Err(EvalFailure::Throw(ThrowOrigin::TypeError { .. }))
        ));
        assert!(matches!(
            from_hex(machine, uint8_constructor, &[Value::int32(255)], false,),
            Err(EvalFailure::Throw(ThrowOrigin::TypeError { .. }))
        ));

        let hex_target = typed_array(machine, "Uint8Array", &[Value::int32(0), Value::int32(0)]);
        let invalid_hex = allocate_string(machine, EcmaString::encode("ffgg")).unwrap();
        assert!(matches!(
            set_from_hex(machine, hex_target, &[invalid_hex], false),
            Err(EvalFailure::ThrowValue(_))
        ));
        assert_eq!(decoded_numbers(machine, hex_target), vec![255.0, 0.0]);

        let int16 = machine.intrinsics.global("Int16Array").unwrap();
        let decoded = value(from_base64(machine, int16, &[padded], false).unwrap());
        assert_eq!(
            view_fields(machine, decoded).unwrap().kind,
            ElementKind::Uint8
        );
    });
}

#[test]
fn all_families_round_trip_their_content_type_and_signed_values() {
    with_machine(|machine| {
        let minus_one_bigint = machine
            .allocate(HeapEntry::BigInt("-1".to_owned()))
            .expect("BigInt allocation succeeds");
        for kind in ElementKind::ALL {
            let input = if kind.is_bigint() {
                minus_one_bigint
            } else {
                crate::number_value(-1.0)
            };
            let view = typed_array(machine, kind.name(), &[input]);
            let fields = view_fields(machine, view).unwrap();
            assert_eq!(
                fields.kind,
                kind,
                "{} stores its own element kind",
                kind.name()
            );
            assert_eq!(validated(machine, view).unwrap().1, 1);
            let value = read_element(machine, view, 0).unwrap();
            if kind.is_bigint() {
                assert!(bigint::bigint_from_value(machine, value).unwrap().is_some());
            } else {
                assert!(matches!(
                    value.decode(),
                    Some(Decoded::Int32(_) | Decoded::Number(_))
                ));
            }
        }
        let int8 = typed_array(machine, "Int8Array", &[crate::number_value(-1.0)]);
        assert_eq!(decoded_numbers(machine, int8), vec![-1.0]);
        let clamped = typed_array(
            machine,
            "Uint8ClampedArray",
            &[
                crate::number_value(2.5),
                crate::number_value(3.5),
                crate::number_value(254.5),
            ],
        );
        assert_eq!(decoded_numbers(machine, clamped), vec![2.0, 4.0, 254.0]);
        for name in ["Float16Array", "Float32Array", "Float64Array"] {
            let view = typed_array(machine, name, &[Value::number(-0.0)]);
            let value = decoded_numbers(machine, view)[0];
            assert!(
                value == 0.0 && value.is_sign_negative(),
                "{name} preserves -0"
            );
        }
    });
}

#[test]
fn resizable_views_track_whole_elements_and_fixed_views_recover() {
    with_machine(|machine| {
        let handle = ArrayBufferHandle::allocate(machine, 8, Some(16)).unwrap();
        let constructor = machine.intrinsics.global("Uint16Array").unwrap();
        let tracking = machine
            .construct_value(constructor, &[handle.value(), Value::int32(2)])
            .unwrap();
        let fixed = machine
            .construct_value(
                constructor,
                &[handle.value(), Value::int32(2), Value::int32(3)],
            )
            .unwrap();
        assert_eq!(
            typed_array_bounds(machine, tracking)
                .unwrap()
                .element_length,
            3
        );
        assert_eq!(
            typed_array_bounds(machine, tracking).unwrap().byte_length,
            6
        );

        handle.resize(machine, 7).unwrap();
        let tracking_bounds = typed_array_bounds(machine, tracking).unwrap();
        assert_eq!(tracking_bounds.element_length, 2);
        assert_eq!(tracking_bounds.byte_length, 4);
        assert_eq!(
            typed_array_bounds(machine, fixed).unwrap().element_length,
            0
        );
        assert!(matches!(
            fill(machine, fixed, &[Value::int32(1)], false),
            Err(EvalFailure::Throw(ThrowOrigin::TypeError { .. }))
        ));

        handle.resize(machine, 8).unwrap();
        assert_eq!(validated(machine, fixed).unwrap().1, 3);
        handle.resize(machine, 1).unwrap();
        let tracking_bounds = typed_array_bounds(machine, tracking).unwrap();
        assert!(tracking_bounds.out_of_bounds);
        assert_eq!(
            value(get_byte_offset(machine, tracking, &[], false).unwrap()),
            crate::number_value(0.0)
        );
    });
}

#[test]
fn constructors_enforce_alignment_content_type_and_raw_bit_copying() {
    with_machine(|machine| {
        let odd = ArrayBufferHandle::allocate(machine, 3, None).unwrap();
        let uint16 = machine.intrinsics.global("Uint16Array").unwrap();
        assert!(matches!(
            machine.construct_value(uint16, &[odd.value()]),
            Err(EvalFailure::Throw(ThrowOrigin::RangeError { .. }))
        ));
        let aligned = ArrayBufferHandle::allocate(machine, 8, None).unwrap();
        assert!(matches!(
            machine.construct_value(uint16, &[aligned.value(), Value::int32(1)]),
            Err(EvalFailure::Throw(ThrowOrigin::RangeError { .. }))
        ));

        let negative_length = ordinary_object(machine);
        machine
            .set_data_property(negative_length, "length", crate::number_value(-3.0))
            .unwrap();
        let empty = machine.construct_value(uint16, &[negative_length]).unwrap();
        assert_eq!(validated(machine, empty).unwrap().1, 0);

        let number_source = typed_array(machine, "Uint8Array", &[Value::int32(1)]);
        let bigint64 = machine.intrinsics.global("BigInt64Array").unwrap();
        assert!(matches!(
            machine.construct_value(bigint64, &[number_source]),
            Err(EvalFailure::Throw(ThrowOrigin::TypeError { .. }))
        ));

        let source = typed_array(machine, "Float64Array", &[Value::number(f64::NAN)]);
        let source_fields = view_fields(machine, source).unwrap();
        let payload = 0x7ff8_0000_0000_1234_u64.to_le_bytes();
        ViewBuffer::from_value(machine, source_fields.buffer)
            .unwrap()
            .with_bytes_mut(machine, |bytes| bytes.copy_from_slice(&payload))
            .unwrap();
        let float64 = machine.intrinsics.global("Float64Array").unwrap();
        let copied = machine.construct_value(float64, &[source]).unwrap();
        let copied_fields = view_fields(machine, copied).unwrap();
        let copied_bytes = ViewBuffer::from_value(machine, copied_fields.buffer)
            .unwrap()
            .with_bytes(machine, |bytes| bytes.to_vec())
            .unwrap();
        assert_eq!(copied_bytes, payload);
        let sliced = value(slice(machine, source, &[], false).unwrap());
        let sliced_fields = view_fields(machine, sliced).unwrap();
        let sliced_bytes = ViewBuffer::from_value(machine, sliced_fields.buffer)
            .unwrap()
            .with_bytes(machine, |bytes| bytes.to_vec())
            .unwrap();
        assert_eq!(sliced_bytes, payload);
        let set_target = typed_array(machine, "Float64Array", &[Value::number(0.0)]);
        set(machine, set_target, &[source], false).unwrap();
        let set_fields = view_fields(machine, set_target).unwrap();
        let set_bytes = ViewBuffer::from_value(machine, set_fields.buffer)
            .unwrap()
            .with_bytes(machine, |bytes| bytes.to_vec())
            .unwrap();
        assert_eq!(set_bytes, payload);

        let species_source = typed_array(machine, "Uint8Array", &[Value::int32(1)]);
        let species_holder = ordinary_object(machine);
        let species_key =
            PropertyKey::Symbol(heap_index(machine.intrinsics.builtins.symbol_species()) as u32);
        machine
            .set_data_property_key(species_holder, species_key, bigint64)
            .unwrap();
        machine
            .set_data_property(species_source, "constructor", species_holder)
            .unwrap();
        assert!(matches!(
            slice(machine, species_source, &[], false),
            Err(EvalFailure::Throw(ThrowOrigin::TypeError { .. }))
        ));
    });
}

#[test]
fn copy_within_and_set_snapshot_overlap_and_preserve_raw_bits() {
    with_machine(|machine| {
        let target = typed_array(
            machine,
            "Uint8Array",
            &[
                Value::int32(1),
                Value::int32(2),
                Value::int32(3),
                Value::int32(4),
            ],
        );
        copy_within(
            machine,
            target,
            &[Value::int32(1), Value::int32(0), Value::int32(3)],
            false,
        )
        .unwrap();
        assert_eq!(decoded_numbers(machine, target), vec![1.0, 1.0, 2.0, 3.0]);

        let source =
            value(subarray(machine, target, &[Value::int32(0), Value::int32(3)], false).unwrap());
        set(machine, target, &[source, Value::int32(1)], false).unwrap();
        assert_eq!(decoded_numbers(machine, target), vec![1.0, 1.0, 1.0, 2.0]);

        let big = machine
            .allocate(HeapEntry::BigInt("7".to_owned()))
            .expect("BigInt allocation succeeds");
        let bigint_target = typed_array(machine, "BigInt64Array", &[big]);
        let number_source = typed_array(machine, "Uint8Array", &[Value::int32(1)]);
        assert!(matches!(
            set(machine, bigint_target, &[number_source], false),
            Err(EvalFailure::Throw(ThrowOrigin::TypeError { .. }))
        ));
        assert_eq!(
            debug_elements(machine, bigint_target, usize::MAX)
                .unwrap()
                .2,
            vec!["7"]
        );
    });
}

#[test]
fn coercions_run_before_late_buffer_validation_without_mutation() {
    with_machine(|machine| {
        let target = typed_array(machine, "Uint8Array", &[Value::int32(1)]);
        let target_buffer = view_fields(machine, target).unwrap().buffer;
        ArrayBufferHandle::from_value(machine, target_buffer)
            .unwrap()
            .detach(machine, Value::UNDEFINED)
            .unwrap();
        let offset = ordinary_object(machine);
        let value_of = native(
            machine,
            "mark offset coercion",
            mark_offset_coercion::<TestHost>,
        );
        machine
            .set_data_property(offset, "valueOf", value_of)
            .unwrap();
        let source = ordinary_object(machine);
        machine
            .set_data_property(source, "length", Value::int32(0))
            .unwrap();
        assert!(matches!(
            set(machine, target, &[source, offset], false),
            Err(EvalFailure::Throw(ThrowOrigin::TypeError { .. }))
        ));
        let global = machine.intrinsics.global("globalThis").unwrap();
        assert_eq!(
            machine
                .get_named_property(global, "typedArrayOffsetCoerced")
                .unwrap(),
            Value::TRUE
        );

        let fill_target = typed_array(machine, "Uint8Array", &[Value::int32(1)]);
        machine
            .set_data_property(global, "typedArrayFillSource", fill_target)
            .unwrap();
        let replacement = ordinary_object(machine);
        let replacement_value_of = native(
            machine,
            "detach fill source",
            detach_fill_source::<TestHost>,
        );
        machine
            .set_data_property(replacement, "valueOf", replacement_value_of)
            .unwrap();
        assert!(matches!(
            fill(machine, fill_target, &[replacement], false),
            Err(EvalFailure::Throw(ThrowOrigin::TypeError { .. }))
        ));
    });
}

#[test]
fn accessors_and_methods_reject_wrong_receivers_and_detached_views() {
    with_machine(|machine| {
        let ordinary = ordinary_object(machine);
        assert!(matches!(
            get_buffer(machine, ordinary, &[], false),
            Err(EvalFailure::Throw(ThrowOrigin::TypeError { .. }))
        ));
        assert!(matches!(
            includes(machine, ordinary, &[Value::int32(0)], false),
            Err(EvalFailure::Throw(ThrowOrigin::TypeError { .. }))
        ));
        assert_eq!(
            value(get_to_string_tag(machine, ordinary, &[], false).unwrap()),
            Value::UNDEFINED
        );

        let view = typed_array(machine, "Uint8Array", &[Value::int32(1)]);
        let tag = value(get_to_string_tag(machine, view, &[], false).unwrap());
        assert!(
            machine
                .string_value(tag)
                .is_some_and(|text| text.eq_ascii("Uint8Array"))
        );
        let buffer = view_fields(machine, view).unwrap().buffer;
        ArrayBufferHandle::from_value(machine, buffer)
            .unwrap()
            .detach(machine, Value::UNDEFINED)
            .unwrap();
        assert_eq!(
            value(get_length(machine, view, &[], false).unwrap()),
            crate::number_value(0.0)
        );
        assert_eq!(
            value(get_byte_length(machine, view, &[], false).unwrap()),
            crate::number_value(0.0)
        );
        assert!(matches!(
            includes(machine, view, &[Value::int32(1)], false),
            Err(EvalFailure::Throw(ThrowOrigin::TypeError { .. }))
        ));
    });
}

#[test]
fn searches_distinguish_nan_signed_zero_and_extreme_starts() {
    with_machine(|machine| {
        let source = typed_array(
            machine,
            "Float64Array",
            &[
                Value::number(f64::NAN),
                Value::number(-0.0),
                Value::number(0.0),
                Value::number(3.0),
            ],
        );
        assert_eq!(
            value(includes(machine, source, &[Value::number(f64::NAN)], false).unwrap()),
            Value::TRUE
        );
        assert_eq!(
            value(index_of(machine, source, &[Value::number(f64::NAN)], false).unwrap()),
            crate::number_value(-1.0)
        );
        assert_eq!(
            value(
                index_of(
                    machine,
                    source,
                    &[Value::number(0.0), Value::number(-3.0)],
                    false,
                )
                .unwrap()
            ),
            crate::number_value(1.0)
        );
        assert_eq!(
            value(last_index_of(machine, source, &[Value::number(-0.0)], false).unwrap()),
            crate::number_value(2.0)
        );
        assert_eq!(
            value(
                includes(
                    machine,
                    source,
                    &[Value::number(3.0), Value::number(f64::INFINITY)],
                    false,
                )
                .unwrap()
            ),
            Value::FALSE
        );
    });
}

#[test]
fn kind_table_is_complete_and_unique() {
    assert_eq!(ElementKind::ALL.len(), KIND_COUNT);
    let mut names = ElementKind::ALL.map(ElementKind::name).to_vec();
    names.sort_unstable();
    names.dedup();
    assert_eq!(names.len(), KIND_COUNT);
    assert_eq!(ElementKind::Float16.element_size(), 2);
    assert!(ElementKind::BigInt64.is_bigint());
}

#[test]
fn integer_conversions_follow_ecmascript_modulo_and_clamp_rules() {
    assert_eq!(to_uint_mod(-1.0, 8), 255);
    assert_eq!(to_int_mod(255.0, 8), -1);
    assert_eq!(to_uint_mod(f64::NAN, 32), 0);
    assert_eq!(to_uint8_clamp(2.5), 2);
    assert_eq!(to_uint8_clamp(3.5), 4);
    assert_eq!(to_uint8_clamp(300.0), 255);
}

#[test]
fn float16_round_trips_boundaries_and_special_values() {
    for value in [
        0.0,
        -0.0,
        1.0,
        -2.0,
        65_504.0,
        2_f64.powi(-14),
        2_f64.powi(-24),
    ] {
        let round_trip = f16_bits_to_f64(f64_to_f16_bits(value));
        assert_eq!(round_trip.to_bits(), value.to_bits(), "{value}");
    }
    assert_eq!(f64_to_f16_bits(65_520.0), 0x7c00);
    assert_eq!(f64_to_f16_bits(f64::INFINITY), 0x7c00);
    assert_eq!(f64_to_f16_bits(f64::NEG_INFINITY), 0xfc00);
    assert!(f16_bits_to_f64(f64_to_f16_bits(f64::NAN)).is_nan());
}

#[test]
fn float16_rounding_is_ties_to_even() {
    let one = 1.0;
    let half_ulp = 2_f64.powi(-11);
    assert_eq!(f64_to_f16_bits(one + half_ulp), f64_to_f16_bits(one));
    let odd = f16_bits_to_f64(0x3c01);
    assert_eq!(f64_to_f16_bits(odd + half_ulp), 0x3c02);
    assert_eq!(f64_to_f16_bits(2_f64.powi(-25)), 0x0000);
    assert_eq!(f64_to_f16_bits(3.0 * 2_f64.powi(-25)), 0x0002);
}
