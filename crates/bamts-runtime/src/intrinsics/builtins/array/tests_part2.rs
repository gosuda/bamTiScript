use super::*;

mod es2023_and_async_tests {
    use bamts_bytecode::{
        BinaryOp, Constant, ConstantId, EcmaString, Function, FunctionFlags, FunctionId,
        Instruction, Module, ModuleId, Program, ProgramModule, Register, Verified,
    };

    use super::super::super::allocate_array;
    use super::super::super::test_support::{TestHost, blank_program, ordinary_object};
    use super::super::tests::core_tests::{call_prototype, clear_log, get_log, log_event};
    use super::*;
    use crate::intrinsics::{BuiltinDef, BuiltinHandler, native_function};
    use crate::{Limits, Property, PropertyMap, RuntimeErrorKind, ThrowOrigin};

    fn with_machine(test: impl FnOnce(&mut Machine<'_, TestHost>)) {
        let program = blank_program("array es2023");
        let mut host = TestHost;
        let mut machine = Machine::new(&program, &mut host, Limits::default());
        test(&mut machine);
    }

    fn value(outcome: BuiltinOutcome) -> Value {
        let BuiltinOutcome::Value(value) = outcome else {
            panic!("Array builtin did not complete with a value")
        };
        value
    }

    fn array(machine: &Machine<'_, TestHost>, value: Value) -> Vec<Value> {
        machine
            .array_elements(value)
            .expect("array lookup succeeds")
            .expect("result is an array")
    }

    fn native_with_length(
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

    fn is_seven<H: Host>(
        _machine: &mut Machine<'_, H>,
        _this: Value,
        args: &[Value],
        _constructing: bool,
    ) -> Result<BuiltinOutcome, EvalFailure> {
        Ok(BuiltinOutcome::Value(Value::boolean(
            args.first().copied() == Some(Value::int32(7)),
        )))
    }

    fn mutate_and_match<H: Host>(
        machine: &mut Machine<'_, H>,
        this: Value,
        args: &[Value],
        _constructing: bool,
    ) -> Result<BuiltinOutcome, EvalFailure> {
        let index = args.get(1).copied().unwrap_or(Value::UNDEFINED);
        machine.array_push(this, index)?;
        let source = args.get(2).copied().unwrap_or(Value::UNDEFINED);
        if index == Value::int32(2) {
            machine.set_data_property(source, "1", Value::int32(42))?;
            machine.set_data_property(source, "3", Value::int32(99))?;
        }
        Ok(BuiltinOutcome::Value(Value::boolean(
            args.first().copied() == Some(Value::int32(42)),
        )))
    }

    fn compare_tens<H: Host>(
        _machine: &mut Machine<'_, H>,
        _this: Value,
        args: &[Value],
        _constructing: bool,
    ) -> Result<BuiltinOutcome, EvalFailure> {
        let left = value_number(argument(args, 0));
        let right = value_number(argument(args, 1));
        Ok(BuiltinOutcome::Value(crate::number_value(
            (left / 10.0).floor() - (right / 10.0).floor(),
        )))
    }

    fn throwing<H: Host>(
        _machine: &mut Machine<'_, H>,
        _this: Value,
        _args: &[Value],
        _constructing: bool,
    ) -> Result<BuiltinOutcome, EvalFailure> {
        Err(type_error("observable abrupt completion"))
    }

    fn record_length<H: Host>(
        machine: &mut Machine<'_, H>,
        this: Value,
        _args: &[Value],
        _constructing: bool,
    ) -> Result<BuiltinOutcome, EvalFailure> {
        let log = machine.get_named_property(this, "_log")?;
        machine.array_push(log, Value::int32(0))?;
        Ok(BuiltinOutcome::Value(
            machine.get_named_property(this, "_len")?,
        ))
    }

    fn record_value_of<H: Host>(
        machine: &mut Machine<'_, H>,
        this: Value,
        _args: &[Value],
        _constructing: bool,
    ) -> Result<BuiltinOutcome, EvalFailure> {
        let log = machine.get_named_property(this, "_log")?;
        let label = machine.get_named_property(this, "_label")?;
        machine.array_push(log, label)?;
        Ok(BuiltinOutcome::Value(
            machine.get_named_property(this, "_number")?,
        ))
    }

    #[test]
    fn sparse_and_inherited_indices_are_read_and_copies_are_dense() {
        with_machine(|machine| {
            let prototype = ordinary_object(machine);
            machine
                .set_data_property(prototype, "1", Value::int32(7))
                .unwrap();
            let source = machine
                .allocate(HeapEntry::Array {
                    kind: ArrayElementKind::for_elements(&[Value::HOLE; 3]),
                    elements: vec![Value::HOLE; 3],
                    properties: PropertyMap::default(),
                    prototype: Some(prototype),
                    extensible: true,
                    length_writable: true,
                })
                .unwrap();
            let predicate = native_with_length(machine, "is seven", 1, is_seven::<TestHost>);
            let found = value(find_last_index(machine, source, &[predicate], false).unwrap());
            assert_eq!(found, Value::int32(1));

            let reversed = value(to_reversed(machine, source, &[], false).unwrap());
            assert_eq!(
                array(machine, reversed),
                vec![Value::UNDEFINED, Value::int32(7), Value::UNDEFINED]
            );
            for index in 0..3 {
                let key = index_key(&mut machine.atoms, index);
                assert!(machine.own_descriptor(reversed, &key).unwrap().is_some());
            }
        });
    }

    #[test]
    fn generic_at_observes_negative_zero_and_inherited_get() {
        with_machine(|machine| {
            let prototype = ordinary_object(machine);
            machine
                .set_data_property(prototype, "0", Value::int32(5))
                .unwrap();
            let receiver = machine
                .allocate(HeapEntry::Object {
                    properties: PropertyMap::default(),
                    prototype: Some(prototype),
                    extensible: true,
                    boxed_primitive: None,
                })
                .unwrap();
            machine
                .set_data_property(receiver, "length", Value::int32(1))
                .unwrap();
            assert_eq!(
                value(at(machine, receiver, &[Value::number(-0.0)], false).unwrap()),
                Value::int32(5)
            );
            assert_eq!(
                value(at(machine, receiver, &[Value::int32(1)], false).unwrap()),
                Value::UNDEFINED
            );
        });
    }

    #[test]
    fn find_last_snapshots_length_but_reads_mutated_values() {
        with_machine(|machine| {
            let source = allocate_array(
                machine,
                vec![Value::int32(1), Value::int32(2), Value::int32(3)],
            )
            .unwrap();
            let log = allocate_array(machine, Vec::new()).unwrap();
            let predicate =
                native_with_length(machine, "mutate and match", 3, mutate_and_match::<TestHost>);
            let found = value(find_last_index(machine, source, &[predicate, log], false).unwrap());
            assert_eq!(found, Value::int32(1));
            assert_eq!(array(machine, log), vec![Value::int32(2), Value::int32(1)]);
            assert_eq!(machine.array_length(source).unwrap(), 4);
        });
    }

    #[test]
    fn to_sorted_is_stable_dense_and_propagates_comparator_failure() {
        with_machine(|machine| {
            let source = ordinary_object(machine);
            machine
                .set_data_property(source, "length", Value::int32(6))
                .unwrap();
            for (index, item) in [21, 10, 20, 11, 12].into_iter().enumerate() {
                machine
                    .set_data_property(source, &index.to_string(), Value::int32(item))
                    .unwrap();
            }
            machine
                .set_data_property(source, "constructor", Value::NULL)
                .unwrap();
            let comparator =
                native_with_length(machine, "compare tens", 2, compare_tens::<TestHost>);
            let sorted = value(to_sorted(machine, source, &[comparator], false).unwrap());
            assert_eq!(
                array(machine, sorted),
                vec![
                    Value::int32(10),
                    Value::int32(11),
                    Value::int32(12),
                    Value::int32(21),
                    Value::int32(20),
                    Value::UNDEFINED,
                ]
            );
            assert_eq!(
                machine.internal_get_prototype_of(sorted).unwrap(),
                Some(machine.intrinsics.array_prototype)
            );

            let abrupt =
                native_with_length(machine, "throwing comparator", 2, throwing::<TestHost>);
            assert!(matches!(
                to_sorted(machine, source, &[abrupt], false),
                Err(EvalFailure::Throw(ThrowOrigin::TypeError { .. }))
            ));
        });
    }

    #[test]
    fn to_spliced_observes_length_start_skip_coercion_order() {
        with_machine(|machine| {
            let log = allocate_array(machine, Vec::new()).unwrap();
            let receiver = ordinary_object(machine);
            machine.set_data_property(receiver, "_log", log).unwrap();
            machine
                .set_data_property(receiver, "_len", Value::int32(3))
                .unwrap();
            for (index, item) in [1, 2, 3].into_iter().enumerate() {
                machine
                    .set_data_property(receiver, &index.to_string(), Value::int32(item))
                    .unwrap();
            }
            let length_getter =
                native_with_length(machine, "length getter", 0, record_length::<TestHost>);
            let length_key = PropertyKey::Named(machine.intern_str("length"));
            machine
                .define_descriptor(
                    receiver,
                    length_key,
                    Property::Accessor {
                        getter: Some(length_getter),
                        setter: None,
                        enumerable: false,
                        configurable: true,
                    },
                )
                .unwrap();
            let start = ordinary_object(machine);
            let skip = ordinary_object(machine);
            for (object, label, number) in [(start, 1, 1), (skip, 2, 1)] {
                machine.set_data_property(object, "_log", log).unwrap();
                machine
                    .set_data_property(object, "_label", Value::int32(label))
                    .unwrap();
                machine
                    .set_data_property(object, "_number", Value::int32(number))
                    .unwrap();
                let value_of =
                    native_with_length(machine, "valueOf", 0, record_value_of::<TestHost>);
                machine
                    .set_data_property(object, "valueOf", value_of)
                    .unwrap();
            }
            let result = value(
                to_spliced(machine, receiver, &[start, skip, Value::int32(9)], false).unwrap(),
            );
            assert_eq!(
                array(machine, log),
                vec![Value::int32(0), Value::int32(1), Value::int32(2)]
            );
            assert_eq!(
                array(machine, result),
                vec![Value::int32(1), Value::int32(9), Value::int32(3)]
            );
        });
    }

    #[test]
    fn with_rejects_invalid_indices_and_skips_replaced_get() {
        with_machine(|machine| {
            let source = ordinary_object(machine);
            machine
                .set_data_property(source, "length", Value::int32(2))
                .unwrap();
            machine
                .set_data_property(source, "1", Value::int32(2))
                .unwrap();
            let getter = native_with_length(machine, "throwing getter", 0, throwing::<TestHost>);
            let zero = index_key(&mut machine.atoms, 0);
            machine
                .define_descriptor(
                    source,
                    zero,
                    Property::Accessor {
                        getter: Some(getter),
                        setter: None,
                        enumerable: true,
                        configurable: true,
                    },
                )
                .unwrap();
            let result = value(
                with(
                    machine,
                    source,
                    &[Value::number(-0.0), Value::int32(9)],
                    false,
                )
                .unwrap(),
            );
            assert_eq!(
                array(machine, result),
                vec![Value::int32(9), Value::int32(2)]
            );
            for index in [Value::int32(2), Value::number(f64::INFINITY)] {
                assert!(matches!(
                    with(machine, source, &[index, Value::UNDEFINED], false),
                    Err(EvalFailure::Throw(ThrowOrigin::RangeError { .. }))
                ));
            }
        });
    }

    #[test]
    fn oversized_generic_length_fails_before_backing_allocation() {
        with_machine(|machine| {
            let source = ordinary_object(machine);
            machine
                .set_data_property(source, "length", crate::number_value(u32::MAX as f64 + 1.0))
                .unwrap();
            assert!(matches!(
                to_reversed(machine, source, &[], false),
                Err(EvalFailure::Throw(ThrowOrigin::RangeError { .. }))
            ));
        });
    }

    #[test]
    fn copying_methods_are_dense_ignore_species_and_do_not_mutate_source() {
        with_machine(|machine| {
            let prototype = ordinary_object(machine);
            machine
                .set_data_property(prototype, "1", Value::int32(7))
                .unwrap();
            let source = machine
                .allocate(HeapEntry::Array {
                    kind: ArrayElementKind::for_elements(&[Value::HOLE; 3]),
                    elements: vec![Value::HOLE; 3],
                    properties: PropertyMap::default(),
                    prototype: Some(prototype),
                    extensible: true,
                    length_writable: true,
                })
                .unwrap();
            let trap = native_with_length(
                machine,
                "unexpected constructor getter",
                0,
                throwing::<TestHost>,
            );
            let constructor_key = PropertyKey::Named(machine.intern_str("constructor"));
            machine
                .define_descriptor(
                    source,
                    constructor_key,
                    Property::Accessor {
                        getter: Some(trap),
                        setter: None,
                        enumerable: false,
                        configurable: true,
                    },
                )
                .unwrap();

            let reversed = value(to_reversed(machine, source, &[], false).unwrap());
            let sorted = value(to_sorted(machine, source, &[], false).unwrap());
            let spliced = value(
                to_spliced(machine, source, &[Value::int32(1), Value::int32(0)], false).unwrap(),
            );
            let replaced =
                value(with(machine, source, &[Value::int32(0), Value::int32(9)], false).unwrap());

            assert_eq!(
                array(machine, reversed),
                vec![Value::UNDEFINED, Value::int32(7), Value::UNDEFINED]
            );
            assert_eq!(
                array(machine, sorted),
                vec![Value::int32(7), Value::UNDEFINED, Value::UNDEFINED]
            );
            assert_eq!(
                array(machine, spliced),
                vec![Value::UNDEFINED, Value::int32(7), Value::UNDEFINED]
            );
            assert_eq!(
                array(machine, replaced),
                vec![Value::int32(9), Value::int32(7), Value::UNDEFINED]
            );
            for copy in [reversed, sorted, spliced, replaced] {
                assert_eq!(
                    machine.internal_get_prototype_of(copy).unwrap(),
                    Some(machine.intrinsics.array_prototype)
                );
                for index in 0..3 {
                    let key = index_key(&mut machine.atoms, index);
                    assert!(matches!(
                        machine.own_descriptor(copy, &key).unwrap(),
                        Some(Property::Data {
                            writable: true,
                            enumerable: true,
                            configurable: true,
                            ..
                        })
                    ));
                }
            }
            assert_eq!(array(machine, source), vec![Value::HOLE; 3]);
        });
    }

    #[test]
    fn copying_methods_bypass_inherited_result_setters() {
        with_machine(|machine| {
            let trap = native_with_length(machine, "unexpected setter", 1, throwing::<TestHost>);
            let zero = index_key(&mut machine.atoms, 0);
            machine
                .define_descriptor(
                    machine.intrinsics.array_prototype,
                    zero,
                    Property::Accessor {
                        getter: None,
                        setter: Some(trap),
                        enumerable: false,
                        configurable: true,
                    },
                )
                .unwrap();
            let source = ordinary_object(machine);
            machine
                .set_data_property(source, "length", Value::int32(1))
                .unwrap();
            machine
                .set_data_property(source, "0", Value::int32(4))
                .unwrap();

            for copy in [
                value(to_reversed(machine, source, &[], false).unwrap()),
                value(to_sorted(machine, source, &[], false).unwrap()),
                value(to_spliced(machine, source, &[], false).unwrap()),
                value(with(machine, source, &[Value::int32(0), Value::int32(4)], false).unwrap()),
            ] {
                assert_eq!(array(machine, copy), vec![Value::int32(4)]);
                let zero = index_key(&mut machine.atoms, 0);
                assert!(matches!(
                    machine.own_descriptor(copy, &zero).unwrap(),
                    Some(Property::Data { value, .. }) if value == Value::int32(4)
                ));
            }
        });
    }

    #[test]
    fn to_sorted_default_order_is_utf16_lexicographic() {
        with_machine(|machine| {
            let ten = machine
                .allocate(HeapEntry::String(EcmaString::encode("10")))
                .unwrap();
            let two = machine
                .allocate(HeapEntry::String(EcmaString::encode("2")))
                .unwrap();
            let one = machine
                .allocate(HeapEntry::String(EcmaString::encode("1")))
                .unwrap();
            let source = allocate_array(machine, vec![ten, two, one]).unwrap();

            let sorted = value(to_sorted(machine, source, &[], false).unwrap());

            assert_eq!(array(machine, sorted), vec![one, ten, two]);
            assert_eq!(array(machine, source), vec![ten, two, one]);
        });
    }

    #[test]
    fn to_sorted_observes_object_string_conversions() {
        fn stringify(
            machine: &mut Machine<'_, TestHost>,
            this: Value,
            _args: &[Value],
            _constructing: bool,
        ) -> Result<BuiltinOutcome, EvalFailure> {
            let rank = machine.get_named_property(this, "rank")?;
            log_event(machine.string_value(rank).unwrap().to_utf8_lossy());
            Ok(BuiltinOutcome::Value(rank))
        }

        with_machine(|machine| {
            let first = ordinary_object(machine);
            let second = ordinary_object(machine);
            let stringify = native(machine, "sort string conversion", stringify);
            for (object, rank) in [(first, "z"), (second, "a")] {
                let rank = allocate_string(machine, EcmaString::encode(rank)).unwrap();
                machine.set_data_property(object, "rank", rank).unwrap();
                machine
                    .set_data_property(object, "toString", stringify)
                    .unwrap();
            }
            let source = allocate_array(machine, vec![first, second]).unwrap();
            clear_log();

            let sorted = call_prototype(machine, "toSorted", source, &[]).unwrap();

            assert_eq!(array(machine, sorted), [second, first]);
            assert_eq!(array(machine, source), [first, second]);
            assert_eq!(get_log(), ["a", "z"]);
        });
    }

    #[test]
    fn to_sorted_propagates_object_string_conversion_failure() {
        fn stringify(
            _machine: &mut Machine<'_, TestHost>,
            _this: Value,
            _args: &[Value],
            _constructing: bool,
        ) -> Result<BuiltinOutcome, EvalFailure> {
            Err(EvalFailure::ThrowValue(Value::int32(99)))
        }

        with_machine(|machine| {
            let object = ordinary_object(machine);
            let stringify = native(machine, "throwing sort string conversion", stringify);
            machine
                .set_data_property(object, "toString", stringify)
                .unwrap();
            let source = allocate_array(machine, vec![object, Value::int32(0)]).unwrap();

            assert!(matches!(
                call_prototype(machine, "toSorted", source, &[]),
                Err(EvalFailure::ThrowValue(value)) if value == Value::int32(99)
            ));
            assert_eq!(array(machine, source), [object, Value::int32(0)]);
        });
    }

    #[test]
    fn to_sorted_releases_comparison_temporaries_and_keeps_operands_rooted() {
        fn stringify(
            machine: &mut Machine<'_, TestHost>,
            this: Value,
            _args: &[Value],
            _constructing: bool,
        ) -> Result<BuiltinOutcome, EvalFailure> {
            machine.collect_garbage();
            let rank = machine.get_named_property(this, "rank")?;
            let text = machine.coerce_string_observable(rank)?;
            Ok(BuiltinOutcome::Value(allocate_string(machine, text)?))
        }

        with_machine(|machine| {
            let stringify = native(machine, "allocating sort conversion", stringify);
            let mut values = Vec::new();
            for rank in (0..8).rev() {
                let object = ordinary_object(machine);
                machine
                    .set_data_property(object, "rank", Value::int32(rank))
                    .unwrap();
                machine
                    .set_data_property(object, "toString", stringify)
                    .unwrap();
                values.push(object);
            }

            machine.with_temporaries(|machine| {
                let before = machine.builtin_temporaries.len();
                stable_sort(machine, &mut values, None).unwrap();
                assert_eq!(machine.builtin_temporaries.len(), before + values.len());
                machine.collect_garbage();
                for (rank, object) in values.iter().enumerate() {
                    assert_eq!(
                        machine.get_named_property(*object, "rank").unwrap(),
                        Value::int32(rank as u32)
                    );
                }
            });
        });
    }

    #[test]
    fn to_sorted_keeps_thrown_conversion_values_rooted() {
        fn stringify(
            machine: &mut Machine<'_, TestHost>,
            _this: Value,
            _args: &[Value],
            _constructing: bool,
        ) -> Result<BuiltinOutcome, EvalFailure> {
            let error = allocate_string(machine, EcmaString::encode("sort conversion failed"))?;
            Err(EvalFailure::ThrowValue(error))
        }

        with_machine(|machine| {
            let object = ordinary_object(machine);
            let stringify = native(machine, "allocating throwing sort conversion", stringify);
            machine
                .set_data_property(object, "toString", stringify)
                .unwrap();
            let mut values = [object, Value::int32(0)];
            machine.with_temporaries(|machine| {
                let EvalFailure::ThrowValue(error) =
                    stable_sort(machine, &mut values, None).unwrap_err()
                else {
                    panic!("the string conversion must throw its allocated value");
                };
                machine.collect_garbage();
                assert!(
                    machine
                        .string_value(error)
                        .is_some_and(|text| text.eq_ascii("sort conversion failed"))
                );
            });
        });
    }

    #[test]
    fn to_spliced_distinguishes_missing_skip_and_rejects_unsafe_length() {
        with_machine(|machine| {
            let source = allocate_array(
                machine,
                vec![Value::int32(1), Value::int32(2), Value::int32(3)],
            )
            .unwrap();
            let missing = value(to_spliced(machine, source, &[Value::int32(1)], false).unwrap());
            let explicit_undefined = value(
                to_spliced(machine, source, &[Value::int32(1), Value::UNDEFINED], false).unwrap(),
            );
            assert_eq!(array(machine, missing), vec![Value::int32(1)]);
            assert_eq!(
                array(machine, explicit_undefined),
                vec![Value::int32(1), Value::int32(2), Value::int32(3)]
            );
            assert_eq!(
                array(machine, source),
                vec![Value::int32(1), Value::int32(2), Value::int32(3)]
            );

            let oversized = ordinary_object(machine);
            machine
                .set_data_property(oversized, "length", crate::number_value(f64::INFINITY))
                .unwrap();
            assert!(matches!(
                to_spliced(
                    machine,
                    oversized,
                    &[Value::int32(0), Value::int32(0), Value::int32(9)],
                    false,
                ),
                Err(EvalFailure::Throw(ThrowOrigin::TypeError { .. }))
            ));
        });
    }

    #[test]
    fn with_accepts_negative_length_boundary_and_rejects_outside() {
        with_machine(|machine| {
            let source = allocate_array(machine, vec![Value::int32(1), Value::int32(2)]).unwrap();
            let result = value(
                with(
                    machine,
                    source,
                    &[Value::number(-2.0), Value::int32(8)],
                    false,
                )
                .unwrap(),
            );
            assert_eq!(
                array(machine, result),
                vec![Value::int32(8), Value::int32(2)]
            );
            for index in [Value::number(-3.0), Value::number(f64::NEG_INFINITY)] {
                assert!(matches!(
                    with(machine, source, &[index, Value::UNDEFINED], false),
                    Err(EvalFailure::Throw(ThrowOrigin::RangeError { .. }))
                ));
            }
        });
    }

    #[test]
    fn copying_methods_propagate_abrupt_reads_and_argument_coercions() {
        with_machine(|machine| {
            let trap = native_with_length(machine, "abrupt operation", 0, throwing::<TestHost>);
            let source = ordinary_object(machine);
            machine
                .set_data_property(source, "length", Value::int32(2))
                .unwrap();
            let zero = index_key(&mut machine.atoms, 0);
            machine
                .define_descriptor(
                    source,
                    zero,
                    Property::Accessor {
                        getter: Some(trap),
                        setter: None,
                        enumerable: true,
                        configurable: true,
                    },
                )
                .unwrap();
            machine
                .set_data_property(source, "1", Value::int32(2))
                .unwrap();
            assert!(matches!(
                to_reversed(machine, source, &[], false),
                Err(EvalFailure::Throw(ThrowOrigin::TypeError { .. }))
            ));
            assert!(matches!(
                to_sorted(machine, source, &[], false),
                Err(EvalFailure::Throw(ThrowOrigin::TypeError { .. }))
            ));
            assert!(matches!(
                to_spliced(machine, source, &[Value::int32(0), Value::int32(0)], false,),
                Err(EvalFailure::Throw(ThrowOrigin::TypeError { .. }))
            ));
            assert!(matches!(
                with(machine, source, &[Value::int32(1), Value::int32(9)], false,),
                Err(EvalFailure::Throw(ThrowOrigin::TypeError { .. }))
            ));

            let coercion = ordinary_object(machine);
            machine
                .set_data_property(coercion, "valueOf", trap)
                .unwrap();
            assert!(matches!(
                to_spliced(machine, source, &[coercion], false),
                Err(EvalFailure::Throw(ThrowOrigin::TypeError { .. }))
            ));
            assert!(matches!(
                with(machine, source, &[coercion, Value::int32(9)], false),
                Err(EvalFailure::Throw(ThrowOrigin::TypeError { .. }))
            ));
        });
    }

    #[test]
    fn to_sorted_rejects_noncallable_comparator_before_length_get() {
        with_machine(|machine| {
            let log = allocate_array(machine, Vec::new()).unwrap();
            let source = ordinary_object(machine);
            machine.set_data_property(source, "_log", log).unwrap();
            machine
                .set_data_property(source, "_len", Value::int32(0))
                .unwrap();
            let length_getter =
                native_with_length(machine, "length getter", 0, record_length::<TestHost>);
            let length_key = PropertyKey::Named(machine.intern_str("length"));
            machine
                .define_descriptor(
                    source,
                    length_key,
                    Property::Accessor {
                        getter: Some(length_getter),
                        setter: None,
                        enumerable: false,
                        configurable: true,
                    },
                )
                .unwrap();

            assert!(matches!(
                to_sorted(machine, source, &[Value::int32(0)], false),
                Err(EvalFailure::Throw(ThrowOrigin::TypeError { .. }))
            ));
            assert!(array(machine, log).is_empty());
        });
    }

    #[test]
    fn installed_methods_have_standard_descriptors_names_and_lengths() {
        with_machine(|machine| {
            let prototype = machine.intrinsics.array_prototype;
            let constructor = machine.intrinsics.global("Array").unwrap();
            install_change_by_copy_and_from_async(
                &mut machine.heap,
                &mut machine.atoms,
                &mut machine.shapes,
                &mut machine.intrinsics.builtins,
                prototype,
                constructor,
            );
            let from_async = machine
                .get_named_property(constructor, "fromAsync")
                .unwrap();
            let from_async_key = PropertyKey::Named(machine.intern_str("fromAsync"));
            assert!(matches!(
                machine.own_descriptor(constructor, &from_async_key).unwrap(),
                Some(Property::Data { value, writable: true, enumerable: false, configurable: true }) if value == from_async
            ));
            assert_eq!(
                machine.get_named_property(from_async, "length").unwrap(),
                crate::number_value(3.0)
            );
            for (name, length) in [
                ("at", 1),
                ("findLast", 1),
                ("findLastIndex", 1),
                ("toReversed", 0),
                ("toSorted", 1),
                ("toSpliced", 2),
                ("with", 2),
            ] {
                let method = machine.get_named_property(prototype, name).unwrap();
                let key = PropertyKey::Named(machine.intern_str(name));
                assert!(matches!(
                    machine.own_descriptor(prototype, &key).unwrap(),
                    Some(Property::Data { value, writable: true, enumerable: false, configurable: true }) if value == method
                ));
                assert_eq!(
                    machine.get_named_property(method, "length").unwrap(),
                    crate::number_value(length as f64)
                );
                let installed_name = machine.get_named_property(method, "name").unwrap();
                assert_eq!(
                    machine.string_value(installed_name).unwrap(),
                    EcmaString::encode(name)
                );
            }
        });
    }

    // ---- Array.fromAsync tests -------------------------------------------------

    fn settled<F>(machine: &Machine<'_, TestHost>, promise: Value, assertion: F)
    where
        F: FnMut(&crate::PromiseState),
    {
        let mut assertion = assertion;
        let index = machine.runtime_slot(promise).unwrap().unwrap();
        let HeapEntry::Promise { state, .. } = &machine.heap[index] else {
            panic!("result is a promise")
        };
        assertion(state)
    }

    fn array_ctor_and_from_async(machine: &mut Machine<'_, TestHost>) -> (Value, Value) {
        let prototype = machine.intrinsics.array_prototype;
        let constructor = machine.intrinsics.global("Array").unwrap();
        install_change_by_copy_and_from_async(
            &mut machine.heap,
            &mut machine.atoms,
            &mut machine.shapes,
            &mut machine.intrinsics.builtins,
            prototype,
            constructor,
        );
        let method = machine
            .get_named_property(constructor, "fromAsync")
            .unwrap();
        (constructor, method)
    }

    fn promise_of<H: Host>(
        machine: &mut Machine<'_, H>,
        value: Value,
    ) -> Result<Value, EvalFailure> {
        let promise = machine.create_promise()?;
        machine
            .fulfill_promise(promise, value)
            .map_err(EvalFailure::Runtime)?;
        Ok(promise)
    }

    fn async_next_oneshot<H: Host>(
        machine: &mut Machine<'_, H>,
        this: Value,
        _args: &[Value],
        _constructing: bool,
    ) -> Result<BuiltinOutcome, EvalFailure> {
        let index = machine.get_named_property(this, "_i")?;
        let index = value_number(index) as usize;
        machine.set_data_property(this, "_i", crate::number_value((index + 1) as f64))?;
        let values = machine.get_named_property(this, "_values")?;
        let elements = machine.array_elements(values)?.unwrap_or_default();
        let value = elements.get(index).copied().unwrap_or(Value::UNDEFINED);
        let result = machine.iterator_result(value, index >= elements.len())?;
        promise_of(machine, result).map(BuiltinOutcome::Value)
    }

    fn custom_async_iterable(machine: &mut Machine<'_, TestHost>, values: Vec<Value>) -> Value {
        let next = native_with_length(machine, "async next", 0, async_next_oneshot::<TestHost>);
        let iterable = ordinary_object(machine);
        machine
            .set_data_property(iterable, "_i", Value::int32(0))
            .unwrap();
        let backing = allocate_array(machine, values).unwrap();
        machine
            .set_data_property(iterable, "_values", backing)
            .unwrap();
        machine.set_data_property(iterable, "next", next).unwrap();
        let iterator = machine.intrinsics.builtins.symbol_async_iterator();
        let self_target =
            native_with_length(machine, "iterator self", 0, iterator_self::<TestHost>);
        let key = machine.property_key_from_value(iterator).unwrap();
        machine
            .set_data_property_key(iterable, key, self_target)
            .unwrap();
        iterable
    }

    fn iterator_self<H: Host>(
        _machine: &mut Machine<'_, H>,
        this: Value,
        _args: &[Value],
        _constructing: bool,
    ) -> Result<BuiltinOutcome, EvalFailure> {
        Ok(BuiltinOutcome::Value(this))
    }

    fn times_ten_promise<H: Host>(
        machine: &mut Machine<'_, H>,
        _this: Value,
        args: &[Value],
        _constructing: bool,
    ) -> Result<BuiltinOutcome, EvalFailure> {
        let value = value_number(args.first().copied().unwrap_or(Value::UNDEFINED));
        promise_of(machine, crate::number_value(value * 10.0)).map(BuiltinOutcome::Value)
    }

    fn sync_next<H: Host>(
        machine: &mut Machine<'_, H>,
        this: Value,
        _args: &[Value],
        _constructing: bool,
    ) -> Result<BuiltinOutcome, EvalFailure> {
        let index = value_number(machine.get_named_property(this, "_i")?) as usize;
        machine.set_data_property(this, "_i", crate::number_value((index + 1) as f64))?;
        let values = machine.get_named_property(this, "_values")?;
        let elements = machine.array_elements(values)?.unwrap_or_default();
        let value = elements.get(index).copied().unwrap_or(Value::UNDEFINED);
        machine
            .iterator_result(value, index >= elements.len())
            .map(BuiltinOutcome::Value)
    }

    fn custom_sync_iterable(machine: &mut Machine<'_, TestHost>, values: Vec<Value>) -> Value {
        let next = native_with_length(machine, "sync next", 0, sync_next::<TestHost>);
        let iterable = ordinary_object(machine);
        machine
            .set_data_property(iterable, "_i", Value::int32(0))
            .unwrap();
        let backing = allocate_array(machine, values).unwrap();
        machine
            .set_data_property(iterable, "_values", backing)
            .unwrap();
        machine.set_data_property(iterable, "next", next).unwrap();
        let self_target =
            native_with_length(machine, "sync iterator self", 0, iterator_self::<TestHost>);
        let key = machine
            .property_key_from_value(machine.intrinsics.builtins.symbol_iterator())
            .unwrap();
        machine
            .set_data_property_key(iterable, key, self_target)
            .unwrap();
        iterable
    }

    fn run_from_async(machine: &mut Machine<'_, TestHost>, args: &[Value]) -> Value {
        let (constructor, method) = array_ctor_and_from_async(machine);
        let promise = machine.call_value(method, constructor, args).unwrap();
        machine.drain_microtasks().unwrap();
        promise
    }

    fn fulfilled_array(machine: &Machine<'_, TestHost>, promise: Value) -> Vec<Value> {
        let index = machine.runtime_slot(promise).unwrap().unwrap();
        let HeapEntry::Promise {
            state: crate::PromiseState::Fulfilled { value },
            ..
        } = &machine.heap[index]
        else {
            panic!("fromAsync promise must be fulfilled")
        };
        machine
            .array_elements(*value)
            .unwrap()
            .expect("fulfilled value is an array")
    }

    fn rejected_reason(machine: &Machine<'_, TestHost>, promise: Value) -> Value {
        let index = machine.runtime_slot(promise).unwrap().unwrap();
        let HeapEntry::Promise {
            state: crate::PromiseState::Rejected { reason, .. },
            ..
        } = &machine.heap[index]
        else {
            panic!("fromAsync promise must be rejected")
        };
        *reason
    }

    #[test]
    fn from_async_consumes_sync_iterable_with_mapped_promises() {
        with_machine(|machine| {
            let items = custom_sync_iterable(
                machine,
                vec![Value::int32(1), Value::int32(2), Value::int32(3)],
            );
            let mapper = native_with_length(
                machine,
                "times ten promise",
                1,
                times_ten_promise::<TestHost>,
            );
            let promise = run_from_async(machine, &[items, mapper]);
            assert_eq!(
                fulfilled_array(machine, promise),
                vec![Value::int32(10), Value::int32(20), Value::int32(30)]
            );
        });
    }

    #[test]
    fn from_async_consumes_async_iterator_and_awaits_result_objects() {
        with_machine(|machine| {
            let items = custom_async_iterable(machine, vec![Value::int32(4), Value::int32(5)]);
            let promise = run_from_async(machine, &[items]);
            assert_eq!(
                fulfilled_array(machine, promise),
                vec![Value::int32(4), Value::int32(5)]
            );
        });
    }

    #[test]
    fn from_async_array_like_awaits_thenable_property_values() {
        with_machine(|machine| {
            let thenable = ordinary_object(machine);
            let then = native_with_length(machine, "thenable then", 2, then_resolve_42::<TestHost>);
            machine.set_data_property(thenable, "then", then).unwrap();
            let source = ordinary_object(machine);
            machine
                .set_data_property(source, "length", Value::int32(2))
                .unwrap();
            machine.set_data_property(source, "0", thenable).unwrap();
            machine
                .set_data_property(source, "1", Value::int32(7))
                .unwrap();
            let promise = run_from_async(machine, &[source]);
            assert_eq!(
                fulfilled_array(machine, promise),
                vec![Value::int32(42), Value::int32(7)]
            );
        });
    }

    fn then_resolve_42<H: Host>(
        machine: &mut Machine<'_, H>,
        _this: Value,
        args: &[Value],
        _constructing: bool,
    ) -> Result<BuiltinOutcome, EvalFailure> {
        let resolve = args.first().copied().unwrap_or(Value::UNDEFINED);
        let result = machine.call_value(resolve, Value::UNDEFINED, &[Value::int32(42)])?;
        Ok(BuiltinOutcome::Value(result))
    }

    #[test]
    fn from_async_rejects_for_uncallable_mapper_without_iterating() {
        with_machine(|machine| {
            let items = custom_sync_iterable(machine, vec![Value::int32(1)]);
            let promise = run_from_async(machine, &[items, Value::int32(0)]);
            let reason = rejected_reason(machine, promise);
            assert!(machine.is_object(reason));
        });
    }

    #[test]
    fn from_async_rejects_for_nullish_items() {
        with_machine(|machine| {
            let promise = run_from_async(machine, &[Value::NULL]);
            assert!(machine.is_object(rejected_reason(machine, promise)));
        });
    }

    #[test]
    fn from_async_constructor_receiver_builds_constructed_array() {
        with_machine(|machine| {
            let items = custom_sync_iterable(machine, vec![Value::int32(9)]);
            let promise = run_from_async(machine, &[items]);
            let built = fulfilled_array(machine, promise);
            assert_eq!(built, vec![Value::int32(9)]);
        });
    }

    #[test]
    fn from_async_settles_capability_immediately_returned_for_pending_input() {
        with_machine(|machine| {
            let pending = {
                let (constructor, method) = array_ctor_and_from_async(machine);
                let iterator = custom_async_iterable(machine, vec![Value::int32(2)]);
                machine
                    .call_value(method, constructor, &[iterator])
                    .unwrap()
            };
            settled(machine, pending, |state| {
                assert!(matches!(state, crate::PromiseState::Pending { .. }));
            });
            machine.drain_microtasks().unwrap();
            assert_eq!(fulfilled_array(machine, pending), vec![Value::int32(2)]);
        });
    }
    fn numbers(machine: &mut Machine<'_, TestHost>, values: &[i32]) -> Value {
        let elements = values.iter().map(|value| Value::int32(*value as u32));
        allocate_array(machine, elements.collect()).unwrap()
    }

    fn invoke(
        machine: &mut Machine<'_, TestHost>,
        receiver: Value,
        name: &str,
        args: &[Value],
    ) -> Result<Value, EvalFailure> {
        let prototype = machine.intrinsics.array_prototype;
        let method = machine.get_named_property(prototype, name)?;
        machine.call_value(method, receiver, args)
    }

    fn native(
        machine: &mut Machine<'_, TestHost>,
        name: &'static str,
        handler: BuiltinHandler<TestHost>,
    ) -> Value {
        let id = machine.intrinsics.builtins.register(BuiltinDef {
            name,
            length: 1,
            handler,
        });
        native_function(
            &mut machine.heap,
            &mut machine.atoms,
            &mut machine.shapes,
            id,
            name,
            1,
        )
    }

    fn return_this(
        _machine: &mut Machine<'_, TestHost>,
        this: Value,
        _args: &[Value],
        _constructing: bool,
    ) -> Result<BuiltinOutcome, EvalFailure> {
        Ok(BuiltinOutcome::Value(this))
    }

    /// Answers "less" whatever it is given, which is no consistent order at all.
    fn always_less(
        _machine: &mut Machine<'_, TestHost>,
        _this: Value,
        _args: &[Value],
        _constructing: bool,
    ) -> Result<BuiltinOutcome, EvalFailure> {
        Ok(BuiltinOutcome::Value(Value::int32(-1i32 as u32)))
    }

    fn wrap_in_array(
        machine: &mut Machine<'_, TestHost>,
        _this: Value,
        args: &[Value],
        _constructing: bool,
    ) -> Result<BuiltinOutcome, EvalFailure> {
        let inner = allocate_array(machine, vec![args[0]])?;
        let outer = allocate_array(machine, vec![inner])?;
        Ok(BuiltinOutcome::Value(outer))
    }

    #[test]
    fn callbacks_receive_this_arg() {
        let module = blank_program("<test>");
        let mut host = TestHost;
        let mut machine = Machine::new(&module, &mut host, Limits::default());
        let array = numbers(&mut machine, &[1]);
        let callback = native(&mut machine, "return this", return_this);
        let this_arg = ordinary_object(&mut machine);
        let mapped = invoke(&mut machine, array, "map", &[callback, this_arg]).unwrap();
        assert_eq!(machine.array_elements(mapped).unwrap().unwrap(), [this_arg]);
    }

    #[test]
    fn concat_honours_is_concat_spreadable_in_both_directions() {
        let module = blank_program("<test>");
        let mut host = TestHost;
        let mut machine = Machine::new(&module, &mut host, Limits::default());
        let key = machine
            .property_key_from_value(machine.intrinsics.builtins.symbol_is_concat_spreadable())
            .unwrap();
        let spreadable_object = ordinary_object(&mut machine);
        machine
            .set_data_property(spreadable_object, "length", Value::int32(1))
            .unwrap();
        machine
            .set_data_property(spreadable_object, "0", Value::int32(5))
            .unwrap();
        machine
            .set_data_property_key(spreadable_object, key.clone(), Value::TRUE)
            .unwrap();
        let unspread_array = numbers(&mut machine, &[6]);
        machine
            .set_data_property_key(unspread_array, key, Value::FALSE)
            .unwrap();
        let receiver = numbers(&mut machine, &[4]);
        let result = invoke(
            &mut machine,
            receiver,
            "concat",
            &[spreadable_object, unspread_array],
        )
        .unwrap();
        assert_eq!(
            machine.array_elements(result).unwrap().unwrap(),
            [Value::int32(4), Value::int32(5), unspread_array]
        );
    }

    #[test]
    fn a_cyclic_array_joins_without_overflowing_the_stack() {
        let module = blank_program("<test>");
        let mut host = TestHost;
        let mut machine = Machine::new(&module, &mut host, Limits::default());
        let array = numbers(&mut machine, &[1]);
        invoke(&mut machine, array, "push", &[array]).unwrap();
        let joined = invoke(&mut machine, array, "join", &[]).unwrap();
        assert!(machine.string_value(joined).unwrap().eq_ascii("1,"));
        assert!(machine.array_join_stack.is_empty());
    }

    #[test]
    fn flattening_a_cyclic_array_is_a_range_error_rather_than_a_crash() {
        let module = blank_program("<test>");
        let mut host = TestHost;
        let mut machine = Machine::new(&module, &mut host, Limits::default());
        let array = numbers(&mut machine, &[]);
        invoke(&mut machine, array, "push", &[array]).unwrap();
        let depth = Value::number(f64::INFINITY);
        assert!(matches!(
            invoke(&mut machine, array, "flat", &[depth]),
            Err(EvalFailure::Throw(ThrowOrigin::RangeError { .. }))
        ));
    }

    #[test]
    fn flat_map_applies_its_mapper_once_and_flattens_one_level() {
        let module = blank_program("<test>");
        let mut host = TestHost;
        let mut machine = Machine::new(&module, &mut host, Limits::default());
        let array = numbers(&mut machine, &[7]);
        let mapper = native(&mut machine, "wrap in array", wrap_in_array);
        let result = invoke(&mut machine, array, "flatMap", &[mapper]).unwrap();
        let items = machine.array_elements(result).unwrap().unwrap();
        assert_eq!(items.len(), 1, "one level is flattened");
        assert_eq!(
            machine.array_elements(items[0]).unwrap().unwrap(),
            [Value::int32(7)],
            "the nested array keeps its element, unmapped"
        );
    }

    #[test]
    fn an_inconsistent_comparator_cannot_panic_the_sort() {
        let module = blank_program("<test>");
        let mut host = TestHost;
        let mut machine = Machine::new(&module, &mut host, Limits::default());
        let array = numbers(&mut machine, &(0..64).rev().collect::<Vec<_>>());
        let comparator = native(&mut machine, "always less", always_less);
        invoke(&mut machine, array, "sort", &[comparator]).unwrap();
        assert_eq!(machine.array_elements(array).unwrap().unwrap().len(), 64);
    }

    #[test]
    fn a_holey_array_past_the_array_like_limit_still_sorts() {
        let module = blank_program("<test>");
        let mut host = TestHost;
        let mut machine = Machine::new(&module, &mut host, Limits::default());
        let length = (1 << 20) + 1;
        let mut elements = vec![Value::HOLE; length];
        elements[0] = Value::int32(2);
        elements[length - 1] = Value::int32(1);
        let array = allocate_array(&mut machine, elements).unwrap();
        invoke(&mut machine, array, "sort", &[]).unwrap();
        let sorted = machine.array_elements(array).unwrap().unwrap();
        assert_eq!(sorted.len(), length);
        assert_eq!(sorted[..2], [Value::int32(1), Value::int32(2)]);
        assert!(sorted[2..].iter().all(|element| *element == Value::HOLE));
    }

    fn array_like_with_length(machine: &mut Machine<'_, TestHost>, length: Value) -> Value {
        let target = ordinary_object(machine);
        machine.set_data_property(target, "length", length).unwrap();
        target
    }

    fn proxy_with_has_trap(
        machine: &mut Machine<'_, TestHost>,
        target: Value,
        trap: Value,
    ) -> Value {
        let handler = ordinary_object(machine);
        machine.set_data_property(handler, "has", trap).unwrap();
        super::super::super::proxy::create(machine, target, handler).unwrap()
    }

    fn cancel_on_call(
        machine: &mut Machine<'_, TestHost>,
        _this: Value,
        _args: &[Value],
        _constructing: bool,
    ) -> Result<BuiltinOutcome, EvalFailure> {
        machine.cancel.cancel();
        Ok(BuiltinOutcome::Value(Value::TRUE))
    }

    /// A claimed length with a native `has` trap and a native callback: no user
    /// code runs, so the loop itself is the only thing that can stop it.
    #[test]
    fn a_present_element_with_a_native_callback_still_charges_fuel() {
        let module = blank_program("<test>");
        let mut host = TestHost;
        let limits = Limits {
            fuel: 4,
            ..Limits::default()
        };
        let mut machine = Machine::new(&module, &mut host, limits);
        let target = array_like_with_length(&mut machine, Value::int32(8));
        let has = machine.intrinsics.global("Boolean").unwrap();
        let proxy = proxy_with_has_trap(&mut machine, target, has);
        let math = machine.intrinsics.global("Math").unwrap();
        let abs = machine.get_named_property(math, "abs").unwrap();
        assert!(matches!(
            invoke(&mut machine, proxy, "forEach", &[abs]),
            Err(EvalFailure::Runtime(RuntimeErrorKind::FuelExhausted {
                limit: 4
            }))
        ));
    }

    #[test]
    fn a_cancelled_iteration_stops_at_the_next_index() {
        let module = blank_program("<test>");
        let mut host = TestHost;
        let token = crate::CancellationToken::new();
        let mut machine =
            Machine::new_with_cancel(&module, &mut host, Limits::default(), token.clone());
        let target = array_like_with_length(&mut machine, Value::int32(8));
        let has = native(&mut machine, "cancel", cancel_on_call);
        let proxy = proxy_with_has_trap(&mut machine, target, has);
        let math = machine.intrinsics.global("Math").unwrap();
        let abs = machine.get_named_property(math, "abs").unwrap();
        assert!(matches!(
            invoke(&mut machine, proxy, "forEach", &[abs]),
            Err(EvalFailure::Runtime(RuntimeErrorKind::Cancelled))
        ));
    }

    fn summing_callback_program() -> Program<Verified> {
        let constants = vec![
            Constant::String(EcmaString::encode("acc")),
            Constant::String(EcmaString::encode("<test>")),
        ];
        let entry = Function::new(
            None,
            0,
            0,
            0,
            FunctionFlags::default(),
            vec![Instruction::Halt],
            Vec::new(),
        );
        let callback = Function::new(
            None,
            0,
            3,
            4,
            FunctionFlags::default(),
            vec![
                Instruction::LoadGlobal {
                    dst: Register::new(3),
                    name: ConstantId::new(0),
                },
                Instruction::Binary {
                    dst: Register::new(3),
                    op: BinaryOp::Add,
                    left: Register::new(3),
                    right: Register::new(0),
                },
                Instruction::StoreGlobal {
                    name: ConstantId::new(0),
                    value: Register::new(3),
                },
                Instruction::Return {
                    value: Register::new(3),
                },
            ],
            Vec::new(),
        );
        let code = Module::new(constants, vec![entry, callback], FunctionId::new(0))
            .verify()
            .expect("valid summing callback module");
        Program::link(
            vec![ProgramModule {
                name: ConstantId::new(1),
                code,
                edges: Vec::new(),
                bindings: Vec::new(),
                exports: Vec::new(),
            }],
            ModuleId::new(0),
        )
        .expect("valid summing callback program")
    }

    #[test]
    fn a_guest_callback_over_a_thousand_elements_completes_unchanged() {
        let program = summing_callback_program();
        let mut host = TestHost;
        let mut machine = Machine::new(&program, &mut host, Limits::default());
        machine.test_set_global("acc", Value::int32(0));
        let elements = (1..=1000).map(Value::int32).collect();
        let array = allocate_array(&mut machine, elements).unwrap();
        let callback = machine
            .allocate(HeapEntry::Function {
                module: ModuleId::new(0),
                function: FunctionId::new(1),
                captures: Vec::new(),
                context: None,
                properties: crate::PropertyMap::default(),
                prototype: Some(machine.intrinsics.function_prototype),
                extensible: true,
            })
            .unwrap();
        invoke(&mut machine, array, "forEach", &[callback]).unwrap();
        assert_eq!(machine.test_global("acc"), Some(Value::int32(500_500)));
    }

    #[test]
    fn a_sort_comparator_must_be_callable_before_anything_else_happens() {
        let module = blank_program("<test>");
        let mut host = TestHost;
        let mut machine = Machine::new(&module, &mut host, Limits::default());
        assert!(matches!(
            invoke(&mut machine, Value::UNDEFINED, "sort", &[Value::int32(1)]),
            Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                operation: "Array sort comparator is not callable"
            }))
        ));
    }
}
