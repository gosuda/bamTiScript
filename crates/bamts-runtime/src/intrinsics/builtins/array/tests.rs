use super::*;

#[cfg(test)]
mod fuel_tests {
    use super::super::super::test_support::{TestHost, blank_program, ordinary_object};
    use super::*;
    use crate::intrinsics::{BuiltinDef, native_function};
    use crate::{Limits, RuntimeErrorKind};

    #[test]
    fn to_sorted_pays_for_its_elements_and_not_for_its_comparisons() {
        let module = blank_program("<test>");
        let mut host = TestHost;
        let limits = Limits {
            fuel: 2100,
            ..Limits::default()
        };
        let mut machine = Machine::new(&module, &mut host, limits);
        let elements = (0..2000).rev().map(Value::int32).collect();
        let array = super::super::super::allocate_array(&mut machine, elements).unwrap();
        let method = machine.get_named_property(array, "toSorted").unwrap();
        machine.call_value(method, array, &[]).unwrap();
    }

    fn cancel_and_keep_order(
        machine: &mut Machine<'_, TestHost>,
        _this: Value,
        _args: &[Value],
        _constructing: bool,
    ) -> Result<BuiltinOutcome, EvalFailure> {
        machine.cancel.cancel();
        Ok(BuiltinOutcome::Value(Value::int32(0)))
    }

    #[test]
    fn a_cancelled_to_sorted_stops_at_the_next_comparison() {
        let module = blank_program("<test>");
        let mut host = TestHost;
        let mut machine = Machine::new(&module, &mut host, Limits::default());
        let id = machine.intrinsics.builtins.register(BuiltinDef {
            name: "cancel",
            length: 2,
            handler: cancel_and_keep_order,
        });
        let comparator = native_function(
            &mut machine.heap,
            &mut machine.atoms,
            &mut machine.shapes,
            id,
            "cancel",
            2,
        );
        let elements = (0..4).rev().map(Value::int32).collect();
        let array = super::super::super::allocate_array(&mut machine, elements).unwrap();
        let method = machine.get_named_property(array, "toSorted").unwrap();
        assert!(matches!(
            machine.call_value(method, array, &[comparator]),
            Err(EvalFailure::Runtime(RuntimeErrorKind::Cancelled))
        ));
    }

    #[test]
    fn a_loop_over_a_long_array_like_runs_out_of_fuel() {
        for (method, arguments) in [
            ("copyWithin", vec![Value::int32(0), Value::int32(1)]),
            ("toLocaleString", Vec::new()),
            ("toReversed", Vec::new()),
            ("toSorted", Vec::new()),
            ("toSpliced", Vec::new()),
            ("with", vec![Value::int32(0), Value::int32(0)]),
            ("findLast", Vec::new()),
        ] {
            let module = blank_program("<test>");
            let mut host = TestHost;
            let limits = Limits {
                fuel: 16,
                ..Limits::default()
            };
            let mut machine = Machine::new(&module, &mut host, limits);
            let object = ordinary_object(&mut machine);
            machine
                .set_data_property(object, "length", Value::int32(1000))
                .unwrap();
            let constructor = machine.intrinsics.global("Array").unwrap();
            let prototype = machine
                .get_named_property(constructor, "prototype")
                .unwrap();
            let function = machine.get_named_property(prototype, method).unwrap();
            let predicate = machine.intrinsics.global("Boolean").unwrap();
            let arguments = if method == "findLast" {
                vec![predicate]
            } else {
                arguments
            };
            assert!(
                matches!(
                    machine.call_value(function, object, &arguments),
                    Err(EvalFailure::Runtime(RuntimeErrorKind::FuelExhausted { .. }))
                ),
                "{method}"
            );
        }
    }

    /// The same holds outside `Array.prototype`: each of these builtins walks a
    /// length that the program states.
    #[test]
    fn a_loop_over_a_claimed_length_runs_out_of_fuel_outside_array() {
        for case in [
            "Intl.getCanonicalLocales",
            "String.raw",
            "JSON.stringify array",
            "JSON.stringify replacer",
            "JSON.parse reviver",
        ] {
            let module = blank_program("<test>");
            let mut host = TestHost;
            let limits = Limits {
                fuel: 16,
                ..Limits::default()
            };
            let mut machine = Machine::new(&module, &mut host, limits);
            let claimed = ordinary_object(&mut machine);
            machine
                .set_data_property(claimed, "length", Value::int32(1000))
                .unwrap();
            let long =
                super::super::super::allocate_array(&mut machine, vec![Value::int32(0); 1000])
                    .unwrap();
            let (owner, method, arguments) = match case {
                "Intl.getCanonicalLocales" => ("Intl", "getCanonicalLocales", vec![claimed]),
                "String.raw" => {
                    let template = ordinary_object(&mut machine);
                    machine.set_data_property(template, "raw", claimed).unwrap();
                    ("String", "raw", vec![template])
                }
                "JSON.stringify array" => ("JSON", "stringify", vec![long]),
                "JSON.stringify replacer" => ("JSON", "stringify", vec![claimed, long]),
                _ => {
                    let text = format!("[{}]", vec!["0"; 1000].join(","));
                    let text = super::super::super::allocate_string(
                        &mut machine,
                        bamts_bytecode::EcmaString::encode(&text),
                    )
                    .unwrap();
                    let reviver = machine.intrinsics.global("Boolean").unwrap();
                    ("JSON", "parse", vec![text, reviver])
                }
            };
            let owner = machine.intrinsics.global(owner).unwrap();
            let function = machine.get_named_property(owner, method).unwrap();
            assert!(
                matches!(
                    machine.call_value(function, owner, &arguments),
                    Err(EvalFailure::Runtime(RuntimeErrorKind::FuelExhausted { .. }))
                ),
                "{case}"
            );
        }
    }
}
#[cfg(test)]
mod copy_within_tests {
    use super::super::super::allocate_array;
    use super::super::super::test_support::{TestHost, blank_program};
    use super::*;
    use crate::Limits;

    fn array_of(machine: &mut Machine<'_, TestHost>, values: &[i32]) -> Value {
        let elements = values.iter().map(|value| Value::int32(*value as u32));
        allocate_array(machine, elements.collect()).unwrap()
    }

    fn copy(machine: &mut Machine<'_, TestHost>, array: Value, args: &[Value]) -> Vec<Value> {
        let method = machine
            .get_named_property(array, "copyWithin")
            .expect("copyWithin is installed");
        let result = machine.call_value(method, array, args).unwrap();
        assert_eq!(result, array, "copyWithin returns its receiver");
        machine.array_elements(array).unwrap().unwrap()
    }

    #[test]
    fn overlapping_ranges_copy_as_if_through_a_temporary() {
        let module = blank_program("<test>");
        let mut host = TestHost;
        let mut machine = Machine::new(&module, &mut host, Limits::default());
        let forward = array_of(&mut machine, &[1, 2, 3, 4, 5]);
        assert_eq!(
            copy(&mut machine, forward, &[Value::int32(0), Value::int32(1)]),
            [2, 3, 4, 5, 5].map(Value::int32)
        );
        let backward = array_of(&mut machine, &[1, 2, 3, 4, 5]);
        assert_eq!(
            copy(&mut machine, backward, &[Value::int32(1), Value::int32(0)]),
            [1, 1, 2, 3, 4].map(Value::int32)
        );
    }

    #[test]
    fn a_hole_at_the_source_deletes_the_destination() {
        let module = blank_program("<test>");
        let mut host = TestHost;
        let mut machine = Machine::new(&module, &mut host, Limits::default());
        let array = allocate_array(
            &mut machine,
            vec![Value::HOLE, Value::int32(2), Value::int32(3)],
        )
        .unwrap();
        assert_eq!(
            copy(
                &mut machine,
                array,
                &[Value::int32(2), Value::int32(0), Value::int32(1)]
            ),
            [Value::HOLE, Value::int32(2), Value::HOLE]
        );
    }
}

pub(in super::super) mod core_tests {
    use std::cell::RefCell;

    use bamts_bytecode::EcmaString;
    use bamts_native::Decoded;

    use super::super::super::allocate_array;
    use super::super::super::test_support::{
        TestHost, blank_program, custom_iterable, ordinary_object,
    };
    use super::*;
    use crate::intrinsics::{BuiltinDef, BuiltinHandler, native_function};
    use crate::{Limits, Property, ThrowOrigin};

    pub(super) fn native(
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

    fn call_array(
        machine: &mut Machine<'_, TestHost>,
        method_name: &str,
        args: &[Value],
    ) -> Result<Value, EvalFailure> {
        let constructor = machine.intrinsics.global("Array").unwrap();
        let method = machine.get_named_property(constructor, method_name)?;
        machine.call_value(method, constructor, args)
    }

    // ---- custom iterable helpers -------------------------------------------

    /// Builds an object with a custom `Symbol.iterator` that yields `values`
    /// in order, bypassing any structural shortcuts.

    // ---- tests -------------------------------------------------------------

    #[test]
    fn array_from_observes_custom_iterator_override() {
        let module = blank_program("<test>");
        let mut host = TestHost;
        let mut machine = Machine::new(&module, &mut host, Limits::default());

        // An array with real elements [1, 2, 3] but a custom Symbol.iterator
        // that yields [10, 20, 30]. Array.from must observe the override.
        let backing = allocate_array(
            &mut machine,
            vec![Value::int32(1), Value::int32(2), Value::int32(3)],
        )
        .unwrap();
        let source = custom_iterable(
            &mut machine,
            vec![Value::int32(10), Value::int32(20), Value::int32(30)],
        );
        // Copy the fixture state the custom iterator needs from `source` onto
        // `backing` before installing the custom Symbol.iterator.
        let values = machine.get_named_property(source, "_values").unwrap();
        let next = machine.get_named_property(source, "_next").unwrap();
        machine
            .set_data_property(backing, "_values", values)
            .unwrap();
        machine.set_data_property(backing, "_next", next).unwrap();

        let iterator_symbol = machine.intrinsics.builtins.symbol_iterator();
        let iterator_key = machine.property_key_from_value(iterator_symbol).unwrap();
        let custom_iter_fn = machine.get_property_key(source, &iterator_key).unwrap();
        machine
            .set_data_property_key(backing, iterator_key, custom_iter_fn)
            .unwrap();

        let result = call_array(&mut machine, "from", &[backing]).unwrap();
        let elements = machine.array_elements(result).unwrap().unwrap();
        assert_eq!(
            elements,
            vec![Value::int32(10), Value::int32(20), Value::int32(30)]
        );
    }

    #[test]
    fn array_from_preserves_mapper_order_and_thisarg() {
        fn mapper<H: Host>(
            machine: &mut Machine<'_, H>,
            this: Value,
            args: &[Value],
            _constructing: bool,
        ) -> Result<BuiltinOutcome, EvalFailure> {
            let element = args.first().copied().unwrap_or(Value::int32(0));
            let index = args.get(1).copied().unwrap_or(Value::int32(0));
            let offset = machine.get_named_property(this, "offset")?;
            let e = match element.decode() {
                Some(Decoded::Int32(i)) => i,
                _ => 0,
            };
            let i = match index.decode() {
                Some(Decoded::Int32(i)) => i,
                _ => 0,
            };
            let o = match offset.decode() {
                Some(Decoded::Int32(i)) => i,
                _ => 0,
            };
            Ok(BuiltinOutcome::Value(Value::int32(e * 100 + i + o)))
        }

        let module = blank_program("<test>");
        let mut host = TestHost;
        let mut machine = Machine::new(&module, &mut host, Limits::default());

        let source = custom_iterable(
            &mut machine,
            vec![Value::int32(1), Value::int32(2), Value::int32(3)],
        );
        let mapper_id = machine.intrinsics.builtins.register(BuiltinDef {
            name: "mapper",
            length: 1,
            handler: mapper::<TestHost>,
        });
        let mapper_fn = crate::intrinsics::native_function(
            &mut machine.heap,
            &mut machine.atoms,
            &mut machine.shapes,
            mapper_id,
            "mapper",
            1,
        );
        let this_arg = ordinary_object(&mut machine);
        machine
            .set_data_property(this_arg, "offset", Value::int32(1000))
            .unwrap();

        let result = call_array(&mut machine, "from", &[source, mapper_fn, this_arg]).unwrap();
        let elements = machine.array_elements(result).unwrap().unwrap();
        // element*100 + index + offset(1000)
        assert_eq!(
            elements,
            vec![
                Value::int32(1100), // 1*100 + 0 + 1000
                Value::int32(1201), // 2*100 + 1 + 1000
                Value::int32(1302), // 3*100 + 2 + 1000
            ]
        );
    }

    #[test]
    fn array_from_consumes_string_through_protocol() {
        let module = blank_program("<test>");
        let mut host = TestHost;
        let mut machine = Machine::new(&module, &mut host, Limits::default());

        let text = allocate_string(&mut machine, EcmaString::encode("abc")).unwrap();
        let result = call_array(&mut machine, "from", &[text]).unwrap();
        let elements = machine.array_elements(result).unwrap().unwrap();
        assert_eq!(elements.len(), 3);
        assert!(
            machine
                .string_value(elements[0])
                .is_some_and(|s| s.eq_ascii("a"))
        );
        assert!(
            machine
                .string_value(elements[1])
                .is_some_and(|s| s.eq_ascii("b"))
        );
        assert!(
            machine
                .string_value(elements[2])
                .is_some_and(|s| s.eq_ascii("c"))
        );
    }

    #[test]
    fn array_from_rejects_non_iterable() {
        let module = blank_program("<test>");
        let mut host = TestHost;
        let mut machine = Machine::new(&module, &mut host, Limits::default());

        let source = ordinary_object(&mut machine);
        let iterator_symbol = machine.intrinsics.builtins.symbol_iterator();
        let iterator_key = machine.property_key_from_value(iterator_symbol).unwrap();
        machine
            .set_data_property_key(source, iterator_key, Value::int32(123))
            .unwrap();
        let result = call_array(&mut machine, "from", &[source]);
        assert!(result.is_err());
    }

    // ---- Array.from protocol regressions -----------------------------------

    thread_local! {
        static LOG: RefCell<Vec<String>> = const { RefCell::new(Vec::new()) };
    }

    pub(in super::super) fn clear_log() {
        LOG.with(|log| log.borrow_mut().clear());
    }

    pub(in super::super) fn log_event(event: impl Into<String>) {
        LOG.with(|log| log.borrow_mut().push(event.into()));
    }

    pub(in super::super) fn get_log() -> Vec<String> {
        LOG.with(|log| log.borrow().clone())
    }

    fn make_test_iterable<H: Host>(machine: &mut Machine<'_, H>, iter_obj: Value) -> Value {
        fn create_fn<H: Host>(
            machine: &mut Machine<'_, H>,
            this: Value,
            _args: &[Value],
            _constructing: bool,
        ) -> Result<BuiltinOutcome, EvalFailure> {
            let iter_obj = machine.get_named_property(this, "_iter_obj")?;
            Ok(BuiltinOutcome::Value(iter_obj))
        }

        let iterable = ordinary_object(machine);
        machine
            .set_data_property(iterable, "_iter_obj", iter_obj)
            .unwrap();

        let create_id = machine.intrinsics.builtins.register(BuiltinDef {
            name: "test_symbol_iterator",
            length: 0,
            handler: create_fn::<H>,
        });
        let create_func = crate::intrinsics::native_function(
            &mut machine.heap,
            &mut machine.atoms,
            &mut machine.shapes,
            create_id,
            "test_symbol_iterator",
            0,
        );

        let iterator_symbol = machine.intrinsics.builtins.symbol_iterator();
        let iterator_key = machine.property_key_from_value(iterator_symbol).unwrap();
        machine
            .set_data_property_key(iterable, iterator_key, create_func)
            .unwrap();
        iterable
    }

    #[test]
    fn array_from_interleaves_iterator_and_mapper() {
        fn next_fn<H: Host>(
            machine: &mut Machine<'_, H>,
            this: Value,
            _args: &[Value],
            _constructing: bool,
        ) -> Result<BuiltinOutcome, EvalFailure> {
            let index_val = machine.get_named_property(this, "_index")?;
            let index = match index_val.decode() {
                Some(Decoded::Int32(i)) => i,
                _ => 0,
            };
            log_event(format!("next:{}", index));

            let res = ordinary_object(machine);
            if index == 0 {
                machine.set_data_property(res, "done", Value::FALSE)?;
                machine.set_data_property(res, "value", Value::int32(10))?;
                machine.set_data_property(this, "_index", Value::int32(1))?;
            } else if index == 1 {
                machine.set_data_property(res, "done", Value::FALSE)?;
                machine.set_data_property(res, "value", Value::int32(20))?;
                machine.set_data_property(this, "_index", Value::int32(2))?;
            } else {
                machine.set_data_property(res, "done", Value::TRUE)?;
                machine.set_data_property(res, "value", Value::UNDEFINED)?;
            }
            Ok(BuiltinOutcome::Value(res))
        }

        fn map_fn<H: Host>(
            _machine: &mut Machine<'_, H>,
            _this: Value,
            args: &[Value],
            _constructing: bool,
        ) -> Result<BuiltinOutcome, EvalFailure> {
            let val = args.first().copied().unwrap_or(Value::UNDEFINED);
            let idx = args.get(1).copied().unwrap_or(Value::UNDEFINED);
            let v = match val.decode() {
                Some(Decoded::Int32(i)) => i,
                _ => u32::MAX,
            };
            let i = match idx.decode() {
                Some(Decoded::Int32(i)) => i,
                _ => u32::MAX,
            };
            log_event(format!("map:v={}:i={}", v, i));
            Ok(BuiltinOutcome::Value(Value::int32(v * 10)))
        }

        clear_log();
        let module = blank_program("<test>");
        let mut host = TestHost;
        let mut machine = Machine::new(&module, &mut host, Limits::default());

        let next_id = machine.intrinsics.builtins.register(BuiltinDef {
            name: "next",
            length: 0,
            handler: next_fn::<TestHost>,
        });
        let next_func = crate::intrinsics::native_function(
            &mut machine.heap,
            &mut machine.atoms,
            &mut machine.shapes,
            next_id,
            "next",
            0,
        );

        let iter_obj = ordinary_object(&mut machine);
        machine
            .set_data_property(iter_obj, "_index", Value::int32(0))
            .unwrap();
        machine
            .set_data_property(iter_obj, "next", next_func)
            .unwrap();

        let iterable = make_test_iterable(&mut machine, iter_obj);

        let map_id = machine.intrinsics.builtins.register(BuiltinDef {
            name: "mapper",
            length: 2,
            handler: map_fn::<TestHost>,
        });
        let mapper_func = crate::intrinsics::native_function(
            &mut machine.heap,
            &mut machine.atoms,
            &mut machine.shapes,
            map_id,
            "mapper",
            2,
        );

        let result = call_array(&mut machine, "from", &[iterable, mapper_func]).unwrap();
        let elements = machine.array_elements(result).unwrap().unwrap();
        assert_eq!(elements, vec![Value::int32(100), Value::int32(200)]);

        assert_eq!(
            get_log(),
            vec!["next:0", "map:v=10:i=0", "next:1", "map:v=20:i=1", "next:2"]
        );
    }

    #[test]
    fn array_from_mapper_failure_closes_iterator() {
        fn next_fn<H: Host>(
            machine: &mut Machine<'_, H>,
            this: Value,
            _args: &[Value],
            _constructing: bool,
        ) -> Result<BuiltinOutcome, EvalFailure> {
            let index_val = machine.get_named_property(this, "_index")?;
            let index = match index_val.decode() {
                Some(Decoded::Int32(i)) => i,
                _ => 0,
            };
            log_event(format!("next:{}", index));

            let res = ordinary_object(machine);
            if index == 0 {
                machine.set_data_property(res, "done", Value::FALSE)?;
                machine.set_data_property(res, "value", Value::int32(10))?;
                machine.set_data_property(this, "_index", Value::int32(1))?;
            } else if index == 1 {
                machine.set_data_property(res, "done", Value::FALSE)?;
                machine.set_data_property(res, "value", Value::int32(20))?;
                machine.set_data_property(this, "_index", Value::int32(2))?;
            } else {
                machine.set_data_property(res, "done", Value::TRUE)?;
                machine.set_data_property(res, "value", Value::UNDEFINED)?;
            }
            Ok(BuiltinOutcome::Value(res))
        }

        fn return_fn<H: Host>(
            machine: &mut Machine<'_, H>,
            _this: Value,
            _args: &[Value],
            _constructing: bool,
        ) -> Result<BuiltinOutcome, EvalFailure> {
            log_event("return");
            let res = ordinary_object(machine);
            machine.set_data_property(res, "done", Value::TRUE)?;
            machine.set_data_property(res, "value", Value::UNDEFINED)?;
            Ok(BuiltinOutcome::Value(res))
        }

        fn failing_map_fn<H: Host>(
            _machine: &mut Machine<'_, H>,
            _this: Value,
            args: &[Value],
            _constructing: bool,
        ) -> Result<BuiltinOutcome, EvalFailure> {
            let val = args.first().copied().unwrap_or(Value::UNDEFINED);
            let v = match val.decode() {
                Some(Decoded::Int32(i)) => i,
                _ => u32::MAX,
            };
            if v == 20 {
                log_event("map:throws");
                Err(type_error("mapper failure"))
            } else {
                log_event(format!("map:v={}", v));
                Ok(BuiltinOutcome::Value(Value::int32(v * 10)))
            }
        }

        clear_log();
        let module = blank_program("<test>");
        let mut host = TestHost;
        let mut machine = Machine::new(&module, &mut host, Limits::default());

        let next_id = machine.intrinsics.builtins.register(BuiltinDef {
            name: "next",
            length: 0,
            handler: next_fn::<TestHost>,
        });
        let next_func = crate::intrinsics::native_function(
            &mut machine.heap,
            &mut machine.atoms,
            &mut machine.shapes,
            next_id,
            "next",
            0,
        );

        let return_id = machine.intrinsics.builtins.register(BuiltinDef {
            name: "return",
            length: 0,
            handler: return_fn::<TestHost>,
        });
        let return_func = crate::intrinsics::native_function(
            &mut machine.heap,
            &mut machine.atoms,
            &mut machine.shapes,
            return_id,
            "return",
            0,
        );

        let iter_obj = ordinary_object(&mut machine);
        machine
            .set_data_property(iter_obj, "_index", Value::int32(0))
            .unwrap();
        machine
            .set_data_property(iter_obj, "next", next_func)
            .unwrap();
        machine
            .set_data_property(iter_obj, "return", return_func)
            .unwrap();

        let iterable = make_test_iterable(&mut machine, iter_obj);

        let map_id = machine.intrinsics.builtins.register(BuiltinDef {
            name: "failing_mapper",
            length: 2,
            handler: failing_map_fn::<TestHost>,
        });
        let mapper_func = crate::intrinsics::native_function(
            &mut machine.heap,
            &mut machine.atoms,
            &mut machine.shapes,
            map_id,
            "failing_mapper",
            2,
        );

        let result = call_array(&mut machine, "from", &[iterable, mapper_func]);
        assert!(matches!(
            result,
            Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                operation: "mapper failure"
            }))
        ));

        assert_eq!(
            get_log(),
            vec!["next:0", "map:v=10", "next:1", "map:throws", "return"]
        );
    }

    #[test]
    fn array_from_next_failure_does_not_close_iterator() {
        fn next_throws_fn<H: Host>(
            _machine: &mut Machine<'_, H>,
            _this: Value,
            _args: &[Value],
            _constructing: bool,
        ) -> Result<BuiltinOutcome, EvalFailure> {
            log_event("next_throws");
            Err(type_error("next failure"))
        }

        fn return_fn<H: Host>(
            machine: &mut Machine<'_, H>,
            _this: Value,
            _args: &[Value],
            _constructing: bool,
        ) -> Result<BuiltinOutcome, EvalFailure> {
            log_event("return");
            let res = ordinary_object(machine);
            machine.set_data_property(res, "done", Value::TRUE)?;
            machine.set_data_property(res, "value", Value::UNDEFINED)?;
            Ok(BuiltinOutcome::Value(res))
        }

        clear_log();
        let module = blank_program("<test>");
        let mut host = TestHost;
        let mut machine = Machine::new(&module, &mut host, Limits::default());

        let next_id = machine.intrinsics.builtins.register(BuiltinDef {
            name: "next_throws",
            length: 0,
            handler: next_throws_fn::<TestHost>,
        });
        let next_func = crate::intrinsics::native_function(
            &mut machine.heap,
            &mut machine.atoms,
            &mut machine.shapes,
            next_id,
            "next_throws",
            0,
        );

        let return_id = machine.intrinsics.builtins.register(BuiltinDef {
            name: "return",
            length: 0,
            handler: return_fn::<TestHost>,
        });
        let return_func = crate::intrinsics::native_function(
            &mut machine.heap,
            &mut machine.atoms,
            &mut machine.shapes,
            return_id,
            "return",
            0,
        );

        let iter_obj = ordinary_object(&mut machine);
        machine
            .set_data_property(iter_obj, "next", next_func)
            .unwrap();
        machine
            .set_data_property(iter_obj, "return", return_func)
            .unwrap();

        let iterable = make_test_iterable(&mut machine, iter_obj);

        let result = call_array(&mut machine, "from", &[iterable]);
        assert!(matches!(
            result,
            Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                operation: "next failure"
            }))
        ));

        assert_eq!(get_log(), vec!["next_throws"]);
    }

    #[test]
    fn array_from_null_or_undefined_iterator_falls_back_to_array_like() {
        let module = blank_program("<test>");
        let mut host = TestHost;
        let mut machine = Machine::new(&module, &mut host, Limits::default());

        let iterator_symbol = machine.intrinsics.builtins.symbol_iterator();
        let iterator_key = machine.property_key_from_value(iterator_symbol).unwrap();

        // Null iterator
        let source_null = ordinary_object(&mut machine);
        machine
            .set_data_property_key(source_null, iterator_key.clone(), Value::NULL)
            .unwrap();
        machine
            .set_data_property(source_null, "length", Value::int32(2))
            .unwrap();
        machine
            .set_data_property(source_null, "0", Value::int32(10))
            .unwrap();
        machine
            .set_data_property(source_null, "1", Value::int32(20))
            .unwrap();

        let res_null = call_array(&mut machine, "from", &[source_null]).unwrap();
        let elems_null = machine.array_elements(res_null).unwrap().unwrap();
        assert_eq!(elems_null, vec![Value::int32(10), Value::int32(20)]);

        // Undefined iterator
        let source_undef = ordinary_object(&mut machine);
        machine
            .set_data_property_key(source_undef, iterator_key, Value::UNDEFINED)
            .unwrap();
        machine
            .set_data_property(source_undef, "length", Value::int32(2))
            .unwrap();
        machine
            .set_data_property(source_undef, "0", Value::int32(30))
            .unwrap();
        machine
            .set_data_property(source_undef, "1", Value::int32(40))
            .unwrap();

        let res_undef = call_array(&mut machine, "from", &[source_undef]).unwrap();
        let elems_undef = machine.array_elements(res_undef).unwrap().unwrap();
        assert_eq!(elems_undef, vec![Value::int32(30), Value::int32(40)]);
    }

    #[test]
    fn array_from_rejects_non_callable_mapper_and_iterator() {
        let module = blank_program("<test>");
        let mut host = TestHost;
        let mut machine = Machine::new(&module, &mut host, Limits::default());

        let source = custom_iterable(&mut machine, vec![Value::int32(1)]);
        let not_callable_mapper = Value::int32(42);
        let res_mapper = call_array(&mut machine, "from", &[source, not_callable_mapper]);
        assert!(matches!(
            res_mapper,
            Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                operation: "Array.from mapper is not callable"
            }))
        ));

        let source_bad_iter = ordinary_object(&mut machine);
        let iterator_symbol = machine.intrinsics.builtins.symbol_iterator();
        let iterator_key = machine.property_key_from_value(iterator_symbol).unwrap();
        machine
            .set_data_property_key(source_bad_iter, iterator_key, Value::int32(123))
            .unwrap();

        let res_iter = call_array(&mut machine, "from", &[source_bad_iter]);
        assert!(matches!(
            res_iter,
            Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                operation: "value is not iterable"
            }))
        ));
    }

    #[test]
    fn array_from_array_like_mapper_sees_indices_in_order() {
        fn array_like_map_fn<H: Host>(
            _machine: &mut Machine<'_, H>,
            _this: Value,
            args: &[Value],
            _constructing: bool,
        ) -> Result<BuiltinOutcome, EvalFailure> {
            let val = args.first().copied().unwrap_or(Value::UNDEFINED);
            let idx = args.get(1).copied().unwrap_or(Value::UNDEFINED);
            let v = match val.decode() {
                Some(Decoded::Int32(i)) => i,
                _ => u32::MAX,
            };
            let i = match idx.decode() {
                Some(Decoded::Int32(i)) => i,
                _ => u32::MAX,
            };
            log_event(format!("array_like_map:v={}:i={}", v, i));
            Ok(BuiltinOutcome::Value(Value::int32(v + i)))
        }

        clear_log();
        let module = blank_program("<test>");
        let mut host = TestHost;
        let mut machine = Machine::new(&module, &mut host, Limits::default());

        let source = ordinary_object(&mut machine);
        machine
            .set_data_property(source, "length", Value::int32(3))
            .unwrap();
        machine
            .set_data_property(source, "0", Value::int32(100))
            .unwrap();
        machine
            .set_data_property(source, "1", Value::int32(200))
            .unwrap();
        machine
            .set_data_property(source, "2", Value::int32(300))
            .unwrap();

        let map_id = machine.intrinsics.builtins.register(BuiltinDef {
            name: "array_like_mapper",
            length: 2,
            handler: array_like_map_fn::<TestHost>,
        });
        let mapper_func = crate::intrinsics::native_function(
            &mut machine.heap,
            &mut machine.atoms,
            &mut machine.shapes,
            map_id,
            "array_like_mapper",
            2,
        );

        let result = call_array(&mut machine, "from", &[source, mapper_func]).unwrap();
        let elements = machine.array_elements(result).unwrap().unwrap();
        assert_eq!(
            elements,
            vec![Value::int32(100), Value::int32(201), Value::int32(302)]
        );

        assert_eq!(
            get_log(),
            vec![
                "array_like_map:v=100:i=0",
                "array_like_map:v=200:i=1",
                "array_like_map:v=300:i=2"
            ]
        );
    }

    #[test]
    fn array_prototype_unscopables_descriptor_and_entries() {
        let module = blank_program("<test>");
        let mut host = TestHost;
        let mut machine = Machine::new(&module, &mut host, Limits::default());
        let array_prototype = machine.intrinsics.array_prototype;
        let unscopables_symbol = machine.intrinsics.builtins.symbol_unscopables();
        let key = machine.property_key_from_value(unscopables_symbol).unwrap();
        let descriptor = machine
            .own_descriptor(array_prototype, &key)
            .expect("descriptor lookup succeeds")
            .expect("Array.prototype[Symbol.unscopables] is defined");
        let Property::Data {
            value: unscopables,
            writable,
            enumerable,
            configurable,
        } = descriptor
        else {
            panic!("Array.prototype[Symbol.unscopables] must be a data property");
        };
        assert!(
            !writable,
            "Array.prototype[Symbol.unscopables] must be non-writable"
        );
        assert!(
            !enumerable,
            "Array.prototype[Symbol.unscopables] must be non-enumerable"
        );
        assert!(
            configurable,
            "Array.prototype[Symbol.unscopables] must be configurable"
        );
        assert_eq!(
            machine.internal_get_prototype_of(unscopables).unwrap(),
            None,
            "unscopables object must have a null prototype"
        );
        let names = [
            "at",
            "copyWithin",
            "entries",
            "fill",
            "find",
            "findIndex",
            "findLast",
            "findLastIndex",
            "flat",
            "flatMap",
            "includes",
            "keys",
            "toReversed",
            "toSorted",
            "toSpliced",
            "values",
        ];
        for name in names {
            let entry = machine
                .get_named_property(unscopables, name)
                .unwrap_or_else(|_| panic!("{name} must be present on unscopables"));
            assert_eq!(entry, Value::TRUE, "{name} must be true");
            let entry_key = PropertyKey::Named(machine.intern_str(name));
            let entry_descriptor = machine
                .own_descriptor(unscopables, &entry_key)
                .expect("entry descriptor lookup succeeds")
                .unwrap_or_else(|| panic!("{name} must have an own descriptor"));
            assert!(
                matches!(
                    entry_descriptor,
                    Property::Data {
                        value: Value::TRUE,
                        writable: true,
                        enumerable: true,
                        configurable: true,
                    }
                ),
                "{name} must be a CreateDataProperty true entry"
            );
        }
        let expected: Vec<_> = names
            .into_iter()
            .map(|name| PropertyKey::Named(machine.intern_str(name)))
            .collect();
        assert_eq!(
            machine.own_property_keys(unscopables).unwrap(),
            expected,
            "unscopables own keys must be exactly the standard entry set"
        );
    }

    // ---- iterator factory regression tests --------------------------------

    /// Calls an `Array.prototype` method (e.g. `keys`, `values`, `entries`)
    /// on `this_array` and returns the result.
    fn call_proto(
        machine: &mut Machine<'_, TestHost>,
        method_name: &str,
        this_array: Value,
    ) -> Value {
        let proto = machine.intrinsics.array_prototype;
        let method = machine.get_named_property(proto, method_name).unwrap();
        machine.call_value(method, this_array, &[]).unwrap()
    }

    /// Drives `iterator`'s `next()` once and returns `(done, value)`.
    fn iter_next(machine: &mut Machine<'_, TestHost>, iterator: Value) -> (bool, Value) {
        let next_fn = machine.get_named_property(iterator, "next").unwrap();
        let result = machine.call_value(next_fn, iterator, &[]).unwrap();
        let done = machine.get_named_property(result, "done").unwrap();
        let value = machine.get_named_property(result, "value").unwrap();
        let is_done = matches!(done.decode(), Some(Decoded::Boolean(true)));
        (is_done, value)
    }

    #[test]
    fn keys_iterator_order_and_holes() {
        let module = blank_program("<test>");
        let mut host = TestHost;
        let mut machine = Machine::new(&module, &mut host, Limits::default());

        // [1, <hole>, 3] — holes still produce a key index.
        let array = allocate_array(
            &mut machine,
            vec![Value::int32(1), Value::HOLE, Value::int32(3)],
        )
        .unwrap();

        let iter = call_proto(&mut machine, "keys", array);
        let (done, v0) = iter_next(&mut machine, iter);
        assert!(!done);
        assert!(matches!(v0.decode(), Some(Decoded::Int32(n)) if n == 0));
        let (done, v1) = iter_next(&mut machine, iter);
        assert!(!done);
        assert!(matches!(v1.decode(), Some(Decoded::Int32(n)) if n == 1));
        let (done, v2) = iter_next(&mut machine, iter);
        assert!(!done);
        assert!(matches!(v2.decode(), Some(Decoded::Int32(n)) if n == 2));
        let (done, _) = iter_next(&mut machine, iter);
        assert!(done);
    }

    #[test]
    fn values_iterator_order_and_holes() {
        let module = blank_program("<test>");
        let mut host = TestHost;
        let mut machine = Machine::new(&module, &mut host, Limits::default());

        // [1, <hole>, 3] — the hole yields `undefined`, not skipped.
        let array = allocate_array(
            &mut machine,
            vec![Value::int32(1), Value::HOLE, Value::int32(3)],
        )
        .unwrap();

        let iter = call_proto(&mut machine, "values", array);
        let (done, v0) = iter_next(&mut machine, iter);
        assert!(!done);
        assert_eq!(v0, Value::int32(1));
        let (done, v1) = iter_next(&mut machine, iter);
        assert!(!done);
        assert_eq!(v1, Value::UNDEFINED);
        let (done, v2) = iter_next(&mut machine, iter);
        assert!(!done);
        assert_eq!(v2, Value::int32(3));
        let (done, _) = iter_next(&mut machine, iter);
        assert!(done);
    }

    #[test]
    fn entries_iterator_order_and_holes() {
        let module = blank_program("<test>");
        let mut host = TestHost;
        let mut machine = Machine::new(&module, &mut host, Limits::default());

        // [1, <hole>, 3] — entries yield [index, value] including the hole.
        let array = allocate_array(
            &mut machine,
            vec![Value::int32(1), Value::HOLE, Value::int32(3)],
        )
        .unwrap();

        let iter = call_proto(&mut machine, "entries", array);

        let (done, entry) = iter_next(&mut machine, iter);
        assert!(!done);
        let pair = machine.array_elements(entry).unwrap().unwrap();
        assert!(matches!(pair[0].decode(), Some(Decoded::Int32(n)) if n == 0));
        assert_eq!(pair[1], Value::int32(1));

        let (done, entry) = iter_next(&mut machine, iter);
        assert!(!done);
        let pair = machine.array_elements(entry).unwrap().unwrap();
        assert!(matches!(pair[0].decode(), Some(Decoded::Int32(n)) if n == 1));
        assert_eq!(pair[1], Value::UNDEFINED);

        let (done, entry) = iter_next(&mut machine, iter);
        assert!(!done);
        let pair = machine.array_elements(entry).unwrap().unwrap();
        assert!(matches!(pair[0].decode(), Some(Decoded::Int32(n)) if n == 2));
        assert_eq!(pair[1], Value::int32(3));

        let (done, _) = iter_next(&mut machine, iter);
        assert!(done);
    }

    pub(in super::super) fn call_prototype(
        machine: &mut Machine<'_, TestHost>,
        name: &str,
        this: Value,
        args: &[Value],
    ) -> Result<Value, EvalFailure> {
        let proto = machine.intrinsics.array_prototype;
        let method = machine.get_named_property(proto, name)?;
        machine.call_value(method, this, args)
    }

    #[test]
    fn array_methods_read_any_object_with_a_length() {
        let module = blank_program("<test>");
        let mut host = TestHost;
        let mut machine = Machine::new(&module, &mut host, Limits::default());
        let like = ordinary_object(&mut machine);
        machine
            .set_data_property(like, "0", Value::int32(7))
            .unwrap();
        machine
            .set_data_property(like, "2", Value::int32(9))
            .unwrap();
        machine
            .set_data_property(like, "length", Value::int32(3))
            .unwrap();

        assert_eq!(
            elements(&mut machine, like).unwrap(),
            [Value::int32(7), Value::HOLE, Value::int32(9)],
            "a missing index is a hole, not undefined"
        );
        assert_eq!(
            call_prototype(&mut machine, "indexOf", like, &[Value::int32(9)]).unwrap(),
            Value::int32(2)
        );
    }

    #[test]
    fn array_mutators_write_back_to_any_object_with_a_length() {
        let module = blank_program("<test>");
        let mut host = TestHost;
        let mut machine = Machine::new(&module, &mut host, Limits::default());
        let like = ordinary_object(&mut machine);
        machine
            .set_data_property(like, "0", Value::int32(1))
            .unwrap();
        machine
            .set_data_property(like, "1", Value::int32(2))
            .unwrap();
        machine
            .set_data_property(like, "length", Value::int32(2))
            .unwrap();

        call_prototype(&mut machine, "push", like, &[Value::int32(3)]).unwrap();
        assert_eq!(
            machine.get_named_property(like, "2").unwrap(),
            Value::int32(3)
        );
        assert_eq!(
            machine.get_named_property(like, "length").unwrap(),
            Value::int32(3)
        );

        let popped = call_prototype(&mut machine, "pop", like, &[]).unwrap();
        assert_eq!(popped, Value::int32(3));
        let key = index_key(&mut machine.atoms, 2);
        assert!(
            !machine.internal_has_property(like, &key).unwrap(),
            "a removed element is deleted"
        );
        assert_eq!(
            machine.get_named_property(like, "length").unwrap(),
            Value::int32(2)
        );
    }

    #[test]
    fn an_absurd_array_like_length_is_refused_before_allocating() {
        let module = blank_program("<test>");
        let mut host = TestHost;
        let mut machine = Machine::new(&module, &mut host, Limits::default());
        let like = ordinary_object(&mut machine);
        machine
            .set_data_property(like, "length", crate::number_value(9_007_199_254_740_991.0))
            .unwrap();
        assert!(elements(&mut machine, like).is_err());
    }

    #[test]
    fn iterators_accept_array_like_receivers_and_read_live_length() {
        let module = blank_program("<test>");
        let mut host = TestHost;
        let mut machine = Machine::new(&module, &mut host, Limits::default());

        for method in ["keys", "values", "entries"] {
            let source = ordinary_object(&mut machine);
            machine
                .set_data_property(source, "length", Value::int32(1))
                .unwrap();
            machine
                .set_data_property(source, "0", Value::int32(7))
                .unwrap();
            let iterator = call_proto(&mut machine, method, source);
            for (index, expected) in [(0, 7), (1, 9)] {
                let (done, value) = iter_next(&mut machine, iterator);
                assert!(!done, "{method} must visit index {index}");
                match method {
                    "keys" => assert_eq!(value, Value::int32(index)),
                    "values" => assert_eq!(value, Value::int32(expected)),
                    "entries" => assert_eq!(
                        machine.array_elements(value).unwrap().unwrap(),
                        [Value::int32(index), Value::int32(expected)]
                    ),
                    _ => unreachable!(),
                }
                machine
                    .set_data_property(source, "length", Value::int32(2))
                    .unwrap();
                machine
                    .set_data_property(source, "1", Value::int32(9))
                    .unwrap();
            }
            assert!(iter_next(&mut machine, iterator).0);
            machine
                .set_data_property(source, "length", Value::int32(3))
                .unwrap();
            assert!(
                iter_next(&mut machine, iterator).0,
                "exhaustion is permanent"
            );
        }
    }

    #[test]
    fn iterators_box_primitives_and_reject_nullish_receivers() {
        let module = blank_program("<test>");
        let mut host = TestHost;
        let mut machine = Machine::new(&module, &mut host, Limits::default());

        for method in ["keys", "values", "entries"] {
            for receiver in [Value::NULL, Value::UNDEFINED] {
                assert!(matches!(
                    call_prototype(&mut machine, method, receiver, &[]),
                    Err(EvalFailure::Throw(ThrowOrigin::TypeError { .. }))
                ));
            }
            let iterator = call_proto(&mut machine, method, Value::int32(7));
            assert!(iter_next(&mut machine, iterator).0);
        }

        let string =
            allocate_string(&mut machine, EcmaString::from_units(&[0xd83d, 0xde00])).unwrap();
        let iterator = call_proto(&mut machine, "values", string);
        for unit in [0xd83d, 0xde00] {
            let (done, value) = iter_next(&mut machine, iterator);
            assert!(!done);
            assert_eq!(machine.string_value(value).unwrap().as_units(), [unit]);
        }
        assert!(iter_next(&mut machine, iterator).0);
    }

    #[test]
    fn iterators_read_array_accessors_and_inherited_indices() {
        fn getter(
            _machine: &mut Machine<'_, TestHost>,
            _this: Value,
            _args: &[Value],
            _constructing: bool,
        ) -> Result<BuiltinOutcome, EvalFailure> {
            log_event("index");
            Ok(BuiltinOutcome::Value(Value::int32(9)))
        }

        let module = blank_program("<test>");
        let mut host = TestHost;
        let mut machine = Machine::new(&module, &mut host, Limits::default());
        let source = allocate_array(&mut machine, vec![Value::HOLE; 2]).unwrap();
        let prototype = ordinary_object(&mut machine);
        machine
            .set_data_property(prototype, "0", Value::int32(7))
            .unwrap();
        machine.set_prototype(source, prototype).unwrap();
        let getter = native(&mut machine, "iterator index", getter);
        let key = index_key(&mut machine.atoms, 1);
        machine
            .define_accessor(source, key, getter, crate::AccessorKind::Getter)
            .unwrap();

        clear_log();
        let keys = call_proto(&mut machine, "keys", source);
        assert_eq!(iter_next(&mut machine, keys), (false, Value::int32(0)));
        assert_eq!(iter_next(&mut machine, keys), (false, Value::int32(1)));
        assert!(
            get_log().is_empty(),
            "keys must not read an indexed property"
        );
        let values = call_proto(&mut machine, "values", source);
        assert_eq!(iter_next(&mut machine, values), (false, Value::int32(7)));
        assert_eq!(iter_next(&mut machine, values), (false, Value::int32(9)));
        assert_eq!(get_log(), ["index"]);
    }

    #[test]
    fn array_iterators_keep_their_brand_on_map_and_proxy_receivers() {
        let module = blank_program("<test>");
        let mut host = TestHost;
        let mut machine = Machine::new(&module, &mut host, Limits::default());
        let map_constructor = machine.intrinsics.global("Map").unwrap();
        let map = machine.construct_value(map_constructor, &[]).unwrap();
        machine
            .set_data_property(map, "length", Value::int32(1))
            .unwrap();
        machine
            .set_data_property(map, "0", Value::int32(7))
            .unwrap();
        let handler = ordinary_object(&mut machine);
        let proxy_constructor = machine.intrinsics.global("Proxy").unwrap();
        let proxy = machine
            .construct_value(proxy_constructor, &[map, handler])
            .unwrap();
        let array_prototype = machine
            .intrinsics
            .builtins
            .iterator_family_prototype(crate::intrinsics::IteratorFamily::Array);
        let array_next = machine.get_named_property(array_prototype, "next").unwrap();
        for source in [map, proxy] {
            let iterator = call_proto(&mut machine, "values", source);
            assert_eq!(
                machine.get_named_property(iterator, "next").unwrap(),
                array_next
            );
            assert_eq!(iter_next(&mut machine, iterator), (false, Value::int32(7)));
            assert!(iter_next(&mut machine, iterator).0);
        }
    }

    #[test]
    fn iterator_advances_before_an_index_getter_throws() {
        fn getter(
            _machine: &mut Machine<'_, TestHost>,
            _this: Value,
            _args: &[Value],
            _constructing: bool,
        ) -> Result<BuiltinOutcome, EvalFailure> {
            Err(EvalFailure::ThrowValue(Value::int32(99)))
        }

        let module = blank_program("<test>");
        let mut host = TestHost;
        let mut machine = Machine::new(&module, &mut host, Limits::default());
        let source = allocate_array(&mut machine, vec![Value::HOLE, Value::int32(7)]).unwrap();
        let getter = native(&mut machine, "throwing iterator index", getter);
        let key = index_key(&mut machine.atoms, 0);
        machine
            .define_accessor(source, key, getter, crate::AccessorKind::Getter)
            .unwrap();
        let iterator = call_proto(&mut machine, "values", source);
        let next = machine.get_named_property(iterator, "next").unwrap();
        assert!(matches!(
            machine.call_value(next, iterator, &[]),
            Err(EvalFailure::ThrowValue(value)) if value == Value::int32(99)
        ));
        assert_eq!(iter_next(&mut machine, iterator), (false, Value::int32(7)));
        assert!(iter_next(&mut machine, iterator).0);
    }

    #[test]
    fn iterator_retries_a_throwing_length_getter_without_advancing() {
        fn length(
            _machine: &mut Machine<'_, TestHost>,
            _this: Value,
            _args: &[Value],
            _constructing: bool,
        ) -> Result<BuiltinOutcome, EvalFailure> {
            log_event("length");
            if get_log().len() == 1 {
                return Err(EvalFailure::ThrowValue(Value::int32(99)));
            }
            Ok(BuiltinOutcome::Value(Value::int32(1)))
        }

        let module = blank_program("<test>");
        let mut host = TestHost;
        let mut machine = Machine::new(&module, &mut host, Limits::default());
        let source = ordinary_object(&mut machine);
        machine
            .set_data_property(source, "0", Value::int32(7))
            .unwrap();
        let getter = native(&mut machine, "throwing iterator length", length);
        let key = PropertyKey::Named(machine.intern_str("length"));
        machine
            .define_accessor(source, key, getter, crate::AccessorKind::Getter)
            .unwrap();
        clear_log();
        let iterator = call_proto(&mut machine, "values", source);
        assert!(
            get_log().is_empty(),
            "creating an iterator must not read length"
        );
        let next = machine.get_named_property(iterator, "next").unwrap();
        assert!(matches!(
            machine.call_value(next, iterator, &[]),
            Err(EvalFailure::ThrowValue(value)) if value == Value::int32(99)
        ));
        assert_eq!(iter_next(&mut machine, iterator), (false, Value::int32(7)));
        assert!(iter_next(&mut machine, iterator).0);
        assert!(iter_next(&mut machine, iterator).0);
        assert_eq!(get_log(), ["length", "length", "length"]);
    }

    #[test]
    fn iterator_captures_the_cursor_before_a_reentrant_length_getter() {
        fn length(
            machine: &mut Machine<'_, TestHost>,
            this: Value,
            _args: &[Value],
            _constructing: bool,
        ) -> Result<BuiltinOutcome, EvalFailure> {
            if machine.get_named_property(this, "entered")? != Value::TRUE {
                machine.set_data_property(this, "entered", Value::TRUE)?;
                let iterator = machine.get_named_property(this, "iterator")?;
                let next = machine.get_named_property(iterator, "next")?;
                machine.call_value(next, iterator, &[])?;
            }
            Ok(BuiltinOutcome::Value(Value::int32(2)))
        }

        let module = blank_program("<test>");
        let mut host = TestHost;
        let mut machine = Machine::new(&module, &mut host, Limits::default());
        let source = ordinary_object(&mut machine);
        machine
            .set_data_property(source, "0", Value::int32(7))
            .unwrap();
        machine
            .set_data_property(source, "1", Value::int32(9))
            .unwrap();
        let getter = native(&mut machine, "reentrant iterator length", length);
        let key = PropertyKey::Named(machine.intern_str("length"));
        machine
            .define_accessor(source, key, getter, crate::AccessorKind::Getter)
            .unwrap();
        let iterator = call_proto(&mut machine, "values", source);
        machine
            .set_data_property(source, "iterator", iterator)
            .unwrap();
        assert_eq!(iter_next(&mut machine, iterator), (false, Value::int32(7)));
        assert_eq!(iter_next(&mut machine, iterator), (false, Value::int32(9)));
        assert!(iter_next(&mut machine, iterator).0);
    }

    #[test]
    fn iterator_preserves_reentrant_advancement_and_gc_roots() {
        fn getter(
            machine: &mut Machine<'_, TestHost>,
            this: Value,
            _args: &[Value],
            _constructing: bool,
        ) -> Result<BuiltinOutcome, EvalFailure> {
            machine.collect_garbage();
            let iterator = machine.get_named_property(this, "iterator")?;
            let next = machine.get_named_property(iterator, "next")?;
            let result = machine.call_value(next, iterator, &[])?;
            Ok(BuiltinOutcome::Value(
                machine.get_named_property(result, "value")?,
            ))
        }

        let module = blank_program("<test>");
        let mut host = TestHost;
        let mut machine = Machine::new(&module, &mut host, Limits::default());
        let source = allocate_array(&mut machine, vec![Value::HOLE, Value::int32(7)]).unwrap();
        let getter = native(&mut machine, "reentrant iterator index", getter);
        let key = index_key(&mut machine.atoms, 0);
        machine
            .define_accessor(source, key, getter, crate::AccessorKind::Getter)
            .unwrap();
        let iterator = call_proto(&mut machine, "values", source);
        machine
            .set_data_property(source, "iterator", iterator)
            .unwrap();
        assert_eq!(iter_next(&mut machine, iterator), (false, Value::int32(7)));
        assert!(
            iter_next(&mut machine, iterator).0,
            "the inner next consumed index 1"
        );
    }

    #[test]
    fn iterator_stays_exhausted_after_a_reentrant_length_getter() {
        fn length(
            machine: &mut Machine<'_, TestHost>,
            this: Value,
            _args: &[Value],
            _constructing: bool,
        ) -> Result<BuiltinOutcome, EvalFailure> {
            if machine.get_named_property(this, "entered")? == Value::TRUE {
                return Ok(BuiltinOutcome::Value(Value::int32(0)));
            }
            machine.set_data_property(this, "entered", Value::TRUE)?;
            let iterator = machine.get_named_property(this, "iterator")?;
            let next = machine.get_named_property(iterator, "next")?;
            let result = machine.call_value(next, iterator, &[])?;
            assert_eq!(machine.get_named_property(result, "done")?, Value::TRUE);
            machine.collect_garbage();
            Ok(BuiltinOutcome::Value(Value::int32(2)))
        }

        let module = blank_program("<test>");
        let mut host = TestHost;
        let mut machine = Machine::new(&module, &mut host, Limits::default());
        let source = ordinary_object(&mut machine);
        machine
            .set_data_property(source, "0", Value::int32(7))
            .unwrap();
        let getter = native(&mut machine, "exhausting iterator length", length);
        let key = PropertyKey::Named(machine.intern_str("length"));
        machine
            .define_accessor(source, key, getter, crate::AccessorKind::Getter)
            .unwrap();
        let iterator = call_proto(&mut machine, "values", source);
        machine
            .set_data_property(source, "iterator", iterator)
            .unwrap();
        assert_eq!(iter_next(&mut machine, iterator), (false, Value::int32(7)));
        assert!(iter_next(&mut machine, iterator).0);
        assert!(iter_next(&mut machine, iterator).0);
    }

    #[test]
    fn values_iterator_observes_mutation_during_iteration() {
        let module = blank_program("<test>");
        let mut host = TestHost;
        let mut machine = Machine::new(&module, &mut host, Limits::default());

        let array = allocate_array(
            &mut machine,
            vec![Value::int32(10), Value::int32(20), Value::int32(30)],
        )
        .unwrap();

        let iter = call_proto(&mut machine, "values", array);

        // Consume first element (10).
        let (done, v0) = iter_next(&mut machine, iter);
        assert!(!done);
        assert_eq!(v0, Value::int32(10));

        // Mutate index 1 from 20 to 99 — the iterator must see 99, not 20.
        machine
            .set_data_property(array, "1", Value::int32(99))
            .unwrap();

        let (done, v1) = iter_next(&mut machine, iter);
        assert!(!done);
        assert_eq!(v1, Value::int32(99));

        let (done, v2) = iter_next(&mut machine, iter);
        assert!(!done);
        assert_eq!(v2, Value::int32(30));

        let (done, _) = iter_next(&mut machine, iter);
        assert!(done);
    }

    fn custom_join<H: Host>(
        machine: &mut Machine<'_, H>,
        _this: Value,
        _args: &[Value],
        _constructing: bool,
    ) -> Result<BuiltinOutcome, EvalFailure> {
        Ok(BuiltinOutcome::Value(allocate_string(
            machine,
            EcmaString::encode("custom"),
        )?))
    }

    fn join_length_getter<H: Host>(
        machine: &mut Machine<'_, H>,
        this: Value,
        _args: &[Value],
        _constructing: bool,
    ) -> Result<BuiltinOutcome, EvalFailure> {
        machine.set_data_property(this, "length", Value::int32(1))?;
        Ok(BuiltinOutcome::Value(allocate_string(
            machine,
            EcmaString::encode("mutated"),
        )?))
    }

    #[test]
    fn join_snapshots_length_and_reads_each_index_dynamically() {
        let module = blank_program("<test>");
        let mut host = TestHost;
        let mut machine = Machine::new(&module, &mut host, Limits::default());

        let array = allocate_array(
            &mut machine,
            vec![Value::int32(1), Value::HOLE, Value::int32(3)],
        )
        .unwrap();

        let getter_id = machine.intrinsics.builtins.register(BuiltinDef {
            name: "join length getter",
            length: 0,
            handler: join_length_getter::<TestHost>,
        });
        let getter = crate::intrinsics::native_function(
            &mut machine.heap,
            &mut machine.atoms,
            &mut machine.shapes,
            getter_id,
            "join length getter",
            0,
        );

        let key = PropertyKey::Named(machine.intern_str("1"));
        machine
            .define_accessor(array, key, getter, crate::AccessorKind::Getter)
            .unwrap();

        let result = call_proto(&mut machine, "join", array);
        let text = machine.string_value(result).expect("join returns a string");
        assert_eq!(text, EcmaString::encode("1,mutated,"));
    }

    #[test]
    fn to_string_uses_dynamic_join_and_object_fallback() {
        let module = blank_program("<test>");
        let mut host = TestHost;
        let mut machine = Machine::new(&module, &mut host, Limits::default());
        let array = allocate_array(&mut machine, vec![Value::int32(1), Value::int32(2)]).unwrap();

        let result = call_proto(&mut machine, "toString", array);
        assert!(
            machine
                .string_value(result)
                .is_some_and(|text| text.eq_ascii("1,2"))
        );

        let custom_id = machine.intrinsics.builtins.register(BuiltinDef {
            name: "custom join",
            length: 0,
            handler: custom_join::<TestHost>,
        });
        let custom = crate::intrinsics::native_function(
            &mut machine.heap,
            &mut machine.atoms,
            &mut machine.shapes,
            custom_id,
            "custom join",
            0,
        );
        machine.set_data_property(array, "join", custom).unwrap();
        let result = call_proto(&mut machine, "toString", array);
        assert!(
            machine
                .string_value(result)
                .is_some_and(|text| text.eq_ascii("custom"))
        );

        machine
            .set_data_property(array, "join", Value::int32(0))
            .unwrap();
        let result = call_proto(&mut machine, "toString", array);
        assert!(
            machine
                .string_value(result)
                .is_some_and(|text| text.eq_ascii("[object Array]"))
        );
    }
}
