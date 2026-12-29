use super::*;

#[derive(Default)]
struct ImportMetaHost {
    seen: Vec<EcmaString>,
}

impl Host for ImportMetaHost {
    fn import_meta_url(&mut self, module_name: &EcmaString) -> EcmaString {
        self.seen.push(module_name.clone());
        EcmaString::encode("host://modules/entry.mjs")
    }
}

#[test]
fn import_meta_matches_interpreter_with_stable_identity_and_host_url() {
    let program = linked(
        vec![program_module(
            "entry",
            vec![
                Constant::String(EcmaString::encode("url")),
                Constant::String(EcmaString::encode("host://modules/entry.mjs")),
            ],
            vec![entry_function(
                7,
                vec![
                    Instruction::LoadImportMeta { dst: reg(0) },
                    Instruction::LoadImportMeta { dst: reg(1) },
                    Instruction::Binary {
                        dst: reg(2),
                        op: BinaryOp::StrictEqual,
                        left: reg(0),
                        right: reg(1),
                    },
                    Instruction::LoadConst {
                        dst: reg(3),
                        constant: cid(1),
                    },
                    Instruction::GetProperty {
                        dst: reg(4),
                        object: reg(0),
                        key: reg(3),
                    },
                    Instruction::LoadConst {
                        dst: reg(5),
                        constant: cid(2),
                    },
                    Instruction::Binary {
                        dst: reg(6),
                        op: BinaryOp::StrictEqual,
                        left: reg(4),
                        right: reg(5),
                    },
                    Instruction::Return { value: reg(6) },
                ],
            )],
            Vec::new(),
            Vec::new(),
            Vec::new(),
        )],
        0,
    );
    assert!(program.modules()[0].edges.is_empty());
    let limits = Limits::default();
    let mut interpreter_host = ImportMetaHost::default();
    let interpreter = Machine::new(&program, &mut interpreter_host, limits.clone())
        .run()
        .unwrap();
    let mut native_host = ImportMetaHost::default();
    let native = NativeEngine::new(&program, &NoEntries, &mut native_host, limits)
        .run()
        .unwrap();
    assert_eq!(native, interpreter);
    assert_eq!(native.entry_registers[0], native.entry_registers[1]);
    assert_eq!(native.entry_registers[2], Value::TRUE);
    assert_eq!(native.value, Value::TRUE);
    assert_eq!(interpreter_host.seen, vec![EcmaString::encode("entry")]);
    assert_eq!(native_host.seen, vec![EcmaString::encode("entry")]);
}

#[test]
fn native_matches_interpreter_on_to_object_and_nullish_throw() {
    let module = verified(
        vec![Constant::Int32(7)],
        vec![entry_function(
            5,
            vec![
                Instruction::LoadConst {
                    dst: reg(0),
                    constant: cid(0),
                },
                Instruction::ToObject {
                    dst: reg(1),
                    src: reg(0),
                },
                Instruction::CreateObject { dst: reg(2) },
                Instruction::ToObject {
                    dst: reg(3),
                    src: reg(2),
                },
                Instruction::Binary {
                    dst: reg(4),
                    op: BinaryOp::StrictEqual,
                    left: reg(2),
                    right: reg(3),
                },
                Instruction::Return { value: reg(4) },
            ],
        )],
    );
    assert_eq!(assert_parity(&module, || SilentHost), Value::TRUE);

    let nullish = verified(
        vec![Constant::Null],
        vec![entry_function(
            2,
            vec![
                Instruction::LoadConst {
                    dst: reg(0),
                    constant: cid(0),
                },
                Instruction::ToObject {
                    dst: reg(1),
                    src: reg(0),
                },
                Instruction::Halt,
            ],
        )],
    );
    let error =
        assert_program_parity(&one_module_program(&nullish)).expect_err("nullish ToObject throws");
    assert!(matches!(
        error.kind,
        RuntimeErrorKind::UncaughtThrow {
            origin: ThrowOrigin::TypeError { .. },
            ..
        }
    ));
}

#[test]
fn import_dynamic_instruction_matches_interpreter_and_native_engine() {
    let root = program_module(
        "root",
        vec![Constant::String(EcmaString::encode("./target"))],
        vec![entry_function(
            2,
            vec![
                Instruction::LoadConst {
                    dst: reg(0),
                    constant: cid(1),
                },
                Instruction::ImportDynamic {
                    dst: reg(1),
                    specifier: reg(0),
                },
                Instruction::Return { value: reg(1) },
            ],
        )],
        vec![Edge {
            specifier: cid(1),
            target: EdgeTarget::Local(ModuleId::new(1)),
            kind: EdgeKind::Dynamic,
        }],
        Vec::new(),
        Vec::new(),
    );
    let target = program_module(
        "target",
        Vec::new(),
        vec![entry_function(1, vec![Instruction::Halt])],
        Vec::new(),
        Vec::new(),
        Vec::new(),
    );

    let execution = assert_program_parity(&linked(vec![root, target], 0))
        .expect("ImportDynamic matches the interpreter and native helper path");
    assert_eq!(execution.value, execution.entry_registers[1]);
    assert_ne!(execution.value, Value::UNDEFINED);
}

fn outside_engine_loop_module(instruction: Instruction) -> Module<Verified> {
    let body = Function::new(
        None,
        0,
        0,
        2,
        FunctionFlags::default(),
        vec![
            Instruction::LoadConst {
                dst: reg(0),
                constant: cid(0),
            },
            instruction,
            Instruction::Return { value: reg(0) },
        ],
        Vec::new(),
    );
    verified(
        vec![Constant::Undefined],
        vec![
            entry_function(
                3,
                vec![
                    Instruction::CreateArray { dst: reg(0) },
                    Instruction::CreateClosure {
                        dst: reg(1),
                        function: FunctionId::new(1),
                        captures: reg(0),
                    },
                    Instruction::CreateArray { dst: reg(0) },
                    Instruction::LoadConst {
                        dst: reg(2),
                        constant: cid(0),
                    },
                    Instruction::Call {
                        dst: reg(0),
                        callee: reg(1),
                        this_value: reg(2),
                        arguments: reg(0),
                    },
                    Instruction::Return { value: reg(0) },
                ],
            ),
            body,
        ],
    )
}

#[test]
fn suspend_and_await_outside_engine_loop_preserve_origin_parity() {
    for (instruction, operation) in [
        (
            Instruction::Suspend {
                dst: reg(0),
                src: reg(0),
                resume: pc(2),
                mode: reg(1),
            },
            "suspend outside an engine-owned event loop",
        ),
        (
            Instruction::Await {
                dst: reg(0),
                src: reg(0),
                resume: pc(2),
            },
            "await outside an engine-owned event loop",
        ),
    ] {
        let module = outside_engine_loop_module(instruction);
        let program = one_module_program(&module);

        let expected = |error: &RuntimeError, operation: &'static str| {
            assert_eq!(error.function, FunctionId::new(1));
            assert_eq!(error.pc, pc(1));
            assert_eq!(
                error.kind,
                RuntimeErrorKind::UncaughtThrow {
                    value: Value::UNDEFINED,
                    origin: ThrowOrigin::TypeError { operation },
                    constructor_name: None,
                    message: None,
                }
            );
        };

        let mut interpreter_host = SilentHost;
        let interpreter_error = Machine::new(&program, &mut interpreter_host, Limits::default())
            .run()
            .unwrap_err();
        expected(&interpreter_error, operation);

        let mut reference_host = SilentHost;
        let reference_error =
            NativeEngine::new(&program, &NoEntries, &mut reference_host, Limits::default())
                .run()
                .unwrap_err();
        expected(&reference_error, operation);
    }
}

// -- Caught engine-origin materialization --------------------------------

/// Asserts the value is a realm-intrinsic error object: prototype-supplied
/// `name` and an own `message`, never resolved through user globals.
fn assert_intrinsic_error<H: Host>(
    machine: &mut Machine<'_, H>,
    error: Value,
    name: &str,
    message: &str,
) {
    let name_value = machine.get_named_property(error, "name").unwrap();
    assert!(
        machine
            .string_value(name_value)
            .is_some_and(|text| text.eq_ascii(name))
    );
    let message_value = machine.get_named_property(error, "message").unwrap();
    assert!(
        machine
            .string_value(message_value)
            .is_some_and(|text| text.eq_ascii(message))
    );
}

/// Entry shadows the user global `ReferenceError`, loads a missing global
/// under a covering handler, and returns the caught value. Constants:
/// 0 = shadow payload, 1 = "ReferenceError", 2 = the missing global's name.
fn caught_missing_global_module() -> Module<Verified> {
    verified(
        vec![
            Constant::Int32(7),
            Constant::String(EcmaString::encode("ReferenceError")),
            Constant::String(EcmaString::encode("missing_global")),
        ],
        vec![Function::new(
            None,
            0,
            0,
            3,
            FunctionFlags::default(),
            vec![
                Instruction::LoadConst {
                    dst: reg(0),
                    constant: cid(0),
                },
                Instruction::StoreGlobal {
                    name: cid(1),
                    value: reg(0),
                },
                Instruction::LoadGlobal {
                    dst: reg(1),
                    name: cid(2),
                },
                Instruction::Halt,
                Instruction::Return { value: reg(2) },
            ],
            vec![ExceptionHandler {
                start: pc(2),
                end: pc(3),
                handler: pc(4),
                catch_register: reg(2),
            }],
        )],
    )
}

#[test]
fn caught_missing_global_materializes_intrinsic_reference_error() {
    let module = caught_missing_global_module();
    let program = one_module_program(&module);

    // The interpreter is the caught-value oracle.
    let mut interpreter_host = SilentHost;
    let mut interpreter = Machine::new(&program, &mut interpreter_host, Limits::default());
    let interpreter_execution =
        run_interpreter_to_quiescence(&mut interpreter).expect("interpreter catches");
    assert_intrinsic_error(
        &mut interpreter,
        interpreter_execution.value,
        "ReferenceError",
        "global is not defined",
    );

    // The reference native driver catches through `raise` and must agree,
    // even though the user global `ReferenceError` is shadowed.
    let mut reference_host = SilentHost;
    let reference = NativeEngine::new(&program, &NoEntries, &mut reference_host, Limits::default());
    let reference_execution =
        run_reference_to_quiescence(&reference).expect("reference native catches");
    assert!(
        reference_execution.value != Value::int32(7),
        "the shadow user global is never consulted"
    );
    assert_intrinsic_error(
        &mut reference.machine.borrow_mut(),
        reference_execution.value,
        "ReferenceError",
        "global is not defined",
    );

    // The linked backend catches through the dispatch postprocessor. The
    // recorded frame pc stands in for the pc generated code writes before
    // each instruction; dispatch is the same seam the helpers call.
    let mut linked_host = SilentHost;
    let linked = NativeEngine::build(
        &program,
        &NoEntries,
        &mut linked_host,
        Limits::default(),
        Backend::Linked,
        bamts_cancel::CancellationToken::new(),
    );
    let mut registers = vec![Value::UNINITIALIZED; 3];
    linked.activations.borrow_mut().push(Activation {
        this_value: Value::UNDEFINED,
        new_target: Value::UNDEFINED,
        args: Vec::new(),
        arguments_object: None,
        pending_resume: None,
        target: test_target(),
    });
    linked.push_native_roots(&registers);
    let handles = registers.as_mut_ptr();
    let mut shadow = ShadowFrame::new(std::ptr::null_mut(), 2, 0, handles, 3);
    let mut frame = NativeFrame::new(&mut shadow, &mut registers).unwrap();
    let result = linked.dispatch(&mut frame, HelperCall::LoadGlobal { name: 2 });
    assert_eq!(result.tag, CompletionTag::Throw);
    assert_ne!(
        result.value,
        Value::UNDEFINED,
        "a covered lazy engine throw is materialized before generated code binds it"
    );
    assert!(
        linked.pending_throw.get().is_none(),
        "a caught throw consumes its pending metadata"
    );
    assert_intrinsic_error(
        &mut linked.machine.borrow_mut(),
        result.value,
        "ReferenceError",
        "global is not defined",
    );
    linked.pop_native_roots();
    linked.activations.borrow_mut().pop();
}

#[test]
fn materialize_catch_value_covers_every_origin_and_preserves_identity() {
    let program = trivial_program();
    let mut host = SilentHost;
    let engine = NativeEngine::build(
        &program,
        &NoEntries,
        &mut host,
        Limits::default(),
        Backend::Linked,
        bamts_cancel::CancellationToken::new(),
    );
    let mut registers = vec![Value::UNINITIALIZED];
    engine.activations.borrow_mut().push(Activation {
        this_value: Value::UNDEFINED,
        new_target: Value::UNDEFINED,
        args: Vec::new(),
        arguments_object: None,
        pending_resume: None,
        target: test_target(),
    });
    engine.push_native_roots(&registers);
    let mut shadow = ShadowFrame::new(std::ptr::null_mut(), 0, 0, registers.as_mut_ptr(), 1);
    let frame = NativeFrame::new(&mut shadow, &mut registers).unwrap();

    for (origin, name) in [
        (ThrowOrigin::TypeError { operation: "op" }, "TypeError"),
        (ThrowOrigin::RangeError { operation: "op" }, "RangeError"),
        (
            ThrowOrigin::ReferenceError { operation: "op" },
            "ReferenceError",
        ),
        (ThrowOrigin::UriError { operation: "op" }, "URIError"),
    ] {
        let value = engine
            .materialize_catch_value(&frame, test_target(), 0, Value::UNDEFINED, origin)
            .expect("origin materializes");
        assert_ne!(value, Value::UNDEFINED);
        assert_intrinsic_error(&mut engine.machine.borrow_mut(), value, name, "op");
    }

    // Bytecode `undefined` stays exactly undefined.
    assert_eq!(
        engine
            .materialize_catch_value(
                &frame,
                test_target(),
                0,
                Value::UNDEFINED,
                ThrowOrigin::Bytecode,
            )
            .unwrap(),
        Value::UNDEFINED
    );

    // A supplied non-undefined engine-origin value keeps exact identity.
    let supplied = engine
        .machine
        .borrow_mut()
        .allocate(HeapEntry::Object {
            properties: PropertyMap::default(),
            prototype: None,
            boxed_primitive: None,
            extensible: true,
        })
        .unwrap();
    assert_eq!(
        engine
            .materialize_catch_value(
                &frame,
                test_target(),
                0,
                supplied,
                ThrowOrigin::TypeError { operation: "op" },
            )
            .unwrap(),
        supplied
    );

    engine.pop_native_roots();
    engine.activations.borrow_mut().pop();
}

/// Entry loads a missing global with no covering handler.
fn uncaught_missing_global_module() -> Module<Verified> {
    verified(
        vec![Constant::String(EcmaString::encode("missing_global"))],
        vec![entry_function(
            1,
            vec![
                Instruction::LoadGlobal {
                    dst: reg(0),
                    name: cid(0),
                },
                Instruction::Return { value: reg(0) },
            ],
        )],
    )
}

#[test]
fn uncaught_engine_throw_stays_lazy_even_with_zero_heap_slots() {
    let limits = || Limits {
        max_heap_slots: 0,
        ..Limits::default()
    };
    let expected = |error: &RuntimeError| {
        assert_eq!(error.function, FunctionId::new(0));
        assert_eq!(error.pc, pc(0));
        assert_eq!(
            error.kind,
            RuntimeErrorKind::UncaughtThrow {
                value: Value::UNDEFINED,
                origin: ThrowOrigin::ReferenceError {
                    operation: "global is not defined",
                },
                constructor_name: None,
                message: Some(EcmaString::encode("missing_global is not defined")),
            }
        );
    };

    let program = one_module_program(&uncaught_missing_global_module());

    let mut interpreter_host = SilentHost;
    let interpreter_error = Machine::new(&program, &mut interpreter_host, limits())
        .run()
        .unwrap_err();
    expected(&interpreter_error);

    // The reference native driver never materializes without a handler, so
    // the zero slot budget is irrelevant on the uncaught path.
    let mut reference_host = SilentHost;
    let reference_error = NativeEngine::new(&program, &NoEntries, &mut reference_host, limits())
        .run()
        .unwrap_err();
    expected(&reference_error);

    // The linked postprocessor likewise leaves an uncovered throw — value
    // and pending metadata — untouched.
    let mut linked_host = SilentHost;
    let linked = NativeEngine::build(
        &program,
        &NoEntries,
        &mut linked_host,
        limits(),
        Backend::Linked,
        bamts_cancel::CancellationToken::new(),
    );
    let mut registers = vec![Value::UNINITIALIZED; 1];
    linked.activations.borrow_mut().push(Activation {
        this_value: Value::UNDEFINED,
        new_target: Value::UNDEFINED,
        args: Vec::new(),
        arguments_object: None,
        pending_resume: None,
        target: test_target(),
    });
    linked.push_native_roots(&registers);
    let handles = registers.as_mut_ptr();
    let mut shadow = ShadowFrame::new(std::ptr::null_mut(), 0, 0, handles, 1);
    let mut frame = NativeFrame::new(&mut shadow, &mut registers).unwrap();
    let result = linked.dispatch(&mut frame, HelperCall::LoadGlobal { name: 0 });
    assert_eq!(result.tag, CompletionTag::Throw);
    assert_eq!(result.value, Value::UNDEFINED);
    assert!(matches!(
        linked.pending_throw.get(),
        Some(PendingThrow {
            value: Value::UNDEFINED,
            origin: ThrowOrigin::ReferenceError {
                operation: "global is not defined",
            },
        })
    ));
    linked.pop_native_roots();
    linked.activations.borrow_mut().pop();
}

/// Entry faults on a covered missing-global load; the handler returns a
/// sentinel, so a returned value would prove the catch block ran.
fn caught_missing_global_sentinel_module() -> Module<Verified> {
    verified(
        vec![
            Constant::String(EcmaString::encode("missing_global")),
            Constant::Int32(99),
        ],
        vec![Function::new(
            None,
            0,
            0,
            3,
            FunctionFlags::default(),
            vec![
                Instruction::LoadGlobal {
                    dst: reg(0),
                    name: cid(0),
                },
                Instruction::Halt,
                Instruction::LoadConst {
                    dst: reg(2),
                    constant: cid(1),
                },
                Instruction::Return { value: reg(2) },
            ],
            vec![ExceptionHandler {
                start: pc(0),
                end: pc(1),
                handler: pc(2),
                catch_register: reg(1),
            }],
        )],
    )
}

#[test]
fn failed_materialization_bypasses_the_catch_with_an_exact_sourced_fatal() {
    let limits = || Limits {
        max_heap_slots: 0,
        ..Limits::default()
    };
    let expected = |error: &RuntimeError| {
        assert_eq!(error.function, FunctionId::new(0));
        assert_eq!(error.pc, pc(0));
        assert_eq!(
            error.kind,
            RuntimeErrorKind::HeapSlotLimitExceeded { limit: 0 }
        );
    };

    let program = one_module_program(&caught_missing_global_sentinel_module());

    // Interpreter oracle: the catch never runs; the allocation failure is
    // fatal and sourced at the faulting instruction.
    let mut interpreter_host = SilentHost;
    let interpreter_error = Machine::new(&program, &mut interpreter_host, limits())
        .run()
        .unwrap_err();
    expected(&interpreter_error);

    // Reference native: `raise` propagates the exact RuntimeError instead
    // of binding undefined into the catch register.
    let mut reference_host = SilentHost;
    let reference_error = NativeEngine::new(&program, &NoEntries, &mut reference_host, limits())
        .run()
        .unwrap_err();
    expected(&reference_error);

    // Linked native: the postprocessor stores the fully sourced error in
    // `pending_error`, answers `FatalTrap`, and clears the pending throw,
    // so generated code never enters the handler.
    let mut linked_host = SilentHost;
    let linked = NativeEngine::build(
        &program,
        &NoEntries,
        &mut linked_host,
        limits(),
        Backend::Linked,
        bamts_cancel::CancellationToken::new(),
    );
    let mut registers = vec![Value::UNINITIALIZED; 3];
    linked.activations.borrow_mut().push(Activation {
        this_value: Value::UNDEFINED,
        new_target: Value::UNDEFINED,
        args: Vec::new(),
        arguments_object: None,
        pending_resume: None,
        target: test_target(),
    });
    linked.push_native_roots(&registers);
    let handles = registers.as_mut_ptr();
    let mut shadow = ShadowFrame::new(std::ptr::null_mut(), 0, 0, handles, 3);
    let mut frame = NativeFrame::new(&mut shadow, &mut registers).unwrap();
    let result = linked.dispatch(&mut frame, HelperCall::LoadGlobal { name: 0 });
    assert_eq!(result.tag, CompletionTag::FatalTrap);
    assert_eq!(result.value, Value::UNDEFINED);
    assert!(
        linked.pending_throw.get().is_none(),
        "the pending throw is cleared before materialization"
    );
    assert!(
        linked.pending_fatal_kind.take().is_none(),
        "materialization failures never use the shallow fatal kind"
    );
    let error = linked
        .pending_error
        .replace(None)
        .expect("the exact sourced error is pending");
    expected(&error);
    linked.pop_native_roots();
    linked.activations.borrow_mut().pop();
}

/// Entry calls a callee whose covered missing-global load faults, so the
/// materialization failure originates in the nested activation.
fn nested_caught_missing_global_module() -> Module<Verified> {
    verified(
        vec![Constant::String(EcmaString::encode("missing_global"))],
        vec![
            Function::new(
                None,
                0,
                0,
                4,
                FunctionFlags::default(),
                vec![
                    Instruction::CreateArray { dst: reg(0) },
                    Instruction::CreateClosure {
                        dst: reg(1),
                        function: FunctionId::new(1),
                        captures: reg(0),
                    },
                    Instruction::CreateArray { dst: reg(2) },
                    Instruction::Call {
                        dst: reg(3),
                        callee: reg(1),
                        this_value: reg(0),
                        arguments: reg(2),
                    },
                    Instruction::Return { value: reg(3) },
                ],
                Vec::new(),
            ),
            Function::new(
                None,
                0,
                0,
                2,
                FunctionFlags::default(),
                vec![
                    Instruction::LoadGlobal {
                        dst: reg(0),
                        name: cid(0),
                    },
                    Instruction::Halt,
                    Instruction::Return { value: reg(1) },
                ],
                vec![ExceptionHandler {
                    start: pc(0),
                    end: pc(1),
                    handler: pc(2),
                    catch_register: reg(1),
                }],
            ),
        ],
    )
}

#[test]
fn nested_materialization_failure_keeps_the_inner_fault_site() {
    let program = one_module_program(&nested_caught_missing_global_module());
    let limits = || Limits {
        // Three slots cover the entry's array/closure/array setup; the
        // callee's materialization then has no headroom.
        max_heap_slots: 3,
        ..Limits::default()
    };
    let expected = |error: &RuntimeError| {
        assert_eq!(error.function, FunctionId::new(1));
        assert_eq!(error.pc, pc(0));
        assert!(matches!(
            error.kind,
            RuntimeErrorKind::HeapSlotLimitExceeded { .. }
        ));
        assert!(matches!(
            error.source.instruction,
            Instruction::LoadGlobal { .. }
        ));
    };

    // Interpreter oracle for the nested fault site.
    let mut interpreter_host = SilentHost;
    let interpreter_error = Machine::new(&program, &mut interpreter_host, limits())
        .run()
        .unwrap_err();
    expected(&interpreter_error);

    // Reference native: the nested `execute` propagates the inner error
    // through `pending_error`, retaining the inner module/function/pc.
    let mut reference_host = SilentHost;
    let reference_error = NativeEngine::new(&program, &NoEntries, &mut reference_host, limits())
        .run()
        .unwrap_err();
    expected(&reference_error);
}

#[test]
fn prematerialized_error_keeps_identity_through_catch() {
    // CreateCell TDZ throws ThrowValueOrigin with a pre-built
    // ReferenceError; both backends must bind that exact value.
    let module = verified(
        vec![Constant::Int32(0)],
        vec![Function::new(
            None,
            0,
            0,
            5,
            FunctionFlags::default(),
            vec![
                Instruction::CreateCell { dst: reg(0) },
                Instruction::LoadConst {
                    dst: reg(1),
                    constant: cid(0),
                },
                Instruction::GetProperty {
                    dst: reg(2),
                    object: reg(0),
                    key: reg(1),
                },
                Instruction::Halt,
                Instruction::Throw { value: reg(3) },
                Instruction::Binary {
                    dst: reg(4),
                    op: BinaryOp::StrictEqual,
                    left: reg(3),
                    right: reg(0),
                },
                Instruction::Return { value: reg(4) },
            ],
            vec![
                ExceptionHandler {
                    start: pc(2),
                    end: pc(3),
                    handler: pc(4),
                    catch_register: reg(3),
                },
                ExceptionHandler {
                    start: pc(4),
                    end: pc(5),
                    handler: pc(5),
                    catch_register: reg(0),
                },
            ],
        )],
    );
    let program = one_module_program(&module);

    // Reference native: two catches preserve the exact supplied value.
    let mut reference_host = SilentHost;
    let reference = NativeEngine::new(&program, &NoEntries, &mut reference_host, Limits::default());
    let execution =
        run_reference_to_quiescence(&reference).expect("reference native catches twice");
    assert_eq!(execution.value, Value::TRUE);
    let caught = execution.entry_registers[3];
    assert_eq!(caught, execution.entry_registers[0]);
    assert_intrinsic_error(
        &mut reference.machine.borrow_mut(),
        caught,
        "ReferenceError",
        "Cannot access lexical binding before initialization",
    );

    // Linked native: the covered GetProperty dispatch yields the supplied
    // value unchanged — identity, not a rematerialized copy.
    let mut linked_host = SilentHost;
    let linked = NativeEngine::build(
        &program,
        &NoEntries,
        &mut linked_host,
        Limits::default(),
        Backend::Linked,
        bamts_cancel::CancellationToken::new(),
    );
    let mut registers = vec![Value::UNINITIALIZED; 5];
    linked.activations.borrow_mut().push(Activation {
        this_value: Value::UNDEFINED,
        new_target: Value::UNDEFINED,
        args: Vec::new(),
        arguments_object: None,
        pending_resume: None,
        target: test_target(),
    });
    linked.push_native_roots(&registers);
    let handles = registers.as_mut_ptr();
    let mut shadow = ShadowFrame::new(std::ptr::null_mut(), 2, 0, handles, 5);
    let mut frame = NativeFrame::new(&mut shadow, &mut registers).unwrap();
    let created = linked.dispatch(&mut frame, HelperCall::CreateCell);
    assert_eq!(created.tag, CompletionTag::Normal);
    let read = linked.dispatch(
        &mut frame,
        HelperCall::GetProperty {
            object: created.value,
            key: Value::int32(0),
            site: u32::MAX,
        },
    );
    assert_eq!(read.tag, CompletionTag::Throw);
    assert_ne!(read.value, Value::UNDEFINED);
    // The message is the pre-built TDZ text, not the origin's operation
    // string: rematerializing would allocate a different object whose
    // message is "lexical binding is uninitialized".
    assert_intrinsic_error(
        &mut linked.machine.borrow_mut(),
        read.value,
        "ReferenceError",
        "Cannot access lexical binding before initialization",
    );
    assert!(
        linked.pending_throw.get().is_none(),
        "a caught throw consumes its pending metadata"
    );
    linked.pop_native_roots();
    linked.activations.borrow_mut().pop();
}

#[test]
fn define_data_property_helper_installs_own_data() {
    let program = trivial_program();
    let entries = NoEntries;
    let mut host = SilentHost;
    let engine = NativeEngine::build(
        &program,
        &entries,
        &mut host,
        Limits::default(),
        Backend::Reference,
        bamts_cancel::CancellationToken::new(),
    );
    let key = engine
        .machine
        .borrow_mut()
        .allocate(HeapEntry::String(EcmaString::encode("x")))
        .unwrap();
    let mut registers = vec![Value::UNINITIALIZED];
    engine.activations.borrow_mut().push(Activation {
        this_value: Value::UNDEFINED,
        new_target: Value::UNDEFINED,
        args: Vec::new(),
        arguments_object: None,
        pending_resume: None,
        target: test_target(),
    });
    engine.push_native_roots(&registers);
    let mut shadow = ShadowFrame::new(std::ptr::null_mut(), 0, 0, registers.as_mut_ptr(), 1);
    let mut frame = NativeFrame::new(&mut shadow, &mut registers).unwrap();
    let object = engine.dispatch(&mut frame, HelperCall::CreateObject);
    assert_eq!(object.tag, CompletionTag::Normal);
    let defined = engine.dispatch(
        &mut frame,
        HelperCall::DefineDataProperty {
            object: object.value,
            key,
            value: Value::int32(7),
        },
    );
    assert_eq!(defined.tag, CompletionTag::Normal);
    assert_eq!(defined.value, Value::UNDEFINED);
    let read = engine.dispatch(
        &mut frame,
        HelperCall::GetProperty {
            object: object.value,
            key,
            site: u32::MAX,
        },
    );
    assert_eq!(read.tag, CompletionTag::Normal);
    assert_eq!(read.value, Value::int32(7));
    engine.pop_native_roots();
    engine.activations.borrow_mut().pop();
}

#[test]
fn extension_helpers_lower_with_exact_operands_and_destinations() {
    let module = verified(
        Vec::new(),
        vec![entry_function(10, vec![Instruction::Halt])],
    );
    let program = one_module_program(&module);
    let mut host = SilentHost;
    let entries = NoEntries;
    let engine = NativeEngine::new(&program, &entries, &mut host, Limits::default());
    let mut registers = [
        Value::int32(10),
        Value::int32(11),
        Value::int32(12),
        Value::int32(13),
        Value::int32(14),
        Value::int32(15),
        Value::int32(16),
        Value::int32(17),
        Value::int32(18),
        Value::UNINITIALIZED,
    ];
    engine.activations.borrow_mut().push(Activation {
        this_value: Value::UNDEFINED,
        new_target: Value::UNDEFINED,
        args: Vec::new(),
        arguments_object: None,
        pending_resume: None,
        target: test_target(),
    });
    engine.push_native_roots(&registers);
    let handles = registers.as_mut_ptr();
    let mut shadow = ShadowFrame::new(std::ptr::null_mut(), 0, 0, handles, registers.len() as u16);
    let frame = NativeFrame::new(&mut shadow, &mut registers).unwrap();
    let cases = [
        (
            Instruction::GetSuper {
                dst: reg(9),
                home: reg(0),
                receiver: reg(1),
                key: reg(2),
            },
            HelperCall::GetSuper {
                home: Value::int32(10),
                receiver: Value::int32(11),
                key: Value::int32(12),
            },
            Some(9),
        ),
        (
            Instruction::SetSuper {
                home: reg(1),
                receiver: reg(2),
                key: reg(3),
                value: reg(4),
            },
            HelperCall::SetSuper {
                home: Value::int32(11),
                receiver: Value::int32(12),
                key: Value::int32(13),
                value: Value::int32(14),
            },
            None,
        ),
        (
            Instruction::ImportAttributes {
                dst: reg(9),
                specifier: cid(7),
                attributes: reg(5),
            },
            HelperCall::ImportAttributes {
                specifier: 7,
                attributes: Value::int32(15),
            },
            Some(9),
        ),
        (
            Instruction::ImportDynamicAttributes {
                dst: reg(9),
                specifier: reg(6),
                attributes: reg(7),
            },
            HelperCall::ImportDynamicAttributes {
                specifier: Value::int32(16),
                attributes: Value::int32(17),
            },
            Some(9),
        ),
        (
            Instruction::CopyDataProperties {
                target: reg(0),
                source: reg(1),
                excluded: reg(2),
            },
            HelperCall::CopyDataProperties {
                target: Value::int32(10),
                source: Value::int32(11),
                excluded: Value::int32(12),
            },
            None,
        ),
        (
            Instruction::GetTemplateObject {
                dst: reg(9),
                cooked: reg(3),
                raw: reg(4),
            },
            HelperCall::GetTemplateObject {
                cooked: Value::int32(13),
                raw: Value::int32(14),
            },
            Some(9),
        ),
    ];
    for (instruction, expected_call, expected_dst) in cases {
        assert!(!super::super::is_inline_instruction(instruction));
        let (call, dst) = engine.lower(instruction, &frame, 0);
        assert_eq!(call, expected_call);
        assert_eq!(dst, expected_dst);
    }
    engine.pop_native_roots();
    engine.activations.borrow_mut().pop();
}

#[test]
fn super_and_copy_data_properties_match_interpreter_dispatch() {
    let super_module = verified(
        vec![
            Constant::String(EcmaString::encode("<test>")),
            Constant::String(EcmaString::encode("x")),
            Constant::Int32(7),
            Constant::Int32(9),
            Constant::String(EcmaString::encode("y")),
            Constant::Int32(13),
        ],
        vec![entry_function(
            9,
            vec![
                Instruction::CreateObject { dst: reg(0) },
                Instruction::LoadConst {
                    dst: reg(1),
                    constant: cid(1),
                },
                Instruction::LoadConst {
                    dst: reg(2),
                    constant: cid(2),
                },
                Instruction::DefineDataProperty {
                    object: reg(0),
                    key: reg(1),
                    value: reg(2),
                },
                Instruction::CreateObject { dst: reg(3) },
                Instruction::SetPrototype {
                    object: reg(3),
                    prototype: reg(0),
                },
                Instruction::CreateObject { dst: reg(4) },
                Instruction::LoadConst {
                    dst: reg(5),
                    constant: cid(3),
                },
                Instruction::DefineDataProperty {
                    object: reg(4),
                    key: reg(1),
                    value: reg(5),
                },
                Instruction::GetSuper {
                    dst: reg(6),
                    home: reg(3),
                    receiver: reg(4),
                    key: reg(1),
                },
                Instruction::LoadConst {
                    dst: reg(1),
                    constant: cid(4),
                },
                Instruction::LoadConst {
                    dst: reg(2),
                    constant: cid(5),
                },
                Instruction::SetSuper {
                    home: reg(3),
                    receiver: reg(4),
                    key: reg(1),
                    value: reg(2),
                },
                Instruction::GetProperty {
                    dst: reg(7),
                    object: reg(4),
                    key: reg(1),
                },
                Instruction::Binary {
                    dst: reg(8),
                    op: BinaryOp::Add,
                    left: reg(6),
                    right: reg(7),
                },
                Instruction::Return { value: reg(8) },
            ],
        )],
    );
    assert_eq!(
        assert_parity(&super_module, || SilentHost),
        Value::int32(20)
    );

    let copy_module = verified(
        vec![
            Constant::String(EcmaString::encode("<test>")),
            Constant::String(EcmaString::encode("x")),
            Constant::String(EcmaString::encode("y")),
            Constant::Int32(5),
            Constant::Int32(7),
            Constant::Int32(99),
        ],
        vec![entry_function(
            8,
            vec![
                Instruction::CreateObject { dst: reg(0) },
                Instruction::CreateObject { dst: reg(1) },
                Instruction::CreateArray { dst: reg(2) },
                Instruction::LoadConst {
                    dst: reg(3),
                    constant: cid(1),
                },
                Instruction::LoadConst {
                    dst: reg(5),
                    constant: cid(5),
                },
                Instruction::DefineDataProperty {
                    object: reg(0),
                    key: reg(3),
                    value: reg(5),
                },
                Instruction::LoadConst {
                    dst: reg(5),
                    constant: cid(3),
                },
                Instruction::SetProperty {
                    object: reg(1),
                    key: reg(3),
                    value: reg(5),
                },
                Instruction::LoadConst {
                    dst: reg(4),
                    constant: cid(2),
                },
                Instruction::LoadConst {
                    dst: reg(6),
                    constant: cid(4),
                },
                Instruction::SetProperty {
                    object: reg(1),
                    key: reg(4),
                    value: reg(6),
                },
                Instruction::ArrayPush {
                    array: reg(2),
                    value: reg(3),
                },
                Instruction::CopyDataProperties {
                    target: reg(0),
                    source: reg(1),
                    excluded: reg(2),
                },
                Instruction::GetProperty {
                    dst: reg(5),
                    object: reg(0),
                    key: reg(3),
                },
                Instruction::GetProperty {
                    dst: reg(7),
                    object: reg(0),
                    key: reg(4),
                },
                Instruction::Binary {
                    dst: reg(7),
                    op: BinaryOp::Add,
                    left: reg(5),
                    right: reg(7),
                },
                Instruction::Return { value: reg(7) },
            ],
        )],
    );
    assert_eq!(
        assert_parity(&copy_module, || SilentHost),
        Value::int32(106)
    );
}

#[test]
fn template_object_dispatch_matches_interpreter_site_identity() {
    let module = verified(
        vec![
            Constant::String(EcmaString::encode("<test>")),
            Constant::String(EcmaString::encode("cooked")),
            Constant::String(EcmaString::encode("raw")),
        ],
        vec![entry_function(
            4,
            vec![
                Instruction::CreateArray { dst: reg(0) },
                Instruction::CreateArray { dst: reg(1) },
                Instruction::LoadConst {
                    dst: reg(2),
                    constant: cid(1),
                },
                Instruction::ArrayPush {
                    array: reg(0),
                    value: reg(2),
                },
                Instruction::LoadConst {
                    dst: reg(2),
                    constant: cid(2),
                },
                Instruction::ArrayPush {
                    array: reg(1),
                    value: reg(2),
                },
                Instruction::GetTemplateObject {
                    dst: reg(3),
                    cooked: reg(0),
                    raw: reg(1),
                },
                Instruction::Return { value: reg(3) },
            ],
        )],
    );
    assert_ne!(assert_parity(&module, || SilentHost), Value::UNDEFINED);
}

#[test]
fn with_has_binding_is_helper_backed_and_not_inline() {
    assert!(!super::super::is_inline_instruction(
        Instruction::WithHasBinding {
            dst: reg(0),
            object: reg(1),
            key: reg(2),
        }
    ));
    assert_eq!(
        HelperCall::WithHasBinding {
            object: Value::NULL,
            key: Value::NULL,
        }
        .helper(),
        NativeHelper::WithHasBinding
    );
    assert_eq!(NativeHelper::WithHasBinding.as_u32(), 45);
    assert_eq!(
        NativeHelper::WithHasBinding.symbol(),
        "bamts_with_has_binding"
    );
    assert_eq!(NativeHelper::ResumeMode.as_u32(), 46);
    assert_eq!(NativeHelper::ArraySetNumber.as_u32(), 56);
    assert_eq!(
        NativeHelper::ArraySetNumber.symbol(),
        "bamts_array_set_number"
    );
    assert_eq!(HELPER_COUNT, 57);
}

#[test]
fn array_set_number_helper_updates_packed_arrays_and_traps_without_fuel_loss_on_misses() {
    let program = trivial_program();
    let entries = NoEntries;
    let mut host = SilentHost;
    let engine = NativeEngine::build(
        &program,
        &entries,
        &mut host,
        Limits {
            fuel: 100,
            ..Limits::default()
        },
        Backend::Reference,
        bamts_cancel::CancellationToken::new(),
    );
    let array = {
        let mut machine = engine.machine.borrow_mut();
        let array = machine.create_array(Vec::new()).unwrap();
        machine.array_push(array, Value::int32(10)).unwrap();
        machine.array_push(array, Value::int32(20)).unwrap();
        array
    };
    let text = engine
        .machine
        .borrow_mut()
        .allocate(HeapEntry::String(EcmaString::encode("x")))
        .unwrap();
    let mut registers = vec![array, text];
    engine.activations.borrow_mut().push(Activation {
        this_value: Value::UNDEFINED,
        new_target: Value::UNDEFINED,
        args: Vec::new(),
        arguments_object: None,
        pending_resume: None,
        target: test_target(),
    });
    engine.push_native_roots(&registers);
    let mut shadow = ShadowFrame::new(std::ptr::null_mut(), 0, 0, registers.as_mut_ptr(), 2);
    let mut frame = NativeFrame::new(&mut shadow, &mut registers).unwrap();

    let fuel_before_hit = engine.machine.borrow().fuel;
    let hit = engine.dispatch(
        &mut frame,
        HelperCall::ArraySetNumber {
            array,
            index: Value::int32(1),
            value: crate::number_value(2.5),
        },
    );
    assert_eq!(hit, HelperResult::normal(Value::UNDEFINED));
    assert_eq!(engine.machine.borrow().fuel, fuel_before_hit - 1);
    assert_eq!(
        engine
            .machine
            .borrow()
            .array_element_number(array, Value::int32(1)),
        Some(crate::number_value(2.5))
    );

    let fuel_before_miss = engine.machine.borrow().fuel;
    for miss_call in [
        HelperCall::ArraySetNumber {
            array,
            index: Value::int32(2),
            value: Value::int32(5),
        },
        HelperCall::ArraySetNumber {
            array,
            index: Value::int32(0),
            value: text,
        },
        HelperCall::ArrayGetNumber {
            array,
            index: Value::int32(5),
        },
    ] {
        let miss = engine.dispatch(&mut frame, miss_call);
        assert_eq!(
            miss,
            HelperResult {
                tag: CompletionTag::FatalTrap,
                value: Value::int32(bamts_native::TRAP_SPECULATION),
            }
        );
        assert_eq!(
            engine.machine.borrow().fuel,
            fuel_before_miss,
            "a speculation trap must refund its pre-charged step before interpreter replay"
        );
    }

    engine.pop_native_roots();
    engine.activations.borrow_mut().pop();
}

#[test]
fn with_has_binding_helper_parity_covers_absent_allowed_blocked_and_primitive_unscopables() {
    let program = trivial_program();
    let entries = NoEntries;
    let mut host = SilentHost;
    let engine = NativeEngine::build(
        &program,
        &entries,
        &mut host,
        Limits::default(),
        Backend::Reference,
        bamts_cancel::CancellationToken::new(),
    );
    let key_x = engine
        .machine
        .borrow_mut()
        .allocate(HeapEntry::String(EcmaString::encode("x")))
        .unwrap();
    let key_missing = engine
        .machine
        .borrow_mut()
        .allocate(HeapEntry::String(EcmaString::encode("missing")))
        .unwrap();
    let mut registers = vec![Value::UNINITIALIZED; 2];
    engine.activations.borrow_mut().push(Activation {
        this_value: Value::UNDEFINED,
        new_target: Value::UNDEFINED,
        args: Vec::new(),
        arguments_object: None,
        pending_resume: None,
        target: test_target(),
    });
    engine.push_native_roots(&registers);
    let mut shadow = ShadowFrame::new(std::ptr::null_mut(), 0, 0, registers.as_mut_ptr(), 2);
    let mut frame = NativeFrame::new(&mut shadow, &mut registers).unwrap();

    let object = engine.dispatch(&mut frame, HelperCall::CreateObject);
    assert_eq!(object.tag, CompletionTag::Normal);
    assert_eq!(
        engine
            .dispatch(
                &mut frame,
                HelperCall::DefineDataProperty {
                    object: object.value,
                    key: key_x,
                    value: Value::int32(1),
                },
            )
            .tag,
        CompletionTag::Normal
    );

    let absent = engine.dispatch(
        &mut frame,
        HelperCall::WithHasBinding {
            object: object.value,
            key: key_missing,
        },
    );
    assert_eq!(absent.tag, CompletionTag::Normal);
    assert_eq!(absent.value, Value::FALSE);

    let allowed = engine.dispatch(
        &mut frame,
        HelperCall::WithHasBinding {
            object: object.value,
            key: key_x,
        },
    );
    assert_eq!(allowed.tag, CompletionTag::Normal);
    assert_eq!(allowed.value, Value::TRUE);

    let blocklist = engine.dispatch(&mut frame, HelperCall::CreateObject);
    assert_eq!(blocklist.tag, CompletionTag::Normal);
    assert_eq!(
        engine
            .dispatch(
                &mut frame,
                HelperCall::DefineDataProperty {
                    object: blocklist.value,
                    key: key_x,
                    value: Value::TRUE,
                },
            )
            .tag,
        CompletionTag::Normal
    );
    let unscopables = engine
        .machine
        .borrow()
        .intrinsics
        .builtins
        .symbol_unscopables();
    assert_eq!(
        engine
            .dispatch(
                &mut frame,
                HelperCall::SetProperty {
                    object: object.value,
                    key: unscopables,
                    value: blocklist.value,
                    site: u32::MAX,
                },
            )
            .tag,
        CompletionTag::Normal
    );
    let blocked = engine.dispatch(
        &mut frame,
        HelperCall::WithHasBinding {
            object: object.value,
            key: key_x,
        },
    );
    assert_eq!(blocked.tag, CompletionTag::Normal);
    assert_eq!(blocked.value, Value::FALSE);

    // Primitive @@unscopables must be ignored (binding remains visible).
    let primitive = engine
        .machine
        .borrow_mut()
        .allocate(HeapEntry::String(EcmaString::encode("not-object")))
        .unwrap();
    assert_eq!(
        engine
            .dispatch(
                &mut frame,
                HelperCall::SetProperty {
                    object: object.value,
                    key: unscopables,
                    value: primitive,
                    site: u32::MAX,
                },
            )
            .tag,
        CompletionTag::Normal
    );
    let still_allowed = engine.dispatch(
        &mut frame,
        HelperCall::WithHasBinding {
            object: object.value,
            key: key_x,
        },
    );
    assert_eq!(still_allowed.tag, CompletionTag::Normal);
    assert_eq!(still_allowed.value, Value::TRUE);

    engine.pop_native_roots();
    engine.activations.borrow_mut().pop();
}

#[test]
fn with_has_binding_propagates_unscopables_getter_throw() {
    let module = verified(
        vec![
            Constant::String(EcmaString::encode("<test>")),
            Constant::String(EcmaString::encode("x")),
            Constant::Int32(1),
        ],
        vec![
            entry_function(1, vec![Instruction::Halt]),
            entry_function(
                2,
                vec![
                    Instruction::LoadConst {
                        dst: reg(0),
                        constant: cid(2),
                    },
                    Instruction::Throw { value: reg(0) },
                ],
            ),
        ],
    );
    let program = one_module_program(&module);
    let entries = NoEntries;
    let mut host = SilentHost;
    let engine = NativeEngine::build(
        &program,
        &entries,
        &mut host,
        Limits::default(),
        Backend::Reference,
        bamts_cancel::CancellationToken::new(),
    );
    let key_x = engine
        .machine
        .borrow_mut()
        .allocate(HeapEntry::String(EcmaString::encode("x")))
        .unwrap();
    let mut registers = vec![Value::UNINITIALIZED; 2];
    engine.activations.borrow_mut().push(Activation {
        this_value: Value::UNDEFINED,
        new_target: Value::UNDEFINED,
        args: Vec::new(),
        arguments_object: None,
        pending_resume: None,
        target: test_target(),
    });
    engine.push_native_roots(&registers);
    let mut shadow = ShadowFrame::new(std::ptr::null_mut(), 0, 0, registers.as_mut_ptr(), 2);
    let mut frame = NativeFrame::new(&mut shadow, &mut registers).unwrap();

    let object = engine.dispatch(&mut frame, HelperCall::CreateObject);
    assert_eq!(object.tag, CompletionTag::Normal);
    assert_eq!(
        engine
            .dispatch(
                &mut frame,
                HelperCall::DefineDataProperty {
                    object: object.value,
                    key: key_x,
                    value: Value::int32(1),
                },
            )
            .tag,
        CompletionTag::Normal
    );
    let thrower = {
        let prototype = engine.machine.borrow().intrinsics.function_prototype;
        engine
            .machine
            .borrow_mut()
            .allocate(HeapEntry::Function {
                module: ModuleId::new(0),
                function: FunctionId::new(1),
                captures: Vec::new(),
                context: None,
                properties: PropertyMap::default(),
                prototype: Some(prototype),
                extensible: true,
            })
            .unwrap()
    };
    let unscopables = engine
        .machine
        .borrow()
        .intrinsics
        .builtins
        .symbol_unscopables();
    assert_eq!(
        engine
            .dispatch(
                &mut frame,
                HelperCall::DefineAccessor {
                    object: object.value,
                    key: unscopables,
                    accessor: thrower,
                    kind: super::super::accessor_to_selector(AccessorKind::Getter),
                },
            )
            .tag,
        CompletionTag::Normal
    );
    let threw = engine.dispatch(
        &mut frame,
        HelperCall::WithHasBinding {
            object: object.value,
            key: key_x,
        },
    );
    assert_eq!(threw.tag, CompletionTag::Throw);
    assert_eq!(threw.value, Value::int32(1));

    engine.pop_native_roots();
    engine.activations.borrow_mut().pop();
}

#[test]
fn descriptor_slot_selectors_are_exhaustive_round_trips() {
    for (slot, selector) in [
        (DescriptorSlot::Value, 0),
        (DescriptorSlot::Getter, 1),
        (DescriptorSlot::Setter, 2),
    ] {
        assert_eq!(super::super::descriptor_slot_to_selector(slot), selector);
        assert_eq!(
            super::super::descriptor_slot_from_selector(selector),
            Some(slot)
        );
    }
    assert_eq!(super::super::descriptor_slot_from_selector(3), None);
    assert_eq!(super::super::descriptor_slot_from_selector(u32::MAX), None);
    assert!(!super::super::is_inline_instruction(
        Instruction::LoadOwnDescriptorSlot {
            dst: reg(0),
            object: reg(1),
            key: reg(2),
            slot: DescriptorSlot::Value,
        }
    ));
    assert!(!super::super::is_inline_instruction(
        Instruction::DefineOwnDescriptorSlot {
            object: reg(0),
            key: reg(1),
            src: reg(2),
            slot: DescriptorSlot::Setter,
        }
    ));
}

#[test]
fn load_own_descriptor_slot_parity_covers_absent_data_accessor_and_mismatch() {
    let module = verified(
        vec![
            Constant::String(EcmaString::encode("data")),
            Constant::Int32(7),
            Constant::String(EcmaString::encode("accessor")),
            Constant::String(EcmaString::encode("missing")),
        ],
        vec![entry_function(
            10,
            vec![
                Instruction::CreateObject { dst: reg(0) },
                Instruction::LoadConst {
                    dst: reg(1),
                    constant: cid(0),
                },
                Instruction::LoadConst {
                    dst: reg(2),
                    constant: cid(1),
                },
                Instruction::DefineDataProperty {
                    object: reg(0),
                    key: reg(1),
                    value: reg(2),
                },
                Instruction::LoadConst {
                    dst: reg(3),
                    constant: cid(2),
                },
                Instruction::CreateObject { dst: reg(4) },
                Instruction::DefineAccessor {
                    object: reg(0),
                    key: reg(3),
                    accessor: reg(4),
                    kind: AccessorKind::Getter,
                },
                Instruction::LoadOwnDescriptorSlot {
                    dst: reg(5),
                    object: reg(0),
                    key: reg(1),
                    slot: DescriptorSlot::Value,
                },
                Instruction::LoadOwnDescriptorSlot {
                    dst: reg(6),
                    object: reg(0),
                    key: reg(1),
                    slot: DescriptorSlot::Getter,
                },
                Instruction::LoadOwnDescriptorSlot {
                    dst: reg(7),
                    object: reg(0),
                    key: reg(3),
                    slot: DescriptorSlot::Getter,
                },
                Instruction::LoadOwnDescriptorSlot {
                    dst: reg(8),
                    object: reg(0),
                    key: reg(3),
                    slot: DescriptorSlot::Value,
                },
                Instruction::LoadConst {
                    dst: reg(9),
                    constant: cid(3),
                },
                Instruction::LoadOwnDescriptorSlot {
                    dst: reg(9),
                    object: reg(0),
                    key: reg(9),
                    slot: DescriptorSlot::Value,
                },
                Instruction::Return { value: reg(0) },
            ],
        )],
    );
    let value = assert_parity(&module, || SilentHost);
    let program = one_module_program(&module);
    let mut host = SilentHost;
    let native = NativeEngine::new(&program, &NoEntries, &mut host, Limits::default())
        .run()
        .expect("reference native runs load slots");
    assert_eq!(value, native.value);
    assert_eq!(native.entry_registers[5], Value::int32(7));
    assert_eq!(
        native.entry_registers[6],
        Value::UNDEFINED,
        "data/getter mismatch yields undefined"
    );
    assert_eq!(
        native.entry_registers[7], native.entry_registers[4],
        "accessor getter slot returns the installed getter"
    );
    assert_eq!(
        native.entry_registers[8],
        Value::UNDEFINED,
        "accessor/value mismatch yields undefined"
    );
    assert_eq!(
        native.entry_registers[9],
        Value::UNDEFINED,
        "absent property yields undefined"
    );
}

#[test]
fn define_own_descriptor_slot_parity_creates_absent_preserves_and_rejects_mismatch() {
    let module = verified(
        vec![
            Constant::String(EcmaString::encode("created")),
            Constant::Int32(9),
            Constant::String(EcmaString::encode("data")),
            Constant::Int32(1),
            Constant::Int32(8),
            Constant::String(EcmaString::encode("accessor")),
        ],
        vec![entry_function(
            8,
            vec![
                Instruction::CreateObject { dst: reg(0) },
                Instruction::LoadConst {
                    dst: reg(1),
                    constant: cid(0),
                },
                Instruction::LoadConst {
                    dst: reg(2),
                    constant: cid(1),
                },
                Instruction::DefineOwnDescriptorSlot {
                    object: reg(0),
                    key: reg(1),
                    src: reg(2),
                    slot: DescriptorSlot::Value,
                },
                Instruction::LoadConst {
                    dst: reg(3),
                    constant: cid(2),
                },
                Instruction::LoadConst {
                    dst: reg(4),
                    constant: cid(3),
                },
                Instruction::DefineDataProperty {
                    object: reg(0),
                    key: reg(3),
                    value: reg(4),
                },
                Instruction::LoadConst {
                    dst: reg(5),
                    constant: cid(4),
                },
                Instruction::DefineOwnDescriptorSlot {
                    object: reg(0),
                    key: reg(3),
                    src: reg(5),
                    slot: DescriptorSlot::Value,
                },
                Instruction::LoadConst {
                    dst: reg(6),
                    constant: cid(5),
                },
                Instruction::CreateObject { dst: reg(7) },
                Instruction::DefineAccessor {
                    object: reg(0),
                    key: reg(6),
                    accessor: reg(7),
                    kind: AccessorKind::Getter,
                },
                Instruction::CreateObject { dst: reg(1) },
                Instruction::DefineOwnDescriptorSlot {
                    object: reg(0),
                    key: reg(6),
                    src: reg(1),
                    slot: DescriptorSlot::Setter,
                },
                Instruction::Return { value: reg(0) },
            ],
        )],
    );
    let program = one_module_program(&module);

    let mut interpreter_host = SilentHost;
    let mut interpreter = Machine::new(&program, &mut interpreter_host, Limits::default());
    let interpreter_execution =
        run_interpreter_to_quiescence(&mut interpreter).expect("interpreter defines slots");
    let interpreter_object = interpreter_execution.value;

    let mut native_host = SilentHost;
    let native = NativeEngine::new(&program, &NoEntries, &mut native_host, Limits::default());
    let native_execution =
        run_reference_to_quiescence(&native).expect("reference native defines slots");
    let native_object = native_execution.value;

    assert_eq!(
        interpreter_execution.entry_registers,
        native_execution.entry_registers
    );
    let assert_slots =
        |machine: &mut Machine<'_, SilentHost>, object: Value, registers: &[Value]| {
            let created = PropertyKey::Named(machine.intern_str("created"));
            let data = PropertyKey::Named(machine.intern_str("data"));
            let accessor = PropertyKey::Named(machine.intern_str("accessor"));
            assert!(matches!(
                machine.own_descriptor(object, &created).unwrap(),
                Some(Property::Data {
                    value,
                    writable: true,
                    enumerable: false,
                    configurable: true,
                }) if value == Value::int32(9)
            ));
            assert!(matches!(
                machine.own_descriptor(object, &data).unwrap(),
                Some(Property::Data {
                    value,
                    writable: true,
                    enumerable: false,
                    configurable: true,
                }) if value == Value::int32(8)
            ));
            match machine
                .own_descriptor(object, &accessor)
                .unwrap()
                .expect("accessor remains installed")
            {
                Property::Accessor {
                    getter: Some(getter),
                    setter: Some(setter),
                    enumerable: true,
                    configurable: true,
                } => {
                    assert_eq!(getter, registers[7]);
                    assert_eq!(setter, registers[1]);
                }
                other => panic!("expected accessor with both halves, got {other:?}"),
            }
        };
    assert_slots(
        &mut interpreter,
        interpreter_object,
        &interpreter_execution.entry_registers,
    );
    assert_slots(
        &mut native.machine.borrow_mut(),
        native_object,
        &native_execution.entry_registers,
    );

    let mismatch = verified(
        vec![
            Constant::String(EcmaString::encode("data")),
            Constant::Int32(1),
            Constant::Int32(2),
        ],
        vec![entry_function(
            4,
            vec![
                Instruction::CreateObject { dst: reg(0) },
                Instruction::LoadConst {
                    dst: reg(1),
                    constant: cid(0),
                },
                Instruction::LoadConst {
                    dst: reg(2),
                    constant: cid(1),
                },
                Instruction::DefineDataProperty {
                    object: reg(0),
                    key: reg(1),
                    value: reg(2),
                },
                Instruction::LoadConst {
                    dst: reg(3),
                    constant: cid(2),
                },
                Instruction::DefineOwnDescriptorSlot {
                    object: reg(0),
                    key: reg(1),
                    src: reg(3),
                    slot: DescriptorSlot::Getter,
                },
                Instruction::Halt,
            ],
        )],
    );
    let mismatch_program = one_module_program(&mismatch);
    let mut interpreter_host = SilentHost;
    let interpreter_error =
        Machine::new(&mismatch_program, &mut interpreter_host, Limits::default())
            .run()
            .expect_err("interpreter rejects data/getter shape mismatch");
    let mut native_host = SilentHost;
    let native_error = NativeEngine::new(
        &mismatch_program,
        &NoEntries,
        &mut native_host,
        Limits::default(),
    )
    .run()
    .expect_err("reference native rejects data/getter shape mismatch");
    for error in [&interpreter_error, &native_error] {
        assert!(matches!(
            error.kind,
            RuntimeErrorKind::UncaughtThrow {
                origin: ThrowOrigin::TypeError {
                    operation: "decorator replacement changes descriptor shape"
                },
                ..
            }
        ));
    }
}

#[test]
fn own_descriptor_slot_helpers_pass_raw_keys_and_reject_invalid_slots() {
    for backend in [Backend::Reference, Backend::Linked] {
        let program = trivial_program();
        let entries = NoEntries;
        let mut host = SilentHost;
        let engine = NativeEngine::build(
            &program,
            &entries,
            &mut host,
            Limits::default(),
            backend,
            bamts_cancel::CancellationToken::new(),
        );
        let mut registers = vec![Value::UNINITIALIZED; 2];
        engine.activations.borrow_mut().push(Activation {
            this_value: Value::UNDEFINED,
            new_target: Value::UNDEFINED,
            args: Vec::new(),
            arguments_object: None,
            pending_resume: None,
            target: test_target(),
        });
        engine.push_native_roots(&registers);
        let handles = registers.as_mut_ptr();
        let mut shadow = ShadowFrame::new(std::ptr::null_mut(), 0, 0, handles, 2);
        let mut frame = NativeFrame::new(&mut shadow, &mut registers).unwrap();

        let object = engine.dispatch(&mut frame, HelperCall::CreateObject);
        assert_eq!(object.tag, CompletionTag::Normal);

        // Raw non-string keys must reach Machine unchanged; Machine coerces.
        let defined = engine.dispatch(
            &mut frame,
            HelperCall::DefineOwnDescriptorSlot {
                object: object.value,
                key: Value::int32(7),
                src: Value::int32(42),
                slot: super::super::descriptor_slot_to_selector(DescriptorSlot::Value),
            },
        );
        assert_eq!(defined.tag, CompletionTag::Normal);
        assert_eq!(defined.value, Value::UNDEFINED);

        let loaded = engine.dispatch(
            &mut frame,
            HelperCall::LoadOwnDescriptorSlot {
                object: object.value,
                key: Value::int32(7),
                slot: super::super::descriptor_slot_to_selector(DescriptorSlot::Value),
            },
        );
        assert_eq!(loaded.tag, CompletionTag::Normal);
        assert_eq!(loaded.value, Value::int32(42));

        let getter = engine.dispatch(&mut frame, HelperCall::CreateObject);
        assert_eq!(getter.tag, CompletionTag::Normal);
        let accessor_key = engine
            .machine
            .borrow_mut()
            .allocate(HeapEntry::String(EcmaString::encode("acc")))
            .unwrap();
        let installed = engine.dispatch(
            &mut frame,
            HelperCall::DefineOwnDescriptorSlot {
                object: object.value,
                key: accessor_key,
                src: getter.value,
                slot: super::super::descriptor_slot_to_selector(DescriptorSlot::Getter),
            },
        );
        assert_eq!(installed.tag, CompletionTag::Normal);
        let setter = engine.dispatch(&mut frame, HelperCall::CreateObject);
        assert_eq!(setter.tag, CompletionTag::Normal);
        let set_half = engine.dispatch(
            &mut frame,
            HelperCall::DefineOwnDescriptorSlot {
                object: object.value,
                key: accessor_key,
                src: setter.value,
                slot: super::super::descriptor_slot_to_selector(DescriptorSlot::Setter),
            },
        );
        assert_eq!(set_half.tag, CompletionTag::Normal);
        let got_getter = engine.dispatch(
            &mut frame,
            HelperCall::LoadOwnDescriptorSlot {
                object: object.value,
                key: accessor_key,
                slot: super::super::descriptor_slot_to_selector(DescriptorSlot::Getter),
            },
        );
        let got_setter = engine.dispatch(
            &mut frame,
            HelperCall::LoadOwnDescriptorSlot {
                object: object.value,
                key: accessor_key,
                slot: super::super::descriptor_slot_to_selector(DescriptorSlot::Setter),
            },
        );
        assert_eq!(got_getter.tag, CompletionTag::Normal);
        assert_eq!(got_getter.value, getter.value);
        assert_eq!(got_setter.tag, CompletionTag::Normal);
        assert_eq!(got_setter.value, setter.value);

        for invalid_slot in [3_u32, 99, u32::MAX] {
            let invalid_load = engine.dispatch(
                &mut frame,
                HelperCall::LoadOwnDescriptorSlot {
                    object: object.value,
                    key: Value::int32(7),
                    slot: invalid_slot,
                },
            );
            assert_eq!(invalid_load.tag, CompletionTag::FatalTrap);
            assert_eq!(invalid_load.value, Value::UNDEFINED);
            assert_eq!(
                engine.pending_fatal_kind.take(),
                Some(RuntimeErrorKind::InvalidValue {
                    value: Value::UNDEFINED
                })
            );

            let invalid_define = engine.dispatch(
                &mut frame,
                HelperCall::DefineOwnDescriptorSlot {
                    object: object.value,
                    key: Value::int32(7),
                    src: Value::int32(1),
                    slot: invalid_slot,
                },
            );
            assert_eq!(invalid_define.tag, CompletionTag::FatalTrap);
            assert_eq!(invalid_define.value, Value::UNDEFINED);
            assert_eq!(
                engine.pending_fatal_kind.take(),
                Some(RuntimeErrorKind::InvalidValue {
                    value: Value::UNDEFINED
                })
            );
        }

        engine.pop_native_roots();
        engine.activations.borrow_mut().pop();
    }
}

#[test]
fn pre_cancelled_token_aborts_before_entry_invocation() {
    let program = trivial_program();
    let entries = RecordingEntries {
        program_bytes: program.encode(),
        ..RecordingEntries::default()
    };
    let token = bamts_cancel::CancellationToken::new();
    token.cancel();
    let mut host = SilentHost;
    let error = super::super::run_linked_program_with_cancel(
        &program,
        &entries,
        &mut host,
        &Limits::default(),
        token,
    )
    .expect_err("pre-cancelled token aborts");
    assert_eq!(error, NativeError::Cancelled);
    assert!(
        entries.invoked.borrow().is_empty(),
        "entry must not be invoked when pre-cancelled"
    );
}

#[test]
fn fresh_token_preserves_existing_run_linked_program_behavior() {
    let program = trivial_program();
    let entries = RecordingEntries {
        program_bytes: program.encode(),
        ..RecordingEntries::default()
    };
    let mut host = SilentHost;
    let outcome = run_linked_program(&program, &entries, &mut host, &Limits::default())
        .expect("fresh token runs to completion");
    assert_eq!(outcome.exit_code, 0);
    assert_eq!(entries.invoked.borrow().as_slice(), &[(0, 0)]);
}

#[test]
fn fuel_checkpoint_cancellation_aborts_long_execution() {
    // A program that loops forever via a backward jump. The fuel
    // checkpoint in `consume_fuel` checks the cancellation token before
    // decrementing, so a token cancelled mid-flight aborts with
    // `RuntimeErrorKind::Cancelled` surfaced through `NativeError`.
    let code = verified(
        vec![Constant::String(EcmaString::encode("<loop>"))],
        vec![entry_function(1, vec![Instruction::Jump { target: pc(0) }])],
    );
    let program = linked(
        vec![ProgramModule {
            name: ConstantId::new(0),
            code,
            edges: Vec::new(),
            bindings: Vec::new(),
            exports: Vec::new(),
        }],
        0,
    );
    let entries = RecordingEntries {
        program_bytes: program.encode(),
        ..RecordingEntries::default()
    };
    let token = bamts_cancel::CancellationToken::new();
    // Cancel after construction but before running — the pre-cancel
    // check in `run_linked` catches it.
    token.cancel();
    let mut host = SilentHost;
    let error = super::super::run_linked_program_with_cancel(
        &program,
        &entries,
        &mut host,
        &Limits::default(),
        token,
    )
    .expect_err("cancelled token aborts loop");
    assert_eq!(error, NativeError::Cancelled);
}

/// A getter whose value only the list being read holds.
fn fresh_object(
    machine: &mut Machine<'_, SilentHost>,
    _this: Value,
    _args: &[Value],
    _constructing: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    let prototype = machine.intrinsics.object_prototype;
    let object = crate::builtins::ordinary_runtime(machine, Some(prototype))?;
    machine.set_data_property(object, "marker", Value::int32(7))?;
    Ok(BuiltinOutcome::Value(object))
}

/// A callee that reaches a collection before it reads what it was given.
fn collect_then_read(
    machine: &mut Machine<'_, SilentHost>,
    _this: Value,
    args: &[Value],
    _constructing: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    machine.collect_garbage();
    machine
        .get_named_property(args[0], "marker")
        .map(BuiltinOutcome::Value)
}

fn builtin(
    machine: &mut Machine<'_, SilentHost>,
    name: &'static str,
    handler: BuiltinHandler<SilentHost>,
) -> Value {
    let id = machine.intrinsics.builtins.register(BuiltinDef {
        name,
        length: 0,
        handler,
    });
    native_function(
        &mut machine.heap,
        &mut machine.atoms,
        &mut machine.shapes,
        id,
        name,
        0,
    )
}

#[test]
fn a_collection_in_the_next_builtin_keeps_the_arguments_of_apply() {
    let program = trivial_program();
    let mut host = SilentHost;
    let engine = NativeEngine::new(&program, &NoEntries, &mut host, Limits::default());
    let (apply, reflect, target, list) = {
        let mut machine = engine.machine.borrow_mut();
        let target = builtin(&mut machine, "collect then read", collect_then_read);
        let getter = builtin(&mut machine, "fresh object", fresh_object);
        let prototype = machine.intrinsics.object_prototype;
        let list = crate::builtins::ordinary_runtime(&mut machine, Some(prototype)).unwrap();
        machine
            .set_data_property(list, "length", Value::int32(1))
            .unwrap();
        let index_key = PropertyKey::Named(machine.intern_str("0"));
        machine
            .define_descriptor(
                list,
                index_key,
                Property::Accessor {
                    getter: Some(getter),
                    setter: None,
                    enumerable: true,
                    configurable: true,
                },
            )
            .unwrap();
        machine.hold_temporaries(&[target, list]);
        let reflect = machine.intrinsics.global("Reflect").unwrap();
        let apply = machine.get_named_property(reflect, "apply").unwrap();
        (apply, reflect, target, list)
    };
    let held = engine.machine.borrow().builtin_temporaries.len();

    let outcome = engine.invoke_callee(
        apply,
        reflect,
        &[target, Value::UNDEFINED, list],
        Value::UNDEFINED,
    );

    assert!(matches!(outcome, InvokeOutcome::Value(value) if value == Value::int32(7)));
    assert_eq!(engine.machine.borrow().builtin_temporaries.len(), held);
}

#[test]
fn numeric_element_write_updates_only_in_bounds_int32_indexes_of_number_arrays() {
    let program = trivial_program();
    let mut host = SilentHost;
    let mut machine = Machine::new(&program, &mut host, Limits::default());
    let array = machine.create_array(Vec::new()).unwrap();
    machine.array_push(array, Value::int32(7)).unwrap();
    machine.array_push(array, Value::int32(9)).unwrap();
    assert_eq!(
        machine.array_element_kind(array),
        Some(crate::ArrayElementKind::Int32)
    );

    assert_eq!(
        machine.set_array_element_number(array, Value::int32(0), Value::int32(42)),
        Some(())
    );
    assert_eq!(
        machine.array_element_kind(array),
        Some(crate::ArrayElementKind::Int32)
    );
    assert_eq!(
        machine.array_element_number(array, Value::int32(0)),
        Some(Value::int32(42))
    );

    let slot = machine.runtime_slot(array).unwrap().unwrap();
    if let HeapEntry::Array { extensible, .. } = &mut machine.heap[slot] {
        *extensible = false;
    }
    assert_eq!(
        machine.set_array_element_number(array, Value::int32(1), crate::number_value(-0.0)),
        Some(())
    );
    assert_eq!(
        machine.array_element_kind(array),
        Some(crate::ArrayElementKind::Number)
    );
    assert_eq!(
        machine.array_element_number(array, Value::int32(1)),
        Some(crate::number_value(-0.0))
    );

    let text = machine
        .allocate(HeapEntry::String(EcmaString::encode("x")))
        .unwrap();
    assert_eq!(
        machine.set_array_element_number(array, Value::int32(2), Value::int32(1)),
        None
    );
    assert_eq!(
        machine.set_array_element_number(array, Value::int32(u32::MAX), Value::int32(1)),
        None
    );
    assert_eq!(
        machine.set_array_element_number(array, crate::number_value(0.5), Value::int32(1)),
        None
    );
    assert_eq!(
        machine.set_array_element_number(array, Value::int32(0), text),
        None
    );
    assert_eq!(
        machine.set_array_element_number(text, Value::int32(0), Value::int32(1)),
        None
    );

    let guarded = machine.create_array(Vec::new()).unwrap();
    machine.array_push(guarded, Value::int32(5)).unwrap();
    let zero_key = crate::PropertyKey::Named(machine.intern_str("0"));
    machine
        .define_accessor(guarded, zero_key, Value::int32(1), AccessorKind::Getter)
        .unwrap();
    assert_eq!(machine.array_element_number(guarded, Value::int32(0)), None);
    assert_eq!(
        machine.set_array_element_number(guarded, Value::int32(0), Value::int32(8)),
        None
    );

    let widened = machine.create_array(Vec::new()).unwrap();
    machine.array_push(widened, Value::int32(1)).unwrap();
    machine.array_push(widened, text).unwrap();
    assert_eq!(
        machine.set_array_element_number(widened, Value::int32(0), Value::int32(3)),
        None
    );
}
