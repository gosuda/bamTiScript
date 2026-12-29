use super::*;

#[test]
fn a_rejected_first_dependency_survives_a_collection_at_every_safe_point() {
    let program = rejecting_dependency_graph();
    let mut host = SilentHost;
    let limits = Limits {
        collect_every_allocation: true,
        ..Limits::default()
    };
    let mut machine = Machine::new(&program, &mut host, limits);
    let error = machine
        .evaluate()
        .expect_err("the dependency rejection propagates");
    assert!(
        matches!(
            error.kind,
            RuntimeErrorKind::UncaughtThrow { value, .. } if value == Value::int32(9)
        ),
        "unexpected error: {:?}",
        error.kind
    );
    assert!(machine.test_global("root-ran").is_none());
}

#[test]
fn first_static_dependency_tla_rejection_skips_the_native_graph() {
    let program = rejecting_dependency_graph();

    let mut interpreter_host = SilentHost;
    let mut machine = Machine::new(&program, &mut interpreter_host, Limits::default());
    let error = machine
        .evaluate()
        .expect_err("interpreter propagates the first dependency rejection");
    assert!(
        matches!(
            error.kind,
            RuntimeErrorKind::UncaughtThrow {
                value,
                ..
            } if value == Value::int32(9)
        ),
        "unexpected error: {:?}",
        error.kind
    );
    assert!(
        machine.test_global("root-ran").is_none(),
        "the root body must not run after a dependency rejects"
    );

    let mut reference_host = SilentHost;
    let error = NativeEngine::new(&program, &NoEntries, &mut reference_host, Limits::default())
        .run()
        .expect_err("reference backend propagates the async dependency rejection");
    assert!(matches!(
        error.kind,
        RuntimeErrorKind::UncaughtThrow {
            value,
            ..
        } if value == Value::int32(9)
    ));

    let entries = ForeignEntries {
        program_bytes: program.encode(),
        invoked: Cell::new(false),
    };
    let mut linked_host = SilentHost;
    let mut engine = NativeEngine::build(
        &program,
        &entries,
        &mut linked_host,
        Limits::default(),
        Backend::Linked,
        bamts_cancel::CancellationToken::new(),
    );
    let error = engine
        .run_linked()
        .expect_err("linked backend propagates the async dependency rejection");
    assert!(matches!(
        error,
        NativeError::Runtime(RuntimeError {
            kind: RuntimeErrorKind::UncaughtThrow {
                value,
                ..
            },
            ..
        }) if value == Value::int32(9)
    ));
    assert!(
        !entries.invoked.get(),
        "the rejected async graph must not run a linked entry"
    );
    assert!(
        engine.machine.borrow().test_global("root-ran").is_none(),
        "the linked root body must not run after a dependency rejects"
    );
}

#[test]
fn dynamic_import_cycle_matches_the_reference_backend() {
    let execution = assert_program_parity(&dynamic_cycle_program()).unwrap();
    assert_eq!(execution.value, Value::TRUE);
    assert_eq!(execution.entry_registers[0], execution.entry_registers[1]);
}

#[test]
fn dynamic_import_throw_is_caught_at_the_requester_in_both_backends() {
    let root = program_module(
        "root",
        vec![Constant::String(EcmaString::encode("./target"))],
        vec![Function::new(
            None,
            0,
            0,
            2,
            FunctionFlags::default(),
            vec![
                Instruction::Import {
                    dst: reg(0),
                    specifier: cid(1),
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
        vec![Constant::Int32(9)],
        vec![entry_function(
            1,
            vec![
                Instruction::LoadConst {
                    dst: reg(0),
                    constant: cid(1),
                },
                Instruction::Throw { value: reg(0) },
            ],
        )],
        Vec::new(),
        Vec::new(),
        Vec::new(),
    );

    assert_eq!(
        assert_program_parity(&linked(vec![root, target], 0))
            .unwrap()
            .value,
        Value::int32(9)
    );
}

#[test]
fn linked_dynamic_import_invokes_the_target_once() {
    let program = dynamic_cycle_program();
    let entries = RecordingEntries {
        program_bytes: program.encode(),
        ..RecordingEntries::default()
    };
    let mut host = SilentHost;
    let engine = NativeEngine::build(
        &program,
        &entries,
        &mut host,
        Limits::default(),
        Backend::Linked,
        bamts_cancel::CancellationToken::new(),
    );
    engine.machine.borrow_mut().instantiate_modules().unwrap();
    assert!(matches!(
        engine
            .machine
            .borrow_mut()
            .begin_module_evaluation(ModuleId::new(0))
            .unwrap(),
        crate::ModuleEvaluation::Ready(_)
    ));

    let mut registers = [Value::UNINITIALIZED; 3];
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
    let mut frame = NativeFrame::new(&mut shadow, &mut registers).unwrap();
    let first = engine.dispatch(&mut frame, HelperCall::Import { specifier: 1 });
    let second = engine.dispatch(&mut frame, HelperCall::Import { specifier: 1 });

    assert_eq!(first.tag, CompletionTag::Normal);
    assert_eq!(second.tag, CompletionTag::Normal);
    assert_eq!(first.value, second.value);
    assert_eq!(entries.invoked.borrow().as_slice(), &[(1, 0)]);
    engine.pop_native_roots();
    engine.activations.borrow_mut().pop();
}

#[test]
fn native_functions_call_and_construct_with_engine_parity() {
    let module = verified(
        vec![
            Constant::String(EcmaString::encode("Object")),
            Constant::String(EcmaString::encode("prototype")),
            Constant::String(EcmaString::encode("toString")),
            Constant::String(EcmaString::encode("call")),
            Constant::String(EcmaString::encode("[object Object]")),
            Constant::Undefined,
        ],
        vec![entry_function(
            8,
            vec![
                Instruction::LoadGlobal {
                    dst: reg(0),
                    name: cid(0),
                },
                Instruction::CreateArray { dst: reg(1) },
                Instruction::Construct {
                    dst: reg(2),
                    callee: reg(0),
                    arguments: reg(1),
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
                    dst: reg(3),
                    constant: cid(2),
                },
                Instruction::GetProperty {
                    dst: reg(4),
                    object: reg(4),
                    key: reg(3),
                },
                Instruction::LoadConst {
                    dst: reg(3),
                    constant: cid(3),
                },
                Instruction::GetProperty {
                    dst: reg(5),
                    object: reg(4),
                    key: reg(3),
                },
                Instruction::CreateArray { dst: reg(6) },
                Instruction::ArrayPush {
                    array: reg(6),
                    value: reg(2),
                },
                Instruction::Call {
                    dst: reg(5),
                    callee: reg(5),
                    this_value: reg(4),
                    arguments: reg(6),
                },
                Instruction::LoadConst {
                    dst: reg(6),
                    constant: cid(4),
                },
                Instruction::Binary {
                    dst: reg(7),
                    op: BinaryOp::StrictEqual,
                    left: reg(5),
                    right: reg(6),
                },
                Instruction::Return { value: reg(7) },
            ],
        )],
    );
    assert_eq!(assert_parity(&module, || SilentHost), Value::TRUE);
}

#[test]
fn builtin_iterators_match_between_engines() {
    let module = verified(
        vec![Constant::Int32(8)],
        vec![entry_function(
            5,
            vec![
                Instruction::CreateArray { dst: reg(0) },
                Instruction::LoadConst {
                    dst: reg(1),
                    constant: cid(0),
                },
                Instruction::ArrayPush {
                    array: reg(0),
                    value: reg(1),
                },
                Instruction::GetIterator {
                    dst: reg(2),
                    src: reg(0),
                    kind: IteratorKind::Sync,
                },
                Instruction::IteratorNext {
                    done: reg(3),
                    value: reg(4),
                    iterator: reg(2),
                },
                Instruction::Return { value: reg(4) },
            ],
        )],
    );

    assert_eq!(assert_parity(&module, || SilentHost), Value::int32(8));
}

#[test]
fn bound_calls_match_between_engines() {
    let module = verified(
        vec![
            Constant::String(EcmaString::encode("bind")),
            Constant::String(EcmaString::encode("marker")),
            Constant::String(EcmaString::encode("0")),
            Constant::String(EcmaString::encode("1")),
            Constant::Int32(7),
            Constant::Int32(1),
            Constant::Int32(2),
        ],
        vec![
            entry_function(
                8,
                vec![
                    Instruction::CreateArray { dst: reg(0) },
                    Instruction::CreateClosure {
                        dst: reg(0),
                        function: FunctionId::new(1),
                        captures: reg(0),
                    },
                    Instruction::LoadConst {
                        dst: reg(1),
                        constant: cid(0),
                    },
                    Instruction::GetProperty {
                        dst: reg(2),
                        object: reg(0),
                        key: reg(1),
                    },
                    Instruction::CreateObject { dst: reg(3) },
                    Instruction::LoadConst {
                        dst: reg(4),
                        constant: cid(1),
                    },
                    Instruction::LoadConst {
                        dst: reg(6),
                        constant: cid(4),
                    },
                    Instruction::SetProperty {
                        object: reg(3),
                        key: reg(4),
                        value: reg(6),
                    },
                    Instruction::CreateArray { dst: reg(5) },
                    Instruction::ArrayPush {
                        array: reg(5),
                        value: reg(3),
                    },
                    Instruction::LoadConst {
                        dst: reg(6),
                        constant: cid(5),
                    },
                    Instruction::ArrayPush {
                        array: reg(5),
                        value: reg(6),
                    },
                    Instruction::Call {
                        dst: reg(7),
                        callee: reg(2),
                        this_value: reg(0),
                        arguments: reg(5),
                    },
                    Instruction::CreateArray { dst: reg(5) },
                    Instruction::LoadConst {
                        dst: reg(6),
                        constant: cid(6),
                    },
                    Instruction::ArrayPush {
                        array: reg(5),
                        value: reg(6),
                    },
                    Instruction::Call {
                        dst: reg(7),
                        callee: reg(7),
                        this_value: reg(3),
                        arguments: reg(5),
                    },
                    Instruction::Return { value: reg(7) },
                ],
            ),
            receiver_sum_function(),
        ],
    );

    assert_eq!(
        assert_parity(&module, || SilentHost),
        crate::number_value(10.0)
    );
}

#[test]
fn applied_calls_match_between_engines() {
    let module = verified(
        vec![
            Constant::String(EcmaString::encode("apply")),
            Constant::String(EcmaString::encode("marker")),
            Constant::String(EcmaString::encode("0")),
            Constant::String(EcmaString::encode("1")),
            Constant::Int32(7),
            Constant::Int32(1),
            Constant::Int32(2),
            Constant::String(EcmaString::encode("length")),
            Constant::Undefined,
        ],
        vec![
            entry_function(
                8,
                vec![
                    Instruction::CreateArray { dst: reg(0) },
                    Instruction::CreateClosure {
                        dst: reg(0),
                        function: FunctionId::new(1),
                        captures: reg(0),
                    },
                    Instruction::LoadConst {
                        dst: reg(1),
                        constant: cid(0),
                    },
                    Instruction::GetProperty {
                        dst: reg(2),
                        object: reg(0),
                        key: reg(1),
                    },
                    Instruction::CreateObject { dst: reg(3) },
                    Instruction::LoadConst {
                        dst: reg(4),
                        constant: cid(1),
                    },
                    Instruction::LoadConst {
                        dst: reg(6),
                        constant: cid(4),
                    },
                    Instruction::SetProperty {
                        object: reg(3),
                        key: reg(4),
                        value: reg(6),
                    },
                    Instruction::CreateArray { dst: reg(5) },
                    Instruction::LoadConst {
                        dst: reg(6),
                        constant: cid(5),
                    },
                    Instruction::ArrayPush {
                        array: reg(5),
                        value: reg(6),
                    },
                    Instruction::LoadConst {
                        dst: reg(6),
                        constant: cid(6),
                    },
                    Instruction::ArrayPush {
                        array: reg(5),
                        value: reg(6),
                    },
                    Instruction::CreateArray { dst: reg(6) },
                    Instruction::ArrayPush {
                        array: reg(6),
                        value: reg(3),
                    },
                    Instruction::ArrayPush {
                        array: reg(6),
                        value: reg(5),
                    },
                    Instruction::Call {
                        dst: reg(7),
                        callee: reg(2),
                        this_value: reg(0),
                        arguments: reg(6),
                    },
                    Instruction::CreateArray { dst: reg(0) },
                    Instruction::CreateClosure {
                        dst: reg(0),
                        function: FunctionId::new(2),
                        captures: reg(0),
                    },
                    Instruction::GetProperty {
                        dst: reg(2),
                        object: reg(0),
                        key: reg(1),
                    },
                    Instruction::CreateArray { dst: reg(6) },
                    Instruction::ArrayPush {
                        array: reg(6),
                        value: reg(3),
                    },
                    Instruction::LoadConst {
                        dst: reg(4),
                        constant: cid(8),
                    },
                    Instruction::ArrayPush {
                        array: reg(6),
                        value: reg(4),
                    },
                    Instruction::Call {
                        dst: reg(4),
                        callee: reg(2),
                        this_value: reg(0),
                        arguments: reg(6),
                    },
                    Instruction::Binary {
                        dst: reg(7),
                        op: BinaryOp::Add,
                        left: reg(7),
                        right: reg(4),
                    },
                    Instruction::Return { value: reg(7) },
                ],
            ),
            receiver_sum_function(),
            module_function(
                0,
                3,
                vec![
                    Instruction::LoadArguments { dst: reg(0) },
                    Instruction::LoadConst {
                        dst: reg(1),
                        constant: cid(7),
                    },
                    Instruction::GetProperty {
                        dst: reg(2),
                        object: reg(0),
                        key: reg(1),
                    },
                    Instruction::Return { value: reg(2) },
                ],
            ),
        ],
    );

    assert_eq!(
        assert_parity(&module, || SilentHost),
        crate::number_value(10.0)
    );
}

#[test]
fn bound_construction_matches_between_engines() {
    let module = verified(
        vec![
            Constant::String(EcmaString::encode("bind")),
            Constant::String(EcmaString::encode("prototype")),
            Constant::String(EcmaString::encode("sum")),
            Constant::String(EcmaString::encode("0")),
            Constant::String(EcmaString::encode("1")),
            Constant::Int32(4),
            Constant::Int32(5),
            Constant::Int32(9),
            Constant::Undefined,
        ],
        vec![
            entry_function(
                10,
                vec![
                    Instruction::CreateArray { dst: reg(0) },
                    Instruction::CreateClosure {
                        dst: reg(0),
                        function: FunctionId::new(1),
                        captures: reg(0),
                    },
                    Instruction::CreateObject { dst: reg(2) },
                    Instruction::LoadConst {
                        dst: reg(1),
                        constant: cid(1),
                    },
                    Instruction::SetProperty {
                        object: reg(0),
                        key: reg(1),
                        value: reg(2),
                    },
                    Instruction::LoadConst {
                        dst: reg(1),
                        constant: cid(0),
                    },
                    Instruction::GetProperty {
                        dst: reg(3),
                        object: reg(0),
                        key: reg(1),
                    },
                    Instruction::CreateObject { dst: reg(4) },
                    Instruction::CreateArray { dst: reg(5) },
                    Instruction::ArrayPush {
                        array: reg(5),
                        value: reg(4),
                    },
                    Instruction::LoadConst {
                        dst: reg(6),
                        constant: cid(5),
                    },
                    Instruction::ArrayPush {
                        array: reg(5),
                        value: reg(6),
                    },
                    Instruction::Call {
                        dst: reg(7),
                        callee: reg(3),
                        this_value: reg(0),
                        arguments: reg(5),
                    },
                    Instruction::CreateArray { dst: reg(5) },
                    Instruction::LoadConst {
                        dst: reg(6),
                        constant: cid(6),
                    },
                    Instruction::ArrayPush {
                        array: reg(5),
                        value: reg(6),
                    },
                    Instruction::Construct {
                        dst: reg(8),
                        callee: reg(7),
                        arguments: reg(5),
                    },
                    Instruction::LoadConst {
                        dst: reg(1),
                        constant: cid(2),
                    },
                    Instruction::GetProperty {
                        dst: reg(9),
                        object: reg(8),
                        key: reg(1),
                    },
                    Instruction::LoadConst {
                        dst: reg(6),
                        constant: cid(7),
                    },
                    Instruction::Binary {
                        dst: reg(9),
                        op: BinaryOp::StrictEqual,
                        left: reg(9),
                        right: reg(6),
                    },
                    Instruction::Binary {
                        dst: reg(6),
                        op: BinaryOp::InstanceOf,
                        left: reg(8),
                        right: reg(7),
                    },
                    Instruction::Binary {
                        dst: reg(9),
                        op: BinaryOp::BitAnd,
                        left: reg(9),
                        right: reg(6),
                    },
                    Instruction::Return { value: reg(9) },
                ],
            ),
            module_constructor(
                0,
                0,
                6,
                vec![
                    Instruction::LoadThis { dst: reg(0) },
                    Instruction::LoadArguments { dst: reg(1) },
                    Instruction::LoadConst {
                        dst: reg(2),
                        constant: cid(3),
                    },
                    Instruction::GetProperty {
                        dst: reg(3),
                        object: reg(1),
                        key: reg(2),
                    },
                    Instruction::LoadConst {
                        dst: reg(2),
                        constant: cid(4),
                    },
                    Instruction::GetProperty {
                        dst: reg(4),
                        object: reg(1),
                        key: reg(2),
                    },
                    Instruction::Binary {
                        dst: reg(3),
                        op: BinaryOp::Add,
                        left: reg(3),
                        right: reg(4),
                    },
                    Instruction::LoadConst {
                        dst: reg(2),
                        constant: cid(2),
                    },
                    Instruction::SetProperty {
                        object: reg(0),
                        key: reg(2),
                        value: reg(3),
                    },
                    Instruction::LoadConst {
                        dst: reg(5),
                        constant: cid(8),
                    },
                    Instruction::Return { value: reg(5) },
                ],
            ),
        ],
    );

    assert_eq!(assert_parity(&module, || SilentHost), Value::int32(1));
}

/// Tag 47 lowers to the explicit-newTarget helper with operands read in
/// the pinned wire order (`callee`, `new_target`, `arguments`).
#[test]
fn construct_with_new_target_lowers_with_pinned_operand_order() {
    let module = verified(Vec::new(), vec![entry_function(5, vec![Instruction::Halt])]);
    let program = one_module_program(&module);
    let mut host = SilentHost;
    let entries = NoEntries;
    let engine = NativeEngine::new(&program, &entries, &mut host, Limits::default());
    let mut registers = [
        Value::int32(11),
        Value::int32(22),
        Value::int32(33),
        Value::int32(44),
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
    let (call, dst) = engine.lower(
        Instruction::ConstructWithNewTarget {
            dst: reg(4),
            callee: reg(1),
            new_target: reg(2),
            arguments: reg(3),
        },
        &frame,
        0,
    );
    assert_eq!(
        call,
        HelperCall::ConstructWithNewTarget {
            callee: Value::int32(22),
            new_target: Value::int32(33),
            arguments: Value::int32(44),
        }
    );
    assert_eq!(dst, Some(4));
    engine.pop_native_roots();
    engine.activations.borrow_mut().pop();
}

/// An explicit `new.target` distinct from the callee reaches the
/// constructed activation in both engines: the constructor returns
/// `new.target` (an object), so the construct result IS the explicit
/// target.
#[test]
fn construct_with_new_target_delivers_explicit_target_to_both_engines() {
    let module = verified(
        Vec::new(),
        vec![
            entry_function(
                6,
                vec![
                    Instruction::CreateArray { dst: reg(0) },
                    Instruction::CreateClosure {
                        dst: reg(1),
                        function: FunctionId::new(1),
                        captures: reg(0),
                    },
                    Instruction::CreateClosure {
                        dst: reg(2),
                        function: FunctionId::new(2),
                        captures: reg(0),
                    },
                    Instruction::ConstructWithNewTarget {
                        dst: reg(3),
                        callee: reg(1),
                        new_target: reg(2),
                        arguments: reg(0),
                    },
                    Instruction::Binary {
                        dst: reg(4),
                        op: BinaryOp::StrictEqual,
                        left: reg(3),
                        right: reg(2),
                    },
                    Instruction::Return { value: reg(4) },
                ],
            ),
            // The constructed callee: return `new.target` (an object, so
            // it overrides the allocated instance verbatim).
            module_constructor(
                0,
                0,
                1,
                vec![
                    Instruction::LoadNewTarget { dst: reg(0) },
                    Instruction::Return { value: reg(0) },
                ],
            ),
            // The explicit `new.target`: any object identity suffices.
            module_constructor(0, 1, 1, vec![Instruction::Return { value: reg(0) }]),
        ],
    );
    assert_eq!(assert_parity(&module, || SilentHost), Value::TRUE);
}

/// Tag 47 over a bound callee keeps an explicit `new.target` distinct
/// from the wrapper: the constructor still observes the explicit target,
/// not the bound wrapper and not the flattened target.
#[test]
fn construct_with_new_target_preserves_explicit_target_through_bound_callee() {
    let module = verified(
        vec![
            Constant::String(EcmaString::encode("bind")),
            Constant::Undefined,
        ],
        vec![
            entry_function(
                8,
                vec![
                    Instruction::CreateArray { dst: reg(0) },
                    Instruction::CreateClosure {
                        dst: reg(1),
                        function: FunctionId::new(1),
                        captures: reg(0),
                    },
                    Instruction::CreateClosure {
                        dst: reg(2),
                        function: FunctionId::new(2),
                        captures: reg(0),
                    },
                    // Bind the callee with a fixed receiver.
                    Instruction::LoadConst {
                        dst: reg(3),
                        constant: cid(0),
                    },
                    Instruction::GetProperty {
                        dst: reg(3),
                        object: reg(1),
                        key: reg(3),
                    },
                    Instruction::CreateArray { dst: reg(4) },
                    Instruction::LoadConst {
                        dst: reg(5),
                        constant: cid(1),
                    },
                    Instruction::ArrayPush {
                        array: reg(4),
                        value: reg(5),
                    },
                    Instruction::Call {
                        dst: reg(5),
                        callee: reg(3),
                        this_value: reg(1),
                        arguments: reg(4),
                    },
                    // Construct the bound callee with an explicit
                    // `new.target` distinct from the wrapper.
                    Instruction::CreateArray { dst: reg(4) },
                    Instruction::ConstructWithNewTarget {
                        dst: reg(6),
                        callee: reg(5),
                        new_target: reg(2),
                        arguments: reg(4),
                    },
                    Instruction::Binary {
                        dst: reg(7),
                        op: BinaryOp::StrictEqual,
                        left: reg(6),
                        right: reg(2),
                    },
                    Instruction::Return { value: reg(7) },
                ],
            ),
            // The bound target: return `new.target` (an object).
            module_constructor(
                0,
                0,
                1,
                vec![
                    Instruction::LoadNewTarget { dst: reg(0) },
                    Instruction::Return { value: reg(0) },
                ],
            ),
            // The explicit `new.target`.
            module_constructor(0, 1, 1, vec![Instruction::Return { value: reg(0) }]),
        ],
    );
    assert_eq!(assert_parity(&module, || SilentHost), Value::TRUE);
}

#[test]
fn construct_with_new_target_forwards_intermediate_bound_wrapper_in_both_engines() {
    // B2 -> B1 -> Base newTarget matrix (interpreter/native parity):
    //   ConstructWithNT(B2, B2|B1|Base) -> Base
    //   ConstructWithNT(B2, Unrelated)  -> Unrelated
    //   Construct(B2)                   -> Base
    let module = verified(
        vec![
            Constant::String(EcmaString::encode("bind")),
            Constant::Undefined,
        ],
        vec![
            entry_function(
                14,
                vec![
                    Instruction::CreateArray { dst: reg(0) },
                    Instruction::CreateClosure {
                        dst: reg(1),
                        function: FunctionId::new(1),
                        captures: reg(0),
                    },
                    Instruction::CreateArray { dst: reg(0) },
                    Instruction::CreateClosure {
                        dst: reg(11),
                        function: FunctionId::new(2),
                        captures: reg(0),
                    },
                    Instruction::LoadConst {
                        dst: reg(2),
                        constant: cid(0),
                    },
                    Instruction::GetProperty {
                        dst: reg(2),
                        object: reg(1),
                        key: reg(2),
                    },
                    Instruction::CreateArray { dst: reg(3) },
                    Instruction::LoadConst {
                        dst: reg(4),
                        constant: cid(1),
                    },
                    Instruction::ArrayPush {
                        array: reg(3),
                        value: reg(4),
                    },
                    Instruction::Call {
                        dst: reg(5),
                        callee: reg(2),
                        this_value: reg(1),
                        arguments: reg(3),
                    },
                    // B2 = B1.bind(undefined)
                    Instruction::LoadConst {
                        dst: reg(2),
                        constant: cid(0),
                    },
                    Instruction::GetProperty {
                        dst: reg(2),
                        object: reg(5),
                        key: reg(2),
                    },
                    Instruction::CreateArray { dst: reg(3) },
                    Instruction::ArrayPush {
                        array: reg(3),
                        value: reg(4),
                    },
                    Instruction::Call {
                        dst: reg(6),
                        callee: reg(2),
                        this_value: reg(5),
                        arguments: reg(3),
                    },
                    // ConstructWithNT(B2, B2) -> Base
                    Instruction::CreateArray { dst: reg(3) },
                    Instruction::ConstructWithNewTarget {
                        dst: reg(7),
                        callee: reg(6),
                        new_target: reg(6),
                        arguments: reg(3),
                    },
                    Instruction::Binary {
                        dst: reg(8),
                        op: BinaryOp::StrictEqual,
                        left: reg(7),
                        right: reg(1),
                    },
                    // ConstructWithNT(B2, B1) -> Base
                    Instruction::CreateArray { dst: reg(3) },
                    Instruction::ConstructWithNewTarget {
                        dst: reg(7),
                        callee: reg(6),
                        new_target: reg(5),
                        arguments: reg(3),
                    },
                    Instruction::Binary {
                        dst: reg(9),
                        op: BinaryOp::StrictEqual,
                        left: reg(7),
                        right: reg(1),
                    },
                    Instruction::Binary {
                        dst: reg(8),
                        op: BinaryOp::BitAnd,
                        left: reg(8),
                        right: reg(9),
                    },
                    // ConstructWithNT(B2, Base) -> Base
                    Instruction::CreateArray { dst: reg(3) },
                    Instruction::ConstructWithNewTarget {
                        dst: reg(7),
                        callee: reg(6),
                        new_target: reg(1),
                        arguments: reg(3),
                    },
                    Instruction::Binary {
                        dst: reg(9),
                        op: BinaryOp::StrictEqual,
                        left: reg(7),
                        right: reg(1),
                    },
                    Instruction::Binary {
                        dst: reg(8),
                        op: BinaryOp::BitAnd,
                        left: reg(8),
                        right: reg(9),
                    },
                    // ConstructWithNT(B2, Unrelated) -> Unrelated
                    Instruction::CreateArray { dst: reg(3) },
                    Instruction::ConstructWithNewTarget {
                        dst: reg(7),
                        callee: reg(6),
                        new_target: reg(11),
                        arguments: reg(3),
                    },
                    Instruction::Binary {
                        dst: reg(9),
                        op: BinaryOp::StrictEqual,
                        left: reg(7),
                        right: reg(11),
                    },
                    Instruction::Binary {
                        dst: reg(8),
                        op: BinaryOp::BitAnd,
                        left: reg(8),
                        right: reg(9),
                    },
                    // ordinary Construct(B2) -> Base
                    Instruction::CreateArray { dst: reg(3) },
                    Instruction::Construct {
                        dst: reg(7),
                        callee: reg(6),
                        arguments: reg(3),
                    },
                    Instruction::Binary {
                        dst: reg(9),
                        op: BinaryOp::StrictEqual,
                        left: reg(7),
                        right: reg(1),
                    },
                    Instruction::Binary {
                        dst: reg(8),
                        op: BinaryOp::BitAnd,
                        left: reg(8),
                        right: reg(9),
                    },
                    Instruction::Return { value: reg(8) },
                ],
            ),
            module_constructor(
                0,
                0,
                1,
                vec![
                    Instruction::LoadNewTarget { dst: reg(0) },
                    Instruction::Return { value: reg(0) },
                ],
            ),
            module_constructor(
                0,
                0,
                1,
                vec![
                    Instruction::LoadNewTarget { dst: reg(0) },
                    Instruction::Return { value: reg(0) },
                ],
            ),
        ],
    );
    assert_eq!(assert_parity(&module, || SilentHost), Value::int32(1));
}

#[test]
fn object_constructor_distinct_new_target_ignores_arguments_in_both_engines() {
    // Reflect-style Construct(Object, [value], customNewTarget) ignores value
    // and allocates under customNewTarget.prototype in both engines.
    let module = verified(
        vec![
            Constant::String(EcmaString::encode("Object")),
            Constant::String(EcmaString::encode("prototype")),
            Constant::String(EcmaString::encode("marker")),
            Constant::Int32(42),
            Constant::Int32(7),
            Constant::String(EcmaString::encode("own")),
        ],
        vec![
            entry_function(
                12,
                vec![
                    Instruction::LoadGlobal {
                        dst: reg(0),
                        name: cid(0),
                    },
                    Instruction::CreateArray { dst: reg(1) },
                    Instruction::CreateClosure {
                        dst: reg(2),
                        function: FunctionId::new(1),
                        captures: reg(1),
                    },
                    // customNewTarget.prototype = { marker: 42 }
                    Instruction::CreateObject { dst: reg(3) },
                    Instruction::LoadConst {
                        dst: reg(4),
                        constant: cid(1),
                    },
                    Instruction::SetProperty {
                        object: reg(2),
                        key: reg(4),
                        value: reg(3),
                    },
                    Instruction::LoadConst {
                        dst: reg(4),
                        constant: cid(2),
                    },
                    Instruction::LoadConst {
                        dst: reg(5),
                        constant: cid(3),
                    },
                    Instruction::SetProperty {
                        object: reg(3),
                        key: reg(4),
                        value: reg(5),
                    },
                    // existing object argument with own: 7
                    Instruction::CreateObject { dst: reg(6) },
                    Instruction::LoadConst {
                        dst: reg(4),
                        constant: cid(5),
                    },
                    Instruction::LoadConst {
                        dst: reg(5),
                        constant: cid(4),
                    },
                    Instruction::SetProperty {
                        object: reg(6),
                        key: reg(4),
                        value: reg(5),
                    },
                    Instruction::CreateArray { dst: reg(1) },
                    Instruction::ArrayPush {
                        array: reg(1),
                        value: reg(6),
                    },
                    Instruction::ConstructWithNewTarget {
                        dst: reg(7),
                        callee: reg(0),
                        new_target: reg(2),
                        arguments: reg(1),
                    },
                    // result !== existing argument
                    Instruction::Binary {
                        dst: reg(8),
                        op: BinaryOp::StrictNotEqual,
                        left: reg(7),
                        right: reg(6),
                    },
                    // result.marker === 42 via custom prototype
                    Instruction::LoadConst {
                        dst: reg(4),
                        constant: cid(2),
                    },
                    Instruction::GetProperty {
                        dst: reg(9),
                        object: reg(7),
                        key: reg(4),
                    },
                    Instruction::LoadConst {
                        dst: reg(5),
                        constant: cid(3),
                    },
                    Instruction::Binary {
                        dst: reg(9),
                        op: BinaryOp::StrictEqual,
                        left: reg(9),
                        right: reg(5),
                    },
                    Instruction::Binary {
                        dst: reg(8),
                        op: BinaryOp::BitAnd,
                        left: reg(8),
                        right: reg(9),
                    },
                    // primitive argument path also ignores boxing
                    Instruction::CreateArray { dst: reg(1) },
                    Instruction::LoadConst {
                        dst: reg(5),
                        constant: cid(4),
                    },
                    Instruction::ArrayPush {
                        array: reg(1),
                        value: reg(5),
                    },
                    Instruction::ConstructWithNewTarget {
                        dst: reg(7),
                        callee: reg(0),
                        new_target: reg(2),
                        arguments: reg(1),
                    },
                    Instruction::LoadConst {
                        dst: reg(4),
                        constant: cid(2),
                    },
                    Instruction::GetProperty {
                        dst: reg(9),
                        object: reg(7),
                        key: reg(4),
                    },
                    Instruction::LoadConst {
                        dst: reg(5),
                        constant: cid(3),
                    },
                    Instruction::Binary {
                        dst: reg(9),
                        op: BinaryOp::StrictEqual,
                        left: reg(9),
                        right: reg(5),
                    },
                    Instruction::Binary {
                        dst: reg(8),
                        op: BinaryOp::BitAnd,
                        left: reg(8),
                        right: reg(9),
                    },
                    // legacy tag-12 / ordinary Object still returns the object arg
                    Instruction::CreateArray { dst: reg(1) },
                    Instruction::ArrayPush {
                        array: reg(1),
                        value: reg(6),
                    },
                    Instruction::Construct {
                        dst: reg(7),
                        callee: reg(0),
                        arguments: reg(1),
                    },
                    Instruction::Binary {
                        dst: reg(9),
                        op: BinaryOp::StrictEqual,
                        left: reg(7),
                        right: reg(6),
                    },
                    Instruction::Binary {
                        dst: reg(8),
                        op: BinaryOp::BitAnd,
                        left: reg(8),
                        right: reg(9),
                    },
                    Instruction::Return { value: reg(8) },
                ],
            ),
            // Placeholder explicit new_target body (never invoked).
            Function::new(
                None,
                0,
                1,
                1,
                FunctionFlags::default(),
                vec![Instruction::Return { value: reg(0) }],
                Vec::new(),
            ),
        ],
    );
    assert_eq!(assert_parity(&module, || SilentHost), Value::int32(1));
}

#[test]
fn linked_entry_preserves_pending_throw_origin() {
    let program = trivial_program();
    let mut host = SilentHost;
    let mut engine = NativeEngine::build(
        &program,
        &ThrowEntries,
        &mut host,
        Limits::default(),
        Backend::Linked,
        bamts_cancel::CancellationToken::new(),
    );
    engine.pending_throw.set(Some(PendingThrow {
        value: Value::UNDEFINED,
        origin: ThrowOrigin::ReferenceError {
            operation: "fixture",
        },
    }));
    let error = engine.run_linked().unwrap_err();
    assert!(matches!(
        error,
        NativeError::Runtime(RuntimeError {
            kind: RuntimeErrorKind::UncaughtThrow {
                origin: ThrowOrigin::ReferenceError {
                    operation: "fixture"
                },
                ..
            },
            ..
        })
    ));
}

#[test]
fn linked_nested_engine_throw_reports_callee_site_at_entry() {
    let module = verified(
        Vec::new(),
        vec![
            entry_function(1, vec![Instruction::Halt, Instruction::Halt]),
            entry_function(1, vec![Instruction::Halt, Instruction::Halt]),
        ],
    );
    let program = one_module_program(&module);
    let entries = FaultSiteEntries::throwing(0, 1);
    let mut host = SilentHost;
    let mut engine = NativeEngine::build(
        &program,
        &entries,
        &mut host,
        Limits::default(),
        Backend::Linked,
        bamts_cancel::CancellationToken::new(),
    );
    let (callee, arguments) = {
        let mut machine = engine.machine.borrow_mut();
        let function_prototype = machine.intrinsics.function_prototype;
        let callee = machine
            .allocate(HeapEntry::Function {
                module: ModuleId::new(0),
                function: FunctionId::new(1),
                captures: Vec::new(),
                context: None,
                properties: PropertyMap::default(),
                prototype: Some(function_prototype),
                extensible: true,
            })
            .expect("callee allocates");
        let array_prototype = machine.intrinsics.array_prototype;
        let arguments = machine
            .allocate(HeapEntry::Array {
                kind: ArrayElementKind::for_elements(&[]),
                elements: Vec::new(),
                properties: PropertyMap::default(),
                prototype: Some(array_prototype),
                extensible: true,
                length_writable: true,
            })
            .expect("arguments array allocates");
        (callee, arguments)
    };
    let mut registers = [Value::UNINITIALIZED; 1];
    engine.activations.borrow_mut().push(Activation {
        this_value: Value::UNDEFINED,
        new_target: Value::UNDEFINED,
        args: Vec::new(),
        arguments_object: None,
        pending_resume: None,
        target: test_target(),
    });
    engine.push_native_roots(&registers);
    let mut shadow = ShadowFrame::new(
        std::ptr::null_mut(),
        0,
        0,
        registers.as_mut_ptr(),
        registers.len() as u16,
    );
    let mut frame = NativeFrame::new(&mut shadow, &mut registers).unwrap();
    engine.pending_throw.set(Some(PendingThrow {
        value: Value::UNDEFINED,
        origin: ThrowOrigin::ReferenceError {
            operation: "nested linked fixture",
        },
    }));
    assert_eq!(
        engine
            .dispatch(
                &mut frame,
                HelperCall::Call {
                    callee,
                    this_value: Value::UNDEFINED,
                    arguments,
                },
            )
            .tag,
        CompletionTag::Throw
    );
    engine.pop_native_roots();
    engine.activations.borrow_mut().pop();

    let NativeError::Runtime(error) = engine.run_linked().unwrap_err() else {
        panic!("linked entry must propagate the nested engine throw");
    };
    assert_eq!(error.function, FunctionId::new(1));
    assert_eq!(error.pc, pc(1));
    assert!(matches!(
        error.kind,
        RuntimeErrorKind::UncaughtThrow {
            origin: ThrowOrigin::ReferenceError {
                operation: "nested linked fixture"
            },
            ..
        }
    ));
}

#[test]
fn linked_normal_entry_clears_fault_before_later_throw() {
    let module = verified(
        Vec::new(),
        vec![
            entry_function(1, vec![Instruction::Halt, Instruction::Halt]),
            entry_function(1, vec![Instruction::Halt, Instruction::Halt]),
        ],
    );
    let program = one_module_program(&module);
    let entries = FaultSiteEntries::throwing(0, 1);
    entries.entry_tag.set(CompletionTag::Normal);
    let mut host = SilentHost;
    let mut engine = NativeEngine::build(
        &program,
        &entries,
        &mut host,
        Limits::default(),
        Backend::Linked,
        bamts_cancel::CancellationToken::new(),
    );
    engine.pending_fault.set(Some((
        crate::RuntimeFunction {
            module: ModuleId::new(0),
            function: FunctionId::new(1),
        },
        1,
    )));

    engine
        .invoke_linked_entry(ModuleId::new(0))
        .expect("normal entry completes");
    assert!(engine.pending_fault.get().is_none());

    entries.entry_tag.set(CompletionTag::Throw);
    entries.entry_pc.set(1);
    engine.pending_throw.set(Some(PendingThrow {
        value: Value::UNDEFINED,
        origin: ThrowOrigin::ReferenceError {
            operation: "later entry fixture",
        },
    }));
    let NativeError::Runtime(error) = engine.invoke_linked_entry(ModuleId::new(0)).unwrap_err()
    else {
        panic!("later entry must throw");
    };
    assert_eq!(error.function, FunctionId::new(0));
    assert_eq!(error.pc, pc(1));
}

#[test]
fn stale_pending_throw_cannot_replace_a_new_bytecode_throw() {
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
    engine.pending_throw.set(Some(PendingThrow {
        value: Value::int32(1),
        origin: ThrowOrigin::ReferenceError { operation: "stale" },
    }));

    assert_eq!(
        engine.take_matching_throw(Value::int32(2)),
        (Value::int32(2), ThrowOrigin::Bytecode)
    );
    assert!(engine.pending_throw.get().is_none());
}

#[test]
fn linked_entry_sources_pending_runtime_fatal_kind() {
    let program = trivial_program();
    let mut host = SilentHost;
    let mut engine = NativeEngine::build(
        &program,
        &FatalEntries,
        &mut host,
        Limits::default(),
        Backend::Linked,
        bamts_cancel::CancellationToken::new(),
    );
    engine
        .pending_fatal_kind
        .set(Some(RuntimeErrorKind::InvalidValue { value: Value::NULL }));
    let error = engine.run_linked().unwrap_err();
    assert!(matches!(
        error,
        NativeError::Runtime(RuntimeError {
            kind: RuntimeErrorKind::InvalidValue { value },
            ..
        }) if value == Value::NULL
    ));
}

#[test]
fn nested_linked_unknown_tuple_remains_abi_error() {
    let module = verified(
        Vec::new(),
        vec![
            entry_function(1, vec![Instruction::Halt]),
            entry_function(1, vec![Instruction::Halt]),
        ],
    );
    let program = one_module_program(&module);
    let entries = FailingEntries::default();
    let mut host = SilentHost;
    let engine = NativeEngine::build(
        &program,
        &entries,
        &mut host,
        Limits::default(),
        Backend::Linked,
        bamts_cancel::CancellationToken::new(),
    );
    let outcome = engine.invoke_runtime(
        crate::RuntimeFunction {
            module: ModuleId::new(0),
            function: FunctionId::new(1),
        },
        &[],
        None,
        Value::UNDEFINED,
        Value::UNDEFINED,
        &[],
    );
    assert!(matches!(outcome, InvokeOutcome::Fatal));
    assert!(matches!(
        engine.pending_abi_error.take(),
        Some(AbiError::UnknownFunction {
            module_id: 0,
            function_id: 1
        })
    ));
}

#[test]
fn linked_abi_failure_leaves_module_retryable() {
    let program = trivial_program();
    let entries = FailingEntries::default();
    let mut host = SilentHost;
    let mut engine = NativeEngine::build(
        &program,
        &entries,
        &mut host,
        Limits::default(),
        Backend::Linked,
        bamts_cancel::CancellationToken::new(),
    );
    engine.machine.borrow_mut().instantiate_modules().unwrap();
    for _ in 0..2 {
        assert!(matches!(
            engine.evaluate_linked_module(ModuleId::new(0)),
            Err(NativeError::Abi(AbiError::UnknownFunction {
                module_id: 0,
                function_id: 0
            }))
        ));
    }
}

#[test]
fn linked_backend_routes_dynamic_targets_away_from_entry_table() {
    let root = one_module_program(&verified(
        Vec::new(),
        vec![entry_function(1, vec![Instruction::Halt])],
    ));
    let script = Arc::new(one_module_program(&verified(
        vec![Constant::Int32(42)],
        vec![entry_function(
            1,
            vec![
                Instruction::LoadConst {
                    dst: reg(0),
                    constant: cid(0),
                },
                Instruction::Return { value: reg(0) },
            ],
        )],
    )));
    let entries = RecordingEntries::default();
    let mut host = SilentHost;
    let engine = NativeEngine::build(
        &root,
        &entries,
        &mut host,
        Limits::default(),
        Backend::Linked,
        bamts_cancel::CancellationToken::new(),
    );
    engine.machine.borrow_mut().instantiate_modules().unwrap();
    let module = engine
        .machine
        .borrow_mut()
        .install_script_reserving(script, 0, 0)
        .unwrap();

    let outcome = engine.invoke_runtime(
        crate::RuntimeFunction {
            module,
            function: FunctionId::new(0),
        },
        &[],
        None,
        Value::UNDEFINED,
        Value::UNDEFINED,
        &[],
    );
    assert!(matches!(outcome, InvokeOutcome::Value(value) if value == Value::int32(42)));
    assert!(entries.invoked.borrow().is_empty());
}
fn generator_program(code: Vec<Instruction>, constants: Vec<Constant>) -> Program<Verified> {
    let generator = Function::new(
        None,
        0,
        0,
        3,
        FunctionFlags {
            is_async: false,
            is_generator: true,
            is_constructable: false,
            ..FunctionFlags::default()
        },
        code,
        Vec::new(),
    );
    one_module_program(&verified(
        constants,
        vec![entry_function(1, vec![Instruction::Halt]), generator],
    ))
}

fn yielding_generator_program() -> Program<Verified> {
    generator_program(
        vec![
            Instruction::LoadConst {
                dst: reg(0),
                constant: cid(0),
            },
            Instruction::Suspend {
                dst: reg(1),
                src: reg(0),
                resume: pc(2),
                mode: reg(2),
            },
            Instruction::LoadConst {
                dst: reg(0),
                constant: cid(1),
            },
            Instruction::Suspend {
                dst: reg(1),
                src: reg(0),
                resume: pc(4),
                mode: reg(2),
            },
            Instruction::Return { value: reg(1) },
        ],
        vec![Constant::Int32(4), Constant::Int32(5)],
    )
}

fn invoke_test_generator<H: Host>(engine: &NativeEngine<'_, '_, H>) -> Value {
    match engine.invoke_runtime(
        crate::RuntimeFunction {
            module: ModuleId::new(0),
            function: FunctionId::new(1),
        },
        &[],
        None,
        Value::UNDEFINED,
        Value::UNDEFINED,
        &[],
    ) {
        InvokeOutcome::Value(generator) => generator,
        _ => panic!("generator call must return its lazy generator object"),
    }
}

fn assert_iterator_result<H: Host>(
    engine: &NativeEngine<'_, '_, H>,
    outcome: InvokeOutcome,
    expected_value: Value,
    expected_done: bool,
) {
    let result = match outcome {
        InvokeOutcome::Value(result) => result,
        _ => panic!("generator next must return an iterator result"),
    };
    let mut machine = engine.machine.borrow_mut();
    let value = machine
        .get_named_property(result, "value")
        .expect("iterator result has value");
    let done = machine
        .get_named_property(result, "done")
        .expect("iterator result has done");
    assert_eq!(value, expected_value);
    assert_eq!(done, Value::boolean(expected_done));
}

#[test]
fn reference_generator_is_lazy_yields_resumes_and_completes_stickily() {
    let program = yielding_generator_program();
    let mut host = SilentHost;
    let entries = NoEntries;
    let engine = NativeEngine::new(&program, &entries, &mut host, Limits::default());
    let generator = invoke_test_generator(&engine);

    {
        let machine = engine.machine.borrow();
        let index = machine.runtime_slot(generator).unwrap().unwrap();
        assert!(matches!(
            &machine.heap[index],
            HeapEntry::Generator {
                state: GeneratorState::SuspendedStart(_),
                ..
            }
        ));
    }

    assert_iterator_result(
        &engine,
        engine.resume_generator(generator, GeneratorCompletion::Normal(Value::int32(999))),
        Value::int32(4),
        false,
    );
    {
        let machine = engine.machine.borrow();
        let index = machine.runtime_slot(generator).unwrap().unwrap();
        let HeapEntry::Generator {
            state: GeneratorState::Suspended(activation),
            ..
        } = &machine.heap[index]
        else {
            panic!("generator must retain its suspended activation");
        };
        assert_eq!(activation.resume_token, 2);
        assert_eq!(activation.registers[0], Value::int32(4));
    }

    assert_iterator_result(
        &engine,
        engine.resume_generator(generator, GeneratorCompletion::Normal(Value::int32(99))),
        Value::int32(5),
        false,
    );
    assert_iterator_result(
        &engine,
        engine.resume_generator(generator, GeneratorCompletion::Normal(Value::int32(7))),
        Value::int32(7),
        true,
    );
    assert_iterator_result(
        &engine,
        engine.resume_generator(generator, GeneratorCompletion::Normal(Value::int32(8))),
        Value::UNDEFINED,
        true,
    );
    let machine = engine.machine.borrow();
    assert_eq!(machine.live_registers, 0);
    assert_eq!(machine.native_depth, 0);
}

#[test]
fn reference_generator_throw_completes_and_preserves_value_and_origin() {
    let program = generator_program(
        vec![
            Instruction::LoadConst {
                dst: reg(0),
                constant: cid(0),
            },
            Instruction::Throw { value: reg(0) },
        ],
        vec![Constant::Int32(42)],
    );
    let mut host = SilentHost;
    let entries = NoEntries;
    let engine = NativeEngine::new(&program, &entries, &mut host, Limits::default());
    let generator = invoke_test_generator(&engine);
    assert!(matches!(
        engine.resume_generator(generator, GeneratorCompletion::Normal(Value::UNDEFINED)),
        InvokeOutcome::Threw(value, ThrowOrigin::Bytecode) if value == Value::int32(42)
    ));
    assert_iterator_result(
        &engine,
        engine.resume_generator(generator, GeneratorCompletion::Normal(Value::UNDEFINED)),
        Value::UNDEFINED,
        true,
    );
    let machine = engine.machine.borrow();
    assert_eq!(machine.live_registers, 0);
    assert_eq!(machine.native_depth, 0);
}

#[test]
fn suspended_reference_generator_registers_enforce_the_global_ceiling() {
    let program = yielding_generator_program();
    let mut host = SilentHost;
    let entries = NoEntries;
    let limits = Limits {
        max_total_registers: 3,
        ..Limits::default()
    };
    let engine = NativeEngine::new(&program, &entries, &mut host, limits);
    let first = invoke_test_generator(&engine);
    let second = invoke_test_generator(&engine);
    assert_iterator_result(
        &engine,
        engine.resume_generator(first, GeneratorCompletion::Normal(Value::UNDEFINED)),
        Value::int32(4),
        false,
    );
    assert!(matches!(
        engine.resume_generator(second, GeneratorCompletion::Normal(Value::UNDEFINED)),
        InvokeOutcome::Fatal
    ));
    assert!(matches!(
        engine.pending_fatal_kind.take(),
        Some(RuntimeErrorKind::RegisterLimitExceeded { limit: 3 })
    ));
}

#[derive(Clone, Copy)]
struct GeneratorEntryStep {
    token: u32,
    next_token: u32,
    tag: CompletionTag,
    value: Value,
}

struct GeneratorEntries {
    steps: Vec<GeneratorEntryStep>,
    call: Cell<usize>,
    handles: Cell<Option<*mut Value>>,
}

impl GeneratorEntries {
    fn yielding() -> Self {
        Self {
            steps: vec![
                GeneratorEntryStep {
                    token: 0,
                    next_token: 2,
                    tag: CompletionTag::Suspend,
                    value: Value::int32(4),
                },
                GeneratorEntryStep {
                    token: 2,
                    next_token: 4,
                    tag: CompletionTag::Suspend,
                    value: Value::int32(5),
                },
                GeneratorEntryStep {
                    token: 4,
                    next_token: 4,
                    tag: CompletionTag::Normal,
                    value: Value::int32(7),
                },
            ],
            call: Cell::new(0),
            handles: Cell::new(None),
        }
    }

    fn terminal(tag: CompletionTag, value: Value) -> Self {
        Self {
            steps: vec![GeneratorEntryStep {
                token: 0,
                next_token: 1,
                tag,
                value,
            }],
            call: Cell::new(0),
            handles: Cell::new(None),
        }
    }
}

impl NativeEntryTable for GeneratorEntries {
    fn program_bytes(&self) -> &[u8] {
        &[]
    }

    fn invoke(
        &self,
        module_id: u32,
        function_id: u32,
        frame: &mut ShadowFrame,
        out: &mut Completion,
    ) -> Result<CompletionTag, AbiError> {
        assert_eq!(module_id, 0);
        assert_eq!(function_id, 1);
        let call = self.call.get();
        let step = self.steps[call];
        self.call.set(call + 1);
        assert_eq!(frame.bytecode_pc, step.token);
        match self.handles.get() {
            Some(handles) => assert_eq!(
                handles, frame.handles,
                "linked resumes must reuse the saved register allocation"
            ),
            None => self.handles.set(Some(frame.handles)),
        }
        frame.bytecode_pc = step.next_token;
        *out = Completion::new(step.value);
        Ok(step.tag)
    }
}

#[test]
fn linked_generator_reuses_saved_registers_and_dispatches_resume_tokens() {
    let program = yielding_generator_program();
    let entries = GeneratorEntries::yielding();
    let mut host = SilentHost;
    let engine = NativeEngine::build(
        &program,
        &entries,
        &mut host,
        Limits::default(),
        Backend::Linked,
        bamts_cancel::CancellationToken::new(),
    );
    let generator = invoke_test_generator(&engine);
    assert_eq!(entries.call.get(), 0, "generator call is lazy");
    assert_iterator_result(
        &engine,
        engine.resume_generator(generator, GeneratorCompletion::Normal(Value::int32(999))),
        Value::int32(4),
        false,
    );
    assert_iterator_result(
        &engine,
        engine.resume_generator(generator, GeneratorCompletion::Normal(Value::int32(99))),
        Value::int32(5),
        false,
    );
    assert_iterator_result(
        &engine,
        engine.resume_generator(generator, GeneratorCompletion::Normal(Value::int32(7))),
        Value::int32(7),
        true,
    );
    assert_iterator_result(
        &engine,
        engine.resume_generator(generator, GeneratorCompletion::Normal(Value::UNDEFINED)),
        Value::UNDEFINED,
        true,
    );
    assert_eq!(entries.call.get(), 3);
    let machine = engine.machine.borrow();
    assert_eq!(machine.live_registers, 0);
    assert_eq!(machine.native_depth, 0);
}

#[test]
fn linked_resume_value_dispatch_consumes_the_sent_value_once() {
    let program = yielding_generator_program();
    let entries = NoEntries;
    let mut host = SilentHost;
    let engine = NativeEngine::build(
        &program,
        &entries,
        &mut host,
        Limits::default(),
        Backend::Linked,
        bamts_cancel::CancellationToken::new(),
    );
    let resumed_value = engine
        .machine
        .borrow_mut()
        .allocate(HeapEntry::String(EcmaString::encode("resume")))
        .unwrap();
    engine.activations.borrow_mut().push(Activation {
        this_value: Value::UNDEFINED,
        new_target: Value::UNDEFINED,
        args: Vec::new(),
        arguments_object: None,
        pending_resume: Some(GeneratorCompletion::Normal(resumed_value)),
        target: test_target(),
    });
    let mut registers = vec![Value::UNINITIALIZED, Value::UNINITIALIZED];
    engine.push_native_roots(&registers);
    engine.machine.borrow_mut().set_gc_watermarks_for_test(0, 0);
    let mut shadow = ShadowFrame::new(std::ptr::null_mut(), 2, 0, registers.as_mut_ptr(), 2);
    let mut frame = NativeFrame::new(&mut shadow, &mut registers).unwrap();
    let resumed = engine.dispatch(&mut frame, HelperCall::ResumeValue);
    assert_eq!(resumed, HelperResult::normal(resumed_value));
    assert!(
        engine
            .machine
            .borrow()
            .runtime_slot(resumed_value)
            .unwrap()
            .is_some()
    );
    let mode = engine.dispatch(&mut frame, HelperCall::ResumeMode);
    assert_eq!(mode, HelperResult::normal(Value::int32(0)));
    assert!(
        engine
            .activations
            .borrow()
            .last()
            .unwrap()
            .pending_resume
            .is_none()
    );
    assert_eq!(
        engine.dispatch(&mut frame, HelperCall::ResumeValue).tag,
        CompletionTag::FatalTrap
    );
    engine
        .activations
        .borrow_mut()
        .last_mut()
        .expect("active generator frame")
        .pending_resume = Some(GeneratorCompletion::Throw {
        value: Value::int32(42),
        origin: ThrowOrigin::Bytecode,
    });
    let thrown = engine.dispatch(&mut frame, HelperCall::ResumeValue);
    assert_eq!(thrown, HelperResult::throw(Value::int32(42)));
    assert_eq!(
        engine.pending_throw.get().map(|p| (p.value, p.origin)),
        Some((Value::int32(42), ThrowOrigin::Bytecode))
    );
    engine.pop_native_roots();
    engine.activations.borrow_mut().pop();
}

#[test]
fn linked_generator_throw_and_fatal_release_once_and_complete_stickily() {
    for (tag, expected_throw) in [
        (CompletionTag::Throw, true),
        (CompletionTag::FatalTrap, false),
    ] {
        let program = generator_program(vec![Instruction::Halt], Vec::new());
        let entries = GeneratorEntries::terminal(tag, Value::int32(42));
        let mut host = SilentHost;
        let engine = NativeEngine::build(
            &program,
            &entries,
            &mut host,
            Limits::default(),
            Backend::Linked,
            bamts_cancel::CancellationToken::new(),
        );
        let generator = invoke_test_generator(&engine);
        let outcome =
            engine.resume_generator(generator, GeneratorCompletion::Normal(Value::UNDEFINED));
        if expected_throw {
            assert!(matches!(
                outcome,
                InvokeOutcome::Threw(value, ThrowOrigin::Bytecode)
                    if value == Value::int32(42)
            ));
        } else {
            assert!(matches!(outcome, InvokeOutcome::Fatal));
        }
        assert_iterator_result(
            &engine,
            engine.resume_generator(generator, GeneratorCompletion::Normal(Value::UNDEFINED)),
            Value::UNDEFINED,
            true,
        );
        let machine = engine.machine.borrow();
        assert_eq!(machine.live_registers, 0);
        assert_eq!(machine.native_depth, 0);
    }
}

#[test]
fn linked_array_extend_drives_generator_through_linked_entries() {
    let program = yielding_generator_program();
    let entries = GeneratorEntries::yielding();
    let mut host = SilentHost;
    let engine = NativeEngine::build(
        &program,
        &entries,
        &mut host,
        Limits::default(),
        Backend::Linked,
        bamts_cancel::CancellationToken::new(),
    );
    let generator = invoke_test_generator(&engine);
    let array = {
        let prototype = engine.machine.borrow().intrinsics.array_prototype;
        engine
            .machine
            .borrow_mut()
            .allocate(HeapEntry::Array {
                kind: ArrayElementKind::for_elements(&[]),
                elements: Vec::new(),
                properties: PropertyMap::default(),
                prototype: Some(prototype),
                extensible: true,
                length_writable: true,
            })
            .unwrap()
    };
    assert!(matches!(
        engine.array_extend_active(array, generator),
        InvokeOutcome::Value(value) if value == Value::UNDEFINED
    ));
    assert_eq!(
        engine.machine.borrow().arguments_from_array(array).unwrap(),
        vec![Value::int32(4), Value::int32(5)]
    );
    assert_eq!(entries.call.get(), 3);
}
#[test]
fn create_cell_helper_seeds_tdz_and_preserves_reference_error_origin() {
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
    let created = engine.dispatch(&mut frame, HelperCall::CreateCell);
    assert_eq!(created.tag, CompletionTag::Normal);
    let read = engine.dispatch(
        &mut frame,
        HelperCall::GetProperty {
            object: created.value,
            key: Value::int32(0),
            site: u32::MAX,
        },
    );
    assert_eq!(read.tag, CompletionTag::Throw);
    assert!(matches!(
        engine.pending_throw.get(),
        Some(PendingThrow {
            origin: ThrowOrigin::ReferenceError { .. },
            ..
        })
    ));
    engine.pop_native_roots();
    engine.activations.borrow_mut().pop();
}

#[test]
fn native_root_snapshot_retains_activation_values_through_collection() {
    let program = trivial_program();
    let entries = NoEntries;
    let mut host = SilentHost;
    let engine = NativeEngine::build(
        &program,
        &entries,
        &mut host,
        Limits::default(),
        Backend::Linked,
        bamts_cancel::CancellationToken::new(),
    );
    let values = {
        let mut machine = engine.machine.borrow_mut();
        [
            "register",
            "this",
            "new.target",
            "argument",
            "arguments",
            "resume",
            "throw",
        ]
        .map(|text| {
            machine
                .allocate(HeapEntry::String(EcmaString::encode(text)))
                .unwrap()
        })
    };
    engine.activations.borrow_mut().push(Activation {
        this_value: values[1],
        new_target: values[2],
        args: vec![values[3]],
        arguments_object: Some(values[4]),
        pending_resume: Some(GeneratorCompletion::Normal(values[5])),
        target: test_target(),
    });
    engine.pending_throw.set(Some(PendingThrow {
        value: values[6],
        origin: ThrowOrigin::Bytecode,
    }));
    let mut registers = [values[0]];
    engine.push_native_roots(&registers);
    let mut shadow = ShadowFrame::new(
        std::ptr::null_mut(),
        0,
        0,
        registers.as_mut_ptr(),
        registers.len() as u16,
    );
    let frame = NativeFrame::new(&mut shadow, &mut registers).unwrap();
    engine.machine.borrow_mut().set_gc_watermarks_for_test(0, 0);
    engine.prepare_native_helper(&frame);

    for value in values {
        assert!(
            engine
                .machine
                .borrow()
                .runtime_slot(value)
                .unwrap()
                .is_some()
        );
    }
    engine.pop_native_roots();
    engine.activations.borrow_mut().pop();
    assert!(engine.machine.borrow().native_roots.is_empty());
}
