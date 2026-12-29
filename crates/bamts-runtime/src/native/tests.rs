use std::cell::{Cell, RefCell};
use std::sync::Arc;

use bamts_bytecode::{
    AccessorKind, BinaryOp, Binding, BindingId, BindingKind, Constant, ConstantId, DescriptorSlot,
    DisposeHint, Edge, EdgeId, EdgeKind, EdgeTarget, ExceptionHandler, Export, ExportSource,
    Function, FunctionFlags, FunctionId, Instruction, IteratorKind, Module, ModuleId, Pc, Program,
    ProgramModule, Register, Verified,
};
use bamts_native::{
    AbiError, Completion, CompletionTag, HELPER_COUNT, HelperCall, HelperResult, NativeEntryTable,
    NativeFrame, NativeHelper, NativeOps, ShadowFrame, Value,
};

use crate::intrinsics::{BuiltinDef, BuiltinHandler, BuiltinOutcome, native_function};
use crate::vm::generator_async::GeneratorCompletion;
use crate::{
    ArrayElementKind, EvalFailure, GeneratorState, HeapEntry, Host, Limits, Machine, Property,
    PropertyKey, PropertyMap, RuntimeError, RuntimeErrorKind, ThrowOrigin,
};

use super::EcmaString;
use super::{
    Activation, Backend, InvokeOutcome, NativeEngine, NativeError, PendingThrow, run_linked_program,
};

fn reg(raw: u32) -> Register {
    Register::new(raw)
}

fn pc(raw: u32) -> Pc {
    Pc::new(raw)
}

fn cid(raw: u32) -> bamts_bytecode::ConstantId {
    bamts_bytecode::ConstantId::new(raw)
}

fn test_target() -> crate::RuntimeFunction {
    crate::RuntimeFunction {
        module: ModuleId::new(0),
        function: FunctionId::new(0),
    }
}

fn entry_function(register_count: u32, code: Vec<Instruction>) -> Function {
    Function::new(
        None,
        0,
        0,
        register_count,
        FunctionFlags::default(),
        code,
        Vec::new(),
    )
}

fn receiver_sum_function() -> Function {
    module_function(
        0,
        5,
        vec![
            Instruction::LoadThis { dst: reg(0) },
            Instruction::LoadConst {
                dst: reg(1),
                constant: cid(1),
            },
            Instruction::GetProperty {
                dst: reg(2),
                object: reg(0),
                key: reg(1),
            },
            Instruction::LoadArguments { dst: reg(3) },
            Instruction::LoadConst {
                dst: reg(1),
                constant: cid(2),
            },
            Instruction::GetProperty {
                dst: reg(4),
                object: reg(3),
                key: reg(1),
            },
            Instruction::Binary {
                dst: reg(2),
                op: BinaryOp::Add,
                left: reg(2),
                right: reg(4),
            },
            Instruction::LoadConst {
                dst: reg(1),
                constant: cid(3),
            },
            Instruction::GetProperty {
                dst: reg(4),
                object: reg(3),
                key: reg(1),
            },
            Instruction::Binary {
                dst: reg(2),
                op: BinaryOp::Add,
                left: reg(2),
                right: reg(4),
            },
            Instruction::Return { value: reg(2) },
        ],
    )
}

fn verified(constants: Vec<Constant>, functions: Vec<Function>) -> Module<Verified> {
    Module::new(constants, functions, FunctionId::new(0))
        .verify()
        .expect("module verifies")
}

fn module_function(captures: u32, registers: u32, code: Vec<Instruction>) -> Function {
    Function::new(
        None,
        captures,
        0,
        registers,
        FunctionFlags::default(),
        code,
        Vec::new(),
    )
}

fn module_constructor(
    captures: u32,
    parameters: u32,
    registers: u32,
    code: Vec<Instruction>,
) -> Function {
    Function::new(
        None,
        captures,
        parameters,
        registers,
        FunctionFlags {
            is_constructable: true,
            ..FunctionFlags::default()
        },
        code,
        Vec::new(),
    )
}

fn program_module(
    name: &str,
    mut constants: Vec<Constant>,
    functions: Vec<Function>,
    edges: Vec<Edge>,
    bindings: Vec<Binding>,
    exports: Vec<Export>,
) -> ProgramModule<Verified> {
    constants.insert(0, Constant::String(EcmaString::encode(name)));
    ProgramModule {
        name: cid(0),
        code: Module::new(constants, functions, FunctionId::new(0))
            .verify()
            .expect("module fixture verifies"),
        edges,
        bindings,
        exports,
    }
}

fn linked(modules: Vec<ProgramModule<Verified>>, entry: u32) -> Program<Verified> {
    Program::link(modules, ModuleId::new(entry)).expect("module fixture links")
}

fn dynamic_cycle_program() -> Program<Verified> {
    let root = program_module(
        "root",
        vec![Constant::String(EcmaString::encode("./target"))],
        vec![entry_function(
            3,
            vec![
                Instruction::Import {
                    dst: reg(0),
                    specifier: cid(1),
                },
                Instruction::Import {
                    dst: reg(1),
                    specifier: cid(1),
                },
                Instruction::Binary {
                    dst: reg(2),
                    op: BinaryOp::StrictEqual,
                    left: reg(0),
                    right: reg(1),
                },
                Instruction::Return { value: reg(2) },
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
        vec![Constant::String(EcmaString::encode("./root"))],
        vec![entry_function(1, vec![Instruction::Halt])],
        vec![Edge {
            specifier: cid(1),
            target: EdgeTarget::Local(ModuleId::new(0)),
            kind: EdgeKind::Static,
        }],
        Vec::new(),
        Vec::new(),
    );
    linked(vec![root, target], 0)
}

fn assert_program_parity(program: &Program<Verified>) -> Result<crate::Execution, RuntimeError> {
    let limits = Limits::default();
    let mut interpreter_host = SilentHost;
    let mut interpreter = Machine::new(program, &mut interpreter_host, limits.clone());
    let interpreter = run_interpreter_to_quiescence(&mut interpreter)?;
    let mut native_host = SilentHost;
    let entries = NoEntries;
    let native = NativeEngine::new(program, &entries, &mut native_host, limits);
    let native = run_reference_to_quiescence(&native)?;
    assert_eq!(interpreter, native);
    Ok(native)
}

fn run_interpreter_to_quiescence<H: Host>(
    machine: &mut Machine<'_, H>,
) -> Result<crate::Execution, RuntimeError> {
    let execution = machine.evaluate()?;
    machine.run_to_quiescence()?;
    Ok(execution)
}

fn run_reference_to_quiescence<H: Host>(
    engine: &NativeEngine<'_, '_, H>,
) -> Result<crate::Execution, RuntimeError> {
    engine.machine.borrow_mut().instantiate_modules()?;
    let entry = engine.program.entry();
    let execution = if engine.machine.borrow().module_graph_suspends(entry) {
        engine
            .machine
            .borrow_mut()
            .evaluate_instantiated_module(entry)?
    } else {
        engine.evaluate_reference_module(entry)?.ok_or_else(|| {
            let function = engine.module(entry).entry().get() as usize;
            engine.error_at(
                entry,
                RuntimeErrorKind::InvalidVerifiedProgram {
                    module: entry,
                    instruction: Instruction::Halt,
                },
                function,
                0,
            )
        })?
    };
    engine.machine.borrow_mut().run_to_quiescence()?;
    Ok(execution)
}

#[test]
fn suppress_error_matches_interpreter_and_native_engine() {
    let program = linked(
        vec![program_module(
            "root",
            vec![
                Constant::Int32(11),
                Constant::Int32(22),
                Constant::String(EcmaString::encode("error")),
                Constant::String(EcmaString::encode("suppressed")),
            ],
            vec![entry_function(
                7,
                vec![
                    Instruction::LoadConst {
                        dst: reg(0),
                        constant: cid(1),
                    },
                    Instruction::LoadConst {
                        dst: reg(1),
                        constant: cid(2),
                    },
                    Instruction::SuppressError {
                        dst: reg(2),
                        error: reg(0),
                        suppressed: reg(1),
                    },
                    Instruction::LoadConst {
                        dst: reg(3),
                        constant: cid(3),
                    },
                    Instruction::GetProperty {
                        dst: reg(4),
                        object: reg(2),
                        key: reg(3),
                    },
                    Instruction::LoadConst {
                        dst: reg(5),
                        constant: cid(4),
                    },
                    Instruction::GetProperty {
                        dst: reg(6),
                        object: reg(2),
                        key: reg(5),
                    },
                    Instruction::Binary {
                        dst: reg(6),
                        op: BinaryOp::Add,
                        left: reg(4),
                        right: reg(6),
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

    assert_eq!(
        assert_program_parity(&program)
            .expect("suppression chain construction succeeds")
            .value,
        Value::int32(33),
    );
}

#[test]
fn dispose_capture_matches_interpreter_and_native_engine() {
    let resource = |hint, property| {
        linked(
            vec![program_module(
                "root",
                vec![
                    Constant::String(EcmaString::encode("Symbol")),
                    Constant::String(EcmaString::encode(property)),
                    Constant::String(EcmaString::encode("Array")),
                ],
                vec![entry_function(
                    7,
                    vec![
                        Instruction::LoadGlobal {
                            dst: reg(0),
                            name: cid(1),
                        },
                        Instruction::LoadConst {
                            dst: reg(1),
                            constant: cid(2),
                        },
                        Instruction::GetProperty {
                            dst: reg(2),
                            object: reg(0),
                            key: reg(1),
                        },
                        Instruction::CreateObject { dst: reg(3) },
                        Instruction::LoadGlobal {
                            dst: reg(4),
                            name: cid(3),
                        },
                        Instruction::SetProperty {
                            object: reg(3),
                            key: reg(2),
                            value: reg(4),
                        },
                        Instruction::DisposeCapture {
                            method: reg(5),
                            kind: reg(6),
                            src: reg(3),
                            hint,
                        },
                        Instruction::Return { value: reg(6) },
                    ],
                )],
                Vec::new(),
                Vec::new(),
                Vec::new(),
            )],
            0,
        )
    };
    let nullish = |hint| {
        linked(
            vec![program_module(
                "root",
                vec![Constant::Null],
                vec![entry_function(
                    3,
                    vec![
                        Instruction::LoadConst {
                            dst: reg(0),
                            constant: cid(1),
                        },
                        Instruction::DisposeCapture {
                            method: reg(1),
                            kind: reg(2),
                            src: reg(0),
                            hint,
                        },
                        Instruction::Return { value: reg(2) },
                    ],
                )],
                Vec::new(),
                Vec::new(),
                Vec::new(),
            )],
            0,
        )
    };
    let invalid = linked(
        vec![program_module(
            "root",
            vec![],
            vec![entry_function(
                3,
                vec![
                    Instruction::CreateObject { dst: reg(0) },
                    Instruction::DisposeCapture {
                        method: reg(1),
                        kind: reg(2),
                        src: reg(0),
                        hint: DisposeHint::Sync,
                    },
                    Instruction::Return { value: reg(2) },
                ],
            )],
            Vec::new(),
            Vec::new(),
            Vec::new(),
        )],
        0,
    );
    assert_eq!(
        assert_program_parity(&resource(DisposeHint::Sync, "dispose"))
            .expect("sync disposer capture succeeds")
            .value,
        Value::int32(1),
    );
    assert_eq!(
        assert_program_parity(&resource(DisposeHint::Async, "asyncDispose"))
            .expect("async disposer capture succeeds")
            .value,
        Value::int32(1),
    );
    for hint in [DisposeHint::Sync, DisposeHint::Async] {
        assert_eq!(
            assert_program_parity(&nullish(hint))
                .expect("nullish capture succeeds")
                .value,
            Value::int32(0),
        );
    }
    assert!(matches!(
        assert_program_parity(&invalid),
        Err(RuntimeError {
            kind: RuntimeErrorKind::UncaughtThrow {
                origin: ThrowOrigin::TypeError { .. },
                ..
            },
            ..
        })
    ));
}

/// A dummy entry table for the reference backend, which never invokes it.
struct NoEntries;

impl NativeEntryTable for NoEntries {
    fn program_bytes(&self) -> &[u8] {
        &[]
    }

    fn invoke(
        &self,
        module_id: u32,
        function_id: u32,
        _frame: &mut ShadowFrame,
        _out: &mut Completion,
    ) -> Result<CompletionTag, AbiError> {
        Err(AbiError::UnknownFunction {
            module_id,
            function_id,
        })
    }
}

#[test]
fn microtask_checkpoint_matches_interpreter_and_native_engine() {
    let program = linked(
        vec![program_module(
            "root",
            vec![
                Constant::String(EcmaString::encode("queueMicrotask")),
                Constant::String(EcmaString::encode("observed")),
                Constant::Int32(7),
                Constant::Undefined,
            ],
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
                        Instruction::LoadGlobal {
                            dst: reg(2),
                            name: cid(1),
                        },
                        Instruction::CreateArray { dst: reg(3) },
                        Instruction::ArrayPush {
                            array: reg(3),
                            value: reg(1),
                        },
                        Instruction::LoadConst {
                            dst: reg(4),
                            constant: cid(4),
                        },
                        Instruction::Call {
                            dst: reg(5),
                            callee: reg(2),
                            this_value: reg(4),
                            arguments: reg(3),
                        },
                        Instruction::Return { value: reg(4) },
                    ],
                ),
                module_function(
                    0,
                    1,
                    vec![
                        Instruction::LoadConst {
                            dst: reg(0),
                            constant: cid(3),
                        },
                        Instruction::StoreGlobal {
                            name: cid(2),
                            value: reg(0),
                        },
                        Instruction::Return { value: reg(0) },
                    ],
                ),
            ],
            Vec::new(),
            Vec::new(),
            Vec::new(),
        )],
        0,
    );

    let mut interpreter_host = SilentHost;
    let mut interpreter = Machine::new(&program, &mut interpreter_host, Limits::default());
    interpreter.evaluate().unwrap();
    assert!(interpreter.test_global("observed").is_none());
    let interpreter_drain = interpreter.drain_microtasks().unwrap();
    let interpreter_value = interpreter.test_global("observed");

    let mut native_host = SilentHost;
    let engine = NativeEngine::new(&program, &NoEntries, &mut native_host, Limits::default());
    engine.machine.borrow_mut().instantiate_modules().unwrap();
    engine
        .evaluate_reference_module(program.entry())
        .unwrap()
        .expect("native entry completes");
    assert!(engine.machine.borrow().test_global("observed").is_none());
    let native_drain = engine.machine.borrow_mut().drain_microtasks().unwrap();
    let native_value = engine.machine.borrow().test_global("observed");

    assert_eq!(interpreter_drain, native_drain);
    assert_eq!(interpreter_value, Some(Value::int32(7)));
    assert_eq!(native_value, interpreter_value);
}

#[derive(Default)]
struct RecordingHost {
    stdout: Vec<u8>,
}

impl Host for RecordingHost {
    fn write_stdout(&mut self, bytes: &[u8]) {
        self.stdout.extend_from_slice(bytes);
    }
}

fn first_window(haystack: &[u8], needle: &[u8]) -> Option<usize> {
    haystack.windows(needle.len()).position(|w| w == needle)
}

fn automatic_loop_program(callback: Function) -> Program<Verified> {
    linked(
        vec![program_module(
            "root",
            vec![
                Constant::String(EcmaString::encode("console")),
                Constant::String(EcmaString::encode("log")),
                Constant::String(EcmaString::encode("sync")),
                Constant::String(EcmaString::encode("async")),
                Constant::String(EcmaString::encode("queueMicrotask")),
                Constant::Int32(42),
                Constant::Undefined,
            ],
            vec![
                entry_function(
                    7,
                    vec![
                        Instruction::LoadGlobal {
                            dst: reg(0),
                            name: cid(1),
                        },
                        Instruction::LoadConst {
                            dst: reg(2),
                            constant: cid(3),
                        },
                        Instruction::LoadConst {
                            dst: reg(1),
                            constant: cid(2),
                        },
                        Instruction::GetProperty {
                            dst: reg(1),
                            object: reg(0),
                            key: reg(1),
                        },
                        Instruction::CreateArray { dst: reg(3) },
                        Instruction::ArrayPush {
                            array: reg(3),
                            value: reg(2),
                        },
                        Instruction::LoadConst {
                            dst: reg(4),
                            constant: cid(7),
                        },
                        Instruction::Call {
                            dst: reg(5),
                            callee: reg(1),
                            this_value: reg(4),
                            arguments: reg(3),
                        },
                        Instruction::CreateArray { dst: reg(3) },
                        Instruction::CreateClosure {
                            dst: reg(1),
                            function: FunctionId::new(1),
                            captures: reg(3),
                        },
                        Instruction::LoadGlobal {
                            dst: reg(6),
                            name: cid(5),
                        },
                        Instruction::CreateArray { dst: reg(3) },
                        Instruction::ArrayPush {
                            array: reg(3),
                            value: reg(1),
                        },
                        Instruction::LoadConst {
                            dst: reg(4),
                            constant: cid(7),
                        },
                        Instruction::Call {
                            dst: reg(5),
                            callee: reg(6),
                            this_value: reg(4),
                            arguments: reg(3),
                        },
                        Instruction::LoadConst {
                            dst: reg(0),
                            constant: cid(6),
                        },
                        Instruction::Return { value: reg(0) },
                    ],
                ),
                callback,
            ],
            Vec::new(),
            Vec::new(),
            Vec::new(),
        )],
        0,
    )
}

fn queue_callback_microtask<H: Host>(engine: &mut NativeEngine<'_, '_, H>, function: FunctionId) {
    let mut machine = engine.machine.borrow_mut();
    let prototype = machine.intrinsics.function_prototype;
    let callback = machine
        .allocate(HeapEntry::Function {
            module: ModuleId::new(0),
            function,
            captures: Vec::new(),
            context: None,
            properties: PropertyMap::default(),
            prototype: Some(prototype),
            extensible: true,
        })
        .expect("microtask callback allocates");
    let queue = machine
        .intrinsics
        .global("queueMicrotask")
        .expect("queueMicrotask is installed");
    machine
        .call_value(queue, Value::UNDEFINED, &[callback])
        .expect("microtask enqueues");
}

#[test]
fn automatic_loop_drains_microtasks_and_preserves_synchronous_result() {
    let program = automatic_loop_program(module_function(
        0,
        4,
        vec![
            Instruction::LoadGlobal {
                dst: reg(0),
                name: cid(1),
            },
            Instruction::LoadConst {
                dst: reg(2),
                constant: cid(4),
            },
            Instruction::LoadConst {
                dst: reg(1),
                constant: cid(2),
            },
            Instruction::GetProperty {
                dst: reg(1),
                object: reg(0),
                key: reg(1),
            },
            Instruction::CreateArray { dst: reg(3) },
            Instruction::ArrayPush {
                array: reg(3),
                value: reg(2),
            },
            Instruction::LoadConst {
                dst: reg(0),
                constant: cid(7),
            },
            Instruction::Call {
                dst: reg(2),
                callee: reg(1),
                this_value: reg(0),
                arguments: reg(3),
            },
            Instruction::Return { value: reg(0) },
        ],
    ));

    let mut interpreter_host = RecordingHost::default();
    let interpreter = Machine::new(&program, &mut interpreter_host, Limits::default())
        .run()
        .expect("interpreter drains to quiescence");
    assert_eq!(interpreter.value, Value::int32(42));
    assert!(interpreter.outcome.stdout.is_empty());
    let interp_sync = first_window(&interpreter_host.stdout, b"sync");
    let interp_async = first_window(&interpreter_host.stdout, b"async");
    assert!(
        interp_sync.is_some_and(|s| interp_async.is_some_and(|a| s < a)),
        "host received sync-then-async bytes: {:?}",
        interpreter_host.stdout,
    );

    let mut native_host = RecordingHost::default();
    let native = NativeEngine::new(&program, &NoEntries, &mut native_host, Limits::default())
        .run()
        .expect("reference native drains to quiescence");
    assert_eq!(native.value, Value::int32(42));
    assert!(native.outcome.stdout.is_empty());
    assert_eq!(native_host.stdout, interpreter_host.stdout);

    let mut linked_host = RecordingHost::default();
    let linked_outcome = {
        let entries = ForeignEntries {
            program_bytes: program.encode(),
            invoked: Cell::new(false),
        };
        let mut linked = NativeEngine::build(
            &program,
            &entries,
            &mut linked_host,
            Limits::default(),
            Backend::Linked,
            bamts_cancel::CancellationToken::new(),
        );
        queue_callback_microtask(&mut linked, FunctionId::new(1));
        linked
            .run_linked()
            .expect("linked native drains to quiescence")
    };
    assert!(linked_outcome.stdout.is_empty());
    assert!(
        first_window(&linked_host.stdout, b"async").is_some(),
        "linked loop drained the pre-queued microtask: {:?}",
        linked_host.stdout,
    );
}

#[test]
fn automatic_loop_surfaces_uncaught_callback_error_across_entrypoints() {
    let program = automatic_loop_program(module_function(
        0,
        1,
        vec![
            Instruction::LoadConst {
                dst: reg(0),
                constant: cid(6),
            },
            Instruction::Throw { value: reg(0) },
        ],
    ));

    let mut interpreter_host = SilentHost;
    let interpreter_err = Machine::new(&program, &mut interpreter_host, Limits::default())
        .run()
        .expect_err("interpreter surfaces the uncaught callback");
    let thrown = match &interpreter_err.kind {
        RuntimeErrorKind::UncaughtThrow { value, .. } => *value,
        other => panic!("expected UncaughtThrow, got {other:?}"),
    };
    assert_eq!(thrown, Value::int32(42));

    let mut native_host = SilentHost;
    let native_err = NativeEngine::new(&program, &NoEntries, &mut native_host, Limits::default())
        .run()
        .expect_err("reference native surfaces the uncaught callback");
    assert_eq!(native_err.kind, interpreter_err.kind);

    let mut linked_host = SilentHost;
    let linked_err = {
        let entries = ForeignEntries {
            program_bytes: program.encode(),
            invoked: Cell::new(false),
        };
        let mut linked = NativeEngine::build(
            &program,
            &entries,
            &mut linked_host,
            Limits::default(),
            Backend::Linked,
            bamts_cancel::CancellationToken::new(),
        );
        queue_callback_microtask(&mut linked, FunctionId::new(1));
        linked
            .run_linked()
            .expect_err("linked native surfaces the uncaught callback")
    };
    match linked_err {
        NativeError::Runtime(RuntimeError { ref kind, .. }) if *kind == interpreter_err.kind => {}
        other => panic!("linked mapped the callback throw: {other:?}"),
    }
}

fn async_module_function(registers: u32, code: Vec<Instruction>) -> Function {
    Function::new(
        None,
        0,
        0,
        registers,
        FunctionFlags {
            is_async: true,
            is_generator: false,
            is_constructable: false,
            ..FunctionFlags::default()
        },
        code,
        Vec::new(),
    )
}

/// An ordinary async call routed through the native reference engine must
/// produce the same Promise settlement, globals, and drain counts as the
/// interpreter, because native async execution reuses the shared Machine
/// reference state machine.
#[test]
fn async_call_matches_interpreter_and_native_engine() {
    let program = linked(
        vec![program_module(
            "root",
            vec![
                Constant::String(EcmaString::encode("observed")),
                Constant::Int32(7),
                Constant::Undefined,
            ],
            vec![
                entry_function(
                    5,
                    vec![
                        Instruction::CreateArray { dst: reg(0) },
                        Instruction::CreateClosure {
                            dst: reg(1),
                            function: FunctionId::new(1),
                            captures: reg(0),
                        },
                        Instruction::CreateArray { dst: reg(2) },
                        Instruction::LoadConst {
                            dst: reg(3),
                            constant: cid(3),
                        },
                        Instruction::Call {
                            dst: reg(4),
                            callee: reg(1),
                            this_value: reg(3),
                            arguments: reg(2),
                        },
                        Instruction::Return { value: reg(3) },
                    ],
                ),
                async_module_function(
                    2,
                    vec![
                        Instruction::LoadConst {
                            dst: reg(0),
                            constant: cid(2),
                        },
                        Instruction::Await {
                            dst: reg(1),
                            src: reg(0),
                            resume: pc(2),
                        },
                        Instruction::StoreGlobal {
                            name: cid(1),
                            value: reg(1),
                        },
                        Instruction::Return { value: reg(1) },
                    ],
                ),
            ],
            Vec::new(),
            Vec::new(),
            Vec::new(),
        )],
        0,
    );

    let mut interpreter_host = SilentHost;
    let mut interpreter = Machine::new(&program, &mut interpreter_host, Limits::default());
    interpreter.evaluate().unwrap();
    assert!(interpreter.test_global("observed").is_none());
    let interpreter_drain = interpreter.drain_microtasks().unwrap();
    let interpreter_value = interpreter.test_global("observed");

    let mut native_host = SilentHost;
    let engine = NativeEngine::new(&program, &NoEntries, &mut native_host, Limits::default());
    engine.machine.borrow_mut().instantiate_modules().unwrap();
    engine
        .evaluate_reference_module(program.entry())
        .unwrap()
        .expect("native entry completes");
    assert!(engine.machine.borrow().test_global("observed").is_none());
    let native_drain = engine.machine.borrow_mut().drain_microtasks().unwrap();
    let native_value = engine.machine.borrow().test_global("observed");

    let mut linked_host = SilentHost;
    let linked = NativeEngine::build(
        &program,
        &NoEntries,
        &mut linked_host,
        Limits::default(),
        Backend::Linked,
        bamts_cancel::CancellationToken::new(),
    );
    linked.machine.borrow_mut().instantiate_modules().unwrap();
    assert!(matches!(
        linked.invoke_runtime(
            crate::RuntimeFunction {
                module: ModuleId::new(0),
                function: FunctionId::new(1),
            },
            &[],
            None,
            Value::UNDEFINED,
            Value::UNDEFINED,
            &[],
        ),
        InvokeOutcome::Value(_)
    ));
    assert!(linked.machine.borrow().test_global("observed").is_none());
    let linked_drain = linked.machine.borrow_mut().drain_microtasks().unwrap();
    let linked_value = linked.machine.borrow().test_global("observed");

    assert_eq!(interpreter_drain, native_drain);
    assert_eq!(interpreter_value, Some(Value::int32(7)));
    assert_eq!(native_value, interpreter_value);
    assert_eq!(linked_drain, interpreter_drain);
    assert_eq!(linked_value, interpreter_value);
}

/// Constructing an async function through the native engine is a TypeError,
/// matching the interpreter's construct guard, with no bytecode/ABI change.
#[test]
fn native_construct_of_async_function_is_a_type_error() {
    let program = linked(
        vec![program_module(
            "root",
            Vec::new(),
            vec![
                entry_function(
                    4,
                    vec![
                        Instruction::CreateArray { dst: reg(0) },
                        Instruction::CreateClosure {
                            dst: reg(1),
                            function: FunctionId::new(1),
                            captures: reg(0),
                        },
                        Instruction::CreateArray { dst: reg(2) },
                        Instruction::Construct {
                            dst: reg(3),
                            callee: reg(1),
                            arguments: reg(2),
                        },
                        Instruction::Return { value: reg(3) },
                    ],
                ),
                async_module_function(1, vec![Instruction::Halt]),
            ],
            Vec::new(),
            Vec::new(),
            Vec::new(),
        )],
        0,
    );
    let mut host = SilentHost;
    let result = NativeEngine::new(&program, &NoEntries, &mut host, Limits::default()).run();
    assert!(matches!(
        result,
        Err(RuntimeError {
            kind: RuntimeErrorKind::UncaughtThrow {
                origin: ThrowOrigin::TypeError { .. },
                ..
            },
            ..
        })
    ));
}

#[derive(Default)]
struct RecordingEntries {
    program_bytes: Vec<u8>,
    invoked: RefCell<Vec<(u32, u32)>>,
}

impl NativeEntryTable for RecordingEntries {
    fn program_bytes(&self) -> &[u8] {
        &self.program_bytes
    }

    fn invoke(
        &self,
        module_id: u32,
        function_id: u32,
        _frame: &mut ShadowFrame,
        out: &mut Completion,
    ) -> Result<CompletionTag, AbiError> {
        self.invoked.borrow_mut().push((module_id, function_id));
        *out = Completion::new(Value::UNDEFINED);
        Ok(CompletionTag::Normal)
    }
}

struct ForeignEntries {
    program_bytes: Vec<u8>,
    invoked: Cell<bool>,
}

impl NativeEntryTable for ForeignEntries {
    fn program_bytes(&self) -> &[u8] {
        &self.program_bytes
    }

    fn invoke(
        &self,
        _module_id: u32,
        _function_id: u32,
        _frame: &mut ShadowFrame,
        out: &mut Completion,
    ) -> Result<CompletionTag, AbiError> {
        self.invoked.set(true);
        *out = Completion::new(Value::UNDEFINED);
        Ok(CompletionTag::Normal)
    }
}

struct SmokeEntries {
    program_bytes: Vec<u8>,
    invoked: Cell<Option<u32>>,
}

impl NativeEntryTable for SmokeEntries {
    fn program_bytes(&self) -> &[u8] {
        &self.program_bytes
    }

    fn invoke(
        &self,
        module_id: u32,
        function_id: u32,
        _frame: &mut ShadowFrame,
        out: &mut Completion,
    ) -> Result<CompletionTag, AbiError> {
        assert_eq!(module_id, 0);
        self.invoked.set(Some(function_id));
        *out = Completion::new(Value::UNDEFINED);
        Ok(CompletionTag::Normal)
    }
}

#[derive(Default)]
struct FailingEntries {
    program_bytes: Vec<u8>,
}

impl NativeEntryTable for FailingEntries {
    fn program_bytes(&self) -> &[u8] {
        &self.program_bytes
    }

    fn invoke(
        &self,
        module_id: u32,
        function_id: u32,
        _frame: &mut ShadowFrame,
        _out: &mut Completion,
    ) -> Result<CompletionTag, AbiError> {
        Err(AbiError::UnknownFunction {
            module_id,
            function_id,
        })
    }
}

struct ThrowEntries;

impl NativeEntryTable for ThrowEntries {
    fn program_bytes(&self) -> &[u8] {
        &[]
    }

    fn invoke(
        &self,
        _module_id: u32,
        _function_id: u32,
        _frame: &mut ShadowFrame,
        out: &mut Completion,
    ) -> Result<CompletionTag, AbiError> {
        *out = Completion::new(Value::UNDEFINED);
        Ok(CompletionTag::Throw)
    }
}

struct FaultSiteEntries {
    entry_tag: Cell<CompletionTag>,
    entry_pc: Cell<u32>,
    child_pc: u32,
}

impl FaultSiteEntries {
    fn throwing(entry_pc: u32, child_pc: u32) -> Self {
        Self {
            entry_tag: Cell::new(CompletionTag::Throw),
            entry_pc: Cell::new(entry_pc),
            child_pc,
        }
    }
}

impl NativeEntryTable for FaultSiteEntries {
    fn program_bytes(&self) -> &[u8] {
        &[]
    }

    fn invoke(
        &self,
        _module_id: u32,
        function_id: u32,
        frame: &mut ShadowFrame,
        out: &mut Completion,
    ) -> Result<CompletionTag, AbiError> {
        *out = Completion::new(Value::UNDEFINED);
        match function_id {
            0 => {
                frame.bytecode_pc = self.entry_pc.get();
                Ok(self.entry_tag.get())
            }
            1 => {
                frame.bytecode_pc = self.child_pc;
                Ok(CompletionTag::Throw)
            }
            _ => unreachable!("fault-site fixture only exposes entry and child"),
        }
    }
}

struct FatalEntries;

impl NativeEntryTable for FatalEntries {
    fn program_bytes(&self) -> &[u8] {
        &[]
    }

    fn invoke(
        &self,
        _module_id: u32,
        _function_id: u32,
        _frame: &mut ShadowFrame,
        out: &mut Completion,
    ) -> Result<CompletionTag, AbiError> {
        *out = Completion::new(Value::UNDEFINED);
        Ok(CompletionTag::FatalTrap)
    }
}

#[test]
fn native_program_keeps_same_name_globals_module_local() {
    let dependency = |name: &str, value: i32| {
        program_module(
            name,
            vec![
                Constant::String(EcmaString::encode("x")),
                Constant::Int32(value),
            ],
            vec![module_function(
                0,
                1,
                vec![
                    Instruction::LoadConst {
                        dst: reg(0),
                        constant: cid(2),
                    },
                    Instruction::StoreGlobal {
                        name: cid(1),
                        value: reg(0),
                    },
                    Instruction::Return { value: reg(0) },
                ],
            )],
            Vec::new(),
            vec![Binding {
                name: cid(1),
                kind: BindingKind::Hoisted,
            }],
            vec![Export {
                name: cid(1),
                source: ExportSource::Local(BindingId::new(0)),
            }],
        )
    };
    let root = program_module(
        "root",
        vec![
            Constant::String(EcmaString::encode("left")),
            Constant::String(EcmaString::encode("right")),
            Constant::String(EcmaString::encode("x")),
            Constant::String(EcmaString::encode("one")),
            Constant::String(EcmaString::encode("two")),
        ],
        vec![module_function(
            0,
            3,
            vec![
                Instruction::LoadGlobal {
                    dst: reg(0),
                    name: cid(1),
                },
                Instruction::LoadGlobal {
                    dst: reg(1),
                    name: cid(2),
                },
                Instruction::Binary {
                    dst: reg(2),
                    op: BinaryOp::Add,
                    left: reg(0),
                    right: reg(1),
                },
                Instruction::Return { value: reg(2) },
            ],
        )],
        vec![
            Edge {
                specifier: cid(3),
                target: EdgeTarget::Local(ModuleId::new(0)),
                kind: EdgeKind::Static,
            },
            Edge {
                specifier: cid(4),
                target: EdgeTarget::Local(ModuleId::new(1)),
                kind: EdgeKind::Static,
            },
        ],
        vec![
            Binding {
                name: cid(1),
                kind: BindingKind::Imported {
                    edge: EdgeId::new(0),
                    name: cid(3),
                },
            },
            Binding {
                name: cid(2),
                kind: BindingKind::Imported {
                    edge: EdgeId::new(1),
                    name: cid(3),
                },
            },
        ],
        Vec::new(),
    );
    let execution = assert_program_parity(&linked(
        vec![dependency("one", 1), dependency("two", 2), root],
        2,
    ))
    .unwrap();
    assert_eq!(execution.value, Value::int32(3));
}

#[test]
fn native_program_preserves_live_mutation_and_nested_closure_module() {
    let dependency = program_module(
        "dependency",
        vec![
            Constant::String(EcmaString::encode("x")),
            Constant::Int32(1),
            Constant::Int32(2),
            Constant::String(EcmaString::encode("set")),
        ],
        vec![
            module_function(
                0,
                3,
                vec![
                    Instruction::LoadConst {
                        dst: reg(0),
                        constant: cid(2),
                    },
                    Instruction::StoreGlobal {
                        name: cid(1),
                        value: reg(0),
                    },
                    Instruction::CreateArray { dst: reg(1) },
                    Instruction::CreateClosure {
                        dst: reg(2),
                        function: FunctionId::new(1),
                        captures: reg(1),
                    },
                    Instruction::StoreGlobal {
                        name: cid(4),
                        value: reg(2),
                    },
                    Instruction::Return { value: reg(0) },
                ],
            ),
            module_function(
                0,
                1,
                vec![
                    Instruction::LoadConst {
                        dst: reg(0),
                        constant: cid(3),
                    },
                    Instruction::StoreGlobal {
                        name: cid(1),
                        value: reg(0),
                    },
                    Instruction::Return { value: reg(0) },
                ],
            ),
        ],
        Vec::new(),
        vec![
            Binding {
                name: cid(1),
                kind: BindingKind::Hoisted,
            },
            Binding {
                name: cid(4),
                kind: BindingKind::Hoisted,
            },
        ],
        vec![
            Export {
                name: cid(1),
                source: ExportSource::Local(BindingId::new(0)),
            },
            Export {
                name: cid(4),
                source: ExportSource::Local(BindingId::new(1)),
            },
        ],
    );
    let root = program_module(
        "root",
        vec![
            Constant::String(EcmaString::encode("set")),
            Constant::String(EcmaString::encode("x")),
            Constant::String(EcmaString::encode("dependency")),
        ],
        vec![module_function(
            0,
            3,
            vec![
                Instruction::LoadGlobal {
                    dst: reg(0),
                    name: cid(1),
                },
                Instruction::CreateArray { dst: reg(1) },
                Instruction::Call {
                    dst: reg(2),
                    callee: reg(0),
                    this_value: reg(1),
                    arguments: reg(1),
                },
                Instruction::LoadGlobal {
                    dst: reg(0),
                    name: cid(2),
                },
                Instruction::Return { value: reg(0) },
            ],
        )],
        vec![Edge {
            specifier: cid(3),
            target: EdgeTarget::Local(ModuleId::new(0)),
            kind: EdgeKind::Static,
        }],
        vec![
            Binding {
                name: cid(1),
                kind: BindingKind::Imported {
                    edge: EdgeId::new(0),
                    name: cid(1),
                },
            },
            Binding {
                name: cid(2),
                kind: BindingKind::Imported {
                    edge: EdgeId::new(0),
                    name: cid(2),
                },
            },
        ],
        Vec::new(),
    );
    assert_eq!(
        assert_program_parity(&linked(vec![dependency, root], 1))
            .unwrap()
            .value,
        Value::int32(2)
    );
}

#[test]
fn native_program_cycle_observes_temporal_dead_zone() {
    let first = program_module(
        "first",
        vec![
            Constant::String(EcmaString::encode("a")),
            Constant::Int32(1),
            Constant::String(EcmaString::encode("second")),
        ],
        vec![module_function(
            0,
            1,
            vec![
                Instruction::LoadConst {
                    dst: reg(0),
                    constant: cid(2),
                },
                Instruction::StoreGlobal {
                    name: cid(1),
                    value: reg(0),
                },
                Instruction::Return { value: reg(0) },
            ],
        )],
        vec![Edge {
            specifier: cid(3),
            target: EdgeTarget::Local(ModuleId::new(1)),
            kind: EdgeKind::Static,
        }],
        vec![Binding {
            name: cid(1),
            kind: BindingKind::Lexical,
        }],
        vec![Export {
            name: cid(1),
            source: ExportSource::Local(BindingId::new(0)),
        }],
    );
    let second = program_module(
        "second",
        vec![
            Constant::String(EcmaString::encode("a")),
            Constant::String(EcmaString::encode("first")),
        ],
        vec![module_function(
            0,
            1,
            vec![
                Instruction::LoadGlobal {
                    dst: reg(0),
                    name: cid(1),
                },
                Instruction::Return { value: reg(0) },
            ],
        )],
        vec![Edge {
            specifier: cid(2),
            target: EdgeTarget::Local(ModuleId::new(0)),
            kind: EdgeKind::Static,
        }],
        vec![Binding {
            name: cid(1),
            kind: BindingKind::Imported {
                edge: EdgeId::new(0),
                name: cid(1),
            },
        }],
        Vec::new(),
    );
    let error = assert_program_parity(&linked(vec![first, second], 0)).unwrap_err();
    assert!(matches!(
        error.kind,
        RuntimeErrorKind::UncaughtThrow {
            origin: ThrowOrigin::ReferenceError { .. },
            ..
        }
    ));
}

#[test]
fn native_program_namespace_reads_shared_export_cell() {
    let dependency = program_module(
        "dependency",
        vec![
            Constant::String(EcmaString::encode("x")),
            Constant::Int32(7),
        ],
        vec![module_function(
            0,
            1,
            vec![
                Instruction::LoadConst {
                    dst: reg(0),
                    constant: cid(2),
                },
                Instruction::StoreGlobal {
                    name: cid(1),
                    value: reg(0),
                },
                Instruction::Return { value: reg(0) },
            ],
        )],
        Vec::new(),
        vec![Binding {
            name: cid(1),
            kind: BindingKind::Hoisted,
        }],
        vec![Export {
            name: cid(1),
            source: ExportSource::Local(BindingId::new(0)),
        }],
    );
    let root = program_module(
        "root",
        vec![
            Constant::String(EcmaString::encode("ns")),
            Constant::String(EcmaString::encode("x")),
            Constant::String(EcmaString::encode("dependency")),
        ],
        vec![module_function(
            0,
            3,
            vec![
                Instruction::LoadGlobal {
                    dst: reg(0),
                    name: cid(1),
                },
                Instruction::LoadConst {
                    dst: reg(1),
                    constant: cid(2),
                },
                Instruction::GetProperty {
                    dst: reg(2),
                    object: reg(0),
                    key: reg(1),
                },
                Instruction::Return { value: reg(2) },
            ],
        )],
        vec![Edge {
            specifier: cid(3),
            target: EdgeTarget::Local(ModuleId::new(0)),
            kind: EdgeKind::Static,
        }],
        vec![Binding {
            name: cid(1),
            kind: BindingKind::Namespace {
                edge: EdgeId::new(0),
            },
        }],
        Vec::new(),
    );
    assert_eq!(
        assert_program_parity(&linked(vec![dependency, root], 1))
            .unwrap()
            .value,
        Value::int32(7)
    );
}

#[test]
fn native_program_evaluates_duplicate_static_dependency_once() {
    let dependency = program_module(
        "dependency",
        vec![
            Constant::String(EcmaString::encode("count")),
            Constant::Int32(0),
            Constant::Int32(1),
        ],
        vec![module_function(
            0,
            2,
            vec![
                Instruction::LoadGlobal {
                    dst: reg(0),
                    name: cid(1),
                },
                Instruction::JumpIfFalse {
                    condition: reg(0),
                    target: pc(4),
                },
                Instruction::LoadConst {
                    dst: reg(1),
                    constant: cid(3),
                },
                Instruction::Jump { target: pc(6) },
                Instruction::LoadConst {
                    dst: reg(0),
                    constant: cid(2),
                },
                Instruction::LoadConst {
                    dst: reg(1),
                    constant: cid(3),
                },
                Instruction::Binary {
                    dst: reg(0),
                    op: BinaryOp::Add,
                    left: reg(0),
                    right: reg(1),
                },
                Instruction::StoreGlobal {
                    name: cid(1),
                    value: reg(0),
                },
                Instruction::Return { value: reg(0) },
            ],
        )],
        Vec::new(),
        vec![Binding {
            name: cid(1),
            kind: BindingKind::Hoisted,
        }],
        vec![Export {
            name: cid(1),
            source: ExportSource::Local(BindingId::new(0)),
        }],
    );
    let root = program_module(
        "root",
        vec![
            Constant::String(EcmaString::encode("count")),
            Constant::String(EcmaString::encode("dependency")),
            Constant::String(EcmaString::encode("dependency-again")),
        ],
        vec![module_function(
            0,
            1,
            vec![
                Instruction::LoadGlobal {
                    dst: reg(0),
                    name: cid(1),
                },
                Instruction::Return { value: reg(0) },
            ],
        )],
        vec![
            Edge {
                specifier: cid(2),
                target: EdgeTarget::Local(ModuleId::new(0)),
                kind: EdgeKind::Static,
            },
            Edge {
                specifier: cid(3),
                target: EdgeTarget::Local(ModuleId::new(0)),
                kind: EdgeKind::Static,
            },
        ],
        vec![Binding {
            name: cid(1),
            kind: BindingKind::Imported {
                edge: EdgeId::new(0),
                name: cid(1),
            },
        }],
        Vec::new(),
    );
    assert_eq!(
        assert_program_parity(&linked(vec![dependency, root], 1))
            .unwrap()
            .value,
        Value::int32(1)
    );
}

#[test]
fn native_program_memoizes_thrown_object_identity() {
    let module = program_module(
        "throws",
        Vec::new(),
        vec![module_function(
            0,
            1,
            vec![
                Instruction::CreateObject { dst: reg(0) },
                Instruction::Throw { value: reg(0) },
            ],
        )],
        Vec::new(),
        Vec::new(),
        Vec::new(),
    );
    let error = assert_program_parity(&linked(vec![module], 0)).unwrap_err();
    assert!(matches!(error.kind, RuntimeErrorKind::UncaughtThrow { .. }));
}

struct SilentHost;
impl Host for SilentHost {}

#[test]
fn native_matches_interpreter_on_arithmetic() {
    let module = verified(
        vec![Constant::Int32(3), Constant::Int32(4)],
        vec![entry_function(
            2,
            vec![
                Instruction::LoadConst {
                    dst: reg(0),
                    constant: cid(0),
                },
                Instruction::LoadConst {
                    dst: reg(1),
                    constant: cid(1),
                },
                Instruction::Binary {
                    dst: reg(0),
                    op: BinaryOp::Add,
                    left: reg(0),
                    right: reg(1),
                },
                Instruction::Return { value: reg(0) },
            ],
        )],
    );
    let value = assert_parity(&module, || SilentHost);
    assert_eq!(value.as_int32(), Some(7));
}

#[test]
fn reference_and_interpreter_charge_each_mixed_instruction_once() {
    let module = verified(
        vec![Constant::Int32(1)],
        vec![entry_function(
            3,
            vec![
                Instruction::LoadConst {
                    dst: reg(0),
                    constant: cid(0),
                },
                Instruction::Move {
                    dst: reg(1),
                    src: reg(0),
                },
                Instruction::Binary {
                    dst: reg(2),
                    op: BinaryOp::Add,
                    left: reg(0),
                    right: reg(1),
                },
                Instruction::Jump { target: pc(4) },
                Instruction::Halt,
            ],
        )],
    );
    let program = one_module_program(&module);

    for fuel in [0, 4, 5] {
        let limits = Limits {
            fuel,
            ..Limits::default()
        };
        let mut interpreter_host = SilentHost;
        let interpreter = Machine::new(&program, &mut interpreter_host, limits.clone()).run();
        let mut reference_host = SilentHost;
        let reference = NativeEngine::new(&program, &NoEntries, &mut reference_host, limits).run();
        assert_eq!(interpreter, reference, "fuel={fuel}");
        if fuel == 5 {
            assert!(reference.is_ok(), "N instructions must fit fuel N");
        } else {
            assert!(
                matches!(
                    reference,
                    Err(RuntimeError {
                        kind: RuntimeErrorKind::FuelExhausted { limit },
                        ..
                    }) if limit == fuel
                ),
                "fuel={fuel} must exhaust before the next instruction"
            );
        }
    }
}

#[test]
fn native_reservations_share_interpreter_depth_and_register_ceilings() {
    let module = verified(Vec::new(), vec![entry_function(2, vec![Instruction::Halt])]);
    let program = one_module_program(&module);
    let mut host = SilentHost;
    let mut machine = Machine::new(
        &program,
        &mut host,
        Limits {
            max_call_depth: 2,
            max_total_registers: 3,
            ..Limits::default()
        },
    );

    assert_eq!(machine.frames.len(), 1);
    assert_eq!(machine.live_registers, 2);
    machine.reserve_native_activation(1).unwrap();
    assert_eq!((machine.native_depth, machine.live_registers), (1, 3));
    assert!(matches!(
        machine.reserve_native_activation(0),
        Err(RuntimeErrorKind::CallDepthExceeded { limit: 2 })
    ));
    assert_eq!(
        (machine.native_depth, machine.live_registers),
        (1, 3),
        "failed depth reservation is atomic"
    );
    machine.release_native_activation(1);

    machine.limits.max_call_depth = 3;
    machine.limits.max_total_registers = 2;
    assert!(matches!(
        machine.reserve_native_activation(1),
        Err(RuntimeErrorKind::RegisterLimitExceeded { limit: 2 })
    ));
    assert_eq!(
        (machine.native_depth, machine.live_registers),
        (0, 2),
        "failed register reservation is atomic"
    );
}

#[test]
fn native_matches_interpreter_on_loop_and_branches() {
    // acc=0; for i in 1..4 { acc += i } -> 6, exercising Binary compare,
    // JumpIfFalse, and Jump through the native driver's own control flow.
    let module = verified(
        vec![Constant::Int32(0), Constant::Int32(1), Constant::Int32(4)],
        vec![entry_function(
            5,
            vec![
                Instruction::LoadConst {
                    dst: reg(0),
                    constant: cid(0),
                },
                Instruction::LoadConst {
                    dst: reg(1),
                    constant: cid(1),
                },
                Instruction::LoadConst {
                    dst: reg(2),
                    constant: cid(2),
                },
                Instruction::LoadConst {
                    dst: reg(3),
                    constant: cid(1),
                },
                Instruction::Binary {
                    dst: reg(4),
                    op: BinaryOp::LessThan,
                    left: reg(1),
                    right: reg(2),
                },
                Instruction::JumpIfFalse {
                    condition: reg(4),
                    target: pc(9),
                },
                Instruction::Binary {
                    dst: reg(0),
                    op: BinaryOp::Add,
                    left: reg(0),
                    right: reg(1),
                },
                Instruction::Binary {
                    dst: reg(1),
                    op: BinaryOp::Add,
                    left: reg(1),
                    right: reg(3),
                },
                Instruction::Jump { target: pc(4) },
                Instruction::Return { value: reg(0) },
            ],
        )],
    );
    let value = assert_parity(&module, || SilentHost);
    assert_eq!(value.as_int32(), Some(6));
}

#[test]
fn native_matches_interpreter_on_object_property_roundtrip() {
    let module = verified(
        vec![
            Constant::String(EcmaString::encode("x")),
            Constant::Int32(5),
        ],
        vec![entry_function(
            3,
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
                Instruction::SetProperty {
                    object: reg(0),
                    key: reg(1),
                    value: reg(2),
                },
                Instruction::GetProperty {
                    dst: reg(2),
                    object: reg(0),
                    key: reg(1),
                },
                Instruction::Return { value: reg(2) },
            ],
        )],
    );
    let value = assert_parity(&module, || SilentHost);
    assert_eq!(value.as_int32(), Some(5));
}

#[test]
fn native_matches_interpreter_on_closure_call() {
    // fn0: build empty captures, close over fn1, call it. fn1: return 42.
    let entry = entry_function(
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
    );
    let callee = Function::new(
        None,
        0,
        0,
        1,
        FunctionFlags::default(),
        vec![
            Instruction::LoadConst {
                dst: reg(0),
                constant: cid(1),
            },
            Instruction::Return { value: reg(0) },
        ],
        Vec::new(),
    );
    let module = verified(
        vec![Constant::Undefined, Constant::Int32(42)],
        vec![entry, callee],
    );
    let value = assert_parity(&module, || SilentHost);
    assert_eq!(value.as_int32(), Some(42));
}

#[test]
fn native_matches_interpreter_on_throw_and_catch() {
    let module = verified(
        vec![Constant::Int32(99)],
        vec![Function::new(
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
                Instruction::Throw { value: reg(0) },
                Instruction::Return { value: reg(1) },
            ],
            vec![ExceptionHandler {
                start: pc(0),
                end: pc(2),
                handler: pc(2),
                catch_register: reg(1),
            }],
        )],
    );
    let value = assert_parity(&module, || SilentHost);
    assert_eq!(value.as_int32(), Some(99));
}

fn one_module_program(module: &Module<Verified>) -> Program<Verified> {
    let mut constants = module.constants().to_vec();
    let name = ConstantId::new(constants.len() as u32);
    constants.push(Constant::String(EcmaString::encode("test-module")));
    let code = Module::new(constants, module.functions().to_vec(), module.entry())
        .verify()
        .expect("test module remains verified");
    Program::link(
        vec![ProgramModule {
            name,
            code,
            edges: Vec::new(),
            bindings: Vec::new(),
            exports: Vec::new(),
        }],
        ModuleId::new(0),
    )
    .expect("one-module reference program links")
}

fn assert_parity<H: Host, F: Fn() -> H>(module: &Module<Verified>, make_host: F) -> Value {
    let _suspended = crate::gc::StressSuspended::begin();
    let limits = Limits::default();
    let program = one_module_program(module);

    let mut interp_host = make_host();
    let interpreter = Machine::new(&program, &mut interp_host, limits.clone())
        .run()
        .expect("interpreter runs");

    let mut native_host = make_host();
    let entries = NoEntries;
    let native = NativeEngine::new(&program, &entries, &mut native_host, limits)
        .run()
        .expect("native engine runs");

    assert_eq!(
        interpreter.value, native.value,
        "return value parity: interpreter {:?} vs native {:?}",
        interpreter.value, native.value
    );
    assert_eq!(
        interpreter.outcome, native.outcome,
        "outcome parity: interpreter {:?} vs native {:?}",
        interpreter.outcome, native.outcome
    );
    assert_eq!(
        interpreter.entry_registers, native.entry_registers,
        "entry register parity"
    );
    native.value
}

fn trivial_program() -> Program<Verified> {
    let code = verified(
        vec![Constant::String(EcmaString::encode("<test>"))],
        vec![entry_function(1, vec![Instruction::Halt])],
    );
    Program::link(
        vec![ProgramModule {
            name: ConstantId::new(0),
            code,
            edges: Vec::new(),
            bindings: Vec::new(),
            exports: Vec::new(),
        }],
        ModuleId::new(0),
    )
    .expect("valid native test program")
}

#[test]
fn linked_backend_accepts_metadata_empty_single_module_program() {
    let program = trivial_program();
    let entries = SmokeEntries {
        program_bytes: program.encode(),
        invoked: Cell::new(None),
    };
    let mut host = SilentHost;
    let outcome = run_linked_program(&program, &entries, &mut host, &Limits::default())
        .expect("linked program runs");
    assert_eq!(entries.invoked.get(), Some(0), "entry function 0 invoked");
    assert_eq!(outcome.exit_code, 0);
    assert!(outcome.stdout.is_empty());
}

#[test]
fn linked_backend_propagates_abi_error() {
    let program = trivial_program();
    let entries = FailingEntries {
        program_bytes: program.encode(),
    };
    let mut host = SilentHost;
    let error = run_linked_program(&program, &entries, &mut host, &Limits::default())
        .expect_err("entry table failure surfaces");
    assert!(matches!(
        error,
        NativeError::Abi(AbiError::UnknownFunction {
            module_id: 0,
            function_id: 0
        })
    ));
}

#[test]
fn linked_backend_rejects_entries_from_same_shape_different_program_before_invocation() {
    let program = |constant| {
        linked(
            vec![program_module(
                "entry",
                vec![Constant::Int32(constant)],
                vec![entry_function(
                    1,
                    vec![
                        Instruction::LoadConst {
                            dst: reg(0),
                            constant: cid(1),
                        },
                        Instruction::Return { value: reg(0) },
                    ],
                )],
                Vec::new(),
                Vec::new(),
                Vec::new(),
            )],
            0,
        )
    };
    let compiled_program = program(1);
    let supplied_program = program(2);
    let entries = ForeignEntries {
        program_bytes: compiled_program.encode(),
        invoked: Cell::new(false),
    };
    let mut host = SilentHost;

    assert_eq!(
        run_linked_program(&supplied_program, &entries, &mut host, &Limits::default()),
        Err(NativeError::ProgramMismatch)
    );
    assert!(
        !entries.invoked.get(),
        "mismatched entries must not be invoked"
    );
}

#[test]
fn linked_backend_invokes_static_dependencies_before_entry_by_tuple() {
    let single = trivial_program();
    let first = single.modules()[0].clone();
    let second = program_module(
        "entry",
        vec![Constant::String(EcmaString::encode("dependency"))],
        vec![entry_function(1, vec![Instruction::Halt])],
        vec![Edge {
            specifier: cid(1),
            target: EdgeTarget::Local(ModuleId::new(0)),
            kind: EdgeKind::Static,
        }],
        Vec::new(),
        Vec::new(),
    );
    let program = Program::link(vec![first, second], ModuleId::new(1)).unwrap();
    let entries = RecordingEntries {
        program_bytes: program.encode(),
        ..RecordingEntries::default()
    };
    let mut host = SilentHost;
    run_linked_program(&program, &entries, &mut host, &Limits::default()).unwrap();
    assert_eq!(entries.invoked.borrow().as_slice(), &[(0, 0), (1, 0)]);
}

#[test]
fn linked_top_level_await_uses_the_reference_entry() {
    let module = program_module(
        "root",
        vec![
            Constant::String(EcmaString::encode("after")),
            Constant::Int32(7),
        ],
        vec![entry_function(
            2,
            vec![
                Instruction::LoadConst {
                    dst: reg(0),
                    constant: cid(2),
                },
                Instruction::Await {
                    dst: reg(1),
                    src: reg(0),
                    resume: pc(2),
                },
                Instruction::StoreGlobal {
                    name: cid(1),
                    value: reg(1),
                },
                Instruction::Return { value: reg(1) },
            ],
        )],
        Vec::new(),
        Vec::new(),
        Vec::new(),
    );
    let program = linked(vec![module], 0);
    let entries = ForeignEntries {
        program_bytes: program.encode(),
        invoked: Cell::new(false),
    };
    let mut host = SilentHost;
    let mut engine = NativeEngine::build(
        &program,
        &entries,
        &mut host,
        Limits::default(),
        Backend::Linked,
        bamts_cancel::CancellationToken::new(),
    );

    engine.run_linked().expect("top-level await completes");

    assert!(!entries.invoked.get(), "linked entry must not run");
    assert_eq!(
        engine.machine.borrow().test_global("after"),
        Some(Value::int32(7)),
    );
}

#[test]
fn static_dependency_tla_delegates_the_whole_native_graph() {
    let dependency = program_module(
        "dependency",
        vec![
            Constant::String(EcmaString::encode("after")),
            Constant::Undefined,
            Constant::Int32(7),
        ],
        vec![entry_function(
            2,
            vec![
                Instruction::LoadConst {
                    dst: reg(0),
                    constant: cid(2),
                },
                Instruction::Await {
                    dst: reg(0),
                    src: reg(0),
                    resume: pc(2),
                },
                Instruction::LoadConst {
                    dst: reg(1),
                    constant: cid(3),
                },
                Instruction::StoreGlobal {
                    name: cid(1),
                    value: reg(1),
                },
                Instruction::Return { value: reg(1) },
            ],
        )],
        Vec::new(),
        Vec::new(),
        Vec::new(),
    );
    let root = program_module(
        "root",
        vec![
            Constant::String(EcmaString::encode("after")),
            Constant::String(EcmaString::encode("dependency")),
        ],
        vec![entry_function(
            1,
            vec![
                Instruction::LoadGlobal {
                    dst: reg(0),
                    name: cid(1),
                },
                Instruction::Return { value: reg(0) },
            ],
        )],
        vec![Edge {
            specifier: cid(2),
            target: EdgeTarget::Local(ModuleId::new(0)),
            kind: EdgeKind::Static,
        }],
        Vec::new(),
        Vec::new(),
    );
    let program = linked(vec![dependency, root], 1);

    let mut reference_host = SilentHost;
    let execution = NativeEngine::new(&program, &NoEntries, &mut reference_host, Limits::default())
        .run()
        .expect("reference backend completes the async dependency");
    assert_eq!(execution.value, Value::int32(7));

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
    engine
        .run_linked()
        .expect("linked backend completes the async dependency");
    assert!(
        !entries.invoked.get(),
        "the linked graph must not mix native and interpreter entries"
    );
    assert_eq!(
        engine.machine.borrow().test_global("after"),
        Some(Value::int32(7)),
    );
}

fn rejecting_dependency_graph() -> Program<Verified> {
    let rejecting = program_module(
        "rejecting",
        vec![Constant::Undefined, Constant::Int32(9)],
        vec![entry_function(
            2,
            vec![
                Instruction::LoadConst {
                    dst: reg(0),
                    constant: cid(1),
                },
                Instruction::Await {
                    dst: reg(0),
                    src: reg(0),
                    resume: pc(2),
                },
                Instruction::LoadConst {
                    dst: reg(1),
                    constant: cid(2),
                },
                Instruction::Throw { value: reg(1) },
            ],
        )],
        Vec::new(),
        Vec::new(),
        Vec::new(),
    );
    let pending = program_module(
        "pending",
        vec![Constant::Undefined],
        vec![entry_function(
            1,
            vec![
                Instruction::LoadConst {
                    dst: reg(0),
                    constant: cid(1),
                },
                Instruction::Await {
                    dst: reg(0),
                    src: reg(0),
                    resume: pc(2),
                },
                Instruction::Await {
                    dst: reg(0),
                    src: reg(0),
                    resume: pc(3),
                },
                Instruction::Return { value: reg(0) },
            ],
        )],
        Vec::new(),
        Vec::new(),
        Vec::new(),
    );
    let root = program_module(
        "root",
        vec![
            Constant::String(EcmaString::encode("rejecting")),
            Constant::String(EcmaString::encode("pending")),
            Constant::String(EcmaString::encode("root-ran")),
            Constant::Int32(1),
        ],
        vec![entry_function(
            1,
            vec![
                Instruction::LoadConst {
                    dst: reg(0),
                    constant: cid(4),
                },
                Instruction::StoreGlobal {
                    name: cid(3),
                    value: reg(0),
                },
                Instruction::Return { value: reg(0) },
            ],
        )],
        vec![
            Edge {
                specifier: cid(1),
                target: EdgeTarget::Local(ModuleId::new(0)),
                kind: EdgeKind::Static,
            },
            Edge {
                specifier: cid(2),
                target: EdgeTarget::Local(ModuleId::new(1)),
                kind: EdgeKind::Static,
            },
        ],
        Vec::new(),
        Vec::new(),
    );
    linked(vec![rejecting, pending, root], 2)
}

mod part2;
mod part3;
