use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, VecDeque};
use std::rc::Rc;

use bamts_bytecode::{
    Constant, ConstantId, EcmaString, Function, FunctionFlags, FunctionId, Instruction, Module,
    ModuleId, Pc, Program, ProgramModule, Register, Verified,
};
use bamts_native::{AbiError, Completion, CompletionTag, NativeEntryTable, ShadowFrame, Value};

use crate::intrinsics::{BuiltinDef, BuiltinOutcome, native_function};
use crate::{
    CancellationToken, EvalFailure, HeapEntry, Host, Limits, Machine, Property, PropertyKey,
    PropertyMap, RuntimeErrorKind, ThrowOrigin, TimerError, TimerProvider, TimerWakeup,
};

use super::{Backend, NativeEngine, NativeError};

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

struct StubLinkedEntries {
    program_bytes: Vec<u8>,
    invoked: Cell<bool>,
}

impl NativeEntryTable for StubLinkedEntries {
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

#[derive(Default)]
struct ControlledTimerState {
    clock_ms: u64,
    live: BTreeMap<u64, u64>,
    reports: VecDeque<TimerWakeup>,
    cancelled: Vec<u64>,
    wait_calls: usize,
}

#[derive(Clone, Default)]
struct ControlledTimerProvider {
    state: Rc<RefCell<ControlledTimerState>>,
}

impl TimerProvider for ControlledTimerProvider {
    fn schedule(&mut self, id: u64, delay_ms: u32) -> Result<u64, TimerError> {
        let mut state = self.state.borrow_mut();
        let deadline = state.clock_ms.saturating_add(u64::from(delay_ms));
        state.live.insert(id, deadline);
        Ok(deadline)
    }

    fn cancel(&mut self, id: u64) -> Result<bool, TimerError> {
        let mut state = self.state.borrow_mut();
        state.cancelled.push(id);
        Ok(state.live.remove(&id).is_some())
    }

    fn poll_expired(&mut self, output: &mut Vec<TimerWakeup>) -> Result<(), TimerError> {
        let mut state = self.state.borrow_mut();
        while let Some(front) = state.reports.front().copied() {
            if front.deadline_ms <= state.clock_ms {
                state.reports.pop_front();
                state.live.remove(&front.id);
                output.push(front);
            } else {
                break;
            }
        }
        Ok(())
    }

    fn wait_expired(
        &mut self,
        cancel: &CancellationToken,
    ) -> Result<Option<TimerWakeup>, TimerError> {
        if cancel.is_cancelled() {
            return Ok(None);
        }
        let mut state = self.state.borrow_mut();
        state.wait_calls += 1;
        let wakeup = state.reports.pop_front();
        if let Some(w) = wakeup {
            state.clock_ms = state.clock_ms.max(w.deadline_ms);
            state.live.remove(&w.id);
        }
        Ok(wakeup)
    }

    fn has_pending(&self) -> bool {
        !self.state.borrow().live.is_empty()
    }
}

#[derive(Default)]
struct TimerHost {
    stdout: Vec<u8>,
    provider: ControlledTimerProvider,
}

impl Host for TimerHost {
    fn write_stdout(&mut self, bytes: &[u8]) {
        self.stdout.extend_from_slice(bytes);
    }

    fn timers(&mut self) -> Option<&mut (dyn TimerProvider + 'static)> {
        Some(&mut self.provider)
    }
}

fn trivial_program() -> Program<Verified> {
    let code = Module::new(
        vec![Constant::String(EcmaString::encode("root"))],
        vec![Function::new(
            None,
            0,
            0,
            1,
            FunctionFlags::default(),
            vec![Instruction::Halt],
            Vec::new(),
        )],
        FunctionId::new(0),
    )
    .verify()
    .expect("verified trivial module");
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
    .expect("linked trivial program")
}

/// Builds a program that calls `setTimeout(console.log, 5000, "never").unref()`,
/// proving that an unrefed timer neither blocks exit nor leaks in the provider.
fn unrefed_only_program() -> Program<Verified> {
    let code = Module::new(
        vec![
            Constant::String(EcmaString::encode("root")),
            Constant::String(EcmaString::encode("setTimeout")),
            Constant::String(EcmaString::encode("console")),
            Constant::String(EcmaString::encode("log")),
            Constant::String(EcmaString::encode("unref")),
            Constant::String(EcmaString::encode("never")),
            Constant::Int32(5_000),
            Constant::Undefined,
        ],
        vec![Function::new(
            None,
            0,
            0,
            8,
            FunctionFlags::default(),
            vec![
                Instruction::LoadGlobal {
                    dst: Register::new(0),
                    name: ConstantId::new(1),
                },
                Instruction::LoadGlobal {
                    dst: Register::new(1),
                    name: ConstantId::new(2),
                },
                Instruction::LoadConst {
                    dst: Register::new(2),
                    constant: ConstantId::new(3),
                },
                Instruction::GetProperty {
                    dst: Register::new(1),
                    object: Register::new(1),
                    key: Register::new(2),
                },
                Instruction::LoadConst {
                    dst: Register::new(2),
                    constant: ConstantId::new(6),
                },
                Instruction::LoadConst {
                    dst: Register::new(3),
                    constant: ConstantId::new(5),
                },
                Instruction::CreateArray {
                    dst: Register::new(4),
                },
                Instruction::ArrayPush {
                    array: Register::new(4),
                    value: Register::new(1),
                },
                Instruction::ArrayPush {
                    array: Register::new(4),
                    value: Register::new(2),
                },
                Instruction::ArrayPush {
                    array: Register::new(4),
                    value: Register::new(3),
                },
                Instruction::LoadConst {
                    dst: Register::new(5),
                    constant: ConstantId::new(7),
                },
                Instruction::Call {
                    dst: Register::new(6),
                    callee: Register::new(0),
                    this_value: Register::new(5),
                    arguments: Register::new(4),
                },
                Instruction::LoadConst {
                    dst: Register::new(5),
                    constant: ConstantId::new(4),
                },
                Instruction::GetProperty {
                    dst: Register::new(7),
                    object: Register::new(6),
                    key: Register::new(5),
                },
                Instruction::CreateArray {
                    dst: Register::new(4),
                },
                Instruction::Call {
                    dst: Register::new(7),
                    callee: Register::new(7),
                    this_value: Register::new(6),
                    arguments: Register::new(4),
                },
                Instruction::Halt,
            ],
            Vec::new(),
        )],
        FunctionId::new(0),
    )
    .verify()
    .expect("verified unrefed_only module");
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
    .expect("linked unrefed_only program")
}

fn install_test_fn(
    machine: &mut Machine<'_, TimerHost>,
    name: &'static str,
    handler: crate::intrinsics::BuiltinHandler<TimerHost>,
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

fn noop_cb(
    _machine: &mut Machine<'_, TimerHost>,
    _this: Value,
    _args: &[Value],
    _constructing: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    Ok(BuiltinOutcome::Value(Value::UNDEFINED))
}

fn write_tag_cb(
    machine: &mut Machine<'_, TimerHost>,
    _this: Value,
    args: &[Value],
    _constructing: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    let tag = args.first().copied().unwrap_or(Value::UNDEFINED);
    let text = machine.string_value(tag).unwrap().to_utf8_lossy();
    machine.host.write_stdout(text.as_bytes());
    Ok(BuiltinOutcome::Value(Value::UNDEFINED))
}

fn self_unref_after_two_ticks_cb(
    machine: &mut Machine<'_, TimerHost>,
    this: Value,
    _args: &[Value],
    _constructing: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    machine.host.write_stdout(b"T");
    if machine.host.stdout.iter().filter(|&&b| b == b'T').count() >= 2 {
        let unref = machine.get_named_property(this, "unref")?;
        machine.call_value(unref, this, &[])?;
    }
    Ok(BuiltinOutcome::Value(Value::UNDEFINED))
}

#[test]
fn timeout_prototype_descriptors_chaining_receivers_and_dead_handle_invariants() {
    let program = trivial_program();
    let mut host = TimerHost::default();
    let mut machine = Machine::new(&program, &mut host, Limits::default());

    let set_timeout = machine.intrinsics.global("setTimeout").unwrap();
    let clear_timeout = machine.intrinsics.global("clearTimeout").unwrap();
    let cb = install_test_fn(&mut machine, "noop", noop_cb);
    let handle = machine
        .call_value(set_timeout, Value::UNDEFINED, &[cb, Value::int32(50)])
        .unwrap();

    let timeout_proto = machine
        .intrinsics
        .builtins
        .timeout_prototype()
        .expect("timers install timeout prototype");
    assert_ne!(timeout_proto, machine.intrinsics.object_prototype);
    let proto_index = machine.runtime_slot(handle).unwrap().unwrap();
    match &machine.heap[proto_index] {
        HeapEntry::Timeout { prototype, .. } => {
            assert_eq!(*prototype, Some(timeout_proto));
        }
        other => panic!("expected Timeout entry, got {other:?}"),
    }
    assert_eq!(machine.timeout_has_ref(handle).unwrap(), Some(true));

    let proto_entry_index = machine.runtime_slot(timeout_proto).unwrap().unwrap();
    let mut method_values = Vec::new();
    {
        let HeapEntry::Object {
            properties,
            prototype: parent_proto,
            ..
        } = &machine.heap[proto_entry_index]
        else {
            panic!("timeout prototype must be an ordinary object");
        };
        assert_eq!(*parent_proto, Some(machine.intrinsics.object_prototype));

        for method_name in ["ref", "unref", "hasRef"] {
            let key = PropertyKey::Named(machine.atoms.intern_str(method_name));
            let Some(Property::Data {
                value,
                writable,
                enumerable,
                configurable,
            }) = properties.get(&machine.shapes, &key)
            else {
                panic!("missing data property {method_name}");
            };
            assert!(writable);
            assert!(!enumerable);
            assert!(configurable);
            method_values.push(*value);
        }
    }
    for value in method_values {
        assert!(!machine.is_constructor(value).unwrap());
    }

    let ref_fn = machine.get_named_property(handle, "ref").unwrap();
    let unref_fn = machine.get_named_property(handle, "unref").unwrap();
    let has_ref_fn = machine.get_named_property(handle, "hasRef").unwrap();

    assert_eq!(
        machine.call_value(has_ref_fn, handle, &[]).unwrap(),
        Value::TRUE
    );
    assert!(machine.has_pending_timers());
    assert!(machine.has_refed_timers());

    // Chaining and idempotence while pending.
    assert_eq!(machine.call_value(unref_fn, handle, &[]).unwrap(), handle);
    assert_eq!(
        machine.call_value(has_ref_fn, handle, &[]).unwrap(),
        Value::FALSE
    );
    assert!(machine.has_pending_timers());
    assert!(!machine.has_refed_timers());
    assert_eq!(machine.call_value(unref_fn, handle, &[]).unwrap(), handle);
    assert!(!machine.has_refed_timers());

    assert_eq!(machine.call_value(ref_fn, handle, &[]).unwrap(), handle);
    assert_eq!(
        machine.call_value(has_ref_fn, handle, &[]).unwrap(),
        Value::TRUE
    );
    assert!(machine.has_refed_timers());

    // Nullish receivers throw TypeError; non-Timeout objects behave like Node's
    // `t.unref.bind({})` compatibility path; primitive receiver throws on `ref`.
    for method in [ref_fn, unref_fn, has_ref_fn] {
        for bad_this in [Value::UNDEFINED, Value::NULL] {
            let err = machine.call_value(method, bad_this, &[]).unwrap_err();
            assert!(matches!(
                err,
                EvalFailure::Throw(ThrowOrigin::TypeError { .. })
            ));
        }
    }
    let prim_ref_err = machine
        .call_value(ref_fn, Value::int32(42), &[])
        .unwrap_err();
    assert!(matches!(
        prim_ref_err,
        EvalFailure::Throw(ThrowOrigin::TypeError { .. })
    ));
    assert_eq!(
        machine.call_value(unref_fn, Value::int32(42), &[]).unwrap(),
        Value::int32(42)
    );
    assert_eq!(
        machine
            .call_value(has_ref_fn, Value::int32(42), &[])
            .unwrap(),
        Value::UNDEFINED
    );

    let obj_proto = machine.intrinsics.object_prototype;
    let plain_obj =
        crate::intrinsics::builtins::ordinary_runtime(&mut machine, Some(obj_proto)).unwrap();
    assert_eq!(
        machine.call_value(unref_fn, plain_obj, &[]).unwrap(),
        plain_obj
    );
    assert_eq!(
        machine.call_value(has_ref_fn, plain_obj, &[]).unwrap(),
        Value::UNDEFINED
    );
    assert_eq!(
        machine.call_value(ref_fn, plain_obj, &[]).unwrap(),
        plain_obj
    );

    // Stale generation handle cannot mutate a live timer's refed state.
    let stale_handle = machine
        .allocate(HeapEntry::Timeout {
            id: 1,
            generation: 999,
            properties: PropertyMap::default(),
            prototype: Some(timeout_proto),
            extensible: true,
        })
        .unwrap();
    machine.call_value(unref_fn, stale_handle, &[]).unwrap();
    assert!(
        machine.has_refed_timers(),
        "stale handle must not unref active timer generation"
    );

    // After clearTimeout, ref()/unref()/hasRef() mutate the handle's boolean
    // without resurrecting the cleared timer.
    machine.call_value(unref_fn, handle, &[]).unwrap();
    machine
        .call_value(clear_timeout, Value::UNDEFINED, &[handle])
        .unwrap();
    assert!(!machine.has_pending_timers());
    assert!(!machine.has_refed_timers());
    assert_eq!(
        machine.call_value(has_ref_fn, handle, &[]).unwrap(),
        Value::FALSE
    );
    assert_eq!(machine.call_value(ref_fn, handle, &[]).unwrap(), handle);
    assert_eq!(
        machine.call_value(has_ref_fn, handle, &[]).unwrap(),
        Value::TRUE
    );
    assert!(!machine.has_pending_timers());
    assert!(!machine.has_refed_timers());
}

#[test]
fn unrefed_timers_fire_while_loop_is_alive_and_interval_self_unref_reaches_quiescence() {
    let program = trivial_program();
    let mut host = TimerHost::default();
    let shared = host.provider.state.clone();
    let mut machine = Machine::new(&program, &mut host, Limits::default());
    machine.frames.clear();
    machine.live_registers = 0;

    let set_timeout = machine.intrinsics.global("setTimeout").unwrap();
    let set_interval = machine.intrinsics.global("setInterval").unwrap();
    let write_cb = install_test_fn(&mut machine, "writeTag", write_tag_cb);
    let interval_cb = install_test_fn(&mut machine, "selfUnref", self_unref_after_two_ticks_cb);

    let tag_short_unref = machine
        .allocate(HeapEntry::String(EcmaString::encode("U")))
        .unwrap();
    let tag_long_unref = machine
        .allocate(HeapEntry::String(EcmaString::encode("NEVER")))
        .unwrap();

    // Timer 1: 2ms unrefed timeout (should fire while interval is still refed).
    let short_unref = machine
        .call_value(
            set_timeout,
            Value::UNDEFINED,
            &[write_cb, Value::int32(2), tag_short_unref],
        )
        .unwrap();
    let unref_fn = machine.get_named_property(short_unref, "unref").unwrap();
    machine.call_value(unref_fn, short_unref, &[]).unwrap();

    // Timer 2: 5ms refed interval that calls `this.unref()` on its second tick.
    let interval = machine
        .call_value(
            set_interval,
            Value::UNDEFINED,
            &[interval_cb, Value::int32(5)],
        )
        .unwrap();

    // Timer 3: 5000ms unrefed timeout (must not block quiescence once interval unrefs).
    let long_unref = machine
        .call_value(
            set_timeout,
            Value::UNDEFINED,
            &[write_cb, Value::int32(5_000), tag_long_unref],
        )
        .unwrap();
    machine.call_value(unref_fn, long_unref, &[]).unwrap();

    {
        let mut state = shared.borrow_mut();
        state.reports.push_back(TimerWakeup {
            id: 1,
            deadline_ms: 2,
        });
        state.reports.push_back(TimerWakeup {
            id: 2,
            deadline_ms: 5,
        });
        state.reports.push_back(TimerWakeup {
            id: 2,
            deadline_ms: 10,
        });
    }

    machine.run_to_quiescence().unwrap();

    let has_ref_fn = machine.get_named_property(interval, "hasRef").unwrap();
    assert_eq!(
        machine.call_value(has_ref_fn, interval, &[]).unwrap(),
        Value::FALSE
    );
    // Interval re-armed with `refed = false` and long_unref remained unrefed:
    // both are still pending in `machine.timers`, yet `has_refed_timers()` is false.
    assert!(machine.has_pending_timers());
    assert!(!machine.has_refed_timers());

    assert_eq!(host.stdout, b"UTT");
    assert_eq!(shared.borrow().wait_calls, 3);
}

#[test]
fn unrefed_only_program_exits_without_waiting_and_cancels_provider_across_all_backends() {
    let program = unrefed_only_program();

    // 1. Bytecode interpreter (`Machine::run`)
    let mut vm_host = TimerHost::default();
    let vm_shared = vm_host.provider.state.clone();
    Machine::new(&program, &mut vm_host, Limits::default())
        .run()
        .expect("vm exits immediately when only unrefed timers exist");
    assert!(vm_host.stdout.is_empty());
    assert_eq!(vm_shared.borrow().wait_calls, 0);
    assert!(!vm_shared.borrow().live.contains_key(&1));
    assert_eq!(vm_shared.borrow().cancelled, vec![1]);

    // 2. Reference native engine (`NativeEngine::run`)
    let mut ref_host = TimerHost::default();
    let ref_shared = ref_host.provider.state.clone();
    NativeEngine::new(&program, &NoEntries, &mut ref_host, Limits::default())
        .run()
        .expect("reference native exits immediately when only unrefed timers exist");
    assert!(ref_host.stdout.is_empty());
    assert_eq!(ref_shared.borrow().wait_calls, 0);
    assert!(!ref_shared.borrow().live.contains_key(&1));
    assert_eq!(ref_shared.borrow().cancelled, vec![1]);

    // 3. Linked AOT engine (`NativeEngine::run_linked`)
    let trivial = trivial_program();
    let mut linked_host = TimerHost::default();
    let linked_shared = linked_host.provider.state.clone();
    {
        let entries = StubLinkedEntries {
            program_bytes: trivial.encode(),
            invoked: Cell::new(false),
        };
        let mut linked = NativeEngine::build(
            &trivial,
            &entries,
            &mut linked_host,
            Limits::default(),
            Backend::Linked,
            CancellationToken::new(),
        );
        {
            let mut machine = linked.machine.borrow_mut();
            let set_timeout = machine.intrinsics.global("setTimeout").unwrap();
            let cb = install_test_fn(&mut machine, "noop", noop_cb);
            let handle = machine
                .call_value(set_timeout, Value::UNDEFINED, &[cb, Value::int32(5_000)])
                .unwrap();
            let unref_fn = machine.get_named_property(handle, "unref").unwrap();
            machine.call_value(unref_fn, handle, &[]).unwrap();
        }
        linked
            .run_linked()
            .expect("linked AOT exits immediately when only unrefed timers exist");
        assert!(entries.invoked.get());
    }
    assert!(linked_host.stdout.is_empty());
    assert_eq!(linked_shared.borrow().wait_calls, 0);
    assert!(!linked_shared.borrow().live.contains_key(&1));
    assert_eq!(linked_shared.borrow().cancelled, vec![1]);
}

#[test]
fn top_level_await_with_only_unrefed_timer_stalls_immediately_and_cancels_provider() {
    let code = Module::new(
        vec![
            Constant::String(EcmaString::encode("root")),
            Constant::String(EcmaString::encode("pendingPromise")),
        ],
        vec![Function::new(
            None,
            0,
            0,
            2,
            FunctionFlags {
                is_async: true,
                ..FunctionFlags::default()
            },
            vec![
                Instruction::LoadGlobal {
                    dst: Register::new(0),
                    name: ConstantId::new(1),
                },
                Instruction::Await {
                    dst: Register::new(1),
                    src: Register::new(0),
                    resume: Pc::new(2),
                },
                Instruction::Halt,
            ],
            Vec::new(),
        )],
        FunctionId::new(0),
    )
    .verify()
    .expect("verified async module");
    let program = Program::link(
        vec![ProgramModule {
            name: ConstantId::new(0),
            code,
            edges: Vec::new(),
            bindings: Vec::new(),
            exports: Vec::new(),
        }],
        ModuleId::new(0),
    )
    .expect("linked async program");

    let mut host = TimerHost::default();
    let shared = host.provider.state.clone();
    let mut machine = Machine::new(&program, &mut host, Limits::default());
    let unsettled = machine.create_promise().unwrap();
    machine.test_set_global("pendingPromise", unsettled);
    let set_timeout = machine.intrinsics.global("setTimeout").unwrap();
    let cb = install_test_fn(&mut machine, "noop", noop_cb);
    let handle = machine
        .call_value(set_timeout, Value::UNDEFINED, &[cb, Value::int32(5_000)])
        .unwrap();
    let unref_fn = machine.get_named_property(handle, "unref").unwrap();
    machine.call_value(unref_fn, handle, &[]).unwrap();

    let err = machine
        .run()
        .expect_err("unrefed timer must not keep stalled top-level await alive");
    assert!(matches!(
        err.kind,
        RuntimeErrorKind::ModuleEvaluationStalled { .. }
    ));
    assert_eq!(shared.borrow().wait_calls, 0);
    assert_eq!(shared.borrow().cancelled, vec![1]);

    // Linked AOT parity on stalled top-level await with an unrefed timer.
    let mut linked_host = TimerHost::default();
    let linked_shared = linked_host.provider.state.clone();
    {
        let entries = StubLinkedEntries {
            program_bytes: program.encode(),
            invoked: Cell::new(false),
        };
        let mut linked = NativeEngine::build(
            &program,
            &entries,
            &mut linked_host,
            Limits::default(),
            Backend::Linked,
            CancellationToken::new(),
        );
        {
            let mut m = linked.machine.borrow_mut();
            let unsettled = m.create_promise().unwrap();
            m.test_set_global("pendingPromise", unsettled);
            let set_timeout = m.intrinsics.global("setTimeout").unwrap();
            let cb = install_test_fn(&mut m, "noop", noop_cb);
            let handle = m
                .call_value(set_timeout, Value::UNDEFINED, &[cb, Value::int32(5_000)])
                .unwrap();
            let unref_fn = m.get_named_property(handle, "unref").unwrap();
            m.call_value(unref_fn, handle, &[]).unwrap();
        }
        let linked_err = linked
            .run_linked()
            .expect_err("linked AOT stalled top-level await fails immediately");
        assert!(matches!(
            linked_err,
            NativeError::Runtime(ref e)
                if matches!(e.kind, RuntimeErrorKind::ModuleEvaluationStalled { .. })
        ));
    }
    assert_eq!(linked_shared.borrow().wait_calls, 0);
    assert_eq!(linked_shared.borrow().cancelled, vec![1]);
}

#[test]
fn ready_timer_batch_runs_due_unrefed_sibling_without_running_newly_armed_unrefed_timer() {
    let program = trivial_program();
    let mut host = TimerHost::default();
    let shared = host.provider.state.clone();
    let mut machine = Machine::new(&program, &mut host, Limits::default());

    let set_timeout = machine.intrinsics.global("setTimeout").unwrap();
    let queue_microtask = machine.intrinsics.global("queueMicrotask").unwrap();
    fn append_digit(machine: &mut Machine<'_, TimerHost>, digit: u8) {
        machine.host.write_stdout(&[b'0' + digit]);
    }
    fn microtask_two(
        machine: &mut Machine<'_, TimerHost>,
        _this: Value,
        _args: &[Value],
        _constructing: bool,
    ) -> Result<BuiltinOutcome, EvalFailure> {
        append_digit(machine, 2);
        Ok(BuiltinOutcome::Value(Value::UNDEFINED))
    }
    fn nested_unref_nine(
        machine: &mut Machine<'_, TimerHost>,
        _this: Value,
        _args: &[Value],
        _constructing: bool,
    ) -> Result<BuiltinOutcome, EvalFailure> {
        append_digit(machine, 9);
        Ok(BuiltinOutcome::Value(Value::UNDEFINED))
    }
    fn first_refed_one(
        machine: &mut Machine<'_, TimerHost>,
        _this: Value,
        _args: &[Value],
        _constructing: bool,
    ) -> Result<BuiltinOutcome, EvalFailure> {
        append_digit(machine, 1);
        let global = machine.global_object;
        let qm = machine.get_named_property(global, "__qm")?;
        let mt = machine.get_named_property(global, "__mt2")?;
        machine.call_value(qm, Value::UNDEFINED, &[mt])?;
        let st = machine.intrinsics.global("setTimeout").unwrap();
        let nested_cb = machine.get_named_property(global, "__nested9")?;
        let nested_handle =
            machine.call_value(st, Value::UNDEFINED, &[nested_cb, Value::int32(1)])?;
        let unref_fn = machine.get_named_property(nested_handle, "unref")?;
        machine.call_value(unref_fn, nested_handle, &[])?;
        Ok(BuiltinOutcome::Value(Value::UNDEFINED))
    }
    fn second_unrefed_three(
        machine: &mut Machine<'_, TimerHost>,
        _this: Value,
        _args: &[Value],
        _constructing: bool,
    ) -> Result<BuiltinOutcome, EvalFailure> {
        append_digit(machine, 3);
        Ok(BuiltinOutcome::Value(Value::UNDEFINED))
    }

    let mt2 = install_test_fn(&mut machine, "mt2", microtask_two);
    let nested9 = install_test_fn(&mut machine, "nested9", nested_unref_nine);
    let cb1 = install_test_fn(&mut machine, "cb1", first_refed_one);
    let cb3 = install_test_fn(&mut machine, "cb3", second_unrefed_three);
    machine.test_set_global("__qm", queue_microtask);
    machine.test_set_global("__mt2", mt2);
    machine.test_set_global("__nested9", nested9);

    let _h1 = machine
        .call_value(set_timeout, Value::UNDEFINED, &[cb1, Value::int32(20)])
        .unwrap();
    let h2 = machine
        .call_value(set_timeout, Value::UNDEFINED, &[cb3, Value::int32(20)])
        .unwrap();
    let unref_fn = machine.get_named_property(h2, "unref").unwrap();
    machine.call_value(unref_fn, h2, &[]).unwrap();

    // Both id 1 (refed) and id 2 (unrefed) expire at deadline 20 ms.
    shared.borrow_mut().reports.push_back(TimerWakeup {
        id: 1,
        deadline_ms: 20,
    });
    shared.borrow_mut().reports.push_back(TimerWakeup {
        id: 2,
        deadline_ms: 20,
    });

    machine.run().unwrap();
    // Order: refed cb1 (1) -> microtask (2) -> same-batch unrefed cb3 (3);
    // nested unrefed id 3 (9) was armed inside cb1 so it waits for the next turn
    // and is cancelled on exit rather than keeping the loop alive.
    assert_eq!(host.stdout, b"123");
    assert_eq!(shared.borrow().cancelled, vec![3]);
}

#[test]
fn proxy_wrapped_timeout_forwards_ref_unref_has_ref_and_clear_timeout() {
    let program = trivial_program();
    let mut host = TimerHost::default();
    let shared = host.provider.state.clone();
    let mut machine = Machine::new(&program, &mut host, Limits::default());

    let set_timeout = machine.intrinsics.global("setTimeout").unwrap();
    let clear_timeout = machine.intrinsics.global("clearTimeout").unwrap();
    let proxy_ctor = machine.intrinsics.global("Proxy").unwrap();
    let revocable_fn = machine.get_named_property(proxy_ctor, "revocable").unwrap();
    let cb = install_test_fn(&mut machine, "noop", noop_cb);

    let target = machine
        .call_value(set_timeout, Value::UNDEFINED, &[cb, Value::int32(60_000)])
        .unwrap();
    let empty_handler = machine
        .allocate(HeapEntry::Object {
            properties: PropertyMap::default(),
            prototype: Some(machine.intrinsics.object_prototype),
            boxed_primitive: None,
            extensible: true,
        })
        .unwrap();
    let proxy = machine
        .construct_value(proxy_ctor, &[target, empty_handler])
        .unwrap();
    let nested_proxy = machine
        .construct_value(proxy_ctor, &[proxy, empty_handler])
        .unwrap();

    // `nested_proxy.unref()` returns `nested_proxy` and unrefs the underlying timer.
    let unref_fn = machine.get_named_property(nested_proxy, "unref").unwrap();
    let unref_ret = machine.call_value(unref_fn, nested_proxy, &[]).unwrap();
    assert_eq!(unref_ret, nested_proxy);

    let has_ref_fn = machine.get_named_property(proxy, "hasRef").unwrap();
    assert_eq!(
        machine.call_value(has_ref_fn, proxy, &[]).unwrap(),
        Value::FALSE
    );
    assert_eq!(
        machine.call_value(has_ref_fn, target, &[]).unwrap(),
        Value::FALSE
    );
    assert!(!machine.has_refed_timers());

    // `proxy.ref()` re-refs the underlying timer and returns `proxy`.
    let ref_fn = machine.get_named_property(proxy, "ref").unwrap();
    let ref_ret = machine.call_value(ref_fn, proxy, &[]).unwrap();
    assert_eq!(ref_ret, proxy);
    assert_eq!(
        machine.call_value(has_ref_fn, target, &[]).unwrap(),
        Value::TRUE
    );
    assert!(machine.has_refed_timers());

    // `clearTimeout(proxy)` cancels the underlying live timer.
    machine
        .call_value(clear_timeout, Value::UNDEFINED, &[proxy])
        .unwrap();
    assert!(!machine.has_pending_timers());
    assert_eq!(shared.borrow().cancelled, vec![1]);

    // A second proxied timer unrefed through `proxy.unref()` lets `machine.run()` exit immediately.
    let target2 = machine
        .call_value(set_timeout, Value::UNDEFINED, &[cb, Value::int32(60_000)])
        .unwrap();
    let proxy2 = machine
        .construct_value(proxy_ctor, &[target2, empty_handler])
        .unwrap();
    let unref2 = machine.get_named_property(proxy2, "unref").unwrap();
    machine.call_value(unref2, proxy2, &[]).unwrap();

    // Revoked proxy throws TypeError across `ref`, `unref`, `hasRef`, and `clearTimeout`.
    let revocable = machine
        .call_value(revocable_fn, proxy_ctor, &[target2, empty_handler])
        .unwrap();
    let revoked_proxy = machine.get_named_property(revocable, "proxy").unwrap();
    let revoke = machine.get_named_property(revocable, "revoke").unwrap();
    machine.call_value(revoke, Value::UNDEFINED, &[]).unwrap();
    for method in [ref_fn, unref_fn, has_ref_fn] {
        let err = machine
            .call_value(method, revoked_proxy, &[])
            .expect_err("revoked proxy receiver must throw TypeError");
        assert!(matches!(
            err,
            EvalFailure::Throw(ThrowOrigin::TypeError { .. })
        ));
    }
    let clear_err = machine
        .call_value(clear_timeout, Value::UNDEFINED, &[revoked_proxy])
        .expect_err("clearTimeout on revoked proxy must throw TypeError");
    assert!(matches!(
        clear_err,
        EvalFailure::Throw(ThrowOrigin::TypeError { .. })
    ));

    machine.run().unwrap();
    assert_eq!(shared.borrow().wait_calls, 0);
    assert_eq!(shared.borrow().cancelled, vec![1, 2]);
}
