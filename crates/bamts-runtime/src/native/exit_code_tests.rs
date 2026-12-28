use std::cell::Cell;

use bamts_bytecode::{
    Constant, ConstantId, EcmaString, Function, FunctionFlags, FunctionId, Instruction, Module,
    ModuleId, Program, ProgramModule, Register,
};
use bamts_native::{AbiError, Completion, CompletionTag, NativeEntryTable, ShadowFrame, Value};

use crate::{HeapEntry, Host, Limits, Machine};

use super::{Backend, NativeEngine};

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
struct RecordingHost {
    stdout: Vec<u8>,
}

impl Host for RecordingHost {
    fn write_stdout(&mut self, bytes: &[u8]) {
        self.stdout.extend_from_slice(bytes);
    }
}

#[test]
fn process_exit_code_and_linked_exit_quiescence_match_across_backends() {
    let code = Module::new(
        vec![
            Constant::String(EcmaString::encode("root")),
            Constant::String(EcmaString::encode("process")),
            Constant::String(EcmaString::encode("exitCode")),
            Constant::Int32(29),
        ],
        vec![Function::new(
            None,
            0,
            0,
            3,
            FunctionFlags::default(),
            vec![
                Instruction::LoadGlobal {
                    dst: Register::new(0),
                    name: ConstantId::new(1),
                },
                Instruction::LoadConst {
                    dst: Register::new(1),
                    constant: ConstantId::new(2),
                },
                Instruction::LoadConst {
                    dst: Register::new(2),
                    constant: ConstantId::new(3),
                },
                Instruction::SetProperty {
                    object: Register::new(0),
                    key: Register::new(1),
                    value: Register::new(2),
                },
                Instruction::Halt,
            ],
            Vec::new(),
        )],
        FunctionId::new(0),
    )
    .verify()
    .expect("verified exitCode module");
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
    .expect("linked exitCode program");

    let mut vm_host = RecordingHost::default();
    let vm_exec = Machine::new(&program, &mut vm_host, Limits::default())
        .run()
        .expect("vm normal completion");
    assert_eq!(vm_exec.outcome.exit_code, 29);

    let mut ref_host = RecordingHost::default();
    let ref_exec = NativeEngine::new(&program, &NoEntries, &mut ref_host, Limits::default())
        .run()
        .expect("reference native normal completion");
    assert_eq!(ref_exec.outcome.exit_code, 29);

    // Linked AOT normal completion propagates `process.exitCode` set via the JS accessor.
    let mut linked_normal_host = RecordingHost::default();
    let linked_normal = {
        let entries = StubLinkedEntries {
            program_bytes: program.encode(),
            invoked: Cell::new(false),
        };
        let mut linked = NativeEngine::build(
            &program,
            &entries,
            &mut linked_normal_host,
            Limits::default(),
            Backend::Linked,
            bamts_cancel::CancellationToken::new(),
        );
        {
            let mut machine = linked.machine.borrow_mut();
            let process = machine.intrinsics.global("process").unwrap();
            let reflect = machine.intrinsics.global("Reflect").unwrap();
            let set_fn = machine.get_named_property(reflect, "set").unwrap();
            let key = machine
                .allocate(HeapEntry::String(EcmaString::encode("exitCode")))
                .unwrap();
            machine
                .call_value(set_fn, reflect, &[process, key, Value::int32(31)])
                .unwrap();
        }
        linked
            .run_linked()
            .expect("linked normal completion propagates exitCode")
    };
    assert_eq!(linked_normal.exit_code, 31);

    // Linked AOT `process.exit()` with no argument inherits `process.exitCode` and halts remaining ticks.
    let mut linked_exit_host = RecordingHost::default();
    let linked_exit = {
        let entries = StubLinkedEntries {
            program_bytes: program.encode(),
            invoked: Cell::new(false),
        };
        let mut linked = NativeEngine::build(
            &program,
            &entries,
            &mut linked_exit_host,
            Limits::default(),
            Backend::Linked,
            bamts_cancel::CancellationToken::new(),
        );
        {
            let mut machine = linked.machine.borrow_mut();
            let process = machine.intrinsics.global("process").unwrap();
            let reflect = machine.intrinsics.global("Reflect").unwrap();
            let set_fn = machine.get_named_property(reflect, "set").unwrap();
            let key = machine
                .allocate(HeapEntry::String(EcmaString::encode("exitCode")))
                .unwrap();
            machine
                .call_value(set_fn, reflect, &[process, key, Value::int32(37)])
                .unwrap();
            let next_tick = machine.get_named_property(process, "nextTick").unwrap();
            let exit_fn = machine.get_named_property(process, "exit").unwrap();
            let console = machine.intrinsics.global("console").unwrap();
            let log_fn = machine.get_named_property(console, "log").unwrap();
            let msg = machine
                .allocate(HeapEntry::String(EcmaString::encode("after-exit")))
                .unwrap();
            machine.call_value(next_tick, process, &[exit_fn]).unwrap();
            machine
                .call_value(next_tick, process, &[log_fn, msg])
                .unwrap();
        }
        linked
            .run_linked()
            .expect("linked process.exit short-circuits remaining ticks")
    };
    assert_eq!(linked_exit.exit_code, 37);
    assert!(linked_exit_host.stdout.is_empty());
}
