#![cfg(feature = "host-jit")]

use std::collections::BTreeSet;

use bamts_bytecode::{
    AccessorKind, BinaryOp, Constant, ConstantId, EcmaString, ExceptionHandler, Function,
    FunctionFlags, FunctionId, Instruction, IntrinsicErrorKind, Module, ModuleId, NumberBits, Pc,
    Program, ProgramModule, Register, UnaryOp, Verified,
};
use bamts_codegen::helpers::{
    HelperDemand, ISA_REPRESENTATIVES, STRUCTURAL_HELPERS, helper_demand, verify_helper_coverage,
};
use bamts_codegen::{JitProgram, compile_jit, compile_jit_with_failing_guards};
use bamts_native::tiering::{
    DeoptReason, OsrEntry, Tier, TierTransition, TieringState, WarmupPolicy,
    verify_tiering_contract,
};
use bamts_native::{Completion, CompletionTag, NativeEntryTable, ShadowFrame, Value};
use bamts_runtime::{
    CancellationToken, Host, Limits, NativeError, RuntimeError, RuntimeErrorKind, TieredRunReport,
    UnitTieringSummary, run as run_interpreter, run_linked_program, run_linked_program_tiered,
};

#[derive(Default)]
struct RecordingHost {
    stdout: Vec<u8>,
}

impl Host for RecordingHost {
    fn write_stdout(&mut self, bytes: &[u8]) {
        self.stdout.extend_from_slice(bytes);
    }
}

#[derive(Debug, Eq, PartialEq)]
enum Observable {
    Normal { stdout: Vec<u8>, exit_code: i32 },
    Abrupt(RuntimeError),
}

fn function(register_count: u32, code: Vec<Instruction>) -> Function {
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

fn program(
    constants: Vec<Constant>,
    register_count: u32,
    code: Vec<Instruction>,
) -> Program<Verified> {
    let module = ProgramModule {
        name: ConstantId::new(0),
        code: Module::new(
            constants,
            vec![function(register_count, code)],
            FunctionId::new(0),
        )
        .verify()
        .expect("stress fixture must verify"),
        edges: Vec::new(),
        bindings: Vec::new(),
        exports: Vec::new(),
    };
    Program::link(vec![module], ModuleId::new(0)).expect("stress fixture must link")
}

fn interpreter(program: &Program<Verified>, limits: &Limits) -> Observable {
    let mut host = RecordingHost::default();
    match run_interpreter(program, &mut host, limits) {
        Ok(outcome) => Observable::Normal {
            stdout: host.stdout,
            exit_code: outcome.exit_code,
        },
        Err(error) => Observable::Abrupt(error),
    }
}

fn jit(program: &Program<Verified>, limits: &Limits) -> Observable {
    let compiled = compile_jit(program).expect("stress fixture must compile to native code");
    assert_eq!(
        compiled.program_bytes(),
        program.encode(),
        "a published JIT artifact must remain bound to the exact verified program",
    );
    let mut host = RecordingHost::default();
    match run_linked_program(program, &compiled, &mut host, limits) {
        Ok(outcome) => Observable::Normal {
            stdout: host.stdout,
            exit_code: outcome.exit_code,
        },
        Err(NativeError::Runtime(error)) => Observable::Abrupt(error),
        Err(error) => panic!("native-only failure without interpreter analogue: {error:?}"),
    }
}

fn assert_differential(name: &str, program: &Program<Verified>, limits: &Limits) {
    let expected = interpreter(program, limits);
    let actual = jit(program, limits);
    assert_eq!(actual, expected, "interpreter/JIT mismatch in {name}");
}

fn reg(index: u32) -> Register {
    Register::new(index)
}

fn cid(index: u32) -> ConstantId {
    ConstantId::new(index)
}

/// Emits one observable value through the real `print` host builtin. The
/// computation before this suffix is therefore visible on both execution paths.
fn print_value(value: Register, scratch: u32) -> Vec<Instruction> {
    vec![
        Instruction::LoadGlobal {
            dst: reg(scratch),
            name: cid(1),
        },
        Instruction::CreateArray {
            dst: reg(scratch + 1),
        },
        Instruction::ArrayPush {
            array: reg(scratch + 1),
            value,
        },
        Instruction::LoadConst {
            dst: reg(scratch + 2),
            constant: cid(2),
        },
        Instruction::Call {
            dst: reg(scratch + 3),
            callee: reg(scratch),
            this_value: reg(scratch + 2),
            arguments: reg(scratch + 1),
        },
    ]
}

fn print_suffix(value: Register, scratch: u32) -> Vec<Instruction> {
    let mut code = print_value(value, scratch);
    code.push(Instruction::Halt);
    code
}

fn arithmetic_program(left: i32, right: i32, op: BinaryOp) -> Program<Verified> {
    let mut code = vec![
        Instruction::LoadConst {
            dst: reg(0),
            constant: cid(3),
        },
        Instruction::LoadConst {
            dst: reg(1),
            constant: cid(4),
        },
        Instruction::Binary {
            dst: reg(2),
            op,
            left: reg(0),
            right: reg(1),
        },
    ];
    code.extend(print_suffix(reg(2), 3));
    program(
        vec![
            Constant::String(EcmaString::encode("entry")),
            Constant::String(EcmaString::encode("print")),
            Constant::Undefined,
            Constant::Int32(left),
            Constant::Int32(right),
        ],
        7,
        code,
    )
}

#[derive(Clone, Copy)]
struct Lcg(u64);

impl Lcg {
    fn next(&mut self) -> u32 {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        (self.0 >> 32) as u32
    }

    fn operand(&mut self) -> i32 {
        (self.next() % 2_001) as i32 - 1_000
    }
}

#[test]
fn every_classified_opcode_and_helper_is_accounted_for() {
    verify_helper_coverage().expect("the landed helper classifier must cover the complete ISA");

    let mut helpers = BTreeSet::new();
    for helper in STRUCTURAL_HELPERS {
        helpers.insert(helper.external_index());
    }
    for instruction in ISA_REPRESENTATIVES {
        match helper_demand(instruction) {
            HelperDemand::Inline => {}
            HelperDemand::Call(helper) => {
                helpers.insert(helper.external_index());
            }
            HelperDemand::Missing { name, contract } => {
                panic!("classified opcode still lacks real helper {name}: {contract}")
            }
        }
    }

    let expected: BTreeSet<_> = (0..bamts_native::HELPER_COUNT).collect();
    assert_eq!(helpers, expected, "every runtime helper must be reachable");
    assert_eq!(ISA_REPRESENTATIVES.len(), 60, "append-only ISA changed");
    assert_eq!(helpers.len(), 57, "runtime helper namespace changed");
}

#[test]
fn deterministic_seeded_arithmetic_matches_interpreter() {
    const SEEDS: [u64; 8] = [
        0,
        1,
        0x5eed,
        0xdead_beef,
        0x0123_4567_89ab_cdef,
        0x8000_0000_0000_0000,
        u64::MAX - 1,
        u64::MAX,
    ];
    const OPS: [BinaryOp; 20] = [
        BinaryOp::Add,
        BinaryOp::Subtract,
        BinaryOp::Multiply,
        BinaryOp::Divide,
        BinaryOp::Remainder,
        BinaryOp::Exponent,
        BinaryOp::BitAnd,
        BinaryOp::BitOr,
        BinaryOp::BitXor,
        BinaryOp::ShiftLeft,
        BinaryOp::ShiftRight,
        BinaryOp::UnsignedShiftRight,
        BinaryOp::Equal,
        BinaryOp::NotEqual,
        BinaryOp::StrictEqual,
        BinaryOp::StrictNotEqual,
        BinaryOp::LessThan,
        BinaryOp::LessThanOrEqual,
        BinaryOp::GreaterThan,
        BinaryOp::GreaterThanOrEqual,
    ];

    for seed in SEEDS {
        let mut random = Lcg(seed);
        for (index, op) in OPS.into_iter().enumerate() {
            let left = random.operand();
            let mut right = random.operand();
            if matches!(op, BinaryOp::Divide | BinaryOp::Remainder) && right == 0 {
                right = 1;
            }
            let case = arithmetic_program(left, right, op);
            assert_differential(
                &format!("seed={seed:#018x}, operator={index}, operands=({left},{right})"),
                &case,
                &Limits::default(),
            );
            // A second compilation proves the corpus is deterministic and that
            // publication does not retain or patch the first executable image.
            assert_differential(
                &format!("repeat seed={seed:#018x}, operator={index}"),
                &case,
                &Limits::default(),
            );
        }
    }
}

#[test]
fn branches_moves_and_normal_completion_match_interpreter() {
    let mut code = vec![
        Instruction::LoadConst {
            dst: reg(0),
            constant: cid(3),
        },
        Instruction::Move {
            dst: reg(1),
            src: reg(0),
        },
        Instruction::JumpIfFalse {
            condition: reg(1),
            target: Pc::new(5),
        },
        Instruction::LoadConst {
            dst: reg(2),
            constant: cid(4),
        },
        Instruction::Jump { target: Pc::new(6) },
        Instruction::LoadConst {
            dst: reg(2),
            constant: cid(5),
        },
    ];
    code.extend(print_suffix(reg(2), 3));
    let case = program(
        vec![
            Constant::String(EcmaString::encode("entry")),
            Constant::String(EcmaString::encode("print")),
            Constant::Undefined,
            Constant::Boolean(true),
            Constant::Int32(11),
            Constant::Int32(99),
        ],
        7,
        code,
    );
    assert_differential("branch/move/normal", &case, &Limits::default());
}

#[test]
fn abrupt_throw_and_fuel_deopt_match_interpreter() {
    let thrown = program(
        vec![
            Constant::String(EcmaString::encode("entry")),
            Constant::Int32(0x2a),
        ],
        1,
        vec![
            Instruction::LoadConst {
                dst: reg(0),
                constant: cid(1),
            },
            Instruction::Throw { value: reg(0) },
        ],
    );
    assert_differential("uncaught throw", &thrown, &Limits::default());

    let spin = program(
        vec![Constant::String(EcmaString::encode("entry"))],
        0,
        vec![Instruction::Jump { target: Pc::new(0) }],
    );
    assert_differential(
        "fuel deopt",
        &spin,
        &Limits {
            fuel: 31,
            ..Limits::default()
        },
    );
}

#[test]
fn osr_deopt_and_cancellation_are_exact_and_terminal() {
    verify_tiering_contract().expect("landed tiering contract must pass");
    let policy = WarmupPolicy {
        baseline_invocations: 3,
        optimized_invocations: 5,
        osr_back_edges: 4,
        deopt_budget: 2,
    };

    let mut warm = TieringState::new(policy).expect("valid stress policy");
    assert_eq!(warm.observe_invocation(), None);
    assert_eq!(warm.observe_invocation(), None);
    assert_eq!(
        warm.observe_invocation(),
        Some(TierTransition {
            from: Tier::Interpreter,
            to: Tier::Baseline,
        })
    );
    assert_eq!(warm.observe_invocation(), None);
    assert_eq!(
        warm.observe_invocation(),
        Some(TierTransition {
            from: Tier::Baseline,
            to: Tier::Optimized,
        })
    );

    let mut osr = TieringState::new(policy).expect("valid stress policy");
    for _ in 0..policy.osr_back_edges - 1 {
        assert_eq!(osr.observe_back_edge(Pc::new(2), Pc::new(9)), None);
    }
    assert_eq!(
        osr.observe_back_edge(Pc::new(2), Pc::new(9)),
        Some(OsrEntry { pc: Pc::new(2) })
    );
    assert_eq!(
        osr.observe_back_edge(Pc::new(9), Pc::new(2)),
        None,
        "forward edges must never become OSR entries"
    );

    assert_eq!(warm.record_deopt(DeoptReason::Panic), Tier::Interpreter);
    assert!(!warm.is_pinned());
    assert_eq!(
        warm.record_deopt(DeoptReason::InvalidRegister),
        Tier::Interpreter
    );
    assert!(warm.is_pinned());
    for _ in 0..policy.optimized_invocations {
        assert_eq!(warm.observe_invocation(), None);
    }

    let mut cancelled = TieringState::new(policy).expect("valid stress policy");
    cancelled.cancel();
    cancelled.cancel();
    assert!(cancelled.is_cancelled());
    assert_eq!(cancelled.observe_invocation(), None);
    assert_eq!(cancelled.observe_back_edge(Pc::new(0), Pc::new(1)), None);
    assert_eq!(
        cancelled.record_deopt(DeoptReason::Panic),
        Tier::Interpreter
    );
    assert!(!cancelled.is_pinned());
}

#[test]
fn executable_publication_is_repeatable_and_program_bound() {
    // `compile_jit` cannot construct `JitProgram` until the private W^X handle
    // has sealed every mapping and minted its FinalizedMemory receipt. Repeated
    // compile/run/drop cycles exercise the public consequence without exposing
    // writable pages or raw entry pointers to this integration test.
    for seed in 0..32 {
        let case = arithmetic_program(seed, seed.wrapping_mul(17), BinaryOp::BitXor);
        let expected = interpreter(&case, &Limits::default());
        for generation in 0..3 {
            let actual = jit(&case, &Limits::default());
            assert_eq!(
                actual, expected,
                "W^X publication changed result at seed {seed}, generation {generation}"
            );
        }
    }
}
fn tiered(
    program: &Program<Verified>,
    limits: &Limits,
    policy: WarmupPolicy,
) -> (Observable, TieredRunReport) {
    let compiled = compile_jit(program).expect("stress fixture must compile to native code");
    tiered_on(&compiled, program, limits, policy)
}

fn tiered_on(
    compiled: &JitProgram,
    program: &Program<Verified>,
    limits: &Limits,
    policy: WarmupPolicy,
) -> (Observable, TieredRunReport) {
    assert_eq!(
        compiled.program_bytes(),
        program.encode(),
        "a published JIT artifact must remain bound to the exact verified program",
    );
    let mut host = RecordingHost::default();
    let (outcome, report) = run_linked_program_tiered(
        program,
        compiled,
        &mut host,
        limits,
        policy,
        CancellationToken::new(),
    )
    .expect("tiered run links");
    let observable = match outcome {
        Ok(outcome) => Observable::Normal {
            stdout: host.stdout,
            exit_code: outcome.exit_code,
        },
        Err(NativeError::Runtime(error)) => Observable::Abrupt(error),
        Err(error) => panic!("native-only failure without interpreter analogue: {error:?}"),
    };
    (observable, report)
}

fn osr_only_policy() -> WarmupPolicy {
    WarmupPolicy {
        baseline_invocations: u32::MAX,
        optimized_invocations: u32::MAX,
        osr_back_edges: 2,
        deopt_budget: 8,
    }
}

fn entry_summary(report: &TieredRunReport) -> &UnitTieringSummary {
    report
        .units
        .iter()
        .find(|unit| unit.module == ModuleId::new(0) && unit.function == FunctionId::new(0))
        .expect("entry unit is reported")
}

fn loop_print_program(iterations: i32) -> Program<Verified> {
    let code = vec![
        Instruction::LoadGlobal {
            dst: reg(7),
            name: cid(1),
        },
        Instruction::LoadConst {
            dst: reg(0),
            constant: cid(3),
        },
        Instruction::LoadConst {
            dst: reg(1),
            constant: cid(4),
        },
        Instruction::LoadConst {
            dst: reg(2),
            constant: cid(5),
        },
        Instruction::Binary {
            dst: reg(3),
            op: BinaryOp::LessThan,
            left: reg(0),
            right: reg(1),
        },
        Instruction::JumpIfFalse {
            condition: reg(3),
            target: Pc::new(12),
        },
        Instruction::CreateArray { dst: reg(6) },
        Instruction::ArrayPush {
            array: reg(6),
            value: reg(0),
        },
        Instruction::LoadConst {
            dst: reg(9),
            constant: cid(2),
        },
        Instruction::Call {
            dst: reg(8),
            callee: reg(7),
            this_value: reg(9),
            arguments: reg(6),
        },
        Instruction::Binary {
            dst: reg(0),
            op: BinaryOp::Add,
            left: reg(0),
            right: reg(2),
        },
        Instruction::Jump { target: Pc::new(4) },
        Instruction::Halt,
    ];
    program(
        vec![
            Constant::String(EcmaString::encode("entry")),
            Constant::String(EcmaString::encode("print")),
            Constant::Undefined,
            Constant::Int32(0),
            Constant::Int32(iterations),
            Constant::Int32(1),
        ],
        10,
        code,
    )
}

fn loop_throw_program() -> Program<Verified> {
    let constants = vec![
        Constant::String(EcmaString::encode("entry")),
        Constant::String(EcmaString::encode("print")),
        Constant::Undefined,
        Constant::Int32(0),
        Constant::Int32(5),
        Constant::Int32(3),
        Constant::Int32(1),
        Constant::Int32(99),
    ];
    let entry = Function::new(
        None,
        0,
        0,
        10,
        FunctionFlags::default(),
        vec![
            Instruction::LoadGlobal {
                dst: reg(6),
                name: cid(1),
            },
            Instruction::CreateArray { dst: reg(0) },
            Instruction::CreateClosure {
                dst: reg(1),
                function: FunctionId::new(1),
                captures: reg(0),
            },
            Instruction::LoadConst {
                dst: reg(2),
                constant: cid(2),
            },
            Instruction::CreateArray { dst: reg(3) },
            Instruction::Call {
                dst: reg(4),
                callee: reg(1),
                this_value: reg(2),
                arguments: reg(3),
            },
            Instruction::Halt,
            Instruction::CreateArray { dst: reg(7) },
            Instruction::ArrayPush {
                array: reg(7),
                value: reg(5),
            },
            Instruction::LoadConst {
                dst: reg(8),
                constant: cid(2),
            },
            Instruction::Call {
                dst: reg(9),
                callee: reg(6),
                this_value: reg(8),
                arguments: reg(7),
            },
            Instruction::Halt,
        ],
        vec![bamts_bytecode::ExceptionHandler {
            start: Pc::new(5),
            end: Pc::new(6),
            handler: Pc::new(7),
            catch_register: reg(5),
        }],
    );
    let callee = Function::new(
        None,
        0,
        0,
        11,
        FunctionFlags::default(),
        vec![
            Instruction::LoadGlobal {
                dst: reg(7),
                name: cid(1),
            },
            Instruction::LoadConst {
                dst: reg(0),
                constant: cid(3),
            },
            Instruction::LoadConst {
                dst: reg(1),
                constant: cid(4),
            },
            Instruction::LoadConst {
                dst: reg(2),
                constant: cid(6),
            },
            Instruction::LoadConst {
                dst: reg(4),
                constant: cid(5),
            },
            Instruction::LoadConst {
                dst: reg(9),
                constant: cid(7),
            },
            Instruction::Binary {
                dst: reg(3),
                op: BinaryOp::LessThan,
                left: reg(0),
                right: reg(1),
            },
            Instruction::JumpIfFalse {
                condition: reg(3),
                target: Pc::new(17),
            },
            Instruction::Binary {
                dst: reg(5),
                op: BinaryOp::Equal,
                left: reg(0),
                right: reg(4),
            },
            Instruction::JumpIfTrue {
                condition: reg(5),
                target: Pc::new(16),
            },
            Instruction::CreateArray { dst: reg(6) },
            Instruction::ArrayPush {
                array: reg(6),
                value: reg(0),
            },
            Instruction::LoadConst {
                dst: reg(8),
                constant: cid(2),
            },
            Instruction::Call {
                dst: reg(10),
                callee: reg(7),
                this_value: reg(8),
                arguments: reg(6),
            },
            Instruction::Binary {
                dst: reg(0),
                op: BinaryOp::Add,
                left: reg(0),
                right: reg(2),
            },
            Instruction::Jump { target: Pc::new(6) },
            Instruction::Throw { value: reg(9) },
            Instruction::Halt,
        ],
        Vec::new(),
    );
    let module = Module::new(constants, vec![entry, callee], FunctionId::new(0))
        .verify()
        .expect("stress fixture must verify");
    let module = ProgramModule {
        name: ConstantId::new(0),
        code: module,
        edges: Vec::new(),
        bindings: Vec::new(),
        exports: Vec::new(),
    };
    Program::link(vec![module], ModuleId::new(0)).expect("stress fixture must link")
}

fn generator_loop_program() -> Program<Verified> {
    let code = vec![
        Instruction::LoadConst {
            dst: reg(3),
            constant: cid(2),
        },
        Instruction::LoadConst {
            dst: reg(4),
            constant: cid(3),
        },
        Instruction::LoadConst {
            dst: reg(5),
            constant: cid(4),
        },
        Instruction::LoadConst {
            dst: reg(0),
            constant: cid(1),
        },
        Instruction::Suspend {
            dst: reg(1),
            src: reg(0),
            resume: Pc::new(5),
            mode: reg(2),
        },
        Instruction::Binary {
            dst: reg(0),
            op: BinaryOp::LessThan,
            left: reg(3),
            right: reg(4),
        },
        Instruction::JumpIfFalse {
            condition: reg(0),
            target: Pc::new(9),
        },
        Instruction::Binary {
            dst: reg(3),
            op: BinaryOp::Add,
            left: reg(3),
            right: reg(5),
        },
        Instruction::Jump { target: Pc::new(5) },
        Instruction::Return { value: reg(3) },
    ];
    let module = Module::new(
        vec![
            Constant::String(EcmaString::encode("entry")),
            Constant::Int32(1),
            Constant::Int32(0),
            Constant::Int32(3),
            Constant::Int32(1),
        ],
        vec![Function::new(
            None,
            0,
            0,
            6,
            FunctionFlags {
                is_async: false,
                is_generator: true,
                is_constructable: false,
                ..FunctionFlags::default()
            },
            code,
            Vec::new(),
        )],
        FunctionId::new(0),
    )
    .verify()
    .expect("stress fixture must verify");
    let module = ProgramModule {
        name: ConstantId::new(0),
        code: module,
        edges: Vec::new(),
        bindings: Vec::new(),
        exports: Vec::new(),
    };
    Program::link(vec![module], ModuleId::new(0)).expect("stress fixture must link")
}

#[test]
fn tiered_first_call_promotes_to_baseline_and_matches_interpreter() {
    let case = arithmetic_program(19, 23, BinaryOp::Add);
    let expected = interpreter(&case, &Limits::default());
    let (actual, report) = tiered(&case, &Limits::default(), WarmupPolicy::DEFAULT);
    assert_eq!(
        actual, expected,
        "tiered baseline must match the interpreter"
    );
    let entry = entry_summary(&report);
    assert_eq!(
        entry.tier,
        Tier::Baseline,
        "one call promotes under the shipped policy"
    );
    assert_eq!(entry.deopts, 0);
}

#[test]
fn tiered_loop_enters_at_header_with_identical_side_effects() {
    let case = loop_print_program(5);
    let expected = interpreter(&case, &Limits::default());
    let (actual, report) = tiered(&case, &Limits::default(), osr_only_policy());
    assert_eq!(
        actual, expected,
        "restarting at pc 0 would duplicate the prefix"
    );
    let entry = entry_summary(&report);
    assert!(
        entry.osr_entries > 0,
        "the loop must transfer into compiled code"
    );
    assert_eq!(
        entry.deopts, 0,
        "a refused entry deoptimizes and must not pass"
    );
    assert_eq!(entry.tier, Tier::Interpreter);
}

#[test]
fn tiered_loop_throw_reaches_handler_with_identical_output() {
    let case = loop_throw_program();
    let expected = interpreter(&case, &Limits::default());
    let (actual, report) = tiered(&case, &Limits::default(), osr_only_policy());
    assert_eq!(
        actual, expected,
        "compiled throw must reach the same handler"
    );
    let callee = report
        .units
        .iter()
        .find(|unit| unit.module == ModuleId::new(0) && unit.function == FunctionId::new(1))
        .expect("callee unit is reported");
    assert!(
        callee.osr_entries > 0,
        "the loop must transfer before it throws"
    );
    assert_eq!(
        callee.deopts, 0,
        "the throw is ordinary completion, not a deopt"
    );
}

#[test]
fn tiered_corpus_matches_interpreter() {
    let policy = osr_only_policy();
    for seed in [0u64, 1, 0x5eed] {
        let low = i32::try_from(seed).expect("seed fits in i32");
        let high = i32::try_from(seed >> 32).expect("seed fits in i32");
        let case = arithmetic_program(low, high, BinaryOp::Add);
        let expected = interpreter(&case, &Limits::default());
        let (actual, _) = tiered(&case, &Limits::default(), policy);
        assert_eq!(actual, expected, "tiered corpus mismatch at seed {seed}");
    }
    let branch = program(
        vec![
            Constant::String(EcmaString::encode("entry")),
            Constant::String(EcmaString::encode("print")),
            Constant::Undefined,
            Constant::Boolean(true),
            Constant::Int32(11),
            Constant::Int32(99),
        ],
        7,
        vec![
            Instruction::LoadConst {
                dst: reg(0),
                constant: cid(3),
            },
            Instruction::Move {
                dst: reg(1),
                src: reg(0),
            },
            Instruction::JumpIfFalse {
                condition: reg(1),
                target: Pc::new(5),
            },
            Instruction::LoadConst {
                dst: reg(2),
                constant: cid(4),
            },
            Instruction::Jump { target: Pc::new(6) },
            Instruction::LoadConst {
                dst: reg(2),
                constant: cid(5),
            },
            Instruction::LoadGlobal {
                dst: reg(3),
                name: cid(1),
            },
            Instruction::CreateArray { dst: reg(4) },
            Instruction::ArrayPush {
                array: reg(4),
                value: reg(2),
            },
            Instruction::LoadConst {
                dst: reg(5),
                constant: cid(2),
            },
            Instruction::Call {
                dst: reg(6),
                callee: reg(3),
                this_value: reg(5),
                arguments: reg(4),
            },
            Instruction::Halt,
        ],
    );
    let expected = interpreter(&branch, &Limits::default());
    let (actual, _) = tiered(&branch, &Limits::default(), policy);
    assert_eq!(actual, expected, "tiered branch mismatch");
    let thrown = program(
        vec![
            Constant::String(EcmaString::encode("entry")),
            Constant::Int32(0x2a),
        ],
        1,
        vec![
            Instruction::LoadConst {
                dst: reg(0),
                constant: cid(1),
            },
            Instruction::Throw { value: reg(0) },
        ],
    );
    let expected = interpreter(&thrown, &Limits::default());
    let (actual, _) = tiered(&thrown, &Limits::default(), policy);
    assert_eq!(actual, expected, "tiered throw mismatch");
}

#[test]
fn generator_loop_dispatch_accepts_resume_and_osr_tokens() {
    let program = generator_loop_program();
    let compiled = compile_jit(&program).expect("generator loop must compile");
    let mut registers = vec![Value::UNDEFINED; 6];
    let mut run = |token: u32| {
        let mut shadow =
            ShadowFrame::new(std::ptr::null_mut(), token, 0, registers.as_mut_ptr(), 6);
        let mut out = Completion::new(Value::UNDEFINED);
        let tag = compiled.invoke(0, 0, &mut shadow, &mut out);
        (tag, out.value.as_int32(), out.value.to_bits())
    };
    let (tag, id, _) = run(5);
    assert_eq!(tag, Ok(CompletionTag::FatalTrap));
    assert_eq!(id, Some(bamts_native::TRAP_MISSING_NATIVE_OPS));
    let (tag, id, _) = run(0x8000_0000u32 | 5);
    assert_eq!(tag, Ok(CompletionTag::FatalTrap));
    assert_eq!(id, Some(bamts_native::TRAP_MISSING_NATIVE_OPS));
    let (tag, _, bits) = run(0x1234);
    assert_eq!(tag, Ok(CompletionTag::FatalTrap));
    assert_eq!(bits, 1);
}

fn module_program(constants: Vec<Constant>, functions: Vec<Function>) -> Program<Verified> {
    let module = ProgramModule {
        name: ConstantId::new(0),
        code: Module::new(constants, functions, FunctionId::new(0))
            .verify()
            .expect("global binding fixture must verify"),
        edges: Vec::new(),
        bindings: Vec::new(),
        exports: Vec::new(),
    };
    Program::link(vec![module], ModuleId::new(0)).expect("global binding fixture must link")
}

fn global_binding_constants() -> Vec<Constant> {
    vec![
        Constant::String(EcmaString::encode("entry")),
        Constant::String(EcmaString::encode("print")),
        Constant::Undefined,
        Constant::String(EcmaString::encode("globalThis")),
        Constant::String(EcmaString::encode("gets")),
        Constant::String(EcmaString::encode("sets")),
        Constant::String(EcmaString::encode("x")),
        Constant::Int32(0),
        Constant::Int32(1),
        Constant::Int32(100),
        Constant::Int32(41),
        Constant::String(EcmaString::encode("undeclared")),
        Constant::String(EcmaString::encode(",")),
        Constant::String(EcmaString::encode("message")),
        Constant::String(EcmaString::encode("gy")),
    ]
}

fn counter_bump(counter: u32, base: u32) -> [Instruction; 3] {
    [
        Instruction::LoadGlobal {
            dst: reg(base),
            name: cid(counter),
        },
        Instruction::Binary {
            dst: reg(base),
            op: BinaryOp::Add,
            left: reg(base),
            right: reg(base + 1),
        },
        Instruction::StoreGlobal {
            name: cid(counter),
            value: reg(base),
        },
    ]
}

/// A strict script that installs a counting accessor pair on global `x`,
/// ends its getter with `getter_tail`, runs `assignment`, and prints `gets * 100 + sets`.
fn global_accessor_program(
    getter_tail: Instruction,
    assignment: &[Instruction],
) -> Program<Verified> {
    let mut entry = vec![
        Instruction::LoadConst {
            dst: reg(0),
            constant: cid(7),
        },
        Instruction::StoreGlobal {
            name: cid(4),
            value: reg(0),
        },
        Instruction::StoreGlobal {
            name: cid(5),
            value: reg(0),
        },
        Instruction::LoadGlobal {
            dst: reg(1),
            name: cid(3),
        },
        Instruction::CreateArray { dst: reg(2) },
        Instruction::CreateClosure {
            dst: reg(3),
            function: FunctionId::new(1),
            captures: reg(2),
        },
        Instruction::CreateClosure {
            dst: reg(4),
            function: FunctionId::new(2),
            captures: reg(2),
        },
        Instruction::LoadConst {
            dst: reg(5),
            constant: cid(6),
        },
        Instruction::DefineAccessor {
            object: reg(1),
            key: reg(5),
            accessor: reg(3),
            kind: AccessorKind::Getter,
        },
        Instruction::DefineAccessor {
            object: reg(1),
            key: reg(5),
            accessor: reg(4),
            kind: AccessorKind::Setter,
        },
        Instruction::LoadConst {
            dst: reg(8),
            constant: cid(8),
        },
    ];
    entry.extend_from_slice(assignment);
    entry.extend([
        Instruction::LoadGlobal {
            dst: reg(9),
            name: cid(4),
        },
        Instruction::LoadConst {
            dst: reg(10),
            constant: cid(9),
        },
        Instruction::Binary {
            dst: reg(9),
            op: BinaryOp::Multiply,
            left: reg(9),
            right: reg(10),
        },
        Instruction::LoadGlobal {
            dst: reg(10),
            name: cid(5),
        },
        Instruction::Binary {
            dst: reg(9),
            op: BinaryOp::Add,
            left: reg(9),
            right: reg(10),
        },
    ]);
    entry.extend(print_suffix(reg(9), 11));
    let mut getter = vec![Instruction::LoadConst {
        dst: reg(1),
        constant: cid(8),
    }];
    getter.extend(counter_bump(4, 0));
    getter.push(getter_tail);
    getter.push(Instruction::Return { value: reg(0) });
    let mut setter = vec![Instruction::LoadConst {
        dst: reg(2),
        constant: cid(8),
    }];
    setter.extend(counter_bump(5, 1));
    setter.push(Instruction::Return { value: reg(1) });
    module_program(
        global_binding_constants(),
        vec![
            function(15, entry),
            function(2, getter),
            Function::new(None, 0, 1, 3, FunctionFlags::default(), setter, Vec::new()),
        ],
    )
}

fn assert_prints(name: &str, program: &Program<Verified>, expected: &str) {
    assert_differential(name, program, &Limits::default());
    assert_eq!(
        interpreter(program, &Limits::default()),
        Observable::Normal {
            stdout: expected.as_bytes().to_vec(),
            exit_code: 0,
        },
        "{name}"
    );
}

fn assert_uncaught(name: &str, program: &Program<Verified>, constructor: &str, message: &str) {
    assert_differential(name, program, &Limits::default());
    let Observable::Abrupt(error) = interpreter(program, &Limits::default()) else {
        panic!("{name} must throw");
    };
    let RuntimeErrorKind::UncaughtThrow {
        constructor_name,
        message: thrown,
        ..
    } = error.kind
    else {
        panic!("{name} must end in an uncaught throw: {error:?}");
    };
    assert_eq!(
        constructor_name,
        Some(EcmaString::encode(constructor)),
        "{name}"
    );
    assert_eq!(thrown, Some(EcmaString::encode(message)), "{name}");
}

#[test]
fn strict_simple_assignment_runs_only_the_global_setter() {
    let program = global_accessor_program(
        Instruction::Throw { value: reg(0) },
        &[
            Instruction::RequireGlobalBinding { name: cid(6) },
            Instruction::StoreGlobal {
                name: cid(6),
                value: reg(8),
            },
        ],
    );
    assert_prints("x = 1 under a throwing getter", &program, "1\n");
}

#[test]
fn strict_compound_assignment_runs_the_global_getter_once() {
    let program = global_accessor_program(
        Instruction::LoadConst {
            dst: reg(0),
            constant: cid(10),
        },
        &[
            Instruction::LoadGlobal {
                dst: reg(6),
                name: cid(6),
            },
            Instruction::Binary {
                dst: reg(6),
                op: BinaryOp::Add,
                left: reg(6),
                right: reg(8),
            },
            Instruction::RequireGlobalBinding { name: cid(6) },
            Instruction::StoreGlobal {
                name: cid(6),
                value: reg(6),
            },
        ],
    );
    assert_prints("y += 1 under a counting getter", &program, "101\n");
}

#[test]
fn strict_assignment_to_an_undeclared_global_throws_and_creates_nothing() {
    let mut code = vec![
        Instruction::LoadConst {
            dst: reg(0),
            constant: cid(8),
        },
        Instruction::LoadConst {
            dst: reg(1),
            constant: cid(2),
        },
        Instruction::RequireGlobalBinding { name: cid(11) },
        Instruction::StoreGlobal {
            name: cid(11),
            value: reg(0),
        },
        Instruction::LoadGlobal {
            dst: reg(2),
            name: cid(3),
        },
        Instruction::LoadConst {
            dst: reg(3),
            constant: cid(11),
        },
        Instruction::Binary {
            dst: reg(4),
            op: BinaryOp::In,
            left: reg(3),
            right: reg(2),
        },
        Instruction::LoadConst {
            dst: reg(5),
            constant: cid(12),
        },
        Instruction::Binary {
            dst: reg(4),
            op: BinaryOp::Add,
            left: reg(4),
            right: reg(5),
        },
        Instruction::LoadConst {
            dst: reg(6),
            constant: cid(13),
        },
        Instruction::GetProperty {
            dst: reg(6),
            object: reg(1),
            key: reg(6),
        },
        Instruction::Binary {
            dst: reg(4),
            op: BinaryOp::Add,
            left: reg(4),
            right: reg(6),
        },
    ];
    code.extend(print_suffix(reg(4), 7));
    let handler = ExceptionHandler {
        start: Pc::new(2),
        end: Pc::new(4),
        handler: Pc::new(4),
        catch_register: reg(1),
    };
    let program = module_program(
        global_binding_constants(),
        vec![Function::new(
            None,
            0,
            0,
            11,
            FunctionFlags::default(),
            code,
            vec![handler],
        )],
    );
    assert_prints(
        "undeclared = 1",
        &program,
        "false,undeclared is not defined\n",
    );
}

#[test]
fn strict_compound_assignment_throws_when_the_binding_vanishes_before_the_write() {
    let mut code = vec![
        Instruction::LoadConst {
            dst: reg(0),
            constant: cid(8),
        },
        Instruction::StoreGlobal {
            name: cid(14),
            value: reg(0),
        },
        Instruction::LoadGlobal {
            dst: reg(1),
            name: cid(14),
        },
        Instruction::LoadGlobal {
            dst: reg(2),
            name: cid(3),
        },
        Instruction::LoadConst {
            dst: reg(3),
            constant: cid(14),
        },
        Instruction::DeleteProperty {
            dst: reg(3),
            object: reg(2),
            key: reg(3),
        },
        Instruction::Binary {
            dst: reg(1),
            op: BinaryOp::Add,
            left: reg(1),
            right: reg(0),
        },
        Instruction::RequireGlobalBinding { name: cid(14) },
        Instruction::StoreGlobal {
            name: cid(14),
            value: reg(1),
        },
    ];
    code.extend(print_suffix(reg(1), 4));
    let program = module_program(global_binding_constants(), vec![function(8, code)]);
    assert_uncaught(
        "gy += (delete globalThis.gy, 1)",
        &program,
        "ReferenceError",
        "gy is not defined",
    );
}

fn intrinsic_error_constants(constructor: &str, message: &str) -> Vec<Constant> {
    vec![
        Constant::String(EcmaString::encode("entry")),
        Constant::String(EcmaString::encode("print")),
        Constant::Undefined,
        Constant::String(EcmaString::encode("globalThis")),
        Constant::String(EcmaString::encode(constructor)),
        Constant::String(EcmaString::encode("prototype")),
        Constant::String(EcmaString::encode("Object")),
        Constant::String(EcmaString::encode("getPrototypeOf")),
        Constant::String(EcmaString::encode("called")),
        Constant::Int32(0),
        Constant::Int32(1),
        Constant::String(EcmaString::encode(message)),
        Constant::String(EcmaString::encode(",")),
        Constant::String(EcmaString::encode("message")),
    ]
}

/// Captures `constructor.prototype`, runs `tamper` on the global binding
/// (`r1` holds `globalThis`, `r2` the binding name, `r6` a counting
/// replacement), throws the intrinsic error of `kind`, and prints whether the
/// caught value has the captured prototype, the replacement's call count, and
/// the caught message.
fn intrinsic_error_program(
    kind: IntrinsicErrorKind,
    constructor: &str,
    message: &str,
    tamper: Instruction,
) -> Program<Verified> {
    let mut entry = vec![
        Instruction::LoadConst {
            dst: reg(0),
            constant: cid(9),
        },
        Instruction::StoreGlobal {
            name: cid(8),
            value: reg(0),
        },
        Instruction::LoadGlobal {
            dst: reg(1),
            name: cid(3),
        },
        Instruction::LoadConst {
            dst: reg(2),
            constant: cid(4),
        },
        Instruction::GetProperty {
            dst: reg(3),
            object: reg(1),
            key: reg(2),
        },
        Instruction::LoadConst {
            dst: reg(4),
            constant: cid(5),
        },
        Instruction::GetProperty {
            dst: reg(5),
            object: reg(3),
            key: reg(4),
        },
        Instruction::CreateArray { dst: reg(7) },
        Instruction::CreateClosure {
            dst: reg(6),
            function: FunctionId::new(1),
            captures: reg(7),
        },
        tamper,
        Instruction::LoadConst {
            dst: reg(8),
            constant: cid(2),
        },
        Instruction::ThrowIntrinsicError {
            kind,
            message: cid(11),
        },
        Instruction::LoadGlobal {
            dst: reg(9),
            name: cid(6),
        },
        Instruction::LoadConst {
            dst: reg(10),
            constant: cid(7),
        },
        Instruction::GetProperty {
            dst: reg(10),
            object: reg(9),
            key: reg(10),
        },
        Instruction::CreateArray { dst: reg(11) },
        Instruction::ArrayPush {
            array: reg(11),
            value: reg(8),
        },
        Instruction::Call {
            dst: reg(12),
            callee: reg(10),
            this_value: reg(9),
            arguments: reg(11),
        },
        Instruction::Binary {
            dst: reg(12),
            op: BinaryOp::StrictEqual,
            left: reg(12),
            right: reg(5),
        },
        Instruction::LoadConst {
            dst: reg(13),
            constant: cid(12),
        },
        Instruction::LoadGlobal {
            dst: reg(14),
            name: cid(8),
        },
        Instruction::LoadConst {
            dst: reg(15),
            constant: cid(13),
        },
        Instruction::GetProperty {
            dst: reg(15),
            object: reg(8),
            key: reg(15),
        },
    ];
    for part in [13, 14, 13, 15] {
        entry.push(Instruction::Binary {
            dst: reg(12),
            op: BinaryOp::Add,
            left: reg(12),
            right: reg(part),
        });
    }
    entry.extend(print_suffix(reg(12), 16));
    let replacement = vec![
        Instruction::LoadGlobal {
            dst: reg(0),
            name: cid(8),
        },
        Instruction::LoadConst {
            dst: reg(1),
            constant: cid(10),
        },
        Instruction::Binary {
            dst: reg(0),
            op: BinaryOp::Add,
            left: reg(0),
            right: reg(1),
        },
        Instruction::StoreGlobal {
            name: cid(8),
            value: reg(0),
        },
        Instruction::CreateObject { dst: reg(0) },
        Instruction::Return { value: reg(0) },
    ];
    let handler = ExceptionHandler {
        start: Pc::new(11),
        end: Pc::new(12),
        handler: Pc::new(12),
        catch_register: reg(8),
    };
    module_program(
        intrinsic_error_constants(constructor, message),
        vec![
            Function::new(
                None,
                0,
                0,
                20,
                FunctionFlags::default(),
                entry,
                vec![handler],
            ),
            function(2, replacement),
        ],
    )
}

#[test]
fn intrinsic_errors_ignore_a_replaced_or_deleted_global_constructor() {
    let replace = Instruction::SetProperty {
        object: reg(1),
        key: reg(2),
        value: reg(6),
    };
    let delete = Instruction::DeleteProperty {
        dst: reg(7),
        object: reg(1),
        key: reg(2),
    };
    for (kind, constructor, message) in [
        (
            IntrinsicErrorKind::TypeError,
            "TypeError",
            "Class constructor cannot be invoked without 'new'",
        ),
        (
            IntrinsicErrorKind::ReferenceError,
            "ReferenceError",
            "Unsupported reference to 'super'",
        ),
        (
            IntrinsicErrorKind::ReferenceError,
            "ReferenceError",
            "Invalid left-hand side in assignment",
        ),
    ] {
        for (tamper, how) in [(replace, "replaced"), (delete, "deleted")] {
            let program = intrinsic_error_program(kind, constructor, message, tamper);
            assert_prints(
                &format!("{constructor} with the global {how}"),
                &program,
                &format!("true,0,{message}\n"),
            );
        }
    }
}

struct Xorshift64(u64);

impl Xorshift64 {
    fn next(&mut self) -> u64 {
        let mut x = self.0 | 1;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }

    fn below(&mut self, bound: usize) -> usize {
        (self.next() % bound as u64) as usize
    }
}

const SPECULATIVE_OPERATORS: [BinaryOp; 18] = [
    BinaryOp::Add,
    BinaryOp::Subtract,
    BinaryOp::Multiply,
    BinaryOp::Divide,
    BinaryOp::Remainder,
    BinaryOp::BitAnd,
    BinaryOp::BitOr,
    BinaryOp::BitXor,
    BinaryOp::ShiftLeft,
    BinaryOp::ShiftRight,
    BinaryOp::UnsignedShiftRight,
    BinaryOp::StrictEqual,
    BinaryOp::StrictNotEqual,
    BinaryOp::LessThan,
    BinaryOp::LessThanOrEqual,
    BinaryOp::GreaterThan,
    BinaryOp::GreaterThanOrEqual,
    BinaryOp::Equal,
];

/// The first constant index of the operand pool.
const POOL_BASE: u32 = 4;
/// How many leading pool entries are `Int32` constants.
const POOL_INT32_COUNT: usize = 8;

fn operand_pool() -> Vec<Constant> {
    vec![
        Constant::Int32(0),
        Constant::Int32(1),
        Constant::Int32(-1),
        Constant::Int32(7),
        Constant::Int32(46_340),
        Constant::Int32(65_536),
        Constant::Int32(i32::MAX),
        Constant::Int32(i32::MIN),
        Constant::Number(NumberBits::from_f64(0.5)),
        Constant::Number(NumberBits::from_f64(-0.0)),
        Constant::Number(NumberBits::from_f64(1.0e10)),
        Constant::Number(NumberBits::from_f64(f64::NAN)),
        Constant::Number(NumberBits::from_f64(2_147_483_648.0)),
        Constant::Boolean(true),
        Constant::Null,
        Constant::String(EcmaString::encode("3")),
    ]
}

/// An entry that calls `mix(a, b)` six times with operands drawn from the pool
/// (the first call from the `Int32` entries only, so the first profile is
/// integer-only), printing each result. `mix` is a chain of six binary
/// operators over its parameters and earlier results. The pool includes
/// operands that overflow `Int32`, mix integers with doubles, and one object
/// whose `valueOf` runs user code.
fn speculative_program(random: &mut Xorshift64) -> Program<Verified> {
    const STEPS: u32 = 6;
    const CALLS: usize = 6;
    let pool = operand_pool();
    let mut constants = vec![
        Constant::String(EcmaString::encode("entry")),
        Constant::String(EcmaString::encode("print")),
        Constant::Undefined,
        Constant::String(EcmaString::encode("valueOf")),
    ];
    constants.extend(pool.iter().cloned());

    let mut entry = vec![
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
        Instruction::CreateObject { dst: reg(3) },
        Instruction::LoadConst {
            dst: reg(4),
            constant: cid(3),
        },
        Instruction::SetProperty {
            object: reg(3),
            key: reg(4),
            value: reg(2),
        },
        Instruction::LoadConst {
            dst: reg(5),
            constant: cid(2),
        },
    ];
    for call in 0..CALLS {
        entry.push(Instruction::CreateArray { dst: reg(6) });
        for slot in [7, 8] {
            let choices = if call == 0 {
                POOL_INT32_COUNT
            } else {
                pool.len() + 1
            };
            let choice = random.below(choices);
            entry.push(if choice == pool.len() {
                Instruction::Move {
                    dst: reg(slot),
                    src: reg(3),
                }
            } else {
                Instruction::LoadConst {
                    dst: reg(slot),
                    constant: cid(POOL_BASE + choice as u32),
                }
            });
            entry.push(Instruction::ArrayPush {
                array: reg(6),
                value: reg(slot),
            });
        }
        entry.push(Instruction::Call {
            dst: reg(9),
            callee: reg(1),
            this_value: reg(5),
            arguments: reg(6),
        });
        entry.extend(print_value(reg(9), 10));
    }
    entry.push(Instruction::Halt);

    let mut mix = Vec::new();
    for step in 0..STEPS {
        let available = 2 + step as usize;
        mix.push(Instruction::Binary {
            dst: reg(2 + step),
            op: SPECULATIVE_OPERATORS[random.below(SPECULATIVE_OPERATORS.len())],
            left: reg(if step == 0 { 0 } else { 1 + step }),
            right: reg(random.below(available) as u32),
        });
    }
    mix.push(Instruction::Return {
        value: reg(1 + STEPS),
    });

    let value_of = vec![
        Instruction::LoadConst {
            dst: reg(0),
            constant: cid(POOL_BASE + 3),
        },
        Instruction::Return { value: reg(0) },
    ];
    module_program(
        constants,
        vec![
            Function::new(None, 0, 0, 14, FunctionFlags::default(), entry, Vec::new()),
            Function::new(
                None,
                0,
                2,
                2 + STEPS,
                FunctionFlags::default(),
                mix,
                Vec::new(),
            ),
            Function::new(
                None,
                0,
                0,
                1,
                FunctionFlags::default(),
                value_of,
                Vec::new(),
            ),
        ],
    )
}

fn mix_summary(report: &TieredRunReport) -> &UnitTieringSummary {
    report
        .units
        .iter()
        .find(|unit| unit.module == ModuleId::new(0) && unit.function == FunctionId::new(1))
        .expect("mix unit is reported")
}

fn eager_policy() -> WarmupPolicy {
    WarmupPolicy {
        baseline_invocations: 1,
        optimized_invocations: 2,
        osr_back_edges: 2,
        deopt_budget: 8,
    }
}

/// `mix(a, b) = a + b`, called once per operand pair with each result printed.
fn add_program(pairs: &[(Constant, Constant)]) -> Program<Verified> {
    let mut constants = vec![
        Constant::String(EcmaString::encode("entry")),
        Constant::String(EcmaString::encode("print")),
        Constant::Undefined,
    ];
    let mut entry = vec![
        Instruction::CreateArray { dst: reg(0) },
        Instruction::CreateClosure {
            dst: reg(1),
            function: FunctionId::new(1),
            captures: reg(0),
        },
        Instruction::LoadConst {
            dst: reg(2),
            constant: cid(2),
        },
    ];
    for (left, right) in pairs {
        let left_id = constants.len() as u32;
        constants.push(left.clone());
        constants.push(right.clone());
        entry.extend([
            Instruction::CreateArray { dst: reg(3) },
            Instruction::LoadConst {
                dst: reg(4),
                constant: cid(left_id),
            },
            Instruction::ArrayPush {
                array: reg(3),
                value: reg(4),
            },
            Instruction::LoadConst {
                dst: reg(5),
                constant: cid(left_id + 1),
            },
            Instruction::ArrayPush {
                array: reg(3),
                value: reg(5),
            },
            Instruction::Call {
                dst: reg(6),
                callee: reg(1),
                this_value: reg(2),
                arguments: reg(3),
            },
        ]);
        entry.extend(print_value(reg(6), 7));
    }
    entry.push(Instruction::Halt);
    let mix = vec![
        Instruction::Binary {
            dst: reg(2),
            op: BinaryOp::Add,
            left: reg(0),
            right: reg(1),
        },
        Instruction::Return { value: reg(2) },
    ];
    module_program(
        constants,
        vec![
            Function::new(None, 0, 0, 11, FunctionFlags::default(), entry, Vec::new()),
            Function::new(None, 0, 2, 3, FunctionFlags::default(), mix, Vec::new()),
        ],
    )
}

#[test]
fn optimized_int32_add_overflows_to_a_double_and_deoptimizes_on_a_double_operand() {
    let program = add_program(&[
        (Constant::Int32(1), Constant::Int32(2)),
        (Constant::Int32(3), Constant::Int32(4)),
        (Constant::Int32(i32::MAX), Constant::Int32(1)),
        (
            Constant::Number(NumberBits::from_f64(0.5)),
            Constant::Int32(1),
        ),
        (Constant::Int32(5), Constant::Int32(6)),
    ]);
    let limits = Limits::default();
    let expected = interpreter(&program, &limits);
    assert_eq!(
        expected,
        Observable::Normal {
            stdout: b"3\n7\n2147483648\n1.5\n11\n".to_vec(),
            exit_code: 0,
        }
    );
    let (observed, report) = tiered(&program, &limits, eager_policy());
    assert_eq!(observed, expected);
    assert!(
        mix_summary(&report).deopts >= 1,
        "the double operand must fail the integer-only guard"
    );
}

#[test]
fn speculative_tier_matches_interpreter_baseline_and_forced_deoptimization() {
    let eager = eager_policy();
    let baseline_only = WarmupPolicy {
        optimized_invocations: u32::MAX,
        ..eager
    };
    let limits = Limits::default();
    let mut random = Xorshift64(0x5eed_0c12_a11c_e5ed);
    let mut optimized_units = 0;
    let mut forced_deopts = 0;
    for case in 0..200 {
        let program = speculative_program(&mut random);
        let expected = interpreter(&program, &limits);

        let (baseline, _) = tiered(&program, &limits, baseline_only);
        assert_eq!(baseline, expected, "baseline-only mismatch in case {case}");

        let (optimized, report) = tiered(&program, &limits, eager);
        assert_eq!(optimized, expected, "optimized mismatch in case {case}");
        if mix_summary(&report).tier == Tier::Optimized {
            optimized_units += 1;
        }

        let failing = compile_jit_with_failing_guards(&program)
            .expect("stress fixture must compile to native code");
        let (forced, report) = tiered_on(&failing, &program, &limits, eager);
        assert_eq!(forced, expected, "forced-deopt mismatch in case {case}");
        forced_deopts += mix_summary(&report).deopts;
    }
    assert!(
        optimized_units > 0,
        "no generated program ever held the optimized tier"
    );
    assert!(
        forced_deopts > 0,
        "forced guard failures never reached the deoptimization path"
    );
}

/// `read(a, i) = a[i]`, called with a numeric array, an out-of-bounds index, a
/// negative index, and an array holding a string, each result printed.
fn indexed_read_program() -> Program<Verified> {
    let constants = vec![
        Constant::String(EcmaString::encode("entry")),
        Constant::String(EcmaString::encode("print")),
        Constant::Undefined,
        Constant::Int32(10),
        Constant::Number(NumberBits::from_f64(2.5)),
        Constant::String(EcmaString::encode("s")),
        Constant::Int32(0),
        Constant::Int32(1),
        Constant::Int32(2),
        Constant::Int32(7),
        Constant::Int32(-1),
    ];
    let mut entry = vec![
        Instruction::CreateArray { dst: reg(0) },
        Instruction::CreateClosure {
            dst: reg(1),
            function: FunctionId::new(1),
            captures: reg(0),
        },
        Instruction::LoadConst {
            dst: reg(2),
            constant: cid(2),
        },
        Instruction::CreateArray { dst: reg(3) },
        Instruction::CreateArray { dst: reg(4) },
    ];
    for (array, element) in [(3, 3), (3, 4), (3, 3), (4, 3), (4, 5)] {
        entry.push(Instruction::LoadConst {
            dst: reg(5),
            constant: cid(element),
        });
        entry.push(Instruction::ArrayPush {
            array: reg(array),
            value: reg(5),
        });
    }
    for (array, index) in [
        (3, 6),
        (3, 7),
        (3, 8),
        (3, 9),
        (3, 10),
        (4, 6),
        (4, 7),
        (4, 8),
        (3, 6),
    ] {
        entry.extend([
            Instruction::CreateArray { dst: reg(6) },
            Instruction::ArrayPush {
                array: reg(6),
                value: reg(array),
            },
            Instruction::LoadConst {
                dst: reg(7),
                constant: cid(index),
            },
            Instruction::ArrayPush {
                array: reg(6),
                value: reg(7),
            },
            Instruction::Call {
                dst: reg(8),
                callee: reg(1),
                this_value: reg(2),
                arguments: reg(6),
            },
        ]);
        entry.extend(print_value(reg(8), 9));
    }
    entry.push(Instruction::Halt);
    let read = vec![
        Instruction::GetProperty {
            dst: reg(2),
            object: reg(0),
            key: reg(1),
        },
        Instruction::Return { value: reg(2) },
    ];
    module_program(
        constants,
        vec![
            Function::new(None, 0, 0, 13, FunctionFlags::default(), entry, Vec::new()),
            Function::new(None, 0, 2, 3, FunctionFlags::default(), read, Vec::new()),
        ],
    )
}

#[test]
fn optimized_indexed_reads_match_the_generic_read_and_deoptimize_on_a_miss() {
    let program = indexed_read_program();
    let limits = Limits::default();
    let expected = interpreter(&program, &limits);
    assert_eq!(
        expected,
        Observable::Normal {
            stdout: b"10\n2.5\n10\nundefined\nundefined\n10\ns\nundefined\n10\n".to_vec(),
            exit_code: 0,
        }
    );
    let (observed, report) = tiered(&program, &limits, eager_policy());
    assert_eq!(observed, expected);
    assert!(
        mix_summary(&report).deopts >= 1,
        "an out-of-bounds read must fail the numeric-array guard"
    );
}

/// `write(target, i, v)` executes `target[i] = v; return target[i]`, exercised
/// across `Int32` updates, `Int32 -> Number` widening, out-of-bounds append,
/// negative-index property write, string-value widening, and plain-object write.
fn indexed_write_program() -> Program<Verified> {
    let constants = vec![
        Constant::String(EcmaString::encode("entry")),
        Constant::String(EcmaString::encode("print")),
        Constant::Undefined,
        Constant::Int32(10),
        Constant::Int32(20),
        Constant::Int32(30),
        Constant::Number(NumberBits::from_f64(2.5)),
        Constant::String(EcmaString::encode("s")),
        Constant::Int32(0),
        Constant::Int32(1),
        Constant::Int32(2),
        Constant::Int32(-1),
        Constant::Int32(99),
    ];
    let mut entry = vec![
        Instruction::CreateArray { dst: reg(0) },
        Instruction::CreateClosure {
            dst: reg(1),
            function: FunctionId::new(1),
            captures: reg(0),
        },
        Instruction::LoadConst {
            dst: reg(2),
            constant: cid(2),
        },
        Instruction::CreateArray { dst: reg(3) },
        Instruction::CreateObject { dst: reg(4) },
    ];
    for element in [3, 4] {
        entry.push(Instruction::LoadConst {
            dst: reg(5),
            constant: cid(element),
        });
        entry.push(Instruction::ArrayPush {
            array: reg(3),
            value: reg(5),
        });
    }
    // Warmup & optimized hits:
    // (3, 8, 5): a[0] = 30 (Int32 -> Int32, interpreter warmup)
    // (3, 9, 12): a[1] = 99 (Int32 -> Int32, baseline warmup -> promotes)
    // (3, 8, 5): a[0] = 30 (optimized hit: Int32)
    // (3, 9, 6): a[1] = 2.5 (optimized hit: widens Int32 -> Number)
    // Deopt misses:
    // (3, 10, 3): a[2] = 10 (out-of-bounds index == len -> deopts & appends!)
    // (3, 11, 4): a[-1] = 20 (negative index -> deopts & sets "-1")
    // (3, 8, 7): a[0] = "s" (string value -> deopts & widens to Any)
    // (4, 8, 12): obj[0] = 99 (plain object -> generic write)
    for (target_reg, index_cid, value_cid) in [
        (3, 8, 5),
        (3, 9, 12),
        (3, 8, 5),
        (3, 9, 6),
        (3, 10, 3),
        (3, 11, 4),
        (3, 8, 7),
        (4, 8, 12),
    ] {
        entry.extend([
            Instruction::CreateArray { dst: reg(6) },
            Instruction::ArrayPush {
                array: reg(6),
                value: reg(target_reg),
            },
            Instruction::LoadConst {
                dst: reg(7),
                constant: cid(index_cid),
            },
            Instruction::ArrayPush {
                array: reg(6),
                value: reg(7),
            },
            Instruction::LoadConst {
                dst: reg(7),
                constant: cid(value_cid),
            },
            Instruction::ArrayPush {
                array: reg(6),
                value: reg(7),
            },
            Instruction::Call {
                dst: reg(8),
                callee: reg(1),
                this_value: reg(2),
                arguments: reg(6),
            },
        ]);
        entry.extend(print_value(reg(8), 9));
    }
    entry.push(Instruction::Halt);
    let write = vec![
        Instruction::SetProperty {
            object: reg(0),
            key: reg(1),
            value: reg(2),
        },
        Instruction::GetProperty {
            dst: reg(3),
            object: reg(0),
            key: reg(1),
        },
        Instruction::Return { value: reg(3) },
    ];
    module_program(
        constants,
        vec![
            Function::new(None, 0, 0, 13, FunctionFlags::default(), entry, Vec::new()),
            Function::new(None, 0, 3, 4, FunctionFlags::default(), write, Vec::new()),
        ],
    )
}

#[test]
fn optimized_indexed_writes_update_numeric_arrays_widen_to_number_and_deoptimize_on_misses() {
    let program = indexed_write_program();
    let limits = Limits::default();
    let expected = interpreter(&program, &limits);
    assert_eq!(
        expected,
        Observable::Normal {
            stdout: b"30
99
30
2.5
10
20
s
99
"
            .to_vec(),
            exit_code: 0,
        }
    );
    let (observed, report) = tiered(&program, &limits, eager_policy());
    assert_eq!(observed, expected);
    assert!(
        mix_summary(&report).deopts >= 1,
        "an out-of-bounds or non-numeric write must deoptimize cleanly"
    );

    let failing =
        compile_jit_with_failing_guards(&program).expect("indexed write fixture compiles");
    let (forced, forced_report) = tiered_on(&failing, &program, &limits, eager_policy());
    assert_eq!(forced, expected);
    assert!(mix_summary(&forced_report).deopts >= 1);

    // Fuel parity across speculative hit, helper deopt miss, and inline guard failure:
    // find exact minimum fuel for interpreter and verify tiered & forced-deopt match.
    let mut low = 1_u64;
    let mut high = 512_u64;
    while low < high {
        let mid = (low + high) / 2;
        let probe = Limits {
            fuel: mid,
            ..limits
        };
        if interpreter(&program, &probe) == expected {
            high = mid;
        } else {
            low = mid + 1;
        }
    }
    let exact_limits = Limits {
        fuel: low,
        ..limits
    };
    let short_limits = Limits {
        fuel: low - 1,
        ..limits
    };
    assert_eq!(interpreter(&program, &exact_limits), expected);
    assert_eq!(tiered(&program, &exact_limits, eager_policy()).0, expected);
    assert_eq!(
        tiered_on(&failing, &program, &exact_limits, eager_policy()).0,
        expected
    );
    assert_eq!(
        tiered(&program, &short_limits, eager_policy()).0,
        interpreter(&program, &short_limits)
    );
    assert_eq!(
        tiered_on(&failing, &program, &short_limits, eager_policy()).0,
        interpreter(&program, &short_limits)
    );
}

const SPECULATIVE_UNARY_OPERATORS: [UnaryOp; 8] = [
    UnaryOp::Void,
    UnaryOp::TypeOf,
    UnaryOp::Plus,
    UnaryOp::Negate,
    UnaryOp::BitwiseNot,
    UnaryOp::LogicalNot,
    UnaryOp::ToString,
    UnaryOp::ToPropertyKey,
];

/// `probe(x)` evaluates `Negate` (`1 / (-x)` to expose `-0.0`), `Plus`,
/// `BitwiseNot`, `LogicalNot`, `Void`, and `ToPropertyKey` inside a covering
/// `try` handler (so throwing operands like `Symbol("k")` verify deopt + catch
/// routing), while `compound_inc(arr, idx)` executes the compiler's compound
/// indexed update sequence (`ToPropertyKey` -> `GetProperty` -> `Add` ->
/// `SetProperty`).
fn unary_differential_program() -> Program<Verified> {
    let constants = vec![
        Constant::String(EcmaString::encode("entry")),
        Constant::String(EcmaString::encode("print")),
        Constant::Undefined,
        Constant::String(EcmaString::encode(",")),
        Constant::String(EcmaString::encode("caught:")),
        Constant::String(EcmaString::encode("name")),
        Constant::String(EcmaString::encode("Symbol")),
        Constant::String(EcmaString::encode("valueOf")),
        Constant::Int32(1),
        Constant::Int32(5),
        Constant::Int32(0),
        Constant::Int32(-7),
        Constant::Int32(i32::MIN),
        Constant::Number(NumberBits::from_f64(-0.0)),
        Constant::Number(NumberBits::from_f64(0.5)),
        Constant::Number(NumberBits::from_f64(2_147_483_648.0)),
        Constant::Number(NumberBits::from_f64(f64::NAN)),
        Constant::Number(NumberBits::from_f64(f64::INFINITY)),
        Constant::Boolean(false),
        Constant::String(EcmaString::encode("9")),
    ];

    let mut entry = vec![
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
        Instruction::CreateClosure {
            dst: reg(3),
            function: FunctionId::new(3),
            captures: reg(0),
        },
        Instruction::LoadConst {
            dst: reg(4),
            constant: cid(2),
        },
        // Build `{ valueOf() { return -7; } }` in reg(5)
        Instruction::CreateObject { dst: reg(5) },
        Instruction::LoadConst {
            dst: reg(6),
            constant: cid(7),
        },
        Instruction::SetProperty {
            object: reg(5),
            key: reg(6),
            value: reg(3),
        },
        // Build `Symbol("name")` in reg(7)
        Instruction::LoadGlobal {
            dst: reg(6),
            name: cid(6),
        },
        Instruction::CreateArray { dst: reg(8) },
        Instruction::LoadConst {
            dst: reg(9),
            constant: cid(5),
        },
        Instruction::ArrayPush {
            array: reg(8),
            value: reg(9),
        },
        Instruction::Call {
            dst: reg(7),
            callee: reg(6),
            this_value: reg(4),
            arguments: reg(8),
        },
    ];

    // 1. Int32 warmup + optimized hits: 5, 0 (-0 check), -7, i32::MIN (overflow check)
    // 2. Double deopt + re-opt hits: -0.0, 0.5, 2147483648.0, NaN, Infinity
    // 3. Non-numeric deopts + catch handler: false, "9", valueOf object, Symbol("name")
    for source in [
        Ok(9_u32),
        Ok(10),
        Ok(11),
        Ok(12),
        Ok(13),
        Ok(14),
        Ok(15),
        Ok(16),
        Ok(17),
        Ok(18),
        Ok(19),
        Err(5_u32),
        Err(7_u32),
    ] {
        entry.push(Instruction::CreateArray { dst: reg(8) });
        match source {
            Ok(const_idx) => {
                entry.push(Instruction::LoadConst {
                    dst: reg(9),
                    constant: cid(const_idx),
                });
                entry.push(Instruction::ArrayPush {
                    array: reg(8),
                    value: reg(9),
                });
            }
            Err(reg_idx) => {
                entry.push(Instruction::ArrayPush {
                    array: reg(8),
                    value: reg(reg_idx),
                });
            }
        }
        entry.push(Instruction::Call {
            dst: reg(9),
            callee: reg(1),
            this_value: reg(4),
            arguments: reg(8),
        });
        entry.extend(print_value(reg(9), 10));
    }

    // Exercise compound indexed updates (`ToPropertyKey` -> `GetProperty` -> `Add` -> `SetProperty`)
    entry.push(Instruction::CreateArray { dst: reg(8) });
    for elem_cid in [9_u32, 10] {
        entry.push(Instruction::LoadConst {
            dst: reg(9),
            constant: cid(elem_cid),
        });
        entry.push(Instruction::ArrayPush {
            array: reg(8),
            value: reg(9),
        });
    }
    for idx_cid in [10_u32, 8, 10, 8, 19] {
        entry.extend([
            Instruction::CreateArray { dst: reg(9) },
            Instruction::ArrayPush {
                array: reg(9),
                value: reg(8),
            },
            Instruction::LoadConst {
                dst: reg(10),
                constant: cid(idx_cid),
            },
            Instruction::ArrayPush {
                array: reg(9),
                value: reg(10),
            },
            Instruction::Call {
                dst: reg(10),
                callee: reg(2),
                this_value: reg(4),
                arguments: reg(9),
            },
        ]);
        entry.extend(print_value(reg(10), 11));
    }
    entry.push(Instruction::Halt);

    // Function 1: `probe(x)` with a covering exception handler `[1, 14) -> 15`
    let probe = vec![
        Instruction::LoadConst {
            dst: reg(8),
            constant: cid(2),
        },
        Instruction::Unary {
            dst: reg(1),
            op: UnaryOp::Negate,
            operand: reg(0),
        },
        Instruction::LoadConst {
            dst: reg(2),
            constant: cid(8),
        },
        Instruction::Binary {
            dst: reg(2),
            op: BinaryOp::Divide,
            left: reg(2),
            right: reg(1),
        },
        Instruction::Unary {
            dst: reg(3),
            op: UnaryOp::Plus,
            operand: reg(0),
        },
        Instruction::Unary {
            dst: reg(4),
            op: UnaryOp::BitwiseNot,
            operand: reg(0),
        },
        Instruction::Unary {
            dst: reg(5),
            op: UnaryOp::LogicalNot,
            operand: reg(0),
        },
        Instruction::Unary {
            dst: reg(6),
            op: UnaryOp::Void,
            operand: reg(0),
        },
        Instruction::Unary {
            dst: reg(7),
            op: UnaryOp::ToPropertyKey,
            operand: reg(0),
        },
        Instruction::LoadConst {
            dst: reg(9),
            constant: cid(3),
        },
        Instruction::Binary {
            dst: reg(10),
            op: BinaryOp::Add,
            left: reg(1),
            right: reg(9),
        },
        Instruction::Binary {
            dst: reg(10),
            op: BinaryOp::Add,
            left: reg(10),
            right: reg(2),
        },
        Instruction::Binary {
            dst: reg(10),
            op: BinaryOp::Add,
            left: reg(10),
            right: reg(9),
        },
        Instruction::Binary {
            dst: reg(10),
            op: BinaryOp::Add,
            left: reg(10),
            right: reg(3),
        },
        Instruction::Jump {
            target: Pc::new(20),
        },
        // Handler at pc 15: `"caught:" + err.name`
        Instruction::LoadConst {
            dst: reg(9),
            constant: cid(5),
        },
        Instruction::GetProperty {
            dst: reg(9),
            object: reg(8),
            key: reg(9),
        },
        Instruction::LoadConst {
            dst: reg(10),
            constant: cid(4),
        },
        Instruction::Binary {
            dst: reg(10),
            op: BinaryOp::Add,
            left: reg(10),
            right: reg(9),
        },
        Instruction::Return { value: reg(10) },
        // Normal continuation at pc 20: append `,~x,!x,void x,key`
        Instruction::Binary {
            dst: reg(10),
            op: BinaryOp::Add,
            left: reg(10),
            right: reg(9),
        },
        Instruction::Binary {
            dst: reg(10),
            op: BinaryOp::Add,
            left: reg(10),
            right: reg(4),
        },
        Instruction::Binary {
            dst: reg(10),
            op: BinaryOp::Add,
            left: reg(10),
            right: reg(9),
        },
        Instruction::Binary {
            dst: reg(10),
            op: BinaryOp::Add,
            left: reg(10),
            right: reg(5),
        },
        Instruction::Binary {
            dst: reg(10),
            op: BinaryOp::Add,
            left: reg(10),
            right: reg(9),
        },
        Instruction::Binary {
            dst: reg(10),
            op: BinaryOp::Add,
            left: reg(10),
            right: reg(6),
        },
        Instruction::Binary {
            dst: reg(10),
            op: BinaryOp::Add,
            left: reg(10),
            right: reg(9),
        },
        Instruction::Binary {
            dst: reg(10),
            op: BinaryOp::Add,
            left: reg(10),
            right: reg(7),
        },
        Instruction::Return { value: reg(10) },
    ];
    let probe_handler = ExceptionHandler {
        start: Pc::new(1),
        end: Pc::new(14),
        handler: Pc::new(15),
        catch_register: reg(8),
    };

    // Function 2: `compound_inc(arr, idx)` -> `k = ToPropertyKey(idx); v = arr[k] + 1; arr[k] = v; return v`
    let compound_inc = vec![
        Instruction::Unary {
            dst: reg(2),
            op: UnaryOp::ToPropertyKey,
            operand: reg(1),
        },
        Instruction::GetProperty {
            dst: reg(3),
            object: reg(0),
            key: reg(2),
        },
        Instruction::LoadConst {
            dst: reg(4),
            constant: cid(8),
        },
        Instruction::Binary {
            dst: reg(3),
            op: BinaryOp::Add,
            left: reg(3),
            right: reg(4),
        },
        Instruction::SetProperty {
            object: reg(0),
            key: reg(2),
            value: reg(3),
        },
        Instruction::Return { value: reg(3) },
    ];

    // Function 3: `valueOf()` -> `-7`
    let value_of = vec![
        Instruction::LoadConst {
            dst: reg(0),
            constant: cid(11),
        },
        Instruction::Return { value: reg(0) },
    ];

    module_program(
        constants,
        vec![
            Function::new(None, 0, 0, 15, FunctionFlags::default(), entry, Vec::new()),
            Function::new(
                None,
                0,
                1,
                11,
                FunctionFlags::default(),
                probe,
                vec![probe_handler],
            ),
            Function::new(
                None,
                0,
                2,
                5,
                FunctionFlags::default(),
                compound_inc,
                Vec::new(),
            ),
            Function::new(
                None,
                0,
                0,
                1,
                FunctionFlags::default(),
                value_of,
                Vec::new(),
            ),
        ],
    )
}

#[test]
fn optimized_unary_operations_preserve_negative_zero_min_overflow_and_deopt_fuel_parity() {
    let program = unary_differential_program();
    let limits = Limits::default();
    let expected = interpreter(&program, &limits);
    assert_eq!(
        expected,
        Observable::Normal {
            stdout: b"-5,-0.2,5,-6,false,undefined,5
0,-Infinity,0,-1,true,undefined,0
7,0.14285714285714285,-7,6,false,undefined,-7
2147483648,4.656612873077393e-10,-2147483648,2147483647,false,undefined,-2147483648
0,Infinity,0,-1,true,undefined,0
-0.5,-2,0.5,-1,false,undefined,0.5
-2147483648,-4.656612873077393e-10,2147483648,2147483647,false,undefined,2147483648
NaN,NaN,NaN,-1,true,undefined,NaN
-Infinity,0,Infinity,-1,false,undefined,Infinity
0,-Infinity,0,-1,true,undefined,false
-9,-0.1111111111111111,9,-10,false,undefined,9
7,0.14285714285714285,-7,6,false,undefined,[object Object]
caught:TypeError
6
1
7
2
NaN
"
            .to_vec(),
            exit_code: 0,
        }
    );

    let (observed, report) = tiered(&program, &limits, eager_policy());
    assert_eq!(observed, expected);
    assert!(
        mix_summary(&report).deopts >= 1,
        "double and non-numeric operands must trigger unary guard deoptimization"
    );

    let failing =
        compile_jit_with_failing_guards(&program).expect("unary differential fixture compiles");
    let (forced, forced_report) = tiered_on(&failing, &program, &limits, eager_policy());
    assert_eq!(forced, expected);
    assert!(mix_summary(&forced_report).deopts >= 1);

    let mut low = 1_u64;
    let mut high = 2048_u64;
    while low < high {
        let mid = (low + high) / 2;
        let probe = Limits {
            fuel: mid,
            ..limits
        };
        if interpreter(&program, &probe) == expected {
            high = mid;
        } else {
            low = mid + 1;
        }
    }
    let exact_limits = Limits {
        fuel: low,
        ..limits
    };
    let short_limits = Limits {
        fuel: low - 1,
        ..limits
    };
    assert_eq!(interpreter(&program, &exact_limits), expected);
    assert_eq!(tiered(&program, &exact_limits, eager_policy()).0, expected);
    assert_eq!(
        tiered_on(&failing, &program, &exact_limits, eager_policy()).0,
        expected
    );
    assert_eq!(
        tiered(&program, &short_limits, eager_policy()).0,
        interpreter(&program, &short_limits)
    );
    assert_eq!(
        tiered_on(&failing, &program, &short_limits, eager_policy()).0,
        interpreter(&program, &short_limits)
    );
}

/// Random mixed chains of unary and binary operators over the shared operand
/// pool (starting with an `Int32`-only call so the first optimized compile uses
/// `SpeculativePlan::Int32`).
fn speculative_unary_binary_program(random: &mut Xorshift64) -> Program<Verified> {
    const STEPS: u32 = 8;
    const CALLS: usize = 6;
    let pool = operand_pool();
    let mut constants = vec![
        Constant::String(EcmaString::encode("entry")),
        Constant::String(EcmaString::encode("print")),
        Constant::Undefined,
        Constant::String(EcmaString::encode("valueOf")),
    ];
    constants.extend(pool.iter().cloned());

    let mut entry = vec![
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
        Instruction::CreateObject { dst: reg(3) },
        Instruction::LoadConst {
            dst: reg(4),
            constant: cid(3),
        },
        Instruction::SetProperty {
            object: reg(3),
            key: reg(4),
            value: reg(2),
        },
        Instruction::LoadConst {
            dst: reg(5),
            constant: cid(2),
        },
    ];
    for call in 0..CALLS {
        entry.push(Instruction::CreateArray { dst: reg(6) });
        for slot in [7, 8] {
            let choices = if call == 0 {
                POOL_INT32_COUNT
            } else {
                pool.len() + 1
            };
            let choice = random.below(choices);
            entry.push(if choice == pool.len() {
                Instruction::Move {
                    dst: reg(slot),
                    src: reg(3),
                }
            } else {
                Instruction::LoadConst {
                    dst: reg(slot),
                    constant: cid(POOL_BASE + choice as u32),
                }
            });
            entry.push(Instruction::ArrayPush {
                array: reg(6),
                value: reg(slot),
            });
        }
        entry.push(Instruction::Call {
            dst: reg(9),
            callee: reg(1),
            this_value: reg(5),
            arguments: reg(6),
        });
        entry.extend(print_value(reg(9), 10));
    }
    entry.push(Instruction::Halt);

    let mut mix = Vec::new();
    for step in 0..STEPS {
        let available = 2 + step as usize;
        if step % 2 == 0 {
            mix.push(Instruction::Unary {
                dst: reg(2 + step),
                op: SPECULATIVE_UNARY_OPERATORS[random.below(SPECULATIVE_UNARY_OPERATORS.len())],
                operand: reg(if step == 0 {
                    0
                } else {
                    random.below(available) as u32
                }),
            });
        } else {
            mix.push(Instruction::Binary {
                dst: reg(2 + step),
                op: SPECULATIVE_OPERATORS[random.below(SPECULATIVE_OPERATORS.len())],
                left: reg(1 + step),
                right: reg(random.below(available) as u32),
            });
        }
    }
    mix.push(Instruction::Return {
        value: reg(1 + STEPS),
    });

    let value_of = vec![
        Instruction::LoadConst {
            dst: reg(0),
            constant: cid(POOL_BASE + 3),
        },
        Instruction::Return { value: reg(0) },
    ];
    module_program(
        constants,
        vec![
            Function::new(None, 0, 0, 14, FunctionFlags::default(), entry, Vec::new()),
            Function::new(
                None,
                0,
                2,
                2 + STEPS,
                FunctionFlags::default(),
                mix,
                Vec::new(),
            ),
            Function::new(
                None,
                0,
                0,
                1,
                FunctionFlags::default(),
                value_of,
                Vec::new(),
            ),
        ],
    )
}

#[test]
fn speculative_unary_and_binary_mix_matches_interpreter_baseline_and_forced_deoptimization() {
    let eager = eager_policy();
    let baseline_only = WarmupPolicy {
        optimized_invocations: u32::MAX,
        ..eager
    };
    let limits = Limits::default();
    let mut random = Xorshift64(0x91e1_0da5_c773_41ab);
    let mut optimized_units = 0;
    let mut forced_deopts = 0;
    for case in 0..128 {
        let program = speculative_unary_binary_program(&mut random);
        let expected = interpreter(&program, &limits);

        let (baseline, _) = tiered(&program, &limits, baseline_only);
        assert_eq!(
            baseline, expected,
            "baseline-only unary/binary mismatch in case {case}"
        );

        let (optimized, report) = tiered(&program, &limits, eager);
        assert_eq!(
            optimized, expected,
            "optimized unary/binary mismatch in case {case}"
        );
        if mix_summary(&report).tier == Tier::Optimized {
            optimized_units += 1;
        }

        let failing = compile_jit_with_failing_guards(&program)
            .expect("unary/binary stress fixture must compile to native code");
        let (forced, report) = tiered_on(&failing, &program, &limits, eager);
        assert_eq!(
            forced, expected,
            "forced-deopt unary/binary mismatch in case {case}"
        );
        forced_deopts += mix_summary(&report).deopts;
    }
    assert!(
        optimized_units > 0,
        "no generated unary/binary program ever held the optimized tier"
    );
    assert!(
        forced_deopts > 0,
        "forced unary/binary guard failures never reached the deoptimization path"
    );
}
