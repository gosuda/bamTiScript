use super::*;
use bamts_bytecode::{
    Constant, ConstantId, EcmaString, Function as BytecodeFunction, FunctionFlags, Instruction, Pc,
    Register,
};
use cranelift_codegen::isa;

/// A frontend config for the host target, without naming `target_lexicon`.
fn host_config() -> TargetFrontendConfig {
    let flags = Flags::new(settings::builder());
    for name in [
        "x86_64",
        "aarch64",
        "riscv64",
        "s390x",
        "x86_64-unknown-linux-gnu",
    ] {
        if let Ok(builder) = isa::lookup_by_name(name)
            && let Ok(target) = builder.finish(flags.clone())
        {
            return target.frontend_config();
        }
    }
    panic!("no native ISA available for tests");
}

fn reg(index: u32) -> Register {
    Register::new(index)
}

fn func(
    register_count: u32,
    code: Vec<Instruction>,
    handlers: Vec<ExceptionHandler>,
) -> BytecodeFunction {
    BytecodeFunction::new(
        None,
        0,
        0,
        register_count,
        FunctionFlags::default(),
        code,
        handlers,
    )
}

fn verified(constants: Vec<Constant>, functions: Vec<BytecodeFunction>) -> Module<Verified> {
    Module::new(constants, functions, FunctionId::new(0))
        .verify()
        .expect("test module verifies")
}

fn single(function: BytecodeFunction) -> Module<Verified> {
    verified(vec![Constant::Undefined], vec![function])
}

#[test]
fn capture_count_metadata_is_surfaced() {
    // A function declaring leading capture cells surfaces that count as
    // lowering metadata so a backend/runtime need not re-derive it. Entry
    // init (capture cells then parameters) counts as definitely-initialized,
    // so the body may read its capture registers without a prior write.
    let function = BytecodeFunction::new(
        None,
        2, // capture_count
        1, // parameter_count
        4, // register_count (>= captures + params)
        FunctionFlags::default(),
        vec![
            Instruction::Move {
                dst: reg(3),
                src: reg(0), // a capture cell, initialized on entry
            },
            Instruction::Halt,
        ],
        Vec::new(),
    );
    let module = single(function);
    let lowered = lower_code_module(ModuleId::new(0), &module, host_config()).expect("lowers");
    assert_eq!(lowered.functions[0].capture_count, 2);
}

/// Load `Undefined` (constant 0) into `dst`; a cheap way to satisfy the
/// definite-initialization verifier before a register is read.
fn load_undef(dst: Register) -> Instruction {
    Instruction::LoadConst {
        dst,
        constant: ConstantId::new(0),
    }
}

fn clif_of(module: &Module<Verified>) -> String {
    let lowered = lower_code_module(ModuleId::new(0), module, host_config()).expect("lowers");
    lowered.functions[0].clif.display().to_string()
}

/// Lower a module and return the single function's helpers and CLIF text.
fn lower_one(module: &Module<Verified>) -> (Vec<Helper>, String) {
    let lowered = lower_code_module(ModuleId::new(0), module, host_config()).expect("lowers");
    let function = &lowered.functions[0];
    (
        function.helpers.clone(),
        function.clif.display().to_string(),
    )
}

#[test]
fn entry_signature_is_the_native_abi() {
    let module = single(func(1, vec![Instruction::Halt], Vec::new()));
    let lowered = lower_code_module(ModuleId::new(0), &module, host_config()).expect("lowers");
    let function = &lowered.functions[0];
    let signature = &function.signature;
    assert_eq!(signature.params.len(), 2);
    assert_eq!(signature.params[0].value_type, types::I64);
    assert_eq!(signature.params[1].value_type, types::I64);
    assert_eq!(signature.returns.len(), 1);
    assert_eq!(signature.returns[0].value_type, types::I32);
    assert_eq!(function.symbol, "bamts_m0_fn_0");
    assert_eq!(function.id.get(), 0);
    assert_eq!(lowered.entry.get(), 0);
}

#[test]
fn halt_only_function_returns_normal_with_undefined() {
    let module = single(func(1, vec![Instruction::Halt], Vec::new()));
    let clif = clif_of(&module);
    // Single entry (token 0): no resume-token load.
    assert!(
        !clif.contains("load.i32"),
        "no dispatch load expected:\n{clif}"
    );
    assert!(
        clif.contains("0x7ffb_0000_0000_0000"),
        "undefined store missing:\n{clif}"
    );
    assert!(clif.contains("return"), "must return:\n{clif}");
    let lowered = lower_code_module(ModuleId::new(0), &module, host_config()).expect("lowers");
    assert_eq!(lowered.functions[0].helpers, vec![Helper::ConsumeFuel]);
    assert_eq!(lowered.functions[0].entry_points, vec![0]);
}

#[test]
fn helper_index_table_is_a_stable_bijection() {
    // Every helper round-trips through its external index, and the table
    // covers a dense 0..=52 range with unique symbols.
    let helpers = [
        Helper::LoadConstant,
        Helper::Unary,
        Helper::Binary,
        Helper::CreateObject,
        Helper::CreateArray,
        Helper::CreateClosure,
        Helper::GetProperty,
        Helper::SetProperty,
        Helper::DeleteProperty,
        Helper::Call,
        Helper::Construct,
        Helper::Import,
        Helper::Truthy,
        Helper::ResumeValue,
        Helper::DefineAccessor,
        Helper::LoadGlobal,
        Helper::StoreGlobal,
        Helper::TypeOfGlobal,
        Helper::LoadThis,
        Helper::LoadArguments,
        Helper::LoadNewTarget,
        Helper::ArrayPush,
        Helper::ArrayExtend,
        Helper::ObjectSpread,
        Helper::SetPrototype,
        Helper::CreatePrivateName,
        Helper::CreateRegExp,
        Helper::GetIterator,
        Helper::IteratorNext,
        Helper::Export,
        Helper::ConsumeFuel,
        Helper::CreateCell,
        Helper::IteratorStep,
        Helper::IteratorResult,
        Helper::IteratorClose,
        Helper::RequireCloseResult,
        Helper::ToObject,
        Helper::ImportDynamic,
        Helper::LoadImportMeta,
        Helper::DisposeCapture,
        Helper::SuppressError,
        Helper::ConstructWithNewTarget,
        Helper::DefineDataProperty,
        Helper::LoadOwnDescriptorSlot,
        Helper::DefineOwnDescriptorSlot,
        Helper::WithHasBinding,
        Helper::ResumeMode,
        Helper::GetSuper,
        Helper::SetSuper,
        Helper::ImportAttributes,
        Helper::ImportDynamicAttributes,
        Helper::CopyDataProperties,
        Helper::GetTemplateObject,
        Helper::RequireGlobalBinding,
        Helper::ThrowIntrinsicError,
        Helper::ArrayGetNumber,
        Helper::ArraySetNumber,
    ];
    let mut symbols = BTreeSet::new();
    for (expected_index, helper) in helpers.iter().copied().enumerate() {
        let index = helper.external_index();
        assert_eq!(index as usize, expected_index, "dense index for {helper:?}");
        assert_eq!(
            Helper::from_external_index(index),
            Some(helper),
            "round-trip for {helper:?}"
        );
        assert!(symbols.insert(helper.symbol()), "unique symbol {helper:?}");
    }
    assert_eq!(symbols.len(), 57);
    assert_eq!(Helper::from_external_index(57), None);
}
#[test]
fn iterator_close_helpers_use_the_pinned_abis() {
    let module = single(func(
        3,
        vec![
            load_undef(reg(0)),
            Instruction::IteratorClose {
                result: reg(1),
                called: reg(2),
                iterator: reg(0),
                mode: IteratorCloseMode::Propagate,
            },
            Instruction::RequireCloseResult {
                result: reg(1),
                called: reg(2),
            },
            Instruction::DisposeCapture {
                method: reg(1),
                kind: reg(2),
                src: reg(0),
                hint: DisposeHint::Async,
            },
            Instruction::SuppressError {
                dst: reg(1),
                error: reg(0),
                suppressed: reg(1),
            },
            Instruction::Halt,
        ],
        Vec::new(),
    ));
    let (helpers, clif) = lower_one(&module);
    assert!(helpers.contains(&Helper::IteratorClose));
    assert!(helpers.contains(&Helper::RequireCloseResult));
    assert!(helpers.contains(&Helper::DisposeCapture));
    assert!(helpers.contains(&Helper::SuppressError));
    assert_eq!(Helper::IteratorClose.external_index(), 34);
    assert_eq!(Helper::RequireCloseResult.external_index(), 35);
    assert_eq!(Helper::DisposeCapture.external_index(), 39);
    assert_eq!(Helper::SuppressError.external_index(), 40);
    assert!(
        clif.contains("(i64, i64, i32, i32, i64) -> i32"),
        "iterator-close helper sig wrong:\n{clif}"
    );
    assert!(
        clif.contains("(i64, i64, i64, i64) -> i32"),
        "require-close-result helper sig wrong:\n{clif}"
    );
    assert!(
        clif.contains("u1:39"),
        "dispose-capture helper import missing:\n{clif}"
    );
}

#[test]
fn load_const_routes_through_the_constant_helper() {
    let module = single(func(
        1,
        vec![load_undef(reg(0)), Instruction::Halt],
        Vec::new(),
    ));
    let (helpers, clif) = lower_one(&module);
    assert_eq!(helpers, vec![Helper::LoadConstant, Helper::ConsumeFuel]);
    assert_eq!(Helper::LoadConstant.symbol(), "bamts_load_constant");
    assert_eq!(Helper::LoadConstant.external_index(), 0);
    assert_eq!(Helper::from_external_index(0), Some(Helper::LoadConstant));
    assert!(
        clif.contains("u1:0"),
        "constant helper import missing:\n{clif}"
    );
    assert!(
        clif.contains("(i64, i32, i64) -> i32"),
        "constant helper sig wrong:\n{clif}"
    );
    assert!(clif.contains("call"), "helper call missing:\n{clif}");
}

#[test]
fn binary_routes_through_the_binary_helper() {
    let code = vec![
        load_undef(reg(0)),
        load_undef(reg(1)),
        Instruction::Binary {
            dst: reg(2),
            op: BinaryOp::Add,
            left: reg(0),
            right: reg(1),
        },
        Instruction::Halt,
    ];
    let module = single(func(3, code, Vec::new()));
    let (helpers, clif) = lower_one(&module);
    assert!(helpers.contains(&Helper::Binary));
    assert_eq!(Helper::Binary.external_index(), 2);
    assert!(
        clif.contains("u1:2"),
        "binary helper import missing:\n{clif}"
    );
    assert!(
        clif.contains("(i64, i32, i64, i64, i64) -> i32"),
        "binary helper sig wrong:\n{clif}"
    );
}

#[test]
fn unary_routes_through_the_unary_helper() {
    let code = vec![
        load_undef(reg(0)),
        Instruction::Unary {
            dst: reg(1),
            op: UnaryOp::Negate,
            operand: reg(0),
        },
        Instruction::Halt,
    ];
    let module = single(func(2, code, Vec::new()));
    let (helpers, clif) = lower_one(&module);
    assert!(helpers.contains(&Helper::Unary));
    assert!(
        clif.contains("u1:1"),
        "unary helper import missing:\n{clif}"
    );
    assert!(
        clif.contains("(i64, i32, i64, i64) -> i32"),
        "unary helper sig wrong:\n{clif}"
    );
}

#[test]
fn move_copies_registers_without_a_helper() {
    let code = vec![
        load_undef(reg(0)),
        Instruction::Move {
            dst: reg(1),
            src: reg(0),
        },
        Instruction::Halt,
    ];
    let module = single(func(2, code, Vec::new()));
    let (helpers, _) = lower_one(&module);
    // Move introduces only its explicit instruction-budget helper.
    assert_eq!(helpers, vec![Helper::LoadConstant, Helper::ConsumeFuel]);
}

#[test]
fn reachable_inline_pcs_each_emit_one_fuel_charge() {
    let code = vec![
        load_undef(reg(0)),
        Instruction::Move {
            dst: reg(1),
            src: reg(0),
        },
        Instruction::Jump { target: Pc::new(4) },
        Instruction::Binary {
            dst: reg(0),
            op: BinaryOp::Add,
            left: reg(0),
            right: reg(0),
        },
        Instruction::Halt,
    ];
    let module = single(func(2, code, Vec::new()));
    let (helpers, clif) = lower_one(&module);
    assert_eq!(helpers, vec![Helper::LoadConstant, Helper::ConsumeFuel]);

    let declaration = clif
        .lines()
        .find(|line| line.contains("u1:30"))
        .expect("consume-fuel import");
    let function_ref = declaration
        .split_whitespace()
        .next()
        .expect("helper function reference");
    assert_eq!(
        clif.matches(&format!("call {function_ref}")).count(),
        3,
        "Move, Jump, and Halt each charge once; LoadConst and unreachable Binary do not:\n{clif}"
    );
}

#[test]
fn conditional_branch_coerces_via_truthy() {
    // r0 = undef; if truthy(r0) goto 3 else fall to 2; both halt.
    let code = vec![
        load_undef(reg(0)),
        Instruction::JumpIfTrue {
            condition: reg(0),
            target: Pc::new(3),
        },
        Instruction::Halt,
        Instruction::Halt,
    ];
    let module = single(func(1, code, Vec::new()));
    let (helpers, clif) = lower_one(&module);
    assert!(helpers.contains(&Helper::Truthy));
    assert_eq!(Helper::Truthy.external_index(), 12);
    assert!(
        clif.contains("u1:12"),
        "truthy helper import missing:\n{clif}"
    );
    // Truthy is total: two i64 params, one i32 result, no out-parameter.
    assert!(
        clif.contains("(i64, i64) -> i32"),
        "truthy helper sig wrong:\n{clif}"
    );
    assert!(clif.contains("brif"), "conditional branch missing:\n{clif}");
}

#[test]
fn jump_if_false_branches_with_inverted_polarity() {
    // pc0: r0 = undef. pc1: if !truthy(r0) goto pc3 else fall to pc2.
    // The truthy edge must fall through to pc2; the falsy edge must reach
    // the jump target pc3 — the argument-swapped mirror of JumpIfTrue.
    let code = vec![
        load_undef(reg(0)),
        Instruction::JumpIfFalse {
            condition: reg(0),
            target: Pc::new(3),
        },
        Instruction::Halt,
        Instruction::Halt,
    ];
    let module = single(func(1, code, Vec::new()));
    let (helpers, clif) = lower_one(&module);
    assert!(helpers.contains(&Helper::Truthy));
    let truthy_declaration = clif
        .lines()
        .find(|line| line.contains("u1:12"))
        .expect("truthy import");
    let truthy_ref = truthy_declaration
        .split_whitespace()
        .next()
        .expect("truthy function reference");
    let mut lines = clif.lines();
    lines
        .find(|line| line.contains(&format!("call {truthy_ref}")))
        .expect("truthy call");
    let brif = lines
        .find(|line| line.contains("brif"))
        .expect("conditional branch missing");
    let edges: Vec<u32> = brif
        .split(|c: char| !c.is_ascii_alphanumeric())
        .filter_map(|token| token.strip_prefix("block").and_then(|n| n.parse().ok()))
        .collect();
    assert_eq!(
        edges.len(),
        2,
        "conditional brif has two block edges:\n{clif}"
    );
    assert!(
        edges[0] < edges[1],
        "JumpIfFalse polarity: truthy edge must target the earlier fallthrough block:\n{clif}"
    );
}

#[test]
fn create_closure_passes_the_captures_value_not_an_index() {
    // r0 = undef (captures array placeholder); r1 = closure(fn 0, captures r0).
    let code = vec![
        load_undef(reg(0)),
        Instruction::CreateClosure {
            dst: reg(1),
            function: FunctionId::new(0),
            captures: reg(0),
        },
        Instruction::Halt,
    ];
    let module = single(func(2, code, Vec::new()));
    let (helpers, clif) = lower_one(&module);
    assert!(helpers.contains(&Helper::CreateClosure));
    assert_eq!(Helper::CreateClosure.external_index(), 5);
    assert!(
        clif.contains("u1:5"),
        "closure helper import missing:\n{clif}"
    );
    // (frame, function_id:i32, captures:i64, out) -> tag.
    assert!(
        clif.contains("(i64, i32, i64, i64) -> i32"),
        "closure helper sig wrong:\n{clif}"
    );
    // The captures register (r0) is loaded and passed as a value; the args
    // path performs no pointer arithmetic.
    assert!(
        !clif.contains("iadd"),
        "closure captures must be a value, not a computed pointer:\n{clif}"
    );
}

#[test]
fn call_passes_arguments_as_a_value_without_pointer_math() {
    // r0..r2 = undef; r3 = call r0 with this=r1 and arguments array r2.
    let code = vec![
        load_undef(reg(0)),
        load_undef(reg(1)),
        load_undef(reg(2)),
        Instruction::Call {
            dst: reg(3),
            callee: reg(0),
            this_value: reg(1),
            arguments: reg(2),
        },
        Instruction::Halt,
    ];
    let module = single(func(4, code, Vec::new()));
    let (helpers, clif) = lower_one(&module);
    assert!(helpers.contains(&Helper::Call));
    assert_eq!(Helper::Call.external_index(), 9);
    assert!(clif.contains("u1:9"), "call helper import missing:\n{clif}");
    // (frame, callee, this, arguments, out) -> tag; arguments is a value.
    assert!(
        clif.contains("(i64, i64, i64, i64, i64) -> i32"),
        "call helper sig wrong:\n{clif}"
    );
    // No fixed window: the arguments array is a register value, not a
    // computed base pointer.
    assert!(
        !clif.contains("iadd"),
        "arguments must be a value, not a window pointer:\n{clif}"
    );
}

#[test]
fn construct_passes_arguments_as_a_value() {
    let code = vec![
        load_undef(reg(0)),
        load_undef(reg(1)),
        Instruction::Construct {
            dst: reg(2),
            callee: reg(0),
            arguments: reg(1),
        },
        Instruction::Halt,
    ];
    let module = single(func(3, code, Vec::new()));
    let (helpers, clif) = lower_one(&module);
    assert!(helpers.contains(&Helper::Construct));
    assert_eq!(Helper::Construct.external_index(), 10);
    assert!(clif.contains("u1:10"), "construct import missing:\n{clif}");
    assert!(
        clif.contains("(i64, i64, i64, i64) -> i32"),
        "construct helper sig wrong:\n{clif}"
    );
}

#[test]
fn construct_with_new_target_uses_call_shaped_five_i64_abi() {
    // r0 = callee; r1 = new_target; r2 = arguments array; r3 = dst.
    let code = vec![
        load_undef(reg(0)),
        load_undef(reg(1)),
        load_undef(reg(2)),
        Instruction::ConstructWithNewTarget {
            dst: reg(3),
            callee: reg(0),
            new_target: reg(1),
            arguments: reg(2),
        },
        Instruction::Halt,
    ];
    let module = single(func(4, code, Vec::new()));
    let (helpers, clif) = lower_one(&module);
    assert!(helpers.contains(&Helper::ConstructWithNewTarget));
    assert_eq!(Helper::ConstructWithNewTarget.external_index(), 41);
    assert_eq!(
        Helper::ConstructWithNewTarget.symbol(),
        "bamts_construct_with_new_target"
    );
    assert_eq!(Helper::Construct.external_index(), 10);
    assert!(
        clif.contains("u1:41"),
        "construct-with-new-target import missing:\n{clif}"
    );
    assert!(
        clif.contains("(i64, i64, i64, i64, i64) -> i32"),
        "construct-with-new-target must share Call's five-I64 ABI:\n{clif}"
    );
    assert!(
        !clif.contains("iadd"),
        "arguments must be a value, not a window pointer:\n{clif}"
    );
}

#[test]
fn define_data_property_uses_call_shaped_five_i64_abi() {
    // r0 = object; r1 = key; r2 = value. No destination register.
    let code = vec![
        Instruction::CreateObject { dst: reg(0) },
        load_undef(reg(1)),
        load_undef(reg(2)),
        Instruction::DefineDataProperty {
            object: reg(0),
            key: reg(1),
            value: reg(2),
        },
        Instruction::Halt,
    ];
    let module = single(func(3, code, Vec::new()));
    let (helpers, clif) = lower_one(&module);
    assert!(helpers.contains(&Helper::DefineDataProperty));
    assert_eq!(Helper::DefineDataProperty.external_index(), 42);
    assert_eq!(
        Helper::DefineDataProperty.symbol(),
        "bamts_define_data_property"
    );
    assert_eq!(Helper::SetProperty.external_index(), 7);
    assert!(
        clif.contains("u1:42"),
        "define-data-property import missing:\n{clif}"
    );
    assert!(
        clif.contains("(i64, i64, i64, i64, i64) -> i32"),
        "define-data-property must share Call's five-I64 ABI:\n{clif}"
    );
}

#[test]
fn load_own_descriptor_slot_uses_object_key_slot_abi() {
    let code = vec![
        Instruction::CreateObject { dst: reg(0) },
        load_undef(reg(1)),
        Instruction::LoadOwnDescriptorSlot {
            dst: reg(2),
            object: reg(0),
            key: reg(1),
            slot: DescriptorSlot::Getter,
        },
        Instruction::Halt,
    ];
    let module = single(func(3, code, Vec::new()));
    let (helpers, clif) = lower_one(&module);
    assert!(helpers.contains(&Helper::LoadOwnDescriptorSlot));
    assert_eq!(Helper::LoadOwnDescriptorSlot.external_index(), 43);
    assert_eq!(
        Helper::LoadOwnDescriptorSlot.symbol(),
        "bamts_load_own_descriptor_slot"
    );
    assert!(
        clif.contains("u1:43"),
        "load-own-descriptor-slot import missing:\n{clif}"
    );
    assert!(
        clif.contains("(i64, i64, i64, i32, i64) -> i32"),
        "load-own-descriptor-slot ABI wrong:\n{clif}"
    );
}

#[test]
fn define_own_descriptor_slot_uses_define_accessor_shaped_abi() {
    let code = vec![
        Instruction::CreateObject { dst: reg(0) },
        load_undef(reg(1)),
        load_undef(reg(2)),
        Instruction::DefineOwnDescriptorSlot {
            object: reg(0),
            key: reg(1),
            src: reg(2),
            slot: DescriptorSlot::Value,
        },
        Instruction::Halt,
    ];
    let module = single(func(3, code, Vec::new()));
    let (helpers, clif) = lower_one(&module);
    assert!(helpers.contains(&Helper::DefineOwnDescriptorSlot));
    assert_eq!(Helper::DefineOwnDescriptorSlot.external_index(), 44);
    assert_eq!(
        Helper::DefineOwnDescriptorSlot.symbol(),
        "bamts_define_own_descriptor_slot"
    );
    assert_eq!(Helper::DefineAccessor.external_index(), 14);
    assert!(
        clif.contains("u1:44"),
        "define-own-descriptor-slot import missing:\n{clif}"
    );
    assert!(
        clif.contains("(i64, i64, i64, i64, i32, i64) -> i32"),
        "define-own-descriptor-slot must share DefineAccessor ABI:\n{clif}"
    );
}

#[test]
fn with_has_binding_uses_get_property_shaped_abi() {
    let code = vec![
        Instruction::CreateObject { dst: reg(0) },
        load_undef(reg(1)),
        Instruction::WithHasBinding {
            dst: reg(2),
            object: reg(0),
            key: reg(1),
        },
        Instruction::Halt,
    ];
    let module = single(func(3, code, Vec::new()));
    let (helpers, clif) = lower_one(&module);
    assert!(helpers.contains(&Helper::WithHasBinding));
    assert_eq!(Helper::WithHasBinding.external_index(), 45);
    assert_eq!(Helper::WithHasBinding.symbol(), "bamts_with_has_binding");
    assert!(
        clif.contains("u1:45"),
        "with-has-binding import missing:\n{clif}"
    );
    assert!(
        clif.contains("(i64, i64, i64, i64) -> i32"),
        "with-has-binding ABI wrong:\n{clif}"
    );
}

#[test]
fn calls_scale_past_fixed_window_via_arguments_array() {
    // A single arguments-array register removes any fixed-window ceiling:
    // there is no arg_count operand and no per-argument addressing at all.
    let code = vec![
        load_undef(reg(0)),
        load_undef(reg(1)),
        load_undef(reg(2)),
        Instruction::Call {
            dst: reg(3),
            callee: reg(0),
            this_value: reg(1),
            arguments: reg(2),
        },
        Instruction::Halt,
    ];
    let module = single(func(4, code, Vec::new()));
    let (_, clif) = lower_one(&module);
    // The call carries exactly one arguments operand regardless of arity.
    assert!(
        !clif.contains("iadd"),
        "no window arithmetic for any arity:\n{clif}"
    );
}

#[test]
fn property_access_uses_a_register_key() {
    // r0 = object; r1 = key value; r2 = r0[r1]; r0[r1] = r1; delete r0[r1].
    let code = vec![
        Instruction::CreateObject { dst: reg(0) },
        load_undef(reg(1)),
        Instruction::GetProperty {
            dst: reg(2),
            object: reg(0),
            key: reg(1),
        },
        Instruction::SetProperty {
            object: reg(0),
            key: reg(1),
            value: reg(1),
        },
        Instruction::DeleteProperty {
            dst: reg(3),
            object: reg(0),
            key: reg(1),
        },
        Instruction::Halt,
    ];
    let module = single(func(4, code, Vec::new()));
    let (helpers, clif) = lower_one(&module);
    assert!(helpers.contains(&Helper::GetProperty));
    assert!(helpers.contains(&Helper::SetProperty));
    assert!(helpers.contains(&Helper::DeleteProperty));
    assert!(
        clif.contains("u1:6"),
        "get-property import missing:\n{clif}"
    );
    assert!(
        clif.contains("u1:7"),
        "set-property import missing:\n{clif}"
    );
    assert!(
        clif.contains("u1:8"),
        "delete-property import missing:\n{clif}"
    );
    assert!(
        clif.contains("(i64, i64, i64, i32, i64) -> i32"),
        "get property sig wrong (register key):\n{clif}"
    );
    assert!(
        clif.contains("(i64, i64, i64, i64) -> i32"),
        "delete property sig wrong (register key):\n{clif}"
    );
    assert!(
        clif.contains("(i64, i64, i64, i64, i32, i64) -> i32"),
        "set property sig wrong (register key):\n{clif}"
    );
}

#[test]
fn define_accessor_carries_a_kind_selector() {
    let code = vec![
        Instruction::CreateObject { dst: reg(0) },
        load_undef(reg(1)),
        load_undef(reg(2)),
        Instruction::DefineAccessor {
            object: reg(0),
            key: reg(1),
            accessor: reg(2),
            kind: AccessorKind::Getter,
        },
        Instruction::Halt,
    ];
    let module = single(func(3, code, Vec::new()));
    let (helpers, clif) = lower_one(&module);
    assert!(helpers.contains(&Helper::DefineAccessor));
    assert_eq!(Helper::DefineAccessor.external_index(), 14);
    assert!(clif.contains("u1:14"), "accessor import missing:\n{clif}");
    // (frame, object, key, accessor, kind:i32, out) -> tag.
    assert!(
        clif.contains("(i64, i64, i64, i64, i32, i64) -> i32"),
        "accessor helper sig wrong:\n{clif}"
    );
}

#[test]
fn globals_lower_to_load_store_and_typeof_helpers() {
    let code = vec![
        Instruction::LoadGlobal {
            dst: reg(0),
            name: ConstantId::new(0),
        },
        Instruction::StoreGlobal {
            name: ConstantId::new(0),
            value: reg(0),
        },
        Instruction::TypeOfGlobal {
            dst: reg(1),
            name: ConstantId::new(0),
        },
        Instruction::Halt,
    ];
    let module = verified(
        vec![Constant::String(EcmaString::encode("g"))],
        vec![func(2, code, Vec::new())],
    );
    let (helpers, clif) = lower_one(&module);
    assert!(helpers.contains(&Helper::LoadGlobal));
    assert!(helpers.contains(&Helper::StoreGlobal));
    assert!(helpers.contains(&Helper::TypeOfGlobal));
    assert!(
        clif.contains("u1:15"),
        "load-global import missing:\n{clif}"
    );
    assert!(
        clif.contains("u1:16"),
        "store-global import missing:\n{clif}"
    );
    assert!(
        clif.contains("u1:17"),
        "typeof-global import missing:\n{clif}"
    );
}

#[test]
fn this_arguments_new_target_are_total_and_unhandled() {
    // Total helpers (no throw) still write out.value; even under a covering
    // handler they must not mark the handler reachable, so LoadThis under a
    // handler still lowers cleanly with no handler routing helper.
    let code = vec![
        Instruction::LoadThis { dst: reg(0) },
        Instruction::LoadArguments { dst: reg(1) },
        Instruction::LoadNewTarget { dst: reg(2) },
        Instruction::Halt,
    ];
    let module = single(func(3, code, Vec::new()));
    let (helpers, clif) = lower_one(&module);
    assert!(helpers.contains(&Helper::LoadThis));
    assert!(helpers.contains(&Helper::LoadArguments));
    assert!(helpers.contains(&Helper::LoadNewTarget));
    assert!(clif.contains("u1:18"), "load-this import missing:\n{clif}");
    assert!(
        clif.contains("u1:19"),
        "load-arguments import missing:\n{clif}"
    );
    assert!(
        clif.contains("u1:20"),
        "load-new-target import missing:\n{clif}"
    );
}

#[test]
fn total_helper_under_handler_does_not_emit_handler_edge() {
    // A handler covers a total (non-throwing) TypeOfGlobal. Because it can
    // never throw, the handler pc is unreachable and not emitted; lowering
    // must still succeed (the abnormal edge propagates rather than jumping
    // to a non-existent block).
    let code = vec![
        Instruction::TypeOfGlobal {
            dst: reg(0),
            name: ConstantId::new(0),
        },
        Instruction::Halt,
        // pc 2: would-be handler, unreachable via the total op.
        load_undef(reg(0)),
        Instruction::Halt,
    ];
    let handlers = vec![ExceptionHandler {
        start: Pc::new(0),
        end: Pc::new(1),
        handler: Pc::new(2),
        catch_register: reg(0),
    }];
    let module = verified(
        vec![Constant::String(EcmaString::encode("g"))],
        vec![func(1, code, handlers)],
    );
    // Must lower without panicking on a missing handler block.
    let lowered = lower_code_module(ModuleId::new(0), &module, host_config()).expect("lowers");
    assert!(lowered.functions[0].helpers.contains(&Helper::TypeOfGlobal));
}

#[test]
fn arrays_and_spreads_lower_to_their_helpers() {
    let code = vec![
        Instruction::CreateArray { dst: reg(0) },
        load_undef(reg(1)),
        Instruction::ArrayPush {
            array: reg(0),
            value: reg(1),
        },
        Instruction::ArrayExtend {
            array: reg(0),
            iterable: reg(1),
        },
        Instruction::CreateObject { dst: reg(2) },
        Instruction::ObjectSpread {
            target: reg(2),
            source: reg(1),
        },
        Instruction::Halt,
    ];
    let module = single(func(3, code, Vec::new()));
    let (helpers, clif) = lower_one(&module);
    assert!(helpers.contains(&Helper::ArrayPush));
    assert!(helpers.contains(&Helper::ArrayExtend));
    assert!(helpers.contains(&Helper::ObjectSpread));
    assert!(clif.contains("u1:21"), "array-push import missing:\n{clif}");
    assert!(
        clif.contains("u1:22"),
        "array-extend import missing:\n{clif}"
    );
    assert!(
        clif.contains("u1:23"),
        "object-spread import missing:\n{clif}"
    );
}

#[test]
fn prototype_private_and_regexp_lower_to_their_helpers() {
    let code = vec![
        Instruction::CreateObject { dst: reg(0) },
        Instruction::CreateObject { dst: reg(1) },
        Instruction::SetPrototype {
            object: reg(0),
            prototype: reg(1),
        },
        Instruction::CreatePrivateName {
            dst: reg(2),
            description: ConstantId::new(0),
        },
        Instruction::CreateRegExp {
            dst: reg(3),
            pattern: ConstantId::new(0),
            flags: ConstantId::new(1),
        },
        Instruction::Halt,
    ];
    let module = verified(
        vec![
            Constant::String(EcmaString::encode("p")),
            Constant::String(EcmaString::encode("g")),
        ],
        vec![func(4, code, Vec::new())],
    );
    let (helpers, clif) = lower_one(&module);
    assert!(helpers.contains(&Helper::SetPrototype));
    assert!(helpers.contains(&Helper::CreatePrivateName));
    assert!(helpers.contains(&Helper::CreateRegExp));
    assert!(
        clif.contains("u1:24"),
        "set-prototype import missing:\n{clif}"
    );
    assert!(
        clif.contains("u1:25"),
        "private-name import missing:\n{clif}"
    );
    assert!(clif.contains("u1:26"), "regexp import missing:\n{clif}");
    // RegExp carries two i32 constant selectors.
    assert!(
        clif.contains("(i64, i32, i32, i64) -> i32"),
        "regexp helper sig wrong:\n{clif}"
    );
}

#[test]
fn get_iterator_carries_a_kind_selector() {
    let code = vec![
        load_undef(reg(0)),
        Instruction::GetIterator {
            dst: reg(1),
            src: reg(0),
            kind: IteratorKind::Sync,
        },
        Instruction::Halt,
    ];
    let module = single(func(2, code, Vec::new()));
    let (helpers, clif) = lower_one(&module);
    assert!(helpers.contains(&Helper::GetIterator));
    assert_eq!(Helper::GetIterator.external_index(), 27);
    assert!(
        clif.contains("u1:27"),
        "get-iterator import missing:\n{clif}"
    );
    // (frame, src:i64, kind:i32, out) -> tag.
    assert!(
        clif.contains("(i64, i64, i32, i64) -> i32"),
        "get-iterator helper sig wrong:\n{clif}"
    );
}

#[test]
fn iterator_next_writes_both_done_and_value_registers() {
    // r0 = iterator; IteratorNext done=r1 value=r2 iterator=r0.
    let code = vec![
        load_undef(reg(0)),
        Instruction::IteratorNext {
            done: reg(1),
            value: reg(2),
            iterator: reg(0),
        },
        Instruction::Halt,
    ];
    let module = single(func(3, code, Vec::new()));
    let (helpers, clif) = lower_one(&module);
    assert!(helpers.contains(&Helper::IteratorNext));
    assert_eq!(Helper::IteratorNext.external_index(), 28);
    assert!(
        clif.contains("u1:28"),
        "iterator-next import missing:\n{clif}"
    );
    // (frame, iterator:i64, done_reg:i32, value_reg:i32, out) -> tag: the two
    // destination register indices are passed so the helper writes both.
    assert!(
        clif.contains("(i64, i64, i32, i32, i64) -> i32"),
        "iterator-next helper sig wrong:\n{clif}"
    );
    // Both destination register indices (r1 -> 1, r2 -> 2) are materialized
    // as i32 constants and handed to the helper.
    assert!(
        clif.contains("iconst.i32 1") && clif.contains("iconst.i32 2"),
        "both destination register indices must be passed:\n{clif}"
    );
}

#[test]
fn iterator_next_under_handler_binds_catch_on_throw() {
    // A throwing IteratorNext under a handler routes its Throw to the catch.
    let code = vec![
        load_undef(reg(0)),
        Instruction::IteratorNext {
            done: reg(1),
            value: reg(2),
            iterator: reg(0),
        },
        Instruction::Halt,
        // pc 3: handler.
        Instruction::Halt,
    ];
    let handlers = vec![ExceptionHandler {
        start: Pc::new(0),
        end: Pc::new(3),
        handler: Pc::new(3),
        catch_register: reg(0),
    }];
    let module = single(func(3, code, handlers));
    let clif = clif_of(&module);
    // Normal-vs-abnormal then throw-vs-propagate around the throwing op.
    let brif_count = clif.matches("brif").count();
    assert!(
        brif_count >= 2,
        "expected handler routing brifs, got {brif_count}:\n{clif}"
    );
}

#[test]
fn iterator_step_routes_its_raw_result_through_the_step_helper() {
    // r0 = iterator; IteratorStep dst=r1 iterator=r0.
    let code = vec![
        load_undef(reg(0)),
        Instruction::IteratorStep {
            dst: reg(1),
            iterator: reg(0),
        },
        Instruction::Halt,
    ];
    let module = single(func(2, code, Vec::new()));
    let (helpers, clif) = lower_one(&module);
    assert!(helpers.contains(&Helper::IteratorStep));
    assert_eq!(Helper::IteratorStep.external_index(), 32);
    assert!(
        clif.contains("u1:32"),
        "iterator-step import missing:\n{clif}"
    );
    // (frame, iterator:i64, out) -> tag: one value operand, result via out.
    assert!(
        clif.contains("(i64, i64, i64) -> i32"),
        "iterator-step helper sig wrong:\n{clif}"
    );
}

#[test]
fn iterator_result_writes_both_done_and_value_registers() {
    // r0 = raw result; IteratorResult done=r1 value=r2 result=r0.
    let code = vec![
        load_undef(reg(0)),
        Instruction::IteratorResult {
            done: reg(1),
            value: reg(2),
            result: reg(0),
        },
        Instruction::Halt,
    ];
    let module = single(func(3, code, Vec::new()));
    let (helpers, clif) = lower_one(&module);
    assert!(helpers.contains(&Helper::IteratorResult));
    assert_eq!(Helper::IteratorResult.external_index(), 33);
    assert!(
        clif.contains("u1:33"),
        "iterator-result import missing:\n{clif}"
    );
    // (frame, result:i64, done_reg:i32, value_reg:i32, out) -> tag: the two
    // destination register indices are passed so the helper writes both.
    assert!(
        clif.contains("(i64, i64, i32, i32, i64) -> i32"),
        "iterator-result helper sig wrong:\n{clif}"
    );
    // Both destination register indices (r1 -> 1, r2 -> 2) are materialized
    // as i32 constants and handed to the helper.
    assert!(
        clif.contains("iconst.i32 1") && clif.contains("iconst.i32 2"),
        "both destination register indices must be passed:\n{clif}"
    );
}

#[test]
fn export_lowers_to_the_export_helper() {
    let code = vec![
        load_undef(reg(0)),
        Instruction::Export {
            name: ConstantId::new(0),
            src: reg(0),
        },
        Instruction::Halt,
    ];
    let module = verified(
        vec![Constant::String(EcmaString::encode("x"))],
        vec![func(1, code, Vec::new())],
    );
    let (helpers, clif) = lower_one(&module);
    assert!(helpers.contains(&Helper::Export));
    assert_eq!(Helper::Export.external_index(), 29);
    assert!(clif.contains("u1:29"), "export import missing:\n{clif}");
    assert!(
        clif.contains("(i64, i32, i64, i64) -> i32"),
        "export helper sig wrong:\n{clif}"
    );
}

#[test]
fn suspend_uses_a_resume_token_and_resume_helper() {
    // r0 = undef; suspend (yield r0), resume at pc 2; pc 2 halts.
    let code = vec![
        load_undef(reg(0)),
        Instruction::Suspend {
            dst: reg(0),
            src: reg(0),
            resume: Pc::new(2),
            mode: reg(1),
        },
        Instruction::Halt,
    ];
    let module = single(func(2, code, Vec::new()));
    let lowered = lower_code_module(ModuleId::new(0), &module, host_config()).expect("lowers");
    let function = &lowered.functions[0];
    // Fresh token 0 plus the suspend at pc 1 -> token 2.
    assert_eq!(function.entry_points, vec![0, 2]);
    assert!(function.helpers.contains(&Helper::ResumeValue));
    assert_eq!(Helper::ResumeValue.external_index(), 13);
    assert!(function.helpers.contains(&Helper::ResumeMode));
    assert_eq!(Helper::ResumeMode.external_index(), 46);
    let clif = function.clif.display().to_string();
    // Multi-token dispatch loads and compares the resume token.
    assert!(
        clif.contains("load.i32"),
        "dispatch token load missing:\n{clif}"
    );
    assert!(clif.contains("icmp"), "dispatch compare missing:\n{clif}");
    // The suspend stores its resume token into the frame.
    assert!(
        clif.contains("store"),
        "resume token store missing:\n{clif}"
    );
    assert!(
        clif.contains("u1:13"),
        "resume helper import missing:\n{clif}"
    );
    assert!(
        clif.contains("u1:46"),
        "resume mode helper import missing:\n{clif}"
    );
}

#[test]
fn await_shares_the_suspend_abi_with_a_distinct_resume_token() {
    // r0 = undef; suspend (yield r0) at pc 1 resuming at pc 2; await r0 at
    // pc 2 resuming at pc 3; pc 3 halts. Both suspensions are reachable,
    // each through the other's resume edge.
    let code = vec![
        load_undef(reg(0)),
        Instruction::Suspend {
            dst: reg(0),
            src: reg(0),
            resume: Pc::new(2),
            mode: reg(1),
        },
        Instruction::Await {
            dst: reg(0),
            src: reg(0),
            resume: Pc::new(3),
        },
        Instruction::Halt,
    ];
    let module = single(func(2, code, Vec::new()));
    let lowered = lower_code_module(ModuleId::new(0), &module, host_config()).expect("lowers");
    let function = &lowered.functions[0];
    // Fresh token 0, the suspend at pc 1 -> token 2, the await at pc 2 ->
    // token 3: distinct tokens across both suspension opcodes.
    assert_eq!(function.entry_points, vec![0, 2, 3]);
    assert!(function.helpers.contains(&Helper::ResumeValue));
    assert!(function.helpers.contains(&Helper::ResumeMode));
    assert_eq!(Helper::ResumeMode.external_index(), 46);
    let clif = function.clif.display().to_string();
    // Multi-token dispatch loads and compares the resume token.
    assert!(
        clif.contains("load.i32"),
        "dispatch token load missing:\n{clif}"
    );
    assert!(clif.contains("icmp"), "dispatch compare missing:\n{clif}");
    assert!(
        clif.contains("u1:13"),
        "resume helper import missing:\n{clif}"
    );
    assert!(
        clif.contains("u1:46"),
        "resume mode helper import missing:\n{clif}"
    );
}
#[test]
fn suspend_resume_prologue_calls_resume_value_then_resume_mode() {
    // Load undefined into r0, then yield it via Suspend. r1 receives the
    // resume mode. The resume prologue must call ResumeValue before
    // ResumeMode and store both results into the destination registers.
    let code = vec![
        load_undef(reg(0)),
        Instruction::Suspend {
            dst: reg(0),
            src: reg(0),
            resume: Pc::new(2),
            mode: reg(1),
        },
        Instruction::Halt,
    ];
    let module = single(func(2, code, Vec::new()));
    let clif = lower_one(&module).1;
    let value_call = clif.find("u1:13").expect("ResumeValue call missing");
    let mode_call = clif.find("u1:46").expect("ResumeMode call missing");
    assert!(
        value_call < mode_call,
        "ResumeValue must be called before ResumeMode:\n{clif}"
    );
    assert!(clif.contains("store"), "resume stores missing:\n{clif}");
}

#[test]
fn await_resume_prologue_uses_only_resume_value() {
    // Load undefined into r0, then await it. Await uses ResumeValue only.
    let code = vec![
        load_undef(reg(0)),
        Instruction::Await {
            dst: reg(0),
            src: reg(0),
            resume: Pc::new(2),
        },
        Instruction::Halt,
    ];
    let module = single(func(1, code, Vec::new()));
    let (helpers, clif) = lower_one(&module);
    assert!(helpers.contains(&Helper::ResumeValue));
    assert!(!helpers.contains(&Helper::ResumeMode));
    assert!(
        clif.contains("u1:13"),
        "ResumeValue import missing:\n{clif}"
    );
    assert!(
        !clif.contains("u1:46"),
        "Await must not import ResumeMode:\n{clif}"
    );
}

#[test]
fn throwing_op_under_a_handler_routes_and_binds_catch_register() {
    // handler covers [0,3), dispatches to pc 3 binding into r0.
    let code = vec![
        load_undef(reg(0)),
        load_undef(reg(1)),
        Instruction::Binary {
            dst: reg(2),
            op: BinaryOp::Add,
            left: reg(0),
            right: reg(1),
        },
        Instruction::Halt,
    ];
    let handlers = vec![ExceptionHandler {
        start: Pc::new(0),
        end: Pc::new(3),
        handler: Pc::new(3),
        catch_register: reg(0),
    }];
    let module = single(func(3, code, handlers));
    let clif = clif_of(&module);
    // Around the throwing Binary: normal-vs-abnormal, then throw-vs-propagate.
    let brif_count = clif.matches("brif").count();
    assert!(
        brif_count >= 2,
        "expected handler routing brifs, got {brif_count}:\n{clif}"
    );
    assert!(
        clif.contains("icmp"),
        "throw discriminator missing:\n{clif}"
    );
}

#[test]
fn explicit_throw_binds_catch_register_and_jumps() {
    // r0 = undef; throw r0; handler at pc 2 binds into r0.
    let code = vec![
        load_undef(reg(0)),
        Instruction::Throw { value: reg(0) },
        Instruction::Halt,
    ];
    let handlers = vec![ExceptionHandler {
        start: Pc::new(0),
        end: Pc::new(2),
        handler: Pc::new(2),
        catch_register: reg(0),
    }];
    let module = single(func(1, code, handlers));
    let (helpers, clif) = lower_one(&module);
    // A locally-caught throw needs only its fuel helper and jumps to the handler.
    assert_eq!(helpers, vec![Helper::LoadConstant, Helper::ConsumeFuel]);
    assert!(clif.contains("jump"), "handler jump missing:\n{clif}");
    assert!(
        clif.contains("store"),
        "catch-register bind missing:\n{clif}"
    );
}

#[test]
fn return_writes_completion_and_normal_tag() {
    let code = vec![load_undef(reg(0)), Instruction::Return { value: reg(0) }];
    let module = single(func(1, code, Vec::new()));
    let (helpers, clif) = lower_one(&module);
    assert_eq!(helpers, vec![Helper::LoadConstant, Helper::ConsumeFuel]);
    assert!(
        clif.contains("store"),
        "return value store missing:\n{clif}"
    );
    assert!(clif.contains("return"), "return missing:\n{clif}");
}

#[test]
fn high_register_offsets_scale_past_127() {
    // A register id past 127 (r500) addresses at byte offset 500*8 = 4000,
    // a full 32-bit displacement, not a signed byte. LoadConst into r500
    // stores out.value at that offset.
    let code = vec![load_undef(reg(500)), Instruction::Halt];
    let module = single(func(501, code, Vec::new()));
    let (_, clif) = lower_one(&module);
    assert!(
        clif.contains("+4000"),
        "expected a +4000 byte offset for r500:\n{clif}"
    );
}

#[test]
fn import_and_closure_are_lowered() {
    let code = vec![
        load_undef(reg(0)),
        Instruction::CreateClosure {
            dst: reg(1),
            function: FunctionId::new(0),
            captures: reg(0),
        },
        Instruction::Import {
            dst: reg(2),
            specifier: ConstantId::new(0),
        },
        Instruction::Halt,
    ];
    let module = verified(
        vec![Constant::String(EcmaString::encode("mod"))],
        vec![func(3, code, Vec::new())],
    );
    let (helpers, _) = lower_one(&module);
    assert!(helpers.contains(&Helper::CreateClosure));
    assert!(helpers.contains(&Helper::Import));
}

#[test]
fn lowering_is_deterministic() {
    let code = vec![
        load_undef(reg(0)),
        Instruction::Binary {
            dst: reg(1),
            op: BinaryOp::Add,
            left: reg(0),
            right: reg(0),
        },
        Instruction::Jump { target: Pc::new(3) },
        Instruction::Halt,
    ];
    let make = || single(func(2, code.clone(), Vec::new()));
    let a = clif_of(&make());
    let b = clif_of(&make());
    assert_eq!(a, b);
}

#[test]
fn unreachable_code_is_not_emitted() {
    // Jump over the Binary straight to Halt; the Binary is unreachable and
    // must not lower a helper.
    let code = vec![
        Instruction::Jump { target: Pc::new(2) },
        Instruction::Binary {
            dst: reg(0),
            op: BinaryOp::Add,
            left: reg(0),
            right: reg(0),
        },
        Instruction::Halt,
    ];
    let module = single(func(1, code, Vec::new()));
    let (helpers, _) = lower_one(&module);
    assert_eq!(
        helpers,
        vec![Helper::ConsumeFuel],
        "unreachable Binary must not lower its helper"
    );
}

#[test]
fn multiple_functions_get_distinct_symbols() {
    let functions = vec![
        func(0, vec![Instruction::Halt], Vec::new()),
        func(0, vec![Instruction::Halt], Vec::new()),
    ];
    let module = verified(Vec::new(), functions);
    let lowered = lower_code_module(ModuleId::new(0), &module, host_config()).expect("lowers");
    assert_eq!(lowered.functions.len(), 2);
    assert_eq!(lowered.functions[0].symbol, "bamts_m0_fn_0");
    assert_eq!(lowered.functions[1].symbol, "bamts_m0_fn_1");
    let name0 = lowered.functions[0].clif.display().to_string();
    assert!(name0.contains("u0:0"), "function 0 name wrong:\n{name0}");
    let name1 = lowered.functions[1].clif.display().to_string();
    assert!(name1.contains("u0:1"), "function 1 name wrong:\n{name1}");
}

#[test]
fn innermost_handler_prefers_the_tightest_interval() {
    let outer = ExceptionHandler {
        start: Pc::new(0),
        end: Pc::new(10),
        handler: Pc::new(20),
        catch_register: reg(0),
    };
    let inner = ExceptionHandler {
        start: Pc::new(2),
        end: Pc::new(6),
        handler: Pc::new(30),
        catch_register: reg(1),
    };
    let handlers = [outer, inner];
    assert_eq!(
        innermost_handler(&handlers, 4).map(|h| h.handler),
        Some(Pc::new(30))
    );
    assert_eq!(
        innermost_handler(&handlers, 8).map(|h| h.handler),
        Some(Pc::new(20))
    );
    assert_eq!(innermost_handler(&handlers, 10), None);
}

#[test]
fn non_64_bit_targets_are_rejected() {
    let config = TargetFrontendConfig {
        default_call_conv: CallConv::SystemV,
        pointer_width: {
            let flags = Flags::new(settings::builder());
            match isa::lookup_by_name("i686")
                .ok()
                .and_then(|b| b.finish(flags).ok())
            {
                Some(target) => target.frontend_config().pointer_width,
                None => return, // no 32-bit ISA compiled in; nothing to test
            }
        },
        page_size_align_log2: 12,
    };
    let module = single(func(0, vec![Instruction::Halt], Vec::new()));
    let error = lower_code_module(ModuleId::new(0), &module, config).expect_err("32-bit rejected");
    assert!(matches!(
        error,
        LowerError::UnsupportedPointerWidth { bits: 32 }
    ));
}

#[test]
fn error_display_is_stable() {
    let width = LowerError::UnsupportedPointerWidth { bits: 32 };
    assert!(width.to_string().contains("64-bit"));
    let many = LowerError::TooManyFunctions { count: 200 };
    assert!(many.to_string().contains("200"));
    let slots = LowerError::RegisterFileTooLarge {
        function: FunctionId::new(1),
        register_count: 9,
    };
    assert!(slots.to_string().contains("function 1"));
    let sig = LowerError::EntrySignatureMismatch {
        function: FunctionId::new(2),
    };
    assert!(sig.to_string().contains("function 2"));
    let ir = LowerError::IrVerification {
        function: FunctionId::new(3),
        message: "boom".to_string(),
    };
    let text = ir.to_string();
    assert!(text.contains("function 3"));
    assert!(text.contains("boom"));
}

#[test]
fn constant_pool_does_not_perturb_lowering() {
    let functions = vec![BytecodeFunction::new(
        Some(ConstantId::new(0)),
        0,
        0,
        0,
        FunctionFlags::default(),
        vec![Instruction::Halt],
        Vec::new(),
    )];
    let module = Module::new(
        vec![Constant::String(EcmaString::encode("main"))],
        functions,
        FunctionId::new(0),
    )
    .verify()
    .expect("verifies");
    let lowered = lower_code_module(ModuleId::new(0), &module, host_config()).expect("lowers");
    assert_eq!(lowered.functions[0].symbol, "bamts_m0_fn_0");
}
#[test]
fn program_lowering_retains_module_local_ids_and_entry_tuple() {
    let make_module = |name: &str| bamts_bytecode::ProgramModule {
        name: ConstantId::new(0),
        code: Module::new(
            vec![Constant::String(EcmaString::encode(name))],
            vec![func(0, vec![Instruction::Halt], Vec::new())],
            FunctionId::new(0),
        )
        .verify()
        .expect("module verifies"),
        edges: Vec::new(),
        bindings: Vec::new(),
        exports: Vec::new(),
    };
    let program = Program::link(
        vec![make_module("dependency"), make_module("entry")],
        ModuleId::new(1),
    )
    .expect("program verifies");

    let lowered = lower_program(&program, host_config()).expect("program lowers");
    assert_eq!(lowered.modules.len(), 2);
    assert_eq!(lowered.modules[0].id, ModuleId::new(0));
    assert_eq!(lowered.modules[1].id, ModuleId::new(1));
    assert_eq!(lowered.modules[0].functions[0].id, FunctionId::new(0));
    assert_eq!(lowered.modules[1].functions[0].id, FunctionId::new(0));
    assert_eq!(lowered.modules[0].functions[0].symbol, "bamts_m0_fn_0");
    assert_eq!(lowered.modules[1].functions[0].symbol, "bamts_m1_fn_0");
    assert_eq!(lowered.entry_module, ModuleId::new(1));
    assert_eq!(lowered.entry_function, FunctionId::new(0));
}

fn two_module_lowered() -> LoweredProgram {
    let make_module = |name: &str| bamts_bytecode::ProgramModule {
        name: ConstantId::new(0),
        code: Module::new(
            vec![Constant::String(EcmaString::encode(name))],
            vec![func(0, vec![Instruction::Halt], Vec::new())],
            FunctionId::new(0),
        )
        .verify()
        .expect("module verifies"),
        edges: Vec::new(),
        bindings: Vec::new(),
        exports: Vec::new(),
    };
    let program = Program::link(
        vec![make_module("dependency"), make_module("entry")],
        ModuleId::new(1),
    )
    .expect("program verifies");
    lower_program(&program, host_config()).expect("program lowers")
}

#[test]
fn validate_lowered_program_accepts_canonical_order() {
    assert_eq!(
        validate_lowered_program(&two_module_lowered()).unwrap(),
        vec![(0, 0), (1, 0)]
    );
}

#[test]
fn validate_lowered_program_rejects_module_identity_mismatch() {
    let mut lowered = two_module_lowered();
    lowered.modules[0].id = ModuleId::new(7);

    assert!(matches!(
        validate_lowered_program(&lowered),
        Err(LoweredProgramError::ModuleIndexMismatch { expected, found })
            if expected == 0 && found == 7
    ));
}

#[test]
fn validate_lowered_program_rejects_function_identity_mismatch() {
    let mut lowered = two_module_lowered();
    lowered.modules[0].functions[0].id = FunctionId::new(3);

    assert!(matches!(
        validate_lowered_program(&lowered),
        Err(LoweredProgramError::FunctionIndexMismatch { module, expected, found })
            if module == 0 && expected == 0 && found == 3
    ));
}

#[test]
fn load_import_meta_lowers_to_helper_38() {
    let module = single(func(
        1,
        vec![
            Instruction::LoadImportMeta { dst: reg(0) },
            Instruction::Halt,
        ],
        Vec::new(),
    ));
    let (helpers, clif) = lower_one(&module);
    assert!(helpers.contains(&Helper::LoadImportMeta));
    assert!(
        clif.contains("u1:38"),
        "load-import-meta import missing:\n{clif}"
    );
}

#[test]
fn to_object_uses_the_pinned_throwing_helper_abi() {
    let module = single(func(
        2,
        vec![
            load_undef(reg(0)),
            Instruction::ToObject {
                dst: reg(1),
                src: reg(0),
            },
            Instruction::Halt,
        ],
        Vec::new(),
    ));
    let (helpers, clif) = lower_one(&module);
    assert!(helpers.contains(&Helper::ToObject));
    assert_eq!(Helper::ToObject.external_index(), 36);
    assert!(clif.contains("u1:36"), "ToObject import missing:\n{clif}");
    assert!(
        clif.contains("(i64, i64, i64) -> i32"),
        "ToObject helper ABI wrong:\n{clif}"
    );
}

#[test]
fn pre_cancelled_token_aborts_lower_program() {
    let module = verified(
        vec![Constant::String(EcmaString::encode("<test>"))],
        vec![func(1, vec![Instruction::Halt], Vec::new())],
    );
    let program = Program::link(
        vec![bamts_bytecode::ProgramModule {
            name: ConstantId::new(0),
            code: module,
            edges: Vec::new(),
            bindings: Vec::new(),
            exports: Vec::new(),
        }],
        ModuleId::new(0),
    )
    .expect("program verifies");
    let cancel = CancellationToken::new();
    cancel.cancel();
    let result = lower_program_with_cancel(&program, host_config(), &cancel);
    assert!(matches!(
        result,
        Err(ProgramLowerError {
            kind: LowerError::Cancelled,
            ..
        })
    ));
}

#[cfg(feature = "host-jit")]
#[test]
fn speculative_unary_lowering_inlines_numeric_operators_and_preserves_allocating_helpers() {
    use bamts_native::tiering::SiteProfile;
    assert_eq!(
        bamts_native::Value::number(-0.0).to_bits(),
        0x8000_0000_0000_0000
    );

    let int32_function = BytecodeFunction::new(
        None,
        0,
        1,
        7,
        FunctionFlags::default(),
        vec![
            Instruction::Unary {
                dst: reg(1),
                op: UnaryOp::Void,
                operand: reg(0),
            },
            Instruction::Unary {
                dst: reg(2),
                op: UnaryOp::Plus,
                operand: reg(0),
            },
            Instruction::Unary {
                dst: reg(3),
                op: UnaryOp::Negate,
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
                op: UnaryOp::ToPropertyKey,
                operand: reg(0),
            },
            Instruction::Return { value: reg(6) },
        ],
        Vec::new(),
    );
    let int32_profile = vec![SiteProfile(SiteProfile::INT32); int32_function.code().len()];
    let lowered_int32 = lower_speculative_function(
        ModuleId::new(0),
        FunctionId::new(0),
        &int32_function,
        &int32_profile,
        host_config(),
        &CancellationToken::new(),
        false,
    )
    .expect("int32 speculative unary lowers");
    assert!(
        !lowered_int32.helpers.contains(&Helper::Unary),
        "int32 unary fast path must inline all 6 numeric operators without Helper::Unary: {:?}",
        lowered_int32.helpers
    );
    assert!(lowered_int32.helpers.contains(&Helper::ConsumeFuel));

    let double_function = BytecodeFunction::new(
        None,
        0,
        1,
        6,
        FunctionFlags::default(),
        vec![
            Instruction::Unary {
                dst: reg(1),
                op: UnaryOp::Void,
                operand: reg(0),
            },
            Instruction::Unary {
                dst: reg(2),
                op: UnaryOp::Plus,
                operand: reg(0),
            },
            Instruction::Unary {
                dst: reg(3),
                op: UnaryOp::Negate,
                operand: reg(0),
            },
            Instruction::Unary {
                dst: reg(4),
                op: UnaryOp::LogicalNot,
                operand: reg(0),
            },
            Instruction::Unary {
                dst: reg(5),
                op: UnaryOp::ToPropertyKey,
                operand: reg(0),
            },
            Instruction::Return { value: reg(5) },
        ],
        Vec::new(),
    );
    let numeric_profile =
        vec![SiteProfile(SiteProfile::INT32 | SiteProfile::DOUBLE); double_function.code().len()];
    let lowered_double = lower_speculative_function(
        ModuleId::new(0),
        FunctionId::new(0),
        &double_function,
        &numeric_profile,
        host_config(),
        &CancellationToken::new(),
        false,
    )
    .expect("double speculative unary lowers");
    assert!(
        !lowered_double.helpers.contains(&Helper::Unary),
        "double unary fast path must inline all 5 f64-exact operators without Helper::Unary: {:?}",
        lowered_double.helpers
    );
    assert!(lowered_double.helpers.contains(&Helper::ConsumeFuel));

    for (op, profile) in [
        (
            UnaryOp::BitwiseNot,
            SiteProfile(SiteProfile::INT32 | SiteProfile::DOUBLE),
        ),
        (UnaryOp::TypeOf, SiteProfile(SiteProfile::INT32)),
        (UnaryOp::ToString, SiteProfile(SiteProfile::INT32)),
        (
            UnaryOp::Negate,
            SiteProfile(SiteProfile::INT32 | SiteProfile::OTHER),
        ),
    ] {
        let fallback_fn = BytecodeFunction::new(
            None,
            0,
            1,
            2,
            FunctionFlags::default(),
            vec![
                Instruction::Unary {
                    dst: reg(1),
                    op,
                    operand: reg(0),
                },
                Instruction::Return { value: reg(1) },
            ],
            Vec::new(),
        );
        let lowered = lower_speculative_function(
            ModuleId::new(0),
            FunctionId::new(0),
            &fallback_fn,
            &[profile, SiteProfile::default()],
            host_config(),
            &CancellationToken::new(),
            false,
        )
        .expect("fallback unary lowers");
        assert!(
            lowered.helpers.contains(&Helper::Unary),
            "{op:?} under {profile:?} must remain helper-backed"
        );
    }
}
