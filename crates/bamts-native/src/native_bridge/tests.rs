fn test_bamts_load_this(f: *mut ShadowFrame, o: *mut Completion) -> u32 {
    unsafe { super::bamts_load_this(f, o) }
}
fn test_bamts_call(f: *mut ShadowFrame, a: u64, t: u64, x: u64, o: *mut Completion) -> u32 {
    unsafe { super::bamts_call(f, a, t, x, o) }
}
fn test_bamts_construct_with_new_target(
    f: *mut ShadowFrame,
    c: u64,
    n: u64,
    x: u64,
    o: *mut Completion,
) -> u32 {
    unsafe { super::bamts_construct_with_new_target(f, c, n, x, o) }
}
fn test_bamts_define_data_property(
    f: *mut ShadowFrame,
    object: u64,
    key: u64,
    value: u64,
    o: *mut Completion,
) -> u32 {
    unsafe { super::bamts_define_data_property(f, object, key, value, o) }
}
fn test_bamts_load_own_descriptor_slot(
    f: *mut ShadowFrame,
    object: u64,
    key: u64,
    slot: u32,
    o: *mut Completion,
) -> u32 {
    unsafe { super::bamts_load_own_descriptor_slot(f, object, key, slot, o) }
}
fn test_bamts_define_own_descriptor_slot(
    f: *mut ShadowFrame,
    object: u64,
    key: u64,
    src: u64,
    slot: u32,
    o: *mut Completion,
) -> u32 {
    unsafe { super::bamts_define_own_descriptor_slot(f, object, key, src, slot, o) }
}
fn test_bamts_with_has_binding(
    f: *mut ShadowFrame,
    object: u64,
    key: u64,
    o: *mut Completion,
) -> u32 {
    unsafe { super::bamts_with_has_binding(f, object, key, o) }
}
fn test_bamts_binary(f: *mut ShadowFrame, op: u32, l: u64, r: u64, o: *mut Completion) -> u32 {
    unsafe { super::bamts_binary(f, op, l, r, o) }
}
fn test_bamts_truthy(f: *mut ShadowFrame, v: u64) -> u32 {
    unsafe { super::bamts_truthy(f, v) }
}
fn test_bamts_consume_fuel(f: *mut ShadowFrame, amount: u32, o: *mut Completion) -> u32 {
    unsafe { super::bamts_consume_fuel(f, amount, o) }
}
fn test_bamts_iterator_next(
    f: *mut ShadowFrame,
    i: u64,
    d: u32,
    v: u32,
    o: *mut Completion,
) -> u32 {
    unsafe { super::bamts_iterator_next(f, i, d, v, o) }
}
fn test_bamts_iterator_step(f: *mut ShadowFrame, i: u64, o: *mut Completion) -> u32 {
    unsafe { super::bamts_iterator_step(f, i, o) }
}
fn test_bamts_iterator_result(
    f: *mut ShadowFrame,
    r: u64,
    d: u32,
    v: u32,
    o: *mut Completion,
) -> u32 {
    unsafe { super::bamts_iterator_result(f, r, d, v, o) }
}
fn test_bamts_iterator_close(
    f: *mut ShadowFrame,
    i: u64,
    m: u32,
    c: u32,
    o: *mut Completion,
) -> u32 {
    unsafe { super::bamts_iterator_close(f, i, m, c, o) }
}
fn test_bamts_require_close_result(f: *mut ShadowFrame, r: u64, c: u64, o: *mut Completion) -> u32 {
    unsafe { super::bamts_require_close_result(f, r, c, o) }
}
fn test_bamts_to_object(f: *mut ShadowFrame, v: u64, o: *mut Completion) -> u32 {
    // SAFETY: test fixtures provide a live frame and output.
    unsafe { super::bamts_to_object(f, v, o) }
}
fn test_bamts_dispose_capture(
    f: *mut ShadowFrame,
    s: u64,
    h: u32,
    k: u32,
    o: *mut Completion,
) -> u32 {
    // SAFETY: test fixtures provide a live frame, an in-range kind register, and output.
    unsafe { super::bamts_dispose_capture(f, s, h, k, o) }
}
fn test_bamts_suppress_error(f: *mut ShadowFrame, e: u64, s: u64, o: *mut Completion) -> u32 {
    unsafe { super::bamts_suppress_error(f, e, s, o) }
}
fn test_bamts_create_object(f: *mut ShadowFrame, o: *mut Completion) -> u32 {
    unsafe { super::bamts_create_object(f, o) }
}
fn test_bamts_load_global(f: *mut ShadowFrame, n: u32, o: *mut Completion) -> u32 {
    unsafe { super::bamts_load_global(f, n, o) }
}
fn test_bamts_array_set_number(
    f: *mut ShadowFrame,
    a: u64,
    i: u64,
    v: u64,
    o: *mut Completion,
) -> u32 {
    unsafe { super::bamts_array_set_number(f, a, i, v, o) }
}

use super::*;
use crate::{Completion, CompletionTag, ShadowFrame, Value};
use std::cell::Cell;
use std::panic::{AssertUnwindSafe, catch_unwind};

/// The codegen helper table, restated here as the parity fixture. A direct
/// comparison to `bamts_codegen::Helper` is impossible (codegen depends on
/// this crate under `host-jit`, so importing it would be a cycle), so this
/// literal is the pinned contract; it must stay byte-identical to
/// `bamts_codegen::Helper::{external_index, symbol}`.
const CODEGEN_HELPERS: [(u32, &str); 57] = [
    (0, "bamts_load_constant"),
    (1, "bamts_unary"),
    (2, "bamts_binary"),
    (3, "bamts_create_object"),
    (4, "bamts_create_array"),
    (5, "bamts_create_closure"),
    (6, "bamts_get_property"),
    (7, "bamts_set_property"),
    (8, "bamts_delete_property"),
    (9, "bamts_call"),
    (10, "bamts_construct"),
    (11, "bamts_import"),
    (12, "bamts_truthy"),
    (13, "bamts_resume_value"),
    (14, "bamts_define_accessor"),
    (15, "bamts_load_global"),
    (16, "bamts_store_global"),
    (17, "bamts_typeof_global"),
    (18, "bamts_load_this"),
    (19, "bamts_load_arguments"),
    (20, "bamts_load_new_target"),
    (21, "bamts_array_push"),
    (22, "bamts_array_extend"),
    (23, "bamts_object_spread"),
    (24, "bamts_set_prototype"),
    (25, "bamts_create_private_name"),
    (26, "bamts_create_regexp"),
    (27, "bamts_get_iterator"),
    (28, "bamts_iterator_next"),
    (29, "bamts_export"),
    (30, "bamts_consume_fuel"),
    (31, "bamts_create_cell"),
    (32, "bamts_iterator_step"),
    (33, "bamts_iterator_result"),
    (34, "bamts_iterator_close"),
    (35, "bamts_require_close_result"),
    (36, "bamts_to_object"),
    (37, "bamts_import_dynamic"),
    (38, "bamts_load_import_meta"),
    (39, "bamts_dispose_capture"),
    (40, "bamts_suppress_error"),
    (41, "bamts_construct_with_new_target"),
    (42, "bamts_define_data_property"),
    (43, "bamts_load_own_descriptor_slot"),
    (44, "bamts_define_own_descriptor_slot"),
    (45, "bamts_with_has_binding"),
    (46, "bamts_resume_mode"),
    (47, "bamts_get_super"),
    (48, "bamts_set_super"),
    (49, "bamts_import_attributes"),
    (50, "bamts_import_dynamic_attributes"),
    (51, "bamts_copy_data_properties"),
    (52, "bamts_get_template_object"),
    (53, "bamts_require_global_binding"),
    (54, "bamts_throw_intrinsic_error"),
    (55, "bamts_array_get_number"),
    (56, "bamts_array_set_number"),
];

/// A recording dispatcher: captures the last call and returns a fixed
/// result. Uses interior mutability since [`NativeOps`] dispatches on `&self`.
struct Recorder {
    last: Cell<Option<HelperCall>>,
    truthy_calls: Cell<u32>,
    truthy_answer: Cell<bool>,
    result: HelperResult,
}

impl Recorder {
    fn normal(value: Value) -> Recorder {
        Recorder {
            last: Cell::new(None),
            truthy_calls: Cell::new(0),
            truthy_answer: Cell::new(false),
            result: HelperResult::normal(value),
        }
    }
}

impl NativeOps for Recorder {
    fn truthy(&self, _frame: &mut NativeFrame<'_>, value: Value) -> bool {
        self.truthy_calls.set(self.truthy_calls.get() + 1);
        self.last.set(Some(HelperCall::Truthy { value }));
        self.truthy_answer.get()
    }

    fn dispatch(&self, frame: &mut NativeFrame<'_>, call: HelperCall) -> HelperResult {
        self.last.set(Some(call));
        if let HelperCall::IteratorNext {
            done_reg,
            value_reg,
            ..
        }
        | HelperCall::IteratorResult {
            done_reg,
            value_reg,
            ..
        } = call
        {
            frame.set_register(done_reg, Value::TRUE);
            frame.set_register(value_reg, Value::int32(9));
        }
        self.result
    }
}

/// A dispatcher whose `dispatch` always panics, to exercise the boundary.
struct Panicky;

impl NativeOps for Panicky {
    fn truthy(&self, _frame: &mut NativeFrame<'_>, _value: Value) -> bool {
        panic!("truthy panic")
    }

    fn dispatch(&self, _frame: &mut NativeFrame<'_>, _call: HelperCall) -> HelperResult {
        panic!("dispatch panic")
    }
}

/// Runs `f`, catching an expected panic at the boundary. Expected panics
/// still print one line each; that is normal test behavior and avoids the
/// flakiness of swapping the process-global panic hook under parallel tests.
fn quietly<R>(f: impl FnOnce() -> R + std::panic::UnwindSafe) -> std::thread::Result<R> {
    catch_unwind(f)
}

fn frame_with(regs: &mut [Value]) -> ShadowFrame {
    let len = u16::try_from(regs.len()).expect("register count fits u16");
    ShadowFrame::new(core::ptr::null_mut(), 0, 0, regs.as_mut_ptr(), len)
}

/// A dispatcher that re-enters itself once on the outer `Call`: it fires a
/// nested `bamts_load_this` on a distinct child frame through the same TLS
/// `&self`, then mutates its own state after the nested call returns. This is
/// the exact single-instance reentry pattern that `&mut self` could not
/// support soundly. State is behind `Cell` (interior mutability).
struct Reentrant {
    depth: Cell<u32>,
    max_depth: Cell<u32>,
    post_nested_ran: Cell<bool>,
}

impl NativeOps for Reentrant {
    fn truthy(&self, _frame: &mut NativeFrame<'_>, _value: Value) -> bool {
        true
    }

    fn dispatch(&self, _frame: &mut NativeFrame<'_>, call: HelperCall) -> HelperResult {
        let depth = self.depth.get();
        self.max_depth.set(self.max_depth.get().max(depth));
        if depth == 0 && matches!(call, HelperCall::Call { .. }) {
            self.depth.set(1);
            // Re-enter native code on a DISTINCT child frame; this dispatches
            // back into the same `&self` via the TLS seam.
            let mut child_regs = [Value::UNINITIALIZED; 1];
            let mut child_frame = frame_with(&mut child_regs);
            let mut child_out = Completion::new(Value::UNDEFINED);
            let nested = test_bamts_load_this(&mut child_frame, &mut child_out);
            assert_eq!(nested, CompletionTag::Normal.as_u32());
            self.depth.set(0);
            // Post-nested-call state mutation — UB under `&mut self`, sound here.
            self.post_nested_ran.set(true);
        }
        HelperResult::normal(Value::int32(depth as i32 as u32))
    }
}

#[test]
fn same_instance_reentry_mutates_state_after_nested_call() {
    let mut regs = [Value::UNINITIALIZED; 1];
    let mut frame = frame_with(&mut regs);
    let mut completion = Completion::new(Value::UNDEFINED);
    let mut ops = Reentrant {
        depth: Cell::new(0),
        max_depth: Cell::new(0),
        post_nested_ran: Cell::new(false),
    };
    let tag = with_native_ops(&mut ops, || {
        test_bamts_call(
            &mut frame,
            Value::UNDEFINED.to_bits(),
            Value::UNDEFINED.to_bits(),
            Value::UNDEFINED.to_bits(),
            &mut completion,
        )
    });
    assert_eq!(tag, CompletionTag::Normal.as_u32());
    // The nested dispatch re-entered the same instance (depth reached 1).
    assert_eq!(ops.max_depth.get(), 1);
    // And the outer dispatch resumed touching `self` after the nested return.
    assert!(ops.post_nested_ran.get());
}

#[test]
fn helper_symbols_and_indices_match_codegen() {
    assert_eq!(HELPER_COUNT as usize, CODEGEN_HELPERS.len());
    for (index, symbol) in CODEGEN_HELPERS {
        let helper = NativeHelper::from_u32(index).expect("dense index");
        assert_eq!(helper.as_u32(), index, "index for {helper:?}");
        assert_eq!(helper.symbol(), symbol, "symbol for {helper:?}");
    }
    // Dense and total: no index past the table, and the inverse rejects it.
    assert_eq!(NativeHelper::from_u32(HELPER_COUNT), None);
}

#[test]
fn helper_addresses_pin_every_extern_wrapper() {
    // Dense by from_u32: every ABI index has exactly one address arm, and
    // that arm is the corresponding bamts_* wrapper fn item.
    let expected: [*const u8; HELPER_COUNT as usize] = [
        bamts_load_constant as *const u8,
        bamts_unary as *const u8,
        bamts_binary as *const u8,
        bamts_create_object as *const u8,
        bamts_create_array as *const u8,
        bamts_create_closure as *const u8,
        bamts_get_property as *const u8,
        bamts_set_property as *const u8,
        bamts_delete_property as *const u8,
        bamts_call as *const u8,
        bamts_construct as *const u8,
        bamts_import as *const u8,
        bamts_truthy as *const u8,
        bamts_resume_value as *const u8,
        bamts_define_accessor as *const u8,
        bamts_load_global as *const u8,
        bamts_store_global as *const u8,
        bamts_typeof_global as *const u8,
        bamts_load_this as *const u8,
        bamts_load_arguments as *const u8,
        bamts_load_new_target as *const u8,
        bamts_array_push as *const u8,
        bamts_array_extend as *const u8,
        bamts_object_spread as *const u8,
        bamts_set_prototype as *const u8,
        bamts_create_private_name as *const u8,
        bamts_create_regexp as *const u8,
        bamts_get_iterator as *const u8,
        bamts_iterator_next as *const u8,
        bamts_export as *const u8,
        bamts_consume_fuel as *const u8,
        bamts_create_cell as *const u8,
        bamts_iterator_step as *const u8,
        bamts_iterator_result as *const u8,
        bamts_iterator_close as *const u8,
        bamts_require_close_result as *const u8,
        bamts_to_object as *const u8,
        bamts_import_dynamic as *const u8,
        bamts_load_import_meta as *const u8,
        bamts_dispose_capture as *const u8,
        bamts_suppress_error as *const u8,
        bamts_construct_with_new_target as *const u8,
        bamts_define_data_property as *const u8,
        bamts_load_own_descriptor_slot as *const u8,
        bamts_define_own_descriptor_slot as *const u8,
        bamts_with_has_binding as *const u8,
        bamts_resume_mode as *const u8,
        bamts_get_super as *const u8,
        bamts_set_super as *const u8,
        bamts_import_attributes as *const u8,
        bamts_import_dynamic_attributes as *const u8,
        bamts_copy_data_properties as *const u8,
        bamts_get_template_object as *const u8,
        bamts_require_global_binding as *const u8,
        bamts_throw_intrinsic_error as *const u8,
        bamts_array_get_number as *const u8,
        bamts_array_set_number as *const u8,
    ];
    assert_eq!(expected.len(), HELPER_COUNT as usize);
    for index in 0..HELPER_COUNT {
        let helper = NativeHelper::from_u32(index).expect("dense index");
        assert_eq!(
            helper.address(),
            expected[index as usize],
            "address for {helper:?} (index {index})"
        );
    }
}

#[test]
fn helper_call_maps_to_its_helper() {
    assert_eq!(
        HelperCall::Binary {
            op: 0,
            left: Value::UNDEFINED,
            right: Value::UNDEFINED,
        }
        .helper(),
        NativeHelper::Binary
    );
    assert_eq!(HelperCall::ResumeValue.helper(), NativeHelper::ResumeValue);
    assert_eq!(HelperCall::ResumeMode.helper(), NativeHelper::ResumeMode);
    assert_eq!(
        HelperCall::Truthy { value: Value::TRUE }.helper(),
        NativeHelper::Truthy
    );
    assert_eq!(
        HelperCall::Export {
            name: 3,
            src: Value::NULL,
        }
        .helper(),
        NativeHelper::Export
    );
    assert_eq!(
        HelperCall::ConsumeFuel { amount: 1 }.helper(),
        NativeHelper::ConsumeFuel
    );
    assert_eq!(HelperCall::CreateCell.helper(), NativeHelper::CreateCell);
    assert_eq!(
        HelperCall::LoadImportMeta.helper(),
        NativeHelper::LoadImportMeta
    );
    assert_eq!(
        HelperCall::IteratorStep {
            iterator: Value::NULL,
        }
        .helper(),
        NativeHelper::IteratorStep
    );
    assert_eq!(
        HelperCall::IteratorResult {
            result: Value::NULL,
            done_reg: 0,
            value_reg: 1,
        }
        .helper(),
        NativeHelper::IteratorResult
    );
    assert_eq!(
        HelperCall::IteratorClose {
            iterator: Value::NULL,
            mode: 1,
            called_reg: 0,
        }
        .helper(),
        NativeHelper::IteratorClose
    );
    assert_eq!(
        HelperCall::RequireCloseResult {
            result: Value::NULL,
            called: Value::TRUE,
        }
        .helper(),
        NativeHelper::RequireCloseResult
    );
    assert_eq!(
        HelperCall::SuppressError {
            error: Value::int32(1),
            suppressed: Value::int32(2),
        }
        .helper(),
        NativeHelper::SuppressError
    );
    assert_eq!(
        HelperCall::DisposeCapture {
            src: Value::NULL,
            hint: 1,
            kind_reg: 0,
        }
        .helper(),
        NativeHelper::DisposeCapture
    );
    assert_eq!(
        HelperCall::ConstructWithNewTarget {
            callee: Value::NULL,
            new_target: Value::NULL,
            arguments: Value::NULL,
        }
        .helper(),
        NativeHelper::ConstructWithNewTarget
    );
    assert_eq!(
        HelperCall::DefineDataProperty {
            object: Value::NULL,
            key: Value::NULL,
            value: Value::NULL,
        }
        .helper(),
        NativeHelper::DefineDataProperty
    );
    assert_eq!(
        HelperCall::LoadOwnDescriptorSlot {
            object: Value::NULL,
            key: Value::NULL,
            slot: 0,
        }
        .helper(),
        NativeHelper::LoadOwnDescriptorSlot
    );
    assert_eq!(
        HelperCall::DefineOwnDescriptorSlot {
            object: Value::NULL,
            key: Value::NULL,
            src: Value::NULL,
            slot: 1,
        }
        .helper(),
        NativeHelper::DefineOwnDescriptorSlot
    );
    assert_eq!(
        HelperCall::WithHasBinding {
            object: Value::NULL,
            key: Value::NULL,
        }
        .helper(),
        NativeHelper::WithHasBinding
    );
    assert_eq!(
        HelperCall::ArrayGetNumber {
            array: Value::NULL,
            index: Value::int32(2),
        }
        .helper(),
        NativeHelper::ArrayGetNumber
    );
    assert_eq!(
        HelperCall::ArraySetNumber {
            array: Value::NULL,
            index: Value::int32(2),
            value: Value::int32(9),
        }
        .helper(),
        NativeHelper::ArraySetNumber
    );
}

#[test]
fn array_set_number_wrapper_preserves_array_index_and_value() {
    let mut regs = [Value::UNINITIALIZED; 1];
    let mut frame = frame_with(&mut regs);
    let mut completion = Completion::new(Value::TRUE);
    let mut ops = Recorder::normal(Value::UNDEFINED);
    let tag = with_native_ops(&mut ops, || {
        test_bamts_array_set_number(
            &mut frame,
            Value::NULL.to_bits(),
            Value::int32(3).to_bits(),
            Value::number(1.5).to_bits(),
            &mut completion,
        )
    });
    assert_eq!(tag, CompletionTag::Normal.as_u32());
    assert_eq!(completion.value, Value::UNDEFINED);
    assert_eq!(
        ops.last.get(),
        Some(HelperCall::ArraySetNumber {
            array: Value::NULL,
            index: Value::int32(3),
            value: Value::number(1.5),
        })
    );
}

#[test]
fn exported_wrapper_dispatches_and_writes_completion() {
    let mut regs = [Value::UNINITIALIZED; 2];
    let mut frame = frame_with(&mut regs);
    let mut completion = Completion::new(Value::UNDEFINED);
    let mut ops = Recorder::normal(Value::int32(42));
    let tag = with_native_ops(&mut ops, || {
        test_bamts_binary(
            &mut frame,
            2,
            Value::int32(3).to_bits(),
            Value::int32(4).to_bits(),
            &mut completion,
        )
    });
    assert_eq!(tag, CompletionTag::Normal.as_u32());
    assert_eq!(completion.value.as_int32(), Some(42));
    assert_eq!(
        ops.last.get(),
        Some(HelperCall::Binary {
            op: 2,
            left: Value::int32(3),
            right: Value::int32(4),
        })
    );
}

#[test]
fn consume_fuel_wrapper_preserves_amount() {
    let mut regs = [Value::UNINITIALIZED; 1];
    let mut frame = frame_with(&mut regs);
    let mut completion = Completion::new(Value::UNDEFINED);
    let mut ops = Recorder::normal(Value::UNDEFINED);
    let tag = with_native_ops(&mut ops, || {
        test_bamts_consume_fuel(&mut frame, 7, &mut completion)
    });
    assert_eq!(tag, CompletionTag::Normal.as_u32());
    assert_eq!(ops.last.get(), Some(HelperCall::ConsumeFuel { amount: 7 }));
}

#[test]
fn with_has_binding_wrapper_preserves_object_and_key() {
    let mut regs = [Value::UNINITIALIZED; 1];
    let mut frame = frame_with(&mut regs);
    let mut completion = Completion::new(Value::UNDEFINED);
    let mut ops = Recorder::normal(Value::TRUE);
    let tag = with_native_ops(&mut ops, || {
        test_bamts_with_has_binding(
            &mut frame,
            Value::NULL.to_bits(),
            Value::int32(7).to_bits(),
            &mut completion,
        )
    });
    assert_eq!(tag, CompletionTag::Normal.as_u32());
    assert_eq!(completion.value, Value::TRUE);
    assert_eq!(
        ops.last.get(),
        Some(HelperCall::WithHasBinding {
            object: Value::NULL,
            key: Value::int32(7),
        })
    );
}

#[test]
fn truthy_wrapper_routes_to_truthy_not_dispatch() {
    let mut regs = [Value::UNINITIALIZED; 1];
    let mut frame = frame_with(&mut regs);
    let mut ops = Recorder::normal(Value::UNDEFINED);
    ops.truthy_answer.set(true);
    let truthy = with_native_ops(&mut ops, || {
        test_bamts_truthy(&mut frame, Value::int32(1).to_bits())
    });
    assert_eq!(truthy, 1);
    assert_eq!(ops.truthy_calls.get(), 1);

    ops.truthy_answer.set(false);
    let falsy = with_native_ops(&mut ops, || {
        test_bamts_truthy(&mut frame, Value::int32(0).to_bits())
    });
    assert_eq!(falsy, 0);
    assert_eq!(ops.truthy_calls.get(), 2);
}

#[test]
fn iterator_next_writes_both_registers() {
    let mut regs = [Value::UNINITIALIZED; 2];
    let mut frame = frame_with(&mut regs);
    let mut completion = Completion::new(Value::UNDEFINED);
    let mut ops = Recorder::normal(Value::UNDEFINED);
    let tag = with_native_ops(&mut ops, || {
        test_bamts_iterator_next(&mut frame, Value::NULL.to_bits(), 0, 1, &mut completion)
    });
    assert_eq!(tag, CompletionTag::Normal.as_u32());
    assert_eq!(regs[0], Value::TRUE);
    assert_eq!(regs[1], Value::int32(9));
}

#[test]
fn missing_dispatcher_is_a_fatal_trap() {
    let mut regs = [Value::UNINITIALIZED; 1];
    let mut frame = frame_with(&mut regs);
    let mut completion = Completion::new(Value::UNDEFINED);
    // No `with_native_ops` scope: no dispatcher installed.
    let tag = test_bamts_create_object(&mut frame, &mut completion);
    assert_eq!(tag, CompletionTag::FatalTrap.as_u32());
    assert_eq!(completion.value.as_int32(), Some(TRAP_MISSING_NATIVE_OPS));
    // The tagless helper has only `0` to report the failure with.
    assert_eq!(test_bamts_truthy(&mut frame, Value::TRUE.to_bits()), 0);
}

#[test]
fn invalid_frame_is_a_fatal_trap() {
    let mut completion = Completion::new(Value::UNDEFINED);
    let mut ops = Recorder::normal(Value::int32(1));
    let null = with_native_ops(&mut ops, || {
        test_bamts_create_object(core::ptr::null_mut(), &mut completion)
    });
    assert_eq!(null, CompletionTag::FatalTrap.as_u32());
    assert_eq!(completion.value.as_int32(), Some(TRAP_INVALID_FRAME));
    // A misaligned (non-null) pointer is rejected without a dereference.
    let misaligned = with_native_ops(&mut ops, || {
        test_bamts_create_object(
            core::ptr::null_mut::<ShadowFrame>().wrapping_byte_add(1),
            &mut completion,
        )
    });
    assert_eq!(misaligned, CompletionTag::FatalTrap.as_u32());
}

#[test]
fn dispatcher_panic_is_caught_as_fatal_trap() {
    let mut regs = [Value::UNINITIALIZED; 1];
    let mut frame = frame_with(&mut regs);
    let mut completion = Completion::new(Value::UNDEFINED);
    let mut ops = Panicky;
    let tag = quietly(AssertUnwindSafe(|| {
        with_native_ops(&mut ops, || {
            test_bamts_create_object(&mut frame, &mut completion)
        })
    }))
    .expect("wrapper must not unwind across the boundary");
    assert_eq!(tag, CompletionTag::FatalTrap.as_u32());
    assert_eq!(completion.value.as_int32(), Some(TRAP_PANIC));
}

#[test]
fn tls_nesting_restores_the_outer_dispatcher() {
    let mut regs = [Value::UNINITIALIZED; 1];
    let mut frame = frame_with(&mut regs);
    let mut completion = Completion::new(Value::UNDEFINED);
    let mut outer = Recorder::normal(Value::int32(1));
    let mut inner = Recorder::normal(Value::int32(2));

    with_native_ops(&mut outer, || {
        test_bamts_create_object(&mut frame, &mut completion);
        assert_eq!(completion.value.as_int32(), Some(1));
        with_native_ops(&mut inner, || {
            test_bamts_create_object(&mut frame, &mut completion);
            assert_eq!(completion.value.as_int32(), Some(2));
        });
        // The inner scope has ended: the outer dispatcher is restored.
        test_bamts_create_object(&mut frame, &mut completion);
        assert_eq!(completion.value.as_int32(), Some(1));
    });
    // Both scopes ended: no dispatcher, so a fatal trap.
    let tag = test_bamts_create_object(&mut frame, &mut completion);
    assert_eq!(tag, CompletionTag::FatalTrap.as_u32());
}

#[test]
fn tls_is_restored_after_a_panicking_body() {
    let mut regs = [Value::UNINITIALIZED; 1];
    let mut frame = frame_with(&mut regs);
    let mut completion = Completion::new(Value::UNDEFINED);
    let mut ops = Recorder::normal(Value::int32(1));

    let result = quietly(AssertUnwindSafe(|| {
        with_native_ops(&mut ops, || panic!("body panic"));
    }));
    assert!(result.is_err());
    // The guard restored the previous (empty) dispatcher on unwind.
    let tag = test_bamts_create_object(&mut frame, &mut completion);
    assert_eq!(tag, CompletionTag::FatalTrap.as_u32());
}

#[test]
fn native_frame_new_validates_metadata() {
    let mut regs = [Value::int32(1), Value::int32(2)];
    let base = regs.as_mut_ptr();
    let mut frame = ShadowFrame::new(core::ptr::null_mut(), 0, 3, base, 2);
    // Length mismatch against the frame header.
    {
        let mut short = [Value::int32(1)];
        assert!(NativeFrame::new(&mut frame, &mut short).is_none());
    }
    // Pointer mismatch against the frame header.
    {
        let mut other = [Value::int32(1), Value::int32(2)];
        assert!(NativeFrame::new(&mut frame, &mut other).is_none());
    }
    // Exact match.
    {
        let native = NativeFrame::new(&mut frame, &mut regs);
        assert!(native.is_some());
    }
}

#[test]
fn native_frame_from_raw_validates_and_addresses_registers() {
    // SAFETY: from_raw rejects a null or misaligned pointer before any
    // dereference, so neither call accesses memory.
    assert!(unsafe { NativeFrame::from_raw(core::ptr::null_mut()) }.is_none());
    assert!(
        unsafe { NativeFrame::from_raw(core::ptr::null_mut::<ShadowFrame>().wrapping_byte_add(1)) }
            .is_none()
    );

    let mut regs = [Value::int32(10), Value::int32(20)];
    let mut frame = ShadowFrame::new(core::ptr::null_mut(), 7, 11, regs.as_mut_ptr(), 2);
    {
        // SAFETY: `frame` is a live, unaliased local and its metadata points
        // at exactly the two initialized Values in `regs` for this scope.
        let mut native = unsafe { NativeFrame::from_raw(&mut frame) }.expect("valid frame");
        assert_eq!(native.handle_len(), 2);
        assert_eq!(native.module_id(), 11);
        assert_eq!(native.pc(), 7);
        assert_eq!(native.register(0), Value::int32(10));
        assert_eq!(native.try_register(5), None);
        native.set_register(1, Value::int32(99));
        assert!(native.try_set_register(1, Value::int32(99)));
        assert!(!native.try_set_register(5, Value::int32(0)));
        native.set_resume(3);
    }
    assert_eq!(frame.bytecode_pc, 3);
    assert_eq!(regs[1], Value::int32(99));
}

#[test]
fn native_frame_from_raw_rejects_handles_overlapping_header() {
    let mut frame = ShadowFrame::new(core::ptr::null_mut(), 0, 0, core::ptr::null_mut(), 1);
    frame.handles = core::ptr::addr_of_mut!(frame).cast::<Value>();
    // SAFETY: `frame` is live and aligned; this test intentionally supplies
    // malformed metadata to verify it is rejected before aliasing references.
    assert!(unsafe { NativeFrame::from_raw(&mut frame) }.is_none());
}

unsafe extern "C" fn entry_returns_seven(_frame: *mut ShadowFrame, out: *mut Completion) -> u32 {
    // SAFETY: the test passes a valid, writable `Completion` out-parameter.
    unsafe { core::ptr::write(out, Completion::new(Value::int32(7))) };
    CompletionTag::Normal.as_u32()
}

unsafe extern "C" fn entry_returns_invalid_tag(
    _frame: *mut ShadowFrame,
    out: *mut Completion,
) -> u32 {
    // SAFETY: the test passes a valid, writable completion pointer.
    unsafe { core::ptr::write(out, Completion::new(Value::int32(99))) };
    u32::MAX
}

#[test]
fn invalid_native_completion_tag_replaces_stale_output() {
    let mut regs: [Value; 0] = [];
    let mut frame = ShadowFrame::new(core::ptr::null_mut(), 0, 0, regs.as_mut_ptr(), 0);
    let mut out = Completion::new(Value::int32(123));
    // SAFETY: test entry has the native ABI and frame/output are live, unique.
    let tag = unsafe { call_native_entry(entry_returns_invalid_tag, &mut frame, &mut out) };
    assert_eq!(tag, CompletionTag::FatalTrap);
    assert_eq!(out.value.as_int32(), Some(TRAP_INVALID_COMPLETION_TAG));
}

fn unit(module_id: u32, function_id: u32) -> UnitDescriptor {
    UnitDescriptor {
        function_id,
        module_id,
        entry: entry_returns_seven,
    }
}

fn program(
    bytecode: &[u8],
    units: &[UnitDescriptor],
    entry_module: u32,
    entry_function: u32,
) -> ProgramDescriptor {
    ProgramDescriptor {
        magic: AOT_MAGIC,
        abi_version: AOT_ABI_VERSION,
        flags: 0,
        bytecode: bytecode.as_ptr(),
        bytecode_len: bytecode.len(),
        units: units.as_ptr(),
        unit_count: units.len(),
        entry_function,
        entry_module,
    }
}

/// Validates a locally-built descriptor after proving its raw pointer fields
/// describe the supplied backing slices.
fn linked_of<'a>(
    descriptor: &'a ProgramDescriptor,
    bytecode: &'a [u8],
    units: &'a [UnitDescriptor],
) -> Result<LinkedProgram<'a>, AbiError> {
    assert_eq!(descriptor.bytecode_len, bytecode.len());
    assert!(bytecode.is_empty() || core::ptr::eq(descriptor.bytecode, bytecode.as_ptr()));
    assert_eq!(descriptor.unit_count, units.len());
    assert!(units.is_empty() || core::ptr::eq(descriptor.units, units.as_ptr()));
    // SAFETY: the pointer/length pairs were checked against live immutable
    // backing slices above; both slices outlive the returned program view.
    unsafe { LinkedProgram::from_descriptor(descriptor) }
}

#[test]
fn linked_program_validates_and_invokes_tuple_identities() {
    let bytecode = [1u8, 2, 3];
    let units = [unit(2, 4), unit(2, 5), unit(3, 5)];
    let descriptor = program(&bytecode, &units, 3, 5);
    let linked = linked_of(&descriptor, &bytecode, &units).expect("valid image");
    assert_eq!(linked.bytecode(), &[1, 2, 3]);
    assert_eq!(linked.program_bytes(), &[1, 2, 3]);
    assert_eq!(linked.units().len(), 3);
    assert_eq!(linked.entry_module(), 3);
    assert_eq!(linked.entry_function(), 5);
    assert!(linked.unit(2, 5).is_some());
    assert!(linked.unit(3, 5).is_some());
    assert!(linked.unit(3, 4).is_none());

    let mut regs: [Value; 0] = [];
    let mut frame = ShadowFrame::new(core::ptr::null_mut(), 0, 3, regs.as_mut_ptr(), 0);
    let mut completion = Completion::new(Value::UNDEFINED);
    let tag = linked
        .invoke(3, 5, &mut frame, &mut completion)
        .expect("entry present");
    assert_eq!(tag, CompletionTag::Normal);
    assert_eq!(completion.value.as_int32(), Some(7));

    let mut mismatched_frame = ShadowFrame::new(core::ptr::null_mut(), 0, 2, regs.as_mut_ptr(), 0);
    let mut mismatched_completion = Completion::new(Value::int32(123));
    assert_eq!(
        linked.invoke(3, 5, &mut mismatched_frame, &mut mismatched_completion),
        Err(AbiError::FrameModuleMismatch {
            selected_module_id: 3,
            frame_module_id: 2,
        })
    );
    assert_eq!(mismatched_completion.value.as_int32(), Some(123));

    assert_eq!(
        linked.invoke(4, 5, &mut frame, &mut completion).err(),
        Some(AbiError::UnknownFunction {
            module_id: 4,
            function_id: 5,
        })
    );
}

#[test]
fn linked_program_rejects_malformed_descriptors() {
    let bytecode = [1u8, 2, 3];
    let units = [unit(2, 5)];

    let mut bad_magic = program(&bytecode, &units, 2, 5);
    bad_magic.magic = 0;
    assert_eq!(
        linked_of(&bad_magic, &bytecode, &units).err(),
        Some(AbiError::BadMagic { found: 0 })
    );

    let mut bad_version = program(&bytecode, &units, 2, 5);
    bad_version.abi_version = 1;
    assert_eq!(
        linked_of(&bad_version, &bytecode, &units).err(),
        Some(AbiError::UnsupportedAbiVersion { found: 1 })
    );

    let mut bad_flags = program(&bytecode, &units, 2, 5);
    bad_flags.flags = 1;
    assert_eq!(
        linked_of(&bad_flags, &bytecode, &units).err(),
        Some(AbiError::NonZeroFlags { flags: 1 })
    );

    let empty_bytecode = program(&[], &units, 2, 5);
    assert_eq!(
        linked_of(&empty_bytecode, &[], &units).err(),
        Some(AbiError::EmptyBytecode)
    );

    let empty_units = program(&bytecode, &[], 2, 5);
    assert_eq!(
        linked_of(&empty_units, &bytecode, &[]).err(),
        Some(AbiError::EmptyUnits)
    );
}

#[test]
fn linked_program_rejects_unsorted_duplicate_and_missing_tuple_entries() {
    let bytecode = [1u8, 2, 3];

    let unsorted = [unit(2, 5), unit(1, 9)];
    let unsorted_descriptor = program(&bytecode, &unsorted, 2, 5);
    assert_eq!(
        linked_of(&unsorted_descriptor, &bytecode, &unsorted).err(),
        Some(AbiError::UnsortedUnits {
            previous_module_id: 2,
            previous_function_id: 5,
            module_id: 1,
            function_id: 9,
        })
    );

    let duplicate = [unit(2, 5), unit(2, 5)];
    let duplicate_descriptor = program(&bytecode, &duplicate, 2, 5);
    assert_eq!(
        linked_of(&duplicate_descriptor, &bytecode, &duplicate).err(),
        Some(AbiError::DuplicateFunction {
            module_id: 2,
            function_id: 5,
        })
    );

    let units = [unit(2, 5), unit(3, 5)];
    let missing_entry = program(&bytecode, &units, 4, 5);
    assert_eq!(
        linked_of(&missing_entry, &bytecode, &units).err(),
        Some(AbiError::EntryFunctionMissing {
            module_id: 4,
            function_id: 5,
        })
    );
}

#[test]
fn null_out_is_a_fatal_trap_without_dereference() {
    let mut regs = [Value::UNINITIALIZED; 1];
    let mut frame = frame_with(&mut regs);
    let mut ops = Recorder::normal(Value::int32(1));
    // Null `out`: the wrapper returns the fatal tag and never writes a body.
    let tag = with_native_ops(&mut ops, || {
        test_bamts_load_global(&mut frame, 0, core::ptr::null_mut())
    });
    assert_eq!(tag, CompletionTag::FatalTrap.as_u32());
}

#[test]
fn iterator_step_wrapper_dispatches_the_raw_result_call() {
    let mut regs = [Value::UNINITIALIZED; 1];
    let mut frame = frame_with(&mut regs);
    let mut completion = Completion::new(Value::UNDEFINED);
    let mut ops = Recorder::normal(Value::int32(7));
    let tag = with_native_ops(&mut ops, || {
        test_bamts_iterator_step(&mut frame, Value::NULL.to_bits(), &mut completion)
    });
    assert_eq!(tag, CompletionTag::Normal.as_u32());
    assert_eq!(completion.value.as_int32(), Some(7));
    assert_eq!(
        ops.last.get(),
        Some(HelperCall::IteratorStep {
            iterator: Value::NULL,
        })
    );
}

#[test]
fn iterator_result_writes_both_registers() {
    let mut regs = [Value::UNINITIALIZED; 2];
    let mut frame = frame_with(&mut regs);
    let mut completion = Completion::new(Value::UNDEFINED);
    let mut ops = Recorder::normal(Value::UNDEFINED);
    let tag = with_native_ops(&mut ops, || {
        test_bamts_iterator_result(&mut frame, Value::NULL.to_bits(), 0, 1, &mut completion)
    });
    assert_eq!(tag, CompletionTag::Normal.as_u32());
    assert_eq!(regs[0], Value::TRUE);
    assert_eq!(regs[1], Value::int32(9));
    assert_eq!(
        ops.last.get(),
        Some(HelperCall::IteratorResult {
            result: Value::NULL,
            done_reg: 0,
            value_reg: 1,
        })
    );
}

#[test]
fn iterator_result_out_of_range_register_is_fatal_trap() {
    let mut regs = [Value::UNINITIALIZED; 1];
    let mut frame = frame_with(&mut regs);
    let mut completion = Completion::new(Value::UNDEFINED);
    let mut ops = Recorder::normal(Value::UNDEFINED);
    let tag = with_native_ops(&mut ops, || {
        test_bamts_iterator_result(&mut frame, Value::NULL.to_bits(), 99, 0, &mut completion)
    });
    assert_eq!(tag, CompletionTag::FatalTrap.as_u32());
    assert_eq!(completion.value.as_int32(), Some(TRAP_INVALID_REGISTER));
    // The dispatcher was never reached, so no register was mutated.
    assert_eq!(regs[0], Value::UNINITIALIZED);
}

#[test]
fn to_object_wrapper_dispatches_exact_payload() {
    let mut regs = [Value::UNINITIALIZED; 1];
    let mut frame = frame_with(&mut regs);
    let mut completion = Completion::new(Value::UNDEFINED);
    let mut ops = Recorder::normal(Value::int32(7));
    let tag = with_native_ops(&mut ops, || {
        test_bamts_to_object(&mut frame, Value::int32(5).to_bits(), &mut completion)
    });
    assert_eq!(tag, CompletionTag::Normal.as_u32());
    assert_eq!(completion.value, Value::int32(7));
    assert_eq!(
        ops.last.get(),
        Some(HelperCall::ToObject {
            value: Value::int32(5),
        })
    );
}

#[test]
fn close_result_wrappers_dispatch_exact_payloads() {
    let mut regs = [Value::UNINITIALIZED; 1];
    let mut frame = frame_with(&mut regs);
    let mut completion = Completion::new(Value::UNDEFINED);
    let mut ops = Recorder::normal(Value::int32(7));
    let close_tag = with_native_ops(&mut ops, || {
        test_bamts_iterator_close(&mut frame, Value::NULL.to_bits(), 1, 0, &mut completion)
    });
    assert_eq!(close_tag, CompletionTag::Normal.as_u32());
    assert_eq!(
        ops.last.get(),
        Some(HelperCall::IteratorClose {
            iterator: Value::NULL,
            mode: 1,
            called_reg: 0,
        })
    );

    let require_tag = with_native_ops(&mut ops, || {
        test_bamts_require_close_result(
            &mut frame,
            Value::int32(7).to_bits(),
            Value::TRUE.to_bits(),
            &mut completion,
        )
    });
    assert_eq!(require_tag, CompletionTag::Normal.as_u32());
    assert_eq!(
        ops.last.get(),
        Some(HelperCall::RequireCloseResult {
            result: Value::int32(7),
            called: Value::TRUE,
        })
    );

    let dispose_tag = with_native_ops(&mut ops, || {
        test_bamts_dispose_capture(&mut frame, Value::NULL.to_bits(), 1, 0, &mut completion)
    });
    assert_eq!(dispose_tag, CompletionTag::Normal.as_u32());
    assert_eq!(
        ops.last.get(),
        Some(HelperCall::DisposeCapture {
            src: Value::NULL,
            hint: 1,
            kind_reg: 0,
        })
    );
}

#[test]
fn dispose_capture_out_of_range_kind_register_is_fatal_trap() {
    let mut regs = [Value::UNINITIALIZED; 1];
    let mut frame = frame_with(&mut regs);
    let mut completion = Completion::new(Value::UNDEFINED);
    let mut ops = Recorder::normal(Value::UNDEFINED);
    let tag = with_native_ops(&mut ops, || {
        test_bamts_dispose_capture(&mut frame, Value::NULL.to_bits(), 0, 99, &mut completion)
    });
    assert_eq!(tag, CompletionTag::FatalTrap.as_u32());
    assert_eq!(completion.value.as_int32(), Some(TRAP_INVALID_REGISTER));
    assert_eq!(regs[0], Value::UNINITIALIZED);
}

#[test]
fn construct_with_new_target_wrapper_dispatches_all_three_values() {
    let mut regs = [Value::UNINITIALIZED; 1];
    let mut frame = frame_with(&mut regs);
    let mut completion = Completion::new(Value::UNDEFINED);
    let mut ops = Recorder::normal(Value::int32(5));
    let tag = with_native_ops(&mut ops, || {
        test_bamts_construct_with_new_target(
            &mut frame,
            Value::int32(31).to_bits(),
            Value::int32(37).to_bits(),
            Value::int32(41).to_bits(),
            &mut completion,
        )
    });
    assert_eq!(tag, CompletionTag::Normal.as_u32());
    assert_eq!(completion.value, Value::int32(5));
    assert_eq!(
        ops.last.get(),
        Some(HelperCall::ConstructWithNewTarget {
            callee: Value::int32(31),
            new_target: Value::int32(37),
            arguments: Value::int32(41),
        })
    );
}

#[test]
fn define_data_property_helper_abi_is_appended_at_42() {
    // The pinned ABI: index 42 directly after ConstructWithNewTarget.
    assert_eq!(NativeHelper::ConstructWithNewTarget.as_u32(), 41);
    assert_eq!(NativeHelper::DefineDataProperty.as_u32(), 42);
    assert_eq!(
        NativeHelper::DefineDataProperty.symbol(),
        "bamts_define_data_property"
    );
    assert_eq!(
        NativeHelper::from_u32(42),
        Some(NativeHelper::DefineDataProperty)
    );
    // Earlier appends stay stable.
    assert_eq!(NativeHelper::Construct.as_u32(), 10);
    assert_eq!(NativeHelper::Construct.symbol(), "bamts_construct");
    assert_eq!(
        NativeHelper::from_u32(41),
        Some(NativeHelper::ConstructWithNewTarget)
    );
}

#[test]
fn own_descriptor_slot_helpers_abi_are_appended_at_43_and_44() {
    // The pinned ABI: indices 43/44 directly after DefineDataProperty.
    assert_eq!(NativeHelper::DefineDataProperty.as_u32(), 42);
    assert_eq!(NativeHelper::LoadOwnDescriptorSlot.as_u32(), 43);
    assert_eq!(NativeHelper::DefineOwnDescriptorSlot.as_u32(), 44);
    assert_eq!(
        NativeHelper::LoadOwnDescriptorSlot.symbol(),
        "bamts_load_own_descriptor_slot"
    );
    assert_eq!(
        NativeHelper::DefineOwnDescriptorSlot.symbol(),
        "bamts_define_own_descriptor_slot"
    );
    assert_eq!(
        NativeHelper::from_u32(43),
        Some(NativeHelper::LoadOwnDescriptorSlot)
    );
    assert_eq!(
        NativeHelper::from_u32(44),
        Some(NativeHelper::DefineOwnDescriptorSlot)
    );
    assert_eq!(
        NativeHelper::from_u32(45),
        Some(NativeHelper::WithHasBinding)
    );
    assert_eq!(NativeHelper::from_u32(46), Some(NativeHelper::ResumeMode));
    assert_eq!(NativeHelper::from_u32(HELPER_COUNT), None);
    // Earlier appends stay stable.
    assert_eq!(NativeHelper::DefineDataProperty.as_u32(), 42);
    assert_eq!(
        NativeHelper::DefineDataProperty.symbol(),
        "bamts_define_data_property"
    );
    assert_eq!(
        NativeHelper::from_u32(42),
        Some(NativeHelper::DefineDataProperty)
    );
}

#[test]
fn define_data_property_wrapper_dispatches_object_key_value() {
    let mut regs = [Value::UNINITIALIZED; 1];
    let mut frame = frame_with(&mut regs);
    let mut completion = Completion::new(Value::UNDEFINED);
    let mut ops = Recorder::normal(Value::UNDEFINED);
    let tag = with_native_ops(&mut ops, || {
        test_bamts_define_data_property(
            &mut frame,
            Value::int32(1).to_bits(),
            Value::int32(2).to_bits(),
            Value::int32(3).to_bits(),
            &mut completion,
        )
    });
    assert_eq!(tag, CompletionTag::Normal.as_u32());
    assert_eq!(completion.value, Value::UNDEFINED);
    assert_eq!(
        ops.last.get(),
        Some(HelperCall::DefineDataProperty {
            object: Value::int32(1),
            key: Value::int32(2),
            value: Value::int32(3),
        })
    );
}

#[test]
fn load_own_descriptor_slot_wrapper_dispatches_object_key_slot() {
    let mut regs = [Value::UNINITIALIZED; 1];
    let mut frame = frame_with(&mut regs);
    let mut completion = Completion::new(Value::UNDEFINED);
    let mut ops = Recorder::normal(Value::int32(9));
    let tag = with_native_ops(&mut ops, || {
        test_bamts_load_own_descriptor_slot(
            &mut frame,
            Value::int32(1).to_bits(),
            Value::int32(2).to_bits(),
            0,
            &mut completion,
        )
    });
    assert_eq!(tag, CompletionTag::Normal.as_u32());
    assert_eq!(completion.value, Value::int32(9));
    assert_eq!(
        ops.last.get(),
        Some(HelperCall::LoadOwnDescriptorSlot {
            object: Value::int32(1),
            key: Value::int32(2),
            slot: 0,
        })
    );
}

#[test]
fn define_own_descriptor_slot_wrapper_dispatches_object_key_src_slot() {
    let mut regs = [Value::UNINITIALIZED; 1];
    let mut frame = frame_with(&mut regs);
    let mut completion = Completion::new(Value::UNDEFINED);
    let mut ops = Recorder::normal(Value::UNDEFINED);
    let tag = with_native_ops(&mut ops, || {
        test_bamts_define_own_descriptor_slot(
            &mut frame,
            Value::int32(1).to_bits(),
            Value::int32(2).to_bits(),
            Value::int32(3).to_bits(),
            2,
            &mut completion,
        )
    });
    assert_eq!(tag, CompletionTag::Normal.as_u32());
    assert_eq!(completion.value, Value::UNDEFINED);
    assert_eq!(
        ops.last.get(),
        Some(HelperCall::DefineOwnDescriptorSlot {
            object: Value::int32(1),
            key: Value::int32(2),
            src: Value::int32(3),
            slot: 2,
        })
    );
}

#[test]
fn suppress_error_wrapper_dispatches_both_error_values() {
    let mut regs = [Value::UNINITIALIZED; 1];
    let mut frame = frame_with(&mut regs);
    let mut completion = Completion::new(Value::UNDEFINED);
    let mut ops = Recorder::normal(Value::int32(7));
    let tag = with_native_ops(&mut ops, || {
        test_bamts_suppress_error(
            &mut frame,
            Value::int32(11).to_bits(),
            Value::int32(22).to_bits(),
            &mut completion,
        )
    });
    assert_eq!(tag, CompletionTag::Normal.as_u32());
    assert_eq!(completion.value, Value::int32(7));
    assert_eq!(
        ops.last.get(),
        Some(HelperCall::SuppressError {
            error: Value::int32(11),
            suppressed: Value::int32(22),
        })
    );
}

#[test]
fn iterator_next_out_of_range_register_is_fatal_trap() {
    let mut regs = [Value::UNINITIALIZED; 1];
    let mut frame = frame_with(&mut regs);
    let mut completion = Completion::new(Value::UNDEFINED);
    let mut ops = Recorder::normal(Value::UNDEFINED);
    let tag = with_native_ops(&mut ops, || {
        test_bamts_iterator_next(&mut frame, Value::NULL.to_bits(), 99, 0, &mut completion)
    });
    assert_eq!(tag, CompletionTag::FatalTrap.as_u32());
    assert_eq!(completion.value.as_int32(), Some(TRAP_INVALID_REGISTER));
    // The dispatcher was never reached, so no register was mutated.
    assert_eq!(regs[0], Value::UNINITIALIZED);
}
