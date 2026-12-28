//! The native semantic engine.
//!
//! [`NativeEngine`] is the runtime side of the native-execution ABI. It
//! implements [`bamts_native::NativeOps`] — the panic- and nesting-safe seam the
//! generated `bamts_*` helpers dispatch into — by reusing the *exact* heap,
//! global, host, and value-semantic methods of the interpreter [`Machine`]. It
//! adds no second copy of any JavaScript semantic: `dispatch` funnels every one
//! of the 53 helpers (which cover all 58 opcodes) into the shared [`Machine`]
//! methods, so the interpreter and the native engine agree by construction.
//!
//! What the engine owns beyond the shared semantics is exactly the layer the
//! interpreter's dispatch loop cannot be reused for: its own **activation
//! records** (`this`/`arguments`/`new.target`, resume state), **register
//! lifetime** (each frame's register file is a driver-stack local, never
//! engine state, so a validated [`NativeFrame`] view borrows it disjointly),
//! **completions/handlers**, **suspend/resume**, and **stdout/exit**.
//!
//! # `&self` dispatch and interior mutability
//!
//! [`NativeOps::dispatch`] takes `&self`: a re-entrant helper (a nested `Call`
//! or accessor invocation) dispatches back into the *same* engine on the same
//! thread while an outer `dispatch` is still on the stack. A `&mut self`
//! receiver would make those nested reborrows aliasing UB, so all mutable
//! engine state lives behind [`RefCell`]/[`Cell`]. The invariant that keeps this
//! sound and panic-free: **no borrow guard is ever held across a nested call**
//! ([`NativeEntryTable::invoke`], [`NativeEngine::execute`], or
//! [`NativeEngine::invoke_callee`]). Every `machine`/`activations` borrow is
//! taken, used, and dropped before the nested call begins.
//!
//! # Two backends, one semantic core
//!
//! * **Reference** ([`NativeEngine::run`]) — the compiler-free driver. It walks
//!   verified bytecode, and for every value/heap/host operation constructs the
//!   [`HelperCall`] the code generator would emit and routes it through
//!   [`NativeOps::dispatch`]. Control flow (branches, calls, handler search,
//!   suspend/resume) is the driver's, standing in for the CLIF the AOT/JIT
//!   backend generates. It never invokes [`Machine::run`] or its loop.
//! * **Linked** ([`run_linked_program`]) — the real AOT/JIT path. It installs
//!   the engine as the thread's [`NativeOps`] with
//!   [`bamts_native::with_native_ops`] and invokes compiled entries through a
//!   borrowed [`bamts_native::NativeEntryTable`]; the compiled code calls the
//!   `bamts_*` helpers, which dispatch back into the same engine.
//!
//! Both backends share the identical `dispatch`/`truthy` implementation.
//!
//! No `unsafe` lives here: [`bamts_native::ShadowFrame::new`] and
//! [`bamts_native::NativeFrame::new`] are safe constructors, and all raw-pointer
//! dereferencing stays inside `bamts-native`.

use std::borrow::Cow;
use std::cell::{Cell, RefCell};
use std::error::Error;
use std::fmt;
use std::sync::Arc;

use bamts_bytecode::{
    ConstantId, DisposeHint, EcmaString, FunctionId, Instruction, IntrinsicErrorKind, Module,
    ModuleId, Pc, Program, Verified,
};
pub use bamts_native::AbiError;
pub use bamts_native::tiering::WarmupPolicy;
use bamts_native::tiering::{DeoptReason, SiteProfile, Tier, TieringState, deopt_reason};
use bamts_native::{
    Completion, CompletionTag, Decoded, HelperCall, HelperResult, NativeEntryTable, NativeFrame,
    NativeOps, ShadowFrame, Value, with_native_ops_ref,
};

use crate::intrinsics::BuiltinOutcome;
use crate::vm::generator_async::GeneratorCompletion;
use crate::{
    ArrayElementKind, CalleeKind, EvalFailure, Execution, ExecutionOutcome, GeneratorResume,
    GeneratorStart, GetOutcome, HeapEntry, Host, IteratorNextPrepared, Limits, Machine, Property,
    PropertyMap, RuntimeError, RuntimeErrorKind, SetOutcome, SuspendedActivation, ThrowOrigin,
    accessor_from_selector, binary_from_selector, iterator_kind_from_selector, unary_from_selector,
};

// -- ABI selector encoders (inverse of the shared `*_from_selector` decoders) --
//
// The reference driver holds a `bamts_bytecode` operator enum and must produce
// the raw `u32` selector the code generator would pass, so the value round-trips
// through the same `HelperCall`/`dispatch` seam generated code uses. The mapping
// is byte-identical to `bamts_codegen`'s `*_op_selector` functions.

fn unary_to_selector(op: bamts_bytecode::UnaryOp) -> u32 {
    use bamts_bytecode::UnaryOp;
    match op {
        UnaryOp::Void => 0,
        UnaryOp::TypeOf => 1,
        UnaryOp::Plus => 2,
        UnaryOp::Negate => 3,
        UnaryOp::BitwiseNot => 4,
        UnaryOp::LogicalNot => 5,
        UnaryOp::ToString => 6,
        UnaryOp::ToPropertyKey => 7,
    }
}

fn binary_to_selector(op: bamts_bytecode::BinaryOp) -> u32 {
    use bamts_bytecode::BinaryOp;
    match op {
        BinaryOp::Add => 0,
        BinaryOp::Subtract => 1,
        BinaryOp::Multiply => 2,
        BinaryOp::Divide => 3,
        BinaryOp::Remainder => 4,
        BinaryOp::Exponent => 5,
        BinaryOp::BitAnd => 6,
        BinaryOp::BitOr => 7,
        BinaryOp::BitXor => 8,
        BinaryOp::ShiftLeft => 9,
        BinaryOp::ShiftRight => 10,
        BinaryOp::UnsignedShiftRight => 11,
        BinaryOp::Equal => 12,
        BinaryOp::NotEqual => 13,
        BinaryOp::StrictEqual => 14,
        BinaryOp::StrictNotEqual => 15,
        BinaryOp::LessThan => 16,
        BinaryOp::LessThanOrEqual => 17,
        BinaryOp::GreaterThan => 18,
        BinaryOp::GreaterThanOrEqual => 19,
        BinaryOp::InstanceOf => 20,
        BinaryOp::In => 21,
    }
}

fn iterator_kind_to_selector(kind: bamts_bytecode::IteratorKind) -> u32 {
    use bamts_bytecode::IteratorKind;
    match kind {
        IteratorKind::Sync => 0,
        IteratorKind::Async => 1,
        IteratorKind::Keys => 2,
    }
}

fn iterator_close_mode_to_selector(mode: bamts_bytecode::IteratorCloseMode) -> u32 {
    use bamts_bytecode::IteratorCloseMode;
    match mode {
        IteratorCloseMode::Propagate => 0,
        IteratorCloseMode::PreserveAbrupt => 1,
    }
}

fn dispose_hint_to_selector(hint: DisposeHint) -> u32 {
    match hint {
        DisposeHint::Sync => 0,
        DisposeHint::Async => 1,
    }
}

fn accessor_to_selector(kind: bamts_bytecode::AccessorKind) -> u32 {
    use bamts_bytecode::AccessorKind;
    match kind {
        AccessorKind::Getter => 0,
        AccessorKind::Setter => 1,
        AccessorKind::ClassGetter => 2,
        AccessorKind::ClassSetter => 3,
    }
}

fn descriptor_slot_to_selector(slot: bamts_bytecode::DescriptorSlot) -> u32 {
    use bamts_bytecode::DescriptorSlot;
    match slot {
        DescriptorSlot::Value => 0,
        DescriptorSlot::Getter => 1,
        DescriptorSlot::Setter => 2,
        DescriptorSlot::Entire => 4,
    }
}

fn descriptor_slot_from_selector(selector: u32) -> Option<bamts_bytecode::DescriptorSlot> {
    use bamts_bytecode::DescriptorSlot;
    match selector {
        0 => Some(DescriptorSlot::Value),
        1 => Some(DescriptorSlot::Getter),
        2 => Some(DescriptorSlot::Setter),
        4 => Some(DescriptorSlot::Entire),
        _ => None,
    }
}

// -- Errors ------------------------------------------------------------------

/// A native-execution failure: a runtime error, an AOT/entry linkage error, or
/// an unrecoverable native trap whose completion value carries a trap id.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum NativeError {
    /// A deterministic runtime error (throw, limit, or malformed value).
    Runtime(RuntimeError),
    /// An AOT image or entry-table linkage failure.
    Abi(AbiError),
    /// The entry table was not compiled from the supplied program's canonical bytes.
    ProgramMismatch,
    /// A native entry returned `FatalTrap`; `value` is the raw trap id word.
    FatalTrap { value: Value },
    /// A caller-supplied [`bamts_cancel::CancellationToken`] was triggered.
    Cancelled,
}

impl fmt::Display for NativeError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            NativeError::Runtime(error) => write!(formatter, "{error}"),
            NativeError::Abi(error) => write!(formatter, "{error}"),
            NativeError::ProgramMismatch => {
                write!(
                    formatter,
                    "native entries were compiled from different program bytes"
                )
            }
            NativeError::FatalTrap { value } => {
                write!(
                    formatter,
                    "native fatal trap (value {:#018x})",
                    value.to_bits()
                )
            }
            NativeError::Cancelled => formatter.write_str("operation cancelled"),
        }
    }
}

impl Error for NativeError {}

impl From<RuntimeError> for NativeError {
    fn from(error: RuntimeError) -> Self {
        NativeError::Runtime(error)
    }
}

impl From<AbiError> for NativeError {
    fn from(error: AbiError) -> Self {
        NativeError::Abi(error)
    }
}

// -- Engine state ------------------------------------------------------------

/// Which entry-invocation seam a nested runtime call re-enters.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Backend {
    /// The compiler-free driver; nested calls recurse into [`NativeEngine::execute`].
    Reference,
    /// Compiled entries; nested calls go through the [`NativeEntryTable`].
    Linked,
}

/// A resolved bytecode owner that outlives a temporary machine borrow.
enum CodeRef<'m> {
    Root(&'m Program<Verified>),
    Dynamic(Arc<Program<Verified>>),
}

impl CodeRef<'_> {
    fn code(&self, module: ModuleId) -> &Module<Verified> {
        match self {
            Self::Root(program) => {
                &program
                    .module(module)
                    .expect("verified native module id remains in bounds")
                    .code
            }
            Self::Dynamic(program) => &program.modules()[0].code,
        }
    }
}

/// A native activation record. It holds only per-call *metadata*; the register
/// file lives as a driver-stack-local `Vec<Value>` so a [`NativeFrame`] can
struct Activation {
    this_value: Value,
    new_target: Value,
    args: Vec<Value>,
    arguments_object: Option<Value>,
    /// The pending GeneratorCompletion delivered to HelperCall::ResumeValue /
    /// [`HelperCall::ResumeMode`] (linked backend).
    pending_resume: Option<GeneratorCompletion>,
    /// The executing function; [`ShadowFrame`] carries only module and pc, so
    /// the activation supplies the function id for sourced errors and handler
    /// lookup at the helper boundary.
    target: crate::RuntimeFunction,
}

/// A thrown value together with its origin, threaded out of `dispatch` through
/// the engine (the native completion ABI carries only a value).
#[derive(Clone, Copy)]
struct PendingThrow {
    value: Value,
    origin: ThrowOrigin,
}

/// How a single driven instruction resolves.
enum Flow {
    /// Advance to the next instruction.
    Next,
    /// Jump to a program counter.
    Goto(usize),
    /// No covering handler; unwind this frame with the thrown value.
    Unwind(Value, ThrowOrigin),
}

/// The observable result of driving one activation to termination.
enum FrameCompletion {
    Normal(Value),
    Unwind(Value, ThrowOrigin, usize),
    Suspend(Value, u32),
}

/// Outcome of an OSR attempt from a taken back edge inside [`NativeEngine::run_frame`].
enum OsrFlow {
    /// Compiled activation finished; unwind the interpreted frame.
    Done(FrameCompletion),
    /// Deopt reconstruction: continue this interpreted frame at `pc`.
    ContinueAt(usize),
}
#[derive(Clone, Copy)]
enum FrameDrive {
    Ordinary,
    GeneratorStart,
    GeneratorResume {
        token: u32,
        completion: GeneratorCompletion,
    },
    /// Re-enter the instruction loop at `pc` (deopt reconstruction).
    Resume {
        pc: usize,
    },
}

/// The result of invoking a callee (runtime function, host entity, or foreign
/// value).
enum InvokeOutcome {
    Value(Value),
    Threw(Value, ThrowOrigin),
    /// An unrecoverable error; the engine's pending trap state is set.
    Fatal,
}

enum ImportFailure {
    Threw(RuntimeError),
    Fatal,
}

/// Per-unit counters returned by a tiered linked run.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct UnitTieringSummary {
    pub module: ModuleId,
    pub function: FunctionId,
    pub invocations: u32,
    pub back_edges: u32,
    pub osr_entries: u32,
    pub deopts: u32,
    pub tier: Tier,
    pub pinned: bool,
    pub cancelled: bool,
}

/// Aggregate tiering report for one [`run_linked_program_tiered`] execution.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TieredRunReport {
    pub units: Vec<UnitTieringSummary>,
}

/// Live per-unit tiering state for a linked program under a [`WarmupPolicy`].
///
/// Dynamic modules are excluded: they have no compiled entries and stay on the
/// reference path for their lifetime.
struct TieringTable {
    units: std::collections::BTreeMap<(ModuleId, FunctionId), UnitTier>,
}

#[derive(Clone, Debug)]
struct UnitTier {
    state: TieringState,
    osr_entries: u32,
    profile: Vec<SiteProfile>,
}

impl TieringTable {
    fn from_program(
        program: &Program<Verified>,
        policy: WarmupPolicy,
    ) -> Result<Self, bamts_native::tiering::TieringError> {
        let mut units = std::collections::BTreeMap::new();
        for (module_index, module) in program.modules().iter().enumerate() {
            let module_id = ModuleId::new(module_index as u32);
            for (function_index, function) in module.code().functions().iter().enumerate() {
                let function_id = FunctionId::new(function_index as u32);
                units.insert(
                    (module_id, function_id),
                    UnitTier {
                        state: TieringState::new(policy)?,
                        osr_entries: 0,
                        profile: vec![SiteProfile::default(); function.code().len()],
                    },
                );
            }
        }
        Ok(Self { units })
    }

    fn get_mut(&mut self, module: ModuleId, function: FunctionId) -> Option<&mut UnitTier> {
        self.units.get_mut(&(module, function))
    }

    fn cancel_all(&mut self) {
        for unit in self.units.values_mut() {
            unit.state.cancel();
        }
    }

    fn report(&self) -> TieredRunReport {
        let units = self
            .units
            .iter()
            .map(|(&(module, function), unit)| UnitTieringSummary {
                module,
                function,
                invocations: unit.state.invocations(),
                back_edges: unit.state.back_edges(),
                osr_entries: unit.osr_entries,
                deopts: unit.state.deopts(),
                tier: unit.state.tier(),
                pinned: unit.state.is_pinned(),
                cancelled: unit.state.is_cancelled(),
            })
            .collect();
        TieredRunReport { units }
    }
}

/// The native semantic engine over a verified program.
///
/// `'m` bounds the module and entry table; `'h` bounds the host borrow. The
/// embedded [`Machine`] owns the shared heap/globals/host/limits and every
/// value-semantic method; the engine never calls [`Machine::run`]. All mutable
/// state is behind [`RefCell`]/[`Cell`] because [`NativeOps`] dispatches on
/// `&self` (see the module docs on re-entrancy).
pub struct NativeEngine<'m, 'h, H: Host> {
    /// The shared semantic core: heap, globals, host, limits, and the one live
    /// module registry used by interpreter and native execution alike.
    machine: RefCell<Machine<'h, H>>,
    /// The verified program whose module-local bytecode drives reference calls.
    program: &'m Program<Verified>,
    /// The compiled entry table, used by the linked backend and nested calls.
    entries: &'m dyn NativeEntryTable,
    backend: Backend,
    /// Metadata for each live activation; register files are driver-stack locals.
    activations: RefCell<Vec<Activation>>,
    /// Buffered process stdout.
    stdout: RefCell<Vec<u8>>,
    /// The process exit code (`0` for normal termination).
    exit_code: Cell<i32>,
    /// A throw's value+origin, set by `dispatch`, consumed by the driver.
    pending_throw: Cell<Option<PendingThrow>>,
    /// The innermost uncaught throw site preserved across a nested call unwind.
    pending_fault: Cell<Option<(crate::RuntimeFunction, usize)>>,
    /// A shallow fatal kind, set by `dispatch`; the driver attaches source.
    pending_fatal_kind: Cell<Option<RuntimeErrorKind>>,
    /// A fully-sourced error from a nested activation, propagated verbatim.
    pending_error: Cell<Option<RuntimeError>>,
    /// A nested entry-table linkage failure, propagated through `FatalTrap`.
    pending_abi_error: Cell<Option<AbiError>>,
    /// Cooperative cancellation signal shared with the embedded [`Machine`].
    cancel: bamts_cancel::CancellationToken,
    /// Live tiering table for [`run_linked_program_tiered`]. `None` on every
    /// existing constructor/build path so linked and reference behavior is
    /// unchanged unless the tiered entry is used.
    tiering: Option<RefCell<TieringTable>>,
}

mod part01;
mod part02;
mod part03;
mod part04;
mod part05;

// -- The NativeOps seam ------------------------------------------------------

impl<'m, 'h, H: Host> NativeOps for NativeEngine<'m, 'h, H> {
    fn truthy(&self, _frame: &mut NativeFrame<'_>, value: Value) -> bool {
        self.machine.borrow().truthy(value)
    }

    fn dispatch(&self, frame: &mut NativeFrame<'_>, call: HelperCall) -> HelperResult {
        self.prepare_native_helper(frame);
        let amount = match call {
            HelperCall::ResumeValue | HelperCall::ResumeMode => None,
            HelperCall::ConsumeFuel { amount } => Some(u64::from(amount)),
            _ => Some(1),
        };
        if let Some(amount) = amount
            && let Err(kind) = self.machine.borrow_mut().consume_fuel(amount)
        {
            return self.fatal(kind);
        }
        let result = match call {
            HelperCall::Call {
                callee,
                this_value,
                arguments,
            } => self.call_helper(callee, this_value, arguments),
            // Tag 12 has no explicit `new.target`: the callee is it.
            HelperCall::Construct { callee, arguments } => {
                self.construct_helper(callee, callee, arguments)
            }
            HelperCall::ConstructWithNewTarget {
                callee,
                new_target,
                arguments,
            } => self.construct_helper(callee, new_target, arguments),
            call => self.helper(frame, call),
        };
        self.finish_helper_result(frame, result)
    }
}

fn is_inline_instruction(instruction: Instruction) -> bool {
    match instruction {
        Instruction::Move { .. }
        | Instruction::Jump { .. }
        | Instruction::JumpIfTrue { .. }
        | Instruction::JumpIfFalse { .. }
        | Instruction::Return { .. }
        | Instruction::Halt
        | Instruction::Throw { .. }
        | Instruction::Suspend { .. }
        | Instruction::Await { .. } => true,
        Instruction::LoadConst { .. }
        | Instruction::Unary { .. }
        | Instruction::Binary { .. }
        | Instruction::CreateObject { .. }
        | Instruction::CreateArray { .. }
        | Instruction::CreateCell { .. }
        | Instruction::CreateClosure { .. }
        | Instruction::GetProperty { .. }
        | Instruction::SetProperty { .. }
        | Instruction::DeleteProperty { .. }
        | Instruction::DefineAccessor { .. }
        | Instruction::DefineDataProperty { .. }
        | Instruction::LoadOwnDescriptorSlot { .. }
        | Instruction::DefineOwnDescriptorSlot { .. }
        | Instruction::WithHasBinding { .. }
        | Instruction::Call { .. }
        | Instruction::Construct { .. }
        | Instruction::ConstructWithNewTarget { .. }
        | Instruction::LoadGlobal { .. }
        | Instruction::StoreGlobal { .. }
        | Instruction::TypeOfGlobal { .. }
        | Instruction::LoadThis { .. }
        | Instruction::LoadArguments { .. }
        | Instruction::LoadNewTarget { .. }
        | Instruction::LoadImportMeta { .. }
        | Instruction::ArrayPush { .. }
        | Instruction::ArrayExtend { .. }
        | Instruction::ObjectSpread { .. }
        | Instruction::SetPrototype { .. }
        | Instruction::CreatePrivateName { .. }
        | Instruction::CreateRegExp { .. }
        | Instruction::GetIterator { .. }
        | Instruction::IteratorNext { .. }
        | Instruction::IteratorStep { .. }
        | Instruction::IteratorResult { .. }
        | Instruction::IteratorClose { .. }
        | Instruction::RequireCloseResult { .. }
        | Instruction::DisposeCapture { .. }
        | Instruction::SuppressError { .. }
        | Instruction::Import { .. }
        | Instruction::ToObject { .. }
        | Instruction::ImportDynamic { .. }
        | Instruction::GetSuper { .. }
        | Instruction::SetSuper { .. }
        | Instruction::ImportAttributes { .. }
        | Instruction::ImportDynamicAttributes { .. }
        | Instruction::CopyDataProperties { .. }
        | Instruction::GetTemplateObject { .. }
        | Instruction::RequireGlobalBinding { .. }
        | Instruction::ThrowIntrinsicError { .. }
        | Instruction::Export { .. } => false,
    }
}

/// Runs a linked program's entry through the native engine and returns its
/// observable outcome. This is the runtime side of the AOT `main`: `entries` is
/// a compiled [`NativeEntryTable`] (an AOT `LinkedProgram` or a JIT program),
/// and the returned [`ExecutionOutcome`] carries buffered stdout and the exit
/// code. It is always available and never feature-gated, so a downstream host
/// crate can link against it directly.
///
/// Returns [`NativeError::ProgramMismatch`] before constructing the engine when
/// `entries` was not compiled from this program's exact canonical encoding.
pub fn run_linked_program<H: Host>(
    program: &Program<Verified>,
    entries: &dyn NativeEntryTable,
    host: &mut H,
    limits: &Limits,
) -> Result<ExecutionOutcome, NativeError> {
    run_linked_program_with_cancel(
        program,
        entries,
        host,
        limits,
        bamts_cancel::CancellationToken::new(),
    )
}

/// Runs a linked program's entry through the native engine with a
/// caller-supplied [`bamts_cancel::CancellationToken`].
///
/// The token is checked before engine construction, immediately before and
/// after the linked entry invocation, and at every fuel, microtask, timer, and
/// quiescence checkpoint inside the shared [`Machine`]. Triggering it aborts
/// execution with [`NativeError::Cancelled`].
///
/// Returns [`NativeError::ProgramMismatch`] before constructing the engine when
/// `entries` was not compiled from this program's exact canonical encoding.
pub fn run_linked_program_with_cancel<H: Host>(
    program: &Program<Verified>,
    entries: &dyn NativeEntryTable,
    host: &mut H,
    limits: &Limits,
    cancel: bamts_cancel::CancellationToken,
) -> Result<ExecutionOutcome, NativeError> {
    if cancel.is_cancelled() {
        return Err(NativeError::Cancelled);
    }
    let program_bytes = program.encode();
    if program_bytes != entries.program_bytes() {
        return Err(NativeError::ProgramMismatch);
    }
    let mut engine = NativeEngine::build(
        program,
        entries,
        host,
        limits.clone(),
        Backend::Linked,
        cancel,
    );
    engine.run_linked()
}

/// Runs a linked program under a live [`WarmupPolicy`], returning both the
/// ordinary execution outcome and a per-unit [`TieredRunReport`].
///
/// Same `ProgramMismatch` / cancel checks as
/// [`run_linked_program_with_cancel`]. Existing linked callers are unchanged:
/// only this entry constructs the engine with a tiering table.
pub fn run_linked_program_tiered<H: Host>(
    program: &Program<Verified>,
    entries: &dyn NativeEntryTable,
    host: &mut H,
    limits: &Limits,
    policy: WarmupPolicy,
    cancel: bamts_cancel::CancellationToken,
) -> Result<(Result<ExecutionOutcome, NativeError>, TieredRunReport), NativeError> {
    if cancel.is_cancelled() {
        return Err(NativeError::Cancelled);
    }
    let program_bytes = program.encode();
    if program_bytes != entries.program_bytes() {
        return Err(NativeError::ProgramMismatch);
    }
    let table = match TieringTable::from_program(program, policy) {
        Ok(table) => table,
        Err(_) => {
            // Policy errors are caller bugs; NativeError's variant set is
            // closed (corpus matching), so surface them as an invalid value.
            return Err(NativeError::Runtime(RuntimeError {
                kind: RuntimeErrorKind::InvalidValue {
                    value: Value::UNDEFINED,
                },
                function: FunctionId::new(0),
                pc: Pc::new(0),
                source: crate::RuntimeSource {
                    function_name: None,
                    instruction: Instruction::Halt,
                },
            }));
        }
    };
    let mut engine = NativeEngine::build_with_tiering(
        program,
        entries,
        host,
        limits.clone(),
        Backend::Linked,
        cancel,
        Some(table),
    );
    let outcome = engine.run_linked();
    if matches!(outcome, Err(NativeError::Cancelled)) {
        engine.cancel_tiering();
    }
    let report = engine
        .tiering
        .as_ref()
        .expect("tiered entry installs a table")
        .borrow()
        .report();
    Ok((outcome, report))
}

#[cfg(test)]
mod exit_code_tests;
#[cfg(test)]
mod tests;
#[cfg(test)]
mod timeout_ref_tests;
