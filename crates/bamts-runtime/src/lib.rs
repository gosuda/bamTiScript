//! Deterministic register interpreter for verified production BamTS bytecode.
//!
//! Persisted constants never carry runtime identity. This interpreter therefore
//! owns a slot heap for strings, bigints, objects, arrays, closures, private
//! names, regular expressions, and iterators, and exposes only
//! `bamts_native::Value` words at host boundaries. Bytecode heap slots use
//! segment 1; other segments remain host-owned.
//!
//! The 36-op dynamic-computation ISA is executed locally: register-keyed
//! property access (with data properties, accessor descriptors, and private-name
//! identity), prototype chains, closures with explicit capture environments,
//! arguments arrays, `this`/`arguments`/`new.target`, globals, arrays with
//! spread, object spread, iterators (sync/async/keys) with the two-write
//! `IteratorNext`, and generator/async `Suspend`-resume. The [`Host`] trait owns
//! only *external* module and builtin operations (foreign calls/constructs,
//! foreign property access, `import`, `export`, and the suspension driver);
//! internal objects, arrays, functions, closures, prototypes, and private names
//! never leave the interpreter.

#![forbid(unsafe_code)]

use std::borrow::Cow;
use std::cmp::Ordering;
use std::collections::BTreeMap;
use std::collections::BTreeSet;
use std::collections::HashMap;
use std::collections::VecDeque;
use std::error::Error;
use std::fmt;
use std::num::NonZeroU32;
use std::sync::Arc;

use crate::vm::explicit_resource::DisposalStackState;
use crate::vm::generator_async::GeneratorCompletion;
use bamts_bytecode::{
    AccessorKind, BinaryOp, BindingId, BindingKind, Constant, ConstantId, DisposeHint, EcmaString,
    EcmaStringBuilder, EdgeId, EdgeTarget, Function, FunctionId, Instruction, IntrinsicErrorKind,
    IteratorCloseMode, IteratorKind, Module, ModuleId, Pc, Program, ProgramModule, Register,
    ResolvedExport, UnaryOp, Verified, format_number,
};
pub use bamts_cancel::CancellationToken;
use bamts_native::{Decoded, SlotId, Value};
use heap::Heap;
use intrinsics::builtins::typedarray::{self, ElementKind, LengthSlot};

mod external_modules;
mod gc;
mod heap;
mod host_objects;
pub mod intl;
mod intrinsics;
mod native;
#[cfg(test)]
mod proxy_reflect_integration;
mod shape;
mod temporal;
mod vm;
pub(crate) use intrinsics::builtins;
pub(crate) use shape::{FunctionSites, SHAPED_CAPACITY, ShapeId, ShapeTable, Which};

pub use native::{
    NativeEngine, NativeError, TieredRunReport, UnitTieringSummary, WarmupPolicy,
    run_linked_program, run_linked_program_tiered, run_linked_program_with_cancel,
};

/// Callback results a builtin keeps rooted, for the locals it still holds.
const RECENT_CALLBACK_RESULTS: usize = 32;
const RUNTIME_HEAP_SEGMENT: u16 = 1;

/// The observable result of a terminated execution.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ExecutionOutcome {
    /// Reserved for output produced by host builtins.
    pub stdout: Vec<u8>,
    /// `0` for normal bytecode termination.
    pub exit_code: i32,
}

/// A terminated execution and the entry activation's observable state.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Execution {
    pub outcome: ExecutionOutcome,
    /// The explicit entry return value, or `undefined` for `Halt`.
    pub value: Value,
    /// Backward-compatible name for the final returned value.
    pub link: Value,
    pub entry_registers: Vec<Value>,
}

/// Deterministic execution and allocation ceilings.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Limits {
    pub fuel: u64,
    /// The ceiling of the host on activations. Past it the run ends.
    pub max_call_depth: usize,
    /// The activations of the guest stack. A call past it throws `RangeError`, which
    /// the program can catch, as V8 does when its stack is full.
    pub max_stack_depth: usize,
    /// The native stack that the guest stack can use, from the position where the
    /// machine was built. A call past it throws the same `RangeError`. Build and run
    /// the machine on one thread when this is less than `usize::MAX`.
    pub max_stack_bytes: usize,
    pub max_total_registers: usize,
    /// Ceiling on the length of a single call's arguments array.
    pub max_argument_count: u32,
    pub max_heap_slots: usize,
    pub max_heap_bytes: usize,
    /// Ceiling on engine-owned module binding cells.
    pub max_module_cells: usize,
    /// Ceiling on host-compiled scripts retained by one machine.
    pub max_dynamic_modules: usize,
    /// Ceiling on queued microtasks.
    pub max_microtasks: usize,
    /// Ceiling on live timers armed at once.
    pub max_timers: usize,
    /// This agent's `[[CanBlock]]`: whether `Atomics.wait` may suspend it.
    pub agent_can_suspend: bool,
    /// Test hook: every allocation requests a collection, which runs at the next
    /// safe point. Defaults to false.
    pub collect_every_allocation: bool,
}

impl Default for Limits {
    fn default() -> Self {
        Self {
            fuel: 1_000_000,
            max_call_depth: 64,
            max_stack_depth: usize::MAX,
            max_stack_bytes: usize::MAX,
            max_total_registers: 1 << 20,
            max_argument_count: 1 << 16,
            max_heap_slots: 1 << 20,
            max_heap_bytes: 64 << 20,
            max_module_cells: 1 << 20,
            max_dynamic_modules: 1 << 10,
            max_microtasks: 1 << 20,
            max_timers: 1 << 20,
            agent_can_suspend: true,
            collect_every_allocation: false,
        }
    }
}

impl Limits {
    /// The native stack of the thread that runs a compiled program. The system
    /// reserves it as address space and commits only the pages that the program uses.
    pub const PROGRAM_STACK: usize = 256 << 20;

    /// The ceilings of a compiled program. The defaults hold a test, an embedded script
    /// or an API request to a small budget. A compiled program runs until it ends, and
    /// its heap stops near the default of Node.
    /// 10,000 calls use less than half of it, and a call through a builtin callback,
    /// which takes more, stops at [`Self::max_stack_bytes`]. The host ceiling stays
    /// far past the guest stack, and the registers hold 10,000 large frames.
    #[must_use]
    pub fn program() -> Self {
        Self {
            fuel: u64::MAX,
            max_call_depth: 1 << 20,
            max_stack_depth: 10_000,
            max_stack_bytes: Self::PROGRAM_STACK - (16 << 20),
            max_total_registers: 1 << 24,
            max_heap_slots: 1 << 30,
            max_heap_bytes: 1 << 32,
            ..Self::default()
        }
    }
}

/// What a call throws when it passes the guest stack, in the words of V8.
pub(crate) const STACK_OVERFLOW: ThrowOrigin = ThrowOrigin::RangeError {
    operation: "Maximum call stack size exceeded",
};

/// How far past [`Limits::max_stack_bytes`] the native stack goes before the run
/// ends. It covers the frames between the check of a call and the next check of
/// the host ceiling.
const STACK_SLACK: usize = 1 << 20;

/// The address of a local in the frame of the caller. The stack grows down on
/// every supported target, so a deeper call has a smaller position.
fn stack_position() -> usize {
    let marker = 0_u8;
    std::ptr::from_ref(&marker).addr()
}

/// The exact source of one classic script. Source and resource name preserve
/// UTF-16 code units verbatim, including unpaired surrogates.
pub struct ScriptSource<'a> {
    pub source: &'a [u16],
    pub name: &'a [u16],
}

/// Why a host compiler refused a classic script.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ScriptCompileError {
    IllFormedSource {
        unit_offset: usize,
    },
    Syntax {
        message: String,
        line: u32,
        column: u32,
    },
    Unsupported {
        message: String,
        line: u32,
        column: u32,
    },
    Capacity {
        message: String,
    },
    Internal {
        message: String,
    },
}

/// A host capability for compiling a classic script without observing machine state.
pub trait CompileProvider {
    fn compile_script(
        &mut self,
        source: ScriptSource<'_>,
    ) -> Result<Arc<Program<Verified>>, ScriptCompileError>;
}

/// External capabilities available to the JavaScript runtime.
///
/// Runtime values never cross this boundary. The engine owns all JavaScript
/// objects and value semantics; hosts provide byte sinks and process services.
pub trait Host {
    fn write_stdout(&mut self, _bytes: &[u8]) {}

    fn write_stderr(&mut self, _bytes: &[u8]) {}

    fn exit_code(&self) -> Option<i32> {
        None
    }

    fn set_exit_code(&mut self, _exit_code: i32) {}

    fn clear_exit_code(&mut self) {}

    fn argv(&self) -> &[String] {
        &[]
    }

    fn env(&self, _name: &str) -> Option<&str> {
        None
    }

    fn env_keys(&self) -> Vec<String> {
        Vec::new()
    }

    fn set_env(&mut self, _name: &str, _value: &str) {}

    fn delete_env(&mut self, _name: &str) -> bool {
        false
    }

    /// Supplies the URL exposed by this module's stable `import.meta` object.
    /// The runtime calls this at most once per instantiated module.
    fn import_meta_url(&mut self, module_name: &EcmaString) -> EcmaString {
        module_name.clone()
    }

    fn now_ms(&mut self) -> u64 {
        0
    }

    fn monotonic_ns(&mut self) -> u64 {
        0
    }

    fn random(&mut self) -> f64 {
        0.0
    }

    fn hash(&mut self, _algorithm: &str, _data: &[u8]) -> Option<Vec<u8>> {
        None
    }

    /// This host's script compiler, or `None` when it provides none.
    ///
    /// Presence MUST remain stable for the lifetime of one machine because it
    /// determines whether `node:vm` is installed during construction. When
    /// present, `runInNewContext` provides a fresh `globalThis` per call but
    /// still shares this machine's intrinsic objects and prototype graph; guest
    /// code can mutate shared objects such as `Object.prototype`.
    fn script_compiler(&mut self) -> Option<&mut (dyn CompileProvider + 'static)> {
        None
    }

    /// This host's timer scheduler, or `None` when it provides none.
    ///
    /// Presence MUST remain stable for the lifetime of one machine because it
    /// determines whether `setTimeout`/`clearTimeout` and
    /// `setInterval`/`clearInterval` are installed during construction.
    fn timers(&mut self) -> Option<&mut (dyn TimerProvider + 'static)> {
        None
    }
}

/// A single expired timer reported by a [`TimerProvider`].
///
/// `id` echoes the machine-owned JavaScript identifier passed to
/// [`TimerProvider::schedule`]; `deadline_ms` is the provider's monotonic
/// absolute-millisecond deadline used as the promotion watermark.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct TimerWakeup {
    pub id: u64,
    pub deadline_ms: u64,
}

/// An owned failure message produced by a [`TimerProvider`].
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TimerError {
    message: String,
}

impl TimerError {
    #[must_use]
    pub fn new(message: impl Into<String>) -> Self {
        Self {
            message: message.into(),
        }
    }

    #[must_use]
    pub fn message(&self) -> &str {
        &self.message
    }
}

impl fmt::Display for TimerError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(&self.message)
    }
}

impl Error for TimerError {}

/// A host capability that schedules real time without observing machine state.
///
/// The provider owns only opaque `u64` identifiers and monotonic millisecond
/// deadlines; it never stores a JavaScript `Value`. The machine owns visible
/// ordering and every callback identity.
pub trait TimerProvider {
    /// Arms a timer for `id` after at least `delay_ms` milliseconds, returning
    /// the provider-monotonic absolute-millisecond deadline.
    fn schedule(&mut self, id: u64, delay_ms: u32) -> Result<u64, TimerError>;

    /// Cancels the armed timer for `id`, returning whether one was removed.
    fn cancel(&mut self, id: u64) -> Result<bool, TimerError>;

    /// Drains every currently expired timer into `output` without blocking.
    fn poll_expired(&mut self, output: &mut Vec<TimerWakeup>) -> Result<(), TimerError>;

    /// Blocks until the next timer expires, returns `None` when none pend, or
    /// returns `None` early if `cancel` is triggered.
    fn wait_expired(
        &mut self,
        cancel: &CancellationToken,
    ) -> Result<Option<TimerWakeup>, TimerError>;

    /// Reports whether the provider has any armed timer.
    fn has_pending(&self) -> bool;
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ThrowOrigin {
    Bytecode,
    TypeError { operation: &'static str },
    RangeError { operation: &'static str },
    ReferenceError { operation: &'static str },
    UriError { operation: &'static str },
}

/// Source metadata attached to every machine failure.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RuntimeSource {
    pub function_name: Option<EcmaString>,
    pub instruction: Instruction,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RuntimeError {
    pub kind: RuntimeErrorKind,
    pub function: FunctionId,
    pub pc: Pc,
    pub source: RuntimeSource,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum RuntimeErrorKind {
    UncaughtThrow {
        value: Value,
        origin: ThrowOrigin,
        /// Resolved constructor name for guest-thrown values
        /// ([`ThrowOrigin::Bytecode`]). Populated by
        /// [`Machine::enrich_uncaught_throw`] before the error crosses the
        /// public runtime boundary, so downstream oracles can classify the
        /// thrown error without access to the machine heap. `None` for
        /// engine-originated throws whose [`ThrowOrigin`] variant already
        /// names the constructor, or when the value is not an object with a
        /// resolvable constructor.
        constructor_name: Option<EcmaString>,
        /// The thrown object's own `message` data property, read at the same
        /// boundary, so a failure can say more than which constructor threw.
        message: Option<EcmaString>,
    },
    FuelExhausted {
        limit: u64,
    },
    CallDepthExceeded {
        limit: usize,
    },
    RegisterLimitExceeded {
        limit: usize,
    },
    ArgumentLimitExceeded {
        limit: u32,
        requested: u32,
    },
    HeapSlotLimitExceeded {
        limit: usize,
    },
    HeapByteLimitExceeded {
        limit: usize,
    },
    ModuleCellLimitExceeded {
        limit: usize,
    },
    DynamicModuleLimitExceeded {
        limit: usize,
    },
    MicrotaskQueueLimitExceeded {
        limit: usize,
    },
    MicrotaskDrainReentry,
    TimerProviderFailure {
        message: String,
    },
    TimerCapacityExceeded {
        limit: usize,
    },
    TimerCheckpointReentry,
    InvalidDynamicScript {
        reason: &'static str,
    },
    TemporalDeadZone {
        module: ModuleId,
        binding: BindingId,
    },
    ExternalModuleUnavailable {
        module: ModuleId,
        edge: EdgeId,
    },
    DynamicImportEdgeMissing {
        module: ModuleId,
        specifier: ConstantId,
    },
    InvalidVerifiedProgram {
        module: ModuleId,
        instruction: Instruction,
    },
    InvalidValue {
        value: Value,
    },
    InvalidRuntimeHeapReference {
        slot: u32,
    },
    ModuleEvaluationStalled {
        module: ModuleId,
    },
    /// The regexp backtracking step budget was exhausted by a pathologically
    /// complex pattern. Surfaced as a runtime error (not a silent non-match)
    /// so callers can distinguish an aborted match from a genuine non-match.
    RegexpStepBudgetExceeded {
        limit: usize,
    },
    /// A caller-supplied cancellation token was triggered at a checkpoint.
    Cancelled,
}

impl fmt::Display for RuntimeError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            formatter,
            "runtime error in function {} at pc {}",
            self.function.get(),
            self.pc.get()
        )?;
        if let Some(name) = &self.source.function_name {
            write!(formatter, " ({})", name.to_utf8_lossy())?;
        }
        write!(formatter, ": ")?;
        match &self.kind {
            RuntimeErrorKind::UncaughtThrow {
                value,
                origin,
                constructor_name,
                ..
            } => match constructor_name {
                Some(name) => write!(
                    formatter,
                    "uncaught {origin:?} throw (value {:#018x}, constructor {})",
                    value.to_bits(),
                    name.to_utf8_lossy()
                ),
                None => write!(
                    formatter,
                    "uncaught {origin:?} throw (value {:#018x})",
                    value.to_bits()
                ),
            },
            RuntimeErrorKind::FuelExhausted { limit } => {
                write!(formatter, "fuel exhausted after {limit} instructions")
            }
            RuntimeErrorKind::CallDepthExceeded { limit } => {
                write!(formatter, "call depth limit {limit} exceeded")
            }
            RuntimeErrorKind::RegisterLimitExceeded { limit } => {
                write!(formatter, "live register limit {limit} exceeded")
            }
            RuntimeErrorKind::ArgumentLimitExceeded { limit, requested } => write!(
                formatter,
                "argument count {requested} exceeds runtime limit {limit}"
            ),
            RuntimeErrorKind::HeapSlotLimitExceeded { limit } => {
                write!(formatter, "heap slot limit {limit} exceeded")
            }
            RuntimeErrorKind::HeapByteLimitExceeded { limit } => {
                write!(formatter, "heap byte limit {limit} exceeded")
            }
            RuntimeErrorKind::ModuleCellLimitExceeded { limit } => {
                write!(formatter, "module cell limit {limit} exceeded")
            }
            RuntimeErrorKind::DynamicModuleLimitExceeded { limit } => {
                write!(formatter, "dynamic module limit {limit} exceeded")
            }
            RuntimeErrorKind::MicrotaskQueueLimitExceeded { limit } => {
                write!(formatter, "microtask queue limit {limit} exceeded")
            }
            RuntimeErrorKind::MicrotaskDrainReentry => {
                write!(formatter, "microtask drain is already active")
            }
            RuntimeErrorKind::TimerProviderFailure { message } => {
                write!(formatter, "timer provider failure: {message}")
            }
            RuntimeErrorKind::TimerCapacityExceeded { limit } => {
                write!(formatter, "timer capacity {limit} exceeded")
            }
            RuntimeErrorKind::TimerCheckpointReentry => {
                write!(formatter, "timer checkpoint is already active")
            }
            RuntimeErrorKind::InvalidDynamicScript { reason } => {
                write!(formatter, "invalid dynamic script: {reason}")
            }
            RuntimeErrorKind::TemporalDeadZone { module, binding } => write!(
                formatter,
                "module {} binding {} read before initialization",
                module.get(),
                binding.get()
            ),
            RuntimeErrorKind::ExternalModuleUnavailable { module, edge } => write!(
                formatter,
                "external module at module {} edge {} is unavailable",
                module.get(),
                edge.get()
            ),
            RuntimeErrorKind::DynamicImportEdgeMissing { module, specifier } => write!(
                formatter,
                "verified module {} has no dynamic edge for constant {}",
                module.get(),
                specifier.get()
            ),
            RuntimeErrorKind::InvalidVerifiedProgram {
                module,
                instruction,
            } => write!(
                formatter,
                "verified module {} contains impossible instruction {instruction:?}",
                module.get()
            ),
            RuntimeErrorKind::InvalidValue { value } => {
                write!(
                    formatter,
                    "malformed or foreign value {:#018x}",
                    value.to_bits()
                )
            }
            RuntimeErrorKind::InvalidRuntimeHeapReference { slot } => {
                write!(formatter, "runtime heap slot {slot} does not exist")
            }
            RuntimeErrorKind::ModuleEvaluationStalled { module } => write!(
                formatter,
                "module {} evaluation cannot complete: no pending microtask or live timer",
                module.get()
            ),
            RuntimeErrorKind::RegexpStepBudgetExceeded { limit } => {
                write!(formatter, "regular expression step budget {limit} exceeded")
            }
            RuntimeErrorKind::Cancelled => formatter.write_str("operation cancelled"),
        }
    }
}

impl Error for RuntimeError {}

/// Converts constants that need no runtime identity to ABI values. Strings and
/// bigints are materialized by `LoadConst` in the machine's slot heap.
#[must_use]
pub fn constant_value(constant: &Constant) -> Option<Value> {
    match constant {
        Constant::Number(bits) => Some(Value::number(bits.to_f64())),
        Constant::Int32(value) => Some(Value::int32(*value as u32)),
        Constant::String(_) | Constant::BigInt(_) => None,
        Constant::Boolean(value) => Some(Value::boolean(*value)),
        Constant::Null => Some(Value::NULL),
        Constant::Undefined => Some(Value::UNDEFINED),
    }
}

/// Interned property name. Each distinct string exists once per machine.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
struct Atom(NonZeroU32);
impl Atom {
    fn index(self) -> usize {
        (self.0.get() - 1) as usize
    }
}
/// Maps distinct property names to atoms. Atoms are never freed during a `Machine` lifetime.
#[derive(Clone, Debug, Default)]
struct AtomTable {
    map: HashMap<EcmaString, Atom>,
    strings: Vec<EcmaString>,
    utf8: Vec<Option<String>>,
    ascii: Vec<bool>,
    array_index: Vec<Option<u32>>,
}
impl AtomTable {
    fn intern(&mut self, text: EcmaString) -> Atom {
        if let Some(&atom) = self.map.get(&text) {
            return atom;
        }
        let next = u32::try_from(self.strings.len()).expect("atom count fits u32");
        let id = NonZeroU32::new(next + 1).expect("atom count fits u32");
        let atom = Atom(id);
        let is_ascii = text.as_units().iter().all(|&unit| unit < 0x80);
        let utf8 = text.to_utf8_strict().ok();
        let index = array_index(&text);
        self.map.insert(text.clone(), atom);
        self.strings.push(text);
        self.utf8.push(utf8);
        self.ascii.push(is_ascii);
        self.array_index.push(index);
        atom
    }
    fn intern_str(&mut self, text: &str) -> Atom {
        self.intern(EcmaString::encode(text))
    }
    fn find(&self, text: &str) -> Option<Atom> {
        self.map.get(&EcmaString::encode(text)).copied()
    }
    fn find_text(&self, text: &EcmaString) -> Option<Atom> {
        self.map.get(text).copied()
    }
    fn resolve(&self, atom: Atom) -> &EcmaString {
        &self.strings[atom.index()]
    }
    fn utf8(&self, atom: Atom) -> Option<&str> {
        self.utf8[atom.index()].as_deref()
    }
    fn is_ascii(&self, atom: Atom) -> bool {
        self.ascii[atom.index()]
    }
    fn array_index(&self, atom: Atom) -> Option<u32> {
        self.array_index[atom.index()]
    }
    fn eq_ascii(&self, atom: Atom, ascii: &str) -> bool {
        match self.utf8(atom) {
            Some(text) => text == ascii,
            None => false,
        }
    }
    fn charge_bytes(&self, atom: Atom) -> usize {
        self.strings[atom.index()]
            .len_units()
            .saturating_mul(2)
            .saturating_add(8)
    }
}
fn preintern_constant_name(atoms: &mut AtomTable, constants: &[Constant], id: ConstantId) {
    if let Some(Constant::String(text)) = constants.get(id.get() as usize) {
        atoms.intern(text.clone());
    }
}
#[derive(Clone, Copy)]
enum StaticDef {
    StringConst(ConstantId),
    Forward(Register),
}
fn static_key_register(instruction: &Instruction) -> Option<Register> {
    match *instruction {
        Instruction::GetProperty { key, .. }
        | Instruction::SetProperty { key, .. }
        | Instruction::DeleteProperty { key, .. }
        | Instruction::DefineAccessor { key, .. }
        | Instruction::DefineDataProperty { key, .. }
        | Instruction::LoadOwnDescriptorSlot { key, .. }
        | Instruction::DefineOwnDescriptorSlot { key, .. }
        | Instruction::WithHasBinding { key, .. }
        | Instruction::GetSuper { key, .. }
        | Instruction::SetSuper { key, .. } => Some(key),
        _ => None,
    }
}
fn preintern_static_keys(atoms: &mut AtomTable, constants: &[Constant], function: &Function) {
    let code = function.code();
    if code.is_empty() {
        return;
    }
    let registers = function.register_count() as usize;
    if registers == 0 {
        return;
    }
    if code
        .iter()
        .all(|instruction| static_key_register(instruction).is_none())
    {
        return;
    }
    let entry = function
        .capture_count()
        .saturating_add(function.parameter_count()) as usize;
    let mut analysis = StaticKeyAnalysis {
        rows: vec![StaticKeyRow::default(); registers],
        path: Vec::new(),
    };
    analysis.count_writes(entry, code);
    for instruction in code {
        analysis.record_def(instruction, constants);
    }
    for instruction in code {
        let Some(start) = static_key_register(instruction) else {
            continue;
        };
        let Some(id) = analysis.resolve(start) else {
            continue;
        };
        preintern_constant_name(atoms, constants, id);
    }
}
#[derive(Clone, Copy, Default)]
struct StaticKeyRow {
    writes: u8,
    def: Option<StaticDef>,
    resolved: Option<Option<ConstantId>>,
    in_path: bool,
}
struct StaticKeyAnalysis {
    rows: Vec<StaticKeyRow>,
    path: Vec<usize>,
}
impl StaticKeyAnalysis {
    fn count_writes(&mut self, entry: usize, code: &[Instruction]) {
        let entry = entry.min(self.rows.len());
        for row in &mut self.rows[..entry] {
            row.writes = 1;
        }
        for instruction in code {
            instruction.visit_writes(|register| {
                let index = register.get() as usize;
                if let Some(row) = self.rows.get_mut(index)
                    && row.writes < 2
                {
                    row.writes += 1;
                }
            });
        }
    }
    fn record_def(&mut self, instruction: &Instruction, constants: &[Constant]) {
        let (dst, def) = match *instruction {
            Instruction::LoadConst { dst, constant } => {
                if !matches!(
                    constants.get(constant.get() as usize),
                    Some(Constant::String(_))
                ) {
                    return;
                }
                (dst, StaticDef::StringConst(constant))
            }
            Instruction::Move { dst, src } => (dst, StaticDef::Forward(src)),
            Instruction::Unary {
                dst,
                op: UnaryOp::ToPropertyKey,
                operand,
            } => (dst, StaticDef::Forward(operand)),
            _ => return,
        };
        let index = dst.get() as usize;
        if let Some(row) = self.rows.get_mut(index)
            && row.writes == 1
        {
            row.def = Some(def);
        }
    }
    fn resolve(&mut self, start: Register) -> Option<ConstantId> {
        self.path.clear();
        let mut current = start;
        let result = loop {
            let index = current.get() as usize;
            let Some(row) = self.rows.get_mut(index) else {
                break None;
            };
            if row.writes != 1 || row.in_path {
                break None;
            }
            if let Some(cached) = row.resolved {
                break cached;
            }
            match row.def {
                None => {
                    row.resolved = Some(None);
                    break None;
                }
                Some(StaticDef::StringConst(id)) => {
                    row.resolved = Some(Some(id));
                    break Some(id);
                }
                Some(StaticDef::Forward(next)) => {
                    row.in_path = true;
                    self.path.push(index);
                    current = next;
                }
            }
        };
        for path in self.path.drain(..) {
            self.rows[path].resolved = Some(result);
            self.rows[path].in_path = false;
        }
        result
    }
}
fn preintern_module_code(atoms: &mut AtomTable, code: &Module<Verified>) {
    let constants = code.constants();
    for function in code.functions() {
        for instruction in function.code() {
            match instruction {
                Instruction::LoadGlobal { name, .. } | Instruction::TypeOfGlobal { name, .. } => {
                    preintern_constant_name(atoms, constants, *name);
                }
                Instruction::RequireGlobalBinding { name } => {
                    preintern_constant_name(atoms, constants, *name);
                }
                Instruction::StoreGlobal { name, .. } => {
                    preintern_constant_name(atoms, constants, *name);
                }
                _ => {}
            }
        }
    }
    for function in code.functions() {
        preintern_static_keys(atoms, constants, function);
    }
}
fn preintern_program_names(atoms: &mut AtomTable, program: &Program<Verified>) {
    for module in program.modules() {
        for export in module.exports() {
            preintern_constant_name(atoms, module.code.constants(), export.name);
        }
        preintern_module_code(atoms, &module.code);
    }
}
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
enum PropertyKey {
    Named(Atom),
    Symbol(u32),
    Private(u32),
}
impl PropertyKey {
    fn as_string<'a>(&self, atoms: &'a AtomTable) -> Option<&'a EcmaString> {
        match self {
            PropertyKey::Named(atom) => Some(atoms.resolve(*atom)),
            PropertyKey::Symbol(_) | PropertyKey::Private(_) => None,
        }
    }
    fn charge_bytes(&self, atoms: &AtomTable) -> usize {
        match self {
            PropertyKey::Named(atom) => atoms.charge_bytes(*atom),
            PropertyKey::Symbol(_) | PropertyKey::Private(_) => 16,
        }
    }
}
#[derive(Clone, Debug, PartialEq)]
enum Property {
    Data {
        value: Value,
        writable: bool,
        enumerable: bool,
        configurable: bool,
    },
    Accessor {
        getter: Option<Value>,
        setter: Option<Value>,
        enumerable: bool,
        configurable: bool,
    },
}
impl Property {
    fn enumerable(&self) -> bool {
        match self {
            Self::Data { enumerable, .. } | Self::Accessor { enumerable, .. } => *enumerable,
        }
    }
    fn configurable(&self) -> bool {
        match self {
            Self::Data { configurable, .. } | Self::Accessor { configurable, .. } => *configurable,
        }
    }
    fn charge_bytes(&self) -> usize {
        match self {
            Self::Data { .. } => 0,
            Self::Accessor { .. } => std::mem::size_of::<Value>(),
        }
    }
}
#[derive(Clone, Debug)]
enum PropertyMap {
    Shaped {
        shape: ShapeId,
        slots: Vec<Property>,
    },
    Dictionary {
        entries: Vec<Option<(PropertyKey, Property)>>,
        index: HashMap<PropertyKey, u32>,
    },
}
impl Default for PropertyMap {
    fn default() -> Self {
        PropertyMap::Shaped {
            shape: ShapeId::ROOT,
            slots: Vec::new(),
        }
    }
}
impl PropertyMap {
    fn get(&self, shapes: &ShapeTable, key: &PropertyKey) -> Option<&Property> {
        match self {
            PropertyMap::Shaped { shape, slots } => {
                let slot = shapes.slot_of(*shape, key)?;
                slots.get(slot as usize)
            }
            PropertyMap::Dictionary { entries, index } => {
                let position = *index.get(key)?;
                entries[position as usize]
                    .as_ref()
                    .map(|(_, property)| property)
            }
        }
    }
    fn get_mut(&mut self, shapes: &ShapeTable, key: &PropertyKey) -> Option<&mut Property> {
        match self {
            PropertyMap::Shaped { shape, slots } => {
                let slot = shapes.slot_of(*shape, key)?;
                slots.get_mut(slot as usize)
            }
            PropertyMap::Dictionary { entries, index } => {
                let position = *index.get(key)?;
                entries[position as usize]
                    .as_mut()
                    .map(|(_, property)| property)
            }
        }
    }
    fn contains_key(&self, shapes: &ShapeTable, key: &PropertyKey) -> bool {
        self.get(shapes, key).is_some()
    }
    fn get_ascii(&self, shapes: &ShapeTable, atoms: &AtomTable, ascii: &str) -> Option<&Property> {
        debug_assert!(ascii.is_ascii());
        let atom = atoms.find(ascii)?;
        self.get(shapes, &PropertyKey::Named(atom))
    }
    fn insert(
        &mut self,
        shapes: &mut ShapeTable,
        key: PropertyKey,
        property: Property,
    ) -> Option<Property> {
        match self {
            PropertyMap::Shaped { shape, slots } => {
                if let Some(slot) = shapes.slot_of(*shape, &key) {
                    return Some(std::mem::replace(&mut slots[slot as usize], property));
                }
                if slots.len() >= SHAPED_CAPACITY {
                    let taken = std::mem::take(slots);
                    let mut dictionary = Self::to_dictionary(shapes, *shape, taken);
                    dictionary.insert(shapes, key, property);
                    *self = dictionary;
                    return None;
                }
                let next = shapes.transition(*shape, &key);
                slots.push(property);
                debug_assert_eq!(slots.len(), shapes.slot_count(next) as usize);
                *shape = next;
                None
            }
            PropertyMap::Dictionary { entries, index } => {
                if let Some(&position) = index.get(&key) {
                    let (_, current) = entries[position as usize]
                        .as_mut()
                        .expect("dictionary index names a live entry");
                    return Some(std::mem::replace(current, property));
                }
                Self::compact_dictionary(entries, index);
                let position = u32::try_from(entries.len()).expect("property count fits u32");
                entries.push(Some((key.clone(), property)));
                index.insert(key, position);
                None
            }
        }
    }
    fn remove(&mut self, shapes: &ShapeTable, key: &PropertyKey) -> Option<Property> {
        match self {
            PropertyMap::Shaped { shape, slots } => {
                shapes.slot_of(*shape, key)?;
                let taken = std::mem::take(slots);
                let mut dictionary = Self::to_dictionary(shapes, *shape, taken);
                let removed = dictionary.remove(shapes, key);
                *self = dictionary;
                removed
            }
            PropertyMap::Dictionary { entries, index } => {
                let position = index.remove(key)?;
                entries[position as usize]
                    .take()
                    .map(|(_, property)| property)
            }
        }
    }
    fn iter<'a>(&'a self, shapes: &'a ShapeTable) -> PropertyMapIter<'a> {
        match self {
            PropertyMap::Shaped { shape, slots } => {
                let keys = shapes.ordered_keys(*shape);
                debug_assert_eq!(keys.len(), slots.len());
                PropertyMapIter::Shaped {
                    keys: keys.into_iter(),
                    slots: slots.iter(),
                }
            }
            PropertyMap::Dictionary { entries, .. } => PropertyMapIter::Dictionary {
                entries: entries.iter(),
            },
        }
    }
    fn for_each_unordered(
        &self,
        shapes: &ShapeTable,
        mut visit: impl FnMut(&PropertyKey, &Property),
    ) {
        match self {
            PropertyMap::Shaped { shape, slots } => {
                for (key, slot) in shapes.unordered_entries(*shape) {
                    visit(key, &slots[slot as usize]);
                }
            }
            PropertyMap::Dictionary { entries, .. } => {
                for (key, property) in entries.iter().flatten() {
                    visit(key, property);
                }
            }
        }
    }
    fn for_each_property_mut(&mut self, mut update: impl FnMut(&mut Property)) {
        match self {
            PropertyMap::Shaped { slots, .. } => {
                for property in slots.iter_mut() {
                    update(property);
                }
            }
            PropertyMap::Dictionary { entries, .. } => {
                for entry in entries.iter_mut().flatten() {
                    update(&mut entry.1);
                }
            }
        }
    }
    fn retain(
        &mut self,
        shapes: &ShapeTable,
        mut keep: impl FnMut(&PropertyKey, &Property) -> bool,
    ) {
        let dropped: Vec<PropertyKey> = self
            .iter(shapes)
            .filter(|&(key, property)| !keep(key, property))
            .map(|(key, _property)| key.clone())
            .collect();
        if dropped.is_empty() {
            return;
        }
        if let PropertyMap::Shaped { shape, slots } = self {
            let shape = *shape;
            let slots = std::mem::take(slots);
            *self = Self::to_dictionary(shapes, shape, slots);
        }
        for key in &dropped {
            self.remove(shapes, key);
        }
    }
    fn into_entries(self, shapes: &ShapeTable) -> Vec<(PropertyKey, Property)> {
        match self {
            PropertyMap::Shaped { shape, slots } => {
                let keys = shapes.ordered_keys(shape);
                debug_assert_eq!(keys.len(), slots.len());
                keys.into_iter().cloned().zip(slots).collect()
            }
            PropertyMap::Dictionary { entries, .. } => entries.into_iter().flatten().collect(),
        }
    }
    fn charge_bytes(&self, shapes: &ShapeTable, atoms: &AtomTable) -> usize {
        self.iter(shapes).fold(0, |bytes, (key, property)| {
            bytes
                .saturating_add(key.charge_bytes(atoms))
                .saturating_add(property.charge_bytes())
        })
    }
    fn to_dictionary(shapes: &ShapeTable, shape: ShapeId, slots: Vec<Property>) -> PropertyMap {
        let keys = shapes.ordered_keys(shape);
        debug_assert_eq!(keys.len(), slots.len());
        let mut entries = Vec::with_capacity(slots.len());
        let mut index = HashMap::new();
        for (offset, (key, property)) in keys.into_iter().cloned().zip(slots).enumerate() {
            let position = u32::try_from(offset).expect("property count fits u32");
            index.insert(key.clone(), position);
            entries.push(Some((key, property)));
        }
        PropertyMap::Dictionary { entries, index }
    }
    fn compact_dictionary(
        entries: &mut Vec<Option<(PropertyKey, Property)>>,
        index: &mut HashMap<PropertyKey, u32>,
    ) {
        let live = index.len();
        if entries.len().saturating_sub(live) <= live {
            return;
        }
        let mut compacted: Vec<Option<(PropertyKey, Property)>> = Vec::with_capacity(live + 1);
        index.clear();
        for slot in entries.drain(..).flatten() {
            let position = u32::try_from(compacted.len()).expect("property count fits u32");
            index.insert(slot.0.clone(), position);
            compacted.push(Some(slot));
        }
        *entries = compacted;
    }
}
enum PropertyMapIter<'a> {
    Shaped {
        keys: std::vec::IntoIter<&'a PropertyKey>,
        slots: std::slice::Iter<'a, Property>,
    },
    Dictionary {
        entries: std::slice::Iter<'a, Option<(PropertyKey, Property)>>,
    },
}
impl<'a> Iterator for PropertyMapIter<'a> {
    type Item = (&'a PropertyKey, &'a Property);
    fn next(&mut self) -> Option<Self::Item> {
        match self {
            PropertyMapIter::Shaped { keys, slots } => Some((keys.next()?, slots.next()?)),
            PropertyMapIter::Dictionary { entries } => {
                if let Some((key, property)) = entries.by_ref().flatten().next() {
                    return Some((key, property));
                }
                None
            }
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum IterationKind {
    Key(intrinsics::IteratorFamily),
    Value(intrinsics::IteratorFamily),
    Entry(intrinsics::IteratorFamily),
    /// A `%StringIteratorPrototype%` instance; `source` is its code points.
    StringCodePoint,
    /// A `%RegExpStringIteratorPrototype%` instance; `source` is its hidden state.
    RegExpString,
    /// An `Iterator` helper; `source` is its hidden state.
    IteratorHelper(intrinsics::builtins::iterator_helpers::Operation),
    /// A `%WrapForValidIteratorPrototype%` instance; `source` is its record.
    WrapForValid,
}

#[derive(Clone, Copy, Debug)]
struct CollectionEntry {
    order: u64,
    key: Value,
    value: Value,
    live: bool,
}

impl CollectionEntry {
    const BYTES: usize = std::mem::size_of::<Self>();
}

#[derive(Clone, Debug, Default)]
struct CollectionIndex {
    buckets: std::collections::HashMap<u64, Vec<usize>>,
}

impl CollectionIndex {
    const ENTRY_BYTES: usize = std::mem::size_of::<usize>();

    fn insert(&mut self, hash: u64, index: usize) {
        self.buckets.entry(hash).or_default().push(index);
    }

    fn clear(&mut self) {
        self.buckets.clear();
    }
}

/// Finds the live entry whose key equals `key`. The bucket is copied out
/// before any key is flattened, so the heap borrow never overlaps a write.
pub(crate) fn collection_lookup<H: Host>(
    machine: &mut Machine<'_, H>,
    slot: usize,
    key: Value,
) -> Option<usize> {
    let hash = collection_key_hash(machine, key);
    let candidates = {
        let HeapEntry::Collection { index, .. } = &machine.heap[slot] else {
            return None;
        };
        index.buckets.get(&hash).cloned()?
    };
    for candidate in candidates {
        let (live, entry_key) = {
            let HeapEntry::Collection { entries, .. } = &machine.heap[slot] else {
                return None;
            };
            let entry = entries.get(candidate)?;
            (entry.live, entry.key)
        };
        if live && machine.same_value_zero(entry_key, key) {
            return Some(candidate);
        }
    }
    return None;
}

fn collection_key_hash<H: Host>(machine: &mut Machine<'_, H>, key: Value) -> u64 {
    use std::hash::{Hash, Hasher};

    let mut hasher = std::collections::hash_map::DefaultHasher::new();
    match key.decode() {
        Some(Decoded::Number(number)) => {
            0_u8.hash(&mut hasher);
            let normalized = if number.is_nan() {
                Value::CANON_NAN
            } else if number == 0.0 {
                0
            } else {
                number.to_bits()
            };
            normalized.hash(&mut hasher);
        }
        Some(Decoded::Int32(raw)) => {
            0_u8.hash(&mut hasher);
            f64::from(raw as i32).to_bits().hash(&mut hasher);
        }
        Some(Decoded::HeapRef(_)) => {
            if let Some(text) = machine.string_value(key) {
                1_u8.hash(&mut hasher);
                text.hash(&mut hasher);
            } else if let Ok(Some(index)) = machine.runtime_slot(key) {
                if let HeapEntry::BigInt(text) = &machine.heap[index] {
                    2_u8.hash(&mut hasher);
                    text.hash(&mut hasher);
                } else {
                    3_u8.hash(&mut hasher);
                    key.to_bits().hash(&mut hasher);
                }
            } else {
                3_u8.hash(&mut hasher);
                key.to_bits().hash(&mut hasher);
            }
        }
        _ => {
            4_u8.hash(&mut hasher);
            key.to_bits().hash(&mut hasher);
        }
    }
    hasher.finish()
}

#[derive(Clone, Copy, Debug)]
pub(crate) enum IteratorNextPrepared {
    Ready {
        done: bool,
        value: Value,
    },
    Call {
        callee: Value,
        this_value: Value,
    },
    /// Calls the sync `next` method of an async-from-sync wrapper; the raw
    /// result must flow through the adapter continuation (ECMA-262 27.1.5)
    /// before it may be awaited.
    AsyncFromSyncCall {
        callee: Value,
        this_value: Value,
    },
}

#[derive(Clone, Debug)]
enum IteratorState {
    Keys(ForInIteratorState),
    Protocol { iterator: Value, next: Value },
}

/// Shared lazy `for`/`in` traversal state (ECMA-262 14.7.5.15
/// EnumerateObjectProperties): one prototype level at a time instead of an
/// eagerly collected whole-chain key list. The state lives inside the heap's
/// iterator entry so garbage collection can trace `current` between
/// user-code re-entry points such as proxy traps.
#[derive(Clone, Debug)]
struct ForInIteratorState {
    /// Object whose own keys are being walked; `None` once traversal is
    /// complete (including nullish sources, which start complete).
    current: Option<Value>,
    /// Whether the current object's slot claim and key snapshot were taken.
    object_was_visited: bool,
    /// Remaining string own keys of the current level, in own-key order.
    remaining: VecDeque<EcmaString>,
    /// Names already decided by a nearer level; they shadow farther levels.
    visited_names: BTreeSet<EcmaString>,
    /// Object slots already visited; a repeat is a malformed prototype cycle.
    visited_objects: BTreeSet<usize>,
}

#[derive(Clone, Debug)]
pub(crate) struct GeneratorStart {
    pub(crate) target: RuntimeFunction,
    pub(crate) captures: Vec<Value>,
    pub(crate) this_value: Value,
    pub(crate) new_target: Value,
    pub(crate) args: Vec<Value>,
    pub(crate) context: Option<Value>,
}

#[derive(Clone, Debug)]
pub(crate) struct SuspendedActivation {
    pub(crate) target: RuntimeFunction,
    pub(crate) registers: Vec<Value>,
    pub(crate) this_value: Value,
    pub(crate) new_target: Value,
    pub(crate) args: Vec<Value>,
    pub(crate) arguments_object: Option<Value>,
    pub(crate) resume_token: u32,
    pub(crate) context: Option<Value>,
}

#[derive(Clone, Debug)]
pub(crate) enum GeneratorState {
    SuspendedStart(GeneratorStart),
    Executing,
    Suspended(SuspendedActivation),
    Completed,
}

#[derive(Clone, Debug)]
pub(crate) enum GeneratorResume {
    Yield {
        value: Value,
        activation: SuspendedActivation,
    },
    Return(Value),
    Throw {
        value: Value,
        origin: ThrowOrigin,
    },
}
/// One resume request on an async generator plus the Promise handed back to
/// the caller that the request settles.
#[derive(Clone, Debug)]
pub(crate) struct AsyncGeneratorRequest {
    pub(crate) completion: GeneratorCompletion,
    pub(crate) capability: Value,
}

/// Lifecycle of a `HeapEntry::AsyncGenerator`. `AwaitingOperand` parks on an
/// `Await` inside the body; `AwaitingYield` parks awaiting a yielded operand;
/// `AwaitingResumption` parks while awaiting a return-resumption operand.
/// While executing or awaiting, the body is owned by the front FIFO request.
#[derive(Clone, Debug)]
pub(crate) enum AsyncGeneratorState {
    SuspendedStart(GeneratorStart),
    SuspendedYield(SuspendedActivation),
    Executing,
    AwaitingOperand(SuspendedActivation),
    AwaitingYield(SuspendedActivation),
    AwaitingResumption(SuspendedActivation),
    /// The body is gone; the front request's return value is being awaited.
    AwaitingReturn,
    Completed,
}

/// One step of driving an async-generator activation: it hit an `Await`, it
/// reached a `yield`, it returned, or it threw an uncaught value. This is the
/// union of `AsyncStep` and `GeneratorResume` produced by one drive call.
#[derive(Clone, Debug)]
pub(crate) enum AsyncGeneratorStep {
    Await {
        awaited: Value,
        activation: SuspendedActivation,
    },
    Yield {
        value: Value,
        activation: SuspendedActivation,
    },
    Return(Value),
    Throw {
        value: Value,
        origin: ThrowOrigin,
    },
}

/// Collapses a drive helper's `EvalFailure` into the fatal channel of a
/// Promise reaction job: runtime failures keep their kind; a throw-class
/// failure here is an invariant violation, since settling paths only reject
/// or resolve Promises rather than run user code.
fn async_generator_kind(generator: Value, failure: EvalFailure) -> RuntimeErrorKind {
    match failure {
        EvalFailure::Runtime(kind) => kind,
        _ => RuntimeErrorKind::InvalidValue { value: generator },
    }
}

/// One step of driving a detached async-function activation: it awaited a
/// value (and must suspend), it returned, or it threw an uncaught value.
#[derive(Clone, Debug)]
enum AsyncStep {
    Suspend {
        awaited: Value,
        activation: SuspendedActivation,
    },
    Return {
        value: Value,
        execution: Option<Execution>,
    },
    Throw(RuntimeError),
}

impl AsyncStep {
    fn held_value(&self) -> Option<Value> {
        match self {
            Self::Suspend { awaited, .. } => Some(*awaited),
            Self::Return { value, .. } => Some(*value),
            Self::Throw(error) => match &error.kind {
                RuntimeErrorKind::UncaughtThrow { value, .. } => Some(*value),
                _ => None,
            },
        }
    }
}

#[derive(Clone, Debug)]
pub(crate) enum PromiseState {
    Pending {
        fulfill_reactions: Vec<PromiseReaction>,
        reject_reactions: Vec<PromiseReaction>,
    },
    Fulfilled {
        value: Value,
    },
    Rejected {
        reason: Value,
        origin: ThrowOrigin,
    },
}

#[derive(Clone, Copy, Debug)]
pub(crate) enum PromiseCompletion {
    Fulfilled,
    Rejected,
}

#[derive(Clone, Debug)]
pub(crate) enum PromiseReaction {
    Fulfilled {
        handler: Value,
        derived: Value,
        context: Option<Value>,
    },
    Rejected {
        handler: Value,
        derived: Value,
        context: Option<Value>,
    },
    /// Resumes a suspended async activation on fulfillment. Carries only the
    /// heap `AsyncActivation` record handle; the awaited value arrives as the
    /// reaction value.
    AsyncFulfill {
        activation: Value,
        context: Option<Value>,
    },
    /// Resumes a suspended async activation on rejection. Carries only the
    /// heap `AsyncActivation` record handle; the rejection reason arrives as
    /// the reaction value.
    AsyncReject {
        activation: Value,
        context: Option<Value>,
    },
    /// Resumes a parked async generator on fulfillment of its awaited value.
    /// Carries only the `HeapEntry::AsyncGenerator` handle; the parked
    /// activation lives in the generator's own state.
    AsyncGeneratorFulfill {
        generator: Value,
        context: Option<Value>,
    },
    /// Resumes a parked async generator on rejection of its awaited value.
    AsyncGeneratorReject {
        generator: Value,
        context: Option<Value>,
    },
    /// Counts one fulfilled static dependency of an async-pending module.
    /// The last fulfillment starts the parent entry inline inside the
    /// reaction job.
    ModuleDepFulfill {
        parent: ModuleId,
        context: Option<Value>,
    },
    /// Propagates one rejected static dependency into its async-pending
    /// parent: the parent entry never runs and the parent settles with the
    /// same uncaught throw.
    ModuleDepReject {
        parent: ModuleId,
        context: Option<Value>,
    },
    /// Rebuilds the iterator result of an async-from-sync step: the reaction
    /// value is the already-unwrapped `value`; `done` was read from the sync
    /// result before any await.
    AsyncFromSyncFulfill {
        derived: Value,
        done: bool,
        context: Option<Value>,
    },
    /// Closes the synchronous iterator, then rejects the derived
    /// async-from-sync step promise with the original PromiseResolve rejection.
    AsyncFromSyncReject {
        derived: Value,
        sync_iterator: Value,
        context: Option<Value>,
    },

    /// Continues one suspended `AsyncDisposableStack` drain after an awaited
    /// disposer settles. The reaction owns the complete continuation so it can
    /// be consumed exactly once by the microtask executor.
    AsyncDisposeStep {
        stack: Value,
        pending_error: Option<Value>,
        capability: Value,
        rejected: bool,
        context: Option<Value>,
    },
    /// Resolves an `import()` promise when a local module evaluation fulfills.
    DynamicImportFulfill {
        promise: Value,
        target: ModuleId,
        context: Option<Value>,
    },
    /// Propagates a local module evaluation rejection to an `import()` promise.
    DynamicImportReject {
        promise: Value,
        context: Option<Value>,
    },
}

impl PromiseReaction {
    fn context(&self) -> Option<Value> {
        match self {
            Self::Fulfilled { context, .. }
            | Self::Rejected { context, .. }
            | Self::AsyncFulfill { context, .. }
            | Self::AsyncReject { context, .. }
            | Self::AsyncGeneratorFulfill { context, .. }
            | Self::AsyncGeneratorReject { context, .. }
            | Self::ModuleDepFulfill { context, .. }
            | Self::ModuleDepReject { context, .. }
            | Self::AsyncFromSyncFulfill { context, .. }
            | Self::AsyncFromSyncReject { context, .. }
            | Self::AsyncDisposeStep { context, .. }
            | Self::DynamicImportFulfill { context, .. }
            | Self::DynamicImportReject { context, .. } => *context,
        }
    }
}

#[derive(Clone, Debug)]
pub(crate) enum MicrotaskJob {
    Reaction {
        reaction: PromiseReaction,
        value: Value,
        origin: ThrowOrigin,
    },
    Thenable {
        promise: Value,
        thenable: Value,
        then: Value,
        context: Option<Value>,
    },
    Callback {
        callback: Value,
        context: Option<Value>,
    },
    FinalizationCleanup {
        registry: Value,
        context: Option<Value>,
    },
}

#[derive(Clone, Debug)]
pub(crate) struct QueuedMicrotask {
    job: MicrotaskJob,
    retained_bytes: usize,
}

impl QueuedMicrotask {
    fn uncharged(job: MicrotaskJob) -> Self {
        Self {
            job,
            retained_bytes: 0,
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum MicrotaskExceptionPolicy {
    CollectAndContinue,
    StopAtFirst,
}

/// An exception reported by a microtask or timer callback.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CallbackException {
    /// The value thrown by the callback.
    pub value: Value,
    /// The operation that produced the throw.
    pub origin: ThrowOrigin,
}

/// The result of one explicit microtask checkpoint.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct MicrotaskDrain {
    /// The number of jobs removed from the queue and run.
    pub executed: usize,
    /// Callback exceptions, in FIFO execution order.
    pub uncaught: Vec<CallbackException>,
}

/// The result of one explicit timer checkpoint. At most one callback runs.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct TimerRun {
    /// The number of timer callbacks run: `0` or `1`.
    pub executed: usize,
    /// Callback exceptions from the run callback, if it threw.
    pub uncaught: Vec<CallbackException>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum TimerWait {
    Ready,
    Stale,
    Idle,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum CollectionKind {
    Map,
    Set,
    WeakMap,
    WeakSet,
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(crate) enum ArrayElementKind {
    Int32,
    Number,
    Any,
}

/// An array's element vector together with the kind that describes it.
pub(crate) struct ArrayVector<'a> {
    pub(crate) kind: &'a mut ArrayElementKind,
    pub(crate) elements: &'a mut Vec<Value>,
}

impl ArrayElementKind {
    fn of_value(value: Value) -> Self {
        match value.decode() {
            Some(Decoded::Int32(_)) => Self::Int32,
            Some(Decoded::Number(_)) => Self::Number,
            _ => Self::Any,
        }
    }

    pub(crate) fn including(self, value: Value) -> Self {
        self.max(Self::of_value(value))
    }

    pub(crate) fn for_elements(elements: &[Value]) -> Self {
        elements
            .iter()
            .fold(Self::Int32, |kind, value| kind.including(*value))
    }

    fn admits(self, value: Value) -> bool {
        self >= Self::of_value(value)
    }

    fn matches(self, elements: &[Value]) -> bool {
        elements.iter().all(|value| self.admits(*value))
    }
}

fn install_element_vector(heap: &mut Heap, array_slot: usize, elements: Vec<Value>) {
    let kind = ArrayElementKind::for_elements(&elements);
    let HeapEntry::Array {
        elements: current,
        kind: stored_kind,
        ..
    } = &mut heap[array_slot]
    else {
        unreachable!("element vector replacement requires an array slot");
    };
    *current = elements;
    *stored_kind = kind;
    debug_assert!(kind.matches(current));
}

/// A concatenation of this many UTF-16 units or more keeps its halves
/// instead of copying them.
const ROPE_MIN_UNITS: u32 = 32;
/// What a rope node itself costs: two halves and a length. Reading the units
/// later costs the flat text, which `flat_string` charges at that point.
const ROPE_NODE_BYTES: usize = 2 * std::mem::size_of::<Value>() + std::mem::size_of::<u32>();

#[derive(Clone, Debug)]
enum HeapEntry {
    Vacant,
    String(EcmaString),
    /// The two halves of a concatenation and its total length in UTF-16
    /// units. The halves are string or rope entries and are never written
    /// after creation; reading the units replaces this entry with `String`.
    Rope {
        left: Value,
        right: Value,
        len: u32,
    },
    BigInt(String),
    Object {
        properties: PropertyMap,
        prototype: Option<Value>,
        boxed_primitive: Option<Value>,
        extensible: bool,
    },
    Array {
        kind: ArrayElementKind,
        elements: Vec<Value>,
        properties: PropertyMap,
        prototype: Option<Value>,
        extensible: bool,
        length_writable: bool,
    },
    Function {
        module: ModuleId,
        function: FunctionId,
        captures: Vec<Value>,
        context: Option<Value>,
        properties: PropertyMap,
        prototype: Option<Value>,
        extensible: bool,
    },
    /// A `vm.Script` whose entry function retains its machine-owned dynamic module.
    Script {
        entry: Value,
        properties: PropertyMap,
        prototype: Option<Value>,
        extensible: bool,
    },
    ModuleNamespace {
        module: ModuleId,
    },
    ExternalModuleNamespace {
        specifier: EcmaString,
    },
    HashState {
        algorithm: String,
        data: Vec<u8>,
        digested: bool,
        update: Value,
        digest: Value,
    },
    Symbol {
        description: EcmaString,
    },
    PrivateName {
        description: EcmaString,
    },
    RegExp {
        pattern: EcmaString,
        flags: EcmaString,
        properties: PropertyMap,
        prototype: Option<Value>,
        extensible: bool,
    },
    Date {
        time: f64,
        properties: PropertyMap,
        prototype: Option<Value>,
        extensible: bool,
    },
    /// Instances of the `Temporal` classes. The boxed record holds no `Value`,
    /// so tracing needs only the properties and prototype.
    Temporal {
        value: Box<temporal::TemporalObject>,
        properties: PropertyMap,
        prototype: Option<Value>,
        extensible: bool,
    },
    /// Instances of the `Intl` classes. The boxed record holds no `Value`;
    /// `bound` is the one value an instance keeps: the getter-created `format`
    /// or `compare`, or the input string of a `Segments` object or its iterator.
    Intl {
        value: Box<intl::IntlObject>,
        bound: Option<Value>,
        properties: PropertyMap,
        prototype: Option<Value>,
        extensible: bool,
    },
    /// Entries retain insertion positions. Deletion tombstones an entry so
    /// live iterators keep a stable order cursor; the index retains only
    /// integer positions and therefore introduces no GC roots.
    Collection {
        kind: CollectionKind,
        entries: Vec<CollectionEntry>,
        index: CollectionIndex,
        size: usize,
        next_order: u64,
        properties: PropertyMap,
        prototype: Option<Value>,
        extensible: bool,
    },
    TypedArray {
        kind: ElementKind,
        buffer: Value,
        byte_offset: usize,
        byte_length: LengthSlot,
        array_length: LengthSlot,
        properties: PropertyMap,
        prototype: Option<Value>,
        extensible: bool,
    },
    DataView {
        buffer: Value,
        byte_offset: usize,
        byte_length: LengthSlot,
        properties: PropertyMap,
        prototype: Option<Value>,
        extensible: bool,
    },
    ArrayBuffer {
        data: intrinsics::builtins::arraybuffer::ArrayBufferData,
        properties: PropertyMap,
        prototype: Option<Value>,
        extensible: bool,
    },
    SharedArrayBuffer {
        data: std::sync::Arc<intrinsics::builtins::arraybuffer::SharedBlock>,
        properties: PropertyMap,
        prototype: Option<Value>,
        extensible: bool,
    },
    WeakRef {
        target: Option<Value>,
        properties: PropertyMap,
        prototype: Option<Value>,
        extensible: bool,
    },
    FinalizationRegistry {
        cleanup_callback: Value,
        cells: Vec<intrinsics::builtins::weakref_finalization::FinalizationCell>,
        pending_holdings: VecDeque<Value>,
        cleanup_scheduled: bool,
        properties: PropertyMap,
        prototype: Option<Value>,
        extensible: bool,
    },
    BuiltinIterator {
        source: Value,
        kind: IterationKind,
        position: Option<u64>,
        properties: PropertyMap,
        prototype: Option<Value>,
        extensible: bool,
    },
    Iterator {
        state: IteratorState,
    },
    Generator {
        state: GeneratorState,
        properties: PropertyMap,
        prototype: Option<Value>,
        extensible: bool,
    },
    /// An `async function*` object: a FIFO of `.next()` requests plus a state
    /// machine that lets exactly the front request drive the body at a time.
    AsyncGenerator {
        state: AsyncGeneratorState,
        queue: VecDeque<AsyncGeneratorRequest>,
        properties: PropertyMap,
        prototype: Option<Value>,
        extensible: bool,
    },
    AsyncFromSync {
        iterator: Value,
        next: Value,
        properties: PropertyMap,
        prototype: Option<Value>,
        extensible: bool,
    },
    /// A synchronous or asynchronous explicit-resource stack. The state,
    /// disposal hint, and ordinary object header have one heap owner.
    DisposableStack {
        state: DisposalStackState,
        hint: DisposeHint,
        properties: PropertyMap,
        prototype: Option<Value>,
        extensible: bool,
    },
    ProcessEnv {
        prototype: Option<Value>,
        extensible: bool,
    },
    Promise {
        state: PromiseState,
        properties: PropertyMap,
        prototype: Option<Value>,
        extensible: bool,
    },
    /// A Node-compatible `Timeout` handle carrying its monotonic timer id,
    /// its active cancellation generation, and ordinary object property/prototype fields.
    Timeout {
        id: u64,
        /// The active generation for this id. A stale handle with a different
        /// generation cannot cancel a re-used id after an interval re-arms.
        generation: u64,
        properties: PropertyMap,
        prototype: Option<Value>,
        extensible: bool,
    },
    PromiseResolver {
        promise: Value,
        used: bool,
    },
    PromiseAll {
        resolve: Value,
        reject: Value,
        values: Vec<Value>,
        remaining: usize,
        settled: bool,
    },
    PromiseAllElement {
        aggregate: Value,
        index: usize,
        called: bool,
    },
    /// One suspended async activation together with the implicit result Promise
    /// it settles. Module entries also retain their terminal execution so
    /// evaluation does not publish before top-level await completes.
    AsyncActivation {
        activation: Option<SuspendedActivation>,
        promise: Value,
        module: Option<ModuleId>,
        completion: Option<Result<Execution, RuntimeError>>,
    },
    NativeFunction {
        callable: NativeCallable,
        properties: PropertyMap,
        extensible: bool,
        /// Explicit prototype override; `None` falls back to
        /// `%Function.prototype%` at read time (see `prototype_index`).
        /// Construct via [`HeapEntry::native_function`] so the intent is
        /// stated explicitly at every call site.
        prototype: Option<Value>,
    },
    Proxy {
        record: builtins::proxy::ProxyRecord,
    },
    /// A `Proxy.revocable` revoker. It stays callable and expandable, so it
    /// carries the ordinary property/prototype header; revocation only takes
    /// the retained proxy edge (see `ProxyRevokerRecord::for_each_value`).
    ProxyRevoker {
        record: builtins::proxy::ProxyRevokerRecord,
        properties: PropertyMap,
        extensible: bool,
    },
}

#[derive(Clone, Debug)]
pub(crate) enum NativeCallable {
    Builtin(intrinsics::BuiltinId),
    Bound(Box<BoundCallable>),
}

#[derive(Clone, Debug)]
pub(crate) struct BoundCallable {
    pub(crate) target: Value,
    pub(crate) this_value: Value,
    pub(crate) arguments: Vec<Value>,
}

impl HeapEntry {
    fn initial_bytes(&self, shapes: &ShapeTable, atoms: &AtomTable) -> usize {
        match self {
            Self::Vacant => 0,
            Self::String(text)
            | Self::Symbol { description: text }
            | Self::PrivateName { description: text } => text.len_units().saturating_mul(2),
            Self::Rope { .. } => ROPE_NODE_BYTES,
            Self::BigInt(text) => text.len(),
            Self::RegExp { pattern, flags, .. } => pattern
                .len_units()
                .saturating_add(flags.len_units())
                .saturating_mul(2),
            Self::HashState {
                algorithm, data, ..
            } => algorithm.len() + data.len(),
            Self::Collection { size, .. } => size
                .saturating_mul(CollectionEntry::BYTES.saturating_add(CollectionIndex::ENTRY_BYTES))
                .saturating_add(1),
            Self::TypedArray { properties, .. } | Self::DataView { properties, .. } => {
                properties.charge_bytes(shapes, atoms).saturating_add(1)
            }
            Self::ArrayBuffer {
                data, properties, ..
            } => data
                .initial_bytes()
                .saturating_add(properties.charge_bytes(shapes, atoms))
                .saturating_add(1),
            Self::SharedArrayBuffer {
                data, properties, ..
            } => data
                .byte_length()
                .saturating_add(properties.charge_bytes(shapes, atoms))
                .saturating_add(1),
            Self::WeakRef { properties, .. } => {
                properties.charge_bytes(shapes, atoms).saturating_add(1)
            }
            Self::FinalizationRegistry {
                cells,
                pending_holdings,
                properties,
                ..
            } => cells
                .len()
                .saturating_mul(intrinsics::builtins::weakref_finalization::FinalizationCell::BYTES)
                .saturating_add(
                    pending_holdings
                        .len()
                        .saturating_mul(std::mem::size_of::<Value>()),
                )
                .saturating_add(properties.charge_bytes(shapes, atoms))
                .saturating_add(1),
            Self::NativeFunction {
                callable,
                properties,
                ..
            } => properties
                .charge_bytes(shapes, atoms)
                .saturating_add(match callable {
                    NativeCallable::Builtin(_) => 1,
                    NativeCallable::Bound(bound) => bound.arguments.len().saturating_add(1),
                }),
            Self::Proxy { .. } => 1,
            Self::ProxyRevoker { properties, .. } => {
                properties.charge_bytes(shapes, atoms).saturating_add(1)
            }
            Self::Generator { state, .. } => match state {
                GeneratorState::SuspendedStart(start) => start
                    .captures
                    .len()
                    .saturating_add(start.args.len())
                    .saturating_add(1),
                GeneratorState::Suspended(activation) => activation
                    .registers
                    .len()
                    .saturating_add(activation.args.len())
                    .saturating_add(1),
                GeneratorState::Executing | GeneratorState::Completed => 1,
            },
            Self::AsyncGenerator { state, queue, .. } => {
                let queued = queue
                    .len()
                    .saturating_mul(std::mem::size_of::<AsyncGeneratorRequest>());
                let state_bytes = match state {
                    AsyncGeneratorState::SuspendedStart(start) => start
                        .captures
                        .len()
                        .saturating_add(start.args.len())
                        .saturating_add(1),
                    AsyncGeneratorState::SuspendedYield(activation)
                    | AsyncGeneratorState::AwaitingOperand(activation)
                    | AsyncGeneratorState::AwaitingYield(activation)
                    | AsyncGeneratorState::AwaitingResumption(activation) => activation
                        .registers
                        .len()
                        .saturating_add(activation.args.len())
                        .saturating_add(1),
                    AsyncGeneratorState::Executing
                    | AsyncGeneratorState::AwaitingReturn
                    | AsyncGeneratorState::Completed => 1,
                };
                state_bytes.saturating_add(queued)
            }
            Self::AsyncFromSync { properties, .. } => properties.charge_bytes(shapes, atoms),
            Self::Object { properties, .. } | Self::Timeout { properties, .. } => {
                properties.charge_bytes(shapes, atoms).saturating_add(1)
            }
            Self::Array {
                elements,
                properties,
                ..
            } => elements
                .len()
                .saturating_mul(std::mem::size_of::<Value>())
                .saturating_add(properties.charge_bytes(shapes, atoms))
                .saturating_add(1),
            Self::Function { .. }
            | Self::Script { .. }
            | Self::ModuleNamespace { .. }
            | Self::ExternalModuleNamespace { .. }
            | Self::ProcessEnv { .. }
            | Self::Date { .. }
            | Self::Temporal { .. }
            | Self::Intl { .. }
            | Self::BuiltinIterator { .. }
            | Self::Iterator { .. }
            | Self::Promise { .. }
            | Self::DisposableStack { .. }
            | Self::PromiseResolver { .. }
            | Self::PromiseAll { .. }
            | Self::AsyncActivation { .. }
            | Self::PromiseAllElement { .. } => 1,
        }
    }

    /// Construct a `NativeFunction` with an explicit prototype override.
    ///
    /// Pass `None` to fall back to `%Function.prototype%` at read time
    /// (see [`Machine::prototype_index`]). Pass `Some(proto)` to inherit a
    /// specific prototype — `Function.prototype.bind` passes the target's
    /// prototype so the bound function inherits it. Routing every
    /// construction site through this function makes the `None`-means-
    /// fallback convention impossible to set by accident.
    pub(crate) fn native_function(
        callable: NativeCallable,
        properties: PropertyMap,
        prototype: Option<Value>,
    ) -> Self {
        Self::NativeFunction {
            callable,
            properties,
            extensible: true,
            prototype,
        }
    }
}

#[derive(Clone, Copy, Debug)]
struct ReturnTo {
    /// The caller register receiving the result, or `None` to discard it (an
    /// accessor setter invocation produces no observable value).
    destination: Option<usize>,
    call_pc: usize,
    constructed: Option<Value>,
}

struct CallRequest<'a> {
    callee: Value,
    this_value: Value,
    arguments: &'a [Value],
    destination: Option<u32>,
    call_pc: usize,
    constructed: Option<Value>,
    new_target: Value,
}

pub(crate) struct BoundCall {
    pub(crate) target: Value,
    pub(crate) this_value: Value,
    pub(crate) arguments: Vec<Value>,
    pub(crate) new_target: Value,
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct RuntimeFunction {
    pub(crate) module: ModuleId,
    pub(crate) function: FunctionId,
}

#[derive(Clone, Copy, Debug)]
struct ActivationRequest<'a> {
    target: RuntimeFunction,
    captures: &'a [Value],
    context: Option<Value>,
    this_value: Value,
    new_target: Value,
    arguments: &'a [Value],
    return_to: Option<ReturnTo>,
}

#[derive(Clone, Debug)]
struct Frame {
    module: ModuleId,
    function: usize,
    pc: usize,
    registers: Vec<Value>,
    return_to: Option<ReturnTo>,
    context: Option<Value>,
    outer_context: Option<Value>,
    this_value: Value,
    new_target: Value,
    args: Vec<Value>,
    arguments_object: Option<Value>,
}

impl Frame {
    fn new(metadata: &Function, request: ActivationRequest<'_>) -> Self {
        let mut registers = vec![Value::UNINITIALIZED; metadata.register_count() as usize];
        let capture_count = metadata.capture_count() as usize;
        for (index, slot) in registers.iter_mut().take(capture_count).enumerate() {
            *slot = request
                .captures
                .get(index)
                .copied()
                .unwrap_or(Value::UNDEFINED);
        }
        for (index, slot) in registers
            .iter_mut()
            .skip(capture_count)
            .take(metadata.parameter_count() as usize)
            .enumerate()
        {
            *slot = request
                .arguments
                .get(index)
                .copied()
                .unwrap_or(Value::UNDEFINED);
        }
        Self {
            module: request.target.module,
            function: request.target.function.get() as usize,
            pc: 0,
            registers,
            return_to: request.return_to,
            context: request.context,
            outer_context: None,
            this_value: request.this_value,
            new_target: request.new_target,
            args: request.arguments.to_vec(),
            arguments_object: None,
        }
    }
}

#[derive(Clone, Debug)]
pub(crate) enum EvalFailure {
    Throw(ThrowOrigin),
    ThrowValue(Value),
    Runtime(RuntimeErrorKind),
    ThrowValueOrigin { value: Value, origin: ThrowOrigin },
}

pub(crate) fn import_failure(error: &RuntimeError) -> EvalFailure {
    match &error.kind {
        RuntimeErrorKind::UncaughtThrow { value, origin, .. } => EvalFailure::ThrowValueOrigin {
            value: *value,
            origin: *origin,
        },
        kind => EvalFailure::Runtime(kind.clone()),
    }
}

/// Returns whether `specifier` uses a relative module-path prefix.
fn is_relative_module_specifier(specifier: &EcmaString) -> bool {
    let units = specifier.as_units();
    units.starts_with(&[u16::from(b'.'), u16::from(b'/')])
        || units.starts_with(&[u16::from(b'.'), u16::from(b'.'), u16::from(b'/')])
}

/// Totally normalizes a POSIX-like relative module-name path by collapsing empty,
/// `.`, and `..` components. Parent escapes past the first component are dropped
/// rather than rejected, so every input yields a name.
fn normalize_relative_module_name(name: &EcmaString) -> EcmaString {
    let slash = u16::from(b'/');
    let mut stack = Vec::new();
    for part in name.as_units().split(|&unit| unit == slash) {
        if part.is_empty() || part == [u16::from(b'.')] {
            continue;
        }
        if part == [u16::from(b'.'), u16::from(b'.')] {
            let _ = stack.pop();
            continue;
        }
        stack.push(part);
    }
    if stack.is_empty() {
        return EcmaString::default();
    }
    let mut units = Vec::with_capacity(name.len_units());
    for (index, part) in stack.into_iter().enumerate() {
        if index > 0 {
            units.push(slash);
        }
        units.extend_from_slice(part);
    }
    EcmaString::from_units(&units)
}

/// Resolves a relative specifier against the requester module's canonical directory.
fn resolve_relative_against_module_name(
    requester_name: &EcmaString,
    specifier: &EcmaString,
) -> EcmaString {
    let units = requester_name.as_units();
    let directory = match units.iter().rposition(|&unit| unit == u16::from(b'/')) {
        Some(index) => &units[..index],
        None => &[][..],
    };
    let mut joined = Vec::with_capacity(
        directory
            .len()
            .saturating_add(1)
            .saturating_add(specifier.len_units()),
    );
    if !directory.is_empty() {
        joined.extend_from_slice(directory);
        joined.push(u16::from(b'/'));
    }
    joined.extend_from_slice(specifier.as_units());
    normalize_relative_module_name(&EcmaString::from_units(&joined))
}

/// The outcome of resolving a property read.
#[derive(Clone, Debug)]
enum GetOutcome {
    /// A ready ABI value.
    Value(Value),
    /// Text that must be interned as a fresh heap string.
    Text(EcmaString),
    /// An accessor getter to invoke with the receiver as `this`.
    Getter(Value),
}

/// The outcome of resolving a property write.
#[derive(Clone, Debug)]
enum SetOutcome {
    Done,
    /// An accessor setter to invoke with the receiver as `this` and the value as
    /// its sole argument.
    Setter(Value),
}

/// Own-property lookup result during a prototype-chain walk.
#[derive(Clone, Debug)]
enum Found {
    Value(Value),
    Text(EcmaString),
    Getter(Value),
    Failure(RuntimeErrorKind),
    /// An accessor property with no getter resolves to `undefined`.
    NoGetter,
}

/// A classified callee, shared by the interpreter and the native engine so both
/// route calls through one decision. The native engine reimplements the frame
/// push but consumes this classifier verbatim.
#[derive(Clone, Debug)]
enum CalleeKind {
    Runtime {
        target: RuntimeFunction,
        captures: Vec<Value>,
        context: Option<Value>,
    },
    Builtin {
        id: intrinsics::BuiltinId,
    },
    Bound,
    Proxy,
    ProxyRevoker,
    NotCallable,
}

#[derive(Clone, Debug)]
struct TimerRecord {
    callback: Value,
    arguments: Vec<Value>,
    handle: Value,
    context: Option<Value>,
    deadline_ms: u64,
    sequence: u64,
    generation: u64,
    /// Whether this live timer currently keeps the automatic event loop alive.
    refed: bool,
    /// `Some(delay)` marks a repeating `setInterval` timer that re-arms with
    /// `delay` milliseconds after each fire; `None` is a one-shot `setTimeout`.
    interval_delay: Option<u32>,
}

/// The production bytecode interpreter.
pub struct Machine<'a, H: Host> {
    program: Option<&'a Program<Verified>>,
    module: &'a Module<Verified>,
    host: &'a mut H,
    limits: Limits,
    gc: gc::GcState,
    native_roots: Vec<Vec<Value>>,
    /// Recently compiled patterns. `exec` runs once per match of a global search,
    /// so recompiling on every call would make it cost a parse per match.
    /// Objects being joined, innermost last. A cycle passes through native code
    /// on every level, so no activation limit would stop it.
    array_join_stack: Vec<Value>,
    regexp_cache: Vec<(
        EcmaString,
        EcmaString,
        std::rc::Rc<intrinsics::builtins::regexp_v::CompiledV>,
    )>,
    /// Values kept strongly reachable for the current ECMAScript job by
    /// WeakRef construction/deref. Cleared exactly once at the outer job seam.
    kept_alive: Vec<Value>,
    /// What running builtins hold in Rust locals: everything they allocated or
    /// got back from user code. Calling user code can reach a collection, so
    /// these stay rooted until the builtin returns.
    builtin_temporaries: Vec<Value>,
    /// The latest results of `call_callback`, for loops that use each result
    /// once: `reduce` holds one at a time, and keeping them all would hold every
    /// intermediate.
    callback_results: Vec<Value>,
    /// Where the running builtin's results start in `callback_results`.
    results_floor: usize,
    /// A builtin is running, and not user code it called.
    in_builtin: bool,
    /// Microtask jobs that have left the queue and are still running.
    running_jobs: Vec<MicrotaskJob>,
    frames: Vec<Frame>,
    heap: Heap,
    slot_bytes: Vec<usize>,
    /// Freed bootstrap bytes that runtime mutations can reuse before they
    /// consume the runtime heap budget.
    intrinsic_slot_credits: Vec<usize>,
    machine_bytes: usize,
    intrinsic_slots: usize,
    vacant_count: usize,
    heap_bytes: usize,
    live_registers: usize,
    native_depth: usize,
    /// The native stack position where the machine was built, from which
    /// [`Limits::max_stack_bytes`] is measured.
    stack_base: usize,
    fuel: u64,
    global_object: Value,
    vm_context_marker: Value,
    /// The contextified global used only while executing `node:vm` code.
    ///
    /// `runInNewContext` creates a fresh `globalThis` for each call (or adopts
    /// the supplied context object) but the new context still shares this
    /// machine's intrinsic objects and prototype graph with the outer
    /// environment. `Object`, `Array`, `Object.prototype`, and similar builtins
    /// are identical across contexts, so guest code can mutate shared objects
    /// such as `Object.prototype`. This is not a separate realm and is not a
    /// security boundary.
    context_global: Option<Value>,
    last_completion: Option<Value>,
    /// Frame depths owned by native-to-runtime callback evaluations. A throw
    /// crossing this boundary returns to the native caller so the enclosing
    /// bytecode instruction resolves it at its own program counter.
    callback_boundaries: Vec<usize>,
    generator_boundaries: Vec<usize>,
    pending_generator_resume: Option<GeneratorResume>,
    async_boundaries: Vec<usize>,
    pending_async_suspend: Option<(Value, SuspendedActivation)>,
    pub(crate) exiting: bool,
    pub(crate) exit_code: Option<i32>,
    pub(crate) next_tick_queue: VecDeque<(Value, Vec<Value>, Option<Value>)>,
    microtasks: VecDeque<QueuedMicrotask>,
    /// Every pending `Atomics.waitAsync`, by the id in its `Waiter::Async`.
    async_waiters: BTreeMap<u64, intrinsics::builtins::atomics::AsyncWaiter>,
    next_async_waiter: u64,
    finalization_cleanup_queue: VecDeque<Value>,
    microtask_drain_active: bool,
    next_timer_id: Option<u64>,
    next_timer_sequence: Option<u64>,
    next_timer_generation: Option<u64>,
    timers: BTreeMap<u64, TimerRecord>,
    ready_timers: BTreeSet<(u64, u64)>,
    timer_watermark: Option<u64>,
    timer_checkpoint_active: bool,
    intrinsics: intrinsics::Intrinsics<H>,
    current_builtin_id: Option<intrinsics::BuiltinId>,
    current_new_target: Value,
    /// Cached heap index of the well-known `Symbol.hasInstance` symbol, used
    /// by `instance_of` to consult a user-defined `@@hasInstance` handler.
    /// Resolved lazily on the first `instanceof` so the hot common path pays
    /// only the single property lookup the spec requires.
    has_instance_symbol: Option<u32>,
    registry: ModuleRegistry,
    /// First machine-wide module ID reserved for host-compiled script modules.
    dynamic_base: usize,
    /// The last global a read found no binding for, which names it in a report.
    missing_global: Option<EcmaString>,
    /// Host-compiled programs retained for the machine lifetime so their
    /// closures remain executable after the originating Script object dies.
    dynamic: Vec<DynamicModule>,
    /// Intrinsic array (permanent GC root) retaining one frozen template
    /// object per tagged-template bytecode site. Element offsets are tracked in
    /// `template_sites`, so no cached Value lives only in Rust machine state.
    template_objects: Value,
    /// (module, function, pc) -> element offset into `template_objects`.
    template_sites: BTreeMap<(u32, u32, u32), usize>,
    /// Cooperative cancellation signal checked at fuel, microtask, timer, and
    /// quiescence checkpoints. A fresh token (never cancelled) preserves the
    /// behavior of the existing fresh-token wrapper APIs.
    cancel: CancellationToken,
    atoms: AtomTable,
    shapes: ShapeTable,
    property_sites: BTreeMap<(ModuleId, FunctionId), FunctionSites>,
}

#[derive(Clone, Debug)]
struct DynamicModule {
    program: Arc<Program<Verified>>,
    bytes: usize,
}

#[derive(Clone, Debug, Default)]
struct ModuleRegistry {
    modules: Vec<ModuleInstance>,
    cells: Vec<Cell>,
    external: BTreeMap<EcmaString, ExternalModuleInstance>,
    /// Canonical program module-name → [`ModuleId`] for bundled-local dynamic
    /// resolution. Keys are owned [`EcmaString`] values from program constants,
    /// so this table is rebuilt per instantiation and is not a GC root set.
    local_modules: BTreeMap<EcmaString, ModuleId>,
}

#[derive(Clone, Debug)]
struct ExternalModuleInstance {
    namespace: Value,
    exports: BTreeMap<EcmaString, ExternalExport>,
    internals: BTreeMap<&'static str, Value>,
}

#[derive(Clone, Copy, Debug)]
struct ExternalExport {
    value: Value,
    cell: Option<CellId>,
}

#[derive(Clone, Debug)]
struct ModuleInstance {
    binding_cells: Vec<Option<CellId>>,
    constant_cells: Vec<Option<CellId>>,
    /// Whether a constant names an import. One cell can have two names: a module
    /// that imports its own export reads the cell that it writes.
    constant_is_import: Vec<bool>,
    namespace: Option<Value>,
    state: ModuleState,
    import_meta: Option<Value>,
}

#[derive(Clone, Debug)]
enum ModuleState {
    Unevaluated,
    /// On the current synchronous module-DFS stack; re-entering it is a
    /// static cycle back-edge and never waits.
    Evaluating,
    /// Awaiting asynchronous progress off-stack: one shared evaluation record
    /// and Promise exist for the module's lifetime, and `pending_deps` counts
    /// static dependencies whose attached reactions have not fired yet. The
    /// record and Promise are allocated lazily, only when the entry suspends
    /// or a static dependency is already pending.
    EvaluatingAsync {
        record: Value,
        promise: Value,
        pending_deps: usize,
    },
    Evaluated(Result<(), RuntimeError>),
}

#[derive(Clone, Debug)]
pub(crate) enum ModuleEvaluation {
    Cycle,
    Evaluated(Result<(), RuntimeError>),
    Ready(Vec<ModuleId>),
}

/// The outcome of starting one module entry function.
#[derive(Clone, Debug)]
enum ModuleStart {
    /// The entry settled synchronously (fully sync entry, or an async entry
    /// whose first turn already reached Return/Throw).
    Settled(Result<Execution, RuntimeError>),
    /// The entry suspended (or its static dependencies are still pending);
    /// completion arrives through the shared evaluation record.
    Pending(ModulePending),
    /// The module was already evaluated, or re-entered on the same DFS stack
    /// (a static cycle back-edge); nothing ran and nothing is owed.
    Cached,
}

/// One module's lazily created evaluation record and shared Promise. The
/// record drives the activation; the Promise is handed to every pure dynamic
/// import executed while the module is in flight, so concurrent importers
/// observe the identical Promise object.
#[derive(Clone, Copy, Debug)]
struct ModulePending {
    record: Value,
    promise: Value,
}

/// The outcome of a pure dynamic `import()` edge: the raw namespace for a
/// settled or same-stack cyclic target, the shared evaluation Promise for an
/// in-flight async target, or the target's stored failure to rethrow at this
/// import site.
enum DynamicImport {
    Ready(Value),
    Pending(Value),
    Failed(RuntimeError),
}

/// Runtime-only dynamic import resolution deliberately retains the external
/// specifier rather than an edge id, because expression imports need no edge.
enum DynamicImportTarget {
    Local(ModuleId),
    External(EcmaString),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum ImportTarget {
    Local(ModuleId),
    External(EdgeId),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct CellId(usize);

#[derive(Clone, Copy, Debug)]
struct Cell {
    value: Value,
}

pub fn run<H: Host>(
    program: &Program<Verified>,
    host: &mut H,
    limits: &Limits,
) -> Result<ExecutionOutcome, RuntimeError> {
    Machine::new(program, host, limits.clone())
        .run()
        .map(|execution| execution.outcome)
}

#[cfg(test)]
mod inline_tests;
mod machine_part01;
mod machine_part02;
mod machine_part03;
mod machine_part04;
mod machine_part05;
mod machine_part06;
mod machine_part07;
mod machine_part08;
mod machine_part09;
mod machine_part10;
mod machine_part11;
mod machine_part12;
mod machine_part13;
mod machine_part14;

fn ordered_property_keys(
    properties: &PropertyMap,
    shapes: &ShapeTable,
    atoms: &AtomTable,
) -> Vec<PropertyKey> {
    let mut indices = Vec::new();
    let mut strings = Vec::new();
    let mut symbols = Vec::new();
    for (key, _) in properties.iter(shapes) {
        match key {
            PropertyKey::Named(atom) => match atoms.array_index(*atom) {
                Some(index) => indices.push((index, key.clone())),
                None => strings.push(key.clone()),
            },
            PropertyKey::Symbol(_) => symbols.push(key.clone()),
            PropertyKey::Private(_) => {}
        }
    }
    indices.sort_unstable_by_key(|(index, _)| *index);
    indices
        .into_iter()
        .map(|(_, key)| key)
        .chain(strings)
        .chain(symbols)
        .collect()
}

fn property_lookup(
    properties: &PropertyMap,
    shapes: &ShapeTable,
    key: &PropertyKey,
) -> Option<Found> {
    match properties.get(shapes, key) {
        Some(Property::Data { value, .. }) => Some(Found::Value(*value)),
        Some(Property::Accessor { getter, .. }) => Some(match getter {
            Some(getter) => Found::Getter(*getter),
            None => Found::NoGetter,
        }),
        None => None,
    }
}

fn innermost_handler(function: &Function, pc: usize) -> Option<bamts_bytecode::ExceptionHandler> {
    function
        .handlers()
        .iter()
        .copied()
        .filter(|handler| handler.start.get() as usize <= pc && pc < handler.end.get() as usize)
        .max_by(|left, right| {
            left.start
                .get()
                .cmp(&right.start.get())
                .then_with(|| right.end.get().cmp(&left.end.get()))
        })
}

/// The catch-value guard shared by the interpreter and the native engine:
/// bytecode throws and already-materialized (non-`UNDEFINED`) engine values
/// keep their identity; only a still-lazy (`UNDEFINED`) non-bytecode origin is
/// materialized into a realm-intrinsic error object at the catch boundary.
pub(crate) fn catch_value_needs_materialization(value: Value, origin: ThrowOrigin) -> bool {
    !matches!(origin, ThrowOrigin::Bytecode) && value == Value::UNDEFINED
}

fn numeric_f64(value: Value) -> Option<f64> {
    match value.decode()? {
        Decoded::Number(number) => Some(number),
        Decoded::Int32(raw) => Some(f64::from(raw as i32)),
        _ => None,
    }
}

/// What an error object stores under the `[[ErrorData]]` brand key.
fn error_brand() -> Property {
    Property::Data {
        value: Value::TRUE,
        writable: false,
        enumerable: false,
        configurable: false,
    }
}

/// The compact encoding for a whole Number. `-0` stays a double: Int32 has no
/// negative zero, and `1 / -0` and `Object.is` can both tell the difference.
fn number_value(number: f64) -> Value {
    // An int32 has no negative zero, so that one integral value stays a double.
    if number.is_finite()
        && number.fract() == 0.0
        && number >= f64::from(i32::MIN)
        && number <= f64::from(i32::MAX)
        && !(number == 0.0 && number.is_sign_negative())
    {
        Value::int32(number as i32 as u32)
    } else {
        Value::number(number)
    }
}

/// `Number::exponentiate`, which differs from `powf` for a base of 1 or -1 and a
/// NaN or infinite exponent.
pub(crate) fn number_exponentiate(base: f64, exponent: f64) -> f64 {
    if exponent.is_nan() || (base.abs() == 1.0 && exponent.is_infinite()) {
        f64::NAN
    } else {
        base.powf(exponent)
    }
}

fn parse_number(text: &EcmaString) -> f64 {
    let Ok(text) = text.to_utf8_strict() else {
        return f64::NAN;
    };
    intrinsics::builtins::string_to_number(&text)
}

fn to_uint32(number: f64) -> u32 {
    if !number.is_finite() || number == 0.0 {
        0
    } else {
        number.trunc().rem_euclid(4_294_967_296.0) as u32
    }
}

fn to_int32(number: f64) -> i32 {
    to_uint32(number) as i32
}

fn array_index_ascii(key: &str) -> Option<u32> {
    if !key.is_ascii() || key.is_empty() || (key.len() > 1 && key.as_bytes()[0] == b'0') {
        return None;
    }
    let mut index = 0_u32;
    for byte in key.bytes() {
        if !byte.is_ascii_digit() {
            return None;
        }
        index = index.checked_mul(10)?.checked_add(u32::from(byte - b'0'))?;
    }
    (index != u32::MAX).then_some(index)
}

fn array_index(key: &EcmaString) -> Option<u32> {
    let units = key.as_units();
    if units.is_empty() || (units.len() > 1 && units[0] == u16::from(b'0')) {
        return None;
    }
    let mut index = 0_u32;
    for &unit in units {
        if !(u16::from(b'0')..=u16::from(b'9')).contains(&unit) {
            return None;
        }
        index = index
            .checked_mul(10)?
            .checked_add(u32::from(unit - u16::from(b'0')))?;
    }
    (index != u32::MAX).then_some(index)
}

fn string_has_index(text: &EcmaString, atoms: &AtomTable, key: &PropertyKey) -> bool {
    match key {
        PropertyKey::Named(atom) => atoms
            .array_index(*atom)
            .is_some_and(|offset| (offset as usize) < text.len_units()),
        _ => false,
    }
}
fn string_own_get(text: &EcmaString, atoms: &AtomTable, key: &PropertyKey) -> Option<Found> {
    let PropertyKey::Named(atom) = key else {
        return None;
    };
    let name = atoms.utf8(*atom)?;
    string_own_get_ascii(text, name)
}

fn string_own_get_ascii(text: &EcmaString, name: &str) -> Option<Found> {
    if name == "length" {
        return Some(Found::Value(number_value(text.len_units() as f64)));
    }
    let offset = array_index_ascii(name)?;
    let unit = text.unit_at(offset as usize)?;
    Some(Found::Text(EcmaString::from_units(&[unit])))
}

fn exact_array_length(value: Value) -> Option<usize> {
    let number = numeric_f64(value)?;
    if number.is_finite() && number >= 0.0 && number.fract() == 0.0 && number <= u32::MAX as f64 {
        Some(number as usize)
    } else {
        None
    }
}

/// Resizes to `length`, stopping above the highest non-configurable element, and
/// says whether the whole of `length` was reached.
pub(crate) fn apply_array_length(
    kind: &mut ArrayElementKind,
    elements: &mut Vec<Value>,
    properties: &mut PropertyMap,
    atoms: &AtomTable,
    length: usize,
    shapes: &ShapeTable,
) -> bool {
    let grew = length > elements.len();
    if length >= elements.len() {
        elements.resize(length, Value::HOLE);
        if grew {
            *kind = kind.including(Value::HOLE);
        }
        debug_assert!(kind.matches(elements));
        return true;
    }
    let blocked = properties
        .iter(shapes)
        .filter_map(|(key, property)| {
            (!property.configurable())
                .then(|| key.as_string(atoms).and_then(array_index))
                .flatten()
        })
        .map(|offset| offset as usize)
        .filter(|offset| *offset >= length)
        .max();
    let effective_length = blocked.map_or(length, |offset| offset + 1);
    properties.retain(shapes, |key, _| {
        key.as_string(atoms)
            .and_then(array_index)
            .is_none_or(|offset| (offset as usize) < effective_length)
    });
    elements.resize(effective_length, Value::HOLE);
    debug_assert!(kind.matches(elements));
    blocked.is_none()
}

pub(crate) fn array_set_length(
    vector: ArrayVector<'_>,
    properties: &mut PropertyMap,
    atoms: &AtomTable,
    length_writable: bool,
    value: Value,
    operation: &'static str,
    shapes: &ShapeTable,
) -> Result<(), EvalFailure> {
    let length = exact_array_length(value)
        .ok_or(EvalFailure::Throw(ThrowOrigin::RangeError { operation }))?;
    if !length_writable {
        return Err(EvalFailure::Throw(ThrowOrigin::TypeError { operation }));
    }
    if apply_array_length(
        vector.kind,
        vector.elements,
        properties,
        atoms,
        length,
        shapes,
    ) {
        Ok(())
    } else {
        Err(EvalFailure::Throw(ThrowOrigin::TypeError { operation }))
    }
}

fn bigint_binary_op(op: BinaryOp) -> intrinsics::builtins::bigint::BigIntBinaryOp {
    use intrinsics::builtins::bigint::BigIntBinaryOp;

    match op {
        BinaryOp::Subtract => BigIntBinaryOp::Subtract,
        BinaryOp::Multiply => BigIntBinaryOp::Multiply,
        BinaryOp::Divide => BigIntBinaryOp::Divide,
        BinaryOp::Remainder => BigIntBinaryOp::Remainder,
        BinaryOp::Exponent => BigIntBinaryOp::Exponentiate,
        BinaryOp::BitAnd => BigIntBinaryOp::BitAnd,
        BinaryOp::BitOr => BigIntBinaryOp::BitOr,
        BinaryOp::BitXor => BigIntBinaryOp::BitXor,
        BinaryOp::ShiftLeft => BigIntBinaryOp::LeftShift,
        BinaryOp::ShiftRight => BigIntBinaryOp::RightShift,
        BinaryOp::UnsignedShiftRight => BigIntBinaryOp::UnsignedRightShift,
        _ => unreachable!("numeric binary operator partition"),
    }
}

pub(crate) fn unary_from_selector(op: u32) -> Option<UnaryOp> {
    match op {
        0 => Some(UnaryOp::Void),
        1 => Some(UnaryOp::TypeOf),
        2 => Some(UnaryOp::Plus),
        3 => Some(UnaryOp::Negate),
        4 => Some(UnaryOp::BitwiseNot),
        5 => Some(UnaryOp::LogicalNot),
        6 => Some(UnaryOp::ToString),
        7 => Some(UnaryOp::ToPropertyKey),
        _ => None,
    }
}

pub(crate) fn binary_from_selector(op: u32) -> Option<BinaryOp> {
    match op {
        0 => Some(BinaryOp::Add),
        1 => Some(BinaryOp::Subtract),
        2 => Some(BinaryOp::Multiply),
        3 => Some(BinaryOp::Divide),
        4 => Some(BinaryOp::Remainder),
        5 => Some(BinaryOp::Exponent),
        6 => Some(BinaryOp::BitAnd),
        7 => Some(BinaryOp::BitOr),
        8 => Some(BinaryOp::BitXor),
        9 => Some(BinaryOp::ShiftLeft),
        10 => Some(BinaryOp::ShiftRight),
        11 => Some(BinaryOp::UnsignedShiftRight),
        12 => Some(BinaryOp::Equal),
        13 => Some(BinaryOp::NotEqual),
        14 => Some(BinaryOp::StrictEqual),
        15 => Some(BinaryOp::StrictNotEqual),
        16 => Some(BinaryOp::LessThan),
        17 => Some(BinaryOp::LessThanOrEqual),
        18 => Some(BinaryOp::GreaterThan),
        19 => Some(BinaryOp::GreaterThanOrEqual),
        20 => Some(BinaryOp::InstanceOf),
        21 => Some(BinaryOp::In),
        _ => None,
    }
}

pub(crate) fn iterator_kind_from_selector(kind: u32) -> Option<IteratorKind> {
    match kind {
        0 => Some(IteratorKind::Sync),
        1 => Some(IteratorKind::Async),
        2 => Some(IteratorKind::Keys),
        _ => None,
    }
}

pub(crate) fn accessor_from_selector(kind: u32) -> Option<AccessorKind> {
    match kind {
        0 => Some(AccessorKind::Getter),
        1 => Some(AccessorKind::Setter),
        2 => Some(AccessorKind::ClassGetter),
        3 => Some(AccessorKind::ClassSetter),
        _ => None,
    }
}

#[cfg(test)]
mod tests;
