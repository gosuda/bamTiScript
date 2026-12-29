use super::*;

// -- CFG analysis ------------------------------------------------------------

/// The set of pcs reachable from a fresh call (pc 0) plus every resumable
/// `Suspend`/`Await` point, following fallthrough, jumps, conditional targets,
/// suspension resumes, and the handler edge of any instruction that can route
/// a `Throw` completion into a covering handler.
pub(super) fn reachable_pcs(
    code: &[Instruction],
    handlers: &[ExceptionHandler],
) -> BTreeSet<usize> {
    let mut reachable = BTreeSet::new();
    let mut worklist = Vec::new();
    if !code.is_empty() {
        worklist.push(0usize);
    }
    while let Some(pc) = worklist.pop() {
        if !reachable.insert(pc) {
            continue;
        }
        let instruction = code[pc];
        normal_successors(instruction, pc, |target| worklist.push(target));
        if routes_to_handler(instruction)
            && let Some(handler) = innermost_handler(handlers, pc)
        {
            worklist.push(handler.handler.get() as usize);
        }
    }
    reachable
}

/// Whether an instruction can transfer control to a covering handler: the
/// explicit `Throw`, or any completion-helper opcode whose abnormal path may
/// return `Throw`. Keeping this exhaustive guarantees every handler block a
/// throwing opcode targets is marked reachable and thus emitted.
///
/// The `false` arm lists every opcode that provably cannot route a `Throw`:
/// pure control flow, `Move`, and the total helpers ([`Helper::TypeOfGlobal`],
/// [`Helper::LoadThis`], [`Helper::LoadArguments`], [`Helper::LoadNewTarget`],
/// [`Helper::CreatePrivateName`]). Using an exhaustive `match` — not
/// `matches!` — forces a compile error if a new opcode is left unclassified.
fn routes_to_handler(instruction: Instruction) -> bool {
    match instruction {
        Instruction::LoadConst { .. }
        | Instruction::Unary { .. }
        | Instruction::Binary { .. }
        | Instruction::CreateObject { .. }
        | Instruction::ToObject { .. }
        | Instruction::CreateArray { .. }
        | Instruction::CreateCell { .. }
        | Instruction::CreateClosure { .. }
        | Instruction::GetProperty { .. }
        | Instruction::SetProperty { .. }
        | Instruction::DefineDataProperty { .. }
        | Instruction::LoadOwnDescriptorSlot { .. }
        | Instruction::DefineOwnDescriptorSlot { .. }
        | Instruction::WithHasBinding { .. }
        | Instruction::DeleteProperty { .. }
        | Instruction::DefineAccessor { .. }
        | Instruction::Call { .. }
        | Instruction::Construct { .. }
        | Instruction::ConstructWithNewTarget { .. }
        | Instruction::LoadGlobal { .. }
        | Instruction::StoreGlobal { .. }
        | Instruction::ArrayPush { .. }
        | Instruction::ArrayExtend { .. }
        | Instruction::ObjectSpread { .. }
        | Instruction::SetPrototype { .. }
        | Instruction::CreateRegExp { .. }
        | Instruction::GetIterator { .. }
        | Instruction::IteratorNext { .. }
        | Instruction::IteratorStep { .. }
        | Instruction::IteratorResult { .. }
        | Instruction::IteratorClose { .. }
        | Instruction::RequireCloseResult { .. }
        | Instruction::LoadImportMeta { .. }
        | Instruction::DisposeCapture { .. }
        | Instruction::SuppressError { .. }
        | Instruction::Import { .. }
        | Instruction::ImportDynamic { .. }
        | Instruction::Export { .. }
        | Instruction::GetSuper { .. }
        | Instruction::SetSuper { .. }
        | Instruction::ImportAttributes { .. }
        | Instruction::ImportDynamicAttributes { .. }
        | Instruction::CopyDataProperties { .. }
        | Instruction::GetTemplateObject { .. }
        | Instruction::RequireGlobalBinding { .. }
        | Instruction::ThrowIntrinsicError { .. }
        | Instruction::Suspend { .. }
        | Instruction::Await { .. }
        | Instruction::Throw { .. } => true,
        Instruction::Move { .. }
        | Instruction::TypeOfGlobal { .. }
        | Instruction::LoadThis { .. }
        | Instruction::LoadArguments { .. }
        | Instruction::LoadNewTarget { .. }
        | Instruction::CreatePrivateName { .. }
        | Instruction::Jump { .. }
        | Instruction::JumpIfTrue { .. }
        | Instruction::JumpIfFalse { .. }
        | Instruction::Return { .. }
        | Instruction::Halt => false,
    }
}

/// Whether the opcode is emitted directly by the compiler/reference driver and
/// therefore requires an explicit pre-effect fuel charge. This exhaustive match
/// keeps the one-charge ledger synchronized with the bytecode algebra.
pub(super) fn is_inline_instruction(instruction: Instruction) -> bool {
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
        | Instruction::ToObject { .. }
        | Instruction::CreateArray { .. }
        | Instruction::CreateCell { .. }
        | Instruction::CreateClosure { .. }
        | Instruction::GetProperty { .. }
        | Instruction::SetProperty { .. }
        | Instruction::DefineDataProperty { .. }
        | Instruction::LoadOwnDescriptorSlot { .. }
        | Instruction::DefineOwnDescriptorSlot { .. }
        | Instruction::WithHasBinding { .. }
        | Instruction::DeleteProperty { .. }
        | Instruction::DefineAccessor { .. }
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
        | Instruction::ImportDynamic { .. }
        | Instruction::Export { .. }
        | Instruction::GetSuper { .. }
        | Instruction::SetSuper { .. }
        | Instruction::ImportAttributes { .. }
        | Instruction::ImportDynamicAttributes { .. }
        | Instruction::CopyDataProperties { .. }
        | Instruction::GetTemplateObject { .. }
        | Instruction::RequireGlobalBinding { .. }
        | Instruction::ThrowIntrinsicError { .. } => false,
    }
}

/// The resume-dispatch tokens the entry accepts: `0` (fresh call) plus `P + 1`
/// for each reachable `Suspend`/`Await` at bytecode pc `P`, sorted and
/// deduplicated. One pc holds one instruction, so tokens are unique across
/// both suspension opcodes by construction.
pub(super) fn resume_tokens(code: &[Instruction], reachable: &BTreeSet<usize>) -> Vec<u32> {
    let mut tokens = BTreeSet::new();
    if !code.is_empty() {
        tokens.insert(0u32);
    }
    for &pc in reachable {
        if let Instruction::Suspend { .. } | Instruction::Await { .. } = code[pc] {
            tokens.insert(pc as u32 + 1);
        }
    }
    tokens.into_iter().collect()
}

/// The innermost handler whose half-open `[start, end)` interval covers `pc`.
///
/// The verifier proves handlers are pairwise nested or disjoint, so "innermost"
/// is the covering handler with the greatest start (ties broken by smallest end,
/// then latest index) — a total, deterministic order.
pub(super) fn innermost_handler(
    handlers: &[ExceptionHandler],
    pc: usize,
) -> Option<ExceptionHandler> {
    let pc = pc as u32;
    let mut best: Option<(usize, ExceptionHandler)> = None;
    for (index, handler) in handlers.iter().copied().enumerate() {
        if handler.start.get() > pc || pc >= handler.end.get() {
            continue;
        }
        let is_better = match best {
            None => true,
            Some((best_index, current)) => {
                (handler.start.get(), current.end.get(), index)
                    > (current.start.get(), handler.end.get(), best_index)
            }
        };
        if is_better {
            best = Some((index, handler));
        }
    }
    best.map(|(_, handler)| handler)
}

/// Visits each normal-control successor pc (excluding handler edges).
fn normal_successors(instruction: Instruction, pc: usize, mut visit: impl FnMut(usize)) {
    match instruction {
        Instruction::Jump { target } => visit(target.get() as usize),
        Instruction::JumpIfTrue { target, .. } | Instruction::JumpIfFalse { target, .. } => {
            visit(target.get() as usize);
            visit(pc + 1);
        }
        // A suspension returns now; its `resume` pc is entered by a later
        // call through the resume prologue.
        Instruction::Suspend { resume, .. } | Instruction::Await { resume, .. } => {
            visit(resume.get() as usize);
        }
        Instruction::Return { .. } | Instruction::Throw { .. } | Instruction::Halt => {}
        Instruction::LoadConst { .. }
        | Instruction::Move { .. }
        | Instruction::Unary { .. }
        | Instruction::Binary { .. }
        | Instruction::CreateObject { .. }
        | Instruction::ToObject { .. }
        | Instruction::CreateArray { .. }
        | Instruction::CreateCell { .. }
        | Instruction::CreateClosure { .. }
        | Instruction::GetProperty { .. }
        | Instruction::SetProperty { .. }
        | Instruction::DefineDataProperty { .. }
        | Instruction::LoadOwnDescriptorSlot { .. }
        | Instruction::DefineOwnDescriptorSlot { .. }
        | Instruction::WithHasBinding { .. }
        | Instruction::DeleteProperty { .. }
        | Instruction::DefineAccessor { .. }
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
        | Instruction::SuppressError { .. }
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
        | Instruction::Import { .. }
        | Instruction::ImportDynamic { .. }
        | Instruction::Export { .. }
        | Instruction::GetSuper { .. }
        | Instruction::SetSuper { .. }
        | Instruction::ImportAttributes { .. }
        | Instruction::ImportDynamicAttributes { .. }
        | Instruction::CopyDataProperties { .. }
        | Instruction::GetTemplateObject { .. }
        | Instruction::RequireGlobalBinding { .. }
        | Instruction::ThrowIntrinsicError { .. } => visit(pc + 1),
    }
}
