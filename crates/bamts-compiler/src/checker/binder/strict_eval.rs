use std::cell::{Cell, RefCell};
use std::collections::{HashMap, HashSet};

use super::{
    Binder, ConstructEntry, ForOfMode, FunctionParameter, FunctionSignature, GlobalEnvironment,
    ImportedSymbolType, ImportedTypeMap, IndexSignature, IteratorProperty, ObjectType,
    PropertyType, STATEMENT_NOT_ALLOWED_IN_AMBIENT_CONTEXT,
    STATEMENT_NOT_ALLOWED_IN_AMBIENT_CONTEXT_MESSAGE, ScopeId, ScopeKind, SemanticModel, SymbolId,
    SymbolKind, TupleShape, Type, TypeDef, TypeId, TypeState, TypeTable,
    constructor_with_members_in, sibling_module_planes, source_is_module,
};
use crate::checker::diagnostic_messages::{Args, by_u32};
use crate::checker::{
    CheckCancelled, EVAL_OR_ARGUMENTS_IN_CLASS, EVAL_OR_ARGUMENTS_IN_MODULE,
    EVAL_OR_ARGUMENTS_IN_STRICT_MODE, ProgramCheckOptions,
};
use crate::diagnostic::{Diagnostic, DiagnosticCode};
use crate::source::{SourceId, TextRange};
use crate::syntax::{
    EntityName, FunctionType, NodeId, SourceFile, Ty, TypeMember, TypeMemberNode, TypeNode,
    TypeOperator, TypeReference,
};

#[derive(Default)]
struct DeepVarianceRefIndex {
    source_key: usize,
    synced_len: usize,
    seen: HashSet<(TextRange, SymbolId)>,
}

impl DeepVarianceRefIndex {
    fn clear(&mut self) {
        self.source_key = 0;
        self.synced_len = 0;
        self.seen.clear();
    }
}

type ProgramOriginsMap = HashMap<(usize, usize), Vec<Option<SymbolOrigin>>>;

thread_local! {
    static PENDING_VARIANCE_ALIASES: RefCell<Vec<(NodeId, TextRange, SymbolId)>> =
        const { RefCell::new(Vec::new()) };
    static PENDING_VARIANCE_ALIASES_SET: RefCell<HashSet<(NodeId, TextRange, SymbolId)>> =
        RefCell::new(HashSet::new());
    static DEEP_VARIANCE_REF_INDEX: RefCell<DeepVarianceRefIndex> =
        RefCell::new(DeepVarianceRefIndex::default());
    static PRESEEDED_VARIANCE_ERROR_NODES: RefCell<HashSet<NodeId>> =
        RefCell::new(HashSet::new());
    static IN_DEEP_VARIANCE: Cell<bool> = const { Cell::new(false) };
    static PROGRAM_ORIGINS_DEPTH: Cell<usize> = const { Cell::new(0) };
    static ACTIVE_PROGRAM_ORIGINS: RefCell<ProgramOriginsMap> =
        RefCell::new(HashMap::new());
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
struct SymbolOrigin {
    source: SourceId,
    declaration: NodeId,
    range: TextRange,
}

pub(crate) struct ProgramOriginsGuard;

impl Drop for ProgramOriginsGuard {
    fn drop(&mut self) {
        PROGRAM_ORIGINS_DEPTH.with(|depth| {
            let next = depth.get().saturating_sub(1);
            depth.set(next);
            if next == 0 {
                ACTIVE_PROGRAM_ORIGINS.with(|map| map.borrow_mut().clear());
            }
        });
    }
}

fn model_origins_key(model: &SemanticModel) -> (usize, usize) {
    let symbols = model.symbols();
    (symbols.as_ptr() as usize, symbols.len())
}

fn lookup_model_symbol_origin(model: &SemanticModel, symbol: SymbolId) -> Option<SymbolOrigin> {
    let key = model_origins_key(model);
    let idx = symbol.get() as usize;
    ACTIVE_PROGRAM_ORIGINS
        .with(|map| map.borrow().get(&key).and_then(|vec| vec.get(idx).copied()))
        .flatten()
}

struct DeepVarianceGuard;

impl DeepVarianceGuard {
    fn enter() -> Option<Self> {
        IN_DEEP_VARIANCE.with(|flag| {
            if flag.get() {
                None
            } else {
                flag.set(true);
                Some(Self)
            }
        })
    }
}

impl Drop for DeepVarianceGuard {
    fn drop(&mut self) {
        IN_DEEP_VARIANCE.with(|flag| flag.set(false));
    }
}

fn clear_pending_variance_aliases() {
    PENDING_VARIANCE_ALIASES.with(|pending| pending.borrow_mut().clear());
    PENDING_VARIANCE_ALIASES_SET.with(|set| set.borrow_mut().clear());
    DEEP_VARIANCE_REF_INDEX.with(|index| index.borrow_mut().clear());
}

fn clear_preseeded_variance_error_nodes() {
    PRESEEDED_VARIANCE_ERROR_NODES.with(|nodes| nodes.borrow_mut().clear());
}

type ConditionalMemo = HashMap<NodeId, bool>;

pub(crate) fn type_node_has_conditional(node: &Ty) -> bool {
    conditional_in(node, &mut type_node_has_conditional)
}

fn conditional_in(node: &Ty, contains: &mut impl FnMut(&Ty) -> bool) -> bool {
    match node.data() {
        TypeNode::Conditional(_) => true,
        TypeNode::Parenthesized(inner) | TypeNode::Array(inner) => contains(inner),
        TypeNode::Operator { operand, .. } => contains(operand),
        TypeNode::Union(members) | TypeNode::Intersection(members) => members.iter().any(contains),
        TypeNode::Tuple(tuple) => tuple
            .elements
            .iter()
            .any(|element| contains(&element.type_node)),
        TypeNode::IndexedAccess(indexed) => {
            contains(&indexed.object_type) || contains(&indexed.index_type)
        }
        TypeNode::Reference(reference) => reference
            .type_arguments
            .as_ref()
            .is_some_and(|list| list.arguments.iter().any(contains)),
        TypeNode::Function(function) => function_type_has_conditional(function, contains),
        TypeNode::Constructor(constructor) => {
            function_type_has_conditional(&constructor.function, contains)
        }
        TypeNode::Object(object) => object
            .members
            .iter()
            .any(|member| type_member_has_conditional(member, contains)),
        _ => false,
    }
}

fn function_type_has_conditional(
    function: &FunctionType,
    contains: &mut impl FnMut(&Ty) -> bool,
) -> bool {
    function
        .parameters
        .iter()
        .any(|parameter| contains(&parameter.type_annotation.data().type_node))
        || contains(&function.return_type)
}

fn type_member_has_conditional(
    member: &TypeMemberNode,
    contains: &mut impl FnMut(&Ty) -> bool,
) -> bool {
    match member.data() {
        TypeMember::Property(property) => property
            .type_annotation
            .as_ref()
            .is_some_and(|annotation| contains(&annotation.data().type_node)),
        TypeMember::Method(method) => function_type_has_conditional(&method.function, contains),
        TypeMember::Call(call) => function_type_has_conditional(&call.function, contains),
        TypeMember::Construct(construct) => {
            function_type_has_conditional(&construct.function.function, contains)
        }
        TypeMember::Index(index) => {
            index
                .parameters
                .iter()
                .any(|param| contains(&param.type_annotation.data().type_node))
                || contains(&index.type_annotation.data().type_node)
        }
        TypeMember::Missing(_) => false,
    }
}

/// True when `node` contains a conditional type beneath a composite node that
/// `Binder::resolve_variance_type` does not rebuild (`Object`, `Function`,
/// `Constructor`, `Reference`, `Operator`, `IndexedAccess`, or a `Tuple` rest
/// spread over a conditional branch).
fn type_node_has_nested_conditional(node: &Ty) -> bool {
    match node.data() {
        TypeNode::Conditional(conditional) => {
            type_node_has_nested_conditional(&conditional.true_type)
                || type_node_has_nested_conditional(&conditional.false_type)
        }
        TypeNode::Parenthesized(inner) | TypeNode::Array(inner) => {
            type_node_has_nested_conditional(inner)
        }
        TypeNode::Union(members) | TypeNode::Intersection(members) => {
            members.iter().any(type_node_has_nested_conditional)
        }
        TypeNode::Tuple(tuple) => tuple.elements.iter().any(|element| {
            (element.rest && type_node_has_conditional(&element.type_node))
                || type_node_has_nested_conditional(&element.type_node)
        }),
        TypeNode::Object(_)
        | TypeNode::Function(_)
        | TypeNode::Constructor(_)
        | TypeNode::Reference(_)
        | TypeNode::Operator { .. }
        | TypeNode::IndexedAccess(_) => type_node_has_conditional(node),
        _ => false,
    }
}

const FNV128_OFFSET: u128 = 0x6c62_272e_07bb_0142_62b8_2175_6295_c58d;
const FNV128_PRIME: u128 = 0x0000_0000_0100_0000_0000_0000_0000_013b;

#[derive(Clone, Copy)]
struct Fnv128(u128);

impl Fnv128 {
    const fn new() -> Self {
        Self(FNV128_OFFSET)
    }

    fn feed_byte(&mut self, byte: u8) {
        self.0 ^= u128::from(byte);
        self.0 = self.0.wrapping_mul(FNV128_PRIME);
    }

    fn feed_bool(&mut self, flag: bool) {
        self.feed_byte(u8::from(flag));
    }

    fn feed_u32(&mut self, value: u32) {
        for byte in value.to_le_bytes() {
            self.feed_byte(byte);
        }
    }

    fn feed_u128(&mut self, value: u128) {
        for byte in value.to_le_bytes() {
            self.feed_byte(byte);
        }
    }

    fn feed_usize(&mut self, value: usize) {
        for byte in (value as u64).to_le_bytes() {
            self.feed_byte(byte);
        }
    }

    fn feed_hash<T: std::hash::Hash>(&mut self, value: &T) {
        struct FnvAdapter<'h>(&'h mut u128);
        impl std::hash::Hasher for FnvAdapter<'_> {
            fn finish(&self) -> u64 {
                *self.0 as u64
            }
            fn write(&mut self, bytes: &[u8]) {
                for &b in bytes {
                    *self.0 ^= u128::from(b);
                    *self.0 = self.0.wrapping_mul(FNV128_PRIME);
                }
            }
        }
        value.hash(&mut FnvAdapter(&mut self.0));
    }

    fn feed_str(&mut self, value: &str) {
        self.feed_usize(value.len());
        for &byte in value.as_bytes() {
            self.feed_byte(byte);
        }
    }

    fn feed_ecma_str(&mut self, value: &bamts_bytecode::EcmaString) {
        let units = value.as_units();
        self.feed_usize(units.len());
        for &unit in units {
            for byte in unit.to_le_bytes() {
                self.feed_byte(byte);
            }
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
enum FpNode {
    Type(TypeId),
    Symbol(SymbolId),
}

#[derive(Default)]
struct ModelSubgraphCache {
    digests: HashMap<FpNode, u128>,
}

fn emit_opt_type<F>(
    opt: Option<TypeId>,
    hasher: &mut Option<&mut Fnv128>,
    visit_edge: &mut F,
) -> Result<(), CheckCancelled>
where
    F: FnMut(&mut Option<&mut Fnv128>, FpNode) -> Result<(), CheckCancelled>,
{
    match opt {
        Some(id) => {
            if let Some(h) = hasher.as_deref_mut() {
                h.feed_byte(1);
            }
            visit_edge(hasher, FpNode::Type(id))
        }
        None => {
            if let Some(h) = hasher.as_deref_mut() {
                h.feed_byte(0);
            }
            Ok(())
        }
    }
}

fn emit_opt_symbol<F>(
    opt: Option<SymbolId>,
    hasher: &mut Option<&mut Fnv128>,
    visit_edge: &mut F,
) -> Result<(), CheckCancelled>
where
    F: FnMut(&mut Option<&mut Fnv128>, FpNode) -> Result<(), CheckCancelled>,
{
    match opt {
        Some(id) => {
            if let Some(h) = hasher.as_deref_mut() {
                h.feed_byte(1);
            }
            visit_edge(hasher, FpNode::Symbol(id))
        }
        None => {
            if let Some(h) = hasher.as_deref_mut() {
                h.feed_byte(0);
            }
            Ok(())
        }
    }
}

fn emit_bounds<F>(
    bounds: &[super::TypeParameterBounds],
    hasher: &mut Option<&mut Fnv128>,
    visit_edge: &mut F,
) -> Result<(), CheckCancelled>
where
    F: FnMut(&mut Option<&mut Fnv128>, FpNode) -> Result<(), CheckCancelled>,
{
    if let Some(h) = hasher.as_deref_mut() {
        h.feed_usize(bounds.len());
    }
    for bound in bounds {
        emit_opt_type(bound.constraint(), hasher, visit_edge)?;
        emit_opt_type(bound.default(), hasher, visit_edge)?;
    }
    Ok(())
}

fn emit_signature<F>(
    sig: &FunctionSignature,
    hasher: &mut Option<&mut Fnv128>,
    poll: &mut impl FnMut() -> Result<(), CheckCancelled>,
    visit_edge: &mut F,
) -> Result<(), CheckCancelled>
where
    F: FnMut(&mut Option<&mut Fnv128>, FpNode) -> Result<(), CheckCancelled>,
{
    poll()?;
    if let Some(h) = hasher.as_deref_mut() {
        h.feed_usize(sig.type_parameters().len());
    }
    for &param in sig.type_parameters() {
        visit_edge(hasher, FpNode::Symbol(param))?;
    }
    emit_bounds(sig.type_parameter_bounds(), hasher, visit_edge)?;
    if let Some(h) = hasher.as_deref_mut() {
        h.feed_usize(sig.parameters().len());
    }
    for param in sig.parameters() {
        if let Some(h) = hasher.as_deref_mut() {
            h.feed_str(param.name());
            h.feed_bool(param.optional());
            h.feed_bool(param.rest());
            h.feed_bool(param.declared());
        }
        visit_edge(hasher, FpNode::Type(param.type_id()))?;
    }
    visit_edge(hasher, FpNode::Type(sig.return_type()))?;
    emit_opt_type(sig.declared_return(), hasher, visit_edge)?;
    if let Some(h) = hasher.as_deref_mut() {
        h.feed_usize(sig.declaring_types.len());
    }
    for &owner in &sig.declaring_types {
        visit_edge(hasher, FpNode::Symbol(owner))?;
    }
    if let Some(h) = hasher.as_deref_mut() {
        h.feed_bool(sig.javascript());
    }
    Ok(())
}

fn emit_fp_node<F>(
    model: &SemanticModel,
    node: FpNode,
    mut hasher: Option<&mut Fnv128>,
    poll: &mut impl FnMut() -> Result<(), CheckCancelled>,
    mut visit_edge: F,
) -> Result<(), CheckCancelled>
where
    F: FnMut(&mut Option<&mut Fnv128>, FpNode) -> Result<(), CheckCancelled>,
{
    poll()?;
    match node {
        FpNode::Symbol(symbol) => {
            if let Some(h) = hasher.as_deref_mut() {
                h.feed_byte(0xA1);
            }
            let symbols = model.symbols();
            if let Some(sym_data) = symbols.get(symbol.get() as usize) {
                if let Some(h) = hasher.as_deref_mut() {
                    h.feed_byte(1);
                    h.feed_str(sym_data.name());
                    h.feed_str(sym_data.display_name().unwrap_or(""));
                    h.feed_hash(&sym_data.kind());
                    if let Some(origin) = lookup_model_symbol_origin(model, symbol) {
                        h.feed_byte(1);
                        h.feed_u32(origin.source.get());
                        h.feed_u32(origin.declaration.get());
                        h.feed_usize(origin.range.start().get());
                        h.feed_usize(origin.range.end().get());
                    } else {
                        h.feed_byte(0);
                        h.feed_usize(sym_data.range().start().get());
                        h.feed_usize(sym_data.range().end().get());
                    }
                }
                emit_opt_symbol(sym_data.parent(), &mut hasher, &mut visit_edge)?;
            } else if let Some(h) = hasher.as_deref_mut() {
                h.feed_byte(0);
            }

            let types = model.types();
            emit_opt_type(
                types.type_parameter_constraint(symbol),
                &mut hasher,
                &mut visit_edge,
            )?;
            emit_opt_type(
                types.type_parameter_default(symbol),
                &mut hasher,
                &mut visit_edge,
            )?;

            if let Some(alias) = types.aliases.get(&symbol) {
                if let Some(h) = hasher.as_deref_mut() {
                    h.feed_byte(1);
                    h.feed_bool(alias.bounds_ready);
                    h.feed_usize(alias.parameters.len());
                }
                for &param in &alias.parameters {
                    visit_edge(&mut hasher, FpNode::Symbol(param))?;
                }
                emit_bounds(&alias.bounds, &mut hasher, &mut visit_edge)?;
                emit_opt_type(alias.template, &mut hasher, &mut visit_edge)?;
                emit_opt_type(alias.variance_template, &mut hasher, &mut visit_edge)?;
            } else if let Some(h) = hasher.as_deref_mut() {
                h.feed_byte(0);
            }

            if let Some(class) = types.classes.get(&symbol) {
                if let Some(h) = hasher.as_deref_mut() {
                    h.feed_byte(1);
                    h.feed_bool(class.bounds_ready);
                    h.feed_usize(class.parameters.len());
                }
                for &param in &class.parameters {
                    visit_edge(&mut hasher, FpNode::Symbol(param))?;
                }
                emit_bounds(&class.bounds, &mut hasher, &mut visit_edge)?;
                if let Some(tpl) = &class.template {
                    if let Some(h) = hasher.as_deref_mut() {
                        h.feed_byte(1);
                        h.feed_u32(tpl.revision);
                        h.feed_bool(matches!(tpl.state, super::ClassState::Final));
                    }
                    visit_edge(&mut hasher, FpNode::Type(tpl.raw))?;
                } else if let Some(h) = hasher.as_deref_mut() {
                    h.feed_byte(0);
                }
                if let Some(base) = class.base {
                    if let Some(h) = hasher.as_deref_mut() {
                        h.feed_byte(1);
                    }
                    visit_edge(&mut hasher, FpNode::Symbol(base))?;
                } else if let Some(h) = hasher.as_deref_mut() {
                    h.feed_byte(0);
                }
            } else if let Some(h) = hasher.as_deref_mut() {
                h.feed_byte(0);
            }

            emit_opt_type(
                types.interface_structures.get(&symbol).copied(),
                &mut hasher,
                &mut visit_edge,
            )?;
        }
        FpNode::Type(type_id) => {
            if let Some(h) = hasher.as_deref_mut() {
                h.feed_byte(0xB1);
            }
            match model.types().get(type_id) {
                Type::Error => {
                    if let Some(h) = hasher.as_deref_mut() {
                        h.feed_byte(1);
                    }
                }
                Type::Any => {
                    if let Some(h) = hasher.as_deref_mut() {
                        h.feed_byte(2);
                    }
                }
                Type::Unknown => {
                    if let Some(h) = hasher.as_deref_mut() {
                        h.feed_byte(3);
                    }
                }
                Type::Never => {
                    if let Some(h) = hasher.as_deref_mut() {
                        h.feed_byte(4);
                    }
                }
                Type::Void => {
                    if let Some(h) = hasher.as_deref_mut() {
                        h.feed_byte(5);
                    }
                }
                Type::Null => {
                    if let Some(h) = hasher.as_deref_mut() {
                        h.feed_byte(6);
                    }
                }
                Type::Undefined => {
                    if let Some(h) = hasher.as_deref_mut() {
                        h.feed_byte(7);
                    }
                }
                Type::Boolean => {
                    if let Some(h) = hasher.as_deref_mut() {
                        h.feed_byte(8);
                    }
                }
                Type::Number => {
                    if let Some(h) = hasher.as_deref_mut() {
                        h.feed_byte(9);
                    }
                }
                Type::BigInt => {
                    if let Some(h) = hasher.as_deref_mut() {
                        h.feed_byte(10);
                    }
                }
                Type::String => {
                    if let Some(h) = hasher.as_deref_mut() {
                        h.feed_byte(11);
                    }
                }
                Type::Symbol => {
                    if let Some(h) = hasher.as_deref_mut() {
                        h.feed_byte(12);
                    }
                }
                Type::Object => {
                    if let Some(h) = hasher.as_deref_mut() {
                        h.feed_byte(13);
                    }
                }
                Type::BooleanLiteral(v) => {
                    if let Some(h) = hasher.as_deref_mut() {
                        h.feed_byte(14);
                        h.feed_bool(*v);
                    }
                }
                Type::NumberLiteral(v) => {
                    if let Some(h) = hasher.as_deref_mut() {
                        h.feed_byte(15);
                        h.feed_str(v);
                    }
                }
                Type::StringLiteral(v) => {
                    if let Some(h) = hasher.as_deref_mut() {
                        h.feed_byte(16);
                        h.feed_ecma_str(v);
                    }
                }
                Type::BigIntLiteral(v) => {
                    if let Some(h) = hasher.as_deref_mut() {
                        h.feed_byte(17);
                        h.feed_str(v);
                    }
                }
                Type::Array(elem) => {
                    if let Some(h) = hasher.as_deref_mut() {
                        h.feed_byte(18);
                    }
                    visit_edge(&mut hasher, FpNode::Type(*elem))?;
                }
                Type::Tuple(shape) => {
                    if let Some(h) = hasher.as_deref_mut() {
                        h.feed_byte(19);
                        h.feed_u32(shape.required);
                        h.feed_usize(shape.prefix.len());
                    }
                    for (idx, &item) in shape.prefix.iter().enumerate() {
                        if idx & 0xFF == 0 {
                            poll()?;
                        }
                        visit_edge(&mut hasher, FpNode::Type(item))?;
                    }
                    emit_opt_type(shape.rest, &mut hasher, &mut visit_edge)?;
                    if let Some(h) = hasher.as_deref_mut() {
                        h.feed_usize(shape.suffix.len());
                    }
                    for (idx, &item) in shape.suffix.iter().enumerate() {
                        if idx & 0xFF == 0 {
                            poll()?;
                        }
                        visit_edge(&mut hasher, FpNode::Type(item))?;
                    }
                }
                Type::Union(members) => {
                    if let Some(h) = hasher.as_deref_mut() {
                        h.feed_byte(20);
                        h.feed_usize(members.len());
                    }
                    for (idx, &member) in members.iter().enumerate() {
                        if idx & 0xFF == 0 {
                            poll()?;
                        }
                        visit_edge(&mut hasher, FpNode::Type(member))?;
                    }
                }
                Type::Intersection(members) => {
                    if let Some(h) = hasher.as_deref_mut() {
                        h.feed_byte(21);
                        h.feed_usize(members.len());
                    }
                    for (idx, &member) in members.iter().enumerate() {
                        if idx & 0xFF == 0 {
                            poll()?;
                        }
                        visit_edge(&mut hasher, FpNode::Type(member))?;
                    }
                }
                Type::ObjectType(object) => {
                    if let Some(h) = hasher.as_deref_mut() {
                        h.feed_byte(22);
                        h.feed_usize(object.properties.len());
                    }
                    for (idx, prop) in object.properties.iter().enumerate() {
                        if idx & 0xFF == 0 {
                            poll()?;
                        }
                        if let Some(h) = hasher.as_deref_mut() {
                            h.feed_str(prop.name());
                            h.feed_hash(&prop.name_kind);
                            h.feed_bool(prop.optional());
                            h.feed_bool(prop.readonly());
                            h.feed_bool(prop.getter_only());
                            h.feed_bool(prop.accessor());
                            h.feed_bool(prop.declared());
                            h.feed_bool(prop.is_method());
                            h.feed_bool(prop.spreadable);
                            h.feed_hash(&prop.access());
                        }
                        emit_opt_symbol(prop.declaring_class(), &mut hasher, &mut visit_edge)?;
                        if let Some(h) = hasher.as_deref_mut() {
                            h.feed_usize(prop.declaring_types().len());
                        }
                        for &owner in prop.declaring_types() {
                            visit_edge(&mut hasher, FpNode::Symbol(owner))?;
                        }
                        visit_edge(&mut hasher, FpNode::Type(prop.type_id()))?;
                    }
                    if let Some(h) = hasher.as_deref_mut() {
                        h.feed_usize(object.call_signatures.len());
                    }
                    for sig in &object.call_signatures {
                        emit_signature(sig, &mut hasher, poll, &mut visit_edge)?;
                    }
                    if let Some(h) = hasher.as_deref_mut() {
                        h.feed_usize(object.call_candidate_order.len());
                        for &ord in &object.call_candidate_order {
                            h.feed_u32(ord);
                        }
                        h.feed_usize(object.construct_signatures.len());
                    }
                    for entry in &object.construct_signatures {
                        if let Some(h) = hasher.as_deref_mut() {
                            h.feed_bool(entry.is_abstract);
                        }
                        emit_signature(&entry.signature, &mut hasher, poll, &mut visit_edge)?;
                    }
                    if let Some(h) = hasher.as_deref_mut() {
                        h.feed_usize(object.index_signatures.len());
                    }
                    for idx_sig in &object.index_signatures {
                        if let Some(h) = hasher.as_deref_mut() {
                            h.feed_bool(idx_sig.readonly);
                            h.feed_bool(idx_sig.enum_reverse);
                            h.feed_usize(idx_sig.parameters.len());
                        }
                        for param in &idx_sig.parameters {
                            if let Some(h) = hasher.as_deref_mut() {
                                h.feed_str(param.name());
                            }
                            visit_edge(&mut hasher, FpNode::Type(param.type_id()))?;
                        }
                        visit_edge(&mut hasher, FpNode::Type(idx_sig.value_type))?;
                        if let Some(h) = hasher.as_deref_mut() {
                            h.feed_usize(idx_sig.declaring_types.len());
                        }
                        for &owner in &idx_sig.declaring_types {
                            visit_edge(&mut hasher, FpNode::Symbol(owner))?;
                        }
                    }
                    emit_opt_type(object.generator_return, &mut hasher, &mut visit_edge)?;
                    if let Some(h) = hasher.as_deref_mut() {
                        h.feed_bool(object.intrinsic_async_iterator);
                    }
                    for iter_prop in [&object.iterator_property, &object.async_iterator_property] {
                        if let Some(p) = iter_prop {
                            if let Some(h) = hasher.as_deref_mut() {
                                h.feed_byte(1);
                                h.feed_bool(p.optional());
                                h.feed_bool(p.is_method());
                                h.feed_bool(p.spreadable());
                                h.feed_hash(&p.access());
                            }
                            emit_opt_symbol(p.declaring_class(), &mut hasher, &mut visit_edge)?;
                            if let Some(h) = hasher.as_deref_mut() {
                                h.feed_usize(p.declaring_types().len());
                            }
                            for &owner in p.declaring_types() {
                                visit_edge(&mut hasher, FpNode::Symbol(owner))?;
                            }
                            visit_edge(&mut hasher, FpNode::Type(p.type_id()))?;
                        } else if let Some(h) = hasher.as_deref_mut() {
                            h.feed_byte(0);
                        }
                    }
                }
                Type::Function(sig) => {
                    if let Some(h) = hasher.as_deref_mut() {
                        h.feed_byte(23);
                    }
                    emit_signature(sig, &mut hasher, poll, &mut visit_edge)?;
                }
                Type::Named(sym) => {
                    if let Some(h) = hasher.as_deref_mut() {
                        h.feed_byte(24);
                    }
                    visit_edge(&mut hasher, FpNode::Symbol(*sym))?;
                }
                Type::AppliedClass { symbol, arguments } => {
                    if let Some(h) = hasher.as_deref_mut() {
                        h.feed_byte(25);
                    }
                    visit_edge(&mut hasher, FpNode::Symbol(*symbol))?;
                    if let Some(h) = hasher.as_deref_mut() {
                        h.feed_usize(arguments.len());
                    }
                    for (idx, &arg) in arguments.iter().enumerate() {
                        if idx & 0xFF == 0 {
                            poll()?;
                        }
                        visit_edge(&mut hasher, FpNode::Type(arg))?;
                    }
                }
                Type::AppliedAlias { symbol, arguments } => {
                    if let Some(h) = hasher.as_deref_mut() {
                        h.feed_byte(26);
                    }
                    visit_edge(&mut hasher, FpNode::Symbol(*symbol))?;
                    if let Some(h) = hasher.as_deref_mut() {
                        h.feed_usize(arguments.len());
                    }
                    for (idx, &arg) in arguments.iter().enumerate() {
                        if idx & 0xFF == 0 {
                            poll()?;
                        }
                        visit_edge(&mut hasher, FpNode::Type(arg))?;
                    }
                }
                Type::NumericEnum(sym) => {
                    if let Some(h) = hasher.as_deref_mut() {
                        h.feed_byte(27);
                    }
                    visit_edge(&mut hasher, FpNode::Symbol(*sym))?;
                }
                Type::EnumMember {
                    enum_symbol,
                    member_symbol,
                    string_value,
                } => {
                    if let Some(h) = hasher.as_deref_mut() {
                        h.feed_byte(28);
                    }
                    visit_edge(&mut hasher, FpNode::Symbol(*enum_symbol))?;
                    visit_edge(&mut hasher, FpNode::Symbol(*member_symbol))?;
                    if let Some(val) = string_value {
                        if let Some(h) = hasher.as_deref_mut() {
                            h.feed_byte(1);
                            h.feed_ecma_str(val);
                        }
                    } else if let Some(h) = hasher.as_deref_mut() {
                        h.feed_byte(0);
                    }
                }
                Type::Keyof(inner) => {
                    if let Some(h) = hasher.as_deref_mut() {
                        h.feed_byte(29);
                    }
                    visit_edge(&mut hasher, FpNode::Type(*inner))?;
                }
                Type::IndexedAccess { object, index } => {
                    if let Some(h) = hasher.as_deref_mut() {
                        h.feed_byte(30);
                    }
                    visit_edge(&mut hasher, FpNode::Type(*object))?;
                    visit_edge(&mut hasher, FpNode::Type(*index))?;
                }
                Type::Record {
                    key,
                    value,
                    optional_value,
                } => {
                    if let Some(h) = hasher.as_deref_mut() {
                        h.feed_byte(31);
                    }
                    visit_edge(&mut hasher, FpNode::Type(*key))?;
                    visit_edge(&mut hasher, FpNode::Type(*value))?;
                    emit_opt_type(*optional_value, &mut hasher, &mut visit_edge)?;
                }
                Type::This { owner, constraint } => {
                    if let Some(h) = hasher.as_deref_mut() {
                        h.feed_byte(32);
                    }
                    visit_edge(&mut hasher, FpNode::Symbol(*owner))?;
                    visit_edge(&mut hasher, FpNode::Type(*constraint))?;
                }
                Type::ConstructorType {
                    symbol,
                    arguments,
                    structural,
                    ..
                } => {
                    if let Some(h) = hasher.as_deref_mut() {
                        h.feed_byte(33);
                    }
                    visit_edge(&mut hasher, FpNode::Symbol(*symbol))?;
                    if let Some(h) = hasher.as_deref_mut() {
                        h.feed_usize(arguments.len());
                    }
                    for (idx, &arg) in arguments.iter().enumerate() {
                        if idx & 0xFF == 0 {
                            poll()?;
                        }
                        visit_edge(&mut hasher, FpNode::Type(arg))?;
                    }
                    visit_edge(&mut hasher, FpNode::Type(*structural))?;
                }
                Type::TypeQuery {
                    name,
                    arguments,
                    target,
                } => {
                    if let Some(h) = hasher.as_deref_mut() {
                        h.feed_byte(34);
                        h.feed_str(name);
                        h.feed_usize(arguments.len());
                    }
                    for (idx, &arg) in arguments.iter().enumerate() {
                        if idx & 0xFF == 0 {
                            poll()?;
                        }
                        visit_edge(&mut hasher, FpNode::Type(arg))?;
                    }
                    visit_edge(&mut hasher, FpNode::Type(*target))?;
                }
            }
        }
    }
    Ok(())
}

#[derive(Eq, Ord, PartialEq, PartialOrd)]
struct FpSortKey<'a> {
    kind_tag: u8,
    origin: Option<(u32, u32, usize, usize)>,
    range_start: usize,
    range_end: usize,
    name: &'a str,
    raw_id: u32,
}

struct TarjanFrame {
    node: FpNode,
    edge_start: usize,
    edge_cursor: usize,
    edge_end: usize,
    self_loop: bool,
}

struct TransitiveTypeFingerprinter<'a> {
    model: &'a SemanticModel,
    cancel: &'a bamts_cancel::CancellationToken,
    cache: &'a mut ModelSubgraphCache,
    hash: Fnv128,
    steps: usize,
}

impl<'a> TransitiveTypeFingerprinter<'a> {
    fn new(
        model: &'a SemanticModel,
        cache: &'a mut ModelSubgraphCache,
        cancel: &'a bamts_cancel::CancellationToken,
    ) -> Self {
        Self {
            model,
            cancel,
            cache,
            hash: Fnv128::new(),
            steps: 0,
        }
    }

    fn poll(&mut self) -> Result<(), CheckCancelled> {
        if self.steps & 0xFF == 0 {
            self.cancel.check()?;
        }
        self.steps = self.steps.wrapping_add(1);
        Ok(())
    }

    fn feed_byte(&mut self, byte: u8) {
        self.hash.feed_byte(byte);
    }

    fn feed_usize(&mut self, value: usize) {
        self.hash.feed_usize(value);
    }

    fn feed_hash<T: std::hash::Hash>(&mut self, value: &T) {
        self.hash.feed_hash(value);
    }

    fn feed_str(&mut self, value: &str) {
        self.hash.feed_str(value);
    }

    fn feed_ecma_str(&mut self, value: &bamts_bytecode::EcmaString) {
        self.hash.feed_ecma_str(value);
    }

    fn visit_opt_type(&mut self, opt: Option<TypeId>) -> Result<(), CheckCancelled> {
        match opt {
            Some(id) => {
                self.feed_byte(1);
                self.visit_type(id)
            }
            None => {
                self.feed_byte(0);
                Ok(())
            }
        }
    }

    fn visit_type(&mut self, type_id: TypeId) -> Result<(), CheckCancelled> {
        let digest = self.node_digest(FpNode::Type(type_id))?;
        self.hash.feed_u128(digest);
        Ok(())
    }

    fn visit_symbol(&mut self, symbol: SymbolId) -> Result<(), CheckCancelled> {
        let digest = self.node_digest(FpNode::Symbol(symbol))?;
        self.hash.feed_u128(digest);
        Ok(())
    }

    fn collect_edges(
        model: &SemanticModel,
        node: FpNode,
        steps: &mut usize,
        cancel: &bamts_cancel::CancellationToken,
        out: &mut Vec<FpNode>,
    ) -> Result<(), CheckCancelled> {
        let mut poll = || {
            if *steps & 0xFF == 0 {
                cancel.check()?;
            }
            *steps = steps.wrapping_add(1);
            Ok(())
        };
        emit_fp_node(model, node, None, &mut poll, |_, child| {
            out.push(child);
            Ok(())
        })
    }

    fn node_sort_key(model: &SemanticModel, node: FpNode) -> FpSortKey<'_> {
        match node {
            FpNode::Symbol(sym) => {
                if let Some(data) = model.symbols().get(sym.get() as usize) {
                    let origin = lookup_model_symbol_origin(model, sym).map(|o| {
                        (
                            o.source.get(),
                            o.declaration.get(),
                            o.range.start().get(),
                            o.range.end().get(),
                        )
                    });
                    FpSortKey {
                        kind_tag: 0,
                        origin,
                        range_start: data.range().start().get(),
                        range_end: data.range().end().get(),
                        name: data.name(),
                        raw_id: sym.get(),
                    }
                } else {
                    FpSortKey {
                        kind_tag: 0,
                        origin: None,
                        range_start: usize::MAX,
                        range_end: usize::MAX,
                        name: "",
                        raw_id: sym.get(),
                    }
                }
            }
            FpNode::Type(ty) => FpSortKey {
                kind_tag: 1,
                origin: None,
                range_start: ty.0 as usize,
                range_end: 0,
                name: "",
                raw_id: 0,
            },
        }
    }

    fn finalize_scc(&mut self, scc: Vec<FpNode>, cyclic: bool) -> Result<(), CheckCancelled> {
        if !cyclic && scc.len() == 1 {
            let u = scc[0];
            let mut h = Fnv128::new();
            let model = self.model;
            let cancel = self.cancel;
            let steps = &mut self.steps;
            let digests = &self.cache.digests;
            let mut poll = || {
                if *steps & 0xFF == 0 {
                    cancel.check()?;
                }
                *steps = steps.wrapping_add(1);
                Ok(())
            };
            emit_fp_node(model, u, Some(&mut h), &mut poll, |hasher, child| {
                let child_digest = digests[&child];
                if let Some(inner) = hasher.as_deref_mut() {
                    inner.feed_byte(0xC0);
                    inner.feed_u128(child_digest);
                }
                Ok(())
            })?;
            self.cache.digests.insert(u, h.0);
            return Ok(());
        }

        let scc_set: HashSet<FpNode> = scc.iter().copied().collect();
        let mut roots = scc;
        let model = self.model;
        roots.sort_by(|&a, &b| Self::node_sort_key(model, a).cmp(&Self::node_sort_key(model, b)));

        let mut ordinals: HashMap<FpNode, u32> = HashMap::with_capacity(roots.len());
        let mut order: Vec<FpNode> = Vec::with_capacity(roots.len());
        let mut dfs_stack: Vec<FpNode> = Vec::new();
        let mut scratch: Vec<FpNode> = Vec::new();

        for &root in &roots {
            if ordinals.contains_key(&root) {
                continue;
            }
            dfs_stack.push(root);
            while let Some(curr) = dfs_stack.pop() {
                self.poll()?;
                if ordinals.contains_key(&curr) {
                    continue;
                }
                let ord = u32::try_from(order.len()).expect("SCC size fits in u32");
                ordinals.insert(curr, ord);
                order.push(curr);
                let start = scratch.len();
                Self::collect_edges(self.model, curr, &mut self.steps, self.cancel, &mut scratch)?;
                for idx in (start..scratch.len()).rev() {
                    let child = scratch[idx];
                    if scc_set.contains(&child) && !ordinals.contains_key(&child) {
                        dfs_stack.push(child);
                    }
                }
                scratch.truncate(start);
            }
        }

        let mut scc_hash = Fnv128::new();
        scc_hash.feed_byte(0xD1);
        scc_hash.feed_usize(order.len());
        {
            let model = self.model;
            let cancel = self.cancel;
            let steps = &mut self.steps;
            let digests = &self.cache.digests;
            let mut poll = || {
                if *steps & 0xFF == 0 {
                    cancel.check()?;
                }
                *steps = steps.wrapping_add(1);
                Ok(())
            };
            for &u in &order {
                emit_fp_node(model, u, Some(&mut scc_hash), &mut poll, |hasher, child| {
                    if let Some(inner) = hasher.as_deref_mut() {
                        if let Some(&child_ord) = ordinals.get(&child) {
                            inner.feed_byte(0xC1);
                            inner.feed_u32(child_ord);
                        } else {
                            inner.feed_byte(0xC0);
                            inner.feed_u128(digests[&child]);
                        }
                    }
                    Ok(())
                })?;
            }
        }

        for (ord, &u) in order.iter().enumerate() {
            let mut node_hash = scc_hash;
            node_hash.feed_byte(0xD2);
            node_hash.feed_u32(u32::try_from(ord).expect("ordinal fits in u32"));
            self.cache.digests.insert(u, node_hash.0);
        }
        Ok(())
    }

    fn node_digest(&mut self, root: FpNode) -> Result<u128, CheckCancelled> {
        self.poll()?;
        if let Some(&cached) = self.cache.digests.get(&root) {
            return Ok(cached);
        }

        let mut next_index: u32 = 0;
        let mut indices: HashMap<FpNode, u32> = HashMap::new();
        let mut lowlink: HashMap<FpNode, u32> = HashMap::new();
        let mut on_stack: HashSet<FpNode> = HashSet::new();
        let mut tarjan_stack: Vec<FpNode> = Vec::new();
        let mut edge_arena: Vec<FpNode> = Vec::new();
        let mut call_stack: Vec<TarjanFrame> = Vec::new();

        let enter_node = |node: FpNode,
                          next_index: &mut u32,
                          indices: &mut HashMap<FpNode, u32>,
                          lowlink: &mut HashMap<FpNode, u32>,
                          on_stack: &mut HashSet<FpNode>,
                          tarjan_stack: &mut Vec<FpNode>,
                          edge_arena: &mut Vec<FpNode>,
                          steps: &mut usize,
                          model: &SemanticModel,
                          cancel: &bamts_cancel::CancellationToken|
         -> Result<TarjanFrame, CheckCancelled> {
            let idx = *next_index;
            *next_index = next_index.checked_add(1).expect("graph index fits in u32");
            indices.insert(node, idx);
            lowlink.insert(node, idx);
            on_stack.insert(node);
            tarjan_stack.push(node);
            let edge_start = edge_arena.len();
            Self::collect_edges(model, node, steps, cancel, edge_arena)?;
            let edge_end = edge_arena.len();
            let self_loop = edge_arena[edge_start..edge_end].contains(&node);
            Ok(TarjanFrame {
                node,
                edge_start,
                edge_cursor: edge_start,
                edge_end,
                self_loop,
            })
        };

        let first = enter_node(
            root,
            &mut next_index,
            &mut indices,
            &mut lowlink,
            &mut on_stack,
            &mut tarjan_stack,
            &mut edge_arena,
            &mut self.steps,
            self.model,
            self.cancel,
        )?;
        call_stack.push(first);

        while let Some(top) = call_stack.last_mut() {
            self.poll()?;
            if top.edge_cursor < top.edge_end {
                let child = edge_arena[top.edge_cursor];
                top.edge_cursor += 1;
                if self.cache.digests.contains_key(&child) {
                    continue;
                }
                if !indices.contains_key(&child) {
                    let child_frame = enter_node(
                        child,
                        &mut next_index,
                        &mut indices,
                        &mut lowlink,
                        &mut on_stack,
                        &mut tarjan_stack,
                        &mut edge_arena,
                        &mut self.steps,
                        self.model,
                        self.cancel,
                    )?;
                    call_stack.push(child_frame);
                } else if on_stack.contains(&child) {
                    let parent_node = top.node;
                    let child_idx = indices[&child];
                    let entry = lowlink.get_mut(&parent_node).expect("active node lowlink");
                    *entry = (*entry).min(child_idx);
                }
                continue;
            }

            let finished = call_stack.pop().expect("non-empty Tarjan stack");
            edge_arena.truncate(finished.edge_start);
            let node_low = lowlink[&finished.node];
            let node_idx = indices[&finished.node];

            if let Some(parent) = call_stack.last() {
                let entry = lowlink.get_mut(&parent.node).expect("parent lowlink");
                *entry = (*entry).min(node_low);
            }

            if node_low == node_idx {
                let mut scc = Vec::new();
                while let Some(member) = tarjan_stack.pop() {
                    on_stack.remove(&member);
                    scc.push(member);
                    if member == finished.node {
                        break;
                    }
                }
                let cyclic = scc.len() > 1 || finished.self_loop;
                self.finalize_scc(scc, cyclic)?;
            }
        }

        Ok(self.cache.digests[&root])
    }
}

type AliasLookupKey = (TypeId, SymbolId, usize);

#[derive(Default)]
struct SourceAliasCache {
    by_model: HashMap<*const TypeTable, HashMap<AliasLookupKey, Vec<SymbolId>>>,
}

impl SourceAliasCache {
    fn find_generic_alias(
        &mut self,
        source_model: &SemanticModel,
        source_parameters: &[SymbolId],
        source_plane: TypeId,
        cancel: Option<&bamts_cancel::CancellationToken>,
    ) -> Result<Option<SymbolId>, CheckCancelled> {
        let Some(&first_param) = source_parameters.first() else {
            return Ok(None);
        };
        let model_key = std::ptr::from_ref(source_model.types());
        let map = match self.by_model.entry(model_key) {
            std::collections::hash_map::Entry::Occupied(entry) => entry.into_mut(),
            std::collections::hash_map::Entry::Vacant(entry) => {
                let mut map = HashMap::<AliasLookupKey, Vec<SymbolId>>::with_capacity(
                    source_model.generic_type_parameters.len(),
                );
                for (idx, (&candidate_id, params)) in
                    source_model.generic_type_parameters.iter().enumerate()
                {
                    if idx & 255 == 0
                        && let Some(token) = cancel
                    {
                        token.check()?;
                    }
                    let Some(&first) = params.first() else {
                        continue;
                    };
                    if source_model.symbol(candidate_id).kind() != SymbolKind::TypeAlias {
                        continue;
                    }
                    let plane = source_model.symbol_type(candidate_id);
                    map.entry((plane, first, params.len()))
                        .or_default()
                        .push(candidate_id);
                }
                for bucket in map.values_mut() {
                    if bucket.len() > 1 {
                        bucket.sort_unstable_by_key(|id| id.get());
                    }
                }
                entry.insert(map)
            }
        };
        let Some(candidates) = map.get(&(source_plane, first_param, source_parameters.len()))
        else {
            return Ok(None);
        };
        Ok(candidates
            .iter()
            .copied()
            .find(|&id| source_model.generic_type_parameters(id) == source_parameters))
    }
}

struct PendingSiblingGlobal<'a> {
    local_id: SymbolId,
    sibling: &'a SemanticModel,
    sibling_id: SymbolId,
    kind: SymbolKind,
    value_raw: TypeId,
    variance_raw: Option<TypeId>,
}

#[derive(Default)]
pub(crate) struct FingerprintCache {
    alias_cache: SourceAliasCache,
    subgraph_cache: HashMap<*const TypeTable, ModelSubgraphCache>,
    sibling_cache: HashMap<*const TypeTable, u128>,
}

impl FingerprintCache {
    pub(crate) fn imported_binding_fingerprint(
        &mut self,
        item: &ImportedSymbolType<'_>,
        cancel: &bamts_cancel::CancellationToken,
    ) -> Result<u128, CheckCancelled> {
        let alias_opt = if let Some(plane_id) = item.type_plane_id {
            self.alias_cache.find_generic_alias(
                item.source_model,
                item.type_parameters,
                plane_id,
                Some(cancel),
            )?
        } else {
            None
        };
        let model_key = std::ptr::from_ref(item.source_model.types());
        let subgraph = self.subgraph_cache.entry(model_key).or_default();
        let mut fp = TransitiveTypeFingerprinter::new(item.source_model, subgraph, cancel);
        fp.visit_type(item.value_type_id)?;
        fp.feed_usize(item.type_parameters.len());
        for &param in item.type_parameters {
            fp.visit_symbol(param)?;
        }
        fp.visit_opt_type(item.type_plane_id)?;
        if let Some(alias_id) = alias_opt {
            fp.feed_byte(1);
            fp.visit_symbol(alias_id)?;
        } else {
            fp.feed_byte(0);
        }
        fp.visit_opt_type(item.const_key_type_id)?;
        fp.feed_usize(item.namespace_members.len());
        for (name, member_type) in &item.namespace_members {
            fp.feed_ecma_str(name);
            fp.visit_type(*member_type)?;
        }
        Ok(fp.hash.0)
    }

    pub(crate) fn sibling_script_fingerprint(
        &mut self,
        sibling: &SemanticModel,
        cancel: &bamts_cancel::CancellationToken,
    ) -> Result<u128, CheckCancelled> {
        let key = std::ptr::from_ref(sibling.types());
        if let Some(&cached) = self.sibling_cache.get(&key) {
            cancel.check()?;
            return Ok(cached);
        }
        let subgraph = self.subgraph_cache.entry(key).or_default();
        let mut fp = TransitiveTypeFingerprinter::new(sibling, subgraph, cancel);
        for (index, symbol) in sibling.symbols().iter().enumerate() {
            fp.poll()?;
            let sibling_id = SymbolId::new(u32::try_from(index).expect("symbol count fits in u32"));
            let planes = sibling_module_planes(sibling, symbol, sibling_id);
            if !planes.any() {
                continue;
            }
            fp.feed_byte(u8::from(planes.value) | (u8::from(planes.type_plane) << 1));
            fp.feed_str(symbol.name());
            fp.feed_hash(&symbol.kind());
            fp.visit_symbol(sibling_id)?;
            fp.visit_type(sibling.value_side_type(sibling_id))?;
            fp.visit_type(sibling.symbol_type(sibling_id))?;
            let params = sibling.generic_type_parameters(sibling_id);
            fp.feed_usize(params.len());
            for &param in params {
                fp.visit_symbol(param)?;
            }
        }
        let hash = fp.hash.0;
        self.sibling_cache.insert(key, hash);
        Ok(hash)
    }
}

impl<'src> Binder<'src> {
    pub(crate) fn enter_program_origins_scope() -> ProgramOriginsGuard {
        PROGRAM_ORIGINS_DEPTH.with(|depth| {
            let current = depth.get();
            if current == 0 {
                ACTIVE_PROGRAM_ORIGINS.with(|map| map.borrow_mut().clear());
            }
            depth.set(current + 1);
        });
        ProgramOriginsGuard
    }

    pub(crate) fn evict_model_origins(old_model: Option<&SemanticModel>) {
        if let Some(model) = old_model {
            let key = model_origins_key(model);
            ACTIVE_PROGRAM_ORIGINS.with(|map| {
                map.borrow_mut().remove(&key);
            });
        }
    }

    pub(crate) fn new_fingerprint_cache() -> FingerprintCache {
        FingerprintCache::default()
    }

    pub(crate) fn clear_pending_variance_state() {
        clear_pending_variance_aliases();
        clear_preseeded_variance_error_nodes();
    }

    pub(crate) fn bind_source_with_variance_and_cancel(
        source: &'src SourceFile,
        cancel: bamts_cancel::CancellationToken,
    ) -> Result<(SemanticModel, Vec<Diagnostic>), CheckCancelled> {
        Self::bind_source_with_environment_and_imports_and_variance_with_cancel(
            source,
            GlobalEnvironment::standard(crate::checker::intrinsic_environment::LibSet::ALL),
            source_is_module(source),
            ProgramCheckOptions::standard(),
            &[],
            &[],
            cancel,
        )
    }

    pub(crate) fn bind_source_with_environment_and_variance_with_cancel(
        source: &'src SourceFile,
        environment: GlobalEnvironment,
        is_module: bool,
        options: ProgramCheckOptions,
        cancel: bamts_cancel::CancellationToken,
    ) -> Result<(SemanticModel, Vec<Diagnostic>), CheckCancelled> {
        Self::bind_source_with_environment_and_imports_and_variance_with_cancel(
            source,
            environment,
            is_module,
            options,
            &[],
            &[],
            cancel,
        )
    }

    pub(crate) fn bind_source_with_environment_and_imports_and_variance_with_cancel(
        source: &'src SourceFile,
        environment: GlobalEnvironment,
        is_module: bool,
        options: ProgramCheckOptions,
        imported_types: &[ImportedSymbolType<'_>],
        sibling_scripts: &[&SemanticModel],
        cancel: bamts_cancel::CancellationToken,
    ) -> Result<(SemanticModel, Vec<Diagnostic>), CheckCancelled> {
        Self::clear_pending_variance_state();
        let track_origins = PROGRAM_ORIGINS_DEPTH.with(|depth| depth.get() > 0);
        let mut synthesized_origins = HashMap::new();
        let mut binder =
            Binder::with_environment_and_cancel(source, environment, is_module, options, cancel);
        let run_result = binder.run_with_imported_types_and_variance_with_cancel(
            imported_types,
            sibling_scripts,
            track_origins.then_some(&mut synthesized_origins),
        );
        Self::clear_pending_variance_state();
        run_result?;
        let (model, diagnostics) = binder.finish()?;
        if track_origins {
            let source_id = source.source_id();
            let origins: Vec<Option<SymbolOrigin>> = model
                .symbols()
                .iter()
                .enumerate()
                .map(|(idx, sym)| {
                    let sym_id =
                        SymbolId::new(u32::try_from(idx).expect("symbol count fits in u32"));
                    if let Some(&imported_origin) = synthesized_origins.get(&sym_id) {
                        Some(imported_origin)
                    } else if matches!(
                        sym.kind(),
                        SymbolKind::IntrinsicValue | SymbolKind::IntrinsicType
                    ) {
                        None
                    } else {
                        Some(SymbolOrigin {
                            source: source_id,
                            declaration: sym.declaration(),
                            range: sym.range(),
                        })
                    }
                })
                .collect();
            let key = model_origins_key(&model);
            ACTIVE_PROGRAM_ORIGINS.with(|map| {
                map.borrow_mut().insert(key, origins);
            });
        }
        Ok((model, diagnostics))
    }

    /// Re-binds `source` with `preseeded_error_nodes` pre-populated as `Type::Error`
    /// in `Binder::type_nodes`, so `resolve_variance_type` does not speculatively
    /// resolve declarations inside conditional branches during its truncation window.
    #[expect(
        clippy::too_many_arguments,
        reason = "mirrors bind_source_with_environment_and_imports_with_cancel with preseeded node set"
    )]
    pub(crate) fn bind_source_with_preseeded_error_nodes(
        source: &'src SourceFile,
        environment: GlobalEnvironment,
        is_module: bool,
        options: ProgramCheckOptions,
        imported_types: &[ImportedSymbolType<'_>],
        sibling_scripts: &[&SemanticModel],
        preseeded_error_nodes: &[NodeId],
        cancel: bamts_cancel::CancellationToken,
    ) -> Result<(SemanticModel, Vec<Diagnostic>), CheckCancelled> {
        Self::clear_pending_variance_state();
        PRESEEDED_VARIANCE_ERROR_NODES.with(|nodes| {
            let mut set = nodes.borrow_mut();
            set.clear();
            set.extend(preseeded_error_nodes.iter().copied());
        });
        let mut binder =
            Binder::with_environment_and_cancel(source, environment, is_module, options, cancel);
        let error = binder.types.error_type();
        for &node_id in preseeded_error_nodes {
            binder.type_nodes.insert(node_id, error);
        }
        let run_result = binder.run_with_imported_types_and_variance_with_cancel(
            imported_types,
            sibling_scripts,
            None,
        );
        Self::clear_pending_variance_state();
        run_result?;
        binder.finish()
    }

    fn publish_imported_alias_definition(
        &mut self,
        symbol: SymbolId,
        parameters: &[SymbolId],
        plane: TypeId,
    ) {
        self.types.declare_alias(symbol, parameters.to_vec());
        let bounds = parameters
            .iter()
            .map(|parameter| {
                super::TypeParameterBounds::new(
                    self.types.type_parameter_constraint(*parameter),
                    self.types.type_parameter_default(*parameter),
                )
            })
            .collect();
        self.types.finish_alias_bounds(symbol, bounds);
        self.types.publish_alias_template(symbol, plane);
    }

    fn install_sibling_script_globals_and_variance(
        &mut self,
        siblings: &[&SemanticModel],
        mut synthesized_origins: Option<&mut HashMap<SymbolId, SymbolOrigin>>,
    ) -> Result<(), CheckCancelled> {
        let zero_range =
            TextRange::new(crate::source::Utf16Pos::ZERO, crate::source::Utf16Pos::ZERO)
                .expect("zero range");
        let module = self.module_scope;
        let placeholder_error = self.types.error_type();
        let mut pending = Vec::new();
        for &sibling in siblings {
            self.check_cancel()?;
            let source_types = sibling.types();
            for (index, symbol) in sibling.symbols().iter().enumerate() {
                self.check_cancel()?;
                let sibling_id =
                    SymbolId::new(u32::try_from(index).expect("symbol count fits in u32"));
                let planes = sibling_module_planes(sibling, symbol, sibling_id);
                if !planes.any() {
                    continue;
                }
                let name = symbol.name().to_owned();
                let needs_value =
                    planes.value && !self.scopes[module.0 as usize].values.contains_key(&name);
                let needs_type =
                    planes.type_plane && !self.scopes[module.0 as usize].types.contains_key(&name);
                if !needs_value && !needs_type {
                    continue;
                }
                let source_params = sibling.generic_type_parameters(sibling_id);
                let variance_raw =
                    if symbol.kind() == SymbolKind::TypeAlias && !source_params.is_empty() {
                        source_types
                            .aliases
                            .get(&sibling_id)
                            .and_then(|m| m.variance_template)
                            .filter(|&vt| !matches!(source_types.get(vt), Type::Error))
                    } else {
                        None
                    };
                let value_raw = sibling.value_side_type(sibling_id);
                let skip_value = matches!(
                    source_types.get(value_raw),
                    Type::Error | Type::Any | Type::Unknown
                );
                if skip_value && variance_raw.is_none() {
                    continue;
                }
                let local_id = SymbolId::new(
                    u32::try_from(self.symbols.len()).expect("symbol count fits in u32"),
                );
                self.symbols.push(super::Symbol {
                    name: name.clone(),
                    display: None,
                    kind: SymbolKind::Import,
                    scope: module,
                    declaration: NodeId::default(),
                    range: zero_range,
                    parent: None,
                });
                self.symbol_types.push(placeholder_error);
                self.overload_signatures.push(Vec::new());
                self.type_state.push(TypeState::Done(placeholder_error));
                if needs_value && !skip_value {
                    self.scopes[module.0 as usize]
                        .values
                        .insert(name.clone(), local_id);
                }
                if needs_type {
                    self.scopes[module.0 as usize].types.insert(name, local_id);
                }
                if let Some(origins) = synthesized_origins.as_deref_mut()
                    && let Some(origin) = lookup_model_symbol_origin(sibling, sibling_id)
                {
                    origins.insert(local_id, origin);
                }
                pending.push(PendingSiblingGlobal {
                    local_id,
                    sibling,
                    sibling_id,
                    kind: symbol.kind(),
                    value_raw,
                    variance_raw,
                });
            }
        }
        if pending.is_empty() {
            return Ok(());
        }
        let mut imported_by_source = HashMap::<*const TypeTable, ImportedTypeMap>::new();
        let mut models_by_source = HashMap::<*const TypeTable, &SemanticModel>::new();
        let mut next_imported_symbol =
            u32::try_from(self.symbols.len()).expect("symbol count fits in u32");
        for entry in pending {
            self.check_cancel()?;
            let source_types = entry.sibling.types();
            let source_key = std::ptr::from_ref(source_types);
            models_by_source.entry(source_key).or_insert(entry.sibling);
            let identities = imported_by_source.entry(source_key).or_default();
            let source_params = entry.sibling.generic_type_parameters(entry.sibling_id);
            let (value_type_id, type_parameters) = self.types.import_type(
                source_types,
                entry.value_raw,
                source_params,
                identities,
                &mut next_imported_symbol,
            );
            self.symbol_types[entry.local_id.get() as usize] = value_type_id;
            self.type_state[entry.local_id.get() as usize] = TypeState::Done(value_type_id);
            if !type_parameters.is_empty() {
                self.imported_type_parameters
                    .insert(entry.local_id, type_parameters.clone());
            }
            if matches!(
                entry.kind,
                SymbolKind::Class
                    | SymbolKind::Interface
                    | SymbolKind::TypeAlias
                    | SymbolKind::Enum
            ) {
                let source_plane = entry.sibling.symbol_type(entry.sibling_id);
                let (type_id, _) = self.types.import_type(
                    source_types,
                    source_plane,
                    source_params,
                    identities,
                    &mut next_imported_symbol,
                );
                self.imported_type_planes.insert(entry.local_id, type_id);
                if entry.kind == SymbolKind::TypeAlias && !type_parameters.is_empty() {
                    self.publish_imported_alias_definition(
                        entry.local_id,
                        &type_parameters,
                        type_id,
                    );
                    if let Some(variance_raw) = entry.variance_raw {
                        let (translated_variance, _) = self.types.import_type(
                            source_types,
                            variance_raw,
                            source_params,
                            identities,
                            &mut next_imported_symbol,
                        );
                        self.types
                            .publish_alias_variance_template(entry.local_id, translated_variance);
                    }
                }
            }
        }
        self.materialize_imported_symbols(
            &mut imported_by_source,
            &models_by_source,
            &mut next_imported_symbol,
        )?;
        if let Some(origins) = synthesized_origins {
            for (&source_key, identities) in &imported_by_source {
                let source_model = models_by_source[&source_key];
                for &(source_sym, local_sym) in &identities.synthesized {
                    if let Some(origin) = lookup_model_symbol_origin(source_model, source_sym) {
                        origins.insert(local_sym, origin);
                    }
                }
            }
        }
        Ok(())
    }

    fn run_with_imported_types_and_variance_with_cancel(
        &mut self,
        imported_types: &[ImportedSymbolType<'_>],
        sibling_scripts: &[&SemanticModel],
        mut synthesized_origins: Option<&mut HashMap<SymbolId, SymbolOrigin>>,
    ) -> Result<(), CheckCancelled> {
        let statements = self.source.statements();
        let scope = self.module_scope;
        if self.is_declaration_file {
            for statement in statements {
                if !Self::is_declaration_statement(statement.data()) {
                    self.emit(
                        STATEMENT_NOT_ALLOWED_IN_AMBIENT_CONTEXT,
                        statement.range(),
                        STATEMENT_NOT_ALLOWED_IN_AMBIENT_CONTEXT_MESSAGE,
                    );
                }
            }
        }
        self.check_cancel()?;
        self.bind_statement_names_and_class_headers(statements, scope);
        self.check_cancel()?;
        self.bind_hoisted_statements(statements, scope, false, false, false);
        self.check_cancel()?;
        self.build_import_equals_targets(statements, scope);
        let mut imported_by_source = HashMap::<*const TypeTable, ImportedTypeMap>::new();
        let mut models_by_source = HashMap::<*const TypeTable, &SemanticModel>::new();
        let mut alias_cache = SourceAliasCache::default();
        let mut next_imported_symbol =
            u32::try_from(self.symbols.len()).expect("symbol count fits in u32");
        for imported in imported_types {
            self.check_cancel()?;
            let source_types = imported.source_model.types();
            let source_key = std::ptr::from_ref(source_types);
            models_by_source
                .entry(source_key)
                .or_insert(imported.source_model);
            let identities = imported_by_source.entry(source_key).or_default();
            if !imported.namespace_members.is_empty() {
                let mut members = Vec::with_capacity(imported.namespace_members.len());
                for (name, member) in &imported.namespace_members {
                    let (translated, _) = self.types.import_type(
                        source_types,
                        *member,
                        imported.type_parameters,
                        identities,
                        &mut next_imported_symbol,
                    );
                    members.push((name.to_utf8_lossy(), translated));
                }
                let constructor =
                    constructor_with_members_in(&mut self.types, imported.symbol, members, false);
                self.symbol_types[imported.symbol.get() as usize] = constructor;
                self.type_state[imported.symbol.get() as usize] = TypeState::Done(constructor);
                continue;
            }

            let (value_type_id, type_parameters) = self.types.import_type(
                source_types,
                imported.value_type_id,
                imported.type_parameters,
                identities,
                &mut next_imported_symbol,
            );
            if let Some(source_type_id) = imported.const_key_type_id {
                let (type_id, _) = self.types.import_type(
                    source_types,
                    source_type_id,
                    &[],
                    identities,
                    &mut next_imported_symbol,
                );
                self.const_key_types.insert(imported.symbol, type_id);
            }
            if !type_parameters.is_empty() {
                self.imported_type_parameters
                    .insert(imported.symbol, type_parameters);
            }
            if let Some(source_type_id) = imported.type_plane_id {
                let (type_id, _) = self.types.import_type(
                    source_types,
                    source_type_id,
                    imported.type_parameters,
                    identities,
                    &mut next_imported_symbol,
                );
                self.imported_type_planes.insert(imported.symbol, type_id);
                let cancel_ref = self.cancel.clone();
                if let Some(local_params) =
                    self.imported_type_parameters.get(&imported.symbol).cloned()
                    && let Some(alias_id) = alias_cache.find_generic_alias(
                        imported.source_model,
                        imported.type_parameters,
                        source_type_id,
                        cancel_ref.as_ref(),
                    )?
                {
                    self.publish_imported_alias_definition(imported.symbol, &local_params, type_id);
                    if let Some(variance_raw) = source_types
                        .aliases
                        .get(&alias_id)
                        .and_then(|metadata| metadata.variance_template)
                    {
                        let (translated_variance, _) = self.types.import_type(
                            source_types,
                            variance_raw,
                            imported.type_parameters,
                            identities,
                            &mut next_imported_symbol,
                        );
                        self.types
                            .publish_alias_variance_template(imported.symbol, translated_variance);
                    }
                }
            }
            self.symbol_types[imported.symbol.get() as usize] = value_type_id;
            self.type_state[imported.symbol.get() as usize] = TypeState::Done(value_type_id);
        }
        self.materialize_imported_symbols(
            &mut imported_by_source,
            &models_by_source,
            &mut next_imported_symbol,
        )?;
        if let Some(origins) = synthesized_origins.as_deref_mut() {
            for (&source_key, identities) in &imported_by_source {
                let source_model = models_by_source[&source_key];
                for &(source_sym, local_sym) in &identities.synthesized {
                    if let Some(origin) = lookup_model_symbol_origin(source_model, source_sym) {
                        origins.insert(local_sym, origin);
                    }
                }
            }
        }
        if !self.is_module {
            self.install_sibling_script_globals_and_variance(sibling_scripts, synthesized_origins)?;
        }
        self.merge_intrinsic_interface_augmentations();
        self.resolve_statement_class_bounds(statements);
        self.check_cancel()?;
        self.build_program_flow()?;
        self.resolve_statements(statements, scope);
        self.drain_pending_variance_aliases();
        self.check_cancel()?;
        self.emit_definite_assignment_uses()?;
        self.validate_pending_constraints();
        self.validate_alias_cycles();
        self.check_export_assignment_conflicts();
        Ok(())
    }

    fn enqueue_nested_conditional_alias_if_root(&self, node: &'src Ty) {
        let Some(&active_alias) = self.alias_resolution_stack.last() else {
            return;
        };
        let Some(TypeDef::Alias {
            node: alias_root, ..
        }) = self.type_defs.get(&active_alias).copied()
        else {
            return;
        };
        if alias_root.id() != node.id() || !type_node_has_nested_conditional(node) {
            return;
        }
        let entry = (alias_root.id(), alias_root.range(), active_alias);
        let inserted = PENDING_VARIANCE_ALIASES_SET.with(|set| set.borrow_mut().insert(entry));
        if inserted {
            PENDING_VARIANCE_ALIASES.with(|pending| {
                pending.borrow_mut().push(entry);
            });
        }
    }

    fn sync_deep_variance_ref_index(&self) -> Result<(), CheckCancelled> {
        let source_key = std::ptr::from_ref(self.source) as usize;
        let current_len = self.symbol_references.len();
        let start = DEEP_VARIANCE_REF_INDEX.with(|index| {
            let mut idx = index.borrow_mut();
            if idx.source_key != source_key || current_len < idx.synced_len {
                idx.source_key = source_key;
                idx.synced_len = 0;
                idx.seen.clear();
            }
            idx.synced_len
        });
        if start >= current_len {
            return Ok(());
        }
        let mut cursor = start;
        while cursor < current_len {
            self.check_cancel()?;
            let end = (cursor + 256).min(current_len);
            DEEP_VARIANCE_REF_INDEX.with(|index| {
                let mut idx = index.borrow_mut();
                idx.seen
                    .extend(self.symbol_references[cursor..end].iter().copied());
                idx.synced_len = end;
            });
            cursor = end;
        }
        Ok(())
    }

    pub(crate) fn drain_pending_variance_aliases(&mut self) {
        let has_items = PENDING_VARIANCE_ALIASES.with(|pending| !pending.borrow().is_empty());
        if !has_items || self.check_cancel().is_err() {
            return;
        }
        let Some(_guard) = DeepVarianceGuard::enter() else {
            return;
        };
        loop {
            if self.check_cancel().is_err() {
                break;
            }
            let next = PENDING_VARIANCE_ALIASES.with(|pending| {
                let mut queue = pending.borrow_mut();
                let mut idx = 0;
                while idx < queue.len() {
                    let entry @ (root_id, root_range, symbol) = queue[idx];
                    let matches_binder = matches!(
                        self.type_defs.get(&symbol).copied(),
                        Some(TypeDef::Alias { node, .. })
                            if node.id() == root_id && node.range() == root_range
                    );
                    if !matches_binder {
                        queue.swap_remove(idx);
                        PENDING_VARIANCE_ALIASES_SET.with(|set| {
                            set.borrow_mut().remove(&entry);
                        });
                        continue;
                    }
                    let done = matches!(
                        self.type_state.get(symbol.get() as usize),
                        Some(TypeState::Done(_))
                    ) && !self.alias_resolution_stack.contains(&symbol);
                    if done {
                        let removed = queue.swap_remove(idx);
                        PENDING_VARIANCE_ALIASES_SET.with(|set| {
                            set.borrow_mut().remove(&removed);
                        });
                        return Some(removed);
                    }
                    idx += 1;
                }
                None
            });
            let Some((_, _, symbol)) = next else {
                break;
            };
            if self.sync_deep_variance_ref_index().is_err() {
                break;
            }
            let Some(TypeDef::Alias { scope, node, .. }) = self.type_defs.get(&symbol).copied()
            else {
                continue;
            };
            let diagnostic_count = self.diagnostics.len();
            let pending_count = self.pending_constraint_checks.len();
            let outer_saw_conditional = self.saw_conditional_type_node;
            let deep_template =
                self.resolve_deep_variance_type(node, scope, &mut ConditionalMemo::new());
            self.saw_conditional_type_node = outer_saw_conditional;
            self.diagnostics.truncate(diagnostic_count);
            self.pending_constraint_checks.truncate(pending_count);
            if self.check_cancel().is_err() {
                break;
            }
            self.types
                .publish_alias_variance_template(symbol, deep_template);
        }
    }

    fn push_variance_tuple_rest(&self, shape: &mut TupleShape, resolved: TypeId) {
        match self.types.get(resolved).clone() {
            Type::Never => {}
            Type::Intersection(members) | Type::Union(members) => {
                for member in members {
                    self.push_variance_tuple_rest(shape, member);
                }
            }
            Type::Array(rest) => {
                if shape.rest.is_none() {
                    shape.rest = Some(rest);
                } else {
                    shape.suffix.push(rest);
                }
            }
            Type::Tuple(inner) => {
                if shape.rest.is_none() {
                    shape.required = shape.required.saturating_add(inner.required);
                    shape.prefix.extend(inner.prefix);
                    shape.rest = inner.rest;
                    shape.suffix.extend(inner.suffix);
                } else {
                    shape.suffix.extend(inner.all_element_types());
                }
            }
            _ => {
                if shape.rest.is_none() {
                    shape.prefix.push(resolved);
                } else {
                    shape.suffix.push(resolved);
                }
            }
        }
    }

    fn deep_variance_has_conditional(
        &self,
        node: &Ty,
        memo: &mut ConditionalMemo,
    ) -> Result<bool, CheckCancelled> {
        if let Some(&found) = memo.get(&node.id()) {
            return Ok(found);
        }
        self.check_cancel()?;
        #[cfg(test)]
        crate::checker::variance_tests::DEEP_CONDITIONAL_VISITS.with(|visits| {
            visits.set(visits.get() + 1);
        });
        let mut status = Ok(());
        let found = conditional_in(node, &mut |child| match self
            .deep_variance_has_conditional(child, memo)
        {
            Ok(found) => found,
            Err(err) => {
                status = Err(err);
                true
            }
        });
        status?;
        memo.insert(node.id(), found);
        Ok(found)
    }

    fn resolve_deep_variance_type(
        &mut self,
        node: &'src Ty,
        scope: ScopeId,
        memo: &mut ConditionalMemo,
    ) -> TypeId {
        if self.check_cancel().is_err()
            || PRESEEDED_VARIANCE_ERROR_NODES.with(|nodes| nodes.borrow().contains(&node.id()))
        {
            return self.types.error_type();
        }
        let Ok(has_conditional) = self.deep_variance_has_conditional(node, memo) else {
            return self.types.error_type();
        };
        if !has_conditional {
            return self
                .type_nodes
                .get(&node.id())
                .copied()
                .unwrap_or_else(|| self.resolve_type(node, scope));
        }
        match node.data() {
            TypeNode::Conditional(conditional) => {
                let true_type =
                    self.resolve_deep_variance_type(&conditional.true_type, scope, memo);
                let false_type =
                    self.resolve_deep_variance_type(&conditional.false_type, scope, memo);
                self.types.intersection(vec![true_type, false_type])
            }
            TypeNode::Parenthesized(inner) => self.resolve_deep_variance_type(inner, scope, memo),
            TypeNode::Union(members) | TypeNode::Intersection(members) => {
                let resolved: Vec<TypeId> = members
                    .iter()
                    .map(|member| self.resolve_deep_variance_type(member, scope, memo))
                    .collect();
                self.types.intersection(resolved)
            }
            TypeNode::Array(element) => {
                let element = self.resolve_deep_variance_type(element, scope, memo);
                self.types.array(element)
            }
            TypeNode::Tuple(tuple) => {
                let mut shape = TupleShape {
                    prefix: Vec::with_capacity(tuple.elements.len()),
                    required: 0,
                    rest: None,
                    suffix: Vec::new(),
                };
                for element in &tuple.elements {
                    let resolved = self.resolve_deep_variance_type(&element.type_node, scope, memo);
                    if element.rest {
                        self.push_variance_tuple_rest(&mut shape, resolved);
                    } else if shape.rest.is_some() {
                        shape.suffix.push(resolved);
                    } else {
                        if !element.optional {
                            shape.required = shape.required.saturating_add(1);
                        }
                        shape.prefix.push(resolved);
                    }
                }
                self.types.tuple_shape(shape)
            }
            TypeNode::Operator { operator, operand } => match operator {
                TypeOperator::Keyof => {
                    let resolved = self.resolve_deep_variance_type(operand, scope, memo);
                    self.types.keyof(resolved)
                }
                TypeOperator::Readonly => self.resolve_deep_variance_type(operand, scope, memo),
                TypeOperator::Unique => {
                    let _ = self.resolve_deep_variance_type(operand, scope, memo);
                    self.types.error_type()
                }
            },
            TypeNode::IndexedAccess(indexed) => {
                let object = self.resolve_deep_variance_type(&indexed.object_type, scope, memo);
                let index = self.resolve_deep_variance_type(&indexed.index_type, scope, memo);
                self.types.intern(Type::IndexedAccess { object, index })
            }
            TypeNode::Function(function) => {
                let signature = self.resolve_deep_variance_signature(function, scope, memo);
                self.types.intern(Type::Function(signature))
            }
            TypeNode::Constructor(constructor) => {
                let signature =
                    self.resolve_deep_variance_signature(&constructor.function, scope, memo);
                self.types.object_type_with_members(ObjectType {
                    properties: Vec::new(),
                    call_signatures: Vec::new(),
                    call_candidate_order: Vec::new(),
                    construct_signatures: vec![ConstructEntry {
                        signature,
                        is_abstract: constructor.is_abstract,
                    }],
                    index_signatures: Vec::new(),
                    generator_return: None,
                    intrinsic_async_iterator: false,
                    iterator_property: None,
                    async_iterator_property: None,
                })
            }
            TypeNode::Object(object) => {
                let members = self.resolve_deep_variance_members(&object.members, scope, memo);
                self.types.object_type_with_members(members)
            }
            TypeNode::Reference(reference) => {
                self.resolve_deep_variance_reference(reference, scope, node, memo)
            }
            _ => self
                .type_nodes
                .get(&node.id())
                .copied()
                .unwrap_or_else(|| self.resolve_type(node, scope)),
        }
    }

    fn resolve_deep_variance_signature(
        &mut self,
        function: &'src FunctionType,
        scope: ScopeId,
        memo: &mut ConditionalMemo,
    ) -> FunctionSignature {
        let child = self.new_scope(ScopeKind::Function, Some(scope));
        self.bind_type_parameters(function.type_parameters.as_ref(), child);
        let mut parameters = Vec::with_capacity(function.parameters.len());
        for parameter in &function.parameters {
            if self.identifier_text(&parameter.name).as_ref() == "this" {
                continue;
            }
            let type_id = self.resolve_deep_variance_type(
                &parameter.type_annotation.data().type_node,
                child,
                memo,
            );
            parameters.push(FunctionParameter::new_declared(
                self.identifier_text(&parameter.name).into_owned(),
                type_id,
                parameter.optional,
                parameter.rest,
            ));
        }
        let declared_return = self.resolve_deep_variance_type(&function.return_type, child, memo);
        let return_type = self.project_published_member_type(declared_return, false);
        let (type_parameters, type_parameter_bounds) =
            self.signature_type_parameters(function.type_parameters.as_ref(), child);
        FunctionSignature {
            type_parameters,
            type_parameter_bounds,
            parameters,
            return_type,
            declared_return: (!function.return_type_missing).then_some(declared_return),
            declaring_types: Vec::new(),
            javascript: false,
        }
    }

    fn resolve_deep_variance_members(
        &mut self,
        members: &'src [TypeMemberNode],
        scope: ScopeId,
        memo: &mut ConditionalMemo,
    ) -> ObjectType {
        let mut object = ObjectType {
            properties: Vec::new(),
            call_signatures: Vec::new(),
            call_candidate_order: Vec::new(),
            construct_signatures: Vec::new(),
            index_signatures: Vec::new(),
            generator_return: None,
            intrinsic_async_iterator: false,
            iterator_property: None,
            async_iterator_property: None,
        };
        for member in members {
            if self.check_cancel().is_err() {
                break;
            }
            match member.data() {
                TypeMember::Property(property) => {
                    if let Some(protocol) = self.intrinsic_symbol_iterator_protocol(&property.name)
                    {
                        let method = match &property.type_annotation {
                            Some(annotation) => self.resolve_deep_variance_type(
                                &annotation.data().type_node,
                                scope,
                                memo,
                            ),
                            None => self.types.any(),
                        };
                        let prop = IteratorProperty::new(method, property.optional);
                        let target = match protocol {
                            ForOfMode::Sync => &mut object.iterator_property,
                            ForOfMode::Async => &mut object.async_iterator_property,
                        };
                        *target = Some(match target.take() {
                            None => prop,
                            Some(existing) => self.merge_iterator_properties(existing, prop),
                        });
                        continue;
                    }
                    if let Some(name) = self.property_key(&property.name) {
                        let declared = property.type_annotation.is_some();
                        let type_id = match &property.type_annotation {
                            Some(annotation) => self.resolve_deep_variance_type(
                                &annotation.data().type_node,
                                scope,
                                memo,
                            ),
                            None => self.types.any(),
                        };
                        let entry = PropertyType::new(name, property.optional, type_id)
                            .with_numeric_name(Self::is_numeric_name(&property.name))
                            .with_readonly(property.readonly);
                        let entry = if declared {
                            entry.with_declared()
                        } else {
                            entry
                        };
                        object.properties.push(entry);
                    }
                }
                TypeMember::Method(method) => {
                    if let Some(protocol) = self.intrinsic_symbol_iterator_protocol(&method.name) {
                        let sig =
                            self.resolve_deep_variance_signature(&method.function, scope, memo);
                        let method_type = self.types.intern(Type::Function(sig));
                        let prop =
                            IteratorProperty::new(method_type, method.optional).with_method(true);
                        let target = match protocol {
                            ForOfMode::Sync => &mut object.iterator_property,
                            ForOfMode::Async => &mut object.async_iterator_property,
                        };
                        *target = Some(match target.take() {
                            None => prop,
                            Some(existing) => self.merge_iterator_properties(existing, prop),
                        });
                        continue;
                    }
                    if let Some(name) = self.property_key(&method.name) {
                        let sig =
                            self.resolve_deep_variance_signature(&method.function, scope, memo);
                        let type_id = self.types.intern(Type::Function(sig));
                        object.properties.push(
                            PropertyType::new(name, method.optional, type_id)
                                .with_numeric_name(Self::is_numeric_name(&method.name))
                                .with_method(true),
                        );
                    }
                }
                TypeMember::Call(call) => {
                    object
                        .call_signatures
                        .push(self.resolve_deep_variance_signature(&call.function, scope, memo));
                }
                TypeMember::Construct(construct) => {
                    object.construct_signatures.push(ConstructEntry {
                        signature: self.resolve_deep_variance_signature(
                            &construct.function.function,
                            scope,
                            memo,
                        ),
                        is_abstract: construct.function.is_abstract,
                    });
                }
                TypeMember::Index(index) => {
                    let parameters = index
                        .parameters
                        .iter()
                        .map(|parameter| {
                            let type_id = self.resolve_deep_variance_type(
                                &parameter.type_annotation.data().type_node,
                                scope,
                                memo,
                            );
                            FunctionParameter::new_declared(
                                self.identifier_text(&parameter.name).into_owned(),
                                type_id,
                                parameter.optional,
                                parameter.rest,
                            )
                        })
                        .collect();
                    let value_type = self.resolve_deep_variance_type(
                        &index.type_annotation.data().type_node,
                        scope,
                        memo,
                    );
                    object.index_signatures.push(IndexSignature {
                        readonly: index.readonly,
                        enum_reverse: false,
                        parameters,
                        value_type,
                        declaring_types: Vec::new(),
                    });
                }
                TypeMember::Missing(_) => {}
            }
        }
        object
    }

    fn resolve_deep_variance_reference(
        &mut self,
        reference: &'src TypeReference,
        scope: ScopeId,
        node: &'src Ty,
        memo: &mut ConditionalMemo,
    ) -> TypeId {
        let reference_id = node.id();
        let range = node.range();
        let explicit_arguments: Option<Vec<TypeId>> =
            reference.type_arguments.as_ref().map(|list| {
                list.arguments
                    .iter()
                    .map(|argument| self.resolve_deep_variance_type(argument, scope, memo))
                    .collect()
            });
        match &reference.name {
            EntityName::Identifier(identifier) => {
                let name = self.identifier_text(identifier);
                let Some(symbol) = self.lookup_type(scope, &name) else {
                    return self.types.error_type();
                };
                let reference_entry = (identifier.range(), symbol);
                let inserted_new = DEEP_VARIANCE_REF_INDEX
                    .with(|index| index.borrow_mut().seen.insert(reference_entry));
                if inserted_new {
                    self.symbol_references.push(reference_entry);
                    DEEP_VARIANCE_REF_INDEX.with(|index| {
                        let mut idx = index.borrow_mut();
                        if idx.synced_len + 1 == self.symbol_references.len() {
                            idx.synced_len = self.symbol_references.len();
                        }
                    });
                }
                let is_intrinsic = matches!(
                    self.symbols[symbol.get() as usize].kind,
                    SymbolKind::IntrinsicType
                );
                if name.as_ref() == "Promise" && is_intrinsic {
                    return self.promise_type(
                        explicit_arguments
                            .as_deref()
                            .and_then(|arguments| arguments.first().copied())
                            .unwrap_or_else(|| self.types.any()),
                    );
                }
                if matches!(name.as_ref(), "Array" | "ReadonlyArray" | "ArrayLike") && is_intrinsic
                {
                    return self.types.array(
                        explicit_arguments
                            .as_deref()
                            .and_then(|arguments| arguments.first().copied())
                            .unwrap_or_else(|| self.types.any()),
                    );
                }
                if matches!(name.as_ref(), "Generator" | "AsyncGenerator") && is_intrinsic {
                    let yield_type = explicit_arguments
                        .as_deref()
                        .and_then(|arguments| arguments.first().copied())
                        .unwrap_or_else(|| self.types.unknown());
                    let return_type = explicit_arguments
                        .as_deref()
                        .and_then(|arguments| arguments.get(1).copied())
                        .unwrap_or_else(|| self.types.any());
                    let next_type = explicit_arguments
                        .as_deref()
                        .and_then(|arguments| arguments.get(2).copied())
                        .unwrap_or_else(|| self.types.any());
                    let protocol = if name.as_ref() == "AsyncGenerator" {
                        ForOfMode::Async
                    } else {
                        ForOfMode::Sync
                    };
                    return self.intrinsic_generator_type(
                        yield_type,
                        return_type,
                        next_type,
                        protocol,
                    );
                }
                if matches!(
                    name.as_ref(),
                    "Iterable"
                        | "Iterator"
                        | "IterableIterator"
                        | "AsyncIterable"
                        | "AsyncIterableIterator"
                        | "AsyncIterator"
                ) && is_intrinsic
                {
                    let yield_type = explicit_arguments
                        .as_deref()
                        .and_then(|arguments| arguments.first().copied())
                        .unwrap_or_else(|| self.types.any());
                    let return_type = explicit_arguments
                        .as_deref()
                        .and_then(|arguments| arguments.get(1).copied())
                        .unwrap_or_else(|| self.types.any());
                    let next_type = explicit_arguments
                        .as_deref()
                        .and_then(|arguments| arguments.get(2).copied())
                        .unwrap_or_else(|| self.types.any());
                    return match name.as_ref() {
                        "Iterable" => self.intrinsic_iterable_type(
                            yield_type,
                            return_type,
                            next_type,
                            ForOfMode::Sync,
                        ),
                        "Iterator" => self.intrinsic_iterator_type(
                            yield_type,
                            return_type,
                            next_type,
                            ForOfMode::Sync,
                        ),
                        "IterableIterator" => self.intrinsic_iterable_iterator_type(
                            yield_type,
                            return_type,
                            next_type,
                            ForOfMode::Sync,
                        ),
                        "AsyncIterable" => self.intrinsic_iterable_type(
                            yield_type,
                            return_type,
                            next_type,
                            ForOfMode::Async,
                        ),
                        "AsyncIterator" => self.intrinsic_iterator_type(
                            yield_type,
                            return_type,
                            next_type,
                            ForOfMode::Async,
                        ),
                        "AsyncIterableIterator" => self.intrinsic_iterable_iterator_type(
                            yield_type,
                            return_type,
                            next_type,
                            ForOfMode::Async,
                        ),
                        _ => unreachable!("matched intrinsic iterator name"),
                    };
                }
                if self.types.is_record_symbol(symbol) {
                    return self.intrinsic_record_type(explicit_arguments.as_deref(), range);
                }
                if name.as_ref() == "Partial" && is_intrinsic {
                    return self.intrinsic_partial_type(explicit_arguments.as_deref(), range);
                }
                let base = self.resolve_named_type_symbol(symbol);
                self.instantiate_explicit_type_arguments(
                    symbol,
                    explicit_arguments.as_deref(),
                    base,
                    range,
                )
            }
            EntityName::Qualified { left, right } => {
                let Ok((member_scope, mut path)) = self.resolve_entity_name_scope(left, scope)
                else {
                    return self.types.error_type();
                };
                let name = self.identifier_text(right);
                let Some(symbol) = self.scopes[member_scope.0 as usize]
                    .type_binding(&name)
                    .or_else(|| {
                        let value = self.scopes[member_scope.0 as usize].value(&name)?;
                        (self.symbols[value.get() as usize].kind == SymbolKind::EnumMember)
                            .then_some(value)
                    })
                else {
                    return self.types.error_type();
                };
                path.push(symbol);
                if reference_id != NodeId::default() {
                    self.namespace_qualified_type_paths
                        .entry(reference_id)
                        .or_insert_with(|| path.into_boxed_slice());
                }
                if self.symbols[symbol.get() as usize].kind == SymbolKind::EnumMember {
                    return self.symbol_types[symbol.get() as usize];
                }
                let base = self.resolve_named_type_symbol(symbol);
                self.instantiate_explicit_type_arguments(
                    symbol,
                    explicit_arguments.as_deref(),
                    base,
                    range,
                )
            }
            EntityName::Missing(_) => self.types.error_type(),
        }
    }

    pub(super) fn scope_enclosed_in_class(&self, scope: ScopeId) -> bool {
        let mut current = Some(scope);
        while let Some(id) = current {
            let candidate = &self.scopes[id.0 as usize];
            if candidate.kind == ScopeKind::Class {
                let interface_owned = candidate.owner.is_some_and(|owner| {
                    self.symbols[owner.get() as usize].kind == SymbolKind::Interface
                });
                if !interface_owned {
                    return true;
                }
            }
            current = candidate.parent;
        }
        false
    }

    pub(super) fn strict_eval_or_arguments_code(
        &self,
        scope: ScopeId,
    ) -> Option<(DiagnosticCode, u32)> {
        if self.ambient_binding
            || self.ambient_stack.last().copied().unwrap_or(false)
            || self.is_declaration_file
        {
            return None;
        }
        if !self.scopes[scope.0 as usize].is_strict() && !self.file_has_dynamic_import {
            return None;
        }
        if self.scope_enclosed_in_class(scope) {
            return Some((EVAL_OR_ARGUMENTS_IN_CLASS, 1210));
        }
        if self.is_module {
            return Some((EVAL_OR_ARGUMENTS_IN_MODULE, 1215));
        }
        Some((EVAL_OR_ARGUMENTS_IN_STRICT_MODE, 1100))
    }

    pub(super) fn emit_strict_eval_or_arguments(
        &mut self,
        name: &str,
        scope: ScopeId,
        range: TextRange,
    ) {
        if range.start().get() == range.end().get() {
            return;
        }
        if !matches!(name, "eval" | "arguments") {
            return;
        }
        let Some((code, numeric)) = self.strict_eval_or_arguments_code(scope) else {
            return;
        };
        if !self.strict_eval_reported.insert(range) {
            return;
        }
        let message = by_u32(numeric)
            .and_then(|entry| entry.format(Args::new([name])).ok())
            .unwrap_or_else(|| format!("Invalid use of '{name}' in strict mode."));
        self.emit_with_message(code, range, message);
    }

    pub(super) fn check_function_type_parameters(
        &mut self,
        parameters: &[crate::syntax::FunctionTypeParameter],
        scope: ScopeId,
    ) {
        for parameter in parameters {
            let name = self.identifier_text(&parameter.name);
            if name.as_ref() == "this" {
                continue;
            }
            self.emit_strict_eval_or_arguments(name.as_ref(), scope, parameter.name.range());
        }
    }

    pub(super) fn check_type_member_eval_or_arguments(
        &mut self,
        member: &'src crate::syntax::TypeMemberNode,
        scope: ScopeId,
        stack: &mut Vec<&'src Ty>,
    ) {
        match member.data() {
            TypeMember::Call(call) => {
                self.check_function_type_parameters(&call.function.parameters, scope);
                stack.push(&call.function.return_type);
            }
            TypeMember::Construct(construct) => {
                self.check_function_type_parameters(&construct.function.function.parameters, scope);
                stack.push(&construct.function.function.return_type);
            }
            TypeMember::Method(method) => {
                self.check_function_type_parameters(&method.function.parameters, scope);
                stack.push(&method.function.return_type);
            }
            TypeMember::Property(property) => {
                if let Some(annotation) = &property.type_annotation {
                    stack.push(&annotation.data().type_node);
                }
            }
            TypeMember::Index(index) => {
                stack.push(&index.type_annotation.data().type_node);
                for parameter in &index.parameters {
                    stack.push(&parameter.type_annotation.data().type_node);
                }
            }
            TypeMember::Missing(_) => {}
        }
    }

    pub(super) fn check_single_type_node_eval_or_arguments(
        &mut self,
        node: &'src Ty,
        scope: ScopeId,
        stack: &mut Vec<&'src Ty>,
    ) {
        match node.data() {
            TypeNode::Function(function) => {
                self.check_function_type_parameters(&function.parameters, scope);
                stack.push(&function.return_type);
            }
            TypeNode::Constructor(constructor) => {
                self.check_function_type_parameters(&constructor.function.parameters, scope);
                stack.push(&constructor.function.return_type);
            }
            TypeNode::Object(object) => {
                for member in &object.members {
                    self.check_type_member_eval_or_arguments(member, scope, stack);
                }
            }
            TypeNode::Parenthesized(inner) => stack.push(inner),
            TypeNode::Union(members) | TypeNode::Intersection(members) => stack.extend(members),
            _ => {}
        }
    }

    pub(super) fn check_type_node_eval_or_arguments(&mut self, node: &'src Ty, scope: ScopeId) {
        self.drain_pending_variance_aliases();
        self.enqueue_nested_conditional_alias_if_root(node);
        let mut stack = vec![node];
        while let Some(current) = stack.pop() {
            self.check_single_type_node_eval_or_arguments(current, scope, &mut stack);
        }
    }
}
