use std::cell::{Cell, RefCell};
use std::collections::{HashMap, HashSet};

use super::{
    Binder, ConstructEntry, ForOfMode, FunctionParameter, FunctionSignature, GlobalEnvironment,
    ImportedSymbolType, ImportedTypeMap, IndexSignature, IteratorProperty, ObjectType,
    PropertyType, STATEMENT_NOT_ALLOWED_IN_AMBIENT_CONTEXT,
    STATEMENT_NOT_ALLOWED_IN_AMBIENT_CONTEXT_MESSAGE, ScopeId, ScopeKind, SemanticModel, SymbolId,
    SymbolKind, TupleShape, Type, TypeDef, TypeId, TypeState, TypeTable,
    constructor_with_members_in, source_is_module,
};
use crate::checker::diagnostic_messages::{Args, by_u32};
use crate::checker::{
    CheckCancelled, EVAL_OR_ARGUMENTS_IN_CLASS, EVAL_OR_ARGUMENTS_IN_MODULE,
    EVAL_OR_ARGUMENTS_IN_STRICT_MODE, ProgramCheckOptions,
};
use crate::diagnostic::{Diagnostic, DiagnosticCode};
use crate::source::TextRange;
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

pub(crate) fn type_node_has_conditional(node: &Ty) -> bool {
    match node.data() {
        TypeNode::Conditional(_) => true,
        TypeNode::Parenthesized(inner) | TypeNode::Array(inner) => type_node_has_conditional(inner),
        TypeNode::Operator { operand, .. } => type_node_has_conditional(operand),
        TypeNode::Union(members) | TypeNode::Intersection(members) => {
            members.iter().any(type_node_has_conditional)
        }
        TypeNode::Tuple(tuple) => tuple
            .elements
            .iter()
            .any(|element| type_node_has_conditional(&element.type_node)),
        TypeNode::IndexedAccess(indexed) => {
            type_node_has_conditional(&indexed.object_type)
                || type_node_has_conditional(&indexed.index_type)
        }
        TypeNode::Reference(reference) => reference
            .type_arguments
            .as_ref()
            .is_some_and(|list| list.arguments.iter().any(type_node_has_conditional)),
        TypeNode::Function(function) => function_type_has_conditional(function),
        TypeNode::Constructor(constructor) => function_type_has_conditional(&constructor.function),
        TypeNode::Object(object) => object.members.iter().any(type_member_has_conditional),
        _ => false,
    }
}

fn function_type_has_conditional(function: &FunctionType) -> bool {
    function
        .parameters
        .iter()
        .any(|parameter| type_node_has_conditional(&parameter.type_annotation.data().type_node))
        || type_node_has_conditional(&function.return_type)
}

fn type_member_has_conditional(member: &TypeMemberNode) -> bool {
    match member.data() {
        TypeMember::Property(property) => property
            .type_annotation
            .as_ref()
            .is_some_and(|annotation| type_node_has_conditional(&annotation.data().type_node)),
        TypeMember::Method(method) => function_type_has_conditional(&method.function),
        TypeMember::Call(call) => function_type_has_conditional(&call.function),
        TypeMember::Construct(construct) => {
            function_type_has_conditional(&construct.function.function)
        }
        TypeMember::Index(index) => {
            index
                .parameters
                .iter()
                .any(|param| type_node_has_conditional(&param.type_annotation.data().type_node))
                || type_node_has_conditional(&index.type_annotation.data().type_node)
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

struct TransitiveTypeFingerprinter<'a> {
    model: &'a SemanticModel,
    cancel: &'a bamts_cancel::CancellationToken,
    hash: u128,
    steps: usize,
    seen_types: HashMap<TypeId, u32>,
    seen_symbols: HashMap<SymbolId, u32>,
}

impl<'a> TransitiveTypeFingerprinter<'a> {
    fn new(model: &'a SemanticModel, cancel: &'a bamts_cancel::CancellationToken) -> Self {
        Self {
            model,
            cancel,
            hash: FNV128_OFFSET,
            steps: 0,
            seen_types: HashMap::new(),
            seen_symbols: HashMap::new(),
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
        self.hash ^= u128::from(byte);
        self.hash = self.hash.wrapping_mul(FNV128_PRIME);
    }

    fn feed_bool(&mut self, flag: bool) {
        self.feed_byte(u8::from(flag));
    }

    fn feed_u32(&mut self, value: u32) {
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
        value.hash(&mut FnvAdapter(&mut self.hash));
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

    fn visit_bounds(
        &mut self,
        bounds: &[super::TypeParameterBounds],
    ) -> Result<(), CheckCancelled> {
        self.feed_usize(bounds.len());
        for bound in bounds {
            self.visit_opt_type(bound.constraint())?;
            self.visit_opt_type(bound.default())?;
        }
        Ok(())
    }

    fn visit_signature(&mut self, sig: &FunctionSignature) -> Result<(), CheckCancelled> {
        self.poll()?;
        self.feed_usize(sig.type_parameters().len());
        for &param in sig.type_parameters() {
            self.visit_symbol(param)?;
        }
        self.visit_bounds(sig.type_parameter_bounds())?;
        self.feed_usize(sig.parameters().len());
        for param in sig.parameters() {
            self.feed_str(param.name());
            self.feed_bool(param.optional());
            self.feed_bool(param.rest());
            self.feed_bool(param.declared());
            self.visit_type(param.type_id())?;
        }
        self.visit_type(sig.return_type())?;
        self.visit_opt_type(sig.declared_return())?;
        self.feed_bool(sig.javascript());
        Ok(())
    }

    fn visit_symbol(&mut self, symbol: SymbolId) -> Result<(), CheckCancelled> {
        self.poll()?;
        if let Some(&canonical) = self.seen_symbols.get(&symbol) {
            self.feed_byte(0xA0);
            self.feed_u32(canonical);
            return Ok(());
        }
        let canonical =
            u32::try_from(self.seen_symbols.len()).expect("visited symbol count fits in u32");
        self.seen_symbols.insert(symbol, canonical);
        self.feed_byte(0xA1);
        self.feed_u32(canonical);

        let symbols = self.model.symbols();
        if let Some(sym_data) = symbols.get(symbol.get() as usize) {
            self.feed_byte(1);
            self.feed_str(sym_data.name());
            self.feed_str(sym_data.display_name().unwrap_or(""));
            self.feed_hash(&sym_data.kind());
        } else {
            self.feed_byte(0);
        }

        let types = self.model.types();
        self.visit_opt_type(types.type_parameter_constraint(symbol))?;
        self.visit_opt_type(types.type_parameter_default(symbol))?;

        if let Some(alias) = types.aliases.get(&symbol) {
            self.feed_byte(1);
            self.feed_bool(alias.bounds_ready);
            self.feed_usize(alias.parameters.len());
            for &param in &alias.parameters {
                self.visit_symbol(param)?;
            }
            self.visit_bounds(&alias.bounds)?;
            self.visit_opt_type(alias.template)?;
            self.visit_opt_type(alias.variance_template)?;
        } else {
            self.feed_byte(0);
        }

        if let Some(class) = types.classes.get(&symbol) {
            self.feed_byte(1);
            self.feed_bool(class.bounds_ready);
            self.feed_usize(class.parameters.len());
            for &param in &class.parameters {
                self.visit_symbol(param)?;
            }
            self.visit_bounds(&class.bounds)?;
            if let Some(tpl) = &class.template {
                self.feed_byte(1);
                self.feed_u32(tpl.revision);
                self.feed_bool(matches!(tpl.state, super::ClassState::Final));
                self.visit_type(tpl.raw)?;
            } else {
                self.feed_byte(0);
            }
            if let Some(base) = class.base {
                self.feed_byte(1);
                self.visit_symbol(base)?;
            } else {
                self.feed_byte(0);
            }
        } else {
            self.feed_byte(0);
        }

        self.visit_opt_type(types.interface_structures.get(&symbol).copied())?;
        Ok(())
    }

    fn visit_type(&mut self, type_id: TypeId) -> Result<(), CheckCancelled> {
        self.poll()?;
        if let Some(&canonical) = self.seen_types.get(&type_id) {
            self.feed_byte(0xB0);
            self.feed_u32(canonical);
            return Ok(());
        }
        let canonical =
            u32::try_from(self.seen_types.len()).expect("visited type count fits in u32");
        self.seen_types.insert(type_id, canonical);
        self.feed_byte(0xB1);
        self.feed_u32(canonical);

        match self.model.types().get(type_id) {
            Type::Error => self.feed_byte(1),
            Type::Any => self.feed_byte(2),
            Type::Unknown => self.feed_byte(3),
            Type::Never => self.feed_byte(4),
            Type::Void => self.feed_byte(5),
            Type::Null => self.feed_byte(6),
            Type::Undefined => self.feed_byte(7),
            Type::Boolean => self.feed_byte(8),
            Type::Number => self.feed_byte(9),
            Type::BigInt => self.feed_byte(10),
            Type::String => self.feed_byte(11),
            Type::Symbol => self.feed_byte(12),
            Type::Object => self.feed_byte(13),
            Type::BooleanLiteral(v) => {
                self.feed_byte(14);
                self.feed_bool(*v);
            }
            Type::NumberLiteral(v) => {
                self.feed_byte(15);
                self.feed_str(v);
            }
            Type::StringLiteral(v) => {
                self.feed_byte(16);
                self.feed_ecma_str(v);
            }
            Type::BigIntLiteral(v) => {
                self.feed_byte(17);
                self.feed_str(v);
            }
            Type::Array(elem) => {
                self.feed_byte(18);
                self.visit_type(*elem)?;
            }
            Type::Tuple(shape) => {
                self.feed_byte(19);
                self.feed_u32(shape.required);
                self.feed_usize(shape.prefix.len());
                for &item in &shape.prefix {
                    self.visit_type(item)?;
                }
                self.visit_opt_type(shape.rest)?;
                self.feed_usize(shape.suffix.len());
                for &item in &shape.suffix {
                    self.visit_type(item)?;
                }
            }
            Type::Union(members) => {
                self.feed_byte(20);
                self.feed_usize(members.len());
                for &member in members {
                    self.visit_type(member)?;
                }
            }
            Type::Intersection(members) => {
                self.feed_byte(21);
                self.feed_usize(members.len());
                for &member in members {
                    self.visit_type(member)?;
                }
            }
            Type::ObjectType(object) => {
                self.feed_byte(22);
                self.feed_usize(object.properties.len());
                for prop in &object.properties {
                    self.feed_str(prop.name());
                    self.feed_bool(prop.optional());
                    self.feed_bool(prop.readonly());
                    self.feed_bool(prop.getter_only());
                    self.feed_bool(prop.accessor());
                    self.feed_bool(prop.declared());
                    self.feed_bool(prop.is_method());
                    self.feed_hash(&prop.access());
                    self.visit_type(prop.type_id())?;
                }
                self.feed_usize(object.call_signatures.len());
                for sig in &object.call_signatures {
                    self.visit_signature(sig)?;
                }
                self.feed_usize(object.construct_signatures.len());
                for entry in &object.construct_signatures {
                    self.feed_bool(entry.is_abstract);
                    self.visit_signature(&entry.signature)?;
                }
                self.feed_usize(object.index_signatures.len());
                for idx_sig in &object.index_signatures {
                    self.feed_bool(idx_sig.readonly);
                    self.feed_bool(idx_sig.enum_reverse);
                    self.feed_usize(idx_sig.parameters.len());
                    for param in &idx_sig.parameters {
                        self.feed_str(param.name());
                        self.visit_type(param.type_id())?;
                    }
                    self.visit_type(idx_sig.value_type)?;
                }
                self.visit_opt_type(object.generator_return)?;
                self.feed_bool(object.intrinsic_async_iterator);
                for iter_prop in [&object.iterator_property, &object.async_iterator_property] {
                    if let Some(p) = iter_prop {
                        self.feed_byte(1);
                        self.feed_bool(p.optional());
                        self.feed_bool(p.is_method());
                        self.visit_type(p.type_id())?;
                    } else {
                        self.feed_byte(0);
                    }
                }
            }
            Type::Function(sig) => {
                self.feed_byte(23);
                self.visit_signature(sig)?;
            }
            Type::Named(sym) => {
                self.feed_byte(24);
                self.visit_symbol(*sym)?;
            }
            Type::AppliedClass { symbol, arguments } => {
                self.feed_byte(25);
                self.visit_symbol(*symbol)?;
                self.feed_usize(arguments.len());
                for &arg in arguments {
                    self.visit_type(arg)?;
                }
            }
            Type::AppliedAlias { symbol, arguments } => {
                self.feed_byte(26);
                self.visit_symbol(*symbol)?;
                self.feed_usize(arguments.len());
                for &arg in arguments {
                    self.visit_type(arg)?;
                }
            }
            Type::NumericEnum(sym) => {
                self.feed_byte(27);
                self.visit_symbol(*sym)?;
            }
            Type::EnumMember {
                enum_symbol,
                member_symbol,
                string_value,
            } => {
                self.feed_byte(28);
                self.visit_symbol(*enum_symbol)?;
                self.visit_symbol(*member_symbol)?;
                if let Some(val) = string_value {
                    self.feed_byte(1);
                    self.feed_ecma_str(val);
                } else {
                    self.feed_byte(0);
                }
            }
            Type::Keyof(inner) => {
                self.feed_byte(29);
                self.visit_type(*inner)?;
            }
            Type::IndexedAccess { object, index } => {
                self.feed_byte(30);
                self.visit_type(*object)?;
                self.visit_type(*index)?;
            }
            Type::Record {
                key,
                value,
                optional_value,
            } => {
                self.feed_byte(31);
                self.visit_type(*key)?;
                self.visit_type(*value)?;
                self.visit_opt_type(*optional_value)?;
            }
            Type::This { owner, constraint } => {
                self.feed_byte(32);
                self.visit_symbol(*owner)?;
                self.visit_type(*constraint)?;
            }
            Type::ConstructorType {
                symbol,
                arguments,
                structural,
                ..
            } => {
                self.feed_byte(33);
                self.visit_symbol(*symbol)?;
                self.feed_usize(arguments.len());
                for &arg in arguments {
                    self.visit_type(arg)?;
                }
                self.visit_type(*structural)?;
            }
            Type::TypeQuery {
                name,
                arguments,
                target,
            } => {
                self.feed_byte(34);
                self.feed_str(name);
                self.feed_usize(arguments.len());
                for &arg in arguments {
                    self.visit_type(arg)?;
                }
                self.visit_type(*target)?;
            }
        }
        Ok(())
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
    sibling_cache: HashMap<*const TypeTable, u128>,
}

impl FingerprintCache {
    pub(crate) fn imported_binding_fingerprint(
        &mut self,
        item: &ImportedSymbolType<'_>,
        cancel: &bamts_cancel::CancellationToken,
    ) -> Result<u128, CheckCancelled> {
        let mut fp = TransitiveTypeFingerprinter::new(item.source_model, cancel);
        fp.visit_type(item.value_type_id)?;
        fp.feed_usize(item.type_parameters.len());
        for &param in item.type_parameters {
            fp.visit_symbol(param)?;
        }
        fp.visit_opt_type(item.type_plane_id)?;
        if let Some(plane_id) = item.type_plane_id
            && let Some(alias_id) = self.alias_cache.find_generic_alias(
                item.source_model,
                item.type_parameters,
                plane_id,
                Some(cancel),
            )?
        {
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
        Ok(fp.hash)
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
        let mut fp = TransitiveTypeFingerprinter::new(sibling, cancel);
        let sibling_scope = sibling.module_scope();
        for (index, symbol) in sibling.symbols().iter().enumerate() {
            fp.poll()?;
            if symbol.scope() != sibling_scope
                || symbol.parent().is_some()
                || symbol.kind() == SymbolKind::Import
            {
                continue;
            }
            let sibling_id = SymbolId::new(u32::try_from(index).expect("symbol count fits in u32"));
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
        let hash = fp.hash;
        self.sibling_cache.insert(key, hash);
        Ok(hash)
    }
}

impl<'src> Binder<'src> {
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
        let mut binder =
            Binder::with_environment_and_cancel(source, environment, is_module, options, cancel);
        let run_result = binder
            .run_with_imported_types_and_variance_with_cancel(imported_types, sibling_scripts);
        Self::clear_pending_variance_state();
        run_result?;
        binder.finish()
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
        let run_result = binder
            .run_with_imported_types_and_variance_with_cancel(imported_types, sibling_scripts);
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
    ) -> Result<(), CheckCancelled> {
        let zero_range =
            TextRange::new(crate::source::Utf16Pos::ZERO, crate::source::Utf16Pos::ZERO)
                .expect("zero range");
        let module = self.module_scope;
        let placeholder_error = self.types.error_type();
        let mut pending = Vec::new();
        for &sibling in siblings {
            self.check_cancel()?;
            let sibling_scope = sibling.module_scope();
            let source_types = sibling.types();
            for (index, symbol) in sibling.symbols().iter().enumerate() {
                self.check_cancel()?;
                if symbol.scope() != sibling_scope
                    || symbol.parent().is_some()
                    || symbol.kind() == SymbolKind::Import
                {
                    continue;
                }
                let sibling_id =
                    SymbolId::new(u32::try_from(index).expect("symbol count fits in u32"));
                let name = symbol.name().to_owned();
                let occupies_value = symbol.kind().occupies_value();
                let occupies_type = symbol.kind().occupies_type();
                let has_value =
                    !occupies_value || self.scopes[module.0 as usize].values.contains_key(&name);
                let has_type =
                    !occupies_type || self.scopes[module.0 as usize].types.contains_key(&name);
                if has_value && has_type {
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
                if !has_value && !skip_value {
                    self.scopes[module.0 as usize]
                        .values
                        .insert(name.clone(), local_id);
                }
                if !has_type {
                    self.scopes[module.0 as usize].types.insert(name, local_id);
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
        Ok(())
    }

    fn run_with_imported_types_and_variance_with_cancel(
        &mut self,
        imported_types: &[ImportedSymbolType<'_>],
        sibling_scripts: &[&SemanticModel],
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
        if !self.is_module {
            self.install_sibling_script_globals_and_variance(sibling_scripts)?;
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
            let deep_template = self.resolve_deep_variance_type(node, scope);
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

    fn resolve_deep_variance_type(&mut self, node: &'src Ty, scope: ScopeId) -> TypeId {
        if self.check_cancel().is_err()
            || PRESEEDED_VARIANCE_ERROR_NODES.with(|nodes| nodes.borrow().contains(&node.id()))
        {
            return self.types.error_type();
        }
        if let Some(&preseeded) = self.type_nodes.get(&node.id())
            && matches!(self.types.get(preseeded), Type::Error)
            && !matches!(node.data(), TypeNode::Conditional(_))
            && !type_node_has_conditional(node)
        {
            return preseeded;
        }
        if !type_node_has_conditional(node) {
            return self
                .type_nodes
                .get(&node.id())
                .copied()
                .unwrap_or_else(|| self.resolve_type(node, scope));
        }
        match node.data() {
            TypeNode::Conditional(conditional) => {
                let true_type = self.resolve_deep_variance_type(&conditional.true_type, scope);
                let false_type = self.resolve_deep_variance_type(&conditional.false_type, scope);
                self.types.intersection(vec![true_type, false_type])
            }
            TypeNode::Parenthesized(inner) => self.resolve_deep_variance_type(inner, scope),
            TypeNode::Union(members) | TypeNode::Intersection(members) => {
                let resolved: Vec<TypeId> = members
                    .iter()
                    .map(|member| self.resolve_deep_variance_type(member, scope))
                    .collect();
                self.types.intersection(resolved)
            }
            TypeNode::Array(element) => {
                let element = self.resolve_deep_variance_type(element, scope);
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
                    let resolved = self.resolve_deep_variance_type(&element.type_node, scope);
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
                    let resolved = self.resolve_deep_variance_type(operand, scope);
                    self.types.keyof(resolved)
                }
                TypeOperator::Readonly => self.resolve_deep_variance_type(operand, scope),
                TypeOperator::Unique => {
                    let _ = self.resolve_deep_variance_type(operand, scope);
                    self.types.error_type()
                }
            },
            TypeNode::IndexedAccess(indexed) => {
                let object = self.resolve_deep_variance_type(&indexed.object_type, scope);
                let index = self.resolve_deep_variance_type(&indexed.index_type, scope);
                self.types.intern(Type::IndexedAccess { object, index })
            }
            TypeNode::Function(function) => {
                let signature = self.resolve_deep_variance_signature(function, scope);
                self.types.intern(Type::Function(signature))
            }
            TypeNode::Constructor(constructor) => {
                let signature = self.resolve_deep_variance_signature(&constructor.function, scope);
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
                let members = self.resolve_deep_variance_members(&object.members, scope);
                self.types.object_type_with_members(members)
            }
            TypeNode::Reference(reference) => {
                self.resolve_deep_variance_reference(reference, scope, node.id(), node.range())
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
    ) -> FunctionSignature {
        let child = self.new_scope(ScopeKind::Function, Some(scope));
        self.bind_type_parameters(function.type_parameters.as_ref(), child);
        let mut parameters = Vec::with_capacity(function.parameters.len());
        for parameter in &function.parameters {
            if self.identifier_text(&parameter.name).as_ref() == "this" {
                continue;
            }
            let type_id =
                self.resolve_deep_variance_type(&parameter.type_annotation.data().type_node, child);
            parameters.push(FunctionParameter::new_declared(
                self.identifier_text(&parameter.name).into_owned(),
                type_id,
                parameter.optional,
                parameter.rest,
            ));
        }
        let declared_return = self.resolve_deep_variance_type(&function.return_type, child);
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
                            Some(annotation) => {
                                self.resolve_deep_variance_type(&annotation.data().type_node, scope)
                            }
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
                            Some(annotation) => {
                                self.resolve_deep_variance_type(&annotation.data().type_node, scope)
                            }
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
                        let sig = self.resolve_deep_variance_signature(&method.function, scope);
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
                        let sig = self.resolve_deep_variance_signature(&method.function, scope);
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
                        .push(self.resolve_deep_variance_signature(&call.function, scope));
                }
                TypeMember::Construct(construct) => {
                    object.construct_signatures.push(ConstructEntry {
                        signature: self
                            .resolve_deep_variance_signature(&construct.function.function, scope),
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
                            );
                            FunctionParameter::new_declared(
                                self.identifier_text(&parameter.name).into_owned(),
                                type_id,
                                parameter.optional,
                                parameter.rest,
                            )
                        })
                        .collect();
                    let value_type = self
                        .resolve_deep_variance_type(&index.type_annotation.data().type_node, scope);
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
        reference_id: NodeId,
        range: TextRange,
    ) -> TypeId {
        let explicit_arguments: Option<Vec<TypeId>> =
            reference.type_arguments.as_ref().map(|list| {
                list.arguments
                    .iter()
                    .map(|argument| self.resolve_deep_variance_type(argument, scope))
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
