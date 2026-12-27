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

thread_local! {
    static PENDING_VARIANCE_ALIASES: RefCell<Vec<(NodeId, TextRange, SymbolId)>> =
        const { RefCell::new(Vec::new()) };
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

impl<'src> Binder<'src> {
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

    fn install_sibling_script_variance_templates(
        &mut self,
        siblings: &[&SemanticModel],
    ) -> Result<(), CheckCancelled> {
        let mut imported_by_source = HashMap::<*const TypeTable, ImportedTypeMap>::new();
        let mut models_by_source = HashMap::<*const TypeTable, &SemanticModel>::new();
        let mut next_imported_symbol =
            u32::try_from(self.symbols.len()).expect("symbol count fits in u32");
        let module = self.module_scope;
        for &sibling in siblings {
            self.check_cancel()?;
            let sibling_scope = sibling.module_scope();
            let source_types = sibling.types();
            let source_key = std::ptr::from_ref(source_types);
            models_by_source.entry(source_key).or_insert(sibling);
            for (index, symbol) in sibling.symbols().iter().enumerate() {
                self.check_cancel()?;
                if symbol.scope() != sibling_scope
                    || symbol.parent().is_some()
                    || symbol.kind() != SymbolKind::TypeAlias
                {
                    continue;
                }
                let sibling_id =
                    SymbolId::new(u32::try_from(index).expect("symbol count fits in u32"));
                let source_params = sibling.generic_type_parameters(sibling_id);
                if source_params.is_empty() {
                    continue;
                }
                let Some(variance_raw) = source_types
                    .aliases
                    .get(&sibling_id)
                    .and_then(|m| m.variance_template)
                else {
                    continue;
                };
                if matches!(source_types.get(variance_raw), Type::Error) {
                    continue;
                }
                let name = symbol.name().to_owned();
                let local_id =
                    if let Some(&existing_id) = self.scopes[module.0 as usize].types.get(&name) {
                        if self.symbols[existing_id.get() as usize].kind() != SymbolKind::Import {
                            continue;
                        }
                        existing_id
                    } else {
                        let identities = imported_by_source.entry(source_key).or_default();
                        let (value_type_id, type_parameters) = self.types.import_type(
                            source_types,
                            sibling.value_side_type(sibling_id),
                            source_params,
                            identities,
                            &mut next_imported_symbol,
                        );
                        let (type_id, _) = self.types.import_type(
                            source_types,
                            sibling.symbol_type(sibling_id),
                            source_params,
                            identities,
                            &mut next_imported_symbol,
                        );
                        let id = SymbolId::new(next_imported_symbol);
                        next_imported_symbol = next_imported_symbol
                            .checked_add(1)
                            .expect("symbol count fits in u32");
                        self.materialize_imported_symbols(
                            &mut imported_by_source,
                            &models_by_source,
                            &mut id.get().clone(),
                        )?;
                        let actual_id = SymbolId::new(
                            u32::try_from(self.symbols.len()).expect("symbol count fits in u32"),
                        );
                        debug_assert_eq!(actual_id, id);
                        self.symbols.push(super::Symbol {
                            name: name.clone(),
                            display: None,
                            kind: SymbolKind::Import,
                            scope: module,
                            declaration: NodeId::default(),
                            range: TextRange::new(
                                crate::source::Utf16Pos::ZERO,
                                crate::source::Utf16Pos::ZERO,
                            )
                            .expect("zero range"),
                            parent: None,
                        });
                        self.symbol_types.push(value_type_id);
                        self.overload_signatures.push(Vec::new());
                        self.type_state.push(TypeState::Done(value_type_id));
                        if !type_parameters.is_empty() {
                            self.imported_type_parameters.insert(id, type_parameters);
                        }
                        self.imported_type_planes.insert(id, type_id);
                        self.install_imported_alias_plane(
                            id,
                            sibling,
                            source_params,
                            sibling.symbol_type(sibling_id),
                            type_id,
                        );
                        self.scopes[module.0 as usize].types.insert(name, id);
                        id
                    };
                if self
                    .types
                    .aliases
                    .get(&local_id)
                    .is_none_or(|m| m.variance_template.is_some())
                {
                    continue;
                }
                let Some(local_params) = self.imported_type_parameters.get(&local_id).cloned()
                else {
                    continue;
                };
                if local_params.len() != source_params.len() {
                    continue;
                }
                let identities = imported_by_source.entry(source_key).or_default();
                for (&src_p, &dst_p) in source_params.iter().zip(local_params.iter()) {
                    identities.symbols.insert(src_p, dst_p);
                }
                let (translated_variance, _) = self.types.import_type(
                    source_types,
                    variance_raw,
                    source_params,
                    identities,
                    &mut next_imported_symbol,
                );
                self.types
                    .publish_alias_variance_template(local_id, translated_variance);
                self.materialize_imported_symbols(
                    &mut imported_by_source,
                    &models_by_source,
                    &mut next_imported_symbol,
                )?;
            }
        }
        Ok(())
    }

    fn install_imported_alias_variance_template(
        &mut self,
        symbol: SymbolId,
        source_model: &SemanticModel,
        source_parameters: &[SymbolId],
        source_plane: TypeId,
        identities: &mut ImportedTypeMap,
        next_imported_symbol: &mut u32,
    ) {
        if !self.imported_type_parameters.contains_key(&symbol) {
            return;
        }
        let Some(candidate_id) =
            source_model
                .symbols()
                .iter()
                .enumerate()
                .find_map(|(index, candidate)| {
                    let candidate_id =
                        SymbolId::new(u32::try_from(index).expect("symbol count fits in u32"));
                    (candidate.kind() == SymbolKind::TypeAlias
                        && source_model.generic_type_parameters(candidate_id) == source_parameters
                        && source_model.symbol_type(candidate_id) == source_plane)
                        .then_some(candidate_id)
                })
        else {
            return;
        };
        let Some(variance_raw) = source_model
            .types()
            .aliases
            .get(&candidate_id)
            .and_then(|metadata| metadata.variance_template)
        else {
            return;
        };
        let (translated_variance, _) = self.types.import_type(
            source_model.types(),
            variance_raw,
            source_parameters,
            identities,
            next_imported_symbol,
        );
        self.types
            .publish_alias_variance_template(symbol, translated_variance);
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
                self.install_imported_alias_plane(
                    imported.symbol,
                    imported.source_model,
                    imported.type_parameters,
                    source_type_id,
                    type_id,
                );
                self.install_imported_alias_variance_template(
                    imported.symbol,
                    imported.source_model,
                    imported.type_parameters,
                    source_type_id,
                    identities,
                    &mut next_imported_symbol,
                );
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
            self.install_sibling_script_globals(sibling_scripts)?;
            self.install_sibling_script_variance_templates(sibling_scripts)?;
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
        PENDING_VARIANCE_ALIASES.with(|pending| {
            let mut queue = pending.borrow_mut();
            if !queue.contains(&entry) {
                queue.push(entry);
            }
        });
    }

    pub(crate) fn drain_pending_variance_aliases(&mut self) {
        let has_items = PENDING_VARIANCE_ALIASES.with(|pending| !pending.borrow().is_empty());
        if !has_items {
            return;
        }
        let Some(_guard) = DeepVarianceGuard::enter() else {
            return;
        };
        loop {
            let next = PENDING_VARIANCE_ALIASES.with(|pending| {
                let mut queue = pending.borrow_mut();
                let mut idx = 0;
                while idx < queue.len() {
                    let (root_id, root_range, symbol) = queue[idx];
                    let matches_binder = matches!(
                        self.type_defs.get(&symbol).copied(),
                        Some(TypeDef::Alias { node, .. })
                            if node.id() == root_id && node.range() == root_range
                    );
                    if !matches_binder {
                        queue.swap_remove(idx);
                        continue;
                    }
                    let done = matches!(
                        self.type_state.get(symbol.get() as usize),
                        Some(TypeState::Done(_))
                    ) && !self.alias_resolution_stack.contains(&symbol);
                    if done {
                        return Some(queue.swap_remove(idx));
                    }
                    idx += 1;
                }
                None
            });
            let Some((_, _, symbol)) = next else {
                break;
            };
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
        if PRESEEDED_VARIANCE_ERROR_NODES.with(|nodes| nodes.borrow().contains(&node.id())) {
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
                if !self.symbol_references.contains(&reference_entry) {
                    self.symbol_references.push(reference_entry);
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
