use std::cell::{Cell, RefCell};

use super::{
    Binder, ConstructEntry, ForOfMode, FunctionParameter, FunctionSignature, GlobalEnvironment,
    ImportedSymbolType, IndexSignature, IteratorProperty, ObjectType, PropertyType, ScopeId,
    ScopeKind, SemanticModel, SymbolId, SymbolKind, TupleShape, Type, TypeDef, TypeId, TypeState,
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
/// `Constructor`, `Reference`, `Operator`, or `IndexedAccess`).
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
        TypeNode::Tuple(tuple) => tuple
            .elements
            .iter()
            .any(|element| type_node_has_nested_conditional(&element.type_node)),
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
        clear_pending_variance_aliases();
        let mut binder =
            Binder::with_environment_and_cancel(source, environment, is_module, options, cancel);
        let error = binder.types.error_type();
        for &node_id in preseeded_error_nodes {
            binder.type_nodes.insert(node_id, error);
        }
        let run_result = binder.run_with_imported_types_and_cancel(imported_types, sibling_scripts);
        clear_pending_variance_aliases();
        run_result?;
        binder.finish()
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

    fn resolve_deep_variance_type(&mut self, node: &'src Ty, scope: ScopeId) -> TypeId {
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
                self.types.union(&[true_type, false_type])
            }
            TypeNode::Parenthesized(inner) => self.resolve_deep_variance_type(inner, scope),
            TypeNode::Union(members) => {
                let resolved: Vec<TypeId> = members
                    .iter()
                    .map(|member| self.resolve_deep_variance_type(member, scope))
                    .collect();
                self.types.union(&resolved)
            }
            TypeNode::Intersection(members) => {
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
                        match self.types.get(resolved).clone() {
                            Type::Array(rest) => shape.rest = Some(rest),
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
                            _ => shape.rest = Some(self.types.any()),
                        }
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
                self.resolve_deep_variance_reference(reference, scope, node.range())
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
                let Ok((member_scope, _)) = self.resolve_entity_name_scope(left, scope) else {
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
