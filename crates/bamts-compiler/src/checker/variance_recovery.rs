//! Preserves diagnostics and pending constraint checks from declarations first
//! resolved during a conditional type alias's variance-template pass.

use std::collections::{HashMap, HashSet, VecDeque};
use std::ops::ControlFlow;

use bamts_cancel::CancellationToken;

use super::binder::{Binder, ImportedSymbolType};
use super::intrinsic_environment::{GlobalEnvironment, LibSet};
use super::{
    CheckCancelled, ProgramCheckOptions, SemanticModel, SymbolId, SymbolKind, UNUSED_EXPECT_ERROR,
    source_is_module,
};
use crate::diagnostic::Diagnostic;
use crate::public_ast::{
    NodeRef,
    visitor::{Visitor, visit_source_file},
};
use crate::source::TextRange;
use crate::syntax::{
    ExportDeclaration, ExportDefaultValue, FunctionType, InterfaceDeclaration, NodeId, SourceFile,
    Statement, Ty, TypeMember, TypeNode,
};

fn type_node_has_conditional(node: &Ty) -> bool {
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
        TypeNode::Function(function) => {
            function
                .parameters
                .iter()
                .any(|param| type_node_has_conditional(&param.type_annotation.data().type_node))
                || type_node_has_conditional(&function.return_type)
        }
        TypeNode::Constructor(constructor) => {
            constructor
                .function
                .parameters
                .iter()
                .any(|param| type_node_has_conditional(&param.type_annotation.data().type_node))
                || type_node_has_conditional(&constructor.function.return_type)
        }
        TypeNode::Object(object) => object.members.iter().any(|member| match member.data() {
            TypeMember::Property(property) => property
                .type_annotation
                .as_ref()
                .is_some_and(|ann| type_node_has_conditional(&ann.data().type_node)),
            TypeMember::Method(method) => {
                method
                    .function
                    .parameters
                    .iter()
                    .any(|p| type_node_has_conditional(&p.type_annotation.data().type_node))
                    || type_node_has_conditional(&method.function.return_type)
            }
            TypeMember::Call(call) => {
                call.function
                    .parameters
                    .iter()
                    .any(|p| type_node_has_conditional(&p.type_annotation.data().type_node))
                    || type_node_has_conditional(&call.function.return_type)
            }
            TypeMember::Construct(construct) => {
                construct
                    .function
                    .function
                    .parameters
                    .iter()
                    .any(|p| type_node_has_conditional(&p.type_annotation.data().type_node))
                    || type_node_has_conditional(&construct.function.function.return_type)
            }
            TypeMember::Index(index) => {
                index
                    .parameters
                    .iter()
                    .any(|p| type_node_has_conditional(&p.type_annotation.data().type_node))
                    || type_node_has_conditional(&index.type_annotation.data().type_node)
            }
            TypeMember::Missing(_) => false,
        }),
        _ => false,
    }
}

fn range_contains(outer: TextRange, inner: TextRange) -> bool {
    outer.start().get() <= inner.start().get() && inner.end().get() <= outer.end().get()
}

struct VarianceAstIndex {
    /// Leaves visited by variance-template passes inside conditional branches
    /// (`true_type` / `false_type`) of type alias declarations.
    conditional_leaves: Vec<(NodeId, TextRange)>,
    /// Declaration statement span for every `TypeAlias`, `Interface`, or
    /// `ImportEquals` declaration keyed by its `Stmt` `NodeId`.
    decl_ranges_by_node: HashMap<NodeId, TextRange>,
    /// All interface fragment spans grouped by `(container_key, interface_name)`
    /// so merged interface declarations preserve diagnostics from every fragment.
    interface_fragments_by_name: HashMap<(usize, String), Vec<TextRange>>,
    interface_container_by_first_node: HashMap<NodeId, (usize, String)>,
}

struct IndexCollector<'ast> {
    source: &'ast SourceFile,
    index: VarianceAstIndex,
    /// Stack of `(container_end_offset, container_id)` tracking active lexical blocks.
    container_stack: Vec<(usize, usize)>,
    next_container_id: usize,
}

impl<'ast> IndexCollector<'ast> {
    fn pop_finished_containers(&mut self, current_start: usize) {
        while self
            .container_stack
            .last()
            .is_some_and(|&(end, _)| end <= current_start)
        {
            self.container_stack.pop();
        }
    }

    fn push_container(&mut self, end_offset: usize) {
        let id = self.next_container_id;
        self.next_container_id += 1;
        self.container_stack.push((end_offset, id));
    }

    fn record_interface(
        &mut self,
        stmt_id: NodeId,
        stmt_range: TextRange,
        interface: &'ast InterfaceDeclaration,
    ) {
        self.index.decl_ranges_by_node.insert(stmt_id, stmt_range);
        let container = self
            .container_stack
            .last()
            .map_or(0, |&(_, container_id)| container_id);
        let name = self
            .source
            .token_text(interface.name.data().token())
            .unwrap_or("")
            .to_owned();
        let key = (container, name);
        self.index
            .interface_container_by_first_node
            .entry(stmt_id)
            .or_insert_with(|| key.clone());
        self.index
            .interface_fragments_by_name
            .entry(key)
            .or_default()
            .push(stmt_range);
    }

    fn record_direct_statement(
        &mut self,
        stmt_id: NodeId,
        stmt_range: TextRange,
        data: &'ast Statement,
    ) {
        match data {
            Statement::TypeAlias(alias) => {
                self.index.decl_ranges_by_node.insert(stmt_id, stmt_range);
                collect_variance_leaves(
                    &alias.type_node,
                    false,
                    &mut self.index.conditional_leaves,
                );
            }
            Statement::Interface(interface) => {
                self.record_interface(stmt_id, stmt_range, interface);
            }
            Statement::ImportEquals(_) => {
                self.index.decl_ranges_by_node.insert(stmt_id, stmt_range);
            }
            Statement::Export(ExportDeclaration::Default(default)) => {
                if let ExportDefaultValue::Interface(interface) = &default.value {
                    self.record_interface(stmt_id, stmt_range, interface);
                }
            }
            _ => {}
        }
    }
}

impl<'ast> Visitor<'ast> for IndexCollector<'ast> {
    type Break = ();

    fn visit(&mut self, node: NodeRef<'ast>) -> ControlFlow<Self::Break> {
        match node {
            NodeRef::Block(block) => {
                self.pop_finished_containers(block.range().start().get());
                self.push_container(block.range().end().get());
            }
            NodeRef::Statement(statement) => {
                self.pop_finished_containers(statement.range().start().get());
                if matches!(statement.data(), Statement::Block(_) | Statement::Switch(_)) {
                    self.push_container(statement.range().end().get());
                } else {
                    self.record_direct_statement(
                        statement.id(),
                        statement.range(),
                        statement.data(),
                    );
                }
            }
            _ => {}
        }
        ControlFlow::Continue(())
    }
}

fn collect_function_variance_leaves(
    function: &FunctionType,
    in_conditional: bool,
    leaves: &mut Vec<(NodeId, TextRange)>,
) {
    for parameter in &function.parameters {
        collect_variance_leaves(
            &parameter.type_annotation.data().type_node,
            in_conditional,
            leaves,
        );
    }
    collect_variance_leaves(&function.return_type, in_conditional, leaves);
}

/// Records every `Ty` node inside a conditional branch that either the shallow
/// `Binder::resolve_variance_type` or the deep composite variance pass resolves.
fn collect_variance_leaves(node: &Ty, in_conditional: bool, leaves: &mut Vec<(NodeId, TextRange)>) {
    match node.data() {
        TypeNode::Conditional(conditional) => {
            collect_variance_leaves(&conditional.true_type, true, leaves);
            collect_variance_leaves(&conditional.false_type, true, leaves);
        }
        TypeNode::Union(members) | TypeNode::Intersection(members) => {
            for member in members {
                collect_variance_leaves(member, in_conditional, leaves);
            }
        }
        TypeNode::Array(element) | TypeNode::Parenthesized(element) => {
            collect_variance_leaves(element, in_conditional, leaves);
        }
        TypeNode::Tuple(tuple) => {
            for element in &tuple.elements {
                collect_variance_leaves(&element.type_node, in_conditional, leaves);
            }
        }
        TypeNode::Operator { operand, .. } => {
            if in_conditional {
                leaves.push((node.id(), node.range()));
            }
            if !in_conditional || type_node_has_conditional(node) {
                collect_variance_leaves(operand, in_conditional, leaves);
            }
        }
        TypeNode::IndexedAccess(indexed) => {
            if in_conditional {
                leaves.push((node.id(), node.range()));
            }
            if !in_conditional || type_node_has_conditional(node) {
                collect_variance_leaves(&indexed.object_type, in_conditional, leaves);
                collect_variance_leaves(&indexed.index_type, in_conditional, leaves);
            }
        }
        TypeNode::Reference(reference) => {
            if in_conditional {
                leaves.push((node.id(), node.range()));
            }
            if (!in_conditional || type_node_has_conditional(node))
                && let Some(arguments) = &reference.type_arguments
            {
                for argument in &arguments.arguments {
                    collect_variance_leaves(argument, in_conditional, leaves);
                }
            }
        }
        TypeNode::Function(function) => {
            if in_conditional {
                leaves.push((node.id(), node.range()));
            }
            if !in_conditional || type_node_has_conditional(node) {
                collect_function_variance_leaves(function, in_conditional, leaves);
            }
        }
        TypeNode::Constructor(constructor) => {
            if in_conditional {
                leaves.push((node.id(), node.range()));
            }
            if !in_conditional || type_node_has_conditional(node) {
                collect_function_variance_leaves(&constructor.function, in_conditional, leaves);
            }
        }
        TypeNode::Object(object) => {
            if in_conditional {
                leaves.push((node.id(), node.range()));
            }
            if !in_conditional || type_node_has_conditional(node) {
                for member in &object.members {
                    match member.data() {
                        TypeMember::Property(property) => {
                            if let Some(annotation) = &property.type_annotation {
                                collect_variance_leaves(
                                    &annotation.data().type_node,
                                    in_conditional,
                                    leaves,
                                );
                            }
                        }
                        TypeMember::Method(method) => {
                            collect_function_variance_leaves(
                                &method.function,
                                in_conditional,
                                leaves,
                            );
                        }
                        TypeMember::Call(call) => {
                            collect_function_variance_leaves(
                                &call.function,
                                in_conditional,
                                leaves,
                            );
                        }
                        TypeMember::Construct(construct) => {
                            collect_function_variance_leaves(
                                &construct.function.function,
                                in_conditional,
                                leaves,
                            );
                        }
                        TypeMember::Index(index) => {
                            for parameter in &index.parameters {
                                collect_variance_leaves(
                                    &parameter.type_annotation.data().type_node,
                                    in_conditional,
                                    leaves,
                                );
                            }
                            collect_variance_leaves(
                                &index.type_annotation.data().type_node,
                                in_conditional,
                                leaves,
                            );
                        }
                        TypeMember::Missing(_) => {}
                    }
                }
            }
        }
        _ => {
            if in_conditional {
                leaves.push((node.id(), node.range()));
            }
        }
    }
}

fn declaration_ranges_for_symbol(
    model: &SemanticModel,
    index: &VarianceAstIndex,
    symbol_id: SymbolId,
) -> Vec<TextRange> {
    let symbol = model.symbol(symbol_id);
    let decl_node = symbol.declaration();
    if decl_node == NodeId::default() {
        return Vec::new();
    }
    if symbol.kind() == SymbolKind::Interface
        && let Some(key) = index.interface_container_by_first_node.get(&decl_node)
        && let Some(fragments) = index.interface_fragments_by_name.get(key)
    {
        return fragments.clone();
    }
    index
        .decl_ranges_by_node
        .get(&decl_node)
        .copied()
        .into_iter()
        .collect()
}

fn is_recoverable_type_symbol(model: &SemanticModel, symbol_id: SymbolId) -> bool {
    let symbol = model.symbol(symbol_id);
    symbol.declaration() != NodeId::default()
        && matches!(
            symbol.kind(),
            SymbolKind::TypeAlias | SymbolKind::Interface | SymbolKind::Import
        )
}

fn for_each_recoverable_ref_in_range(
    recoverable_refs: &[(usize, usize, SymbolId)],
    outer: TextRange,
    mut visit: impl FnMut(SymbolId),
) {
    let outer_start = outer.start().get();
    let outer_end = outer.end().get();
    let first = recoverable_refs.partition_point(|&(start, _, _)| start < outer_start);
    for &(start, end, symbol) in &recoverable_refs[first..] {
        if start > outer_end {
            break;
        }
        if end <= outer_end {
            visit(symbol);
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "Forwards exact environment, import, and script context when recovery runs"
)]
pub(super) fn recover_variance_swallowed_diagnostics(
    source: &SourceFile,
    model: &SemanticModel,
    diagnostics: &mut Vec<Diagnostic>,
    environment: GlobalEnvironment,
    is_module: bool,
    options: ProgramCheckOptions,
    imported_types: &[ImportedSymbolType<'_>],
    sibling_scripts: &[&SemanticModel],
    cancel: CancellationToken,
) -> Result<(), CheckCancelled> {
    cancel.check()?;
    let mut collector = IndexCollector {
        source,
        index: VarianceAstIndex {
            conditional_leaves: Vec::new(),
            decl_ranges_by_node: HashMap::new(),
            interface_fragments_by_name: HashMap::new(),
            interface_container_by_first_node: HashMap::new(),
        },
        container_stack: vec![(usize::MAX, 0)],
        next_container_id: 1,
    };
    let _ = visit_source_file(source, &mut collector);
    let index = collector.index;
    if index.conditional_leaves.is_empty() {
        return Ok(());
    }

    let references = model.symbol_references();
    let mut recoverable_refs = Vec::new();
    for (idx, &(ref_range, target_symbol)) in references.iter().enumerate() {
        if idx & 255 == 0 {
            cancel.check()?;
        }
        if is_recoverable_type_symbol(model, target_symbol) {
            recoverable_refs.push((
                ref_range.start().get(),
                ref_range.end().get(),
                target_symbol,
            ));
        }
    }
    if recoverable_refs.is_empty() {
        return Ok(());
    }
    recoverable_refs.sort_unstable_by_key(|&(start, end, _)| (start, end));

    let mut affected_symbols = HashSet::new();
    let mut queue = VecDeque::new();
    let mut preseeded_nodes = Vec::new();

    for (idx, &(leaf_id, leaf_range)) in index.conditional_leaves.iter().enumerate() {
        if idx & 255 == 0 {
            cancel.check()?;
        }
        let mut leaf_touches_declaration = false;
        for_each_recoverable_ref_in_range(&recoverable_refs, leaf_range, |target_symbol| {
            leaf_touches_declaration = true;
            if affected_symbols.insert(target_symbol) {
                queue.push_back(target_symbol);
            }
        });
        if leaf_touches_declaration {
            preseeded_nodes.push(leaf_id);
        }
    }

    if affected_symbols.is_empty() {
        return Ok(());
    }

    let mut affected_decl_ranges = Vec::new();
    while let Some(symbol_id) = queue.pop_front() {
        cancel.check()?;
        let ranges = declaration_ranges_for_symbol(model, &index, symbol_id);
        for decl_range in ranges {
            affected_decl_ranges.push(decl_range);
            for_each_recoverable_ref_in_range(&recoverable_refs, decl_range, |next_symbol| {
                if affected_symbols.insert(next_symbol) {
                    queue.push_back(next_symbol);
                }
            });
        }
    }

    if affected_decl_ranges.is_empty() {
        return Ok(());
    }

    let (_, shadow_diagnostics) = Binder::bind_source_with_preseeded_error_nodes(
        source,
        environment,
        is_module,
        options,
        imported_types,
        sibling_scripts,
        &preseeded_nodes,
        cancel,
    )?;

    // Drop any false unused `@ts-expect-error` emitted only because the
    // variance pass truncated a diagnostic that consumed the directive.
    diagnostics
        .retain(|diag| diag.code() != UNUSED_EXPECT_ERROR || shadow_diagnostics.contains(diag));

    let mut added = false;
    for diag in shadow_diagnostics {
        if affected_decl_ranges
            .iter()
            .any(|&decl_range| range_contains(decl_range, diag.range()))
            && !diagnostics.contains(&diag)
        {
            diagnostics.push(diag);
            added = true;
        }
    }
    if added {
        diagnostics.sort_by_key(|diag| (diag.range().start().get(), diag.range().end().get()));
    }
    Ok(())
}

pub(super) fn recover_single_source_variance_diagnostics(
    source: &SourceFile,
    model: &SemanticModel,
    diagnostics: &mut Vec<Diagnostic>,
    cancel: CancellationToken,
) -> Result<(), CheckCancelled> {
    recover_variance_swallowed_diagnostics(
        source,
        model,
        diagnostics,
        GlobalEnvironment::standard(LibSet::ALL),
        source_is_module(source),
        ProgramCheckOptions::standard(),
        &[],
        &[],
        cancel,
    )
}
