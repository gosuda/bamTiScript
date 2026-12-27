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
    ExportDeclaration, ExportNamedDeclaration, NodeId, SourceFile, Statement, Ty, TypeNode,
};

fn range_contains(outer: TextRange, inner: TextRange) -> bool {
    outer.start().get() <= inner.start().get() && inner.end().get() <= outer.end().get()
}

struct VarianceAstIndex {
    /// Leaves visited by `Binder::resolve_variance_type` inside conditional
    /// branches (`true_type` / `false_type`) of type alias declarations.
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
    container_stack: Vec<usize>,
    next_container_id: usize,
}

impl<'ast> IndexCollector<'ast> {
    fn record_statement(&mut self, stmt_id: NodeId, stmt_range: TextRange, data: &'ast Statement) {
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
                self.index.decl_ranges_by_node.insert(stmt_id, stmt_range);
                let container = self.container_stack.last().copied().unwrap_or(0);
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
            Statement::ImportEquals(_) => {
                self.index.decl_ranges_by_node.insert(stmt_id, stmt_range);
            }
            Statement::Export(ExportDeclaration::Named(ExportNamedDeclaration::Declaration(
                inner,
            )))
            | Statement::Declare(inner) => {
                self.record_statement(inner.id(), inner.range(), inner.data());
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
                let id = self.next_container_id;
                self.next_container_id += 1;
                self.container_stack.push(id);
                for statement in &block.data().statements {
                    self.record_statement(statement.id(), statement.range(), statement.data());
                }
            }
            NodeRef::SourceFile(file) => {
                for statement in file.statements() {
                    self.record_statement(statement.id(), statement.range(), statement.data());
                }
            }
            _ => {}
        }
        ControlFlow::Continue(())
    }
}

/// Mirrors the container arms of `Binder::resolve_variance_type` so every
/// `Ty` node that reaches `_ => self.type_nodes.get(&node.id())` inside a
/// conditional branch is recorded.
fn collect_variance_leaves(
    node: &Ty,
    in_conditional: bool,
    leaves: &mut Vec<(NodeId, TextRange)>,
) {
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
    let mut collector = IndexCollector {
        source,
        index: VarianceAstIndex {
            conditional_leaves: Vec::new(),
            decl_ranges_by_node: HashMap::new(),
            interface_fragments_by_name: HashMap::new(),
            interface_container_by_first_node: HashMap::new(),
        },
        container_stack: vec![0],
        next_container_id: 1,
    };
    let _ = visit_source_file(source, &mut collector);
    let index = collector.index;
    if index.conditional_leaves.is_empty() {
        return Ok(());
    }

    let references = model.symbol_references();
    let mut affected_symbols = HashSet::new();
    let mut queue = VecDeque::new();
    let mut preseeded_nodes = Vec::new();

    for &(leaf_id, leaf_range) in &index.conditional_leaves {
        let mut leaf_touches_declaration = false;
        for &(ref_range, target_symbol) in references {
            if range_contains(leaf_range, ref_range)
                && is_recoverable_type_symbol(model, target_symbol)
            {
                leaf_touches_declaration = true;
                if affected_symbols.insert(target_symbol) {
                    queue.push_back(target_symbol);
                }
            }
        }
        if leaf_touches_declaration {
            preseeded_nodes.push(leaf_id);
        }
    }

    if affected_symbols.is_empty() {
        return Ok(());
    }

    let mut affected_decl_ranges = Vec::new();
    while let Some(symbol_id) = queue.pop_front() {
        let ranges = declaration_ranges_for_symbol(model, &index, symbol_id);
        for decl_range in ranges {
            affected_decl_ranges.push(decl_range);
            for &(ref_range, next_symbol) in references {
                if range_contains(decl_range, ref_range)
                    && is_recoverable_type_symbol(model, next_symbol)
                    && affected_symbols.insert(next_symbol)
                {
                    queue.push_back(next_symbol);
                }
            }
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
