//! Preserves diagnostics and pending constraint checks from declarations first
//! resolved during a conditional type alias's variance-template pass.

use std::collections::{HashMap, HashSet, VecDeque};
use std::ops::ControlFlow;

use bamts_cancel::{CancellationToken, Cancelled};

use super::binder::{Binder, ImportedSymbolType};
use super::intrinsic_environment::{GlobalEnvironment, LibSet};
use super::{
    CheckCancelled, ProgramCheckOptions, ScopeKind, SemanticModel, SymbolId, SymbolKind,
    UNUSED_EXPECT_ERROR, source_is_module,
};
use crate::diagnostic::Diagnostic;
use crate::public_ast::{
    NodeRef,
    visitor::{Visitor, visit_source_file},
};
use crate::source::TextRange;
use crate::syntax::{
    EntityName, ExportDeclaration, ExportDefaultValue, ExportNamedDeclaration, FunctionType,
    InterfaceDeclaration, NodeId, SourceFile, Statement, Stmt, Ty, TypeMember, TypeNode,
};

fn visit_function_types(
    function: &FunctionType,
    visit: &mut impl FnMut(&Ty) -> ControlFlow<Cancelled>,
) -> ControlFlow<Cancelled> {
    for parameter in &function.parameters {
        visit(&parameter.type_annotation.data().type_node)?;
    }
    visit(&function.return_type)
}

fn visit_member_types(
    member: &TypeMember,
    visit: &mut impl FnMut(&Ty) -> ControlFlow<Cancelled>,
) -> ControlFlow<Cancelled> {
    match member {
        TypeMember::Property(property) => {
            if let Some(annotation) = &property.type_annotation {
                visit(&annotation.data().type_node)?;
            }
        }
        TypeMember::Method(method) => visit_function_types(&method.function, visit)?,
        TypeMember::Call(call) => visit_function_types(&call.function, visit)?,
        TypeMember::Construct(construct) => {
            visit_function_types(&construct.function.function, visit)?;
        }
        TypeMember::Index(index) => {
            for parameter in &index.parameters {
                visit(&parameter.type_annotation.data().type_node)?;
            }
            visit(&index.type_annotation.data().type_node)?;
        }
        TypeMember::Missing(_) => {}
    }
    ControlFlow::Continue(())
}

fn range_contains(outer: TextRange, inner: TextRange) -> bool {
    outer.start().get() <= inner.start().get() && inner.end().get() <= outer.end().get()
}

#[derive(Clone, Eq, Hash, PartialEq)]
enum InterfaceGroup {
    Bound(SymbolId),
    Lexical(usize, String),
}

struct VarianceAstIndex {
    /// Leaves visited by variance-template passes inside conditional branches
    /// (`true_type` / `false_type`) of type alias declarations.
    conditional_leaves: Vec<(NodeId, TextRange)>,
    /// Declaration statement span for every `TypeAlias`, `Interface`, or
    /// `ImportEquals` declaration keyed by its `Stmt` `NodeId`.
    decl_ranges_by_node: HashMap<NodeId, TextRange>,
    interface_fragments: HashMap<InterfaceGroup, Vec<TextRange>>,
    interface_group_by_node: HashMap<NodeId, InterfaceGroup>,
}

struct IndexCollector<'ast> {
    source: &'ast SourceFile,
    model: &'ast SemanticModel,
    cancel: &'ast CancellationToken,
    index: VarianceAstIndex,
    qualified_refs: Vec<(usize, usize, SymbolId)>,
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

    fn bind_namespace_groups(&mut self, namespace: NodeId, members: &[Stmt]) {
        let Some(local_id) = self.model.namespace_local_scope(namespace) else {
            return;
        };
        let local = self.model.scope(local_id);
        let Some(parent) = local.parent().map(|id| self.model.scope(id)) else {
            return;
        };
        let exports = match parent.kind() {
            ScopeKind::Namespace => parent,
            ScopeKind::Module => {
                let Some(global) = parent.parent() else {
                    return;
                };
                self.model.scope(global)
            }
            _ => return,
        };
        for member in members {
            let (declaration, exported): (&Stmt, bool) = match member.data() {
                Statement::Export(ExportDeclaration::Named(
                    ExportNamedDeclaration::Declaration(inner),
                )) => (inner, true),
                Statement::Declare(inner) => (inner, true),
                _ => (member, false),
            };
            let Statement::Interface(interface) = declaration.data() else {
                continue;
            };
            let Some(name) = self.source.identifier_text(interface.name.data().token()) else {
                continue;
            };
            let symbol = if exported {
                exports.type_binding(&name)
            } else {
                local
                    .type_binding(&name)
                    .or_else(|| exports.type_binding(&name))
            };
            if let Some(symbol) = symbol {
                self.index
                    .interface_group_by_node
                    .insert(declaration.id(), InterfaceGroup::Bound(symbol));
            }
        }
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
        let group = self
            .index
            .interface_group_by_node
            .entry(stmt_id)
            .or_insert_with(|| {
                let name = self
                    .source
                    .identifier_text(interface.name.data().token())
                    .unwrap_or_default();
                InterfaceGroup::Lexical(container, name.into_owned())
            });
        self.index
            .interface_fragments
            .entry(group.clone())
            .or_default()
            .push(stmt_range);
    }

    fn record_direct_statement(
        &mut self,
        stmt_id: NodeId,
        stmt_range: TextRange,
        data: &'ast Statement,
    ) -> ControlFlow<Cancelled> {
        match data {
            Statement::TypeAlias(alias) => {
                self.index.decl_ranges_by_node.insert(stmt_id, stmt_range);
                collect_variance_leaves(
                    &alias.type_node,
                    false,
                    &mut self.index.conditional_leaves,
                    self.cancel,
                )?;
            }
            Statement::Namespace(namespace) => {
                self.bind_namespace_groups(stmt_id, &namespace.body.data().statements);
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
        ControlFlow::Continue(())
    }
}

impl<'ast> Visitor<'ast> for IndexCollector<'ast> {
    type Break = Cancelled;

    fn visit(&mut self, node: NodeRef<'ast>) -> ControlFlow<Self::Break> {
        if let Err(cancelled) = self.cancel.check() {
            return ControlFlow::Break(cancelled);
        }
        match node {
            NodeRef::TypeNode(node) => {
                // Qualified names are recorded as namespace paths, not symbol references.
                if let TypeNode::Reference(reference) = node.data()
                    && matches!(&reference.name, EntityName::Qualified { .. })
                    && let Some(&symbol) = self
                        .model
                        .namespace_facts()
                        .qualified_type_path(node.id())
                        .and_then(|path| path.last())
                    && is_recoverable_type_symbol(self.model, symbol)
                {
                    let range = node.range();
                    self.qualified_refs
                        .push((range.start().get(), range.end().get(), symbol));
                }
            }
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
                    )?;
                }
            }
            _ => {}
        }
        ControlFlow::Continue(())
    }
}

fn visit_wrapped_types(
    node: &Ty,
    mut visit: impl FnMut(&Ty) -> ControlFlow<Cancelled>,
) -> ControlFlow<Cancelled> {
    match node.data() {
        TypeNode::Operator { operand, .. } => visit(operand)?,
        TypeNode::IndexedAccess(indexed) => {
            visit(&indexed.object_type)?;
            visit(&indexed.index_type)?;
        }
        TypeNode::Reference(reference) => {
            if let Some(arguments) = &reference.type_arguments {
                for argument in &arguments.arguments {
                    visit(argument)?;
                }
            }
        }
        TypeNode::Function(function) => visit_function_types(function, &mut visit)?,
        TypeNode::Constructor(constructor) => {
            visit_function_types(&constructor.function, &mut visit)?;
        }
        TypeNode::Object(object) => {
            for member in &object.members {
                visit_member_types(member.data(), &mut visit)?;
            }
        }
        _ => {}
    }
    ControlFlow::Continue(())
}

fn collect_variance_leaves(
    node: &Ty,
    in_conditional: bool,
    leaves: &mut Vec<(NodeId, TextRange)>,
    cancel: &CancellationToken,
) -> ControlFlow<Cancelled, bool> {
    if let Err(cancelled) = cancel.check() {
        return ControlFlow::Break(cancelled);
    }
    let mut has_conditional = false;
    match node.data() {
        TypeNode::Conditional(conditional) => {
            collect_variance_leaves(&conditional.true_type, true, leaves, cancel)?;
            collect_variance_leaves(&conditional.false_type, true, leaves, cancel)?;
            has_conditional = true;
        }
        TypeNode::Union(members) | TypeNode::Intersection(members) => {
            for member in members {
                has_conditional |= collect_variance_leaves(member, in_conditional, leaves, cancel)?;
            }
        }
        TypeNode::Array(element) | TypeNode::Parenthesized(element) => {
            return collect_variance_leaves(element, in_conditional, leaves, cancel);
        }
        TypeNode::Tuple(tuple) => {
            for element in &tuple.elements {
                has_conditional |=
                    collect_variance_leaves(&element.type_node, in_conditional, leaves, cancel)?;
            }
        }
        _ => {
            if in_conditional {
                leaves.push((node.id(), node.range()));
            }
            let shallow_end = leaves.len();
            visit_wrapped_types(node, |child| {
                has_conditional |= collect_variance_leaves(child, in_conditional, leaves, cancel)?;
                ControlFlow::Continue(())
            })?;
            if in_conditional && !has_conditional {
                leaves.truncate(shallow_end);
            }
        }
    }
    ControlFlow::Continue(has_conditional)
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
        && let Some(key) = index.interface_group_by_node.get(&decl_node)
        && let Some(fragments) = index.interface_fragments.get(key)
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
        model,
        cancel: &cancel,
        index: VarianceAstIndex {
            conditional_leaves: Vec::new(),
            decl_ranges_by_node: HashMap::new(),
            interface_fragments: HashMap::new(),
            interface_group_by_node: HashMap::new(),
        },
        qualified_refs: Vec::new(),
        container_stack: vec![(usize::MAX, 0)],
        next_container_id: 1,
    };
    if let ControlFlow::Break(cancelled) = visit_source_file(source, &mut collector) {
        return Err(cancelled.into());
    }
    let index = collector.index;
    if index.conditional_leaves.is_empty() {
        return Ok(());
    }

    let references = model.symbol_references();
    let mut recoverable_refs = collector.qualified_refs;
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
        cancel.clone(),
    )?;

    merge_recovered_diagnostics(
        diagnostics,
        shadow_diagnostics,
        &mut affected_decl_ranges,
        &cancel,
    )
}

fn index_farthest_declaration_per_prefix(
    ranges: &mut [TextRange],
    cancel: &CancellationToken,
) -> Result<(), CheckCancelled> {
    cancel.check()?;
    ranges.sort_unstable_by_key(|range| range.start());
    for i in 1..ranges.len() {
        if i & 255 == 0 {
            cancel.check()?;
        }
        if ranges[i].end() <= ranges[i - 1].end() {
            ranges[i] = ranges[i - 1];
        }
    }
    Ok(())
}

fn merge_recovered_diagnostics(
    diagnostics: &mut Vec<Diagnostic>,
    shadow: Vec<Diagnostic>,
    ranges: &mut [TextRange],
    cancel: &CancellationToken,
) -> Result<(), CheckCancelled> {
    index_farthest_declaration_per_prefix(ranges, cancel)?;

    let mut seen = HashSet::with_capacity(diagnostics.len());
    for (idx, diag) in diagnostics.iter().enumerate() {
        if idx & 255 == 0 {
            cancel.check()?;
        }
        seen.insert(diag);
    }

    let mut shadow_unused = HashSet::new();
    let mut recover_in_shadow_order = Vec::with_capacity(shadow.len());
    for (idx, diag) in shadow.iter().enumerate() {
        if idx & 255 == 0 {
            cancel.check()?;
        }
        if diag.code() == UNUSED_EXPECT_ERROR {
            shadow_unused.insert(diag);
        }
        let range = diag.range();
        let end = ranges.partition_point(|decl| decl.start() <= range.start());
        recover_in_shadow_order.push(
            ranges[..end]
                .last()
                .is_some_and(|&decl| range_contains(decl, range))
                && seen.insert(diag),
        );
    }
    drop(seen);
    cancel.check()?;

    diagnostics.retain(|diag| diag.code() != UNUSED_EXPECT_ERROR || shadow_unused.contains(diag));
    drop(shadow_unused);
    let retained = diagnostics.len();
    diagnostics.extend(
        shadow
            .into_iter()
            .zip(recover_in_shadow_order)
            .filter_map(|(diag, keep)| keep.then_some(diag)),
    );
    if diagnostics.len() != retained {
        diagnostics.sort_by_key(|diag| (diag.range().start().get(), diag.range().end().get()));
    }
    cancel.check()?;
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

#[cfg(test)]
mod tests {
    use super::{
        CancellationToken, Diagnostic, TextRange, UNUSED_EXPECT_ERROR, merge_recovered_diagnostics,
        recover_single_source_variance_diagnostics,
    };
    use crate::{
        checker::{CANNOT_FIND_TYPE, check},
        diagnostic::DiagnosticCode,
        parser, scanner,
        source::{ScriptKind, SourceId, SourceText, Utf16Pos},
    };

    fn range(start: usize, end: usize) -> TextRange {
        TextRange::new(Utf16Pos::new(start), Utf16Pos::new(end)).expect("ordered test range")
    }

    #[test]
    fn check_recovers_both_exported_interface_fragments_in_reopened_namespace() {
        // Exported interfaces are lazy: the ordinary use forces the shadow binder
        // to check their members outside the speculative variance pass.
        let text = "type Outer<T> = T extends unknown ? N.Bad : never;
                    namespace N { export interface Bad { a: MissingA; } }
                    namespace N { export interface Bad { b: MissingB; } }
                    type Use = N.Bad;";
        let parsed = parser::parse(scanner::scan(
            SourceId::new(0),
            ScriptKind::TypeScript,
            SourceText::new(text).expect("test source").into(),
        ));
        let checked = check(&parsed);
        let missing: Vec<_> = checked
            .diagnostics()
            .iter()
            .filter(|diag| diag.code() == CANNOT_FIND_TYPE)
            .map(|diag| diag.range().start().get())
            .collect();
        assert_eq!(
            missing,
            [
                text.find("MissingA").unwrap(),
                text.find("MissingB").unwrap()
            ]
        );
        let mut recovery_only = Vec::new();
        recover_single_source_variance_diagnostics(
            parsed.product(),
            checked.product(),
            &mut recovery_only,
            CancellationToken::new(),
        )
        .expect("fresh token");
        let recovered: Vec<_> = recovery_only
            .iter()
            .filter(|diag| diag.code() == CANNOT_FIND_TYPE)
            .map(|diag| diag.range().start().get())
            .collect();
        assert_eq!(recovered, missing);
    }

    #[test]
    fn recovery_keeps_branch_diagnostics_in_order_and_excludes_non_branch_types() {
        let text = "type Outer<T> = [Outside, T extends Bound ? Pair<Plain<A>, T extends unknown ? B : C> : D];
                    type Pair<X, Y> = [X, Y];
                    type Plain<X> = X;
                    interface Outside { value: MissingOutside; }
                    interface Bound { value: MissingBound; }
                    interface A { value: MissingA; }
                    interface B { value: MissingSecond; }
                    interface C { value: MissingC; }
                    interface D { value: MissingD; }
                    type Use = [Outside, Bound, A, B, C, D];";
        let parsed = parser::parse(scanner::scan(
            SourceId::new(0),
            ScriptKind::TypeScript,
            SourceText::new(text).expect("test source").into(),
        ));
        let checked = check(&parsed);
        let missing_range = |name: &str| {
            let start = text.find(name).unwrap();
            range(start, start + name.len())
        };
        for name in ["MissingOutside", "MissingBound"] {
            assert!(checked.diagnostics().iter().any(|diag| {
                diag.code() == CANNOT_FIND_TYPE && diag.range() == missing_range(name)
            }));
        }
        let mut recovered = Vec::new();
        recover_single_source_variance_diagnostics(
            parsed.product(),
            checked.product(),
            &mut recovered,
            CancellationToken::new(),
        )
        .expect("fresh token");
        let missing: Vec<_> = recovered
            .iter()
            .filter(|diag| diag.code() == CANNOT_FIND_TYPE)
            .map(|diag| diag.range())
            .collect();
        assert_eq!(
            missing,
            ["MissingA", "MissingSecond", "MissingC", "MissingD"].map(missing_range)
        );
    }

    #[test]
    fn recovery_excludes_private_and_unrelated_nested_namespace_interfaces() {
        let text = "type Outer<T> = T extends unknown ? Left.Inner.Bad : never;
                    namespace Left { export namespace Inner { export interface Bad { a: MissingA; } } }
                    namespace Right { export namespace Inner { export interface Bad { b: Other; } } }
                    namespace Left { export namespace Inner { interface Bad { c: Private; } } }
                    namespace Left { namespace Inner { export interface Bad { d: Hidden; } } type UseHidden = Inner.Bad; }
                    namespace Left.Inner { export interface Bad { e: MissingE; } }
                    type Use = [Left.Inner.Bad, Right.Inner.Bad];";
        let parsed = parser::parse(scanner::scan(
            SourceId::new(0),
            ScriptKind::TypeScript,
            SourceText::new(text).expect("test source").into(),
        ));
        let checked = check(&parsed);
        for name in ["Other", "Private", "Hidden"] {
            let start = text.find(name).unwrap();
            assert!(
                checked.diagnostics().iter().any(|diag| {
                    diag.code() == CANNOT_FIND_TYPE && diag.range().start().get() == start
                }),
                "expected a diagnostic for {name} before filtering"
            );
        }
        let mut recovery_only = Vec::new();
        recover_single_source_variance_diagnostics(
            parsed.product(),
            checked.product(),
            &mut recovery_only,
            CancellationToken::new(),
        )
        .expect("fresh token");
        let missing: Vec<_> = recovery_only
            .iter()
            .filter(|diag| diag.code() == CANNOT_FIND_TYPE)
            .map(|diag| diag.range().start().get())
            .collect();
        assert_eq!(
            missing,
            [
                text.find("MissingA").unwrap(),
                text.find("MissingE").unwrap()
            ]
        );
    }

    #[test]
    fn recovered_diagnostics_match_direct_scan_for_all_small_spans() {
        let source = SourceId::new(0);
        let code = DiagnosticCode::new("TEST");
        let original = Diagnostic::error(code, source, range(2, 3), "missing");
        let unused = Diagnostic::error(UNUSED_EXPECT_ERROR, source, range(9, 9), "unused");
        let originals = vec![
            unused.clone(),
            original.clone(),
            unused.clone().with_note("absent from shadow"),
            original.clone(),
            unused.clone(),
        ];
        let mut shadow = vec![
            unused,
            original.clone().with_note("z"),
            original.clone().with_note("a"),
            original.clone().with_note("z"),
            original,
        ];
        for start in (0..=9).rev() {
            for end in start..=9 {
                shadow.push(Diagnostic::error(code, source, range(start, end), "other"));
            }
        }

        for ranges in [
            vec![],
            vec![range(5, 8), range(1, 3)],
            vec![range(2, 4), range(1, 8), range(3, 3)],
            vec![range(4, 8), range(1, 6)],
            vec![range(1, 6), range(1, 6), range(1, 3)],
            vec![range(4, 8), range(1, 4)],
        ] {
            let mut expected = originals.clone();
            expected.retain(|diag| diag.code() != UNUSED_EXPECT_ERROR || shadow.contains(diag));
            let retained = expected.len();
            for diag in &shadow {
                let span = diag.range();
                if ranges
                    .iter()
                    .any(|decl| decl.start() <= span.start() && span.end() <= decl.end())
                    && !expected.contains(diag)
                {
                    expected.push(diag.clone());
                }
            }
            if expected.len() != retained {
                expected.sort_by_key(|diag| (diag.range().start(), diag.range().end()));
            }

            let mut actual = originals.clone();
            merge_recovered_diagnostics(
                &mut actual,
                shadow.clone(),
                &mut ranges.clone(),
                &CancellationToken::new(),
            )
            .expect("fresh token");
            assert_eq!(actual, expected, "declarations: {ranges:?}");
        }
    }

    #[test]
    fn cancelled_recovery_does_not_remove_unused_directives() {
        let unused =
            Diagnostic::error(UNUSED_EXPECT_ERROR, SourceId::new(0), range(0, 1), "unused");
        let mut diagnostics = vec![unused.clone()];
        let cancel = CancellationToken::new();
        cancel.cancel();
        assert!(
            merge_recovered_diagnostics(&mut diagnostics, Vec::new(), &mut [range(1, 2)], &cancel)
                .is_err()
        );
        assert_eq!(diagnostics, [unused]);
    }
}
