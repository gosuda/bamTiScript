//! Soundness enforcement under permissive `noImplicitAny: false` checking.
//!
//! When `noImplicitAny` is disabled, TypeScript permits legacy callable
//! functions without construct signatures to be invoked with `new` (yielding
//! `any`) and permits unconstrained keys to index ordinary objects (yielding
//! `any`). Two soundness invariants must still hold even in permissive mode:
//!
//! 1. **Dynamic indexing on `unknown` receivers (`BAMTS-C064`)**: `unknown` is
//!    not an object dictionary; `x[key]` and `x?.[key]` on `x: unknown` (or a
//!    union/alias/constraint containing `unknown`) must always be rejected.
//! 2. **Legacy callable `new` argument validation (`BAMTS-C053` / `BAMTS-C054`
//!    / `BAMTS-C067`)**: `new C(args...)` on a callable without construct
//!    signatures must still validate argument arity, parameter assignability,
//!    and fresh object-literal excess properties against its call signatures.

use std::collections::{HashMap, HashSet};

use bamts_bytecode::{EcmaString, format_number};

use super::binder::{
    FunctionSignature, ObjectType, ScopeId, SymbolId, SymbolKind, TupleShape, Type, TypeId,
    TypeTable,
};
use super::relations::TypeRelations;
use super::{
    ARGUMENT_COUNT_MISMATCH, ARGUMENT_COUNT_MISMATCH_MESSAGE, ARGUMENT_NOT_ASSIGNABLE,
    ARGUMENT_NOT_ASSIGNABLE_MESSAGE, EXCESS_PROPERTY, EXCESS_PROPERTY_MESSAGE,
    INVALID_INDEXED_ACCESS_KEY, INVALID_INDEXED_ACCESS_KEY_MESSAGE, ProgramCheckOptions,
    SemanticModel, UNUSED_EXPECT_ERROR,
};
use crate::diagnostic::{Diagnostic, DiagnosticCode};
use crate::enum_plan;
use crate::literal::{
    MAX_BIGINT_CONVERSION_LIMB_OPS, canonical_bigint_text, number_value, string_value,
};
use crate::source::{ScriptKind, TextRange};
use crate::syntax::{
    ArrayElement, ArrayLiteral, AssignmentArrayElement, AssignmentTarget, AssignmentTargetNode,
    BindingPattern, CallArgument, ClassDeclaration, ClassMember, ExportDeclaration,
    ExportDefaultValue, ExportNamedDeclaration, Expr, Expression, ForBinding, ForInitializer,
    FunctionBody, FunctionLike, JsxAttributeInitializer, JsxAttributeItem, JsxChild, Literal,
    MemberProperty, NewExpression, NodeId, ObjectLiteral, ObjectMember, ParameterNode,
    PropertyName, SourceFile, Statement, Stmt, TokenKind, UnaryOperator, VariableDeclaration,
};

const MAX_LITERAL_ASSIGNABILITY_DEPTH: usize = 16;

pub(super) fn validate(
    source: &SourceFile,
    model: &SemanticModel,
    options: ProgramCheckOptions,
    diagnostics: &mut Vec<Diagnostic>,
) {
    if options.no_implicit_any()
        || matches!(
            source.script_kind(),
            ScriptKind::JavaScript | ScriptKind::JavaScriptReact
        )
    {
        return;
    }

    let mut decl_to_symbol = HashMap::with_capacity(model.symbols().len());
    let mut type_param_by_range = HashMap::new();
    for (idx, sym) in model.symbols().iter().enumerate() {
        if sym.range().start() == sym.range().end() {
            continue;
        }
        let Ok(raw) = u32::try_from(idx) else {
            break;
        };
        let sym_id = SymbolId::new(raw);
        decl_to_symbol.insert(sym.declaration(), sym_id);
        if sym.kind() == SymbolKind::TypeParameter {
            type_param_by_range.insert(sym.range(), sym_id);
        }
    }

    let mut suppressions = collect_suppressions(source);
    let mut validator = PermissiveValidator {
        source,
        model,
        options,
        relations: TypeRelations::new(model.types()),
        suppressions: &mut suppressions,
        diagnostics,
        decl_to_symbol,
        type_param_by_range,
        declared_overloads: HashMap::new(),
        scope_stack: vec![model.module_scope()],
    };
    validator.collect_scope_overloads(source.statements(), Some(model.module_scope()));
    validator.visit_statements(source.statements());
}

enum DirectiveKind {
    Ignore,
    Expect(TextRange),
}

struct DirectiveSuppressions {
    by_target_line: HashMap<usize, Vec<DirectiveKind>>,
}

fn collect_suppressions(source: &SourceFile) -> DirectiveSuppressions {
    let source_text = source.source_text();
    let tokens = source.tokens();
    let mut by_target_line: HashMap<usize, Vec<DirectiveKind>> = HashMap::new();

    for (index, token) in tokens.iter().enumerate() {
        if !matches!(
            token.kind(),
            TokenKind::LineComment | TokenKind::BlockComment
        ) {
            continue;
        }
        let text = source.token_text(token).unwrap_or("");
        let directive_line_text = match token.kind() {
            TokenKind::LineComment => text,
            TokenKind::BlockComment => text
                .rsplit(['\n', '\r', '\u{2028}', '\u{2029}'])
                .next()
                .unwrap_or(""),
            _ => continue,
        };
        let body = directive_line_text
            .trim_start()
            .trim_start_matches(['/', '*'])
            .trim_start();
        let expect_error = body.starts_with("@ts-expect-error");
        if !expect_error && !body.starts_with("@ts-ignore") {
            continue;
        }
        let Ok((directive_line, _)) = source_text.line_column(token.range().end()) else {
            continue;
        };
        let Some(target) = tokens[index + 1..].iter().find(|candidate| {
            !matches!(
                candidate.kind(),
                TokenKind::Whitespace
                    | TokenKind::LineComment
                    | TokenKind::BlockComment
                    | TokenKind::Shebang
                    | TokenKind::EndOfFile
            )
        }) else {
            continue;
        };
        let Ok((target_line, _)) = source_text.line_column(target.range().start()) else {
            continue;
        };
        if target_line <= directive_line {
            continue;
        }
        let kind = if expect_error {
            DirectiveKind::Expect(token.range())
        } else {
            DirectiveKind::Ignore
        };
        by_target_line.entry(target_line).or_default().push(kind);
    }

    DirectiveSuppressions { by_target_line }
}

#[derive(Clone)]
struct SimpleParam {
    type_id: TypeId,
    optional: bool,
    rest: bool,
}

#[derive(Clone)]
struct SimpleSignature {
    type_param_count: usize,
    min_type_params: usize,
    type_param_symbols: Vec<SymbolId>,
    type_param_constraints: Vec<Option<TypeId>>,
    params: Vec<SimpleParam>,
}

impl SimpleSignature {
    fn from_function_signature(sig: &FunctionSignature) -> Self {
        let bounds = sig.type_parameter_bounds();
        let min_type_params = bounds
            .iter()
            .rposition(|bound| bound.default().is_none())
            .map_or(0, |idx| idx + 1);
        let type_param_constraints = bounds.iter().map(|b| b.constraint()).collect();
        let params = sig
            .parameters()
            .iter()
            .map(|param| SimpleParam {
                type_id: param.type_id(),
                optional: param.optional(),
                rest: param.rest(),
            })
            .collect();
        Self {
            type_param_count: sig.type_parameters().len(),
            min_type_params,
            type_param_symbols: sig.type_parameters().to_vec(),
            type_param_constraints,
            params,
        }
    }

    fn arity(&self, types: &TypeTable) -> (usize, Option<usize>) {
        let mut min_arity = 0;
        for (idx, param) in self.params.iter().enumerate() {
            if param.rest {
                return (min_arity, None);
            }
            if !param.optional && !accepts_undefined(types, param.type_id) {
                min_arity = idx + 1;
            }
        }
        (min_arity, Some(self.params.len()))
    }
}

fn accepts_undefined(types: &TypeTable, ty: TypeId) -> bool {
    match types.instantiation_type(ty) {
        Type::Void | Type::Undefined | Type::Any | Type::Unknown => true,
        Type::Union(members) => members.iter().any(|member| {
            matches!(
                types.instantiation_type(*member),
                Type::Void | Type::Undefined | Type::Any | Type::Unknown
            )
        }),
        _ => false,
    }
}

#[derive(Clone, Copy)]
enum NewMismatch {
    ArgumentCount(TextRange),
    ArgumentType(TextRange),
    ExcessProperty(TextRange),
}

struct PermissiveValidator<'a> {
    source: &'a SourceFile,
    model: &'a SemanticModel,
    options: ProgramCheckOptions,
    relations: TypeRelations<'a>,
    suppressions: &'a mut DirectiveSuppressions,
    diagnostics: &'a mut Vec<Diagnostic>,
    decl_to_symbol: HashMap<NodeId, SymbolId>,
    type_param_by_range: HashMap<TextRange, SymbolId>,
    declared_overloads: HashMap<SymbolId, Vec<SimpleSignature>>,
    scope_stack: Vec<ScopeId>,
}

impl<'a> PermissiveValidator<'a> {
    fn emit(&mut self, code: DiagnosticCode, range: TextRange, message: &'static str) {
        if self
            .diagnostics
            .iter()
            .any(|existing| existing.code() == code && existing.range() == range)
        {
            return;
        }
        if let Ok((line, _)) = self.source.source_text().line_column(range.start())
            && let Some(directive) = self
                .suppressions
                .by_target_line
                .get(&line)
                .and_then(|list| list.last())
        {
            if let DirectiveKind::Expect(directive_range) = directive {
                let target_range = *directive_range;
                self.diagnostics.retain(|diag| {
                    !(diag.code() == UNUSED_EXPECT_ERROR && diag.range() == target_range)
                });
            }
            return;
        }
        self.diagnostics.push(Diagnostic::error(
            code,
            self.source.source_id(),
            range,
            message,
        ));
    }

    fn collect_scope_overloads(&mut self, statements: &[Stmt], fallback_scope: Option<ScopeId>) {
        let mut inferred_scope = fallback_scope;
        let mut grouped: Vec<(String, Option<SymbolId>, Vec<SimpleSignature>)> = Vec::new();
        let mut impl_symbols: HashMap<String, SymbolId> = HashMap::new();

        for stmt in statements {
            let inner = unwrap_declaration_stmt(stmt);
            if inferred_scope.is_none()
                && let Some(sym_id) = self.statement_declared_symbol(stmt, inner)
            {
                inferred_scope = Some(self.model.symbol(sym_id).scope());
            }

            let func_opt = match inner.data() {
                Statement::Function(func_decl) => Some(&func_decl.function),
                Statement::Export(ExportDeclaration::Default(default_export)) => {
                    match &default_export.value {
                        ExportDefaultValue::Function(func) => Some(func),
                        _ => None,
                    }
                }
                _ => None,
            };
            let Some(func) = func_opt else {
                continue;
            };
            let Some(name_node) = &func.name else {
                continue;
            };
            let Some(name_cow) = self.source.identifier_text(name_node.data().token()) else {
                continue;
            };
            let direct_sym = self
                .decl_to_symbol
                .get(&name_node.id())
                .or_else(|| self.decl_to_symbol.get(&inner.id()))
                .or_else(|| self.decl_to_symbol.get(&stmt.id()))
                .copied();
            if let Some(sym_id) = direct_sym
                && inferred_scope.is_none()
            {
                inferred_scope = Some(self.model.symbol(sym_id).scope());
            }
            if func.body.is_some() {
                if let Some(sym_id) = direct_sym {
                    impl_symbols.entry(name_cow.into_owned()).or_insert(sym_id);
                }
                continue;
            }
            let sig = self.build_ast_signature(func);
            let name = name_cow.into_owned();
            if let Some(entry) = grouped
                .iter_mut()
                .find(|(existing, _, _)| existing == &name)
            {
                if entry.1.is_none() {
                    entry.1 = direct_sym;
                }
                entry.2.push(sig);
            } else {
                grouped.push((name, direct_sym, vec![sig]));
            }
        }

        for (name, direct_sym, sigs) in grouped {
            let resolved_sym = direct_sym
                .or_else(|| impl_symbols.get(&name).copied())
                .or_else(|| inferred_scope.and_then(|sc| self.model.lookup_value(sc, &name)));
            if let Some(sym_id) = resolved_sym {
                self.declared_overloads
                    .entry(sym_id)
                    .or_default()
                    .extend(sigs);
            }
        }
    }

    fn statement_declared_symbol(&self, outer: &Stmt, inner: &Stmt) -> Option<SymbolId> {
        if let Some(&sym) = self
            .decl_to_symbol
            .get(&inner.id())
            .or_else(|| self.decl_to_symbol.get(&outer.id()))
        {
            return Some(sym);
        }
        match inner.data() {
            Statement::Function(f) => f
                .function
                .name
                .as_ref()
                .and_then(|n| self.decl_to_symbol.get(&n.id()).copied()),
            Statement::Class(c) => c
                .name
                .as_ref()
                .and_then(|n| self.decl_to_symbol.get(&n.id()).copied()),
            Statement::Enum(e) => self.decl_to_symbol.get(&e.name.id()).copied(),
            Statement::Variable(v) => v.declarations.iter().find_map(|d| {
                if let BindingPattern::Identifier(ident) = d.data().binding.data() {
                    self.decl_to_symbol.get(&ident.id()).copied()
                } else {
                    self.decl_to_symbol.get(&d.id()).copied()
                }
            }),
            _ => None,
        }
    }

    fn build_ast_signature(&self, func: &FunctionLike) -> SimpleSignature {
        let mut type_param_count = 0;
        let mut min_type_params = 0;
        let mut type_param_symbols = Vec::new();
        let mut type_param_constraints = Vec::new();

        if let Some(list) = &func.type_parameters {
            type_param_count = list.parameters.len();
            min_type_params = list
                .parameters
                .iter()
                .rposition(|param| param.data().default.is_none())
                .map_or(0, |idx| idx + 1);
            for tp_node in &list.parameters {
                let tp_sym = self
                    .decl_to_symbol
                    .get(&tp_node.id())
                    .or_else(|| self.type_param_by_range.get(&tp_node.data().name.range()))
                    .copied();
                let constraint = tp_sym
                    .and_then(|sym| self.model.types().type_parameter_constraint(sym))
                    .or_else(|| {
                        tp_node
                            .data()
                            .constraint
                            .as_ref()
                            .and_then(|c| self.model.resolved_type(c.id()))
                    });
                if let Some(sym) = tp_sym {
                    type_param_symbols.push(sym);
                    type_param_constraints.push(constraint);
                }
            }
        }

        let mut params = Vec::new();
        for param_node in &func.parameters {
            let param = param_node.data();
            if let BindingPattern::Identifier(ident) = param.binding.data()
                && self
                    .source
                    .identifier_text(ident.data().token())
                    .is_some_and(|text| text == "this")
            {
                continue;
            }
            let type_id = param
                .type_annotation
                .as_ref()
                .and_then(|ann| self.model.resolved_type(ann.data().type_node.id()))
                .unwrap_or_else(|| self.model.types().any());
            params.push(SimpleParam {
                type_id,
                optional: param.optional || param.initializer.is_some(),
                rest: matches!(param.binding.data(), BindingPattern::Rest(_)),
            });
        }
        SimpleSignature {
            type_param_count,
            min_type_params,
            type_param_symbols,
            type_param_constraints,
            params,
        }
    }

    fn visit_statements(&mut self, statements: &[Stmt]) {
        for statement in statements {
            self.visit_statement(statement);
        }
    }

    fn current_scope(&self) -> ScopeId {
        self.scope_stack
            .last()
            .copied()
            .unwrap_or_else(|| self.model.module_scope())
    }

    fn visit_block_statements(&mut self, statements: &[Stmt], fallback_scope: Option<ScopeId>) {
        let block_scope = fallback_scope.or_else(|| {
            statements.iter().find_map(|stmt| {
                let inner = unwrap_declaration_stmt(stmt);
                self.statement_declared_symbol(stmt, inner)
                    .map(|sym| self.model.symbol(sym).scope())
            })
        });
        if let Some(sc) = block_scope {
            self.scope_stack.push(sc);
        }
        self.collect_scope_overloads(statements, block_scope);
        self.visit_statements(statements);
        if block_scope.is_some() {
            self.scope_stack.pop();
        }
    }

    fn visit_statement(&mut self, statement: &Stmt) {
        match statement.data() {
            Statement::Variable(variable) => self.visit_variable(variable),
            Statement::Function(function) => self.visit_function(&function.function),
            Statement::Class(class) => self.visit_class(class),
            Statement::Block(block) => self.visit_block_statements(&block.data().statements, None),
            Statement::Expression(statement) => self.visit_expr(&statement.expression),
            Statement::If(branch) => {
                self.visit_expr(&branch.test);
                self.visit_statement(&branch.consequent);
                if let Some(alternate) = &branch.alternate {
                    self.visit_statement(alternate);
                }
            }
            Statement::Switch(switch) => {
                self.visit_expr(&switch.discriminant);
                for case in &switch.cases {
                    if let Some(test) = &case.data().test {
                        self.visit_expr(test);
                    }
                    self.visit_block_statements(&case.data().consequent, None);
                }
            }
            Statement::For(statement) => {
                if let Some(initializer) = &statement.initializer {
                    match initializer {
                        ForInitializer::Variable(variable) => self.visit_variable(variable),
                        ForInitializer::Expression(expression) => self.visit_expr(expression),
                    }
                }
                if let Some(test) = &statement.test {
                    self.visit_expr(test);
                }
                if let Some(update) = &statement.update {
                    self.visit_expr(update);
                }
                self.visit_statement(&statement.body);
            }
            Statement::ForIn(statement) => {
                if let ForBinding::Variable(variable) = &statement.binding {
                    self.visit_variable(variable);
                }
                self.visit_expr(&statement.object);
                self.visit_statement(&statement.body);
            }
            Statement::ForOf(statement) => {
                if let ForBinding::Variable(variable) = &statement.binding {
                    self.visit_variable(variable);
                }
                self.visit_expr(&statement.iterable);
                self.visit_statement(&statement.body);
            }
            Statement::While(statement) => {
                self.visit_expr(&statement.test);
                self.visit_statement(&statement.body);
            }
            Statement::DoWhile(statement) => {
                self.visit_statement(&statement.body);
                self.visit_expr(&statement.test);
            }
            Statement::With(statement) => {
                self.visit_expr(&statement.object);
                self.visit_statement(&statement.body);
            }
            Statement::Labeled(statement) => self.visit_statement(&statement.body),
            Statement::Return(statement) => {
                if let Some(argument) = &statement.argument {
                    self.visit_expr(argument);
                }
            }
            Statement::Throw(statement) => self.visit_expr(&statement.argument),
            Statement::Enum(enumeration) => {
                for member in &enumeration.members {
                    if let Some(initializer) = &member.data().initializer {
                        self.visit_expr(initializer);
                    }
                }
            }
            Statement::Export(ExportDeclaration::Default(export)) => match &export.value {
                ExportDefaultValue::Function(function) => self.visit_function(function),
                ExportDefaultValue::Class(class) => self.visit_class(class),
                ExportDefaultValue::Expression(expression) => self.visit_expr(expression),
                ExportDefaultValue::Missing(_) | ExportDefaultValue::Interface(_) => {}
            },
            Statement::Export(ExportDeclaration::Assignment(expression)) => {
                self.visit_expr(expression);
            }
            Statement::Export(ExportDeclaration::Named(ExportNamedDeclaration::Declaration(
                inner,
            )))
            | Statement::Declare(inner) => self.visit_statement(inner),
            Statement::Namespace(namespace) => {
                let ns_scope = self.model.namespace_local_scope(statement.id());
                self.visit_block_statements(&namespace.body.data().statements, ns_scope);
            }
            Statement::Try(statement) => {
                self.visit_block_statements(&statement.block.data().statements, None);
                if let Some(handler) = &statement.handler {
                    self.visit_block_statements(&handler.data().body.data().statements, None);
                }
                if let Some(finalizer) = &statement.finalizer {
                    self.visit_block_statements(&finalizer.data().statements, None);
                }
            }
            _ => {}
        }
    }

    fn visit_variable(&mut self, variable: &VariableDeclaration) {
        for declaration in &variable.declarations {
            if let Some(initializer) = &declaration.data().initializer {
                self.visit_expr(initializer);
            }
        }
    }

    fn parameters_scope(&self, parameters: &[ParameterNode]) -> Option<ScopeId> {
        parameters.iter().find_map(|p| {
            let sym = match p.data().binding.data() {
                BindingPattern::Identifier(ident) => self.decl_to_symbol.get(&ident.id()).copied(),
                BindingPattern::Rest(rest) => match rest.argument.data() {
                    BindingPattern::Identifier(ident) => {
                        self.decl_to_symbol.get(&ident.id()).copied()
                    }
                    _ => None,
                },
                _ => None,
            }
            .or_else(|| self.decl_to_symbol.get(&p.id()).copied());
            sym.map(|id| self.model.symbol(id).scope())
        })
    }

    fn visit_function(&mut self, function: &FunctionLike) {
        let fn_scope = self.parameters_scope(&function.parameters);
        if let Some(sc) = fn_scope {
            self.scope_stack.push(sc);
        }
        for parameter in &function.parameters {
            if let Some(initializer) = &parameter.data().initializer {
                self.visit_expr(initializer);
            }
        }
        self.visit_body(function.body.as_ref());
        if fn_scope.is_some() {
            self.scope_stack.pop();
        }
    }

    fn visit_body(&mut self, body: Option<&FunctionBody>) {
        match body {
            Some(FunctionBody::Block(block)) => {
                self.visit_block_statements(&block.data().statements, None);
            }
            Some(FunctionBody::Expression(expression)) => self.visit_expr(expression),
            _ => {}
        }
    }

    fn visit_class(&mut self, class: &ClassDeclaration) {
        if let Some(heritage) = &class.extends {
            self.visit_expr(&heritage.expression);
        }
        for member in &class.members {
            match member.data() {
                ClassMember::Constructor(constructor) => {
                    for parameter in &constructor.parameters {
                        if let Some(initializer) = &parameter.data().initializer {
                            self.visit_expr(initializer);
                        }
                    }
                    self.visit_block_statements(&constructor.body.data().statements, None);
                }
                ClassMember::Method(method) => {
                    if let PropertyName::Computed(expr) = &method.name {
                        self.visit_expr(expr);
                    }
                    self.visit_function(&method.function);
                }
                ClassMember::Property(property) => {
                    if let PropertyName::Computed(expr) = &property.name {
                        self.visit_expr(expr);
                    }
                    if let Some(initializer) = &property.initializer {
                        self.visit_expr(initializer);
                    }
                }
                ClassMember::AutoAccessor(accessor) => {
                    if let PropertyName::Computed(expr) = &accessor.name {
                        self.visit_expr(expr);
                    }
                    if let Some(initializer) = &accessor.initializer {
                        self.visit_expr(initializer);
                    }
                }
                ClassMember::StaticBlock(block) => {
                    self.visit_block_statements(&block.data().statements, None);
                }
                _ => {}
            }
        }
    }

    fn visit_assignment_target(&mut self, target: &AssignmentTargetNode) {
        match target.data() {
            AssignmentTarget::Member(member) => {
                if enum_plan::cook_member_property_name(self.source, &member.property).is_none()
                    && let MemberProperty::Computed(key_expr) = &member.property
                {
                    self.check_dynamic_unknown_index(&member.object, key_expr);
                }
                self.visit_expr(&member.object);
                if let MemberProperty::Computed(property) = &member.property {
                    self.visit_expr(property);
                }
            }
            AssignmentTarget::Object(pattern) => {
                for prop in &pattern.properties {
                    if let PropertyName::Computed(expr) = &prop.name {
                        self.visit_expr(expr);
                    }
                    self.visit_assignment_target(&prop.target);
                    if let Some(init) = &prop.initializer {
                        self.visit_expr(init);
                    }
                }
            }
            AssignmentTarget::Array(pattern) => {
                for elem in &pattern.elements {
                    match elem {
                        AssignmentArrayElement::Target(target)
                        | AssignmentArrayElement::Rest(target) => {
                            self.visit_assignment_target(target);
                        }
                        AssignmentArrayElement::Elision | AssignmentArrayElement::Missing(_) => {}
                    }
                }
            }
            AssignmentTarget::Invalid(expr) => self.visit_expr(expr),
            _ => {}
        }
    }

    fn visit_jsx_children(&mut self, children: &[JsxChild]) {
        for child in children {
            match child {
                JsxChild::ExpressionContainer(container) => {
                    if let Some(expr) = &container.data().expression {
                        self.visit_expr(expr);
                    }
                }
                JsxChild::Spread(spread) => self.visit_expr(&spread.data().expression),
                JsxChild::Element(elem) => self.visit_expr(elem),
                JsxChild::Text(_) => {}
            }
        }
    }

    fn visit_jsx_attributes(&mut self, attributes: &[JsxAttributeItem]) {
        for attr in attributes {
            match attr {
                JsxAttributeItem::Attribute(named) => {
                    if let Some(JsxAttributeInitializer::Expression(container)) =
                        &named.data().initializer
                        && let Some(expr) = &container.data().expression
                    {
                        self.visit_expr(expr);
                    }
                }
                JsxAttributeItem::Spread(spread) => self.visit_expr(&spread.data().expression),
            }
        }
    }

    fn visit_expr(&mut self, expression: &Expr) {
        match expression.data() {
            Expression::Member(member) => {
                if enum_plan::cook_member_property_name(self.source, &member.property).is_none()
                    && let MemberProperty::Computed(key_expr) = &member.property
                {
                    self.check_dynamic_unknown_index(&member.object, key_expr);
                }
                self.visit_expr(&member.object);
                if let MemberProperty::Computed(property) = &member.property {
                    self.visit_expr(property);
                }
            }
            Expression::New(new_expr) => {
                self.check_legacy_callable_new(new_expr, expression.range());
                self.visit_expr(&new_expr.callee);
                for argument in &new_expr.arguments {
                    match argument {
                        CallArgument::Expression(arg) => self.visit_expr(arg),
                        CallArgument::Spread(spread) => self.visit_expr(&spread.argument),
                        CallArgument::Missing(_) => {}
                    }
                }
            }
            Expression::Call(call) => {
                self.visit_expr(&call.callee);
                for argument in &call.arguments {
                    match argument {
                        CallArgument::Expression(arg) => self.visit_expr(arg),
                        CallArgument::Spread(spread) => self.visit_expr(&spread.argument),
                        CallArgument::Missing(_) => {}
                    }
                }
            }
            Expression::Binary(binary) => {
                self.visit_expr(&binary.left);
                self.visit_expr(&binary.right);
            }
            Expression::Logical(logical) => {
                self.visit_expr(&logical.left);
                self.visit_expr(&logical.right);
            }
            Expression::Conditional(conditional) => {
                self.visit_expr(&conditional.test);
                self.visit_expr(&conditional.consequent);
                self.visit_expr(&conditional.alternate);
            }
            Expression::Template(template) => {
                for interpolation in &template.expressions {
                    self.visit_expr(interpolation);
                }
            }
            Expression::TaggedTemplate(tagged) => {
                self.visit_expr(&tagged.tag);
                for expr in &tagged.template.expressions {
                    self.visit_expr(expr);
                }
            }
            Expression::Object(object) => {
                for member in &object.members {
                    match member.data() {
                        ObjectMember::Property(property) => {
                            if let PropertyName::Computed(expr) = &property.name {
                                self.visit_expr(expr);
                            }
                            self.visit_expr(&property.value);
                        }
                        ObjectMember::Method(method) => {
                            if let PropertyName::Computed(expr) = &method.name {
                                self.visit_expr(expr);
                            }
                            self.visit_function(&method.function);
                        }
                        ObjectMember::Spread(spread) => self.visit_expr(&spread.argument),
                        ObjectMember::Missing(_) => {}
                    }
                }
            }
            Expression::Array(array) => {
                for element in &array.elements {
                    match element {
                        ArrayElement::Expression(elem) => self.visit_expr(elem),
                        ArrayElement::Spread(spread) => self.visit_expr(&spread.argument),
                        _ => {}
                    }
                }
            }
            Expression::Function(function) => self.visit_function(&function.function),
            Expression::Arrow(arrow) => {
                let fn_scope = self.parameters_scope(&arrow.parameters);
                if let Some(sc) = fn_scope {
                    self.scope_stack.push(sc);
                }
                for parameter in &arrow.parameters {
                    if let Some(initializer) = &parameter.data().initializer {
                        self.visit_expr(initializer);
                    }
                }
                self.visit_body(Some(&arrow.body));
                if fn_scope.is_some() {
                    self.scope_stack.pop();
                }
            }
            Expression::Class(class) => self.visit_class(&class.class),
            Expression::Update(update) => self.visit_assignment_target(&update.argument),
            Expression::Assignment(assignment) => {
                self.visit_assignment_target(&assignment.left);
                self.visit_expr(&assignment.right);
            }
            Expression::Sequence(sequence) => {
                for expr in &sequence.expressions {
                    self.visit_expr(expr);
                }
            }
            Expression::Parenthesized(inner) => self.visit_expr(inner),
            Expression::As(assertion) => self.visit_expr(&assertion.expression),
            Expression::Satisfies(assertion) => self.visit_expr(&assertion.expression),
            Expression::TypeAssertion(assertion) => self.visit_expr(&assertion.expression),
            Expression::NonNull(assertion) => self.visit_expr(&assertion.expression),
            Expression::Await(await_expr) => self.visit_expr(&await_expr.argument),
            Expression::Yield(yield_expr) => {
                if let Some(argument) = &yield_expr.argument {
                    self.visit_expr(argument);
                }
            }
            Expression::Unary(unary) => self.visit_expr(&unary.argument),
            Expression::Import(import) => {
                self.visit_expr(&import.source);
                if let Some(options) = &import.options {
                    self.visit_expr(options);
                }
            }
            Expression::JsxElement(elem) => {
                self.visit_jsx_attributes(&elem.opening.data().attributes);
                self.visit_jsx_children(&elem.children);
            }
            Expression::JsxFragment(frag) => self.visit_jsx_children(&frag.children),
            Expression::JsxSelfClosingElement(self_closing) => {
                self.visit_jsx_attributes(&self_closing.attributes);
            }
            _ => {}
        }
    }

    fn infer_expr_type(&self, expr: &Expr) -> Option<TypeId> {
        if let Some(ty) = self.model.node_type(expr.id()) {
            return Some(ty);
        }
        if let Some(sym) = self.model.reference(expr.id()) {
            return Some(self.model.value_side_type(sym));
        }
        let types = self.model.types();
        match expr.data() {
            Expression::Identifier(ident) => self
                .source
                .identifier_text(ident.data().token())
                .and_then(|name| self.model.lookup_value(self.current_scope(), name.as_ref()))
                .map(|sym| self.model.value_side_type(sym)),
            Expression::Parenthesized(inner) => self.infer_expr_type(inner),
            Expression::Satisfies(assertion) => self.infer_expr_type(&assertion.expression),
            Expression::As(assertion) => assertion
                .type_node
                .as_ref()
                .and_then(|ty| self.model.resolved_type(ty.id())),
            Expression::TypeAssertion(assertion) => {
                self.model.resolved_type(assertion.type_node.id())
            }
            Expression::Literal(lit) => match lit {
                Literal::String(_) => Some(types.string()),
                Literal::Number(_) => Some(types.number()),
                Literal::BigInt(_) => Some(types.bigint()),
                Literal::Boolean(_) => Some(types.boolean()),
                Literal::Null(_) => Some(types.null_type()),
                Literal::Regex(_) => None,
            },
            Expression::Template(_) => Some(types.string()),
            Expression::Unary(unary) => match unary.operator {
                UnaryOperator::Plus | UnaryOperator::Minus | UnaryOperator::BitNot => {
                    let operand = self.infer_expr_type(&unary.argument);
                    if operand
                        .is_some_and(|ty| matches!(types.instantiation_type(ty), Type::BigInt))
                    {
                        Some(types.bigint())
                    } else {
                        Some(types.number())
                    }
                }
                UnaryOperator::Not | UnaryOperator::Delete => Some(types.boolean()),
                UnaryOperator::Typeof => Some(types.string()),
                UnaryOperator::Void => Some(types.undefined_type()),
            },
            _ => None,
        }
    }

    fn check_dynamic_unknown_index(&mut self, receiver: &Expr, key_expr: &Expr) {
        let Some(object_type) = self.infer_expr_type(receiver) else {
            return;
        };
        let Some(key_type) = self.infer_expr_type(key_expr) else {
            return;
        };
        let types = self.model.types();
        if is_unconstrained_index_key(types, key_type)
            && contains_unknown_receiver(self.model, object_type, &mut HashSet::new())
        {
            self.emit(
                INVALID_INDEXED_ACCESS_KEY,
                key_expr.range(),
                INVALID_INDEXED_ACCESS_KEY_MESSAGE,
            );
        }
    }

    fn resolve_callee_reference(&self, mut callee: &Expr) -> Option<SymbolId> {
        while let Expression::Parenthesized(inner) = callee.data() {
            callee = inner;
        }
        self.model.reference(callee.id())
    }

    fn check_legacy_callable_new(&mut self, new_expr: &NewExpression, expr_range: TextRange) {
        let Some(callee_type) = self.infer_expr_type(&new_expr.callee) else {
            return;
        };
        let types = self.model.types();
        if is_permissive_callee(types, callee_type)
            || has_construct_signatures(self.model, callee_type, &mut HashSet::new())
        {
            return;
        }
        let candidates = if let Some(sym_id) = self.resolve_callee_reference(&new_expr.callee)
            && let Some(ast_overloads) = self.declared_overloads.get(&sym_id)
            && !ast_overloads.is_empty()
        {
            ast_overloads.clone()
        } else {
            let mut groups = Vec::new();
            collect_call_signatures(self.model, callee_type, &mut groups, &mut HashSet::new());
            groups
        };
        if candidates.is_empty() {
            return;
        }

        let mut last_mismatches = Vec::new();
        for candidate in &candidates {
            let mismatches = self.evaluate_legacy_new_candidate(candidate, new_expr, expr_range);
            if mismatches.is_empty() {
                return;
            }
            last_mismatches = mismatches;
        }

        for mismatch in last_mismatches {
            match mismatch {
                NewMismatch::ArgumentCount(range) => {
                    self.emit(
                        ARGUMENT_COUNT_MISMATCH,
                        range,
                        ARGUMENT_COUNT_MISMATCH_MESSAGE,
                    );
                }
                NewMismatch::ArgumentType(range) => {
                    self.emit(
                        ARGUMENT_NOT_ASSIGNABLE,
                        range,
                        ARGUMENT_NOT_ASSIGNABLE_MESSAGE,
                    );
                }
                NewMismatch::ExcessProperty(range) => {
                    self.emit(EXCESS_PROPERTY, range, EXCESS_PROPERTY_MESSAGE);
                }
            }
        }
    }

    fn evaluate_legacy_new_candidate(
        &self,
        sig: &SimpleSignature,
        new_expr: &NewExpression,
        expr_range: TextRange,
    ) -> Vec<NewMismatch> {
        let types = self.model.types();
        if let Some(type_args) = &new_expr.type_arguments {
            let count = type_args.arguments.len();
            if count < sig.min_type_params || count > sig.type_param_count {
                return vec![NewMismatch::ArgumentCount(expr_range)];
            }
        }

        let has_spread = new_expr
            .arguments
            .iter()
            .any(|arg| matches!(arg, CallArgument::Spread(_)));
        let (min_arity, max_arity) = sig.arity(types);
        let arg_count = new_expr.arguments.len();
        if !has_spread {
            if arg_count < min_arity || max_arity.is_some_and(|max| arg_count > max) {
                return vec![NewMismatch::ArgumentCount(expr_range)];
            }
        } else if let Some(max) = max_arity {
            let fixed_prefix = new_expr
                .arguments
                .iter()
                .take_while(|arg| matches!(arg, CallArgument::Expression(_)))
                .count();
            if fixed_prefix > max {
                return vec![NewMismatch::ArgumentCount(expr_range)];
            }
        }

        let mut explicit_map: HashMap<SymbolId, TypeId> = HashMap::new();
        if let Some(type_args) = &new_expr.type_arguments {
            for (idx, ty_node) in type_args.arguments.iter().enumerate() {
                if let (Some(&tp_sym), Some(resolved)) = (
                    sig.type_param_symbols.get(idx),
                    self.model.resolved_type(ty_node.id()),
                ) {
                    if let Some(Some(constraint)) = sig.type_param_constraints.get(idx)
                        && !self.is_assignable(resolved, *constraint)
                    {
                        return vec![NewMismatch::ArgumentType(ty_node.range())];
                    }
                    explicit_map.insert(tp_sym, resolved);
                }
            }
        }

        let mut inferred_map: HashMap<SymbolId, TypeId> = explicit_map;
        let mut mismatches = Vec::new();
        for (idx, arg) in new_expr.arguments.iter().enumerate() {
            let CallArgument::Expression(arg_expr) = arg else {
                break;
            };
            let Some(param) = self.param_at(sig, idx) else {
                break;
            };
            let arg_type = self.infer_expr_type(arg_expr);
            let can_validate_without_type = matches!(
                unwrap_parens(arg_expr).data(),
                Expression::Object(_)
                    | Expression::Array(_)
                    | Expression::Literal(_)
                    | Expression::Conditional(_)
                    | Expression::Arrow(_)
                    | Expression::Function(_)
            );
            if arg_type.is_none() && !can_validate_without_type {
                continue;
            }
            let target_type =
                self.resolve_param_target_type(sig, param, arg_expr, arg_type, &mut inferred_map);
            let Some(target_type) = target_type else {
                continue;
            };
            if let Some(excess_range) = self.first_excess_property_in_expr(arg_expr, target_type, 0)
            {
                mismatches.push(NewMismatch::ExcessProperty(excess_range));
                continue;
            }
            if !self.expr_assignable_to(arg_expr, arg_type, target_type, 0) {
                mismatches.push(NewMismatch::ArgumentType(arg_expr.range()));
            }
        }
        mismatches
    }

    fn param_at<'s>(&self, sig: &'s SimpleSignature, arg_index: usize) -> Option<&'s SimpleParam> {
        if let Some(param) = sig.params.get(arg_index)
            && !param.rest
        {
            return Some(param);
        }
        sig.params.last().filter(|param| param.rest)
    }

    fn resolve_param_target_type(
        &self,
        sig: &SimpleSignature,
        param: &SimpleParam,
        arg_expr: &Expr,
        arg_type: Option<TypeId>,
        inferred_map: &mut HashMap<SymbolId, TypeId>,
    ) -> Option<TypeId> {
        let types = self.model.types();
        let mut base = param.type_id;
        if param.rest {
            base = match types.instantiation_type(base) {
                Type::Array(elem) => *elem,
                _ => return None,
            };
        }
        if sig.type_param_count == 0 {
            return Some(base);
        }
        if let Type::Named(sym) = types.get(base)
            && let Some(tp_idx) = sig.type_param_symbols.iter().position(|tp| {
                tp == sym
                    || (self.model.symbol(*sym).kind() == SymbolKind::TypeParameter
                        && self.model.symbol(*tp).range() == self.model.symbol(*sym).range())
            })
        {
            let canonical_tp = sig.type_param_symbols[tp_idx];
            if let Some(&bound) = inferred_map.get(&canonical_tp) {
                return Some(bound);
            }
            if let Some(Some(constraint)) = sig.type_param_constraints.get(tp_idx)
                && !self.expr_assignable_to(arg_expr, arg_type, *constraint, 0)
            {
                return Some(*constraint);
            }
            if let Some(inferred_ty) = arg_type {
                inferred_map.insert(canonical_tp, inferred_ty);
                return Some(inferred_ty);
            }
            return None;
        }
        if type_mentions_any_symbol(types, base, &sig.type_param_symbols, &mut HashSet::new()) {
            return None;
        }
        Some(base)
    }

    fn is_assignable(&self, source: TypeId, target: TypeId) -> bool {
        if self.options.strict_null_checks() {
            self.relations.assignable_with_strict_null(source, target)
        } else {
            self.relations.assignable(source, target)
        }
    }

    fn expr_assignable_to(
        &self,
        expr: &Expr,
        arg_type: Option<TypeId>,
        target_type: TypeId,
        depth: usize,
    ) -> bool {
        if let Some(source_ty) = arg_type
            && self.is_assignable(source_ty, target_type)
        {
            return true;
        }
        if depth >= MAX_LITERAL_ASSIGNABILITY_DEPTH {
            return false;
        }
        if let Expression::Parenthesized(inner) = expr.data() {
            let inner_ty = self.infer_expr_type(inner).or(arg_type);
            return self.expr_assignable_to(inner, inner_ty, target_type, depth + 1);
        }

        let types = self.model.types();
        let resolved_target = unwrap_target_alias(types, target_type);
        match types.get(resolved_target) {
            Type::Any | Type::Unknown | Type::Error => return true,
            Type::Union(members) => {
                return members
                    .iter()
                    .any(|&member| self.expr_assignable_to(expr, arg_type, member, depth + 1));
            }
            Type::Intersection(members) => {
                return members
                    .iter()
                    .all(|&member| self.expr_assignable_to(expr, arg_type, member, depth + 1));
            }
            _ => {}
        }

        match expr.data() {
            Expression::Literal(lit) => self.literal_assignable_to(lit, resolved_target),
            Expression::Unary(unary) if unary.operator == UnaryOperator::Minus => {
                if let Expression::Literal(Literal::Number(num)) = unary.argument.data()
                    && let Some(raw) = self.source.token_text(num.data().token())
                    && let Some(val) = number_value(raw)
                {
                    let neg = -val;
                    matches!(
                        types.get(resolved_target),
                        Type::Number | Type::NumericEnum(_)
                    ) || matches!(
                        types.get(resolved_target),
                        Type::NumberLiteral(target_lex) if number_value(target_lex) == Some(neg)
                    )
                } else {
                    false
                }
            }
            Expression::Object(obj_lit) => {
                self.object_literal_assignable_to(obj_lit, resolved_target, depth)
            }
            Expression::Array(arr_lit) => {
                self.array_literal_assignable_to(arr_lit, resolved_target, depth)
            }
            Expression::Conditional(cond) => {
                let cons_ty = self.infer_expr_type(&cond.consequent);
                let alt_ty = self.infer_expr_type(&cond.alternate);
                self.expr_assignable_to(&cond.consequent, cons_ty, resolved_target, depth + 1)
                    && self.expr_assignable_to(&cond.alternate, alt_ty, resolved_target, depth + 1)
            }
            Expression::Arrow(arrow) => {
                arrow.return_type.is_none()
                    && self.unannotated_callback_assignable_to(
                        &arrow.parameters,
                        Some(&arrow.body),
                        resolved_target,
                        depth,
                    )
            }
            Expression::Function(func_expr) => {
                func_expr.function.return_type.is_none()
                    && self.unannotated_callback_assignable_to(
                        &func_expr.function.parameters,
                        func_expr.function.body.as_ref(),
                        resolved_target,
                        depth,
                    )
            }
            _ => false,
        }
    }

    fn literal_assignable_to(&self, lit: &Literal, target_type: TypeId) -> bool {
        let types = self.model.types();
        match lit {
            Literal::String(s) => {
                let Some(raw) = self.source.token_text(s.data().token()) else {
                    return false;
                };
                let Some(cooked) = string_value(raw) else {
                    return false;
                };
                match types.get(target_type) {
                    Type::String => true,
                    Type::StringLiteral(expected) => expected == &cooked,
                    _ => false,
                }
            }
            Literal::Number(n) => {
                let Some(raw) = self.source.token_text(n.data().token()) else {
                    return false;
                };
                let Some(val) = number_value(raw) else {
                    return false;
                };
                match types.get(target_type) {
                    Type::Number | Type::NumericEnum(_) => true,
                    Type::NumberLiteral(expected) => number_value(expected) == Some(val),
                    _ => false,
                }
            }
            Literal::Boolean(b) => {
                let val = self.source.token_text(b.data().token()) == Some("true");
                match types.get(target_type) {
                    Type::Boolean => true,
                    Type::BooleanLiteral(expected) => *expected == val,
                    _ => false,
                }
            }
            Literal::BigInt(bi) => {
                let Some(raw) = self.source.token_text(bi.data().token()) else {
                    return false;
                };
                match types.get(target_type) {
                    Type::BigInt => true,
                    Type::BigIntLiteral(expected) => {
                        canonical_bigint_text(raw, usize::MAX, MAX_BIGINT_CONVERSION_LIMB_OPS)
                            .ok()
                            .as_deref()
                            == Some(expected.as_ref())
                    }
                    _ => false,
                }
            }
            Literal::Null(_) => {
                !self.options.strict_null_checks()
                    || matches!(types.get(target_type), Type::Null | Type::Void)
            }
            Literal::Regex(_) => false,
        }
    }

    fn object_literal_assignable_to(
        &self,
        literal: &ObjectLiteral,
        target_type: TypeId,
        depth: usize,
    ) -> bool {
        let types = self.model.types();
        if matches!(types.get(target_type), Type::Object) {
            return true;
        }
        if literal
            .members
            .iter()
            .any(|m| matches!(m.data(), ObjectMember::Spread(_)))
        {
            return false;
        }
        let Some(target_obj) =
            resolve_target_object_type(self.model, target_type, &mut HashSet::new())
        else {
            return false;
        };
        if !target_obj.call_signatures.is_empty() || !target_obj.construct_signatures.is_empty() {
            return false;
        }

        let mut provided_names = HashSet::new();
        for member in &literal.members {
            match member.data() {
                ObjectMember::Property(prop) => {
                    let Some(name) = self.static_property_name(&prop.name) else {
                        if target_obj.index_signatures.is_empty() {
                            return false;
                        }
                        continue;
                    };
                    let val_ty = self.infer_expr_type(&prop.value);
                    if let Some(target_prop) =
                        target_obj.properties().iter().find(|p| p.name() == name)
                        && !self.expr_assignable_to(
                            &prop.value,
                            val_ty,
                            target_prop.type_id(),
                            depth + 1,
                        )
                    {
                        return false;
                    }
                    for idx_sig in &target_obj.index_signatures {
                        if idx_sig.enum_reverse {
                            continue;
                        }
                        if idx_sig
                            .parameters
                            .first()
                            .is_some_and(|p| key_matches_index_param(types, &name, p.type_id()))
                            && !self.expr_assignable_to(
                                &prop.value,
                                val_ty,
                                idx_sig.value_type,
                                depth + 1,
                            )
                        {
                            return false;
                        }
                    }
                    provided_names.insert(name);
                }
                ObjectMember::Method(method) => {
                    let Some(name) = self.static_property_name(&method.name) else {
                        if target_obj.index_signatures.is_empty() {
                            return false;
                        }
                        continue;
                    };
                    if let Some(target_prop) =
                        target_obj.properties().iter().find(|p| p.name() == name)
                        && !(method.function.return_type.is_none()
                            && self.unannotated_callback_assignable_to(
                                &method.function.parameters,
                                method.function.body.as_ref(),
                                target_prop.type_id(),
                                depth + 1,
                            ))
                    {
                        return false;
                    }
                    provided_names.insert(name);
                }
                ObjectMember::Spread(_) | ObjectMember::Missing(_) => return false,
            }
        }

        for req in target_obj.properties() {
            if !req.optional()
                && !accepts_undefined(types, req.type_id())
                && !provided_names.contains(req.name())
            {
                return false;
            }
        }
        true
    }

    fn array_literal_assignable_to(
        &self,
        literal: &ArrayLiteral,
        target_type: TypeId,
        depth: usize,
    ) -> bool {
        let types = self.model.types();
        if matches!(types.get(target_type), Type::Object) {
            return true;
        }
        if literal
            .elements
            .iter()
            .any(|el| !matches!(el, ArrayElement::Expression(_)))
        {
            return false;
        }
        match types.instantiation_type(target_type) {
            Type::Array(elem_target) => literal.elements.iter().all(|el| {
                let ArrayElement::Expression(expr) = el else {
                    return false;
                };
                let ty = self.infer_expr_type(expr);
                self.expr_assignable_to(expr, ty, *elem_target, depth + 1)
            }),
            Type::Tuple(shape) => self.array_literal_matches_tuple(literal, shape, depth),
            _ => false,
        }
    }

    fn array_literal_matches_tuple(
        &self,
        literal: &ArrayLiteral,
        shape: &TupleShape,
        depth: usize,
    ) -> bool {
        let len = literal.elements.len();
        let min_len = (shape.required as usize) + shape.suffix.len();
        if len < min_len {
            return false;
        }
        if shape.rest.is_none() && len > shape.prefix.len() + shape.suffix.len() {
            return false;
        }

        for (idx, el) in literal.elements.iter().enumerate() {
            let ArrayElement::Expression(expr) = el else {
                return false;
            };
            let elem_ty = self.infer_expr_type(expr);
            let suffix_start = len.saturating_sub(shape.suffix.len());
            let target_elem = if !shape.suffix.is_empty() && idx >= suffix_start {
                shape.suffix[idx - suffix_start]
            } else if idx < shape.prefix.len() {
                shape.prefix[idx]
            } else if let Some(rest_ty) = shape.rest {
                rest_ty
            } else {
                return false;
            };
            if !self.expr_assignable_to(expr, elem_ty, target_elem, depth + 1) {
                return false;
            }
        }
        true
    }

    fn unannotated_callback_assignable_to(
        &self,
        parameters: &[ParameterNode],
        body: Option<&FunctionBody>,
        target_type: TypeId,
        depth: usize,
    ) -> bool {
        if parameters
            .iter()
            .any(|p| p.data().type_annotation.is_some())
        {
            return false;
        }
        let Some(target_sig) = single_target_call_signature(self.model, target_type) else {
            return false;
        };
        let target_has_rest = target_sig.parameters().iter().any(|p| p.rest());
        let non_rest_count = parameters
            .iter()
            .filter(|p| !matches!(p.data().binding.data(), BindingPattern::Rest(_)))
            .count();
        if !target_has_rest && non_rest_count > target_sig.parameters().len() {
            return false;
        }

        let types = self.model.types();
        let ret_target = target_sig.return_type();
        if matches!(
            types.instantiation_type(ret_target),
            Type::Void | Type::Any | Type::Unknown
        ) {
            return true;
        }
        match body {
            Some(FunctionBody::Expression(body_expr)) => {
                let ty = self.infer_expr_type(body_expr);
                self.expr_assignable_to(body_expr, ty, ret_target, depth + 1)
            }
            Some(FunctionBody::Block(block)) => {
                let mut returns = Vec::new();
                collect_block_return_exprs(&block.data().statements, &mut returns);
                if returns.is_empty() {
                    accepts_undefined(types, ret_target)
                } else {
                    returns.into_iter().all(|ret_opt| match ret_opt {
                        Some(ret_expr) => {
                            let ty = self.infer_expr_type(ret_expr);
                            self.expr_assignable_to(ret_expr, ty, ret_target, depth + 1)
                        }
                        None => accepts_undefined(types, ret_target),
                    })
                }
            }
            None | Some(FunctionBody::Missing(_)) => false,
        }
    }

    fn first_excess_property_in_expr(
        &self,
        expr: &Expr,
        target_type: TypeId,
        depth: usize,
    ) -> Option<TextRange> {
        if depth >= MAX_LITERAL_ASSIGNABILITY_DEPTH {
            return None;
        }
        let expr = unwrap_parens(expr);
        let Expression::Object(literal) = expr.data() else {
            return None;
        };
        self.first_excess_property(literal, target_type, depth)
    }

    fn first_excess_property(
        &self,
        literal: &ObjectLiteral,
        target_type: TypeId,
        depth: usize,
    ) -> Option<TextRange> {
        if literal
            .members
            .iter()
            .any(|m| matches!(m.data(), ObjectMember::Spread(_)))
        {
            return None;
        }
        let target_obj = resolve_target_object_type(self.model, target_type, &mut HashSet::new())?;
        if !target_obj.call_signatures.is_empty()
            || !target_obj.construct_signatures.is_empty()
            || target_obj.properties().is_empty()
            || !target_obj.index_signatures.is_empty()
        {
            return None;
        }
        for member in &literal.members {
            let (name, value_expr) = match member.data() {
                ObjectMember::Property(prop) => {
                    (self.static_property_name(&prop.name), Some(&prop.value))
                }
                ObjectMember::Method(method) => (self.static_property_name(&method.name), None),
                ObjectMember::Spread(_) | ObjectMember::Missing(_) => (None, None),
            };
            let Some(name) = name else {
                continue;
            };
            let Some(target_prop) = target_obj.properties().iter().find(|p| p.name() == name)
            else {
                return Some(member.range());
            };
            if let Some(val_expr) = value_expr
                && let Some(nested) =
                    self.first_excess_property_in_expr(val_expr, target_prop.type_id(), depth + 1)
            {
                return Some(nested);
            }
        }
        None
    }

    fn static_property_name(&self, name: &PropertyName) -> Option<String> {
        enum_plan::cook_member_name(self.source, name).map(|cooked| semantic_property_key(&cooked))
    }
}

fn unwrap_parens(mut expr: &Expr) -> &Expr {
    while let Expression::Parenthesized(inner) = expr.data() {
        expr = inner;
    }
    expr
}

fn unwrap_declaration_stmt(mut stmt: &Stmt) -> &Stmt {
    loop {
        match stmt.data() {
            Statement::Export(ExportDeclaration::Named(ExportNamedDeclaration::Declaration(
                inner,
            )))
            | Statement::Declare(inner) => {
                stmt = inner;
            }
            _ => return stmt,
        }
    }
}

fn semantic_property_key(value: &EcmaString) -> String {
    const HEX: &[u8; 16] = b"0123456789ABCDEF";

    let mut key = String::with_capacity(value.as_units().len());
    for decoded in char::decode_utf16(value.as_units().iter().copied()) {
        match decoded {
            Ok('\0') => key.push_str("\0\0"),
            Ok(character) => key.push(character),
            Err(error) => {
                let unit = error.unpaired_surrogate();
                key.push('\0');
                key.push('u');
                for shift in [12, 8, 4, 0] {
                    key.push(HEX[usize::from((unit >> shift) & 0xF)] as char);
                }
            }
        }
    }
    key
}

fn unwrap_target_alias(types: &TypeTable, mut type_id: TypeId) -> TypeId {
    let mut seen = HashSet::new();
    while seen.insert(type_id) {
        if let Some(view) = types.applied_alias_view(type_id)
            && view != type_id
        {
            type_id = view;
            continue;
        }
        if let Some(target) = types.type_query_target(type_id)
            && target != type_id
        {
            type_id = target;
            continue;
        }
        break;
    }
    type_id
}

fn key_matches_index_param(types: &TypeTable, key: &str, param_type: TypeId) -> bool {
    match types.instantiation_type(param_type) {
        Type::Any | Type::Error | Type::String => true,
        Type::Number => key
            .parse::<f64>()
            .ok()
            .is_some_and(|num| format_number(num) == key),
        Type::Union(members) => members
            .iter()
            .any(|m| key_matches_index_param(types, key, *m)),
        _ => false,
    }
}

fn single_target_call_signature(
    model: &SemanticModel,
    target_type: TypeId,
) -> Option<FunctionSignature> {
    let mut sigs = Vec::new();
    collect_raw_function_signatures(model, target_type, &mut sigs, &mut HashSet::new());
    (sigs.len() == 1).then(|| sigs.into_iter().next()).flatten()
}

fn collect_raw_function_signatures(
    model: &SemanticModel,
    type_id: TypeId,
    out: &mut Vec<FunctionSignature>,
    visited: &mut HashSet<TypeId>,
) {
    if !visited.insert(type_id) {
        return;
    }
    let types = model.types();
    if let Some(view) = types.applied_alias_view(type_id)
        && view != type_id
    {
        collect_raw_function_signatures(model, view, out, visited);
        return;
    }
    match types.get(type_id) {
        Type::Function(sig) => out.push(sig.clone()),
        Type::ObjectType(obj) if !obj.call_signatures.is_empty() => {
            out.extend(obj.call_signatures.iter().cloned());
        }
        Type::Named(symbol) if types.interface_structure(*symbol).is_some() => {
            let view = types.named_structural_view(type_id);
            if view != type_id {
                collect_raw_function_signatures(model, view, out, visited);
            }
        }
        Type::Named(symbol) => {
            let resolved = model.symbol_type(*symbol);
            if resolved != type_id {
                collect_raw_function_signatures(model, resolved, out, visited);
            }
        }
        _ => {}
    }
}

fn collect_block_return_exprs<'s>(statements: &'s [Stmt], out: &mut Vec<Option<&'s Expr>>) {
    for stmt in statements {
        match stmt.data() {
            Statement::Return(ret) => out.push(ret.argument.as_deref()),
            Statement::Block(b) => collect_block_return_exprs(&b.data().statements, out),
            Statement::If(branch) => {
                collect_block_return_exprs(std::slice::from_ref(&branch.consequent), out);
                if let Some(alt) = &branch.alternate {
                    collect_block_return_exprs(std::slice::from_ref(alt), out);
                }
            }
            Statement::Switch(sw) => {
                for case in &sw.cases {
                    collect_block_return_exprs(&case.data().consequent, out);
                }
            }
            Statement::For(s) => collect_block_return_exprs(std::slice::from_ref(&s.body), out),
            Statement::ForIn(s) => collect_block_return_exprs(std::slice::from_ref(&s.body), out),
            Statement::ForOf(s) => collect_block_return_exprs(std::slice::from_ref(&s.body), out),
            Statement::While(s) => collect_block_return_exprs(std::slice::from_ref(&s.body), out),
            Statement::DoWhile(s) => collect_block_return_exprs(std::slice::from_ref(&s.body), out),
            Statement::Labeled(s) => collect_block_return_exprs(std::slice::from_ref(&s.body), out),
            Statement::Try(s) => {
                collect_block_return_exprs(&s.block.data().statements, out);
                if let Some(h) = &s.handler {
                    collect_block_return_exprs(&h.data().body.data().statements, out);
                }
                if let Some(f) = &s.finalizer {
                    collect_block_return_exprs(&f.data().statements, out);
                }
            }
            _ => {}
        }
    }
}

fn resolve_target_object_type<'m>(
    model: &'m SemanticModel,
    type_id: TypeId,
    visited: &mut HashSet<TypeId>,
) -> Option<std::borrow::Cow<'m, ObjectType>> {
    if !visited.insert(type_id) {
        return None;
    }
    let types = model.types();
    if let Some(view) = types.applied_alias_view(type_id)
        && view != type_id
    {
        return resolve_target_object_type(model, view, visited);
    }
    if let Some(view) = types.applied_class_view(type_id)
        && view != type_id
    {
        return resolve_target_object_type(model, view, visited);
    }
    match types.get(type_id) {
        Type::ObjectType(_) => types.current_object_view(type_id),
        Type::Named(symbol) if types.interface_structure(*symbol).is_some() => {
            let view = types.named_structural_view(type_id);
            if view != type_id {
                resolve_target_object_type(model, view, visited)
            } else {
                None
            }
        }
        Type::Named(symbol) => {
            let sym_ty = model.symbol_type(*symbol);
            if sym_ty != type_id {
                resolve_target_object_type(model, sym_ty, visited)
            } else {
                None
            }
        }
        _ => None,
    }
}

fn type_mentions_any_symbol(
    types: &TypeTable,
    type_id: TypeId,
    symbols: &[SymbolId],
    visited: &mut HashSet<TypeId>,
) -> bool {
    if !visited.insert(type_id) {
        return false;
    }
    match types.get(type_id) {
        Type::Named(sym) => symbols.contains(sym),
        Type::Array(elem) => type_mentions_any_symbol(types, *elem, symbols, visited),
        Type::Tuple(shape) => shape
            .all_element_types()
            .into_iter()
            .any(|elem| type_mentions_any_symbol(types, elem, symbols, visited)),
        Type::Union(members) | Type::Intersection(members) => members
            .iter()
            .any(|m| type_mentions_any_symbol(types, *m, symbols, visited)),
        Type::AppliedClass { arguments, .. } | Type::AppliedAlias { arguments, .. } => arguments
            .iter()
            .any(|arg| type_mentions_any_symbol(types, *arg, symbols, visited)),
        Type::ObjectType(obj) => {
            obj.properties()
                .iter()
                .any(|p| type_mentions_any_symbol(types, p.type_id(), symbols, visited))
                || obj.call_signatures.iter().any(|s| {
                    type_mentions_any_symbol(types, s.return_type(), symbols, visited)
                        || s.parameters()
                            .iter()
                            .any(|p| type_mentions_any_symbol(types, p.type_id(), symbols, visited))
                })
        }
        Type::Function(sig) => {
            type_mentions_any_symbol(types, sig.return_type(), symbols, visited)
                || sig
                    .parameters()
                    .iter()
                    .any(|p| type_mentions_any_symbol(types, p.type_id(), symbols, visited))
        }
        _ => false,
    }
}

fn is_unconstrained_index_key(types: &TypeTable, key_type: TypeId) -> bool {
    match types.instantiation_type(key_type) {
        Type::Any | Type::String | Type::Number | Type::Symbol => true,
        Type::Intersection(members) => members
            .iter()
            .all(|member| is_unconstrained_index_key(types, *member)),
        _ => false,
    }
}

fn contains_unknown_receiver(
    model: &SemanticModel,
    type_id: TypeId,
    visited: &mut HashSet<TypeId>,
) -> bool {
    if !visited.insert(type_id) {
        return false;
    }
    let types = model.types();
    if let Some(view) = types.applied_alias_view(type_id)
        && view != type_id
    {
        return contains_unknown_receiver(model, view, visited);
    }
    if let Some(target) = types.type_query_target(type_id)
        && target != type_id
    {
        return contains_unknown_receiver(model, target, visited);
    }
    match types.get(type_id) {
        Type::Unknown => true,
        Type::Union(members) => members
            .iter()
            .any(|member| contains_unknown_receiver(model, *member, visited)),
        Type::Named(symbol) => {
            if let Some(constraint) = types.type_parameter_constraint(*symbol) {
                constraint != type_id && contains_unknown_receiver(model, constraint, visited)
            } else {
                let resolved = model.symbol_type(*symbol);
                resolved != type_id && contains_unknown_receiver(model, resolved, visited)
            }
        }
        _ => false,
    }
}

fn is_permissive_callee(types: &TypeTable, callee_type: TypeId) -> bool {
    let mut visited = HashSet::new();
    let mut current = callee_type;
    while visited.insert(current) {
        let Some(view) = types.applied_alias_view(current) else {
            break;
        };
        if view == current {
            break;
        }
        current = view;
    }
    matches!(types.get(current), Type::Any | Type::Error)
}

fn has_construct_signatures(
    model: &SemanticModel,
    type_id: TypeId,
    visited: &mut HashSet<TypeId>,
) -> bool {
    if !visited.insert(type_id) {
        return false;
    }
    let types = model.types();
    if let Some(view) = types.applied_alias_view(type_id)
        && view != type_id
    {
        return has_construct_signatures(model, view, visited);
    }
    if let Some(target) = types.type_query_target(type_id)
        && target != type_id
    {
        return has_construct_signatures(model, target, visited);
    }
    if let Some(view) = types.applied_class_view(type_id)
        && view != type_id
    {
        return has_construct_signatures(model, view, visited);
    }
    match types.get(type_id) {
        Type::ConstructorType { structural, .. } => {
            has_construct_signatures(model, *structural, visited)
        }
        Type::ObjectType(object) => !object.construct_signatures.is_empty(),
        Type::Union(members) => {
            !members.is_empty()
                && members
                    .iter()
                    .all(|member| has_construct_signatures(model, *member, visited))
        }
        Type::Intersection(members) => members
            .iter()
            .any(|member| has_construct_signatures(model, *member, visited)),
        Type::Named(symbol) if types.interface_structure(*symbol).is_some() => {
            let view = types.named_structural_view(type_id);
            view != type_id && has_construct_signatures(model, view, visited)
        }
        Type::Named(symbol) => {
            let resolved = types
                .type_parameter_constraint(*symbol)
                .unwrap_or_else(|| model.symbol_type(*symbol));
            resolved != type_id && has_construct_signatures(model, resolved, visited)
        }
        _ => false,
    }
}

fn collect_call_signatures(
    model: &SemanticModel,
    type_id: TypeId,
    out: &mut Vec<SimpleSignature>,
    visited: &mut HashSet<TypeId>,
) {
    if !visited.insert(type_id) {
        return;
    }
    let types = model.types();
    if let Some(view) = types.applied_alias_view(type_id)
        && view != type_id
    {
        collect_call_signatures(model, view, out, visited);
        return;
    }
    if let Some(target) = types.type_query_target(type_id)
        && target != type_id
    {
        collect_call_signatures(model, target, out, visited);
        return;
    }
    if let Some(view) = types.applied_class_view(type_id)
        && view != type_id
    {
        collect_call_signatures(model, view, out, visited);
        return;
    }
    match types.get(type_id) {
        Type::Function(sig) => out.push(SimpleSignature::from_function_signature(sig)),
        Type::ObjectType(object) if !object.call_signatures.is_empty() => {
            if object.call_candidate_order.is_empty() {
                for sig in &object.call_signatures {
                    out.push(SimpleSignature::from_function_signature(sig));
                }
            } else {
                for &index in &object.call_candidate_order {
                    if let Some(sig) = object.call_signatures.get(index as usize) {
                        out.push(SimpleSignature::from_function_signature(sig));
                    }
                }
            }
        }
        Type::Intersection(members) => {
            for member in members {
                collect_call_signatures(model, *member, out, visited);
            }
        }
        Type::Named(symbol) if types.interface_structure(*symbol).is_some() => {
            let view = types.named_structural_view(type_id);
            if view != type_id {
                collect_call_signatures(model, view, out, visited);
            }
        }
        Type::Named(symbol) => {
            let resolved = types
                .type_parameter_constraint(*symbol)
                .unwrap_or_else(|| model.symbol_type(*symbol));
            if resolved != type_id {
                collect_call_signatures(model, resolved, out, visited);
            }
        }
        _ => {}
    }
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;

    use crate::checker::{
        ARGUMENT_COUNT_MISMATCH, ARGUMENT_NOT_ASSIGNABLE, EXCESS_PROPERTY,
        EXPRESSION_NOT_CONSTRUCTABLE, INVALID_INDEXED_ACCESS_KEY, ProgramCheckInput,
        ProgramCheckOptions, UNUSED_EXPECT_ERROR, check_program_with_options,
    };
    use crate::lint::{LintProfile, LintTable};
    use crate::source::{ScriptKind, SourceId, SourceText};
    use crate::{parser, scanner};

    fn codes_with(text: &str, options: ProgramCheckOptions) -> Vec<String> {
        codes_with_kind(text, ScriptKind::TypeScript, options)
    }

    fn codes_with_kind(text: &str, kind: ScriptKind, options: ProgramCheckOptions) -> Vec<String> {
        let source = Arc::new(SourceText::new(text).expect("valid test source"));
        let parsed = [parser::parse(scanner::scan(SourceId::new(0), kind, source))];
        let result = check_program_with_options(
            ProgramCheckInput {
                files: &parsed,
                edges: &[],
            },
            &LintTable::new(LintProfile::Default),
            options,
        );
        result
            .diagnostics()
            .iter()
            .filter(|d| !d.is_warning())
            .map(|d| d.code().as_str().to_owned())
            .collect()
    }

    #[test]
    fn legacy_callable_new_validates_arguments_when_no_implicit_any_is_false() {
        let sloppy = ProgramCheckOptions::standard();
        let strict = ProgramCheckOptions::standard().with_no_implicit_any(true);

        assert!(codes_with("function C(x: number) {}\nconst v = new C(42);", sloppy).is_empty());
        assert_eq!(
            codes_with("function C(x: number) {}\nnew C(42);", strict),
            [EXPRESSION_NOT_CONSTRUCTABLE.as_str()]
        );
        assert_eq!(
            codes_with("function C(x: number) {}\nnew C('bad');", sloppy),
            [ARGUMENT_NOT_ASSIGNABLE.as_str()]
        );
        assert_eq!(
            codes_with("function C(x: number) {}\nnew C();", sloppy),
            [ARGUMENT_COUNT_MISMATCH.as_str()]
        );
        assert_eq!(
            codes_with(
                "function C(opts: { a: number }) {}\nnew C({ a: 1, extra: true });",
                sloppy
            ),
            [EXCESS_PROPERTY.as_str()]
        );
        assert!(
            codes_with(
                "function C(x: number) {}\n// @ts-expect-error\nnew C('bad');",
                sloppy
            )
            .is_empty()
        );
    }

    #[test]
    fn shadowed_parameter_does_not_inherit_outer_overloads() {
        let sloppy = ProgramCheckOptions::standard();
        let src = "\
function C(x: number): void;
function C(x: any) {}
function useShadowed(C: (x: string) => void) {
    new C('ok');
    new (C)('ok');
}
new C(42);
";
        assert!(codes_with(src, sloppy).is_empty());
        assert_eq!(
            codes_with(
                "function C(x: number): void;
function C(x: any) {}
new C('bad');",
                sloppy
            ),
            [ARGUMENT_NOT_ASSIGNABLE.as_str()]
        );
        assert_eq!(
            codes_with(
                "\
function C(x: number): void;
function C(x: any) {}
function useShadowed(C: (x: string) => void) {
    new C(123);
}",
                sloppy
            ),
            [ARGUMENT_NOT_ASSIGNABLE.as_str()]
        );
    }

    #[test]
    fn generic_ast_overload_validates_type_parameter_constraints() {
        let sloppy = ProgramCheckOptions::standard();
        let ok_src = "\
function C<T extends string>(x: T): void;
function C(x: any) {}
new C('ok');
new C<'ok'>('ok');
";
        assert!(codes_with(ok_src, sloppy).is_empty());

        let bad_src = "\
function C<T extends string>(x: T): void;
function C(x: any) {}
new C(123);
";
        assert_eq!(
            codes_with(bad_src, sloppy),
            [ARGUMENT_NOT_ASSIGNABLE.as_str()]
        );
    }

    #[test]
    fn escaped_and_numeric_literal_property_keys_are_canonicalized() {
        let sloppy = ProgramCheckOptions::standard();
        let src = r#"
function C(opts: { a: number; 1: string }) {}
new C({ "\u0061": 42, 0x1: "ok" });
"#;
        assert!(codes_with(src, sloppy).is_empty());
    }

    #[test]
    fn fresh_literals_and_unannotated_callbacks_preserve_narrow_compatibility() {
        let sloppy = ProgramCheckOptions::standard();
        let src = "\
function WithObj(opts: { kind: 'ok'; pair: ['a', number] }) {}
new WithObj({ kind: 'ok', pair: ['a', 1] });
const assigned = new WithObj({ kind: 'ok', pair: ['a', 2] });
function WithCb(cb: (n: number) => 'ok') {}
new WithCb(n => 'ok');
";
        assert!(codes_with(src, sloppy).is_empty());

        let bad = "\
function WithObj(opts: { kind: 'ok' }) {}
new WithObj({ kind: 'nope' });
";
        assert_eq!(codes_with(bad, sloppy), [ARGUMENT_NOT_ASSIGNABLE.as_str()]);
    }

    #[test]
    fn dynamic_index_on_unknown_receiver_is_rejected_without_no_implicit_any() {
        let sloppy = ProgramCheckOptions::standard();
        assert_eq!(
            codes_with(
                "declare const x: unknown;\ndeclare const key: string;\nconst n: number = x[key];",
                sloppy
            ),
            [INVALID_INDEXED_ACCESS_KEY.as_str()]
        );
        assert_eq!(
            codes_with(
                "declare const x: unknown;\ndeclare const key: string;\nx?.[key];",
                sloppy
            ),
            [INVALID_INDEXED_ACCESS_KEY.as_str()]
        );
        assert!(
            codes_with(
                "declare const x: unknown;\ndeclare const key: string;\n// @ts-expect-error\nx[key];",
                sloppy
            )
            .is_empty()
        );
        assert_eq!(
            codes_with_kind(
                "declare const x: unknown;\ndeclare const k: string;\ndeclare namespace JSX { interface IntrinsicElements { div: any } }\nconst el = <div prop={x[k]}>{x[k]}</div>;",
                ScriptKind::TypeScriptReact,
                sloppy
            ),
            [
                INVALID_INDEXED_ACCESS_KEY.as_str(),
                INVALID_INDEXED_ACCESS_KEY.as_str()
            ]
        );
    }

    #[test]
    fn unused_expect_error_respects_active_no_implicit_any_setting() {
        let sloppy = ProgramCheckOptions::standard();
        let strict = ProgramCheckOptions::standard().with_no_implicit_any(true);

        let implicit_return = "interface Box {\n// @ts-expect-error\nget();\n}";
        assert_eq!(
            codes_with(implicit_return, sloppy),
            [UNUSED_EXPECT_ERROR.as_str()]
        );
        assert!(codes_with(implicit_return, strict).is_empty());

        let dynamic_index =
            "const bag = { a: 1 };\ndeclare const key: string;\n// @ts-expect-error\nbag[key];";
        assert_eq!(
            codes_with(dynamic_index, sloppy),
            [UNUSED_EXPECT_ERROR.as_str()]
        );
        assert!(codes_with(dynamic_index, strict).is_empty());
    }
}
