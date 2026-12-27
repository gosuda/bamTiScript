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

use super::binder::{FunctionSignature, ObjectType, SymbolId, Type, TypeId, TypeTable};
use super::relations::TypeRelations;
use super::{
    ARGUMENT_COUNT_MISMATCH, ARGUMENT_COUNT_MISMATCH_MESSAGE, ARGUMENT_NOT_ASSIGNABLE,
    ARGUMENT_NOT_ASSIGNABLE_MESSAGE, EXCESS_PROPERTY, EXCESS_PROPERTY_MESSAGE,
    INVALID_INDEXED_ACCESS_KEY, INVALID_INDEXED_ACCESS_KEY_MESSAGE, ProgramCheckOptions,
    SemanticModel, UNUSED_EXPECT_ERROR,
};
use crate::diagnostic::{Diagnostic, DiagnosticCode};
use crate::enum_plan;
use crate::source::{ScriptKind, TextRange};
use crate::syntax::{
    ArrayElement, AssignmentTarget, AssignmentTargetNode, BindingPattern, CallArgument,
    ClassDeclaration, ClassMember, ExportDeclaration, ExportDefaultValue, ExportNamedDeclaration,
    Expr, Expression, ForBinding, ForInitializer, FunctionBody, FunctionLike, JsxAttribute,
    JsxAttributeValue, JsxChild, MemberProperty, NewExpression, ObjectLiteral, ObjectMember,
    PropertyName, SourceFile, Statement, Stmt, TokenKind, VariableDeclaration,
};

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

    let mut suppressions = collect_suppressions(source);
    let mut validator = PermissiveValidator {
        source,
        model,
        options,
        relations: TypeRelations::new(model.types()),
        suppressions: &mut suppressions,
        diagnostics,
        declared_overloads: Vec::new(),
    };
    validator.collect_scope_overloads(source.statements());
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
        Type::Void => true,
        Type::Union(members) => members
            .iter()
            .any(|member| matches!(types.instantiation_type(*member), Type::Void)),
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
    declared_overloads: Vec<HashMap<String, Vec<SimpleSignature>>>,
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

    fn collect_scope_overloads(&mut self, statements: &[Stmt]) {
        let mut scope_map: HashMap<String, Vec<SimpleSignature>> = HashMap::new();
        for stmt in statements {
            let inner = match stmt.data() {
                Statement::Export(ExportDeclaration::Named(
                    ExportNamedDeclaration::Declaration(inner),
                )) => inner,
                _ => stmt,
            };
            if let Statement::Function(func_decl) = inner.data()
                && func_decl.function.body.is_none()
                && let Some(name_node) = &func_decl.function.name
                && let Some(name) = self.source.identifier_text(name_node.data().token())
            {
                let sig = self.build_ast_signature(&func_decl.function);
                scope_map.entry(name.into_owned()).or_default().push(sig);
            }
        }
        self.declared_overloads.push(scope_map);
    }

    fn build_ast_signature(&self, func: &FunctionLike) -> SimpleSignature {
        let (type_param_count, min_type_params) =
            func.type_parameters.as_ref().map_or((0, 0), |list| {
                let total = list.parameters.len();
                let required = list
                    .parameters
                    .iter()
                    .rposition(|param| param.data().default.is_none())
                    .map_or(0, |idx| idx + 1);
                (total, required)
            });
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
                rest: param.rest,
            });
        }
        SimpleSignature {
            type_param_count,
            min_type_params,
            type_param_symbols: Vec::new(),
            type_param_constraints: Vec::new(),
            params,
        }
    }

    fn lookup_ast_overloads(&self, name: &str) -> Option<&[SimpleSignature]> {
        for scope in self.declared_overloads.iter().rev() {
            if let Some(sigs) = scope.get(name)
                && !sigs.is_empty()
            {
                return Some(sigs.as_slice());
            }
        }
        None
    }

    fn visit_statements(&mut self, statements: &[Stmt]) {
        for statement in statements {
            self.visit_statement(statement);
        }
    }

    fn visit_block_statements(&mut self, statements: &[Stmt]) {
        self.collect_scope_overloads(statements);
        self.visit_statements(statements);
        self.declared_overloads.pop();
    }

    fn visit_statement(&mut self, statement: &Stmt) {
        match statement.data() {
            Statement::Variable(variable) => self.visit_variable(variable),
            Statement::Function(function) => self.visit_function(&function.function),
            Statement::Class(class) => self.visit_class(class),
            Statement::Block(block) => self.visit_block_statements(&block.data().statements),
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
                    self.visit_block_statements(&case.data().consequent);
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
                self.visit_block_statements(&namespace.body.data().statements);
            }
            Statement::Try(statement) => {
                self.visit_block_statements(&statement.block.data().statements);
                if let Some(handler) = &statement.handler {
                    self.visit_block_statements(&handler.data().body.data().statements);
                }
                if let Some(finalizer) = &statement.finalizer {
                    self.visit_block_statements(&finalizer.data().statements);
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

    fn visit_function(&mut self, function: &FunctionLike) {
        for parameter in &function.parameters {
            if let Some(initializer) = &parameter.data().initializer {
                self.visit_expr(initializer);
            }
        }
        self.visit_body(function.body.as_ref());
    }

    fn visit_body(&mut self, body: Option<&FunctionBody>) {
        match body {
            Some(FunctionBody::Block(block)) => {
                self.visit_block_statements(&block.data().statements);
            }
            Some(FunctionBody::Expression(expression)) => self.visit_expr(expression),
            _ => {}
        }
    }

    fn visit_class(&mut self, class: &ClassDeclaration) {
        if let Some(super_class) = &class.super_class {
            self.visit_expr(super_class);
        }
        for member in &class.members {
            match member.data() {
                ClassMember::Constructor(constructor) => {
                    for parameter in &constructor.parameters {
                        if let Some(initializer) = &parameter.data().initializer {
                            self.visit_expr(initializer);
                        }
                    }
                    self.visit_block_statements(&constructor.body.data().statements);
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
                    self.visit_block_statements(&block.data().statements);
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
                for elem in pattern.elements.iter().flatten() {
                    self.visit_assignment_target(&elem.target);
                    if let Some(init) = &elem.initializer {
                        self.visit_expr(init);
                    }
                }
            }
            _ => {}
        }
    }

    fn visit_jsx_children(&mut self, children: &[JsxChild]) {
        for child in children {
            match child {
                JsxChild::Expression(expr_container) => {
                    if let Some(expr) = &expr_container.expression {
                        self.visit_expr(expr);
                    }
                }
                JsxChild::Element(elem) => {
                    self.visit_jsx_attributes(&elem.opening.attributes);
                    self.visit_jsx_children(&elem.children);
                }
                JsxChild::Fragment(frag) => self.visit_jsx_children(&frag.children),
                JsxChild::SelfClosing(self_closing) => {
                    self.visit_jsx_attributes(&self_closing.attributes);
                }
                JsxChild::Text(_) => {}
            }
        }
    }

    fn visit_jsx_attributes(&mut self, attributes: &[JsxAttribute]) {
        for attr in attributes {
            match attr {
                JsxAttribute::Named(named) => {
                    if let Some(JsxAttributeValue::Expression(container)) = &named.value
                        && let Some(expr) = &container.expression
                    {
                        self.visit_expr(expr);
                    }
                }
                JsxAttribute::Spread(spread) => self.visit_expr(&spread.argument),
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
                for parameter in &arrow.parameters {
                    if let Some(initializer) = &parameter.data().initializer {
                        self.visit_expr(initializer);
                    }
                }
                self.visit_body(Some(&arrow.body));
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
                self.visit_jsx_attributes(&elem.opening.attributes);
                self.visit_jsx_children(&elem.children);
            }
            Expression::JsxFragment(frag) => self.visit_jsx_children(&frag.children),
            Expression::JsxSelfClosingElement(self_closing) => {
                self.visit_jsx_attributes(&self_closing.attributes);
            }
            _ => {}
        }
    }

    fn check_dynamic_unknown_index(&mut self, receiver: &Expr, key_expr: &Expr) {
        let Some(object_type) = self.model.node_type(receiver.id()) else {
            return;
        };
        let Some(key_type) = self.model.node_type(key_expr.id()) else {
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

    fn check_legacy_callable_new(&mut self, new_expr: &NewExpression, expr_range: TextRange) {
        let Some(callee_type) = self.model.node_type(new_expr.callee.id()) else {
            return;
        };
        let types = self.model.types();
        if is_permissive_callee(types, callee_type)
            || has_construct_signatures(self.model, callee_type, &mut HashSet::new())
        {
            return;
        }
        let candidates = if let Expression::Identifier(ident) = new_expr.callee.data()
            && let Some(name) = self.source.identifier_text(ident.data().token())
            && let Some(ast_overloads) = self.lookup_ast_overloads(name.as_ref())
        {
            ast_overloads.to_vec()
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
            let Some(arg_type) = self.model.node_type(arg_expr.id()) else {
                continue;
            };
            let target_type =
                self.resolve_param_target_type(sig, param, arg_type, &mut inferred_map);
            let Some(target_type) = target_type else {
                continue;
            };
            if let Expression::Object(obj_lit) = arg_expr.data()
                && let Some(excess_range) = self.first_excess_property(obj_lit, target_type)
            {
                mismatches.push(NewMismatch::ExcessProperty(excess_range));
                continue;
            }
            if !self.is_assignable(arg_type, target_type) {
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
        arg_type: TypeId,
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
            && let Some(tp_idx) = sig.type_param_symbols.iter().position(|tp| tp == sym)
        {
            if let Some(&bound) = inferred_map.get(sym) {
                return Some(bound);
            }
            if let Some(Some(constraint)) = sig.type_param_constraints.get(tp_idx)
                && !self.is_assignable(arg_type, *constraint)
            {
                return Some(*constraint);
            }
            inferred_map.insert(*sym, arg_type);
            return Some(arg_type);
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

    fn first_excess_property(
        &self,
        literal: &ObjectLiteral,
        target_type: TypeId,
    ) -> Option<TextRange> {
        if literal
            .members
            .iter()
            .any(|m| matches!(m.data(), ObjectMember::Spread(_)))
        {
            return None;
        }
        let target_obj = resolve_target_object_type(self.model, target_type, &mut HashSet::new())?;
        if target_obj.properties().is_empty() || !target_obj.index_signatures.is_empty() {
            return None;
        }
        for member in &literal.members {
            let name = match member.data() {
                ObjectMember::Property(prop) => self.static_property_name(&prop.name),
                ObjectMember::Method(method) => self.static_property_name(&method.name),
                ObjectMember::Spread(_) | ObjectMember::Missing(_) => None,
            };
            let Some(name) = name else {
                continue;
            };
            let known = target_obj
                .properties()
                .iter()
                .any(|prop| prop.name() == name);
            if !known {
                return Some(member.range());
            }
        }
        None
    }

    fn static_property_name(&self, name: &PropertyName) -> Option<String> {
        match name {
            PropertyName::Identifier(ident) => self
                .source
                .identifier_text(ident.data().token())
                .map(std::borrow::Cow::into_owned),
            PropertyName::String(s) => self
                .source
                .token_text(s.data().token())
                .map(|raw| raw.trim_matches(['"', '\'']).to_owned()),
            PropertyName::Number(n) => self
                .source
                .token_text(n.data().token())
                .map(ToOwned::to_owned),
            PropertyName::Private(_) | PropertyName::Computed(_) | PropertyName::Missing(_) => None,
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
        let source = Arc::new(SourceText::new(text).expect("valid test source"));
        let parsed = [parser::parse(scanner::scan(
            SourceId::new(0),
            ScriptKind::TypeScript,
            source,
        ))];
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
    }

    #[test]
    fn unused_expect_error_respects_active_no_implicit_any_setting() {
        let sloppy = ProgramCheckOptions::standard();
        let strict = ProgramCheckOptions::standard().with_no_implicit_any(true);

        let implicit_param = "// @ts-expect-error\nfunction id(value) { return value; }";
        assert_eq!(
            codes_with(implicit_param, sloppy),
            [UNUSED_EXPECT_ERROR.as_str()]
        );
        assert!(codes_with(implicit_param, strict).is_empty());

        let dynamic_index =
            "const bag = { a: 1 };\ndeclare const key: string;\n// @ts-expect-error\nbag[key];";
        assert_eq!(
            codes_with(dynamic_index, sloppy),
            [UNUSED_EXPECT_ERROR.as_str()]
        );
        assert!(codes_with(dynamic_index, strict).is_empty());
    }
}
