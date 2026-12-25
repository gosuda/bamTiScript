use std::borrow::Cow;
use std::collections::{BTreeMap, HashMap, HashSet};

use crate::{
    checker::{
        AnalysisFacts, HazardFact, ProgramSemanticModel, ResolvedModuleEdge, SemanticHazard,
        SemanticModel, SymbolKind, is_numeric_enum_initializer, relations::TypeRelations,
    },
    diagnostic::{Diagnostic, Recovered},
    lint::{LintTable, SourceDialect, rule_by_code},
    source::{SourceId, TextRange},
    syntax::*,
};

mod coercions;
mod control_flow;
mod enums;
mod flow_safety;
mod functions;
mod intrinsics;
mod members;
mod modules;
mod object_types;

pub(crate) struct SemanticRuleContext<'a> {
    source: &'a SourceFile,
    model: &'a SemanticModel,
    levels: &'a LintTable,
    dialect: SourceDialect,
}

impl<'a> SemanticRuleContext<'a> {
    fn diagnostic(
        &self,
        code: &'static str,
        range: TextRange,
        message: &'static str,
    ) -> Option<Diagnostic> {
        let rule = rule_by_code(code).expect("semantic rule code must be registered");
        Diagnostic::lint(
            self.levels.level_for_source(rule.id(), self.dialect),
            rule.id(),
            self.source.source_id(),
            range,
            message,
        )
    }
}

pub(crate) fn analyze(
    source: &SourceFile,
    model: &SemanticModel,
    _program: Option<&ProgramSemanticModel>,
    levels: &LintTable,
) -> Vec<Diagnostic> {
    let dialect = match source.script_kind() {
        crate::source::ScriptKind::JavaScript | crate::source::ScriptKind::JavaScriptReact => {
            SourceDialect::JavaScript
        }
        _ => SourceDialect::TypeScript,
    };
    let context = SemanticRuleContext {
        source,
        model,
        levels,
        dialect,
    };
    let mut diagnostics = Vec::new();
    object_types::analyze(&context, &mut diagnostics);
    functions::analyze(&context, &mut diagnostics);
    flow_safety::analyze(&context, &mut diagnostics);
    modules::analyze(&context, &mut diagnostics);
    members::analyze(&context, &mut diagnostics);
    enums::analyze(&context, &mut diagnostics);
    control_flow::analyze(&context, &mut diagnostics);
    intrinsics::analyze(&context, &mut diagnostics);
    coercions::analyze(&context, &mut diagnostics);
    diagnostics.sort();
    diagnostics
}

pub(crate) fn emit(
    context: &SemanticRuleContext<'_>,
    diagnostics: &mut Vec<Diagnostic>,
    hazard: SemanticHazard,
    code: &'static str,
    message: &'static str,
    help: &'static str,
) {
    let Some(rule) = crate::lint::rule_by_code(code) else {
        return;
    };
    let level = context.levels.level_for_source(rule.id(), context.dialect);
    if level == crate::lint::LintLevel::Allow {
        return;
    }
    for fact in context
        .model
        .facts()
        .hazards()
        .iter()
        .filter(|fact| fact.hazard == hazard)
    {
        if super::is_suppressed_by_comment(
            context.source.source_text(),
            fact.range.start(),
            rule.id(),
            level,
        ) {
            continue;
        }
        if let Some(mut diagnostic) = context.diagnostic(code, fact.range, message) {
            if let Some(note) = &fact.note {
                diagnostic = diagnostic.with_note(note.to_string());
            }
            diagnostics.push(diagnostic.with_help(help));
        }
    }
}

/// Builds immutable checker evidence from parsed nodes and resolved symbols.
pub(crate) fn collect_facts(source: &SourceFile, model: &SemanticModel) -> AnalysisFacts {
    let mut collector = AstFactCollector::new(source, model);
    collector.index_declarations(source.statements());
    collector.collect_called_names(source.statements());
    collector.visit_statements(source.statements());
    collector.finish()
}

#[derive(Clone)]
struct ClassFacts {
    base: Option<String>,
    accessors: HashSet<String>,
    methods: HashSet<String>,
}

struct AstFactCollector<'a> {
    source: &'a SourceFile,
    model: &'a SemanticModel,
    facts: AnalysisFacts,
    index_signature_types: HashSet<String>,
    numeric_enums: HashSet<String>,
    variable_types: HashMap<String, String>,
    readonly_aliases: HashSet<String>,
    called_names: HashSet<String>,
    safe_json_parses: HashSet<TextRange>,
    sorted_object_keys: HashSet<TextRange>,
    classes: HashMap<String, ClassFacts>,
    union_variants: HashMap<String, usize>,
}

impl<'a> AstFactCollector<'a> {
    fn new(source: &'a SourceFile, model: &'a SemanticModel) -> Self {
        Self {
            source,
            model,
            facts: AnalysisFacts::default(),
            index_signature_types: HashSet::new(),
            numeric_enums: HashSet::new(),
            variable_types: HashMap::new(),
            readonly_aliases: HashSet::new(),
            called_names: HashSet::new(),
            safe_json_parses: HashSet::new(),
            sorted_object_keys: HashSet::new(),
            classes: HashMap::new(),
            union_variants: HashMap::new(),
        }
    }

    fn finish(self) -> AnalysisFacts {
        self.facts
    }

    fn push(&mut self, hazard: SemanticHazard, range: TextRange) {
        self.facts.push(HazardFact {
            hazard,
            range,
            note: None,
        });
    }

    fn identifier(&self, identifier: &IdentifierNode) -> Cow<'_, str> {
        self.source
            .identifier_text(identifier.data().token())
            .unwrap_or_default()
    }

    fn property_name(&self, name: &PropertyName) -> Option<String> {
        match name {
            PropertyName::Identifier(identifier) => Some(self.identifier(identifier).into_owned()),
            PropertyName::Private(identifier) => self
                .source
                .token_text(identifier.data().token())
                .map(ToOwned::to_owned),
            PropertyName::String(string) => Some(
                self.source
                    .token_text(string.data().token())
                    .unwrap_or("")
                    .trim_matches(['\"', '\''])
                    .to_owned(),
            ),
            PropertyName::Number(number) => self
                .source
                .token_text(number.data().token())
                .map(ToOwned::to_owned),
            PropertyName::Computed(_) | PropertyName::Missing(_) => None,
        }
    }

    fn reference_type_name(&self, ty: &Ty) -> Option<String> {
        let TypeNode::Reference(reference) = ty.data() else {
            return None;
        };
        let EntityName::Identifier(identifier) = &reference.name else {
            return None;
        };
        Some(self.identifier(identifier).into_owned())
    }

    fn annotation_type_name(&self, annotation: &TypeAnnotationNode) -> Option<String> {
        match annotation.data().type_node.data() {
            TypeNode::Keyword(KeywordType::Number) => Some("number".to_owned()),
            _ => self.reference_type_name(&annotation.data().type_node),
        }
    }

    fn type_contains_undefined(ty: &Ty) -> bool {
        match ty.data() {
            TypeNode::Keyword(KeywordType::Any | KeywordType::Unknown | KeywordType::Undefined) => {
                true
            }
            TypeNode::Union(members) => members.iter().any(Self::type_contains_undefined),
            TypeNode::Parenthesized(inner) => Self::type_contains_undefined(inner),
            _ => false,
        }
    }

    fn type_is_readonly(ty: &Ty) -> bool {
        match ty.data() {
            TypeNode::Operator {
                operator: TypeOperator::Readonly,
                ..
            } => true,
            TypeNode::Object(object) => object.members.iter().any(|member| {
                matches!(
                    member.data(),
                    TypeMember::Property(TypePropertySignature { readonly: true, .. })
                        | TypeMember::Index(TypeIndexSignature { readonly: true, .. })
                )
            }),
            TypeNode::Parenthesized(inner) => Self::type_is_readonly(inner),
            _ => false,
        }
    }

    fn type_is_keyof_array(ty: &Ty) -> bool {
        match ty.data() {
            TypeNode::Array(element) => Self::type_is_keyof(element),
            TypeNode::Parenthesized(inner) => Self::type_is_keyof_array(inner),
            _ => false,
        }
    }

    fn type_is_keyof(ty: &Ty) -> bool {
        match ty.data() {
            TypeNode::Operator {
                operator: TypeOperator::Keyof,
                ..
            } => true,
            TypeNode::Parenthesized(inner) => Self::type_is_keyof(inner),
            _ => false,
        }
    }

    fn has_explicit_undefined_optional(&self, annotation: &Ty, initializer: &Expr) -> bool {
        let (TypeNode::Object(object_type), Expression::Object(object)) =
            (annotation.data(), initializer.data())
        else {
            return false;
        };
        object_type.members.iter().any(|member| {
            let TypeMember::Property(property) = member.data() else {
                return false;
            };
            if !property.optional
                || property.type_annotation.as_ref().is_some_and(|annotation| {
                    Self::type_contains_undefined(&annotation.data().type_node)
                })
            {
                return false;
            }
            let Some(expected_name) = self.property_name(&property.name) else {
                return false;
            };
            object.members.iter().any(|member| {
                let ObjectMember::Property(actual) = member.data() else {
                    return false;
                };
                self.property_name(&actual.name).as_deref() == Some(expected_name.as_str())
                    && self.is_global_identifier(&actual.value, "undefined")
            })
        })
    }

    fn is_global_identifier(&self, expression: &Expr, expected: &str) -> bool {
        let Expression::Identifier(identifier) = expression.data() else {
            return false;
        };
        if self.identifier(identifier) != expected {
            return false;
        }
        self.model
            .reference(identifier.id())
            .is_some_and(|symbol| self.model.symbol(symbol).kind() == SymbolKind::IntrinsicValue)
    }

    fn member_name(&self, member: &MemberExpression) -> Option<String> {
        match &member.property {
            MemberProperty::Named(identifier) => Some(self.identifier(identifier).into_owned()),
            _ => None,
        }
    }

    fn index_declarations(&mut self, statements: &[Stmt]) {
        for statement in statements {
            let statement = match statement.data() {
                Statement::Export(ExportDeclaration::Named(
                    ExportNamedDeclaration::Declaration(inner),
                )) => inner.data(),
                other => other,
            };
            if let Statement::Export(ExportDeclaration::Default(default)) = statement {
                if let ExportDefaultValue::Interface(interface) = &default.value
                    && interface
                        .members
                        .iter()
                        .any(|member| matches!(member.data(), TypeMember::Index(_)))
                {
                    self.index_signature_types
                        .insert(self.identifier(&interface.name).into_owned());
                }
                continue;
            }

            match statement {
                Statement::Interface(interface) => {
                    if interface
                        .members
                        .iter()
                        .any(|member| matches!(member.data(), TypeMember::Index(_)))
                    {
                        self.index_signature_types
                            .insert(self.identifier(&interface.name).into_owned());
                    }
                }
                Statement::TypeAlias(alias) => {
                    if let TypeNode::Union(members) = alias.type_node.data() {
                        self.union_variants
                            .insert(self.identifier(&alias.name).into_owned(), members.len());
                    }
                }
                Statement::Enum(enumeration) => {
                    if enumeration.members.iter().all(|member| {
                        member
                            .data()
                            .initializer
                            .as_deref()
                            .is_none_or(is_numeric_enum_initializer)
                    }) {
                        self.numeric_enums
                            .insert(self.identifier(&enumeration.name).into_owned());
                    }
                }
                Statement::Class(class) => {
                    let Some(name) = class
                        .name
                        .as_ref()
                        .map(|name| self.identifier(name).into_owned())
                    else {
                        continue;
                    };
                    let base = class.extends.as_ref().and_then(|heritage| {
                        let Expression::Identifier(identifier) = heritage.expression.data() else {
                            return None;
                        };
                        Some(self.identifier(identifier).into_owned())
                    });
                    let mut accessors = HashSet::new();
                    let mut methods = HashSet::new();
                    for member in &class.members {
                        if let ClassMember::Method(method) = member.data()
                            && let Some(member_name) = self.property_name(&method.name)
                        {
                            methods.insert(member_name.clone());
                            if matches!(
                                method.modifier,
                                PropertyModifier::Get | PropertyModifier::Set
                            ) {
                                accessors.insert(member_name);
                            }
                        }
                    }
                    self.classes.insert(
                        name,
                        ClassFacts {
                            base,
                            accessors,
                            methods,
                        },
                    );
                }
                _ => {}
            }
        }
    }

    fn collect_called_names(&mut self, statements: &[Stmt]) {
        for statement in statements {
            self.collect_calls_statement(statement);
        }
    }

    fn collect_calls_statement(&mut self, statement: &Stmt) {
        match statement.data() {
            Statement::Variable(variable) => {
                for declaration in &variable.declarations {
                    if let Some(initializer) = &declaration.data().initializer {
                        self.collect_calls_expr(initializer);
                    }
                }
            }
            Statement::Expression(statement) => self.collect_calls_expr(&statement.expression),
            Statement::Block(block) => self.collect_called_names(&block.data().statements),
            Statement::Function(function) => {
                self.collect_calls_body(function.function.body.as_ref())
            }
            Statement::Class(class) => self.collect_calls_class(class),
            Statement::If(branch) => {
                self.collect_calls_expr(&branch.test);
                self.collect_calls_statement(&branch.consequent);
                if let Some(alternate) = &branch.alternate {
                    self.collect_calls_statement(alternate);
                }
            }
            Statement::Return(statement) => {
                if let Some(argument) = &statement.argument {
                    self.collect_calls_expr(argument);
                }
            }
            Statement::Export(ExportDeclaration::Named(ExportNamedDeclaration::Declaration(
                inner,
            )))
            | Statement::Declare(inner) => self.collect_calls_statement(inner),
            Statement::Export(ExportDeclaration::Default(default)) => match &default.value {
                ExportDefaultValue::Function(function) => {
                    self.collect_calls_body(function.body.as_ref())
                }
                ExportDefaultValue::Class(class) => self.collect_calls_class(class),
                ExportDefaultValue::Expression(expression) => self.collect_calls_expr(expression),
                ExportDefaultValue::Interface(_) | ExportDefaultValue::Missing(_) => {}
            },
            Statement::Export(ExportDeclaration::Assignment(expression)) => {
                self.collect_calls_expr(expression)
            }
            Statement::Namespace(namespace) => {
                self.collect_called_names(&namespace.body.data().statements)
            }
            Statement::Switch(switch) => {
                self.collect_calls_expr(&switch.discriminant);
                for case in &switch.cases {
                    if let Some(test) = &case.data().test {
                        self.collect_calls_expr(test);
                    }
                    self.collect_called_names(&case.data().consequent);
                }
            }
            Statement::For(statement) => {
                if let Some(initializer) = &statement.initializer {
                    match initializer {
                        ForInitializer::Variable(variable) => {
                            for declaration in &variable.declarations {
                                if let Some(initializer) = &declaration.data().initializer {
                                    self.collect_calls_expr(initializer);
                                }
                            }
                        }
                        ForInitializer::Expression(expression) => {
                            self.collect_calls_expr(expression)
                        }
                    }
                }
                if let Some(test) = &statement.test {
                    self.collect_calls_expr(test);
                }
                if let Some(update) = &statement.update {
                    self.collect_calls_expr(update);
                }
                self.collect_calls_statement(&statement.body);
            }
            Statement::ForIn(statement) => {
                self.collect_calls_expr(&statement.object);
                self.collect_calls_statement(&statement.body);
            }
            Statement::ForOf(statement) => {
                self.collect_calls_expr(&statement.iterable);
                self.collect_calls_statement(&statement.body);
            }
            Statement::While(statement) => {
                self.collect_calls_expr(&statement.test);
                self.collect_calls_statement(&statement.body);
            }
            Statement::DoWhile(statement) => {
                self.collect_calls_statement(&statement.body);
                self.collect_calls_expr(&statement.test);
            }
            Statement::Try(statement) => {
                self.collect_called_names(&statement.block.data().statements);
                if let Some(handler) = &statement.handler {
                    self.collect_called_names(&handler.data().body.data().statements);
                }
                if let Some(finalizer) = &statement.finalizer {
                    self.collect_called_names(&finalizer.data().statements);
                }
            }
            Statement::With(statement) => {
                self.collect_calls_expr(&statement.object);
                self.collect_calls_statement(&statement.body);
            }
            Statement::Labeled(statement) => self.collect_calls_statement(&statement.body),
            Statement::Throw(statement) => self.collect_calls_expr(&statement.argument),
            Statement::Enum(enumeration) => {
                for member in &enumeration.members {
                    if let Some(initializer) = &member.data().initializer {
                        self.collect_calls_expr(initializer);
                    }
                }
            }
            Statement::Import(_)
            | Statement::ImportEquals(_)
            | Statement::Export(ExportDeclaration::All(_))
            | Statement::Export(ExportDeclaration::Named(ExportNamedDeclaration::Specifiers {
                ..
            }))
            | Statement::Interface(_)
            | Statement::TypeAlias(_)
            | Statement::Empty
            | Statement::Break(_)
            | Statement::Continue(_)
            | Statement::Debugger
            | Statement::Missing(_) => {}
        }
    }

    fn collect_calls_class(&mut self, class: &ClassDeclaration) {
        for member in &class.members {
            match member.data() {
                ClassMember::Constructor(constructor) => {
                    self.collect_called_names(&constructor.body.data().statements)
                }
                ClassMember::Method(method) => {
                    self.collect_calls_body(method.function.body.as_ref())
                }
                ClassMember::Property(property) => {
                    if let Some(initializer) = &property.initializer {
                        self.collect_calls_expr(initializer);
                    }
                }
                ClassMember::AutoAccessor(accessor) => {
                    if let Some(initializer) = &accessor.initializer {
                        self.collect_calls_expr(initializer);
                    }
                }
                ClassMember::StaticBlock(block) => {
                    self.collect_called_names(&block.data().statements)
                }
                _ => {}
            }
        }
    }

    fn collect_calls_body(&mut self, body: Option<&FunctionBody>) {
        match body {
            Some(FunctionBody::Block(block)) => self.collect_called_names(&block.data().statements),
            Some(FunctionBody::Expression(expression)) => self.collect_calls_expr(expression),
            _ => {}
        }
    }

    fn collect_calls_expr(&mut self, expression: &Expr) {
        match expression.data() {
            Expression::Call(call) => {
                if let Expression::Identifier(identifier) = call.callee.data() {
                    self.called_names
                        .insert(self.identifier(identifier).into_owned());
                }
                if let Expression::Member(member) = call.callee.data()
                    && self.member_name(member).as_deref() == Some("sort")
                    && let Expression::Call(inner) = member.object.data()
                    && self.is_object_keys_call(inner)
                {
                    self.sorted_object_keys.insert(member.object.range());
                }
                self.collect_calls_expr(&call.callee);
                for argument in &call.arguments {
                    if let CallArgument::Expression(argument) = argument {
                        self.collect_calls_expr(argument);
                    }
                }
            }
            Expression::Member(member) => self.collect_calls_expr(&member.object),
            Expression::Parenthesized(inner)
            | Expression::NonNull(NonNullExpression { expression: inner }) => {
                self.collect_calls_expr(inner)
            }
            Expression::Binary(binary) => {
                self.collect_calls_expr(&binary.left);
                self.collect_calls_expr(&binary.right);
            }
            Expression::Arrow(arrow) => self.collect_calls_body(Some(&arrow.body)),
            Expression::Function(function) => {
                self.collect_calls_body(function.function.body.as_ref())
            }
            _ => {}
        }
    }

    fn visit_statements(&mut self, statements: &[Stmt]) {
        for statement in statements {
            self.visit_statement(statement, false);
        }
    }

    fn visit_statement(&mut self, statement: &Stmt, in_constructor: bool) {
        match statement.data() {
            Statement::Variable(variable) => self.visit_variable(variable),
            Statement::Function(function) => self.visit_function(&function.function),
            Statement::Class(class) => self.visit_class(class),
            Statement::Block(block) => self.visit_statements(&block.data().statements),
            Statement::Expression(statement) => {
                self.visit_expr(&statement.expression, in_constructor)
            }
            Statement::If(branch) => {
                self.visit_expr(&branch.test, in_constructor);
                self.visit_statement(&branch.consequent, in_constructor);
                if let Some(alternate) = &branch.alternate {
                    self.visit_statement(alternate, in_constructor);
                }
            }
            Statement::Switch(switch) => {
                self.visit_switch(statement.range(), switch);
                self.visit_expr(&switch.discriminant, in_constructor);
                for case in &switch.cases {
                    if let Some(test) = &case.data().test {
                        self.visit_expr(test, in_constructor);
                    }
                    self.visit_statements(&case.data().consequent);
                }
            }
            Statement::For(statement) => {
                if let Some(initializer) = &statement.initializer {
                    match initializer {
                        ForInitializer::Variable(variable) => self.visit_variable(variable),
                        ForInitializer::Expression(expression) => {
                            self.visit_expr(expression, in_constructor)
                        }
                    }
                }
                if let Some(test) = &statement.test {
                    self.visit_expr(test, in_constructor);
                }
                if let Some(update) = &statement.update {
                    self.visit_expr(update, in_constructor);
                }
                self.visit_statement(&statement.body, in_constructor);
            }
            Statement::ForIn(statement) => {
                if let ForBinding::Variable(variable) = &statement.binding {
                    self.visit_variable(variable);
                }
                self.visit_expr(&statement.object, in_constructor);
                self.visit_statement(&statement.body, in_constructor);
            }
            Statement::ForOf(statement) => {
                if let ForBinding::Variable(variable) = &statement.binding {
                    self.visit_variable(variable);
                }
                self.visit_expr(&statement.iterable, in_constructor);
                self.visit_statement(&statement.body, in_constructor);
            }
            Statement::While(statement) => {
                self.visit_expr(&statement.test, in_constructor);
                self.visit_statement(&statement.body, in_constructor);
            }
            Statement::DoWhile(statement) => {
                self.visit_statement(&statement.body, in_constructor);
                self.visit_expr(&statement.test, in_constructor);
            }
            Statement::With(statement) => {
                self.visit_expr(&statement.object, in_constructor);
                self.visit_statement(&statement.body, in_constructor);
            }
            Statement::Labeled(statement) => self.visit_statement(&statement.body, in_constructor),
            Statement::Return(statement) => {
                if let Some(argument) = &statement.argument {
                    self.visit_expr(argument, in_constructor);
                }
            }
            Statement::Throw(statement) => self.visit_expr(&statement.argument, in_constructor),
            Statement::Enum(enumeration) => {
                for member in &enumeration.members {
                    if let Some(initializer) = &member.data().initializer {
                        self.visit_expr(initializer, in_constructor);
                    }
                }
            }
            Statement::Export(ExportDeclaration::Default(export)) => match &export.value {
                ExportDefaultValue::Function(function) => self.visit_function(function),
                ExportDefaultValue::Class(class) => self.visit_class(class),
                ExportDefaultValue::Expression(expression) => {
                    self.visit_expr(expression, in_constructor)
                }
                ExportDefaultValue::Missing(_) => {}
                ExportDefaultValue::Interface(_) => {}
            },
            Statement::Export(ExportDeclaration::Assignment(expression)) => {
                self.visit_expr(expression, in_constructor)
            }
            Statement::Export(ExportDeclaration::Named(ExportNamedDeclaration::Declaration(
                inner,
            )))
            | Statement::Declare(inner) => self.visit_statement(inner, in_constructor),
            Statement::Namespace(namespace) => {
                self.visit_statements(&namespace.body.data().statements)
            }
            Statement::Try(statement) => {
                self.visit_statements(&statement.block.data().statements);
                if let Some(handler) = &statement.handler {
                    self.visit_statements(&handler.data().body.data().statements);
                }
                if let Some(finalizer) = &statement.finalizer {
                    self.visit_statements(&finalizer.data().statements);
                }
            }
            _ => {}
        }
    }

    fn visit_variable(&mut self, variable: &VariableDeclaration) {
        for declaration in &variable.declarations {
            let declaration = declaration.data();
            let binding_name = match declaration.binding.data() {
                BindingPattern::Identifier(identifier) => {
                    Some(self.identifier(identifier).into_owned())
                }
                _ => None,
            };
            let annotation_name = declaration
                .type_annotation
                .as_ref()
                .and_then(|annotation| self.annotation_type_name(annotation));
            if let (Some(name), Some(type_name)) = (&binding_name, &annotation_name) {
                self.variable_types.insert(name.clone(), type_name.clone());
            }
            if let Some(initializer) = &declaration.initializer {
                if declaration
                    .type_annotation
                    .as_ref()
                    .is_some_and(|annotation| {
                        matches!(
                            annotation.data().type_node.data(),
                            TypeNode::Keyword(KeywordType::Unknown)
                        )
                    })
                    && self.is_json_parse_expr(initializer)
                {
                    self.safe_json_parses.insert(initializer.range());
                }
                if let (Some(alias), Expression::Member(_)) = (&binding_name, initializer.data())
                    && self.called_names.contains(alias)
                {
                    self.push(SemanticHazard::DetachedMethod, initializer.range());
                }
                if let (Some(alias), Expression::Identifier(source)) =
                    (&binding_name, initializer.data())
                    && declaration
                        .type_annotation
                        .as_ref()
                        .is_some_and(|annotation| {
                            Self::type_is_readonly(&annotation.data().type_node)
                        })
                {
                    self.readonly_aliases
                        .insert(self.identifier(source).into_owned());
                    self.readonly_aliases.insert(alias.clone());
                }
                if let (Some(target), Expression::Identifier(source)) =
                    (annotation_name.as_deref(), initializer.data())
                    && let Some(source_type) =
                        self.variable_types.get(self.identifier(source).as_ref())
                    && ((target == "number" && self.numeric_enums.contains(source_type))
                        || (self.numeric_enums.contains(target) && source_type == "number"))
                {
                    self.push(SemanticHazard::NumericEnumNumber, initializer.range());
                }
                if let Some(annotation) = &declaration.type_annotation
                    && self
                        .has_explicit_undefined_optional(&annotation.data().type_node, initializer)
                {
                    self.push(
                        SemanticHazard::ExplicitUndefinedOptional,
                        initializer.range(),
                    );
                }
                if let Some(annotation) = &declaration.type_annotation
                    && let TypeNode::Function(expected) = annotation.data().type_node.data()
                    && let Expression::Arrow(actual) = initializer.data()
                {
                    if expected.parameters.len() > actual.parameters.len() {
                        self.push(SemanticHazard::FewerCallbackParameters, initializer.range());
                    }
                    if matches!(
                        expected.return_type.data(),
                        TypeNode::Keyword(KeywordType::Void)
                    ) && matches!(&actual.body, FunctionBody::Expression(_))
                    {
                        self.push(SemanticHazard::ValueReturnedToVoid, initializer.range());
                    }
                }
                self.visit_expr(initializer, false);
            }
        }
    }

    fn visit_function(&mut self, function: &FunctionLike) {
        let mut shadowed_types = Vec::new();
        for parameter in &function.parameters {
            if let (BindingPattern::Identifier(identifier), Some(annotation)) = (
                parameter.data().binding.data(),
                parameter.data().type_annotation.as_ref(),
            ) && let Some(type_name) = self.reference_type_name(&annotation.data().type_node)
            {
                let name = self.identifier(identifier).into_owned();
                shadowed_types.push((name.clone(), self.variable_types.insert(name, type_name)));
            }
            if parameter.data().type_annotation.is_none() {
                self.push(SemanticHazard::ImplicitAny, parameter.range());
            }
            if let Some(initializer) = &parameter.data().initializer {
                self.visit_expr(initializer, false);
            }
        }
        self.visit_body(function.body.as_ref(), false);
        for (name, previous) in shadowed_types {
            if let Some(previous) = previous {
                self.variable_types.insert(name, previous);
            } else {
                self.variable_types.remove(&name);
            }
        }
    }
}

mod collector_body;
pub(crate) use self::collector_body::collect_program_facts;
#[allow(unused_imports)]
use self::collector_body::*;

#[cfg(test)]
mod tests;
