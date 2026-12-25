use super::*;

pub(super) fn collect_pattern_names(file: &SourceFile, pattern: &Pattern, names: &mut Vec<String>) {
    match pattern.data() {
        BindingPattern::Identifier(ident) => names.push(identifier_text(file, ident)),
        BindingPattern::Object(object) => {
            for property in &object.properties {
                collect_pattern_names(file, &property.binding, names);
            }
        }
        BindingPattern::Array(array) => {
            for element in &array.elements {
                if let ArrayBindingElement::Binding(binding) = element {
                    collect_pattern_names(file, binding, names);
                }
            }
        }
        BindingPattern::Rest(rest) => collect_pattern_names(file, &rest.argument, names),
        BindingPattern::Assignment(assignment) => {
            collect_pattern_names(file, &assignment.left, names);
        }
        BindingPattern::Missing(_) => {}
    }
}

/// Declared value names of a statement, for export assignment generation.
pub(super) fn declared_binding_names(file: &SourceFile, statement: &Stmt) -> Vec<String> {
    match statement.data() {
        Statement::Variable(declaration) => {
            let mut names = Vec::new();
            for declarator in &declaration.declarations {
                collect_pattern_names(file, &declarator.data().binding, &mut names);
            }
            names
        }
        Statement::Enum(declaration) if !declaration.is_const => {
            vec![raw_token_text(file, declaration.name.data().token())]
        }
        _ => Vec::new(),
    }
}

pub(super) fn property_key_text(
    rewriter: &mut Rewriter,
    property: &ObjectBindingProperty,
) -> Option<String> {
    match &property.name {
        PropertyName::Identifier(ident) => {
            Some(rewriter.token_text(ident.data().token()).to_owned())
        }
        PropertyName::String(literal) => {
            let raw = rewriter.token_text(literal.data().token());
            Some(raw.trim_matches(['"', '\'']).to_owned())
        }
        _ => None,
    }
}

/// Source range of a property name, taken from its inner node.
pub(super) fn property_name_range(name: &PropertyName) -> TextRange {
    match name {
        PropertyName::Identifier(ident) => ident.range(),
        PropertyName::String(literal) => literal.range(),
        PropertyName::Number(number) => number.range(),
        PropertyName::Computed(expression) => expression.range(),
        PropertyName::Private(private) => private.range(),
        PropertyName::Missing(_) => {
            TextRange::new(Utf16Pos::ZERO, Utf16Pos::ZERO).expect("zero-width range is ordered")
        }
    }
}

pub(super) fn scan_statements(
    file: &SourceFile,
    statements: &[Stmt],
    options: &TransformOptions,
    features: &mut BTreeSet<LanguageFeature>,
    diagnostics: &mut Vec<Diagnostic>,
    in_async: bool,
) {
    let _ = in_async;
    for statement in statements {
        match statement.data() {
            Statement::Class(class) => {
                features.insert(LanguageFeature::Classes);
                scan_class(file, class, options, features, diagnostics);
            }
            Statement::Function(function) => {
                scan_function(
                    file,
                    &function.function,
                    statement.range(),
                    options,
                    features,
                    diagnostics,
                );
            }
            Statement::Variable(declaration) => {
                if matches!(
                    declaration.kind,
                    VariableKind::Using | VariableKind::AwaitUsing
                ) {
                    features.insert(LanguageFeature::Using);
                }
                for declarator in &declaration.declarations {
                    scan_pattern(declarator.data().binding.data(), features);
                    if let Some(initializer) = declarator.data().initializer.as_deref() {
                        scan_expression(initializer, features);
                    }
                }
            }
            Statement::Expression(expr) => scan_expression(&expr.expression, features),
            Statement::If(value) => {
                scan_expression(&value.test, features);
                scan_nested_statements(std::slice::from_ref(value.consequent.as_ref()), features);
                if let Some(alternate) = value.alternate.as_deref() {
                    scan_nested_statements(std::slice::from_ref(alternate), features);
                }
            }
            Statement::While(value) => {
                scan_expression(&value.test, features);
                scan_nested_statements(std::slice::from_ref(value.body.as_ref()), features);
            }
            Statement::DoWhile(value) => {
                scan_nested_statements(std::slice::from_ref(value.body.as_ref()), features);
                scan_expression(&value.test, features);
            }
            Statement::With(value) => {
                scan_expression(&value.object, features);
                scan_nested_statements(std::slice::from_ref(value.body.as_ref()), features);
            }
            Statement::Labeled(value) => {
                scan_nested_statements(std::slice::from_ref(value.body.as_ref()), features);
            }
            Statement::Return(ret) => {
                if let Some(argument) = ret.argument.as_deref() {
                    scan_expression(argument, features);
                }
            }
            Statement::Throw(value) => scan_expression(&value.argument, features),
            Statement::For(value) => {
                if let Some(ForInitializer::Expression(initializer)) = &value.initializer {
                    scan_expression(initializer, features);
                }
                if let Some(test) = value.test.as_deref() {
                    scan_expression(test, features);
                }
                if let Some(update) = value.update.as_deref() {
                    scan_expression(update, features);
                }
                scan_nested_statements(std::slice::from_ref(value.body.as_ref()), features);
            }
            Statement::ForIn(for_in) => {
                scan_expression(&for_in.object, features);
                scan_nested_statements(std::slice::from_ref(for_in.body.as_ref()), features);
            }
            Statement::ForOf(for_of) => {
                if for_of.mode == ForOfMode::Async {
                    features.insert(LanguageFeature::AsyncIteration);
                }
                scan_expression(&for_of.iterable, features);
                scan_nested_statements(std::slice::from_ref(for_of.body.as_ref()), features);
            }
            Statement::Switch(value) => {
                scan_expression(&value.discriminant, features);
                for case in &value.cases {
                    if let Some(test) = case.data().test.as_deref() {
                        scan_expression(test, features);
                    }
                    scan_nested_statements(&case.data().consequent, features);
                }
            }
            Statement::Try(value) => {
                scan_nested_statements(&value.block.data().statements, features);
                if let Some(handler) = &value.handler {
                    scan_nested_statements(&handler.data().body.data().statements, features);
                }
                if let Some(finalizer) = &value.finalizer {
                    scan_nested_statements(&finalizer.data().statements, features);
                }
            }
            Statement::Export(ExportDeclaration::Named(ExportNamedDeclaration::Declaration(
                inner,
            ))) => scan_statements(
                file,
                std::slice::from_ref(inner),
                options,
                features,
                diagnostics,
                in_async,
            ),
            Statement::Export(ExportDeclaration::Default(default)) => {
                if let ExportDefaultValue::Class(class) = &default.value {
                    features.insert(LanguageFeature::Classes);
                    scan_class(file, class, options, features, diagnostics);
                } else if let ExportDefaultValue::Expression(value) = &default.value {
                    scan_expression(value, features);
                }
            }
            Statement::Block(block) => {
                scan_statements(
                    file,
                    &block.data().statements,
                    options,
                    features,
                    diagnostics,
                    in_async,
                );
            }
            _ => {}
        }
    }
}

pub(super) fn scan_class(
    file: &SourceFile,
    class: &ClassDeclaration,
    options: &TransformOptions,
    features: &mut BTreeSet<LanguageFeature>,
    diagnostics: &mut Vec<Diagnostic>,
) {
    if let Some(heritage) = &class.extends {
        scan_expression(&heritage.expression, features);
    }
    for member in &class.members {
        match member.data() {
            ClassMember::Property(property) => {
                if !property.modifiers.is_declare && !property.modifiers.is_abstract {
                    features.insert(LanguageFeature::ClassFields);
                }
                scan_computed_name(&property.name, features);
                if let Some(initializer) = property.initializer.as_deref() {
                    scan_expression(initializer, features);
                }
                if matches!(property.name, PropertyName::Private(_))
                    && !options.target.supports(LanguageFeature::ClassFields)
                {
                    diagnostics.push(Diagnostic::error(
                        codes::PRIVATE_FIELD_REQUIRES_ES2022,
                        file.source_id(),
                        member.range(),
                        "private class fields require ScriptTarget::Es2022 or later",
                    ));
                }
            }
            ClassMember::Method(method) => {
                scan_function(
                    file,
                    &method.function,
                    member.range(),
                    options,
                    features,
                    diagnostics,
                );
            }
            ClassMember::AutoAccessor(accessor) => {
                features.insert(LanguageFeature::ClassFields);
                scan_computed_name(&accessor.name, features);
                if let Some(initializer) = accessor.initializer.as_deref() {
                    scan_expression(initializer, features);
                }
                if !options.target.supports(LanguageFeature::ClassFields) {
                    diagnostics.push(Diagnostic::error(
                        codes::AUTO_ACCESSOR_REQUIRES_ES2022,
                        file.source_id(),
                        member.range(),
                        "auto-accessors require ScriptTarget::Es2022 or later",
                    ));
                }
            }
            ClassMember::StaticBlock(block) => {
                features.insert(LanguageFeature::ClassFields);
                scan_statements(
                    file,
                    &block.data().statements,
                    options,
                    features,
                    diagnostics,
                    false,
                );
            }
            _ => {}
        }
    }
}

pub(super) fn scan_function(
    file: &SourceFile,
    function: &FunctionLike,
    _range: TextRange,
    options: &TransformOptions,
    features: &mut BTreeSet<LanguageFeature>,
    diagnostics: &mut Vec<Diagnostic>,
) {
    if function.is_async {
        features.insert(LanguageFeature::AsyncFunctions);
    }
    if function.is_generator {
        features.insert(LanguageFeature::Generators);
    }
    for parameter in &function.parameters {
        scan_pattern(parameter.data().binding.data(), features);
        if let Some(initializer) = parameter.data().initializer.as_deref() {
            scan_expression(initializer, features);
        }
    }
    match function.body.as_ref() {
        Some(FunctionBody::Block(body)) => scan_statements(
            file,
            &body.data().statements,
            options,
            features,
            diagnostics,
            function.is_async,
        ),
        Some(FunctionBody::Expression(expression)) => scan_expression(expression, features),
        Some(FunctionBody::Missing(_)) | None => {}
    }
}

pub(super) fn scan_pattern(pattern: &BindingPattern, features: &mut BTreeSet<LanguageFeature>) {
    match pattern {
        BindingPattern::Object(_) | BindingPattern::Array(_) => {
            features.insert(LanguageFeature::Destructuring);
        }
        BindingPattern::Rest(_) => {
            features.insert(LanguageFeature::ObjectRestSpread);
            features.insert(LanguageFeature::Destructuring);
        }
        _ => {}
    }
}

/// Recursively scans one expression for exponentiation syntax. The deep walk
/// intentionally reports only [`LanguageFeature::Exponentiation`]: every other
/// feature keeps the statement-level analysis surface this module has always
/// exposed, and only exponentiation is lowered in every expression position
/// the rewriter visits.
pub(super) fn scan_expression(expression: &Expr, features: &mut BTreeSet<LanguageFeature>) {
    match expression.data() {
        Expression::Binary(_) | Expression::Logical(_) => {
            scan_left_spine(expression, features);
            return;
        }
        _ => (),
    }
    scan_expression_inner(expression, features);
}

pub(crate) fn scan_left_spine(expression: &Expr, features: &mut BTreeSet<LanguageFeature>) {
    let mut current = expression;
    loop {
        match current.data() {
            Expression::Binary(value) => {
                if value.operator == BinaryOperator::Exponentiate {
                    features.insert(LanguageFeature::Exponentiation);
                }
                scan_expression_inner(&value.right, features);
                current = &value.left;
            }
            Expression::Logical(value) => {
                if value.operator == LogicalOperator::Nullish {
                    features.insert(LanguageFeature::NullishCoalescing);
                }
                scan_expression_inner(&value.right, features);
                current = &value.left;
            }
            _ => {
                scan_expression_inner(current, features);
                return;
            }
        }
    }
}

pub(super) fn scan_expression_inner(expression: &Expr, features: &mut BTreeSet<LanguageFeature>) {
    match expression.data() {
        Expression::Binary(value) => {
            scan_expression(&value.left, features);
            if value.operator == BinaryOperator::Exponentiate {
                features.insert(LanguageFeature::Exponentiation);
            }
            scan_expression(&value.right, features);
        }
        Expression::Assignment(value) => {
            scan_target(value.left.data(), features);
            if value.operator == AssignmentOperator::ExponentiateAssign {
                features.insert(LanguageFeature::Exponentiation);
            }
            if matches!(
                value.operator,
                AssignmentOperator::LogicalAndAssign
                    | AssignmentOperator::LogicalOrAssign
                    | AssignmentOperator::NullishAssign
            ) {
                features.insert(LanguageFeature::LogicalAssignment);
            }
            scan_expression(&value.right, features);
        }
        Expression::Template(value) => {
            for expression in &value.expressions {
                scan_expression(expression, features);
            }
        }
        Expression::TaggedTemplate(value) => {
            scan_expression(&value.tag, features);
            for expression in &value.template.expressions {
                scan_expression(expression, features);
            }
        }
        Expression::Array(value) => {
            for element in &value.elements {
                if let ArrayElement::Expression(expression) = element {
                    scan_expression(expression, features);
                }
            }
        }
        Expression::Object(value) => {
            if value
                .members
                .iter()
                .any(|member| object_member_is_es2015_syntax(member.data()))
            {
                features.insert(LanguageFeature::ObjectLiteralMembers);
            }
            for member in &value.members {
                match member.data() {
                    ObjectMember::Property(property) => {
                        scan_computed_name(&property.name, features);
                        scan_expression(&property.value, features);
                    }
                    ObjectMember::Method(method) => {
                        scan_computed_name(&method.name, features);
                        scan_parameter_defaults(&method.function.parameters, features);
                        scan_nested_body(method.function.body.as_ref(), features);
                    }
                    ObjectMember::Spread(spread) => scan_expression(&spread.argument, features),
                    ObjectMember::Missing(_) => {}
                }
            }
        }
        Expression::Function(value) => {
            scan_parameter_defaults(&value.function.parameters, features);
            scan_nested_body(value.function.body.as_ref(), features);
        }
        Expression::Class(value) => scan_class_expressions(&value.class, features),
        Expression::Arrow(value) => {
            scan_parameter_defaults(&value.parameters, features);
            scan_nested_body(Some(&value.body), features);
        }
        Expression::Call(value) => {
            if value.optional {
                features.insert(LanguageFeature::OptionalChaining);
            }
            scan_expression(&value.callee, features);
            for argument in &value.arguments {
                match argument {
                    CallArgument::Expression(expression) => scan_expression(expression, features),
                    CallArgument::Spread(spread) => scan_expression(&spread.argument, features),
                    CallArgument::Missing(_) => {}
                }
            }
        }
        Expression::Member(value) => {
            if value.optional {
                features.insert(LanguageFeature::OptionalChaining);
            }
            scan_expression(&value.object, features);
            if let MemberProperty::Computed(key) = &value.property {
                scan_expression(key, features);
            }
        }
        Expression::New(value) => {
            scan_expression(&value.callee, features);
            for argument in &value.arguments {
                match argument {
                    CallArgument::Expression(expression) => scan_expression(expression, features),
                    CallArgument::Spread(spread) => scan_expression(&spread.argument, features),
                    CallArgument::Missing(_) => {}
                }
            }
        }
        Expression::Await(value) => scan_expression(&value.argument, features),
        Expression::Yield(value) => {
            if let Some(argument) = value.argument.as_deref() {
                scan_expression(argument, features);
            }
        }
        Expression::Unary(value) => scan_expression(&value.argument, features),
        Expression::Update(value) => scan_target(value.argument.data(), features),
        Expression::Logical(value) => {
            if value.operator == LogicalOperator::Nullish {
                features.insert(LanguageFeature::NullishCoalescing);
            }
            scan_expression(&value.left, features);
            scan_expression(&value.right, features);
        }
        Expression::Conditional(value) => {
            scan_expression(&value.test, features);
            scan_expression(&value.consequent, features);
            scan_expression(&value.alternate, features);
        }
        Expression::Sequence(value) => {
            for expression in &value.expressions {
                scan_expression(expression, features);
            }
        }
        Expression::Parenthesized(value) => scan_expression(value, features),
        Expression::As(value) => scan_expression(&value.expression, features),
        Expression::Satisfies(value) => scan_expression(&value.expression, features),
        Expression::TypeAssertion(value) => scan_expression(&value.expression, features),
        Expression::NonNull(value) => scan_expression(&value.expression, features),
        Expression::Import(value) => {
            scan_expression(&value.source, features);
            if let Some(options) = value.options.as_deref() {
                scan_expression(options, features);
            }
        }
        // JSX trees print through the JSX desugar plan, which owns their
        // expression containers, so the transform walk never visits them.
        _ => {}
    }
}

/// Recursively scans an assignment target for exponentiation syntax.
pub(super) fn scan_target(target: &AssignmentTarget, features: &mut BTreeSet<LanguageFeature>) {
    match target {
        AssignmentTarget::Member(member) => {
            scan_expression(&member.object, features);
            if let MemberProperty::Computed(key) = &member.property {
                scan_expression(key, features);
            }
        }
        AssignmentTarget::Object(pattern) => {
            for property in &pattern.properties {
                scan_computed_name(&property.name, features);
                scan_target(property.target.data(), features);
                if let Some(initializer) = property.initializer.as_deref() {
                    scan_expression(initializer, features);
                }
            }
        }
        AssignmentTarget::Array(pattern) => {
            for element in &pattern.elements {
                if let AssignmentArrayElement::Target(inner) = element {
                    scan_target(inner.data(), features);
                }
            }
        }
        AssignmentTarget::Identifier(_) | AssignmentTarget::Missing(_) => {}
        AssignmentTarget::Invalid(operand) => {
            scan_expression(operand, features);
        }
    }
}

/// Scans a property name for exponentiation inside a computed key.
pub(super) fn scan_computed_name(name: &PropertyName, features: &mut BTreeSet<LanguageFeature>) {
    if let PropertyName::Computed(key) = name {
        scan_expression(key, features);
    }
}

/// A member the lowering below ES2015 rewrites: a property or a method.
pub(super) fn object_member_downlevels(member: &ObjectMember) -> bool {
    matches!(member, ObjectMember::Property(_) | ObjectMember::Method(_))
}

pub(super) fn object_member_is_computed(member: &ObjectMember) -> bool {
    matches!(
        member,
        ObjectMember::Property(ObjectProperty {
            name: PropertyName::Computed(_),
            ..
        }) | ObjectMember::Method(ObjectMethod {
            name: PropertyName::Computed(_),
            ..
        })
    )
}

/// Shorthand properties, methods, and computed names: the object-literal
/// syntax ES2015 added.
pub(super) fn object_member_is_es2015_syntax(member: &ObjectMember) -> bool {
    match member {
        ObjectMember::Property(property) => {
            property.shorthand || matches!(property.name, PropertyName::Computed(_))
        }
        ObjectMember::Method(_) => true,
        ObjectMember::Spread(_) | ObjectMember::Missing(_) => false,
    }
}

/// Scans parameter default values for exponentiation syntax.
pub(super) fn scan_parameter_defaults(
    parameters: &[ParameterNode],
    features: &mut BTreeSet<LanguageFeature>,
) {
    for parameter in parameters {
        if let Some(initializer) = parameter.data().initializer.as_deref() {
            scan_expression(initializer, features);
        }
    }
}

/// Scans a nested function body for exponentiation syntax.
pub(super) fn scan_nested_body(
    body: Option<&FunctionBody>,
    features: &mut BTreeSet<LanguageFeature>,
) {
    match body {
        Some(FunctionBody::Block(block)) => {
            scan_nested_statements(&block.data().statements, features);
        }
        Some(FunctionBody::Expression(expression)) => scan_expression(expression, features),
        Some(FunctionBody::Missing(_)) | None => {}
    }
}

/// Exponentiation-only statement walk for bodies the rewriter descends into
/// from expression position (nested functions, arrows, object methods).
pub(super) fn scan_nested_statements(
    statements: &[Stmt],
    features: &mut BTreeSet<LanguageFeature>,
) {
    for statement in statements {
        match statement.data() {
            Statement::Variable(declaration) => {
                for declarator in &declaration.declarations {
                    if let Some(initializer) = declarator.data().initializer.as_deref() {
                        scan_expression(initializer, features);
                    }
                }
            }
            Statement::Expression(expr) => scan_expression(&expr.expression, features),
            Statement::Return(ret) => {
                if let Some(argument) = ret.argument.as_deref() {
                    scan_expression(argument, features);
                }
            }
            Statement::Throw(value) => scan_expression(&value.argument, features),
            Statement::If(value) => {
                scan_expression(&value.test, features);
                scan_nested_statements(std::slice::from_ref(value.consequent.as_ref()), features);
                if let Some(alternate) = value.alternate.as_deref() {
                    scan_nested_statements(std::slice::from_ref(alternate), features);
                }
            }
            Statement::While(value) => {
                scan_expression(&value.test, features);
                scan_nested_statements(std::slice::from_ref(value.body.as_ref()), features);
            }
            Statement::DoWhile(value) => {
                scan_nested_statements(std::slice::from_ref(value.body.as_ref()), features);
                scan_expression(&value.test, features);
            }
            Statement::With(value) => {
                scan_expression(&value.object, features);
                scan_nested_statements(std::slice::from_ref(value.body.as_ref()), features);
            }
            Statement::Labeled(value) => {
                scan_nested_statements(std::slice::from_ref(value.body.as_ref()), features);
            }
            Statement::For(value) => {
                if let Some(ForInitializer::Expression(initializer)) = &value.initializer {
                    scan_expression(initializer, features);
                }
                if let Some(test) = value.test.as_deref() {
                    scan_expression(test, features);
                }
                if let Some(update) = value.update.as_deref() {
                    scan_expression(update, features);
                }
                scan_nested_statements(std::slice::from_ref(value.body.as_ref()), features);
            }
            Statement::ForIn(for_in) => {
                scan_expression(&for_in.object, features);
                scan_nested_statements(std::slice::from_ref(for_in.body.as_ref()), features);
            }
            Statement::ForOf(for_of) => {
                scan_expression(&for_of.iterable, features);
                scan_nested_statements(std::slice::from_ref(for_of.body.as_ref()), features);
            }
            Statement::Switch(value) => {
                scan_expression(&value.discriminant, features);
                for case in &value.cases {
                    if let Some(test) = case.data().test.as_deref() {
                        scan_expression(test, features);
                    }
                    scan_nested_statements(&case.data().consequent, features);
                }
            }
            Statement::Try(value) => {
                scan_nested_statements(&value.block.data().statements, features);
                if let Some(handler) = &value.handler {
                    scan_nested_statements(&handler.data().body.data().statements, features);
                }
                if let Some(finalizer) = &value.finalizer {
                    scan_nested_statements(&finalizer.data().statements, features);
                }
            }
            Statement::Function(function) => {
                scan_parameter_defaults(&function.function.parameters, features);
                scan_nested_body(function.function.body.as_ref(), features);
            }
            Statement::Class(class) => scan_class_expressions(class, features),
            Statement::Block(block) => {
                scan_nested_statements(&block.data().statements, features);
            }
            Statement::Export(ExportDeclaration::Named(ExportNamedDeclaration::Declaration(
                inner,
            ))) => scan_nested_statements(std::slice::from_ref(inner), features),
            Statement::Export(ExportDeclaration::Default(default)) => {
                if let ExportDefaultValue::Expression(value) = &default.value {
                    scan_expression(value, features);
                }
            }
            _ => {}
        }
    }
}

/// Exponentiation-only walk over the expression positions of one class.
pub(super) fn scan_class_expressions(
    class: &ClassDeclaration,
    features: &mut BTreeSet<LanguageFeature>,
) {
    if let Some(heritage) = &class.extends {
        scan_expression(&heritage.expression, features);
    }
    for member in &class.members {
        match member.data() {
            ClassMember::Property(property) => {
                scan_computed_name(&property.name, features);
                if let Some(initializer) = property.initializer.as_deref() {
                    scan_expression(initializer, features);
                }
            }
            ClassMember::Method(method) => {
                scan_computed_name(&method.name, features);
                scan_parameter_defaults(&method.function.parameters, features);
                scan_nested_body(method.function.body.as_ref(), features);
            }
            ClassMember::AutoAccessor(accessor) => {
                scan_computed_name(&accessor.name, features);
                if let Some(initializer) = accessor.initializer.as_deref() {
                    scan_expression(initializer, features);
                }
            }
            ClassMember::StaticBlock(block) => {
                scan_nested_statements(&block.data().statements, features);
            }
            _ => {}
        }
    }
}
