use super::*;
pub(super) fn visit_statement_list(
    statements: &[Stmt],
    script_kind: ScriptKind,
    findings: &mut Vec<(&'static str, TextRange, &'static str)>,
) {
    let mut reachable = true;
    for statement in statements {
        if !reachable {
            findings.push((
                "BAMTS-W067",
                statement.range(),
                "statement is unreachable after an unconditional transfer",
            ));
        }
        visit_statement(statement, script_kind, findings);
        reachable &= can_complete_normally(statement);
    }
}

pub(super) fn visit_statement(
    statement: &Stmt,
    script_kind: ScriptKind,
    findings: &mut Vec<(&'static str, TextRange, &'static str)>,
) {
    match statement.data() {
        Statement::Interface(interface) => {
            if is_javascript(script_kind) {
                findings.push((
                    "BAMTS-W085",
                    statement.range(),
                    "TypeScript-only interface declaration appears in JavaScript",
                ));
            }
            visit_interface(statement.range(), interface, findings);
        }
        Statement::Export(export) => match export {
            ExportDeclaration::All(_) => findings.push((
                "BAMTS-W061",
                statement.range(),
                "wildcard barrel export obscures the public surface",
            )),
            ExportDeclaration::Default(default) => {
                findings.push((
                    "BAMTS-W062",
                    statement.range(),
                    "default export permits arbitrary importer naming",
                ));
                match &default.value {
                    ExportDefaultValue::Function(function) => {
                        visit_function(statement.range(), function, script_kind, findings)
                    }
                    ExportDefaultValue::Class(class) => visit_class(class, script_kind, findings),
                    ExportDefaultValue::Expression(expression) => {
                        visit_expression(expression, script_kind, findings)
                    }
                    ExportDefaultValue::Missing(_) => {}
                    ExportDefaultValue::Interface(interface) => {
                        visit_interface(statement.range(), interface, findings)
                    }
                }
            }
            ExportDeclaration::Named(crate::syntax::ExportNamedDeclaration::Declaration(inner)) => {
                visit_statement(inner, script_kind, findings)
            }
            ExportDeclaration::Assignment(expression) => {
                visit_expression(expression, script_kind, findings)
            }
            _ => {}
        },
        Statement::Function(function) => {
            visit_function(statement.range(), &function.function, script_kind, findings)
        }
        Statement::Class(class) => visit_class(class, script_kind, findings),
        Statement::Variable(variable) => {
            for declaration in &variable.declarations {
                if is_javascript(script_kind)
                    && (declaration.data().type_annotation.is_some() || declaration.data().definite)
                {
                    findings.push((
                        "BAMTS-W085",
                        declaration.range(),
                        "TypeScript-only declaration syntax appears in JavaScript",
                    ));
                }
                if let Some(initializer) = &declaration.data().initializer {
                    visit_expression(initializer, script_kind, findings);
                }
            }
        }
        Statement::Block(block) => {
            visit_statement_list(&block.data().statements, script_kind, findings)
        }
        Statement::Expression(expression) => {
            visit_expression(&expression.expression, script_kind, findings)
        }
        Statement::If(branch) => {
            visit_expression(&branch.test, script_kind, findings);
            visit_statement(&branch.consequent, script_kind, findings);
            if let Some(alternate) = &branch.alternate {
                visit_statement(alternate, script_kind, findings);
            }
        }
        Statement::Switch(switch) => {
            visit_expression(&switch.discriminant, script_kind, findings);
            for (index, case) in switch.cases.iter().enumerate() {
                if let Some(test) = &case.data().test {
                    visit_expression(test, script_kind, findings);
                }
                if index + 1 < switch.cases.len()
                    && !case.data().consequent.is_empty()
                    && case
                        .data()
                        .consequent
                        .last()
                        .is_some_and(can_complete_normally)
                {
                    findings.push((
                        "BAMTS-W066",
                        case.range(),
                        "non-empty switch case falls through",
                    ));
                }
                visit_statement_list(&case.data().consequent, script_kind, findings);
            }
        }
        Statement::For(for_statement) => {
            if let Some(initializer) = &for_statement.initializer {
                match initializer {
                    ForInitializer::Variable(variable) => {
                        for declaration in &variable.declarations {
                            if let Some(initializer) = &declaration.data().initializer {
                                visit_expression(initializer, script_kind, findings);
                            }
                        }
                    }
                    ForInitializer::Expression(expression) => {
                        visit_expression(expression, script_kind, findings)
                    }
                }
            }
            if let Some(test) = &for_statement.test {
                visit_expression(test, script_kind, findings);
            }
            if let Some(update) = &for_statement.update {
                visit_expression(update, script_kind, findings);
            }
            visit_statement(&for_statement.body, script_kind, findings);
        }
        Statement::ForIn(for_statement) => {
            if let ForBinding::Variable(variable) = &for_statement.binding {
                for declaration in &variable.declarations {
                    if let Some(initializer) = &declaration.data().initializer {
                        visit_expression(initializer, script_kind, findings);
                    }
                }
            } else if let ForBinding::Target(target) = &for_statement.binding {
                visit_assignment_target(target, script_kind, findings);
            }
            visit_expression(&for_statement.object, script_kind, findings);
            visit_statement(&for_statement.body, script_kind, findings);
        }
        Statement::ForOf(for_statement) => {
            if let ForBinding::Variable(variable) = &for_statement.binding {
                for declaration in &variable.declarations {
                    if let Some(initializer) = &declaration.data().initializer {
                        visit_expression(initializer, script_kind, findings);
                    }
                }
            } else if let ForBinding::Target(target) = &for_statement.binding {
                visit_assignment_target(target, script_kind, findings);
            }
            visit_expression(&for_statement.iterable, script_kind, findings);
            visit_statement(&for_statement.body, script_kind, findings);
        }
        Statement::While(loop_statement) => {
            visit_expression(&loop_statement.test, script_kind, findings);
            visit_statement(&loop_statement.body, script_kind, findings);
        }
        Statement::DoWhile(loop_statement) => {
            visit_statement(&loop_statement.body, script_kind, findings);
            visit_expression(&loop_statement.test, script_kind, findings);
        }
        Statement::Try(statement) => {
            visit_statement_list(&statement.block.data().statements, script_kind, findings);
            if let Some(handler) = &statement.handler {
                visit_statement_list(
                    &handler.data().body.data().statements,
                    script_kind,
                    findings,
                );
            }
            if let Some(finalizer) = &statement.finalizer {
                visit_statement_list(&finalizer.data().statements, script_kind, findings);
            }
        }
        Statement::With(with_statement) => {
            findings.push((
                "BAMTS-W088",
                statement.range(),
                "with statement changes name resolution based on dynamic scope",
            ));
            visit_expression(&with_statement.object, script_kind, findings);
            visit_statement(&with_statement.body, script_kind, findings);
        }
        Statement::Labeled(statement) => visit_statement(&statement.body, script_kind, findings),
        Statement::Return(statement) => {
            if let Some(argument) = &statement.argument {
                visit_expression(argument, script_kind, findings);
            }
        }
        Statement::Debugger => findings.push((
            "BAMTS-W087",
            statement.range(),
            "debugger statement halts execution when developer tools are attached",
        )),
        Statement::Throw(statement) => visit_expression(&statement.argument, script_kind, findings),
        Statement::Enum(declaration) => {
            if is_javascript(script_kind) {
                findings.push((
                    "BAMTS-W085",
                    statement.range(),
                    "TypeScript-only declaration appears in JavaScript",
                ));
            }
            for member in &declaration.members {
                if let Some(initializer) = &member.data().initializer {
                    visit_expression(initializer, script_kind, findings);
                }
            }
        }
        Statement::Namespace(namespace) => {
            if is_javascript(script_kind) {
                findings.push((
                    "BAMTS-W085",
                    statement.range(),
                    "TypeScript-only declaration appears in JavaScript",
                ));
            }
            visit_statement_list(&namespace.body.data().statements, script_kind, findings);
        }
        Statement::TypeAlias(_) if is_javascript(script_kind) => findings.push((
            "BAMTS-W085",
            statement.range(),
            "TypeScript-only declaration appears in JavaScript",
        )),
        Statement::Declare(inner) => visit_statement(inner, script_kind, findings),
        _ => {}
    }
}

pub(super) fn is_javascript(script_kind: ScriptKind) -> bool {
    matches!(
        script_kind,
        ScriptKind::JavaScript | ScriptKind::JavaScriptReact
    )
}

pub(super) fn visit_class(
    class: &ClassDeclaration,
    script_kind: ScriptKind,
    findings: &mut Vec<(&'static str, TextRange, &'static str)>,
) {
    if let Some(extends) = &class.extends {
        visit_expression(&extends.expression, script_kind, findings);
    }
    for decorator in &class.decorators {
        visit_expression(&decorator.data().expression, script_kind, findings);
    }
    for member in &class.members {
        match member.data() {
            ClassMember::Constructor(constructor) => {
                // Constructors share the same signature surface as other callables
                // (parameter count, mutable-array params, JS-only type syntax,
                // decorators, initializers) and must not skip it. A constructor
                // carries no return type or type parameters, so passing `None`
                // for both keeps the JS-only function-type-syntax check (W085)
                // from firing on it — that rule targets syntax a constructor
                // cannot legally have.
                visit_callable_signature(
                    member.range(),
                    &constructor.parameters,
                    None,
                    None,
                    script_kind,
                    findings,
                );
                visit_statement_list(&constructor.body.data().statements, script_kind, findings);
            }
            ClassMember::Method(method) => {
                visit_property_name(&method.name, script_kind, findings);
                visit_function(member.range(), &method.function, script_kind, findings);
            }
            ClassMember::Property(property) => {
                visit_property_name(&property.name, script_kind, findings);
                if let Some(initializer) = &property.initializer {
                    visit_expression(initializer, script_kind, findings);
                }
            }
            ClassMember::AutoAccessor(accessor) => {
                visit_property_name(&accessor.name, script_kind, findings);
                if let Some(initializer) = &accessor.initializer {
                    visit_expression(initializer, script_kind, findings);
                }
            }
            ClassMember::StaticBlock(block) => {
                visit_statement_list(&block.data().statements, script_kind, findings)
            }
            ClassMember::IndexSignature(_) | ClassMember::Missing(_) | ClassMember::Semicolon => {}
        }
    }
}

pub(super) fn visit_property_name(
    name: &PropertyName,
    script_kind: ScriptKind,
    findings: &mut Vec<(&'static str, TextRange, &'static str)>,
) {
    if let PropertyName::Computed(expression) = name {
        visit_expression(expression, script_kind, findings);
    }
}

pub(super) fn visit_jsx_attributes(
    attributes: &[JsxAttributeItem],
    script_kind: ScriptKind,
    findings: &mut Vec<(&'static str, TextRange, &'static str)>,
) {
    for attribute in attributes {
        match attribute {
            JsxAttributeItem::Attribute(attribute) => {
                if let Some(JsxAttributeInitializer::Expression(container)) =
                    &attribute.data().initializer
                    && let Some(expression) = &container.data().expression
                {
                    visit_expression(expression, script_kind, findings);
                }
            }
            JsxAttributeItem::Spread(spread) => {
                visit_expression(&spread.data().expression, script_kind, findings);
            }
        }
    }
}

pub(super) fn visit_jsx_children(
    children: &[JsxChild],
    script_kind: ScriptKind,
    findings: &mut Vec<(&'static str, TextRange, &'static str)>,
) {
    for child in children {
        match child {
            JsxChild::Text(_) => {}
            JsxChild::ExpressionContainer(container) => {
                if let Some(expression) = &container.data().expression {
                    visit_expression(expression, script_kind, findings);
                }
            }
            JsxChild::Spread(spread) => {
                visit_expression(&spread.data().expression, script_kind, findings);
            }
            JsxChild::Element(expression) => {
                visit_expression(expression, script_kind, findings);
            }
        }
    }
}

pub(super) fn visit_expression(
    expression: &Expr,
    script_kind: ScriptKind,
    findings: &mut Vec<(&'static str, TextRange, &'static str)>,
) {
    match expression.data() {
        Expression::JsxElement(element) => {
            visit_jsx_attributes(&element.opening.data().attributes, script_kind, findings);
            visit_jsx_children(&element.children, script_kind, findings);
        }
        Expression::JsxFragment(fragment) => {
            visit_jsx_children(&fragment.children, script_kind, findings);
        }
        Expression::JsxSelfClosingElement(element) => {
            visit_jsx_attributes(&element.attributes, script_kind, findings);
        }
        Expression::Template(template) => {
            for expression in &template.expressions {
                visit_expression(expression, script_kind, findings);
            }
        }
        Expression::TaggedTemplate(tagged) => {
            visit_expression(&tagged.tag, script_kind, findings);
            for expression in &tagged.template.expressions {
                visit_expression(expression, script_kind, findings);
            }
        }
        Expression::Array(array) => {
            for element in &array.elements {
                match element {
                    ArrayElement::Expression(expression) => {
                        visit_expression(expression, script_kind, findings)
                    }
                    ArrayElement::Spread(spread) => {
                        visit_expression(&spread.argument, script_kind, findings)
                    }
                    ArrayElement::Elision | ArrayElement::Missing(_) => {}
                }
            }
        }
        Expression::Object(object) => {
            for member in &object.members {
                match member.data() {
                    ObjectMember::Property(property) => {
                        visit_property_name(&property.name, script_kind, findings);
                        visit_expression(&property.value, script_kind, findings);
                    }
                    ObjectMember::Method(method) => {
                        visit_property_name(&method.name, script_kind, findings);
                        visit_function(member.range(), &method.function, script_kind, findings);
                    }
                    ObjectMember::Spread(spread) => {
                        visit_expression(&spread.argument, script_kind, findings)
                    }
                    ObjectMember::Missing(_) => {}
                }
            }
        }
        Expression::Function(function) => visit_function(
            expression.range(),
            &function.function,
            script_kind,
            findings,
        ),
        Expression::Class(class) => visit_class(&class.class, script_kind, findings),
        Expression::Arrow(arrow) => {
            visit_callable_signature(
                expression.range(),
                &arrow.parameters,
                arrow.return_type.as_ref(),
                arrow.type_parameters.as_ref(),
                script_kind,
                findings,
            );
            match &arrow.body {
                FunctionBody::Block(block) => {
                    visit_statement_list(&block.data().statements, script_kind, findings)
                }
                FunctionBody::Expression(expression) => {
                    visit_expression(expression, script_kind, findings)
                }
                FunctionBody::Missing(_) => {}
            }
        }
        Expression::Call(call) => {
            visit_expression(&call.callee, script_kind, findings);
            visit_arguments(&call.arguments, script_kind, findings);
        }
        Expression::New(call) => {
            visit_expression(&call.callee, script_kind, findings);
            visit_arguments(&call.arguments, script_kind, findings);
        }
        Expression::Member(member) => {
            visit_expression(&member.object, script_kind, findings);
            if let MemberProperty::Computed(expression) = &member.property {
                visit_expression(expression, script_kind, findings);
            }
        }
        Expression::Await(await_expression) => {
            visit_expression(&await_expression.argument, script_kind, findings)
        }
        Expression::Yield(yield_expression) => {
            if let Some(argument) = &yield_expression.argument {
                visit_expression(argument, script_kind, findings);
            }
        }
        Expression::Unary(unary) => visit_expression(&unary.argument, script_kind, findings),
        Expression::Update(update) => {
            visit_assignment_target(&update.argument, script_kind, findings)
        }
        Expression::Binary(binary) => {
            visit_expression(&binary.left, script_kind, findings);
            visit_expression(&binary.right, script_kind, findings);
        }
        Expression::Logical(logical) => {
            visit_expression(&logical.left, script_kind, findings);
            visit_expression(&logical.right, script_kind, findings);
        }
        Expression::Conditional(conditional) => {
            visit_expression(&conditional.test, script_kind, findings);
            visit_expression(&conditional.consequent, script_kind, findings);
            visit_expression(&conditional.alternate, script_kind, findings);
        }
        Expression::Assignment(assignment) => {
            visit_assignment_target(&assignment.left, script_kind, findings);
            visit_expression(&assignment.right, script_kind, findings);
        }
        Expression::Sequence(sequence) => {
            for expression in &sequence.expressions {
                visit_expression(expression, script_kind, findings);
            }
        }
        Expression::Parenthesized(expression) => {
            visit_expression(expression, script_kind, findings)
        }
        Expression::As(assertion) => {
            if is_javascript(script_kind) {
                findings.push((
                    "BAMTS-W085",
                    expression.range(),
                    "TypeScript-only assertion appears in JavaScript",
                ));
            }
            visit_expression(&assertion.expression, script_kind, findings);
        }
        Expression::Satisfies(assertion) => {
            if is_javascript(script_kind) {
                findings.push((
                    "BAMTS-W085",
                    expression.range(),
                    "TypeScript-only assertion appears in JavaScript",
                ));
            }
            visit_expression(&assertion.expression, script_kind, findings);
        }
        Expression::TypeAssertion(assertion) => {
            if is_javascript(script_kind) {
                findings.push((
                    "BAMTS-W085",
                    expression.range(),
                    "TypeScript-only assertion appears in JavaScript",
                ));
            }
            visit_expression(&assertion.expression, script_kind, findings);
        }
        Expression::NonNull(assertion) => {
            if is_javascript(script_kind) {
                findings.push((
                    "BAMTS-W085",
                    expression.range(),
                    "TypeScript-only assertion appears in JavaScript",
                ));
            }
            visit_expression(&assertion.expression, script_kind, findings);
        }
        Expression::Import(import) => {
            visit_expression(&import.source, script_kind, findings);
            if let Some(options) = &import.options {
                visit_expression(options, script_kind, findings);
            }
        }
        Expression::Identifier(_)
        | Expression::This
        | Expression::Super
        | Expression::Literal(_)
        | Expression::Meta(_)
        | Expression::Missing(_) => {}
    }
}

pub(super) fn visit_arguments(
    arguments: &[CallArgument],
    script_kind: ScriptKind,
    findings: &mut Vec<(&'static str, TextRange, &'static str)>,
) {
    for argument in arguments {
        match argument {
            CallArgument::Expression(expression) => {
                visit_expression(expression, script_kind, findings)
            }
            CallArgument::Spread(spread) => {
                visit_expression(&spread.argument, script_kind, findings)
            }
            CallArgument::Missing(_) => {}
        }
    }
}

pub(super) fn visit_assignment_target(
    target: &crate::syntax::AssignmentTargetNode,
    script_kind: ScriptKind,
    findings: &mut Vec<(&'static str, TextRange, &'static str)>,
) {
    match target.data() {
        AssignmentTarget::Member(member) => {
            visit_expression(&member.object, script_kind, findings);
            if let MemberProperty::Computed(expression) = &member.property {
                visit_expression(expression, script_kind, findings);
            }
        }
        AssignmentTarget::Object(object) => {
            for property in &object.properties {
                visit_property_name(&property.name, script_kind, findings);
                visit_assignment_target(&property.target, script_kind, findings);
                if let Some(initializer) = &property.initializer {
                    visit_expression(initializer, script_kind, findings);
                }
            }
        }
        AssignmentTarget::Array(array) => {
            for element in &array.elements {
                if let AssignmentArrayElement::Target(target) = element {
                    visit_assignment_target(target, script_kind, findings);
                }
            }
        }
        AssignmentTarget::Identifier(_) | AssignmentTarget::Missing(_) => {}
        AssignmentTarget::Invalid(operand) => {
            visit_expression(operand, script_kind, findings);
        }
    }
}

pub(super) fn visit_interface(
    range: TextRange,
    interface: &InterfaceDeclaration,
    findings: &mut Vec<(&'static str, TextRange, &'static str)>,
) {
    findings.push((
        "BAMTS-W058",
        range,
        "interface leaves the shape open to declaration merging",
    ));
    for member in &interface.members {
        if matches!(member.data(), TypeMember::Method(_)) {
            findings.push((
                "BAMTS-W060",
                member.range(),
                "method signature retains bivariant parameter checking",
            ));
        }
    }
}

/// Returns `true` when the declared return type can represent a missing
/// return value: `undefined`, `void`, `any`, `unknown`, or any union that
/// contains one of them. Parenthesized wrappers are unwrapped.
pub(super) fn return_type_admits_absence(return_type: Option<&TypeAnnotationNode>) -> bool {
    fn admits_absence(ty: &TypeNode) -> bool {
        match ty {
            TypeNode::Keyword(keyword) => matches!(
                keyword,
                KeywordType::Undefined
                    | KeywordType::Void
                    | KeywordType::Any
                    | KeywordType::Unknown
            ),
            TypeNode::Union(members) => members.iter().any(|member| admits_absence(member.data())),
            TypeNode::Parenthesized(inner) => admits_absence(inner.data()),
            _ => false,
        }
    }
    return_type.is_some_and(|annotation| admits_absence(annotation.data().type_node.data()))
}

pub(super) fn visit_function(
    range: TextRange,
    function: &FunctionLike,
    script_kind: ScriptKind,
    findings: &mut Vec<(&'static str, TextRange, &'static str)>,
) {
    visit_callable_signature(
        range,
        &function.parameters,
        function.return_type.as_ref(),
        function.type_parameters.as_ref(),
        script_kind,
        findings,
    );
    for decorator in &function.decorators {
        visit_expression(&decorator.data().expression, script_kind, findings);
    }
    match &function.body {
        Some(FunctionBody::Block(block)) => {
            if block_contains_value_return(&block.data().statements)
                && block
                    .data()
                    .statements
                    .last()
                    .is_none_or(can_complete_normally)
                && !return_type_admits_absence(function.return_type.as_ref())
            {
                findings.push((
                    "BAMTS-W065",
                    range,
                    "function has a reachable path without a returned value",
                ));
            }
            visit_statement_list(&block.data().statements, script_kind, findings);
        }
        Some(FunctionBody::Expression(expression)) => {
            visit_expression(expression, script_kind, findings)
        }
        Some(FunctionBody::Missing(_)) | None => {}
    }
}

/// Signature checks shared by function-like declarations and arrow functions:
/// parameter count, mutable-array parameters, JavaScript-only type syntax,
/// parameter decorators, and parameter initializers. Body traversal stays with
/// each form so it owns its own control-flow handling.
pub(super) fn visit_callable_signature(
    range: TextRange,
    parameters: &[ParameterNode],
    return_type: Option<&TypeAnnotationNode>,
    type_parameters: Option<&TypeParameterList>,
    script_kind: ScriptKind,
    findings: &mut Vec<(&'static str, TextRange, &'static str)>,
) {
    flag_parameter_count(range, parameters.len(), findings);
    for parameter in parameters {
        let data = parameter.data();
        if data.type_annotation.as_ref().is_some_and(|annotation| {
            matches!(annotation.data().type_node.data(), TypeNode::Array(_))
        }) {
            findings.push((
                "BAMTS-W059",
                parameter.range(),
                "mutable array type crosses a callable boundary",
            ));
        }
        if is_javascript(script_kind) && data.type_annotation.is_some() {
            findings.push((
                "BAMTS-W085",
                parameter.range(),
                "TypeScript-only parameter type appears in JavaScript",
            ));
        }
        for decorator in &data.decorators {
            visit_expression(&decorator.data().expression, script_kind, findings);
        }
        if let Some(initializer) = &data.initializer {
            visit_expression(initializer, script_kind, findings);
        }
    }
    if is_javascript(script_kind) && (return_type.is_some() || type_parameters.is_some()) {
        findings.push((
            "BAMTS-W085",
            range,
            "TypeScript-only function type syntax appears in JavaScript",
        ));
    }
}

pub(super) fn flag_parameter_count(
    range: TextRange,
    count: usize,
    findings: &mut Vec<(&'static str, TextRange, &'static str)>,
) {
    if count >= 5 {
        findings.push((
            "BAMTS-W064",
            range,
            "callable has five or more positional parameters",
        ));
    }
}

pub(super) fn block_contains_value_return(statements: &[Stmt]) -> bool {
    statements.iter().any(|statement| match statement.data() {
        Statement::Return(ret) => ret.argument.is_some(),
        Statement::Block(block) => block_contains_value_return(&block.data().statements),
        Statement::If(statement) => {
            block_contains_value_return(std::slice::from_ref(statement.consequent.as_ref()))
                || statement.alternate.as_ref().is_some_and(|alternate| {
                    block_contains_value_return(std::slice::from_ref(alternate.as_ref()))
                })
        }
        Statement::Switch(statement) => statement
            .cases
            .iter()
            .any(|case| block_contains_value_return(&case.data().consequent)),
        _ => false,
    })
}

pub(super) fn can_complete_normally(statement: &Stmt) -> bool {
    match statement.data() {
        Statement::Return(_)
        | Statement::Throw(_)
        | Statement::Break(_)
        | Statement::Continue(_) => false,
        Statement::Block(block) => block
            .data()
            .statements
            .last()
            .is_none_or(can_complete_normally),
        Statement::If(statement) => statement.alternate.as_ref().is_none_or(|alternate| {
            can_complete_normally(&statement.consequent) || can_complete_normally(alternate)
        }),
        Statement::Try(statement) => {
            if statement.finalizer.as_ref().is_some_and(|block| {
                !block
                    .data()
                    .statements
                    .last()
                    .is_none_or(can_complete_normally)
            }) {
                return false;
            }
            let try_completes = statement
                .block
                .data()
                .statements
                .last()
                .is_none_or(can_complete_normally);
            let catch_completes = statement.handler.as_ref().is_some_and(|handler| {
                handler
                    .data()
                    .body
                    .data()
                    .statements
                    .last()
                    .is_none_or(can_complete_normally)
            });
            try_completes || catch_completes
        }
        Statement::Switch(statement) => {
            // Without a default the discriminant may match no case, so the
            // switch always completes normally. With a default it completes
            // normally only if some case can fall out the bottom: it ends in
            // an unlabeled `break` (which exits the switch), or it is the last
            // case and its final statement completes normally (control drops
            // out the bottom). An empty consequent is fall-through to the next
            // case and decides nothing on its own — except a trailing empty
            // case, which has nothing to fall through to and so drops out.
            let has_default = statement
                .cases
                .iter()
                .any(|case| case.data().test.is_none());
            if !has_default {
                return true;
            }
            let last_index = statement.cases.len().saturating_sub(1);
            statement.cases.iter().enumerate().any(|(index, case)| {
                let Some(last) = case.data().consequent.last() else {
                    // Empty consequent: falls through to the next case,
                    // unless it is the final case (nothing to fall into).
                    return index == last_index;
                };
                // An unlabeled break exits the switch normally. A labeled
                // break targets an enclosing statement and does not.
                if matches!(last.data(), Statement::Break(jump) if jump.label.is_none()) {
                    return true;
                }
                // Only the final case can drop out the bottom; any other
                // case that completes normally just falls through.
                index == last_index && can_complete_normally(last)
            })
        }
        _ => true,
    }
}
