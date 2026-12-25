use super::*;

impl<'a> Rewriter<'a> {
    pub(super) fn rename_class_self_in_nested_class(
        &mut self,
        mut class: ClassDeclaration,
        original: &str,
        class_symbol: Option<SymbolId>,
        temp: &IdentifierNode,
    ) -> ClassDeclaration {
        class.members =
            self.rename_class_self_in_members(class.members, original, class_symbol, temp);
        class.extends = class.extends.map(|mut heritage| {
            heritage.expression = Box::new(self.rename_class_self_in_expression(
                *heritage.expression,
                original,
                class_symbol,
                temp,
            ));
            heritage
        });
        class
    }

    pub(super) fn class_needs_static_temp(class: &ClassDeclaration, mode: FieldMode) -> bool {
        class.members.iter().any(|member| match member.data() {
            ClassMember::StaticBlock(_) => true,
            ClassMember::Property(property) => {
                property.modifiers.is_static
                    && !property.modifiers.is_declare
                    && !property.modifiers.is_abstract
                    && !matches!(property.name, PropertyName::Private(_))
                    && (!matches!(mode, FieldMode::Assign) || property.initializer.is_some())
            }
            _ => false,
        })
    }

    pub(super) fn sequence_part(&mut self, statement: Stmt) -> Expr {
        match statement.into_data() {
            Statement::Expression(value) => *value.expression,
            Statement::Variable(declaration) => {
                let mut declarations = declaration.declarations;
                if declarations.len() == 1
                    && let Some(declarator) = declarations.pop()
                {
                    let range = declarator.range();
                    if let VariableDeclarator {
                        binding,
                        initializer: Some(init),
                        ..
                    } = declarator.into_data()
                        && let BindingPattern::Identifier(name) = binding.into_data()
                    {
                        let left = self.syn_node(name.range(), AssignmentTarget::Identifier(name));
                        return self.syn_node(
                            range,
                            Expression::Assignment(AssignmentExpression {
                                operator: AssignmentOperator::Assign,
                                left,
                                right: init,
                            }),
                        );
                    }
                }
                unreachable!("class lowering sequences single declarator temps");
            }
            _ => unreachable!("class lowering sequences expression statements"),
        }
    }

    pub(super) fn lower_class_expression(
        &mut self,
        expression: &Expr,
        class_expression: &ClassExpression,
        inferred_name: Option<&str>,
        hoist_suspending: bool,
    ) -> Expr {
        if Self::needs(LanguageFeature::Classes, self.options)
            && let Some(lowered) =
                self.lower_es5_class_expression(expression, &class_expression.class)
        {
            return lowered;
        }
        if matches!(FieldMode::for_options(self.options), FieldMode::Native) {
            let lowered = self.lower_class(
                &class_expression.class,
                expression.range(),
                None,
                inferred_name,
            );
            let child_marked = self.any_marked(lowered.class.members.iter().map(|m| m.id()));
            return self.wrap_marked(
                expression.range(),
                Expression::Class(ClassExpression {
                    class: lowered.class,
                }),
                child_marked,
            );
        }
        let hoists_statics = Self::class_needs_static_temp(
            &class_expression.class,
            FieldMode::for_options(self.options),
        );
        let temp = self.reserved_temp();
        let mut class = class_expression.class.clone();
        if hoists_statics
            && let Some(name) = class.name.as_ref()
            && let Some(original) = self.identifier_name(name)
        {
            let class_symbol = self.model.and_then(|model| model.reference(name.id()));
            class.members =
                self.rename_class_self_in_members(class.members, &original, class_symbol, &temp);
        }
        let mut lowered = self.lower_class(&class, expression.range(), Some(&temp), inferred_name);
        // Nothing needed the temp — no field statements, computed keys,
        // heritage temps, or static steps — so tsc keeps the class
        // expression inline (classExpressionTest2 emits `var m = class C {`
        // with type parameters stripped, with no hoisted temp).
        if lowered.prelude.is_empty() && lowered.postlude.is_empty() {
            if let Some(scope) = self.expression_temp_scopes.last_mut() {
                scope.retain(|candidate| candidate.id() != temp.id());
            }
            let child_marked = self.any_marked(lowered.class.members.iter().map(|m| m.id()));
            return self.wrap_marked(
                expression.range(),
                Expression::Class(ClassExpression {
                    class: lowered.class,
                }),
                child_marked,
            );
        }
        // A suspending computed key cannot hoist out of an expression, so
        // expression contexts refuse the conversion loudly instead of
        // breaking silently. Where the caller drains key_prelude into an
        // enclosing statement list, the suspending key temps hoist out and
        // the machine splits them; static-field postludes reference the
        // constructed temp and can never hoist, so they refuse the same way.
        // Whole-prelude move only: partitioning the prelude would
        // reorder mixed suspending and clean keys, and computed keys
        // evaluate in member order. Entries never reference the class
        // temp (its declaration is pushed below), so the move is
        // order-safe. An await counts too: in expression position the
        // rewrite pass leaves it raw, and the machine entry gate then
        // refuses the whole generator loudly.
        let suspends = |statement: &Stmt| {
            count_branch_yields(std::slice::from_ref(statement)) > 0
                || statements_contain_await(std::slice::from_ref(statement))
        };
        let refused = lowered.prelude.iter().any(&suspends) && !hoist_suspending;
        if !refused && hoist_suspending && lowered.prelude.iter().any(&suspends) {
            self.key_prelude
                .extend(std::mem::take(&mut lowered.prelude));
        }
        let postlude_refused = lowered.postlude.iter().any(suspends);
        if refused || postlude_refused {
            self.diag(
                codes::GENERATOR_REQUIRES_ES2015,
                expression.range(),
                "generators require ScriptTarget::Es2015 or later",
            );
            // Returning the unlowered class keeps the failure loud and
            // honest: the machine's class walker (heritage, computed
            // names, field initializers) sees the suspension, refuses
            // the conversion, and the generator stays native.
            return expression.clone();
        }
        let class = self.syn_node(
            expression.range(),
            Expression::Class(ClassExpression {
                class: lowered.class,
            }),
        );
        if class_expression.class.name.is_none()
            && let Some(inferred) = inferred_name
        {
            lowered.postlude.insert(
                0,
                self.restore_class_name(&temp, inferred, expression.range()),
            );
        }
        let mut parts = Vec::with_capacity(lowered.prelude.len() + lowered.postlude.len() + 2);
        parts.extend(
            lowered
                .prelude
                .into_iter()
                .map(|statement| self.sequence_part(statement)),
        );
        parts.push(self.store_temp(&temp, class, expression.range()));
        parts.extend(
            lowered
                .postlude
                .into_iter()
                .map(|statement| self.sequence_part(statement)),
        );
        parts.push(self.syn_node(temp.range(), Expression::Identifier(temp.clone())));
        let sequence = self.syn_node(
            expression.range(),
            Expression::Sequence(SequenceExpression { expressions: parts }),
        );
        self.expanded_sequences.insert(sequence.id());
        sequence
    }

    pub(super) fn rewrite_call_arguments(
        &mut self,
        arguments: &[CallArgument],
    ) -> Vec<CallArgument> {
        arguments
            .iter()
            .map(|argument| match argument {
                CallArgument::Expression(value) => {
                    CallArgument::Expression(Box::new(self.rewrite_expr(value)))
                }
                CallArgument::Spread(spread) => CallArgument::Spread(SpreadElement {
                    argument: Box::new(self.rewrite_expr(&spread.argument)),
                }),
                CallArgument::Missing(missing) => CallArgument::Missing(missing.clone()),
            })
            .collect()
    }
    pub(super) fn rewrite_expr(&mut self, expression: &Expr) -> Expr {
        let rewritten = self.rewrite_expression(expression);
        if self.system_active() {
            return self.system_wrap_writes(expression, rewritten);
        }
        if self
            .cjs
            .as_ref()
            .is_some_and(|plan| !plan.live_locals.is_empty())
        {
            return self.publish_local_writes(expression, rewritten);
        }
        rewritten
    }
    pub(super) fn rewrite_binary_spine(&mut self, expression: &Expr) -> Expr {
        let mut operators = Vec::new();
        let mut ranges = Vec::new();
        let mut rights = Vec::new();
        let mut current = expression;
        while let Expression::Binary(value) = current.data() {
            operators.push(value.operator);
            ranges.push(current.range());
            rights.push(&*value.right);
            current = &value.left;
        }
        let private_left = if self.private_lowering_active() {
            self.private_identifier_name(current)
        } else {
            None
        };
        let mut rebuilt = self.rewrite_expr(current);
        for index in (0..operators.len()).rev() {
            let right = self.rewrite_expr(rights[index]);
            let operator = operators[index];
            let range = ranges[index];
            if operator == BinaryOperator::Exponentiate
                && Self::needs(LanguageFeature::Exponentiation, self.options)
            {
                rebuilt = self.math_pow(rebuilt, right, range);
                continue;
            }
            if index + 1 == operators.len()
                && operator == BinaryOperator::In
                && let Some(name) = &private_left
            {
                rebuilt = match self.resolve_private(name, private_names::PrivateAccess::In) {
                    Some(resolved) => self.private_in_call(right, &resolved, range),
                    None => {
                        let unresolved = self.ident("");
                        let left = self.node(rebuilt.range(), Expression::Identifier(unresolved));
                        self.node(
                            range,
                            Expression::Binary(BinaryExpression {
                                operator,
                                left: Box::new(left),
                                right: Box::new(right),
                            }),
                        )
                    }
                };
                continue;
            }
            rebuilt = self.node(
                range,
                Expression::Binary(BinaryExpression {
                    operator,
                    left: Box::new(rebuilt),
                    right: Box::new(right),
                }),
            );
        }
        rebuilt
    }

    pub(super) fn rewrite_logical_spine(&mut self, expression: &Expr) -> Expr {
        let mut operators = Vec::new();
        let mut ranges = Vec::new();
        let mut rights = Vec::new();
        let mut current = expression;
        while let Expression::Logical(value) = current.data() {
            operators.push(value.operator);
            ranges.push(current.range());
            rights.push(&*value.right);
            current = &value.left;
        }
        let mut rebuilt = self.rewrite_expr(current);
        for index in (0..operators.len()).rev() {
            let right = self.rewrite_expr(rights[index]);
            let operator = operators[index];
            let range = ranges[index];
            if operator == LogicalOperator::Nullish
                && Self::needs(LanguageFeature::NullishCoalescing, self.options)
            {
                rebuilt = self.lower_nullish_coalescing(rebuilt, right, range);
                continue;
            }
            rebuilt = self.node(
                range,
                Expression::Logical(LogicalExpression {
                    operator,
                    left: Box::new(rebuilt),
                    right: Box::new(right),
                }),
            );
        }
        rebuilt
    }

    pub(super) fn rewrite_access_spine(&mut self, expression: &Expr) -> Expr {
        let mut links: SmallVec<[&Expr; 8]> = SmallVec::new();
        let mut current = expression;
        while let Some(inner) = self.access_link_object(current) {
            links.push(current);
            current = inner;
        }
        let mut rebuilt = self.rewrite_expr(current);
        for link in links.into_iter().rev() {
            rebuilt = self.rebuild_access_link(link, rebuilt);
        }
        rebuilt
    }

    pub(super) fn access_link_object<'e>(&self, expression: &'e Expr) -> Option<&'e Expr> {
        match expression.data() {
            Expression::Member(_) if self.is_const_enum_use(expression.id()) => None,
            Expression::Call(call) => Some(&call.callee),
            Expression::Member(member) => Some(&member.object),
            _ => None,
        }
    }

    pub(super) fn rebuild_access_link(&mut self, link: &Expr, inner: Expr) -> Expr {
        if self.private_lowering_active()
            && let Expression::Member(member) = link.data()
            && let Some(name) = self.private_member_name(&member.property)
        {
            let range = link.range();
            return match self.resolve_private(&name, private_names::PrivateAccess::Read) {
                Some(resolved) => self.private_get_call(inner, &resolved, range),
                None => {
                    let property = MemberProperty::Named(self.ident(""));
                    self.node(
                        range,
                        Expression::Member(MemberExpression {
                            object: Box::new(inner),
                            property,
                            optional: member.optional,
                        }),
                    )
                }
            };
        }
        let data = match link.data() {
            Expression::Call(call) => {
                let callee = if self.cjs_call_needs_safe_wrap(&call.callee) {
                    self.cjs_wrap_callee(inner)
                } else {
                    inner
                };
                Expression::Call(CallExpression {
                    callee: Box::new(callee),
                    optional: call.optional,
                    type_arguments: None,
                    arguments: self.rewrite_call_arguments(&call.arguments),
                })
            }
            Expression::Member(member) => Expression::Member(MemberExpression {
                object: Box::new(inner),
                property: match &member.property {
                    MemberProperty::Computed(value) => {
                        MemberProperty::Computed(Box::new(self.rewrite_expr(value)))
                    }
                    other => other.clone(),
                },
                optional: member.optional,
            }),
            _ => return inner,
        };
        self.node(link.range(), data)
    }

    pub(super) fn rewrite_expression(&mut self, expression: &Expr) -> Expr {
        if self.replace_await
            && let Expression::Await(awaited) = expression.data()
        {
            let argument = self.rewrite_expr(&awaited.argument);
            return self.node(
                expression.range(),
                Expression::Yield(YieldExpression {
                    delegate: false,
                    argument: Some(Box::new(argument)),
                }),
            );
        }
        match expression.data() {
            // The printer inlines this value by the node's identity.
            Expression::Member(_) if self.is_const_enum_use(expression.id()) => expression.clone(),
            Expression::Class(class) => {
                let previous = self.replace_await;
                self.replace_await = false;
                let lowered = self.lower_class_expression(expression, class, None, false);
                self.replace_await = previous;
                lowered
            }
            Expression::Function(function) => {
                // A nested function-like owns its awaits: rewriting them
                // into yields here would emit `yield` inside a non-async
                // function, so the flag clears for the nested body and
                // restores after.
                let previous = self.replace_await;
                self.replace_await = false;
                let function = self.rewrite_function_like(&function.function, expression.range());
                self.replace_await = previous;
                self.node(
                    expression.range(),
                    Expression::Function(FunctionExpression { function }),
                )
            }
            Expression::Arrow(arrow) => {
                let previous = self.replace_await;
                self.replace_await = false;
                let rewritten = self.rewrite_arrow(expression, arrow);
                self.replace_await = previous;
                rewritten
            }
            Expression::Super if !self.super_contexts.is_empty() => self
                .rewrite_super_object(expression.range())
                .unwrap_or_else(|| expression.clone()),
            Expression::Call(call)
                if !self.super_contexts.is_empty()
                    && matches!(call.callee.data(), Expression::Super) =>
            {
                let arguments = self.rewrite_call_arguments(&call.arguments);
                self.node(
                    expression.range(),
                    Expression::Call(CallExpression {
                        arguments,
                        ..call.clone()
                    }),
                )
            }
            Expression::Call(call)
                if !self.super_contexts.is_empty()
                    && matches!(
                        call.callee.data(),
                        Expression::Member(member) if matches!(member.object.data(), Expression::Super)
                    ) =>
            {
                self.lower_super_method_call(expression, call)
            }
            Expression::Call(call)
                if self.private_lowering_active()
                    && matches!(
                        call.callee.data(),
                        Expression::Member(member) if matches!(member.property, MemberProperty::Private(_))
                    ) =>
            {
                self.lower_private_member_call(expression, call)
                    .unwrap_or_else(|| expression.clone())
            }
            Expression::Await(awaited) => {
                let argument = self.rewrite_expr(&awaited.argument);
                self.node(
                    expression.range(),
                    Expression::Await(AwaitExpression {
                        argument: Box::new(argument),
                    }),
                )
            }
            Expression::Call(_) | Expression::Member(_)
                if Self::needs(LanguageFeature::OptionalChaining, self.options)
                    && spine_has_optional(expression) =>
            {
                self.lower_optional_chain(expression)
            }
            Expression::Call(_) | Expression::Member(_) => self.rewrite_access_spine(expression),
            Expression::New(new_expr) => {
                let callee = self.rewrite_expr(&new_expr.callee);
                let arguments = self.rewrite_call_arguments(&new_expr.arguments);
                self.node(
                    expression.range(),
                    Expression::New(NewExpression {
                        callee: Box::new(callee),
                        type_arguments: None,
                        arguments,
                    }),
                )
            }
            Expression::Parenthesized(value) => {
                let inner = self.rewrite_expr(value);
                if wraps_type_assertion(value) && !opens_a_statement(asserted_operand(value)) {
                    return inner;
                }
                self.node(
                    expression.range(),
                    Expression::Parenthesized(Box::new(inner)),
                )
            }
            Expression::Sequence(value) => {
                let expressions = value
                    .expressions
                    .iter()
                    .map(|value| self.rewrite_expr(value))
                    .collect();
                self.node(
                    expression.range(),
                    Expression::Sequence(SequenceExpression { expressions }),
                )
            }
            Expression::Conditional(value) => {
                let test = self.rewrite_expr(&value.test);
                let consequent = self.rewrite_expr(&value.consequent);
                let alternate = self.rewrite_expr(&value.alternate);
                self.node(
                    expression.range(),
                    Expression::Conditional(ConditionalExpression {
                        test: Box::new(test),
                        consequent: Box::new(consequent),
                        alternate: Box::new(alternate),
                    }),
                )
            }
            Expression::Binary(_) => self.rewrite_binary_spine(expression),
            Expression::Logical(_) => self.rewrite_logical_spine(expression),
            Expression::Unary(value)
                if value.operator == UnaryOperator::Delete
                    && Self::needs(LanguageFeature::OptionalChaining, self.options)
                    && spine_has_optional(&value.argument) =>
            {
                self.lower_optional_chain_with_delete(&value.argument, true, expression.range())
            }
            Expression::Unary(value) => {
                let argument = self.rewrite_expr(&value.argument);
                self.node(
                    expression.range(),
                    Expression::Unary(UnaryExpression {
                        operator: value.operator,
                        argument: Box::new(argument),
                    }),
                )
            }
            Expression::As(value) => {
                let inner = self.rewrite_expr(&value.expression);
                self.node(
                    expression.range(),
                    Expression::As(AsExpression {
                        expression: Box::new(inner),
                        type_node: value.type_node.clone(),
                    }),
                )
            }
            Expression::Satisfies(value) => {
                let inner = self.rewrite_expr(&value.expression);
                self.node(
                    expression.range(),
                    Expression::Satisfies(SatisfiesExpression {
                        expression: Box::new(inner),
                        type_node: value.type_node.clone(),
                    }),
                )
            }
            Expression::TypeAssertion(value) => {
                let inner = self.rewrite_expr(&value.expression);
                self.node(
                    expression.range(),
                    Expression::TypeAssertion(TypeAssertionExpression {
                        expression: Box::new(inner),
                        type_node: value.type_node.clone(),
                    }),
                )
            }
            Expression::NonNull(value) => {
                let inner = self.rewrite_expr(&value.expression);
                self.node(
                    expression.range(),
                    Expression::NonNull(NonNullExpression {
                        expression: Box::new(inner),
                    }),
                )
            }
            Expression::Import(value) => {
                let source = self.rewrite_expr(&value.source);
                let options = value
                    .options
                    .as_deref()
                    .map(|value| Box::new(self.rewrite_expr(value)));
                if let Some(lowered) =
                    self.lower_commonjs_dynamic_import(expression.range(), &source)
                {
                    return lowered;
                }
                self.node(
                    expression.range(),
                    Expression::Import(ImportExpression {
                        source: Box::new(source),
                        options,
                    }),
                )
            }
            Expression::Assignment(assignment)
                if Self::needs(LanguageFeature::Destructuring, self.options)
                    && matches!(
                        assignment.left.data(),
                        AssignmentTarget::Object(_) | AssignmentTarget::Array(_)
                    ) =>
            {
                self.diag(
                    codes::DESTRUCTURING_ASSIGNMENT_REQUIRES_ES2015,
                    expression.range(),
                    "destructuring assignment requires ScriptTarget::Es2015 or later",
                );
                expression.clone()
            }
            Expression::Assignment(assignment)
                if Self::needs(LanguageFeature::ObjectRestSpread, self.options)
                    && !Self::needs(LanguageFeature::Destructuring, self.options)
                    && assignment.operator == AssignmentOperator::Assign
                    && matches!(
                        assignment.left.data(),
                        AssignmentTarget::Object(_) | AssignmentTarget::Array(_)
                    )
                    && object_rest::object_rest_in_target(&assignment.left) =>
            {
                self.lower_rest_assignment(assignment, expression.range(), true)
            }
            Expression::Assignment(assignment) => {
                if self.private_lowering_active()
                    && let Some(lowered) =
                        self.lower_private_destructured_assignment(expression, assignment)
                {
                    return lowered;
                }
                if self.private_lowering_active()
                    && let Some(lowered) =
                        self.lower_private_member_assignment(expression, assignment)
                {
                    return lowered;
                }
                if assignment.operator == AssignmentOperator::ExponentiateAssign
                    && Self::needs(LanguageFeature::Exponentiation, self.options)
                {
                    return self.lower_compound_exponentiation(expression, assignment);
                }
                if Self::needs(LanguageFeature::LogicalAssignment, self.options)
                    && matches!(
                        assignment.operator,
                        AssignmentOperator::LogicalAndAssign
                            | AssignmentOperator::LogicalOrAssign
                            | AssignmentOperator::NullishAssign
                    )
                {
                    return self.lower_logical_assignment(expression, assignment);
                }
                let right = self.rewrite_expr(&assignment.right);
                let left = self.rewrite_assignment_target(&assignment.left);
                self.node(
                    expression.range(),
                    Expression::Assignment(AssignmentExpression {
                        left,
                        right: Box::new(right),
                        ..assignment.clone()
                    }),
                )
            }
            Expression::This => self.rewrite_this(expression),
            Expression::Identifier(ident) => {
                if self.identifier_name(ident).as_deref() == Some("arguments")
                    && let Some(captured) = self.rewrite_arguments(expression)
                {
                    return captured;
                }
                if let Some(parameter) = self.namespace_member_parameter(expression.id())
                    && let Some(name) = self.identifier_name(ident)
                {
                    return self.namespace_member(&parameter, &name, expression.range());
                }
                if self.cjs_reads_exported_variable(expression.id())
                    && let Some(name) = self.identifier_name(ident)
                {
                    return self.namespace_member("exports", &name, expression.range());
                }
                if let Some(replacement) = self.cjs_identifier_replacement(expression) {
                    replacement
                } else {
                    expression.clone()
                }
            }
            Expression::Template(template) => {
                let template = self.rewrite_template(template);
                self.node(expression.range(), Expression::Template(template))
            }
            Expression::TaggedTemplate(tagged) => {
                if self.private_lowering_active()
                    && let Some(lowered) = self.lower_private_tagged_template(expression, tagged)
                {
                    return lowered;
                }
                let tag = self.rewrite_expr(&tagged.tag);
                let template = self.rewrite_template(&tagged.template);
                self.node(
                    expression.range(),
                    Expression::TaggedTemplate(TaggedTemplateExpression {
                        tag: Box::new(tag),
                        template,
                    }),
                )
            }
            Expression::Array(array) => {
                let elements = array
                    .elements
                    .iter()
                    .map(|element| match element {
                        ArrayElement::Expression(value) => {
                            ArrayElement::Expression(Box::new(self.rewrite_expr(value)))
                        }
                        ArrayElement::Spread(spread) => ArrayElement::Spread(SpreadElement {
                            argument: Box::new(self.rewrite_expr(&spread.argument)),
                        }),
                        other => other.clone(),
                    })
                    .collect();
                self.node(
                    expression.range(),
                    Expression::Array(ArrayLiteral { elements }),
                )
            }
            Expression::Object(object) => self.rewrite_object_literal(expression, object),
            Expression::Yield(value) => {
                let argument = value
                    .argument
                    .as_deref()
                    .map(|argument| Box::new(self.rewrite_expr(argument)));
                self.node(
                    expression.range(),
                    Expression::Yield(YieldExpression {
                        delegate: value.delegate,
                        argument,
                    }),
                )
            }
            Expression::Update(value) => {
                if self.private_lowering_active()
                    && let Some(lowered) = self.lower_private_member_update(expression, value)
                {
                    return lowered;
                }
                let argument = self.rewrite_assignment_target(&value.argument);
                self.node(
                    expression.range(),
                    Expression::Update(UpdateExpression {
                        operator: value.operator,
                        argument: Box::new(argument),
                        prefix: value.prefix,
                    }),
                )
            }
            _ => expression.clone(),
        }
    }

    pub(super) fn rewrite_template(&mut self, template: &TemplateLiteral) -> TemplateLiteral {
        TemplateLiteral {
            elements: template.elements.clone(),
            expressions: template
                .expressions
                .iter()
                .map(|value| self.rewrite_expr(value))
                .collect(),
        }
    }

    /// An object literal for a target without shorthand properties, methods,
    /// or computed names. Members before the first computed name stay in the
    /// literal; the rest assign through a temporary, in source order.
    pub(super) fn rewrite_object_literal(
        &mut self,
        expression: &Expr,
        object: &ObjectLiteral,
    ) -> Expr {
        let range = expression.range();
        let members: Vec<ObjectMemberNode> = object
            .members
            .iter()
            .map(|member| self.rewrite_object_member(member))
            .collect();
        if self.lowers_object_rest()
            && members
                .iter()
                .any(|member| matches!(member.data(), ObjectMember::Spread(_)))
            && !contains_yield(expression)
            && !contains_await(expression)
        {
            return self.lower_object_spread(members, range);
        }
        if !Self::needs(LanguageFeature::ObjectLiteralMembers, self.options)
            || !members
                .iter()
                .all(|member| object_member_downlevels(member.data()))
            || contains_yield(expression)
            || contains_await(expression)
        {
            return self.node(range, Expression::Object(ObjectLiteral { members }));
        }
        let split = members
            .iter()
            .position(|member| object_member_is_computed(member.data()))
            .unwrap_or(members.len());
        let (plain, computed) = members.split_at(split);
        let initial = plain
            .iter()
            .map(|member| self.downlevel_object_member(member))
            .collect();
        let literal = self.node(
            range,
            Expression::Object(ObjectLiteral { members: initial }),
        );
        if computed.is_empty() {
            return literal;
        }
        let temp = self.expression_temp();
        let mut parts = vec![self.store_temp(&temp, literal, range)];
        for index in 0..computed.len() {
            let part = self.assign_object_member(&temp, computed, index, range);
            parts.extend(part);
        }
        parts.push(self.syn_node(temp.range(), Expression::Identifier(temp.clone())));
        let sequence = self.syn_node(
            range,
            Expression::Sequence(SequenceExpression { expressions: parts }),
        );
        if self.file.source_text().spans_multiple_lines(range) {
            self.expanded_sequences.insert(sequence.id());
        }
        sequence
    }

    /// Object spread at es2015 through es2017 becomes a left-folded
    /// `Object.assign` chain. Each run of plain members is one literal
    /// argument and each spread contributes its argument expression; a
    /// leading spread adds an empty literal as the fold's seed.
    pub(super) fn lower_object_spread(
        &mut self,
        members: Vec<ObjectMemberNode>,
        range: TextRange,
    ) -> Expr {
        let leading_spread = matches!(
            members.first().map(|member| member.data()),
            Some(ObjectMember::Spread(_))
        );
        let mut args: Vec<Expr> = Vec::new();
        let mut run: Vec<ObjectMemberNode> = Vec::new();
        for member in members {
            match member.data() {
                ObjectMember::Spread(spread) => {
                    if !run.is_empty() {
                        args.push(self.node(
                            range,
                            Expression::Object(ObjectLiteral {
                                members: std::mem::take(&mut run),
                            }),
                        ));
                    }
                    args.push(spread.argument.as_ref().clone());
                }
                _ => run.push(member),
            }
        }
        if !run.is_empty() {
            args.push(self.node(range, Expression::Object(ObjectLiteral { members: run })));
        }
        if leading_spread {
            args.insert(
                0,
                self.node(range, Expression::Object(ObjectLiteral { members: vec![] })),
            );
        }
        let mut args = args.into_iter();
        let Some(mut acc) = args.next() else {
            return self.node(range, Expression::Object(ObjectLiteral { members: vec![] }));
        };
        for arg in args {
            acc = self.object_assign_call(acc, arg, range);
        }
        acc
    }

    /// `Object.assign(target, source)`.
    pub(super) fn object_assign_call(
        &mut self,
        target: Expr,
        source: Expr,
        range: TextRange,
    ) -> Expr {
        let object_ident = self.ident("Object");
        let object = self.node(range, Expression::Identifier(object_ident));
        let assign_ident = self.ident("assign");
        let assign = self.member_expr(&object, MemberProperty::Named(assign_ident), range);
        self.node(
            range,
            Expression::Call(CallExpression {
                callee: Box::new(assign),
                optional: false,
                type_arguments: None,
                arguments: vec![
                    CallArgument::Expression(Box::new(target)),
                    CallArgument::Expression(Box::new(source)),
                ],
            }),
        )
    }

    pub(super) fn downlevel_object_member(
        &mut self,
        member: &ObjectMemberNode,
    ) -> ObjectMemberNode {
        let converted = match member.data() {
            ObjectMember::Property(property) if property.shorthand => {
                ObjectMember::Property(ObjectProperty {
                    shorthand: false,
                    ..property.clone()
                })
            }
            ObjectMember::Method(method) if matches!(method.modifier, PropertyModifier::None) => {
                ObjectMember::Property(ObjectProperty {
                    name: method.name.clone(),
                    value: Box::new(self.method_function(method, member.range())),
                    modifier: PropertyModifier::None,
                    shorthand: false,
                })
            }
            _ => return member.clone(),
        };
        self.node(member.range(), converted)
    }

    pub(super) fn method_function(&mut self, method: &ObjectMethod, range: TextRange) -> Expr {
        let function = FunctionLike {
            decorators: Vec::new(),
            name: None,
            type_parameters: None,
            return_type: None,
            ..method.function.clone()
        };
        self.syn_node(range, Expression::Function(FunctionExpression { function }))
    }

    /// The statement-free form of one member after the first computed name:
    /// `temp[key] = value`, or one `Object.defineProperty` for an accessor
    /// pair. A second accessor of a pair yields nothing.
    pub(super) fn assign_object_member(
        &mut self,
        temp: &IdentifierNode,
        members: &[ObjectMemberNode],
        index: usize,
        literal_range: TextRange,
    ) -> Option<Expr> {
        let member = &members[index];
        let range = member.range();
        match member.data() {
            ObjectMember::Property(property) => {
                let value = (*property.value).clone();
                Some(self.assign_through_temp(temp, &property.name, value, range))
            }
            ObjectMember::Method(method) if matches!(method.modifier, PropertyModifier::None) => {
                let value = self.method_function(method, range);
                Some(self.assign_through_temp(temp, &method.name, value, range))
            }
            ObjectMember::Method(accessor) => {
                self.define_accessor(temp, members, index, accessor, literal_range)
            }
            ObjectMember::Spread(_) | ObjectMember::Missing(_) => {
                unreachable!("object_member_downlevels rejects spreads and missing members")
            }
        }
    }

    pub(super) fn assign_through_temp(
        &mut self,
        temp: &IdentifierNode,
        name: &PropertyName,
        value: Expr,
        range: TextRange,
    ) -> Expr {
        let object = self.syn_node(temp.range(), Expression::Identifier(temp.clone()));
        let property = self.member_property(name, range);
        let left = self.syn_node(
            range,
            AssignmentTarget::Member(AssignmentMemberTarget {
                object: Box::new(object),
                property,
            }),
        );
        self.syn_node(
            range,
            Expression::Assignment(AssignmentExpression {
                operator: AssignmentOperator::Assign,
                left,
                right: Box::new(value),
            }),
        )
    }

    /// `Object.defineProperty(temp, key, { get, set, enumerable, configurable })`
    /// for the accessor at `index` and its same-named partner, which tsc
    /// emits once, at the first of the two.
    pub(super) fn define_accessor(
        &mut self,
        temp: &IdentifierNode,
        members: &[ObjectMemberNode],
        index: usize,
        accessor: &ObjectMethod,
        literal_range: TextRange,
    ) -> Option<Expr> {
        let partner_of = |other: &ObjectMemberNode| match other.data() {
            ObjectMember::Method(method) => {
                !matches!(method.modifier, PropertyModifier::None)
                    && std::mem::discriminant(&method.modifier)
                        != std::mem::discriminant(&accessor.modifier)
                    && self.same_static_name(&method.name, &accessor.name)
            }
            _ => false,
        };
        if members[..index].iter().any(partner_of) {
            return None;
        }
        let partner = members[index + 1..].iter().find(|other| partner_of(other));
        let partner = partner.and_then(|other| match other.data() {
            ObjectMember::Method(method) => Some(method),
            _ => None,
        });
        let range = members[index].range();
        let (getter, setter) = match accessor.modifier {
            PropertyModifier::Get => (Some(accessor), partner),
            _ => (partner, Some(accessor)),
        };
        let mut entries = Vec::new();
        for (key, method) in [("get", getter), ("set", setter)] {
            if let Some(method) = method {
                entries.push((key, self.method_function(method, range)));
            }
        }
        entries.push(("enumerable", self.boolean_expr(false)));
        entries.push(("configurable", self.boolean_expr(true)));
        let descriptor_members = self.object_members(entries, literal_range);
        let descriptor = self.node(
            literal_range,
            Expression::Object(ObjectLiteral {
                members: descriptor_members,
            }),
        );
        let object = self.ident("Object");
        let callee = self.member_ident(&object, "defineProperty", range);
        let receiver = self.syn_node(temp.range(), Expression::Identifier(temp.clone()));
        let key = self.property_key_expression(&accessor.name, range);
        Some(self.syn_node(
            range,
            Expression::Call(CallExpression {
                callee: Box::new(callee),
                optional: false,
                type_arguments: None,
                arguments: vec![
                    CallArgument::Expression(Box::new(receiver)),
                    CallArgument::Expression(Box::new(key)),
                    CallArgument::Expression(Box::new(descriptor)),
                ],
            }),
        ))
    }
}
