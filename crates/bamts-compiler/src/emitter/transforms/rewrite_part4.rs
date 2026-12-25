use super::*;

impl<'a> Rewriter<'a> {
    pub(super) fn member_ident(
        &mut self,
        object: &IdentifierNode,
        key: &str,
        range: TextRange,
    ) -> Expr {
        let object_expr = self.node(object.range(), Expression::Identifier(object.clone()));
        let property = self.ident(key);
        self.node(
            range,
            Expression::Member(MemberExpression {
                object: Box::new(object_expr),
                property: MemberProperty::Named(property),
                optional: false,
            }),
        )
    }

    pub(super) fn member_index(
        &mut self,
        object: &IdentifierNode,
        index: usize,
        range: TextRange,
    ) -> Expr {
        let object_expr = self.node(object.range(), Expression::Identifier(object.clone()));
        let index_expr = self.number_expr(&index.to_string());
        self.node(
            range,
            Expression::Member(MemberExpression {
                object: Box::new(object_expr),
                property: MemberProperty::Computed(Box::new(index_expr)),
                optional: false,
            }),
        )
    }

    /// `object.property` / `object[key]` over an arbitrary value expression.
    pub(super) fn member_expr(
        &mut self,
        object: &Expr,
        property: MemberProperty,
        range: TextRange,
    ) -> Expr {
        self.node(
            range,
            Expression::Member(MemberExpression {
                object: Box::new(object.clone()),
                property,
                optional: false,
            }),
        )
    }

    /// Lowers one destructuring assignment at targets below ES2015 into a
    /// statement per assignment target. The right-hand side evaluates once,
    /// nested pattern values are captured in temps, and computed keys that
    /// are not bare identifiers evaluate once into a preceding temp.
    pub(super) fn lower_assignment_destructuring(
        &mut self,
        range: TextRange,
        assignment: &AssignmentExpression,
    ) -> Vec<Stmt> {
        let mut statements = Vec::new();
        let right = self.rewrite_expr(&assignment.right);
        let value = if matches!(right.data(), Expression::Identifier(_)) {
            right
        } else {
            let temp = self.temp_ident();
            statements.push(self.make_temp_declaration(temp.clone(), right, range));
            self.node(temp.range(), Expression::Identifier(temp))
        };
        self.lower_assignment_target(&assignment.left, &value, &mut statements, range);
        statements
    }

    pub(super) fn lower_assignment_target(
        &mut self,
        target: &AssignmentTargetNode,
        value: &Expr,
        statements: &mut Vec<Stmt>,
        range: TextRange,
    ) {
        match target.data() {
            AssignmentTarget::Identifier(_) | AssignmentTarget::Member(_) => {
                let published = self.live_exports_of(target).pop();
                let assignment = Expression::Assignment(AssignmentExpression {
                    operator: AssignmentOperator::Assign,
                    left: self.rewrite_assignment_target(target),
                    right: Box::new(value.clone()),
                });
                let expression = self.node(target.range(), assignment);
                let expression = match published {
                    Some((_, names)) => self.cjs_assign_exports(&names, expression, target.range()),
                    None => expression,
                };
                statements.push(self.node(
                    target.range(),
                    Statement::Expression(ExpressionStatement {
                        expression: Box::new(expression),
                    }),
                ));
            }
            AssignmentTarget::Object(pattern) => {
                for property in &pattern.properties {
                    self.lower_assignment_property(property, value, statements, range);
                }
            }
            AssignmentTarget::Array(pattern) => {
                for (index, element) in pattern.elements.iter().enumerate() {
                    match element {
                        AssignmentArrayElement::Target(inner) => {
                            let index_expr = self.number_expr(&index.to_string());
                            let member = self.member_expr(
                                value,
                                MemberProperty::Computed(Box::new(index_expr)),
                                range,
                            );
                            self.assign_or_recurse(inner, member, statements, range);
                        }
                        AssignmentArrayElement::Rest(inner) => {
                            let slice = self.slice_of(value, index, range);
                            self.assign_or_recurse(inner, slice, statements, range);
                        }
                        AssignmentArrayElement::Elision | AssignmentArrayElement::Missing(_) => {}
                    }
                }
            }
            AssignmentTarget::Missing(_) => {}
            AssignmentTarget::Invalid(_) => {}
        }
    }

    /// Reads `member` once when `target` nests a pattern, otherwise assigns
    /// it directly.
    pub(super) fn assign_or_recurse(
        &mut self,
        target: &AssignmentTargetNode,
        member: Expr,
        statements: &mut Vec<Stmt>,
        range: TextRange,
    ) {
        if matches!(
            target.data(),
            AssignmentTarget::Object(_) | AssignmentTarget::Array(_)
        ) {
            let temp = self.temp_ident();
            statements.push(self.make_temp_declaration(temp.clone(), member, range));
            let value = self.node(temp.range(), Expression::Identifier(temp));
            self.lower_assignment_target(target, &value, statements, range);
        } else {
            self.lower_assignment_target(target, &member, statements, range);
        }
    }

    pub(super) fn lower_assignment_property(
        &mut self,
        property: &AssignmentObjectProperty,
        value: &Expr,
        statements: &mut Vec<Stmt>,
        range: TextRange,
    ) {
        let Some(member) = self.assignment_property_member(property, value, statements) else {
            // A folded spread element has no name or target; report it the
            // way the diagnostic for nested forms would.
            self.diag(
                codes::DESTRUCTURING_ASSIGNMENT_REQUIRES_ES2015,
                property_name_range(&property.name),
                "destructuring assignment requires ScriptTarget::Es2015 or later",
            );
            return;
        };
        if let Some(default) = &property.initializer {
            let read = self.temp_ident();
            statements.push(self.make_temp_declaration(read.clone(), member, range));
            let reference = self.node(read.range(), Expression::Identifier(read.clone()));
            let void_zero = self.void_zero(range);
            let test = self.node(
                range,
                Expression::Binary(BinaryExpression {
                    operator: BinaryOperator::StrictEqual,
                    left: Box::new(reference),
                    right: Box::new(void_zero),
                }),
            );
            let left = self.node(read.range(), AssignmentTarget::Identifier(read.clone()));
            let default_value = self.rewrite_expr(default);
            let assignment = Expression::Assignment(AssignmentExpression {
                operator: AssignmentOperator::Assign,
                left,
                right: Box::new(default_value),
            });
            let expression = self.node(range, assignment);
            let consequent = self.node(
                range,
                Statement::Expression(ExpressionStatement {
                    expression: Box::new(expression),
                }),
            );
            statements.push(self.node(
                range,
                Statement::If(IfStatement {
                    test: Box::new(test),
                    consequent: Box::new(consequent),
                    alternate: None,
                }),
            ));
            let read_value = self.node(read.range(), Expression::Identifier(read));
            self.assign_or_recurse(&property.target, read_value, statements, range);
        } else {
            self.assign_or_recurse(&property.target, member, statements, range);
        }
    }

    /// The `value[key]` read for one assignment-pattern property. String and
    /// number literal names keep their bracket form; a bare identifier
    /// computed key is pure and inlines, and any other computed key
    /// evaluates once into a preceding temp.
    pub(super) fn assignment_property_member(
        &mut self,
        property: &AssignmentObjectProperty,
        value: &Expr,
        statements: &mut Vec<Stmt>,
    ) -> Option<Expr> {
        let range = property_name_range(&property.name);
        match &property.name {
            PropertyName::Identifier(ident) => {
                let key = self.token_text(ident.data().token()).to_owned();
                let property = self.ident(&key);
                Some(self.member_expr(value, MemberProperty::Named(property), range))
            }
            PropertyName::String(literal) => {
                let key = self.node(
                    literal.range(),
                    Expression::Literal(Literal::String(literal.clone())),
                );
                Some(self.member_expr(value, MemberProperty::Computed(Box::new(key)), range))
            }
            PropertyName::Number(literal) => {
                let key = self.node(
                    literal.range(),
                    Expression::Literal(Literal::Number(literal.clone())),
                );
                Some(self.member_expr(value, MemberProperty::Computed(Box::new(key)), range))
            }
            PropertyName::Computed(key) => {
                let key = self.rewrite_expr(key);
                let key = if matches!(key.data(), Expression::Identifier(_)) {
                    key
                } else {
                    let temp = self.temp_ident();
                    statements.push(self.make_temp_declaration(temp.clone(), key.clone(), range));
                    self.node(temp.range(), Expression::Identifier(temp))
                };
                Some(self.member_expr(value, MemberProperty::Computed(Box::new(key)), range))
            }
            PropertyName::Private(_) | PropertyName::Missing(_) => None,
        }
    }

    pub(super) fn slice_call(
        &mut self,
        object: &IdentifierNode,
        start: usize,
        range: TextRange,
    ) -> Expr {
        let object = self.node(object.range(), Expression::Identifier(object.clone()));
        self.slice_of(&object, start, range)
    }

    pub(super) fn slice_of(&mut self, object: &Expr, start: usize, range: TextRange) -> Expr {
        let property = self.ident("slice");
        let member = self.member_expr(object, MemberProperty::Named(property), range);
        let start_expr = self.number_expr(&start.to_string());
        self.node(
            range,
            Expression::Call(CallExpression {
                callee: Box::new(member),
                optional: false,
                type_arguments: None,
                arguments: vec![CallArgument::Expression(Box::new(start_expr))],
            }),
        )
    }

    /// The `__rest` exclusion array. Static keys contribute plain
    /// strings; computed keys contribute tsc's runtime coercion
    /// (`typeof t === "symbol" ? t : t + ""`), because the excluded
    /// property name is only known at runtime.
    pub(super) fn rest_exclude_array(&mut self, keys: &[RestExcludeKey], range: TextRange) -> Expr {
        let mut elements = Vec::new();
        for key in keys {
            let expr = match key {
                RestExcludeKey::Static(name) => {
                    let literal = self.string_literal(name);
                    self.node(
                        literal.range(),
                        Expression::Literal(Literal::String(literal)),
                    )
                }
                RestExcludeKey::Computed(temp) => {
                    let temp_expr = self.node(temp.range(), Expression::Identifier(temp.clone()));
                    let symbol = self.string_literal("symbol");
                    let symbol_expr =
                        self.node(symbol.range(), Expression::Literal(Literal::String(symbol)));
                    let typeof_argument =
                        self.node(temp.range(), Expression::Identifier(temp.clone()));
                    let typeof_expr = self.node(
                        temp.range(),
                        Expression::Unary(UnaryExpression {
                            operator: UnaryOperator::Typeof,
                            argument: Box::new(typeof_argument),
                        }),
                    );
                    let test = self.node(
                        temp.range(),
                        Expression::Binary(BinaryExpression {
                            operator: BinaryOperator::StrictEqual,
                            left: Box::new(typeof_expr),
                            right: Box::new(symbol_expr),
                        }),
                    );
                    let empty = self.string_literal("");
                    let empty_expr =
                        self.node(empty.range(), Expression::Literal(Literal::String(empty)));
                    let concat_left = self.node(temp.range(), Expression::Identifier(temp.clone()));
                    let concat = self.node(
                        temp.range(),
                        Expression::Binary(BinaryExpression {
                            operator: BinaryOperator::Add,
                            left: Box::new(concat_left),
                            right: Box::new(empty_expr),
                        }),
                    );
                    self.node(
                        temp.range(),
                        Expression::Conditional(ConditionalExpression {
                            test: Box::new(test),
                            consequent: Box::new(temp_expr),
                            alternate: Box::new(concat),
                        }),
                    )
                }
            };
            elements.push(ArrayElement::Expression(Box::new(expr)));
        }
        self.node(range, Expression::Array(ArrayLiteral { elements }))
    }

    pub(super) fn rest_call(
        &mut self,
        object: &IdentifierNode,
        excluded: Expr,
        range: TextRange,
    ) -> Expr {
        let callee = self.helper_ident(HelperKind::Rest);
        let object_expr = self.node(object.range(), Expression::Identifier(object.clone()));
        self.node(
            range,
            Expression::Call(CallExpression {
                callee: Box::new(callee),
                optional: false,
                type_arguments: None,
                arguments: vec![
                    CallArgument::Expression(Box::new(object_expr)),
                    CallArgument::Expression(Box::new(excluded)),
                ],
            }),
        )
    }

    pub(super) fn rewrite_class_statement(
        &mut self,
        statement: &Stmt,
        class: &ClassDeclaration,
    ) -> Vec<Stmt> {
        self.rewrite_class_dispatch(statement, statement.range(), class, ExportWrapper::None)
    }

    pub(super) fn rewrite_named_export_class(
        &mut self,
        statement: &Stmt,
        inner: &Stmt,
        class: &ClassDeclaration,
    ) -> Vec<Stmt> {
        self.rewrite_class_dispatch(statement, inner.range(), class, ExportWrapper::Named)
    }

    pub(super) fn rewrite_default_export_class(
        &mut self,
        statement: &Stmt,
        class: &ClassDeclaration,
    ) -> Vec<Stmt> {
        self.rewrite_class_dispatch(statement, statement.range(), class, ExportWrapper::Default)
    }

    pub(super) fn rewrite_class_dispatch(
        &mut self,
        statement: &Stmt,
        class_range: TextRange,
        class: &ClassDeclaration,
        wrapper: ExportWrapper,
    ) -> Vec<Stmt> {
        if let Some(statements) =
            self.lower_legacy_decorated_class(statement.range(), class_range, class, wrapper)
        {
            return statements;
        }
        if Self::needs(LanguageFeature::Classes, self.options) {
            if let Some(statements) =
                self.lower_es5_class_statement(statement, class_range, class, wrapper)
            {
                return statements;
            }
            self.diag(
                codes::CLASS_REQUIRES_ES2015,
                statement.range(),
                "class syntax requires ScriptTarget::Es2015 or later",
            );
            return vec![statement.clone()];
        }
        let mut class = class.clone();
        let mut restored_name = None;
        if matches!(wrapper, ExportWrapper::Default) && class.name.is_none() {
            let name = self.temp_ident();
            class.name = Some(name.clone());
            restored_name = Some(name);
        }
        let mut lowered = self.lower_class(&class, class_range, None, None);
        if restored_name.is_some() && lowered.postlude.is_empty() {
            restored_name = None;
            lowered.class.name = None;
        }
        let class_statement = self.node(class_range, Statement::Class(lowered.class));
        let wrapped = match wrapper {
            ExportWrapper::None => class_statement,
            ExportWrapper::Named => self.node(
                statement.range(),
                Statement::Export(ExportDeclaration::Named(
                    ExportNamedDeclaration::Declaration(Box::new(class_statement)),
                )),
            ),
            ExportWrapper::Default => {
                let Statement::Class(class) = class_statement.data() else {
                    unreachable!("class dispatch must produce class");
                };
                self.node(
                    statement.range(),
                    Statement::Export(ExportDeclaration::Default(ExportDefaultDeclaration {
                        value: ExportDefaultValue::Class(class.clone()),
                    })),
                )
            }
        };
        lowered.prelude.push(wrapped);
        if let Some(name) = restored_name {
            lowered
                .prelude
                .push(self.restore_default_class_name(&name, statement.range()));
        }
        lowered.prelude.extend(lowered.postlude);
        lowered.prelude
    }

    pub(super) fn lower_class(
        &mut self,
        class: &ClassDeclaration,
        range: TextRange,
        static_target: Option<&IdentifierNode>,
        inferred_name: Option<&str>,
    ) -> ClassLowering {
        let mode = FieldMode::for_options(self.options);
        let mut class = class.clone();
        let derived = class.extends.is_some();
        let es5 = Self::needs(LanguageFeature::Classes, self.options);
        let private_active = !es5 && self.private_lowering_active();
        let mut private_plan = private_active
            .then(|| self.plan_private_class(&mut class, static_target, inferred_name));
        let mut constructor_temps: Option<Stmt> = None;
        let private_brand = private_plan
            .as_ref()
            .and_then(|plan| plan.instances.clone())
            .map(|instances| self.private_brand_statement(&instances, range));
        let mut ctor_this_captured = false;
        let mut static_this = false;
        let mut prelude = Vec::new();
        let mut instance = Vec::new();
        let mut static_steps = Vec::new();
        let mut members = Vec::new();
        let mut constructor = None;
        let class_has_suspending_key = class.members.iter().any(|member| {
            let name = match member.data() {
                ClassMember::Property(property) => Some(&property.name),
                ClassMember::Method(method) => Some(&method.name),
                ClassMember::AutoAccessor(accessor) => Some(&accessor.name),
                _ => None,
            };
            matches!(
                name,
                Some(PropertyName::Computed(key))
                    if contains_yield(key) || contains_await(key)
            )
        });
        let has_computed = class.members.iter().any(|member| {
            let name = match member.data() {
                ClassMember::Property(property) => Some(&property.name),
                ClassMember::Method(method) => Some(&method.name),
                ClassMember::AutoAccessor(accessor) => Some(&accessor.name),
                ClassMember::Constructor(_)
                | ClassMember::StaticBlock(_)
                | ClassMember::IndexSignature(_)
                | ClassMember::Missing(_)
                | ClassMember::Semicolon => None,
            };
            name.is_some_and(|name| matches!(name, PropertyName::Computed(_)))
        });
        if !matches!(mode, FieldMode::Native)
            && has_computed
            && let Some(heritage) = class.extends.as_mut()
        {
            let temp = self.temp_ident();
            let value = self.rewrite_expr(&heritage.expression);
            prelude.push(self.make_temp_declaration(
                temp.clone(),
                value,
                heritage.expression.range(),
            ));
            *heritage.expression = self.node(temp.range(), Expression::Identifier(temp));
        } else if let Some(heritage) = class.extends.as_mut() {
            *heritage.expression = self.rewrite_expr(&heritage.expression);
        }
        let mut constructor_slot = 0;
        for member in &class.members {
            match member.data() {
                ClassMember::Constructor(ctor) => {
                    let mut ctor = ctor.clone();
                    let scope = es5.then_some(MemberScope {
                        is_static: false,
                        rebinds_this: derived,
                    });
                    let (((parameters, rest_decls), mut statements, temps), captured) = self
                        .with_class_member(scope, |this| {
                            this.expression_temp_scopes.push(Vec::new());
                            let (parameters, rest_decls) =
                                this.rewrite_parameters(&ctor.parameters);
                            let statements = this.rewrite_statements(&ctor.body.data().statements);
                            let temps = this.expression_temp_scopes.pop().unwrap_or_default();
                            ((parameters, rest_decls), statements, temps)
                        });
                    ctor_this_captured |= !derived && captured.is_some();
                    ctor.parameters = parameters;
                    let temps = self.temp_declaration(temps, ctor.body.range());
                    if derived || matches!(mode, FieldMode::Native) {
                        statements.splice(0..0, temps);
                    } else {
                        constructor_temps = temps;
                    }
                    if !rest_decls.is_empty() {
                        self.prepend_rest_declaration(
                            &mut statements,
                            VariableKind::Var,
                            rest_decls,
                            ctor.body.range(),
                        );
                    }
                    ctor.body = self.kept_block(&ctor.body, statements);
                    constructor_slot = members.len();
                    constructor = Some(self.node(member.range(), ClassMember::Constructor(ctor)));
                }
                ClassMember::Property(property)
                    if property.modifiers.is_declare || property.modifiers.is_abstract => {}
                ClassMember::Property(property) if matches!(mode, FieldMode::Native) => {
                    let mut property = property.clone();
                    property.name = self.rewrite_property_name(&property.name);
                    property.initializer = property
                        .initializer
                        .as_deref()
                        .map(|value| Box::new(self.rewrite_expr(value)));
                    members.push(self.node(member.range(), ClassMember::Property(property)));
                }
                ClassMember::Property(property) => {
                    if matches!(property.name, PropertyName::Private(_)) {
                        if !private_active {
                            if !self.options.target.supports(LanguageFeature::Classes) {
                                self.diag(
                                    codes::PRIVATE_FIELD_REQUIRES_ES2022,
                                    member.range(),
                                    "private class fields require ScriptTarget::Es2022 or later",
                                );
                            }
                            members.push(member.clone());
                            continue;
                        }
                        let slot = private_plan
                            .as_mut()
                            .and_then(|plan| plan.slots.pop_front())
                            .expect("private property has a minted slot");
                        let scope = es5.then_some(MemberScope {
                            is_static: property.modifiers.is_static,
                            rebinds_this: derived && !property.modifiers.is_static,
                        });
                        let init = self
                            .with_class_member(scope, |this| {
                                property
                                    .initializer
                                    .as_deref()
                                    .map(|value| this.rewrite_expr(value))
                                    .unwrap_or_else(|| this.void_zero(member.range()))
                            })
                            .0;
                        if property.modifiers.is_static {
                            let holder = slot.holder.expect("static field has a holder");
                            if let Some(plan) = private_plan.as_mut() {
                                plan.static_fields.push((holder, init));
                            }
                        } else {
                            instance.push(InstanceInit::Lowered(self.private_field_set_statement(
                                &slot.state,
                                init,
                                member.range(),
                            )));
                        }
                        continue;
                    }
                    let name =
                        self.lower_class_member_name(&property.name, &mut prelude, member.range());
                    // Assignment semantics define nothing for a declaration
                    // without an initializer: tsc emits no assignment and no
                    // constructor for it (baseline
                    // computedPropertyNames36_ES5(target=es2015).js keeps
                    // `class Foo {\n}`). Define mode still materializes the
                    // `void 0` default through defineProperty below, so only
                    // Assign drops the entry. Computed-key side effects already
                    // live in `prelude`, independent of this push.
                    if property.initializer.is_none() && matches!(mode, FieldMode::Assign) {
                        continue;
                    }
                    let scope = es5.then_some(MemberScope {
                        is_static: property.modifiers.is_static,
                        rebinds_this: derived && !property.modifiers.is_static,
                    });
                    let (init, captured) = self.with_class_member(scope, |this| {
                        property
                            .initializer
                            .as_deref()
                            .map(|value| this.rewrite_expr(value))
                            .unwrap_or_else(|| this.void_zero(member.range()))
                    });
                    if captured.is_some() {
                        if property.modifiers.is_static {
                            static_this = true;
                        } else {
                            ctor_this_captured |= !derived;
                        }
                    }
                    let field = FieldInit {
                        name,
                        init,
                        range: member.range(),
                    };
                    if property.modifiers.is_static {
                        static_steps.push(StaticStep::Field(Box::new(field)));
                    } else {
                        instance.push(InstanceInit::Field(field));
                    }
                }
                ClassMember::Method(method) => {
                    if let Some(plan) = private_plan.as_mut()
                        && matches!(method.name, PropertyName::Private(_))
                    {
                        let slot = plan
                            .slots
                            .pop_front()
                            .expect("private method has a minted slot");
                        let holder = slot.holder.expect("private method has a function");
                        let (function, _) = self.with_class_member(None, |this| {
                            this.rewrite_function_like(&method.function, member.range())
                        });
                        let assignment =
                            self.private_function_assignment(&holder, function, member.range());
                        if let Some(plan) = private_plan.as_mut() {
                            plan.functions.push(assignment);
                        }
                        continue;
                    }
                    let mut method = method.clone();
                    let hoist_all = class.extends.is_some() || class_has_suspending_key;
                    method.name = if matches!(mode, FieldMode::Native) || !hoist_all {
                        self.rewrite_property_name(&method.name)
                    } else {
                        self.lower_class_member_name(&method.name, &mut prelude, member.range())
                    };
                    let scope = es5.then_some(MemberScope {
                        is_static: method.modifiers.is_static,
                        rebinds_this: false,
                    });
                    let (function, _) = self.with_class_member(scope, |this| {
                        this.rewrite_function_like(&method.function, member.range())
                    });
                    method.function = function;
                    members.push(self.node(member.range(), ClassMember::Method(method)));
                }
                ClassMember::AutoAccessor(accessor) if matches!(mode, FieldMode::Native) => {
                    let mut accessor = accessor.clone();
                    accessor.name = self.rewrite_property_name(&accessor.name);
                    accessor.initializer = accessor
                        .initializer
                        .as_deref()
                        .map(|value| Box::new(self.rewrite_expr(value)));
                    members.push(self.node(member.range(), ClassMember::AutoAccessor(accessor)));
                }
                ClassMember::AutoAccessor(_) => {
                    self.diag(
                        codes::AUTO_ACCESSOR_REQUIRES_ES2022,
                        member.range(),
                        "auto-accessors require ScriptTarget::Es2022 or later",
                    );
                    members.push(member.clone());
                }
                ClassMember::StaticBlock(block) if matches!(mode, FieldMode::Native) => {
                    let statements = self.rewrite_statements(&block.data().statements);
                    let rewritten = self.node(block.range(), Block { statements });
                    members.push(self.node(member.range(), ClassMember::StaticBlock(rewritten)));
                }
                ClassMember::StaticBlock(block) => {
                    self.expression_temp_scopes.push(Vec::new());
                    let scope = es5.then_some(MemberScope {
                        is_static: true,
                        rebinds_this: false,
                    });
                    let (mut statements, captured) = self.with_class_member(scope, |this| {
                        this.rewrite_statements(&block.data().statements)
                    });
                    static_this |= captured.is_some();
                    let temps = self.expression_temp_scopes.pop().unwrap_or_default();
                    if let Some(declaration) = self.temp_declaration(temps, block.range()) {
                        statements.insert(0, declaration);
                    }
                    static_steps.push(StaticStep::Block(
                        self.node(block.range(), Block { statements }),
                    ));
                }
                ClassMember::IndexSignature(_)
                | ClassMember::Missing(_)
                | ClassMember::Semicolon => {
                    members.push(member.clone());
                }
            }
        }
        debug_assert!(
            matches!(mode, FieldMode::Native)
                || !has_computed
                || class.extends.is_none()
                || !prelude.is_empty(),
            "heritage must be captured before computed keys"
        );
        if matches!(mode, FieldMode::Native) {
            if let Some(ctor) = constructor {
                let ctor = if derived {
                    self.assign_parameter_properties_after_super(ctor)
                } else {
                    ctor
                };
                members.insert(constructor_slot, ctor);
            }
        } else {
            let this_receiver = (es5 && derived).then(|| self.capture_name("_this"));
            let mut inits: Vec<Stmt> = constructor_temps.into_iter().chain(private_brand).collect();
            for init in instance {
                inits.push(match init {
                    InstanceInit::Field(field) => {
                        self.field_statement(this_receiver.as_ref(), &field, mode)
                    }
                    InstanceInit::Lowered(statement) => statement,
                });
            }
            if let Some(ctor) = self.lower_constructor(constructor, inits, derived, range) {
                let ctor = if ctor_this_captured {
                    self.declare_constructor_this(ctor)
                } else if derived && !es5 {
                    self.assign_parameter_properties_after_super(ctor)
                } else {
                    ctor
                };
                members.insert(0, ctor);
            }
        }
        class.members = members;
        let mut postlude = Vec::new();
        if let Some(plan) = private_plan.take() {
            self.private_class_scopes.pop();
            let declared_name = match static_target {
                Some(_) => None,
                None => class.name.clone(),
            };
            postlude.extend(self.private_postlude(plan, declared_name.as_ref(), range));
        }
        if !matches!(mode, FieldMode::Native)
            && let Some(name) = static_target.or(class.name.as_ref())
        {
            for step in static_steps {
                postlude.push(match step {
                    StaticStep::Field(mut field) => {
                        field.init = self.substitute_static_expr(&field.init, name);
                        self.field_statement(Some(name), &field, mode)
                    }
                    StaticStep::Block(block) => {
                        let block = self.substitute_static_block(&block, name);
                        self.static_block_statement(block, range)
                    }
                });
            }
        }
        ClassLowering {
            class,
            prelude,
            postlude,
            static_this,
        }
    }

    pub(super) fn lower_class_member_name(
        &mut self,
        name: &PropertyName,
        prelude: &mut Vec<Stmt>,
        range: TextRange,
    ) -> PropertyName {
        let PropertyName::Computed(expression) = name else {
            return name.clone();
        };
        let temp = self.temp_ident();
        let value = self.rewrite_expr(expression);
        prelude.push(self.make_temp_declaration(temp.clone(), value, range));
        PropertyName::Computed(Box::new(
            self.node(temp.range(), Expression::Identifier(temp)),
        ))
    }

    pub(super) fn rewrite_property_name(&mut self, name: &PropertyName) -> PropertyName {
        match name {
            PropertyName::Computed(value) => {
                PropertyName::Computed(Box::new(self.rewrite_expr(value)))
            }
            other => other.clone(),
        }
    }

    pub(super) fn make_temp_declaration(
        &mut self,
        temp: IdentifierNode,
        value: Expr,
        range: TextRange,
    ) -> Stmt {
        let declaration = self.make_declarator(temp, Some(value), range);
        self.syn_node(
            range,
            Statement::Variable(VariableDeclaration {
                range,
                // Temps can land inside machine bodies that clone
                // verbatim; `let` there is a SyntaxError at ES5, but
                // ES2015+ targets keep the tighter binding.
                kind: if self.options.target >= ScriptTarget::Es2015 {
                    VariableKind::Let
                } else {
                    VariableKind::Var
                },
                declarations: vec![declaration],
            }),
        )
    }

    /// `var _this = this;` at the top of a constructor whose arrows captured it.
    pub(super) fn declare_constructor_this(
        &mut self,
        constructor: ClassMemberNode,
    ) -> ClassMemberNode {
        let ClassMember::Constructor(ctor) = constructor.data() else {
            unreachable!("constructor slot must contain constructor");
        };
        let range = constructor.range();
        let name = self.capture_name("_this");
        let value = self.syn_node(range, Expression::This);
        let declaration = self.make_temp_declaration(name, value, range);
        let mut statements = vec![declaration];
        statements.extend(ctor.body.data().statements.iter().cloned());
        let body = self.syn_node(ctor.body.range(), Block { statements });
        self.syn_node(
            range,
            ClassMember::Constructor(ConstructorDeclaration {
                body,
                ..ctor.clone()
            }),
        )
    }

    pub(super) fn lower_constructor(
        &mut self,
        constructor: Option<ClassMemberNode>,
        inits: Vec<Stmt>,
        derived: bool,
        range: TextRange,
    ) -> Option<ClassMemberNode> {
        if inits.is_empty() && constructor.is_none() {
            return None;
        }
        match constructor {
            Some(existing) => {
                let ClassMember::Constructor(ctor) = existing.data() else {
                    unreachable!("constructor slot must contain constructor");
                };
                let original_len = ctor.body.data().statements.len();
                let inits_empty = inits.is_empty();
                let mut statements = if derived {
                    self.splice_after_super(&ctor.body.data().statements, &inits)
                } else {
                    let mut statements = inits;
                    statements.extend(ctor.body.data().statements.clone());
                    statements
                };
                let (parameters, rest_decls) = self.rewrite_parameters(&ctor.parameters);
                if !rest_decls.is_empty() {
                    self.prepend_rest_declaration(
                        &mut statements,
                        VariableKind::Var,
                        rest_decls,
                        ctor.body.range(),
                    );
                }
                // A body carrying no field inits and no spliced statements
                // is authored content: keep the wrapper untainted (original
                // id space) so the empty-body layout gate can read its
                // authored lines (ParameterList6 keeps `constructor(C) {\n}`).
                // Any synthesized content keeps the tainted mint.
                let body = if inits_empty && statements.len() == original_len {
                    self.node(ctor.body.range(), Block { statements })
                } else {
                    self.syn_node(ctor.body.range(), Block { statements })
                };
                Some(self.syn_node(
                    existing.range(),
                    ClassMember::Constructor(ConstructorDeclaration {
                        body,
                        parameters,
                        ..ctor.clone()
                    }),
                ))
            }
            None => {
                let mut statements = Vec::new();
                if derived {
                    statements.push(self.super_forward_call(range));
                }
                statements.extend(inits);
                let body = self.syn_node(range, Block { statements });
                Some(self.syn_node(
                    range,
                    ClassMember::Constructor(ConstructorDeclaration {
                        decorators: Vec::new(),
                        modifiers: DeclarationModifiers::default(),
                        parameters: Vec::new(),
                        body,
                    }),
                ))
            }
        }
    }

    /// `this.y = y;` cannot run before `super()`, so a derived constructor
    /// takes its parameter property assignments after each super call
    /// instead of at the head of its body.
    pub(super) fn assign_parameter_properties_after_super(
        &mut self,
        constructor: ClassMemberNode,
    ) -> ClassMemberNode {
        let ClassMember::Constructor(ctor) = constructor.data() else {
            return constructor;
        };
        let mut parameters = ctor.parameters.clone();
        let mut assignments = Vec::new();
        for parameter in &mut parameters {
            let data = parameter.data();
            let modifiers = &data.modifiers;
            if modifiers.accessibility.is_none() && !modifiers.is_readonly && !modifiers.is_override
            {
                continue;
            }
            let BindingPattern::Identifier(name) = data.binding.data() else {
                continue;
            };
            let field = FieldInit {
                name: PropertyName::Identifier(name.clone()),
                init: self.syn_node(name.range(), Expression::Identifier(name.clone())),
                range: parameter.range(),
            };
            assignments.push(self.field_statement(None, &field, FieldMode::Assign));
            *parameter = self.syn_node(
                parameter.range(),
                Parameter {
                    modifiers: ParameterModifiers::default(),
                    ..data.clone()
                },
            );
        }
        if assignments.is_empty() {
            return constructor;
        }
        let statements = self.splice_after_super(&ctor.body.data().statements, &assignments);
        let body = self.syn_node(ctor.body.range(), Block { statements });
        self.syn_node(
            constructor.range(),
            ClassMember::Constructor(ConstructorDeclaration {
                body,
                parameters,
                ..ctor.clone()
            }),
        )
    }

    pub(super) fn splice_after_super(&mut self, statements: &[Stmt], inits: &[Stmt]) -> Vec<Stmt> {
        let mut out = Vec::new();
        for statement in statements {
            match statement.data() {
                Statement::Expression(expr) if is_super_call_expression(&expr.expression) => {
                    out.push(statement.clone());
                    out.extend(inits.iter().cloned());
                }
                Statement::Block(block) => {
                    let statements = self.splice_after_super(&block.data().statements, inits);
                    let child_marked = self.any_marked(statements.iter().map(|s| s.id()));
                    let block = self.wrap_marked(block.range(), Block { statements }, child_marked);
                    out.push(self.wrap_marked(
                        statement.range(),
                        Statement::Block(block),
                        child_marked,
                    ));
                }
                Statement::If(if_stmt) => {
                    let consequent = self.splice_super_statement(&if_stmt.consequent, inits);
                    let alternate = if_stmt
                        .alternate
                        .as_deref()
                        .map(|value| Box::new(self.splice_super_statement(value, inits)));
                    let child_marked = self.any_marked(
                        [consequent.id()]
                            .into_iter()
                            .chain(alternate.iter().map(|a| a.id())),
                    );
                    out.push(self.wrap_marked(
                        statement.range(),
                        Statement::If(IfStatement {
                            test: if_stmt.test.clone(),
                            consequent: Box::new(consequent),
                            alternate,
                        }),
                        child_marked,
                    ));
                }
                Statement::Try(try_stmt) => {
                    let statements =
                        self.splice_after_super(&try_stmt.block.data().statements, inits);
                    let block_marked = self.any_marked(statements.iter().map(|s| s.id()));
                    let block = self.wrap_marked(
                        try_stmt.block.range(),
                        Block { statements },
                        block_marked,
                    );
                    let handler = try_stmt.handler.as_ref().map(|handler| {
                        let statements =
                            self.splice_after_super(&handler.data().body.data().statements, inits);
                        let body_marked = self.any_marked(statements.iter().map(|s| s.id()));
                        let body = self.wrap_marked(
                            handler.data().body.range(),
                            Block { statements },
                            body_marked,
                        );
                        let handler_marked = body_marked;
                        self.wrap_marked(
                            handler.range(),
                            CatchClause {
                                binding: handler.data().binding.clone(),
                                body,
                            },
                            handler_marked,
                        )
                    });
                    let finalizer = try_stmt.finalizer.as_ref().map(|block| {
                        let statements = self.splice_after_super(&block.data().statements, inits);
                        let marked = self.any_marked(statements.iter().map(|s| s.id()));
                        self.wrap_marked(block.range(), Block { statements }, marked)
                    });
                    let child_marked = block_marked
                        || handler
                            .as_ref()
                            .is_some_and(|h| self.synthesized_ids.contains(&h.id()))
                        || finalizer
                            .as_ref()
                            .is_some_and(|f| self.synthesized_ids.contains(&f.id()));
                    out.push(self.wrap_marked(
                        statement.range(),
                        Statement::Try(TryStatement {
                            block,
                            handler,
                            finalizer,
                        }),
                        child_marked,
                    ));
                }
                Statement::For(value) => {
                    let body = self.splice_super_statement(&value.body, inits);
                    let child_marked = self.synthesized_ids.contains(&body.id());
                    out.push(self.wrap_marked(
                        statement.range(),
                        Statement::For(ForStatement {
                            body: Box::new(body),
                            ..value.clone()
                        }),
                        child_marked,
                    ));
                }
                Statement::ForIn(value) => {
                    let body = self.splice_super_statement(&value.body, inits);
                    let child_marked = self.synthesized_ids.contains(&body.id());
                    out.push(self.wrap_marked(
                        statement.range(),
                        Statement::ForIn(ForInStatement {
                            body: Box::new(body),
                            ..value.clone()
                        }),
                        child_marked,
                    ));
                }
                Statement::ForOf(value) => {
                    let body = self.splice_super_statement(&value.body, inits);
                    let child_marked = self.synthesized_ids.contains(&body.id());
                    out.push(self.wrap_marked(
                        statement.range(),
                        Statement::ForOf(ForOfStatement {
                            body: Box::new(body),
                            ..value.clone()
                        }),
                        child_marked,
                    ));
                }
                Statement::While(value) => {
                    let body = self.splice_super_statement(&value.body, inits);
                    let child_marked = self.synthesized_ids.contains(&body.id());
                    out.push(self.wrap_marked(
                        statement.range(),
                        Statement::While(WhileStatement {
                            body: Box::new(body),
                            ..value.clone()
                        }),
                        child_marked,
                    ));
                }
                Statement::DoWhile(value) => {
                    let body = self.splice_super_statement(&value.body, inits);
                    let child_marked = self.synthesized_ids.contains(&body.id());
                    out.push(self.wrap_marked(
                        statement.range(),
                        Statement::DoWhile(DoWhileStatement {
                            body: Box::new(body),
                            ..value.clone()
                        }),
                        child_marked,
                    ));
                }
                Statement::Labeled(value) => {
                    let body = self.splice_super_statement(&value.body, inits);
                    let child_marked = self.synthesized_ids.contains(&body.id());
                    out.push(self.wrap_marked(
                        statement.range(),
                        Statement::Labeled(LabeledStatement {
                            label: value.label.clone(),
                            body: Box::new(body),
                        }),
                        child_marked,
                    ));
                }
                Statement::Switch(value) => {
                    let cases = value
                        .cases
                        .iter()
                        .map(|case| {
                            let consequent =
                                self.splice_after_super(&case.data().consequent, inits);
                            let child_marked = self.any_marked(consequent.iter().map(|s| s.id()));
                            self.wrap_marked(
                                case.range(),
                                SwitchCase {
                                    test: case.data().test.clone(),
                                    consequent,
                                },
                                child_marked,
                            )
                        })
                        .collect::<Vec<_>>();
                    let child_marked = self.any_marked(cases.iter().map(|c| c.id()));
                    out.push(self.wrap_marked(
                        statement.range(),
                        Statement::Switch(SwitchStatement {
                            discriminant: value.discriminant.clone(),
                            cases,
                        }),
                        child_marked,
                    ));
                }
                Statement::Expression(value) => {
                    let expression = self.wrap_super_calls(&value.expression, inits);
                    let child_marked = self.synthesized_ids.contains(&expression.id());
                    out.push(self.wrap_marked(
                        statement.range(),
                        Statement::Expression(ExpressionStatement {
                            expression: Box::new(expression),
                        }),
                        child_marked,
                    ));
                }
                Statement::Return(value) => {
                    let argument = value
                        .argument
                        .as_deref()
                        .map(|value| Box::new(self.wrap_super_calls(value, inits)));
                    let child_marked = argument
                        .as_ref()
                        .is_some_and(|a| self.synthesized_ids.contains(&a.id()));
                    out.push(self.wrap_marked(
                        statement.range(),
                        Statement::Return(ReturnStatement { argument }),
                        child_marked,
                    ));
                }
                Statement::Throw(value) => {
                    let argument = self.wrap_super_calls(&value.argument, inits);
                    let child_marked = self.synthesized_ids.contains(&argument.id());
                    out.push(self.wrap_marked(
                        statement.range(),
                        Statement::Throw(ThrowStatement {
                            argument: Box::new(argument),
                        }),
                        child_marked,
                    ));
                }
                _ => out.push(statement.clone()),
            }
        }
        out
    }
}
