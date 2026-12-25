use super::*;

impl<'a> Rewriter<'a> {
    pub(super) fn wrap_super_calls(&mut self, expression: &Expr, inits: &[Stmt]) -> Expr {
        if is_super_call_expression(expression) {
            let mut expressions = vec![expression.clone()];
            expressions.extend(inits.iter().filter_map(|statement| {
                let Statement::Expression(value) = statement.data() else {
                    return None;
                };
                Some(value.expression.as_ref().clone())
            }));
            expressions.push(self.syn_node(expression.range(), Expression::This));
            return self.syn_node(
                expression.range(),
                Expression::Sequence(SequenceExpression { expressions }),
            );
        }
        match expression.data() {
            Expression::Call(call) => {
                let callee = self.wrap_super_calls(&call.callee, inits);
                let arguments = call
                    .arguments
                    .iter()
                    .map(|argument| match argument {
                        CallArgument::Expression(value) => {
                            CallArgument::Expression(Box::new(self.wrap_super_calls(value, inits)))
                        }
                        CallArgument::Spread(spread) => CallArgument::Spread(SpreadElement {
                            argument: Box::new(self.wrap_super_calls(&spread.argument, inits)),
                        }),
                        CallArgument::Missing(missing) => CallArgument::Missing(missing.clone()),
                    })
                    .collect();
                self.node(
                    expression.range(),
                    Expression::Call(CallExpression {
                        callee: Box::new(callee),
                        optional: call.optional,
                        type_arguments: call.type_arguments.clone(),
                        arguments,
                    }),
                )
            }
            Expression::Conditional(value) => {
                let test = self.wrap_super_calls(&value.test, inits);
                let consequent = self.wrap_super_calls(&value.consequent, inits);
                let alternate = self.wrap_super_calls(&value.alternate, inits);
                self.node(
                    expression.range(),
                    Expression::Conditional(ConditionalExpression {
                        test: Box::new(test),
                        consequent: Box::new(consequent),
                        alternate: Box::new(alternate),
                    }),
                )
            }
            Expression::Binary(value) => {
                let left = self.wrap_super_calls(&value.left, inits);
                let right = self.wrap_super_calls(&value.right, inits);
                self.node(
                    expression.range(),
                    Expression::Binary(BinaryExpression {
                        operator: value.operator,
                        left: Box::new(left),
                        right: Box::new(right),
                    }),
                )
            }
            Expression::Logical(value) => {
                let left = self.wrap_super_calls(&value.left, inits);
                let right = self.wrap_super_calls(&value.right, inits);
                self.node(
                    expression.range(),
                    Expression::Logical(LogicalExpression {
                        operator: value.operator,
                        left: Box::new(left),
                        right: Box::new(right),
                    }),
                )
            }
            Expression::Sequence(value) => {
                let expressions = value
                    .expressions
                    .iter()
                    .map(|value| self.wrap_super_calls(value, inits))
                    .collect();
                self.node(
                    expression.range(),
                    Expression::Sequence(SequenceExpression { expressions }),
                )
            }
            Expression::Parenthesized(value) => {
                let value = self.wrap_super_calls(value, inits);
                self.node(
                    expression.range(),
                    Expression::Parenthesized(Box::new(value)),
                )
            }
            Expression::Assignment(value) => {
                let right = self.wrap_super_calls(&value.right, inits);
                self.node(
                    expression.range(),
                    Expression::Assignment(AssignmentExpression {
                        right: Box::new(right),
                        ..value.clone()
                    }),
                )
            }
            Expression::Arrow(arrow) => {
                let body = match &arrow.body {
                    FunctionBody::Expression(value) => {
                        FunctionBody::Expression(Box::new(self.wrap_super_calls(value, inits)))
                    }
                    FunctionBody::Block(block) => {
                        let statements = self.splice_after_super(&block.data().statements, inits);
                        FunctionBody::Block(self.node(block.range(), Block { statements }))
                    }
                    FunctionBody::Missing(missing) => FunctionBody::Missing(missing.clone()),
                };
                self.node(
                    expression.range(),
                    Expression::Arrow(ArrowFunction {
                        body,
                        ..arrow.clone()
                    }),
                )
            }
            Expression::Function(_) | Expression::Class(_) => expression.clone(),
            _ => expression.clone(),
        }
    }
    pub(super) fn splice_super_statement(&mut self, statement: &Stmt, inits: &[Stmt]) -> Stmt {
        let statements = self.splice_after_super(std::slice::from_ref(statement), inits);
        if statements.len() == 1 {
            return statements.into_iter().next().expect("one statement");
        }
        let child_marked = self.any_marked(statements.iter().map(|s| s.id()));
        let block = self.wrap_marked(statement.range(), Block { statements }, child_marked);
        self.wrap_marked(statement.range(), Statement::Block(block), child_marked)
    }

    pub(super) fn field_statement(
        &mut self,
        class_name: Option<&IdentifierNode>,
        field: &FieldInit,
        mode: FieldMode,
    ) -> Stmt {
        if matches!(mode, FieldMode::Define) {
            return self.define_field_statement(class_name, field);
        }
        let object = match class_name {
            Some(name) => self.syn_node(name.range(), Expression::Identifier(name.clone())),
            None => self.syn_node(field.range, Expression::This),
        };
        let property = self.member_property(&field.name, field.range);
        let target = self.syn_node(
            field.range,
            AssignmentTarget::Member(AssignmentMemberTarget {
                object: Box::new(object),
                property,
            }),
        );
        let assignment = self.syn_node(
            field.range,
            Expression::Assignment(AssignmentExpression {
                operator: AssignmentOperator::Assign,
                left: target,
                right: Box::new(field.init.clone()),
            }),
        );
        self.syn_node(
            field.range,
            Statement::Expression(ExpressionStatement {
                expression: Box::new(assignment),
            }),
        )
    }

    pub(super) fn define_field_statement(
        &mut self,
        class_name: Option<&IdentifierNode>,
        field: &FieldInit,
    ) -> Stmt {
        let object = self.ident("Object");
        let callee = self.member_ident(&object, "defineProperty", field.range);
        let receiver = match class_name {
            Some(name) => self.syn_node(name.range(), Expression::Identifier(name.clone())),
            None => self.syn_node(field.range, Expression::This),
        };
        let key = self.property_key_expression(&field.name, field.range);
        let enumerable = self.boolean_expr(true);
        let configurable = self.boolean_expr(true);
        let writable = self.boolean_expr(true);
        let descriptor = self.object_literal(
            vec![
                ("enumerable", enumerable),
                ("configurable", configurable),
                ("writable", writable),
                ("value", field.init.clone()),
            ],
            field.range,
        );
        let call = self.syn_node(
            field.range,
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
        );
        self.syn_node(
            field.range,
            Statement::Expression(ExpressionStatement {
                expression: Box::new(call),
            }),
        )
    }

    pub(super) fn member_property(
        &mut self,
        name: &PropertyName,
        range: TextRange,
    ) -> MemberProperty {
        match name {
            PropertyName::Identifier(name) => MemberProperty::Named(name.clone()),
            PropertyName::Private(name) => MemberProperty::Private(name.clone()),
            PropertyName::Computed(value) => MemberProperty::Computed(value.clone()),
            PropertyName::String(value) => MemberProperty::Computed(Box::new(self.node(
                value.range(),
                Expression::Literal(Literal::String(value.clone())),
            ))),
            PropertyName::Number(value) => MemberProperty::Computed(Box::new(self.node(
                value.range(),
                Expression::Literal(Literal::Number(value.clone())),
            ))),
            PropertyName::Missing(_) => MemberProperty::Computed(Box::new(self.void_zero(range))),
        }
    }

    pub(super) fn property_key_expression(
        &mut self,
        name: &PropertyName,
        range: TextRange,
    ) -> Expr {
        match name {
            PropertyName::Identifier(name) => {
                let (source, _, _) = self.finish_source().expect("synthetic source");
                let range = name.data().token().range();
                let start = source
                    .utf16_to_byte(range.start())
                    .expect("identifier start is a source boundary");
                let end = source
                    .utf16_to_byte(range.end())
                    .expect("identifier end is a source boundary");
                let text = source.as_str()[start..end].to_owned();
                let literal = self.string_literal(&text);
                self.node(
                    literal.range(),
                    Expression::Literal(Literal::String(literal)),
                )
            }
            PropertyName::Private(_) => self.void_zero(range),
            PropertyName::Computed(value) => value.as_ref().clone(),
            PropertyName::String(value) => self.node(
                value.range(),
                Expression::Literal(Literal::String(value.clone())),
            ),
            PropertyName::Number(value) => self.node(
                value.range(),
                Expression::Literal(Literal::Number(value.clone())),
            ),
            PropertyName::Missing(_) => self.void_zero(range),
        }
    }

    /// Builds a wholly synthesized object literal. Every mint records in the
    /// taint set: the printer's single-line object gate keys on it, and an
    /// untainted descriptor collapsed `Object.defineProperty(this, "foo",
    /// { ... })` onto one line where tsc expands (override18 regression).
    pub(super) fn object_literal(&mut self, entries: Vec<(&str, Expr)>, range: TextRange) -> Expr {
        let members = self.object_members(entries, range);
        self.syn_node(range, Expression::Object(ObjectLiteral { members }))
    }

    pub(super) fn object_members(
        &mut self,
        entries: Vec<(&str, Expr)>,
        range: TextRange,
    ) -> Vec<ObjectMemberNode> {
        let mut members = Vec::new();
        for (name, value) in entries {
            let property = ObjectProperty {
                name: PropertyName::Identifier(self.ident(name)),
                value: Box::new(value),
                modifier: PropertyModifier::None,
                shorthand: false,
            };
            members.push(self.syn_node(range, ObjectMember::Property(property)));
        }
        members
    }

    pub(super) fn substitute_static_block(
        &mut self,
        block: &BlockNode,
        class_name: &IdentifierNode,
    ) -> BlockNode {
        let statements = block
            .data()
            .statements
            .iter()
            .map(|statement| self.substitute_static_statement(statement, class_name))
            .collect();
        self.node(block.range(), Block { statements })
    }

    pub(super) fn substitute_static_statement(
        &mut self,
        statement: &Stmt,
        class_name: &IdentifierNode,
    ) -> Stmt {
        match statement.data() {
            Statement::Expression(value) => {
                let expression = self.substitute_static_expr(&value.expression, class_name);
                self.node(
                    statement.range(),
                    Statement::Expression(ExpressionStatement {
                        expression: Box::new(expression),
                    }),
                )
            }
            Statement::Return(value) => {
                let argument = value.argument.as_deref().map(|expression| {
                    Box::new(self.substitute_static_expr(expression, class_name))
                });
                self.node(
                    statement.range(),
                    Statement::Return(ReturnStatement { argument }),
                )
            }
            Statement::Throw(value) => {
                let argument = self.substitute_static_expr(&value.argument, class_name);
                self.node(
                    statement.range(),
                    Statement::Throw(ThrowStatement {
                        argument: Box::new(argument),
                    }),
                )
            }
            Statement::Variable(value) => {
                let declarations = value
                    .declarations
                    .iter()
                    .map(|declaration| {
                        let initializer =
                            declaration.data().initializer.as_deref().map(|value| {
                                Box::new(self.substitute_static_expr(value, class_name))
                            });
                        self.node(
                            declaration.range(),
                            VariableDeclarator {
                                initializer,
                                ..declaration.data().clone()
                            },
                        )
                    })
                    .collect();
                self.node(
                    statement.range(),
                    Statement::Variable(VariableDeclaration {
                        declarations,
                        ..value.clone()
                    }),
                )
            }
            Statement::Block(block) => {
                let block = self.substitute_static_block(block, class_name);
                self.node(statement.range(), Statement::Block(block))
            }
            Statement::If(value) => {
                let test = self.substitute_static_expr(&value.test, class_name);
                let consequent = self.substitute_static_statement(&value.consequent, class_name);
                let alternate = value
                    .alternate
                    .as_deref()
                    .map(|value| Box::new(self.substitute_static_statement(value, class_name)));
                self.node(
                    statement.range(),
                    Statement::If(IfStatement {
                        test: Box::new(test),
                        consequent: Box::new(consequent),
                        alternate,
                    }),
                )
            }
            Statement::While(value) => {
                let test = self.substitute_static_expr(&value.test, class_name);
                let body = self.substitute_static_statement(&value.body, class_name);
                self.node(
                    statement.range(),
                    Statement::While(WhileStatement {
                        test: Box::new(test),
                        body: Box::new(body),
                    }),
                )
            }
            Statement::DoWhile(value) => {
                let body = self.substitute_static_statement(&value.body, class_name);
                let test = self.substitute_static_expr(&value.test, class_name);
                self.node(
                    statement.range(),
                    Statement::DoWhile(DoWhileStatement {
                        body: Box::new(body),
                        test: Box::new(test),
                    }),
                )
            }
            Statement::For(value) => {
                let initializer = value
                    .initializer
                    .as_ref()
                    .map(|initializer| match initializer {
                        ForInitializer::Expression(value) => ForInitializer::Expression(Box::new(
                            self.substitute_static_expr(value, class_name),
                        )),
                        ForInitializer::Variable(value) => ForInitializer::Variable(value.clone()),
                    });
                let test = value
                    .test
                    .as_deref()
                    .map(|value| Box::new(self.substitute_static_expr(value, class_name)));
                let update = value
                    .update
                    .as_deref()
                    .map(|value| Box::new(self.substitute_static_expr(value, class_name)));
                let body = self.substitute_static_statement(&value.body, class_name);
                self.node(
                    statement.range(),
                    Statement::For(ForStatement {
                        initializer,
                        test,
                        update,
                        body: Box::new(body),
                    }),
                )
            }
            Statement::ForIn(value) => {
                let object = self.substitute_static_expr(&value.object, class_name);
                let body = self.substitute_static_statement(&value.body, class_name);
                self.node(
                    statement.range(),
                    Statement::ForIn(ForInStatement {
                        object: Box::new(object),
                        body: Box::new(body),
                        ..value.clone()
                    }),
                )
            }
            Statement::ForOf(value) => {
                let iterable = self.substitute_static_expr(&value.iterable, class_name);
                let body = self.substitute_static_statement(&value.body, class_name);
                self.node(
                    statement.range(),
                    Statement::ForOf(ForOfStatement {
                        iterable: Box::new(iterable),
                        body: Box::new(body),
                        ..value.clone()
                    }),
                )
            }
            Statement::Labeled(value) => {
                let body = self.substitute_static_statement(&value.body, class_name);
                self.node(
                    statement.range(),
                    Statement::Labeled(LabeledStatement {
                        label: value.label.clone(),
                        body: Box::new(body),
                    }),
                )
            }
            Statement::Switch(value) => {
                let discriminant = self.substitute_static_expr(&value.discriminant, class_name);
                let cases = value
                    .cases
                    .iter()
                    .map(|case| {
                        let test =
                            case.data().test.as_deref().map(|value| {
                                Box::new(self.substitute_static_expr(value, class_name))
                            });
                        let consequent = case
                            .data()
                            .consequent
                            .iter()
                            .map(|value| self.substitute_static_statement(value, class_name))
                            .collect();
                        self.node(case.range(), SwitchCase { test, consequent })
                    })
                    .collect();
                self.node(
                    statement.range(),
                    Statement::Switch(SwitchStatement {
                        discriminant: Box::new(discriminant),
                        cases,
                    }),
                )
            }
            Statement::Try(value) => {
                let block = self.substitute_static_block(&value.block, class_name);
                let handler = value.handler.as_ref().map(|handler| {
                    let body = self.substitute_static_block(&handler.data().body, class_name);
                    self.node(
                        handler.range(),
                        CatchClause {
                            binding: handler.data().binding.clone(),
                            body,
                        },
                    )
                });
                let finalizer = value
                    .finalizer
                    .as_ref()
                    .map(|block| self.substitute_static_block(block, class_name));
                self.node(
                    statement.range(),
                    Statement::Try(TryStatement {
                        block,
                        handler,
                        finalizer,
                    }),
                )
            }
            Statement::With(value) => {
                let object = self.substitute_static_expr(&value.object, class_name);
                let body = self.substitute_static_statement(&value.body, class_name);
                self.node(
                    statement.range(),
                    Statement::With(WithStatement {
                        object: Box::new(object),
                        body: Box::new(body),
                    }),
                )
            }
            Statement::Function(_) | Statement::Class(_) => statement.clone(),
            Statement::Import(_)
            | Statement::ImportEquals(_)
            | Statement::Export(_)
            | Statement::Interface(_)
            | Statement::TypeAlias(_)
            | Statement::Enum(_)
            | Statement::Namespace(_)
            | Statement::Declare(_)
            | Statement::Empty
            | Statement::Break(_)
            | Statement::Continue(_)
            | Statement::Debugger
            | Statement::Missing(_) => statement.clone(),
        }
    }

    pub(super) fn substitute_static_expr(
        &mut self,
        expression: &Expr,
        class_name: &IdentifierNode,
    ) -> Expr {
        match expression.data() {
            Expression::This => self.node(
                class_name.range(),
                Expression::Identifier(class_name.clone()),
            ),
            Expression::Member(member) if matches!(member.object.data(), Expression::Super) => {
                self.static_super_get(&member.property, class_name, expression.range())
            }
            Expression::Call(call)
                if matches!(
                    call.callee.data(),
                    Expression::Member(MemberExpression { object, .. })
                        if matches!(object.data(), Expression::Super)
                ) =>
            {
                let Expression::Member(member) = call.callee.data() else {
                    unreachable!("guarded super member");
                };
                let get = self.static_super_get(&member.property, class_name, expression.range());
                let call_name = self.ident("call");
                let callee = self.node(
                    expression.range(),
                    Expression::Member(MemberExpression {
                        object: Box::new(get),
                        property: MemberProperty::Named(call_name),
                        optional: false,
                    }),
                );
                let receiver = self.node(
                    class_name.range(),
                    Expression::Identifier(class_name.clone()),
                );
                let mut arguments = vec![CallArgument::Expression(Box::new(receiver))];
                arguments.extend(call.arguments.iter().map(|argument| match argument {
                    CallArgument::Expression(value) => CallArgument::Expression(Box::new(
                        self.substitute_static_expr(value, class_name),
                    )),
                    CallArgument::Spread(spread) => CallArgument::Spread(SpreadElement {
                        argument: Box::new(
                            self.substitute_static_expr(&spread.argument, class_name),
                        ),
                    }),
                    CallArgument::Missing(missing) => CallArgument::Missing(missing.clone()),
                }));
                self.node(
                    expression.range(),
                    Expression::Call(CallExpression {
                        callee: Box::new(callee),
                        optional: false,
                        type_arguments: None,
                        arguments,
                    }),
                )
            }
            Expression::Call(call) => {
                let callee = self.substitute_static_expr(&call.callee, class_name);
                let arguments = call
                    .arguments
                    .iter()
                    .map(|argument| match argument {
                        CallArgument::Expression(value) => CallArgument::Expression(Box::new(
                            self.substitute_static_expr(value, class_name),
                        )),
                        CallArgument::Spread(spread) => CallArgument::Spread(SpreadElement {
                            argument: Box::new(
                                self.substitute_static_expr(&spread.argument, class_name),
                            ),
                        }),
                        CallArgument::Missing(missing) => CallArgument::Missing(missing.clone()),
                    })
                    .collect();
                self.node(
                    expression.range(),
                    Expression::Call(CallExpression {
                        callee: Box::new(callee),
                        optional: call.optional,
                        type_arguments: call.type_arguments.clone(),
                        arguments,
                    }),
                )
            }
            Expression::Member(member) => {
                let object = self.substitute_static_expr(&member.object, class_name);
                let property = match &member.property {
                    MemberProperty::Computed(value) => MemberProperty::Computed(Box::new(
                        self.substitute_static_expr(value, class_name),
                    )),
                    other => other.clone(),
                };
                self.node(
                    expression.range(),
                    Expression::Member(MemberExpression {
                        object: Box::new(object),
                        property,
                        optional: member.optional,
                    }),
                )
            }
            Expression::Binary(value) => {
                let left = self.substitute_static_expr(&value.left, class_name);
                let right = self.substitute_static_expr(&value.right, class_name);
                self.node(
                    expression.range(),
                    Expression::Binary(BinaryExpression {
                        operator: value.operator,
                        left: Box::new(left),
                        right: Box::new(right),
                    }),
                )
            }
            Expression::Logical(value) => {
                let left = self.substitute_static_expr(&value.left, class_name);
                let right = self.substitute_static_expr(&value.right, class_name);
                self.node(
                    expression.range(),
                    Expression::Logical(LogicalExpression {
                        operator: value.operator,
                        left: Box::new(left),
                        right: Box::new(right),
                    }),
                )
            }
            Expression::Conditional(value) => {
                let test = self.substitute_static_expr(&value.test, class_name);
                let consequent = self.substitute_static_expr(&value.consequent, class_name);
                let alternate = self.substitute_static_expr(&value.alternate, class_name);
                self.node(
                    expression.range(),
                    Expression::Conditional(ConditionalExpression {
                        test: Box::new(test),
                        consequent: Box::new(consequent),
                        alternate: Box::new(alternate),
                    }),
                )
            }
            Expression::Assignment(value)
                if matches!(
                    value.left.data(),
                    AssignmentTarget::Member(AssignmentMemberTarget { object, .. })
                        if matches!(object.data(), Expression::Super)
                ) =>
            {
                let AssignmentTarget::Member(member) = value.left.data() else {
                    unreachable!("guarded static super assignment");
                };
                self.static_super_set(
                    &member.property,
                    value.operator,
                    &value.right,
                    class_name,
                    expression.range(),
                )
            }
            Expression::Assignment(value) => {
                let left = match value.left.data() {
                    AssignmentTarget::Member(member) => {
                        let object = self.substitute_static_expr(&member.object, class_name);
                        let property = match &member.property {
                            MemberProperty::Computed(value) => MemberProperty::Computed(Box::new(
                                self.substitute_static_expr(value, class_name),
                            )),
                            other => other.clone(),
                        };
                        self.node(
                            value.left.range(),
                            AssignmentTarget::Member(AssignmentMemberTarget {
                                object: Box::new(object),
                                property,
                            }),
                        )
                    }
                    _ => value.left.clone(),
                };
                let right = self.substitute_static_expr(&value.right, class_name);
                self.node(
                    expression.range(),
                    Expression::Assignment(AssignmentExpression {
                        operator: value.operator,
                        left,
                        right: Box::new(right),
                    }),
                )
            }
            _ => expression.clone(),
        }
    }

    pub(super) fn static_super_set(
        &mut self,
        property: &MemberProperty,
        operator: AssignmentOperator,
        right: &Expr,
        class_name: &IdentifierNode,
        range: TextRange,
    ) -> Expr {
        let key_temp = self.temp_ident();
        let value_temp = self.temp_ident();
        let key = self.static_super_key(property, class_name, range);
        let key_statement = self.make_temp_declaration(key_temp.clone(), key, range);
        let key_reference = self.node(key_temp.range(), Expression::Identifier(key_temp.clone()));
        let temp_property = MemberProperty::Computed(Box::new(key_reference));
        let right = self.substitute_static_expr(right, class_name);
        let value = if operator == AssignmentOperator::Assign {
            right
        } else {
            let old = self.static_super_get(&temp_property, class_name, range);
            let binary_operator = match operator {
                AssignmentOperator::AddAssign => BinaryOperator::Add,
                AssignmentOperator::SubtractAssign => BinaryOperator::Subtract,
                AssignmentOperator::MultiplyAssign => BinaryOperator::Multiply,
                AssignmentOperator::DivideAssign => BinaryOperator::Divide,
                AssignmentOperator::RemainderAssign => BinaryOperator::Remainder,
                AssignmentOperator::ExponentiateAssign => BinaryOperator::Exponentiate,
                AssignmentOperator::LeftShiftAssign => BinaryOperator::LeftShift,
                AssignmentOperator::SignedRightShiftAssign => BinaryOperator::SignedRightShift,
                AssignmentOperator::UnsignedRightShiftAssign => BinaryOperator::UnsignedRightShift,
                AssignmentOperator::BitAndAssign => BinaryOperator::BitAnd,
                AssignmentOperator::BitXorAssign => BinaryOperator::BitXor,
                AssignmentOperator::BitOrAssign => BinaryOperator::BitOr,
                AssignmentOperator::LogicalAndAssign
                | AssignmentOperator::LogicalOrAssign
                | AssignmentOperator::NullishAssign
                | AssignmentOperator::Assign => {
                    return self.static_super_set(
                        property,
                        AssignmentOperator::Assign,
                        &right,
                        class_name,
                        range,
                    );
                }
            };
            self.node(
                range,
                Expression::Binary(BinaryExpression {
                    operator: binary_operator,
                    left: Box::new(old),
                    right: Box::new(right),
                }),
            )
        };
        let value_statement = self.make_temp_declaration(value_temp.clone(), value, range);
        let value_reference = self.node(
            value_temp.range(),
            Expression::Identifier(value_temp.clone()),
        );
        let set = self.static_super_reflect_set(
            temp_property,
            value_reference.clone(),
            class_name,
            range,
        );
        let set_statement = self.node(
            range,
            Statement::Expression(ExpressionStatement {
                expression: Box::new(set),
            }),
        );
        let return_statement = self.node(
            range,
            Statement::Return(ReturnStatement {
                argument: Some(Box::new(value_reference)),
            }),
        );
        let body = self.node(
            range,
            Block {
                statements: vec![
                    key_statement,
                    value_statement,
                    set_statement,
                    return_statement,
                ],
            },
        );
        let arrow = self.node(
            range,
            Expression::Arrow(ArrowFunction {
                is_async: false,
                type_parameters: None,
                parameters: Vec::new(),
                return_type: None,
                body: FunctionBody::Block(body),
            }),
        );
        self.node(
            range,
            Expression::Call(CallExpression {
                callee: Box::new(arrow),
                optional: false,
                type_arguments: None,
                arguments: Vec::new(),
            }),
        )
    }

    pub(super) fn static_super_key(
        &mut self,
        property: &MemberProperty,
        class_name: &IdentifierNode,
        range: TextRange,
    ) -> Expr {
        match property {
            MemberProperty::Named(name) => {
                let (source, _, _) = self.finish_source().expect("synthetic source");
                let token_range = name.data().token().range();
                let start = source
                    .utf16_to_byte(token_range.start())
                    .expect("name start");
                let end = source.utf16_to_byte(token_range.end()).expect("name end");
                let text = source.as_str()[start..end].to_owned();
                let literal = self.string_literal(&text);
                self.node(
                    literal.range(),
                    Expression::Literal(Literal::String(literal)),
                )
            }
            MemberProperty::Private(_) => self.void_zero(range),
            MemberProperty::Computed(value) => self.substitute_static_expr(value, class_name),
        }
    }

    pub(super) fn static_super_reflect_set(
        &mut self,
        property: MemberProperty,
        value: Expr,
        class_name: &IdentifierNode,
        range: TextRange,
    ) -> Expr {
        let object = self.ident("Object");
        let get_proto = self.member_ident(&object, "getPrototypeOf", range);
        let class = self.node(
            class_name.range(),
            Expression::Identifier(class_name.clone()),
        );
        let proto = self.node(
            range,
            Expression::Call(CallExpression {
                callee: Box::new(get_proto),
                optional: false,
                type_arguments: None,
                arguments: vec![CallArgument::Expression(Box::new(class.clone()))],
            }),
        );
        let key = match property {
            MemberProperty::Named(_name) => {
                let literal = self.string_literal("name");
                self.node(
                    literal.range(),
                    Expression::Literal(Literal::String(literal)),
                )
            }
            MemberProperty::Private(_) => self.void_zero(range),
            MemberProperty::Computed(value) => value.as_ref().clone(),
        };
        let reflect = self.ident("Reflect");
        let set = self.member_ident(&reflect, "set", range);
        self.node(
            range,
            Expression::Call(CallExpression {
                callee: Box::new(set),
                optional: false,
                type_arguments: None,
                arguments: vec![
                    CallArgument::Expression(Box::new(proto)),
                    CallArgument::Expression(Box::new(key)),
                    CallArgument::Expression(Box::new(value)),
                    CallArgument::Expression(Box::new(class)),
                ],
            }),
        )
    }
    pub(super) fn static_super_get(
        &mut self,
        property: &MemberProperty,
        class_name: &IdentifierNode,
        range: TextRange,
    ) -> Expr {
        let object = self.ident("Object");
        let get_proto = self.member_ident(&object, "getPrototypeOf", range);
        let class = self.node(
            class_name.range(),
            Expression::Identifier(class_name.clone()),
        );
        let proto = self.node(
            range,
            Expression::Call(CallExpression {
                callee: Box::new(get_proto),
                optional: false,
                type_arguments: None,
                arguments: vec![CallArgument::Expression(Box::new(class.clone()))],
            }),
        );
        let key = match property {
            MemberProperty::Named(name) => {
                let (source, _, _) = self.finish_source().expect("synthetic source");
                let token_range = name.data().token().range();
                let start = source
                    .utf16_to_byte(token_range.start())
                    .expect("name start");
                let end = source.utf16_to_byte(token_range.end()).expect("name end");
                let text = source.as_str()[start..end].to_owned();
                let literal = self.string_literal(&text);
                self.node(
                    literal.range(),
                    Expression::Literal(Literal::String(literal)),
                )
            }
            MemberProperty::Private(_) => self.void_zero(range),
            MemberProperty::Computed(value) => self.substitute_static_expr(value, class_name),
        };
        let reflect = self.ident("Reflect");
        let get = self.member_ident(&reflect, "get", range);
        self.node(
            range,
            Expression::Call(CallExpression {
                callee: Box::new(get),
                optional: false,
                type_arguments: None,
                arguments: vec![
                    CallArgument::Expression(Box::new(proto)),
                    CallArgument::Expression(Box::new(key)),
                    CallArgument::Expression(Box::new(class)),
                ],
            }),
        )
    }
    pub(super) fn static_block_statement(&mut self, block: BlockNode, range: TextRange) -> Stmt {
        let callee = if Self::needs(LanguageFeature::ArrowFunctions, self.options) {
            let function = FunctionLike {
                decorators: Vec::new(),
                name: None,
                is_async: false,
                is_generator: false,
                type_parameters: None,
                parameters: Vec::new(),
                return_type: None,
                body: Some(FunctionBody::Block(block)),
            };
            let function =
                self.syn_node(range, Expression::Function(FunctionExpression { function }));
            self.syn_node(range, Expression::Parenthesized(Box::new(function)))
        } else {
            self.syn_node(
                range,
                Expression::Arrow(ArrowFunction {
                    is_async: false,
                    type_parameters: None,
                    parameters: Vec::new(),
                    return_type: None,
                    body: FunctionBody::Block(block),
                }),
            )
        };
        let call = self.syn_node(
            range,
            Expression::Call(CallExpression {
                callee: Box::new(callee),
                optional: false,
                type_arguments: None,
                arguments: Vec::new(),
            }),
        );
        self.syn_node(
            range,
            Statement::Expression(ExpressionStatement {
                expression: Box::new(call),
            }),
        )
    }

    pub(super) fn restore_default_class_name(
        &mut self,
        class_name: &IdentifierNode,
        range: TextRange,
    ) -> Stmt {
        self.restore_class_name(class_name, "default", range)
    }

    pub(super) fn restore_class_name(
        &mut self,
        class_name: &IdentifierNode,
        value: &str,
        range: TextRange,
    ) -> Stmt {
        let object = self.ident("Object");
        let callee = self.member_ident(&object, "defineProperty", range);
        let receiver = self.syn_node(
            class_name.range(),
            Expression::Identifier(class_name.clone()),
        );
        let key_literal = self.string_literal("name");
        let key = self.syn_node(
            key_literal.range(),
            Expression::Literal(Literal::String(key_literal)),
        );
        let value_literal = self.string_literal(value);
        let value = self.syn_node(
            value_literal.range(),
            Expression::Literal(Literal::String(value_literal)),
        );
        let configurable = self.boolean_expr(true);
        let descriptor = self.object_literal(
            vec![("value", value), ("configurable", configurable)],
            range,
        );
        let call = self.syn_node(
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
        );
        self.syn_node(
            range,
            Statement::Expression(ExpressionStatement {
                expression: Box::new(call),
            }),
        )
    }
}
