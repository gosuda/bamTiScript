use super::*;

impl<'a> Rewriter<'a> {
    /// Whether this rename carries an async body's `arguments` to its hoisted
    /// copy: a nested non-arrow function binds its own `arguments`, so the
    /// walk stops at its boundary and keeps descending into arrows.
    pub(super) fn rename_stops_at_functions(original: &str, class: Option<SymbolId>) -> bool {
        class.is_none() && original == "arguments"
    }

    pub(super) fn rename_class_self_in_name(
        &mut self,
        name: PropertyName,
        _original: &str,
        _class: Option<SymbolId>,
        _temp: &IdentifierNode,
    ) -> PropertyName {
        name
    }

    pub(super) fn rename_class_self_in_members(
        &mut self,
        members: Vec<ClassMemberNode>,
        original: &str,
        class: Option<SymbolId>,
        temp: &IdentifierNode,
    ) -> Vec<ClassMemberNode> {
        members
            .into_iter()
            .map(|member| {
                let (id, range) = (member.id(), member.range());
                let data = match member.into_data() {
                    ClassMember::Constructor(mut constructor) => {
                        constructor.parameters = self.rename_class_self_in_parameters(
                            constructor.parameters,
                            original,
                            class,
                            temp,
                        );
                        constructor.decorators = self.rename_class_self_in_decorators(
                            constructor.decorators,
                            original,
                            class,
                            temp,
                        );
                        constructor.body = self.rename_class_self_in_block(
                            constructor.body,
                            original,
                            class,
                            temp,
                        );
                        ClassMember::Constructor(constructor)
                    }
                    ClassMember::Method(mut method) => {
                        method.name =
                            self.rename_class_self_in_name(method.name, original, class, temp);
                        method.function = self.rename_class_self_in_function(
                            method.function,
                            original,
                            class,
                            temp,
                        );
                        ClassMember::Method(method)
                    }
                    ClassMember::Property(mut property) => {
                        property.name =
                            self.rename_class_self_in_name(property.name, original, class, temp);
                        property.initializer = property.initializer.map(|init| {
                            Box::new(
                                self.rename_class_self_in_expression(*init, original, class, temp),
                            )
                        });
                        ClassMember::Property(property)
                    }
                    ClassMember::AutoAccessor(mut accessor) => {
                        accessor.name =
                            self.rename_class_self_in_name(accessor.name, original, class, temp);
                        accessor.initializer = accessor.initializer.map(|init| {
                            Box::new(
                                self.rename_class_self_in_expression(*init, original, class, temp),
                            )
                        });
                        ClassMember::AutoAccessor(accessor)
                    }
                    ClassMember::StaticBlock(block) => ClassMember::StaticBlock(
                        self.rename_class_self_in_block(block, original, class, temp),
                    ),
                    other => other,
                };
                Node::new(id, range, data)
            })
            .collect()
    }

    pub(super) fn rename_class_self_in_decorators(
        &mut self,
        decorators: Vec<DecoratorNode>,
        original: &str,
        class: Option<SymbolId>,
        temp: &IdentifierNode,
    ) -> Vec<DecoratorNode> {
        decorators
            .into_iter()
            .map(|decorator| {
                let (id, range) = (decorator.id(), decorator.range());
                let mut decorator = decorator.into_data();
                decorator.expression = Box::new(self.rename_class_self_in_expression(
                    *decorator.expression,
                    original,
                    class,
                    temp,
                ));
                Node::new(id, range, decorator)
            })
            .collect()
    }

    pub(super) fn rename_class_self_in_function(
        &mut self,
        mut function: FunctionLike,
        original: &str,
        class: Option<SymbolId>,
        temp: &IdentifierNode,
    ) -> FunctionLike {
        if Self::rename_stops_at_functions(original, class) {
            return function;
        }
        function.decorators =
            self.rename_class_self_in_decorators(function.decorators, original, class, temp);
        function.parameters =
            self.rename_class_self_in_parameters(function.parameters, original, class, temp);
        function.body = function.body.map(|body| match body {
            FunctionBody::Block(block) => {
                FunctionBody::Block(self.rename_class_self_in_block(block, original, class, temp))
            }
            FunctionBody::Expression(expression) => FunctionBody::Expression(Box::new(
                self.rename_class_self_in_expression(*expression, original, class, temp),
            )),
            FunctionBody::Missing(missing) => FunctionBody::Missing(missing),
        });
        function
    }

    pub(super) fn rename_class_self_in_parameters(
        &mut self,
        parameters: Vec<ParameterNode>,
        original: &str,
        class: Option<SymbolId>,
        temp: &IdentifierNode,
    ) -> Vec<ParameterNode> {
        parameters
            .into_iter()
            .map(|parameter| {
                let (id, range) = (parameter.id(), parameter.range());
                let mut parameter = parameter.into_data();
                parameter.decorators = self.rename_class_self_in_decorators(
                    parameter.decorators,
                    original,
                    class,
                    temp,
                );
                parameter.binding =
                    self.rename_class_self_in_pattern(parameter.binding, original, class, temp);
                parameter.initializer = parameter.initializer.map(|init| {
                    Box::new(self.rename_class_self_in_expression(*init, original, class, temp))
                });
                Node::new(id, range, parameter)
            })
            .collect()
    }

    pub(super) fn rename_class_self_in_pattern(
        &mut self,
        pattern: Pattern,
        original: &str,
        class: Option<SymbolId>,
        temp: &IdentifierNode,
    ) -> Pattern {
        let (id, range) = (pattern.id(), pattern.range());
        let data = match pattern.into_data() {
            BindingPattern::Object(object) => BindingPattern::Object(ObjectBindingPattern {
                properties: object
                    .properties
                    .into_iter()
                    .map(|mut property| {
                        property.name =
                            self.rename_class_self_in_name(property.name, original, class, temp);
                        property.binding = self.rename_class_self_in_pattern(
                            property.binding,
                            original,
                            class,
                            temp,
                        );
                        property.initializer = property.initializer.map(|init| {
                            Box::new(
                                self.rename_class_self_in_expression(*init, original, class, temp),
                            )
                        });
                        property
                    })
                    .collect(),
            }),
            BindingPattern::Array(array) => BindingPattern::Array(ArrayBindingPattern {
                elements: array
                    .elements
                    .into_iter()
                    .map(|element| match element {
                        ArrayBindingElement::Binding(binding) => ArrayBindingElement::Binding(
                            self.rename_class_self_in_pattern(binding, original, class, temp),
                        ),
                        other => other,
                    })
                    .collect(),
            }),
            BindingPattern::Rest(rest) => BindingPattern::Rest(RestBindingPattern {
                argument: Box::new(self.rename_class_self_in_pattern(
                    *rest.argument,
                    original,
                    class,
                    temp,
                )),
            }),
            BindingPattern::Assignment(assignment) => {
                BindingPattern::Assignment(AssignmentBindingPattern {
                    left: Box::new(self.rename_class_self_in_pattern(
                        *assignment.left,
                        original,
                        class,
                        temp,
                    )),
                    right: Box::new(self.rename_class_self_in_expression(
                        *assignment.right,
                        original,
                        class,
                        temp,
                    )),
                })
            }
            other => other,
        };
        Node::new(id, range, data)
    }

    pub(super) fn rename_class_self_in_block(
        &mut self,
        block: BlockNode,
        original: &str,
        class: Option<SymbolId>,
        temp: &IdentifierNode,
    ) -> BlockNode {
        let (id, range) = (block.id(), block.range());
        let statements = self.rename_class_self_in_statements(
            block.into_data().statements,
            original,
            class,
            temp,
        );
        Node::new(id, range, Block { statements })
    }

    pub(super) fn rename_class_self_in_statements(
        &mut self,
        statements: Vec<Stmt>,
        original: &str,
        class: Option<SymbolId>,
        temp: &IdentifierNode,
    ) -> Vec<Stmt> {
        statements
            .into_iter()
            .map(|statement| {
                let (id, range) = (statement.id(), statement.range());
                let data = match statement.into_data() {
                    Statement::Expression(value) => Statement::Expression(ExpressionStatement {
                        expression: Box::new(self.rename_class_self_in_expression(
                            *value.expression,
                            original,
                            class,
                            temp,
                        )),
                    }),
                    Statement::Variable(declaration) => Statement::Variable(VariableDeclaration {
                        declarations: declaration
                            .declarations
                            .into_iter()
                            .map(|declarator| {
                                let (id, range) = (declarator.id(), declarator.range());
                                let mut declarator = declarator.into_data();
                                declarator.binding = self.rename_class_self_in_pattern(
                                    declarator.binding,
                                    original,
                                    class,
                                    temp,
                                );
                                declarator.initializer = declarator.initializer.map(|init| {
                                    Box::new(self.rename_class_self_in_expression(
                                        *init, original, class, temp,
                                    ))
                                });
                                Node::new(id, range, declarator)
                            })
                            .collect(),
                        ..declaration
                    }),
                    Statement::Function(declaration) => Statement::Function(FunctionDeclaration {
                        function: self.rename_class_self_in_function(
                            declaration.function,
                            original,
                            class,
                            temp,
                        ),
                    }),
                    Statement::Class(mut declaration) => {
                        if !Self::rename_stops_at_functions(original, class) {
                            declaration.members = self.rename_class_self_in_members(
                                declaration.members,
                                original,
                                class,
                                temp,
                            );
                            declaration.extends = declaration.extends.map(|mut heritage| {
                                heritage.expression =
                                    Box::new(self.rename_class_self_in_expression(
                                        *heritage.expression,
                                        original,
                                        class,
                                        temp,
                                    ));
                                heritage
                            });
                        }
                        Statement::Class(declaration)
                    }
                    Statement::Block(block) => Statement::Block(
                        self.rename_class_self_in_block(block, original, class, temp),
                    ),
                    Statement::If(value) => {
                        Statement::If(IfStatement {
                            test: Box::new(self.rename_class_self_in_expression(
                                *value.test,
                                original,
                                class,
                                temp,
                            )),
                            consequent: Box::new(self.rename_class_self_in_statement(
                                *value.consequent,
                                original,
                                class,
                                temp,
                            )),
                            alternate: value.alternate.map(|alternate| {
                                Box::new(self.rename_class_self_in_statement(
                                    *alternate, original, class, temp,
                                ))
                            }),
                        })
                    }
                    Statement::Switch(value) => Statement::Switch(SwitchStatement {
                        discriminant: Box::new(self.rename_class_self_in_expression(
                            *value.discriminant,
                            original,
                            class,
                            temp,
                        )),
                        cases: value
                            .cases
                            .into_iter()
                            .map(|case| {
                                let (id, range) = (case.id(), case.range());
                                let mut case = case.into_data();
                                case.test = case.test.map(|test| {
                                    Box::new(self.rename_class_self_in_expression(
                                        *test, original, class, temp,
                                    ))
                                });
                                case.consequent = self.rename_class_self_in_statements(
                                    case.consequent,
                                    original,
                                    class,
                                    temp,
                                );
                                Node::new(id, range, case)
                            })
                            .collect(),
                    }),
                    Statement::For(value) => Statement::For(ForStatement {
                        initializer: value.initializer.map(|initializer| match initializer {
                            ForInitializer::Variable(declaration) => {
                                ForInitializer::Variable(VariableDeclaration {
                                    declarations: declaration
                                        .declarations
                                        .into_iter()
                                        .map(|declarator| {
                                            let (id, range) = (declarator.id(), declarator.range());
                                            let mut declarator = declarator.into_data();
                                            declarator.binding = self.rename_class_self_in_pattern(
                                                declarator.binding,
                                                original,
                                                class,
                                                temp,
                                            );
                                            declarator.initializer =
                                                declarator.initializer.map(|init| {
                                                    Box::new(self.rename_class_self_in_expression(
                                                        *init, original, class, temp,
                                                    ))
                                                });
                                            Node::new(id, range, declarator)
                                        })
                                        .collect(),
                                    ..declaration
                                })
                            }
                            ForInitializer::Expression(expression) => ForInitializer::Expression(
                                Box::new(self.rename_class_self_in_expression(
                                    *expression,
                                    original,
                                    class,
                                    temp,
                                )),
                            ),
                        }),
                        test: value.test.map(|test| {
                            Box::new(
                                self.rename_class_self_in_expression(*test, original, class, temp),
                            )
                        }),
                        update: value.update.map(|update| {
                            Box::new(
                                self.rename_class_self_in_expression(
                                    *update, original, class, temp,
                                ),
                            )
                        }),
                        body: Box::new(self.rename_class_self_in_statement(
                            *value.body,
                            original,
                            class,
                            temp,
                        )),
                    }),
                    Statement::ForIn(value) => Statement::ForIn(ForInStatement {
                        binding: self.rename_class_self_in_for_binding(
                            value.binding,
                            original,
                            class,
                            temp,
                        ),
                        object: Box::new(self.rename_class_self_in_expression(
                            *value.object,
                            original,
                            class,
                            temp,
                        )),
                        body: Box::new(self.rename_class_self_in_statement(
                            *value.body,
                            original,
                            class,
                            temp,
                        )),
                    }),
                    Statement::ForOf(value) => Statement::ForOf(ForOfStatement {
                        mode: value.mode,
                        binding: self.rename_class_self_in_for_binding(
                            value.binding,
                            original,
                            class,
                            temp,
                        ),
                        iterable: Box::new(self.rename_class_self_in_expression(
                            *value.iterable,
                            original,
                            class,
                            temp,
                        )),
                        body: Box::new(self.rename_class_self_in_statement(
                            *value.body,
                            original,
                            class,
                            temp,
                        )),
                    }),
                    Statement::While(value) => Statement::While(WhileStatement {
                        test: Box::new(self.rename_class_self_in_expression(
                            *value.test,
                            original,
                            class,
                            temp,
                        )),
                        body: Box::new(self.rename_class_self_in_statement(
                            *value.body,
                            original,
                            class,
                            temp,
                        )),
                    }),
                    Statement::DoWhile(value) => Statement::DoWhile(DoWhileStatement {
                        body: Box::new(self.rename_class_self_in_statement(
                            *value.body,
                            original,
                            class,
                            temp,
                        )),
                        test: Box::new(self.rename_class_self_in_expression(
                            *value.test,
                            original,
                            class,
                            temp,
                        )),
                    }),
                    Statement::Try(value) => Statement::Try(TryStatement {
                        block: self.rename_class_self_in_block(value.block, original, class, temp),
                        handler: value.handler.map(|handler| {
                            let (id, range) = (handler.id(), handler.range());
                            let mut handler = handler.into_data();
                            handler.binding = handler.binding.map(|binding| {
                                self.rename_class_self_in_pattern(binding, original, class, temp)
                            });
                            handler.body = self.rename_class_self_in_block(
                                handler.body,
                                original,
                                class,
                                temp,
                            );
                            Node::new(id, range, handler)
                        }),
                        finalizer: value.finalizer.map(|finalizer| {
                            self.rename_class_self_in_block(finalizer, original, class, temp)
                        }),
                    }),
                    Statement::With(value) => Statement::With(WithStatement {
                        object: Box::new(self.rename_class_self_in_expression(
                            *value.object,
                            original,
                            class,
                            temp,
                        )),
                        body: Box::new(self.rename_class_self_in_statement(
                            *value.body,
                            original,
                            class,
                            temp,
                        )),
                    }),
                    Statement::Labeled(value) => Statement::Labeled(LabeledStatement {
                        label: value.label,
                        body: Box::new(self.rename_class_self_in_statement(
                            *value.body,
                            original,
                            class,
                            temp,
                        )),
                    }),
                    Statement::Return(value) => {
                        Statement::Return(ReturnStatement {
                            argument: value.argument.map(|argument| {
                                Box::new(self.rename_class_self_in_expression(
                                    *argument, original, class, temp,
                                ))
                            }),
                        })
                    }
                    Statement::Throw(value) => Statement::Throw(ThrowStatement {
                        argument: Box::new(self.rename_class_self_in_expression(
                            *value.argument,
                            original,
                            class,
                            temp,
                        )),
                    }),
                    Statement::Namespace(mut declaration) => {
                        declaration.body = self.rename_class_self_in_block(
                            declaration.body,
                            original,
                            class,
                            temp,
                        );
                        Statement::Namespace(declaration)
                    }
                    Statement::Enum(mut declaration) => {
                        declaration.members = declaration
                            .members
                            .into_iter()
                            .map(|member| {
                                let (id, range) = (member.id(), member.range());
                                let mut member = member.into_data();
                                member.initializer = member.initializer.map(|init| {
                                    Box::new(self.rename_class_self_in_expression(
                                        *init, original, class, temp,
                                    ))
                                });
                                Node::new(id, range, member)
                            })
                            .collect();
                        Statement::Enum(declaration)
                    }
                    Statement::Declare(inner) => Statement::Declare(Box::new(
                        self.rename_class_self_in_statement(*inner, original, class, temp),
                    )),
                    other => other,
                };
                Node::new(id, range, data)
            })
            .collect()
    }

    pub(super) fn rename_class_self_in_statement(
        &mut self,
        statement: Stmt,
        original: &str,
        class: Option<SymbolId>,
        temp: &IdentifierNode,
    ) -> Stmt {
        let mut renamed =
            self.rename_class_self_in_statements(vec![statement], original, class, temp);
        match renamed.pop() {
            Some(statement) => statement,
            None => unreachable!("renaming preserves statement count"),
        }
    }

    pub(super) fn rename_class_self_in_for_binding(
        &mut self,
        binding: ForBinding,
        original: &str,
        class: Option<SymbolId>,
        temp: &IdentifierNode,
    ) -> ForBinding {
        match binding {
            ForBinding::Variable(declaration) => ForBinding::Variable(VariableDeclaration {
                declarations: declaration
                    .declarations
                    .into_iter()
                    .map(|declarator| {
                        let (id, range) = (declarator.id(), declarator.range());
                        let mut declarator = declarator.into_data();
                        declarator.binding = self.rename_class_self_in_pattern(
                            declarator.binding,
                            original,
                            class,
                            temp,
                        );
                        declarator.initializer = declarator.initializer.map(|init| {
                            Box::new(
                                self.rename_class_self_in_expression(*init, original, class, temp),
                            )
                        });
                        Node::new(id, range, declarator)
                    })
                    .collect(),
                ..declaration
            }),
            ForBinding::Target(target) => {
                ForBinding::Target(self.rename_class_self_in_target(target, original, class, temp))
            }
        }
    }

    pub(super) fn rename_class_self_in_target(
        &mut self,
        target: AssignmentTargetNode,
        original: &str,
        class: Option<SymbolId>,
        temp: &IdentifierNode,
    ) -> AssignmentTargetNode {
        let (id, range) = (target.id(), target.range());
        let data = match target.into_data() {
            AssignmentTarget::Identifier(name) => {
                if self.is_class_self_reference(id, &name, original, class) {
                    AssignmentTarget::Identifier(temp.clone())
                } else {
                    AssignmentTarget::Identifier(name)
                }
            }
            AssignmentTarget::Member(member) => AssignmentTarget::Member(AssignmentMemberTarget {
                object: Box::new(self.rename_class_self_in_expression(
                    *member.object,
                    original,
                    class,
                    temp,
                )),
                property: match member.property {
                    MemberProperty::Computed(key) => MemberProperty::Computed(Box::new(
                        self.rename_class_self_in_expression(*key, original, class, temp),
                    )),
                    other => other,
                },
            }),
            AssignmentTarget::Invalid(expression) => AssignmentTarget::Invalid(Box::new(
                self.rename_class_self_in_expression(*expression, original, class, temp),
            )),
            other => other,
        };
        Node::new(id, range, data)
    }

    pub(super) fn rename_class_self_in_expression(
        &mut self,
        expression: Expr,
        original: &str,
        class: Option<SymbolId>,
        temp: &IdentifierNode,
    ) -> Expr {
        let (id, range) = (expression.id(), expression.range());
        let data = match expression.into_data() {
            Expression::Identifier(name) => {
                if self.is_class_self_reference(id, &name, original, class) {
                    Expression::Identifier(temp.clone())
                } else {
                    Expression::Identifier(name)
                }
            }
            Expression::Template(template) => {
                Expression::Template(TemplateLiteral {
                    expressions: template
                        .expressions
                        .into_iter()
                        .map(|element| {
                            self.rename_class_self_in_expression(element, original, class, temp)
                        })
                        .collect(),
                    ..template
                })
            }
            Expression::TaggedTemplate(tagged) => {
                Expression::TaggedTemplate(TaggedTemplateExpression {
                    tag: Box::new(self.rename_class_self_in_expression(
                        *tagged.tag,
                        original,
                        class,
                        temp,
                    )),
                    template: TemplateLiteral {
                        expressions: tagged
                            .template
                            .expressions
                            .into_iter()
                            .map(|element| {
                                self.rename_class_self_in_expression(element, original, class, temp)
                            })
                            .collect(),
                        ..tagged.template
                    },
                })
            }
            Expression::Array(array) => Expression::Array(ArrayLiteral {
                elements: array
                    .elements
                    .into_iter()
                    .map(|element| match element {
                        ArrayElement::Expression(element) => ArrayElement::Expression(Box::new(
                            self.rename_class_self_in_expression(
                                *element, original, class, temp,
                            ),
                        )),
                        ArrayElement::Spread(spread) => ArrayElement::Spread(SpreadElement {
                            argument: Box::new(self.rename_class_self_in_expression(
                                *spread.argument,
                                original,
                                class,
                                temp,
                            )),
                        }),
                        other => other,
                    })
                    .collect(),
            }),
            Expression::Object(object) => Expression::Object(ObjectLiteral {
                members: object
                    .members
                    .into_iter()
                    .map(|member| {
                        let (id, range) = (member.id(), member.range());
                        let data = match member.into_data() {
                            ObjectMember::Property(mut property) => {
                                if property.shorthand
                                    && matches!(property.value.data(), Expression::Identifier(name) if self.is_class_self_reference(property.value.id(), name, original, class))
                                {
                                    property.shorthand = false;
                                }
                                property.name = self.rename_class_self_in_name(
                                    property.name,
                                    original,
                                    class,
                                    temp,
                                );
                                property.value = Box::new(
                                    self.rename_class_self_in_expression(
                                        *property.value,
                                        original,
                                        class,
                                        temp,
                                    ),
                                );
                                ObjectMember::Property(property)
                            }
                            ObjectMember::Method(method) => {
                                ObjectMember::Method(ObjectMethod {
                                    name: self.rename_class_self_in_name(
                                        method.name,
                                        original,
                                        class,
                                        temp,
                                    ),
                                    function: self.rename_class_self_in_function(
                                        method.function,
                                        original,
                                        class,
                                        temp,
                                    ),
                                    ..method
                                })
                            }
                            ObjectMember::Spread(spread) => {
                                ObjectMember::Spread(SpreadElement {
                                    argument: Box::new(
                                        self.rename_class_self_in_expression(
                                            *spread.argument,
                                            original,
                                            class,
                                            temp,
                                        ),
                                    ),
                                })
                            }
                            other => other,
                        };
                        Node::new(id, range, data)
                    })
                    .collect(),
            }),
            Expression::Function(function) => Expression::Function(FunctionExpression {
                function: self.rename_class_self_in_function(
                    function.function,
                    original,
                    class,
                    temp,
                ),
            }),
            Expression::Class(nested) => {
                if Self::rename_stops_at_functions(original, class) {
                    Expression::Class(nested)
                } else {
                    Expression::Class(ClassExpression {
                        class: self.rename_class_self_in_nested_class(
                            nested.class,
                            original,
                            class,
                            temp,
                        ),
                    })
                }
            }
            Expression::Arrow(arrow) => Expression::Arrow(ArrowFunction {
                parameters: self.rename_class_self_in_parameters(
                    arrow.parameters,
                    original,
                    class,
                    temp,
                ),
                body: match arrow.body {
                    FunctionBody::Block(block) => FunctionBody::Block(
                        self.rename_class_self_in_block(block, original, class, temp),
                    ),
                    FunctionBody::Expression(expression) => FunctionBody::Expression(Box::new(
                        self.rename_class_self_in_expression(*expression, original, class, temp),
                    )),
                    FunctionBody::Missing(missing) => FunctionBody::Missing(missing),
                },
                ..arrow
            }),
            Expression::Call(call) => Expression::Call(CallExpression {
                callee: Box::new(self.rename_class_self_in_expression(
                    *call.callee,
                    original,
                    class,
                    temp,
                )),
                arguments: call
                    .arguments
                    .into_iter()
                    .map(|argument| match argument {
                        CallArgument::Expression(value) => CallArgument::Expression(Box::new(
                            self.rename_class_self_in_expression(*value, original, class, temp),
                        )),
                        CallArgument::Spread(spread) => CallArgument::Spread(SpreadElement {
                            argument: Box::new(self.rename_class_self_in_expression(
                                *spread.argument,
                                original,
                                class,
                                temp,
                            )),
                        }),
                        other => other,
                    })
                    .collect(),
                ..call
            }),
            Expression::Member(member) => Expression::Member(MemberExpression {
                object: Box::new(self.rename_class_self_in_expression(
                    *member.object,
                    original,
                    class,
                    temp,
                )),
                property: match member.property {
                    MemberProperty::Computed(key) => MemberProperty::Computed(Box::new(
                        self.rename_class_self_in_expression(*key, original, class, temp),
                    )),
                    other => other,
                },
                ..member
            }),
            Expression::New(call) => Expression::New(NewExpression {
                callee: Box::new(self.rename_class_self_in_expression(
                    *call.callee,
                    original,
                    class,
                    temp,
                )),
                arguments: call
                    .arguments
                    .into_iter()
                    .map(|argument| match argument {
                        CallArgument::Expression(value) => CallArgument::Expression(Box::new(
                            self.rename_class_self_in_expression(*value, original, class, temp),
                        )),
                        CallArgument::Spread(spread) => CallArgument::Spread(SpreadElement {
                            argument: Box::new(self.rename_class_self_in_expression(
                                *spread.argument,
                                original,
                                class,
                                temp,
                            )),
                        }),
                        other => other,
                    })
                    .collect(),
                ..call
            }),
            Expression::Await(awaited) => Expression::Await(AwaitExpression {
                argument: Box::new(self.rename_class_self_in_expression(
                    *awaited.argument,
                    original,
                    class,
                    temp,
                )),
            }),
            Expression::Yield(yielded) => Expression::Yield(YieldExpression {
                argument: yielded.argument.map(|argument| {
                    Box::new(
                        self.rename_class_self_in_expression(*argument, original, class, temp),
                    )
                }),
                ..yielded
            }),
            Expression::Unary(unary) => Expression::Unary(UnaryExpression {
                argument: Box::new(self.rename_class_self_in_expression(
                    *unary.argument,
                    original,
                    class,
                    temp,
                )),
                ..unary
            }),
            Expression::Update(update) => Expression::Update(UpdateExpression {
                argument: Box::new(
                    self.rename_class_self_in_target(*update.argument, original, class, temp),
                ),
                ..update
            }),
            Expression::Binary(binary) => Expression::Binary(BinaryExpression {
                left: Box::new(self.rename_class_self_in_expression(
                    *binary.left,
                    original,
                    class,
                    temp,
                )),
                right: Box::new(self.rename_class_self_in_expression(
                    *binary.right,
                    original,
                    class,
                    temp,
                )),
                ..binary
            }),
            Expression::Logical(logical) => Expression::Logical(LogicalExpression {
                left: Box::new(self.rename_class_self_in_expression(
                    *logical.left,
                    original,
                    class,
                    temp,
                )),
                right: Box::new(self.rename_class_self_in_expression(
                    *logical.right,
                    original,
                    class,
                    temp,
                )),
                ..logical
            }),
            Expression::Conditional(conditional) => {
                Expression::Conditional(ConditionalExpression {
                    test: Box::new(self.rename_class_self_in_expression(
                        *conditional.test,
                        original,
                        class,
                        temp,
                    )),
                    consequent: Box::new(self.rename_class_self_in_expression(
                        *conditional.consequent,
                        original,
                        class,
                        temp,
                    )),
                    alternate: Box::new(self.rename_class_self_in_expression(
                        *conditional.alternate,
                        original,
                        class,
                        temp,
                    )),
                })
            }
            Expression::Assignment(assignment) => Expression::Assignment(AssignmentExpression {
                left: self.rename_class_self_in_target(assignment.left, original, class, temp),
                right: Box::new(self.rename_class_self_in_expression(
                    *assignment.right,
                    original,
                    class,
                    temp,
                )),
                ..assignment
            }),
            Expression::Sequence(sequence) => Expression::Sequence(SequenceExpression {
                expressions: sequence
                    .expressions
                    .into_iter()
                    .map(|element| {
                        self.rename_class_self_in_expression(element, original, class, temp)
                    })
                    .collect(),
            }),
            Expression::Parenthesized(inner) => Expression::Parenthesized(Box::new(
                self.rename_class_self_in_expression(*inner, original, class, temp),
            )),
            Expression::As(cast) => Expression::As(AsExpression {
                expression: Box::new(self.rename_class_self_in_expression(
                    *cast.expression,
                    original,
                    class,
                    temp,
                )),
                ..cast
            }),
            Expression::Satisfies(satisfies) => Expression::Satisfies(SatisfiesExpression {
                expression: Box::new(self.rename_class_self_in_expression(
                    *satisfies.expression,
                    original,
                    class,
                    temp,
                )),
                ..satisfies
            }),
            Expression::TypeAssertion(assertion) => {
                Expression::TypeAssertion(TypeAssertionExpression {
                    expression: Box::new(self.rename_class_self_in_expression(
                        *assertion.expression,
                        original,
                        class,
                        temp,
                    )),
                    ..assertion
                })
            }
            Expression::NonNull(assertion) => Expression::NonNull(NonNullExpression {
                expression: Box::new(self.rename_class_self_in_expression(
                    *assertion.expression,
                    original,
                    class,
                    temp,
                )),
            }),
            Expression::Import(import) => Expression::Import(ImportExpression {
                source: Box::new(self.rename_class_self_in_expression(
                    *import.source,
                    original,
                    class,
                    temp,
                )),
                options: import.options.map(|options| {
                    Box::new(
                        self.rename_class_self_in_expression(*options, original, class, temp),
                    )
                }),
            }),
            other => other,
        };
        Node::new(id, range, data)
    }
}
