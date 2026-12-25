use super::*;

impl<'a> Rewriter<'a> {
    pub(super) fn rewrite_single_statement(&mut self, statement: &Stmt) -> Stmt {
        let statements = self.rewrite_statement(statement);
        if statements.len() == 1 {
            return statements
                .into_iter()
                .next()
                .expect("one rewritten statement");
        }
        let block = self.node(statement.range(), Block { statements });
        self.node(statement.range(), Statement::Block(block))
    }

    pub(super) fn rewrite_block(&mut self, block: &BlockNode) -> BlockNode {
        let statements = self.rewrite_statements(&block.data().statements);
        self.node(block.range(), Block { statements })
    }

    /// tsc's default ES5 for-of lowering: `for (var _i = 0, src = IT;
    /// _i < src.length; _i++) { BINDING = src[_i]; BODY }`. The binding
    /// statement enters the body as a rewritten declaration so pattern
    /// bindings and defaults compose with the destructuring lowering.
    pub(super) fn lower_sync_for_of(
        &mut self,
        statement: &Stmt,
        for_of: &ForOfStatement,
    ) -> Vec<Stmt> {
        let range = statement.range();
        let iterable = self.rewrite_expr(&for_of.iterable);
        let counter = self.loop_index_ident();
        let source = match iterable.data() {
            Expression::Identifier(identifier) => match self.identifier_name(identifier) {
                Some(base) => self.source_name_ident(&base),
                None => self.temp_ident(),
            },
            _ => self.temp_ident(),
        };
        let zero = self.number_expr("0");
        let counter_decl = self.make_declarator(counter.clone(), Some(zero), range);
        let counter_expr = self.node(counter.range(), Expression::Identifier(counter.clone()));
        let length = self.member_ident(&source, "length", range);
        let test = self.node(
            range,
            Expression::Binary(BinaryExpression {
                operator: BinaryOperator::LessThan,
                left: Box::new(counter_expr.clone()),
                right: Box::new(length),
            }),
        );
        let counter_target = Box::new(self.node(
            counter.range(),
            AssignmentTarget::Identifier(counter.clone()),
        ));
        let update = self.node(
            counter.range(),
            Expression::Update(UpdateExpression {
                operator: UpdateOperator::Increment,
                argument: counter_target,
                prefix: false,
            }),
        );
        // The body's binding declaration: source[counter].
        let element = self.member_computed(&source, &counter_expr, range);
        let binding_statement = match &for_of.binding {
            ForBinding::Variable(declaration) => {
                let mut declaration = declaration.clone();
                declaration.kind = VariableKind::Var;
                if declaration.declarations.len() == 1 {
                    let declarator = &declaration.declarations[0];
                    let lowered = self.node(
                        declarator.range(),
                        VariableDeclarator {
                            initializer: Some(Box::new(element)),
                            ..declarator.data().clone()
                        },
                    );
                    declaration.declarations = vec![lowered];
                    self.node(range, Statement::Variable(declaration))
                } else {
                    let body = self.rewrite_single_statement(&for_of.body);
                    return vec![self.node(
                        range,
                        Statement::ForOf(ForOfStatement {
                            mode: for_of.mode,
                            binding: ForBinding::Variable(declaration),
                            iterable: Box::new(iterable),
                            body: Box::new(body),
                        }),
                    )];
                }
            }
            // `target = source[counter];` - destructuring targets lower
            // through the statement rewriter like any assignment.
            ForBinding::Target(target) => {
                let left = match target.data() {
                    AssignmentTarget::Member(member) => {
                        self.rewrite_member_target(member, target.range())
                    }
                    _ => target.clone(),
                };
                let assignment = self.node(
                    range,
                    Expression::Assignment(AssignmentExpression {
                        operator: AssignmentOperator::Assign,
                        left,
                        right: Box::new(element),
                    }),
                );
                self.node(
                    range,
                    Statement::Expression(ExpressionStatement {
                        expression: Box::new(assignment),
                    }),
                )
            }
        };
        let source_decl = self.make_declarator(source.clone(), Some(iterable), range);
        let initializer = ForInitializer::Variable(VariableDeclaration {
            range,
            kind: VariableKind::Var,
            declarations: vec![counter_decl, source_decl],
        });
        // The binding declaration must itself lower (pattern bindings,
        // defaults) - route it through the statement rewriter.
        let lowered_binding = self.rewrite_statements(&[binding_statement]);
        // A non-block body is a single statement, not a missing one:
        // block_statements returns None for it, so the match form must
        // push it rather than drop it.
        let inner = self.rewrite_single_statement(&for_of.body);
        let mut statements = lowered_binding;
        match inner.data() {
            Statement::Block(block) => statements.extend(block.data().statements.iter().cloned()),
            _ => statements.push(inner.clone()),
        }
        let body_node = self.node(range, Block { statements });
        let body_stmt = self.node(range, Statement::Block(body_node));
        vec![self.node(
            range,
            Statement::For(ForStatement {
                initializer: Some(initializer),
                test: Some(Box::new(test)),
                update: Some(Box::new(update)),
                body: Box::new(body_stmt),
            }),
        )]
    }

    pub(super) fn rewrite_variable_statement(
        &mut self,
        statement: &Stmt,
        declaration: &VariableDeclaration,
    ) -> Vec<Stmt> {
        if self.lowers_resources(declaration.kind) {
            return self.register_resources(statement, declaration);
        }
        if Self::needs(LanguageFeature::ObjectRestSpread, self.options)
            && !Self::needs(LanguageFeature::Destructuring, self.options)
            && declaration.declarations.iter().any(|declarator| {
                declarator.data().initializer.is_some()
                    && object_rest::object_rest_in_pattern(&declarator.data().binding)
            })
        {
            return self.lower_rest_variable_statement(statement, declaration);
        }
        if !Self::needs(LanguageFeature::Destructuring, self.options) {
            let outer_key_prelude = std::mem::take(&mut self.key_prelude);
            let mut statements = Vec::new();
            let mut declarations = Vec::with_capacity(declaration.declarations.len());
            for declarator in &declaration.declarations {
                let rewritten = self.rewrite_declarator_initializer(declarator);
                let prelude = std::mem::take(&mut self.key_prelude);
                if !prelude.is_empty() {
                    if !declarations.is_empty() {
                        statements.push(self.node(
                            statement.range(),
                            Statement::Variable(VariableDeclaration {
                                range: declaration.range,
                                kind: declaration.kind,
                                declarations: std::mem::take(&mut declarations),
                            }),
                        ));
                    }
                    statements.extend(prelude);
                }
                declarations.push(rewritten);
            }
            self.key_prelude = outer_key_prelude;
            statements.push(self.node(
                statement.range(),
                Statement::Variable(VariableDeclaration {
                    range: declaration.range,
                    kind: declaration.kind,
                    declarations,
                }),
            ));
            return statements;
        }
        // A suspending binding (yield in a default or computed key) cannot
        // live in a ternary: the machine must split the default selection
        // into branch statements it owns, preserving conditional
        // evaluation. Clean bindings lower to tsc's ternary declarators.
        let suspending = declaration.declarations.iter().any(|declarator| {
            count_binding_yields(&declarator.data().binding) > 0
                || binding_contains_await(&declarator.data().binding)
        });
        if suspending {
            return self.lower_suspending_declaration(declaration);
        }
        let mut declarations = Vec::new();
        self.key_prelude.clear();
        for declarator in &declaration.declarations {
            declarations.extend(self.lower_declarator(declaration.kind, declarator));
        }
        let key_prelude = std::mem::take(&mut self.key_prelude);
        let mut statements = key_prelude;
        statements.push(self.node(
            statement.range(),
            Statement::Variable(VariableDeclaration {
                range: declaration.range,
                kind: if self.options.target <= ScriptTarget::Es5 {
                    VariableKind::Var
                } else {
                    declaration.kind
                },
                declarations,
            }),
        ));
        statements
    }

    /// tsc's ES5 default shape: `name = read === void 0 ? DEFAULT : read`.
    /// The default runs only when the read is undefined; the rewrite pass
    /// owns await conversion inside it.
    pub(super) fn default_ternary(
        &mut self,
        read: &IdentifierNode,
        default: &Expr,
        range: TextRange,
    ) -> Expr {
        let test_left = self.node(range, Expression::Identifier(read.clone()));
        let void_zero = self.void_zero(range);
        let test = self.node(
            range,
            Expression::Binary(BinaryExpression {
                operator: BinaryOperator::StrictEqual,
                left: Box::new(test_left),
                right: Box::new(void_zero),
            }),
        );
        let consequent = self.rewrite_expr(default);
        let alternate = self.node(range, Expression::Identifier(read.clone()));
        self.node(
            range,
            Expression::Conditional(ConditionalExpression {
                test: Box::new(test),
                consequent: Box::new(consequent),
                alternate: Box::new(alternate),
            }),
        )
    }

    pub(super) fn lower_declarator(
        &mut self,
        kind: VariableKind,
        declarator: &VariableDeclaratorNode,
    ) -> Vec<VariableDeclaratorNode> {
        let _ = kind;
        let data = declarator.data();
        match data.binding.data() {
            BindingPattern::Identifier(_) => {
                vec![self.rewrite_declarator_initializer(declarator)]
            }
            BindingPattern::Object(object) => {
                self.lower_object_binding(declarator, object, data.initializer.as_deref())
            }
            BindingPattern::Array(array) => {
                self.lower_array_binding(declarator, array, data.initializer.as_deref())
            }
            BindingPattern::Assignment(_)
            | BindingPattern::Rest(_)
            | BindingPattern::Missing(_) => {
                vec![self.rewrite_declarator_initializer(declarator)]
            }
        }
    }

    pub(super) fn rhs_ident(
        &mut self,
        initializer: Option<&Expr>,
        range: TextRange,
    ) -> (IdentifierNode, bool) {
        if let Some(expression) = initializer
            && let Expression::Identifier(ident) = expression.data()
        {
            return (ident.clone(), false);
        }
        let temp = self.temp_ident();
        let _ = range;
        (temp, true)
    }

    pub(super) fn rewrite_declarator_initializer(
        &mut self,
        declarator: &VariableDeclaratorNode,
    ) -> VariableDeclaratorNode {
        let initializer = declarator.data().initializer.as_deref().map(|value| {
            let rewritten = if let (BindingPattern::Identifier(binding), Expression::Class(class)) =
                (declarator.data().binding.data(), value.data())
            {
                let (source, _, _) = self.finish_source().expect("synthetic source");
                let range = binding.data().token().range();
                let start = source.utf16_to_byte(range.start()).expect("binding start");
                let end = source.utf16_to_byte(range.end()).expect("binding end");
                let name = source.as_str()[start..end].to_owned();
                self.lower_class_expression(value, class, Some(&name), true)
            } else {
                self.rewrite_expr(value)
            };
            Box::new(rewritten)
        });
        let binding = self.rewrite_pattern(&declarator.data().binding);
        self.node(
            declarator.range(),
            VariableDeclarator {
                binding,
                initializer,
                ..declarator.data().clone()
            },
        )
    }

    pub(super) fn rewrite_for_declaration(
        &mut self,
        declaration: &VariableDeclaration,
    ) -> VariableDeclaration {
        let declarations = declaration
            .declarations
            .iter()
            .map(|declarator| self.rewrite_declarator_initializer(declarator))
            .collect();
        VariableDeclaration {
            declarations,
            ..declaration.clone()
        }
    }

    /// A binding pattern with its defaults and computed keys rewritten.
    pub(super) fn rewrite_pattern(&mut self, pattern: &Pattern) -> Pattern {
        let rewritten = match pattern.data() {
            BindingPattern::Object(object) => BindingPattern::Object(ObjectBindingPattern {
                properties: object
                    .properties
                    .iter()
                    .map(|property| ObjectBindingProperty {
                        name: self.rewrite_property_name(&property.name),
                        binding: self.rewrite_pattern(&property.binding),
                        initializer: property
                            .initializer
                            .as_deref()
                            .map(|value| Box::new(self.rewrite_expr(value))),
                    })
                    .collect(),
            }),
            BindingPattern::Array(array) => BindingPattern::Array(ArrayBindingPattern {
                elements: array
                    .elements
                    .iter()
                    .map(|element| match element {
                        ArrayBindingElement::Binding(binding) => {
                            ArrayBindingElement::Binding(self.rewrite_pattern(binding))
                        }
                        other => other.clone(),
                    })
                    .collect(),
            }),
            BindingPattern::Rest(rest) => BindingPattern::Rest(RestBindingPattern {
                argument: Box::new(self.rewrite_pattern(&rest.argument)),
            }),
            BindingPattern::Assignment(assignment) => {
                BindingPattern::Assignment(AssignmentBindingPattern {
                    left: Box::new(self.rewrite_pattern(&assignment.left)),
                    right: Box::new(self.rewrite_expr(&assignment.right)),
                })
            }
            BindingPattern::Identifier(_) | BindingPattern::Missing(_) => return pattern.clone(),
        };
        self.node(pattern.range(), rewritten)
    }
    /// Lowers a declaration whose binding carries suspensions (yield in
    /// a default or computed key). Every bound name hoists first; reads
    /// become temp var statements; a default becomes an if/else whose
    /// arms assign the value temp, so the machine splits exactly at the
    /// default's suspension and the default evaluates only when the
    /// read is undefined — tsc's conditional-evaluation semantics in
    /// this machine's statement protocol.
    pub(super) fn lower_suspending_declaration(
        &mut self,
        declaration: &VariableDeclaration,
    ) -> Vec<Stmt> {
        let range = declaration.range;
        let mut out = Vec::new();
        let mut names = Vec::new();
        for declarator in &declaration.declarations {
            collect_binding_names(&declarator.data().binding, &mut names);
        }
        if !names.is_empty() {
            let declarations = names
                .into_iter()
                .map(|name| self.make_declarator(name, None, range))
                .collect();
            let hoist = self.node(
                range,
                Statement::Variable(VariableDeclaration {
                    range,
                    kind: VariableKind::Var,
                    declarations,
                }),
            );
            out.push(hoist);
        }
        for declarator in &declaration.declarations {
            let initializer = declarator.data().initializer.as_deref();
            if let BindingPattern::Identifier(ident) = declarator.data().binding.data() {
                // A plain identifier declarator alongside a suspending
                // binding still needs its assignment; the rewrite pass
                // owns the initializer's awaits.
                if let Some(init) = initializer {
                    let value = self.rewrite_expr(init);
                    out.push(self.assign_statement(ident, value, range));
                }
                continue;
            }
            let (rhs, needs_temp) = self.rhs_ident(initializer, range);
            if needs_temp {
                let init = initializer
                    .map(|value| self.rewrite_expr(value))
                    .unwrap_or_else(|| self.ident_expr("undefined"));
                let declarations = vec![self.make_declarator(rhs.clone(), Some(init), range)];
                let temp = self.node(
                    range,
                    Statement::Variable(VariableDeclaration {
                        range,
                        kind: VariableKind::Var,
                        declarations,
                    }),
                );
                out.push(temp);
            }
            self.emit_binding_statements(&rhs, &declarator.data().binding, range, &mut out);
        }
        out
    }

    /// The statement form of one binding pattern: temp reads, default
    /// if/else selections, and final assignments. Only runs for
    /// suspending bindings; the clean form lives in the declarator
    /// lowering.
    pub(super) fn emit_binding_statements(
        &mut self,
        rhs: &IdentifierNode,
        pattern: &Pattern,
        range: TextRange,
        out: &mut Vec<Stmt>,
    ) {
        match pattern.data() {
            BindingPattern::Identifier(_) | BindingPattern::Missing(_) => {}
            BindingPattern::Rest(_) => {}
            BindingPattern::Object(object) => {
                let mut rest_keys: Vec<RestExcludeKey> = Vec::new();
                for property in &object.properties {
                    // The member expression this property reads.
                    let member = match &property.name {
                        PropertyName::Computed(key) => {
                            let temp = self.temp_ident();
                            // The key temp needs its `var` even when the
                            // key suspends: the assignment form would
                            // otherwise target an undeclared name.
                            let temp_decl = vec![self.make_declarator(temp.clone(), None, range)];
                            out.push(self.node(
                                range,
                                Statement::Variable(VariableDeclaration {
                                    range,
                                    kind: VariableKind::Var,
                                    declarations: temp_decl,
                                }),
                            ));
                            if contains_yield(key) {
                                let assign =
                                    self.assign_statement(&temp, key.as_ref().clone(), range);
                                out.push(assign);
                            } else {
                                let value = self.rewrite_expr(key);
                                out.push(self.make_temp_declaration(temp.clone(), value, range));
                            }
                            rest_keys.push(RestExcludeKey::Computed(temp.clone()));
                            let reference =
                                self.node(temp.range(), Expression::Identifier(temp.clone()));
                            self.member_computed(rhs, &reference, range)
                        }
                        _ => match property_key_text(self, property) {
                            Some(key) => {
                                rest_keys.push(RestExcludeKey::Static(key.clone()));
                                self.member_ident(rhs, &key, range)
                            }
                            None => continue,
                        },
                    };
                    self.emit_property_statements(property, member, range, rhs, out);
                }
                // The rest property binds after the named reads.
                for property in &object.properties {
                    if let BindingPattern::Rest(rest) = property.binding.data()
                        && let BindingPattern::Identifier(ident) = rest.argument.data()
                    {
                        let excluded = self.rest_exclude_array(&rest_keys, range);
                        let call = self.rest_call(rhs, excluded, range);
                        out.push(self.assign_statement(ident, call, range));
                    }
                }
            }
            BindingPattern::Array(array) => {
                let mut index = 0usize;
                for element in &array.elements {
                    match element {
                        ArrayBindingElement::Elision | ArrayBindingElement::Missing(_) => {
                            index += 1;
                        }
                        ArrayBindingElement::Binding(binding) => {
                            if let BindingPattern::Rest(rest) = binding.data()
                                && let BindingPattern::Identifier(ident) = rest.argument.data()
                            {
                                // Rest consumes the remainder without
                                // advancing the element index.
                                let slice = self.slice_call(rhs, index, range);
                                out.push(self.assign_statement(ident, slice, range));
                                continue;
                            }
                            self.emit_element_statements(rhs, binding, index, range, out);
                            index += 1;
                        }
                    }
                }
            }
            BindingPattern::Assignment(assignment) => {
                let member = self.member_index(rhs, 0, range);
                self.emit_defaulted_binding(
                    &assignment.left,
                    &assignment.right,
                    member,
                    range,
                    out,
                );
            }
        }
    }

    /// One object property's statement form: read temp, default if/else,
    /// then the target bind or nested recursion.
    pub(super) fn emit_property_statements(
        &mut self,
        property: &ObjectBindingProperty,
        member: Expr,
        range: TextRange,
        _rhs: &IdentifierNode,
        out: &mut Vec<Stmt>,
    ) {
        match property.binding.data() {
            BindingPattern::Identifier(ident) => {
                let read = self.temp_ident();
                let declarations = vec![self.make_declarator(read.clone(), Some(member), range)];
                out.push(self.node(
                    range,
                    Statement::Variable(VariableDeclaration {
                        range,
                        kind: VariableKind::Var,
                        declarations,
                    }),
                ));
                let value = match &property.initializer {
                    Some(default) => {
                        let value = self.temp_ident();
                        let declarations = vec![self.make_declarator(value.clone(), None, range)];
                        out.push(self.node(
                            range,
                            Statement::Variable(VariableDeclaration {
                                range,
                                kind: VariableKind::Var,
                                declarations,
                            }),
                        ));
                        let selection = self.default_selection(&read, default, &value, range);
                        out.push(selection);
                        value
                    }
                    None => read,
                };
                let value_expr = self.node(range, Expression::Identifier(value.clone()));
                out.push(self.assign_statement(ident, value_expr, range));
            }
            _ => {
                let value = self.emit_read_with_default(
                    &property.binding,
                    &property.initializer,
                    member,
                    range,
                    out,
                );
                self.emit_binding_statements(&value, &property.binding, range, out);
            }
        }
    }

    pub(super) fn emit_element_statements(
        &mut self,
        rhs: &IdentifierNode,
        binding: &Pattern,
        index: usize,
        range: TextRange,
        out: &mut Vec<Stmt>,
    ) {
        let member = self.member_index(rhs, index, range);
        match binding.data() {
            BindingPattern::Identifier(_) => {
                let value = self.emit_read_with_default(binding, &None, member, range, out);
                if let BindingPattern::Identifier(ident) = binding.data() {
                    let value_expr = self.node(range, Expression::Identifier(value.clone()));
                    out.push(self.assign_statement(ident, value_expr, range));
                }
            }
            BindingPattern::Assignment(assignment) => {
                self.emit_defaulted_binding(
                    &assignment.left,
                    &assignment.right,
                    member,
                    range,
                    out,
                );
            }
            _ => {
                let value = self.emit_read_with_default(binding, &None, member, range, out);
                self.emit_binding_statements(&value, binding, range, out);
            }
        }
    }

    /// The read temp for a member, plus the if/else default selection
    /// when a default exists. Returns the identifier holding the value.
    pub(super) fn emit_read_with_default(
        &mut self,
        _binding: &Pattern,
        initializer: &Option<Box<Expr>>,
        member: Expr,
        range: TextRange,
        out: &mut Vec<Stmt>,
    ) -> IdentifierNode {
        let read = self.temp_ident();
        let declarations = vec![self.make_declarator(read.clone(), Some(member), range)];
        out.push(self.node(
            range,
            Statement::Variable(VariableDeclaration {
                range,
                kind: VariableKind::Var,
                declarations,
            }),
        ));
        match initializer {
            Some(default) => {
                let value = self.temp_ident();
                // The value temp needs its `var`: it is assigned only
                // inside the selection's branches, so nothing else
                // declares it and strict mode would throw on the
                // implicit global.
                let declarations = vec![self.make_declarator(value.clone(), None, range)];
                out.push(self.node(
                    range,
                    Statement::Variable(VariableDeclaration {
                        range,
                        kind: VariableKind::Var,
                        declarations,
                    }),
                ));
                let selection = self.default_selection(&read, default, &value, range);
                out.push(selection);
                value
            }
            None => read,
        }
    }

    /// `if (read === void 0) { value = DEFAULT; } else { value = read; }`
    pub(super) fn default_selection(
        &mut self,
        read: &IdentifierNode,
        default: &Expr,
        value: &IdentifierNode,
        range: TextRange,
    ) -> Stmt {
        let test_left = self.node(range, Expression::Identifier(read.clone()));
        let void_zero = self.void_zero(range);
        let test = self.node(
            range,
            Expression::Binary(BinaryExpression {
                operator: BinaryOperator::StrictEqual,
                left: Box::new(test_left),
                right: Box::new(void_zero),
            }),
        );
        let rewritten = self.rewrite_expr(default);
        let then_assign = self.assign_statement(value, rewritten, range);
        let then_block = self.node(
            range,
            Block {
                statements: vec![then_assign],
            },
        );
        let read_expr = self.node(range, Expression::Identifier(read.clone()));
        let else_assign = self.assign_statement(value, read_expr, range);
        let else_block = self.node(
            range,
            Block {
                statements: vec![else_assign],
            },
        );
        let then_stmt = self.node(range, Statement::Block(then_block));
        let else_stmt = self.node(range, Statement::Block(else_block));
        self.node(
            range,
            Statement::If(IfStatement {
                test: Box::new(test),
                consequent: Box::new(then_stmt),
                alternate: Some(Box::new(else_stmt)),
            }),
        )
    }

    /// Binds a target pattern to a member read with a default: the
    /// identifier case assigns the if/else value temp; nested patterns
    /// recurse off the defaulted read.
    pub(super) fn emit_defaulted_binding(
        &mut self,
        left: &Pattern,
        right: &Expr,
        member: Expr,
        range: TextRange,
        out: &mut Vec<Stmt>,
    ) {
        match left.data() {
            BindingPattern::Identifier(ident) => {
                let read = self.temp_ident();
                let declarations = vec![self.make_declarator(read.clone(), Some(member), range)];
                out.push(self.node(
                    range,
                    Statement::Variable(VariableDeclaration {
                        range,
                        kind: VariableKind::Var,
                        declarations,
                    }),
                ));
                let value = self.temp_ident();
                let declarations = vec![self.make_declarator(value.clone(), None, range)];
                out.push(self.node(
                    range,
                    Statement::Variable(VariableDeclaration {
                        range,
                        kind: VariableKind::Var,
                        declarations,
                    }),
                ));
                let selection = self.default_selection(&read, right, &value, range);
                out.push(selection);
                let value_expr = self.node(range, Expression::Identifier(value.clone()));
                out.push(self.assign_statement(ident, value_expr, range));
            }
            _ => {
                let boxed = Some(Box::new(right.clone()));
                let value = self.emit_read_with_default(left, &boxed, member, range, out);
                self.emit_binding_statements(&value, left, range, out);
            }
        }
    }

    pub(super) fn lower_object_binding(
        &mut self,
        declarator: &VariableDeclaratorNode,
        object: &ObjectBindingPattern,
        initializer: Option<&Expr>,
    ) -> Vec<VariableDeclaratorNode> {
        let range = declarator.range();
        let (rhs, needs_temp) = self.rhs_ident(initializer, range);
        let mut out = Vec::new();
        if needs_temp {
            let init = initializer
                .map(|value| self.rewrite_expr(value))
                .unwrap_or_else(|| self.ident_expr("undefined"));
            out.push(self.make_declarator(rhs.clone(), Some(init), range));
        }
        self.lower_object_pattern(&rhs, object, range, &mut out);
        out
    }

    /// Lowers one object pattern against a source identifier, appending
    /// declarators. Identifier bindings with defaults emit tsc's shape
    /// (`var _t = o.a, a = _t === void 0 ? 1 : _t`); nested patterns
    /// read off the defaulted temp (`{x: {y} = {}}` reads `y` off the
    /// ternary result, so the default feeds the nested reads).
    pub(super) fn lower_object_pattern(
        &mut self,
        rhs: &IdentifierNode,
        object: &ObjectBindingPattern,
        range: TextRange,
        out: &mut Vec<VariableDeclaratorNode>,
    ) -> Vec<RestExcludeKey> {
        let mut rest_keys = Vec::new();
        // Properties evaluate in source order: a computed key runs after
        // the reads and defaults of the properties before it, so its temp
        // is a declarator in sequence rather than a hoisted prelude.
        for property in &object.properties {
            if let PropertyName::Computed(key) = &property.name {
                let temp = self.temp_ident();
                let value = self.rewrite_expr(key);
                out.push(self.make_declarator(temp.clone(), Some(value), range));
                rest_keys.push(RestExcludeKey::Computed(temp.clone()));
                let reference = self.node(temp.range(), Expression::Identifier(temp.clone()));
                let member = self.member_computed(rhs, &reference, range);
                self.lower_property_binding(property, member, range, out);
                continue;
            }
            if let BindingPattern::Rest(rest) = property.binding.data() {
                if let BindingPattern::Identifier(ident) = rest.argument.data() {
                    let excluded = self.rest_exclude_array(&rest_keys, range);
                    let call = self.rest_call(rhs, excluded, range);
                    out.push(self.make_declarator(ident.clone(), Some(call), range));
                }
                continue;
            }
            let Some(key) = property_key_text(self, property) else {
                continue;
            };
            rest_keys.push(RestExcludeKey::Static(key.clone()));
            let member = self.member_ident(rhs, &key, range);
            self.lower_property_binding(property, member, range, out);
        }
        rest_keys
    }

    /// Binds one property's value expression: an identifier target with a
    /// default emits the read-then-ternary pair; a nested pattern reads
    /// through a temp (defaulted when a default exists); a bare
    /// identifier clones the read.
    pub(super) fn lower_property_binding(
        &mut self,
        property: &ObjectBindingProperty,
        member: Expr,
        range: TextRange,
        out: &mut Vec<VariableDeclaratorNode>,
    ) {
        match property.binding.data() {
            BindingPattern::Identifier(ident) => match &property.initializer {
                Some(default) => {
                    let read = self.temp_ident();
                    out.push(self.make_declarator(read.clone(), Some(member), range));
                    let ternary = self.default_ternary(&read, default, range);
                    out.push(self.make_declarator(ident.clone(), Some(ternary), range));
                }
                None => out.push(self.make_declarator(ident.clone(), Some(member), range)),
            },
            BindingPattern::Object(nested) => {
                let value = self.default_or_read(&property.initializer, member, range, out);
                self.lower_object_pattern(&value, nested, range, out);
            }
            BindingPattern::Array(nested) => {
                let value = self.default_or_read(&property.initializer, member, range, out);
                self.lower_array_pattern(&value, nested, range, out);
            }
            // Rest and invalid shapes never carry defaults; the caller's
            // rest pass and parser refusals own them.
            _ => {}
        }
    }

    /// A nested pattern's source: the read temp, or the defaulted temp
    /// when a default exists (tsc reads nested bindings off the
    /// ternary's value).
    pub(super) fn default_or_read(
        &mut self,
        initializer: &Option<Box<Expr>>,
        member: Expr,
        range: TextRange,
        out: &mut Vec<VariableDeclaratorNode>,
    ) -> IdentifierNode {
        let read = self.temp_ident();
        out.push(self.make_declarator(read.clone(), Some(member), range));
        match initializer {
            Some(default) => {
                let value = self.temp_ident();
                let ternary = self.default_ternary(&read, default, range);
                out.push(self.make_declarator(value.clone(), Some(ternary), range));
                value
            }
            None => read,
        }
    }

    pub(super) fn lower_array_binding(
        &mut self,
        declarator: &VariableDeclaratorNode,
        array: &ArrayBindingPattern,
        initializer: Option<&Expr>,
    ) -> Vec<VariableDeclaratorNode> {
        let range = declarator.range();
        let (rhs, needs_temp) = self.rhs_ident(initializer, range);
        let mut out = Vec::new();
        if needs_temp {
            let init = initializer
                .map(|value| self.rewrite_expr(value))
                .unwrap_or_else(|| self.ident_expr("undefined"));
            out.push(self.make_declarator(rhs.clone(), Some(init), range));
        }
        self.lower_array_pattern(&rhs, array, range, &mut out);
        out
    }

    /// Lowers one array pattern against a source identifier. Elements
    /// with defaults (`[a = 1]`) emit the read-then-ternary pair;
    /// `[a = 1]` under an assignment-wrapped nested pattern
    /// (`[[d = 2] = []]`) defaults the element read before the nested
    /// pattern consumes it. Holes advance the index without emitting.
    pub(super) fn lower_array_pattern(
        &mut self,
        rhs: &IdentifierNode,
        array: &ArrayBindingPattern,
        range: TextRange,
        out: &mut Vec<VariableDeclaratorNode>,
    ) {
        let mut index = 0usize;
        for element in &array.elements {
            match element {
                ArrayBindingElement::Elision | ArrayBindingElement::Missing(_) => index += 1,
                ArrayBindingElement::Binding(binding) => match binding.data() {
                    BindingPattern::Identifier(ident) => {
                        let member = self.member_index(rhs, index, range);
                        out.push(self.make_declarator(ident.clone(), Some(member), range));
                        index += 1;
                    }
                    BindingPattern::Rest(rest) => {
                        if let BindingPattern::Identifier(ident) = rest.argument.data() {
                            let slice = self.slice_call(rhs, index, range);
                            out.push(self.make_declarator(ident.clone(), Some(slice), range));
                        }
                    }
                    BindingPattern::Object(nested) => {
                        let member = self.member_index(rhs, index, range);
                        let value = self.default_or_read(&None, member, range, out);
                        self.lower_object_pattern(&value, nested, range, out);
                        index += 1;
                    }
                    BindingPattern::Array(nested) => {
                        let member = self.member_index(rhs, index, range);
                        let value = self.default_or_read(&None, member, range, out);
                        self.lower_array_pattern(&value, nested, range, out);
                        index += 1;
                    }
                    // `[a = 1]`: the default applies to the element read.
                    BindingPattern::Assignment(assignment) => {
                        let member = self.member_index(rhs, index, range);
                        match assignment.left.data() {
                            BindingPattern::Identifier(ident) => {
                                let read = self.temp_ident();
                                out.push(self.make_declarator(read.clone(), Some(member), range));
                                let ternary = self.default_ternary(&read, &assignment.right, range);
                                out.push(self.make_declarator(ident.clone(), Some(ternary), range));
                            }
                            BindingPattern::Object(nested) => {
                                let value = self.default_or_read(
                                    &Some(assignment.right.clone()),
                                    member,
                                    range,
                                    out,
                                );
                                self.lower_object_pattern(&value, nested, range, out);
                            }
                            BindingPattern::Array(nested) => {
                                let value = self.default_or_read(
                                    &Some(assignment.right.clone()),
                                    member,
                                    range,
                                    out,
                                );
                                self.lower_array_pattern(&value, nested, range, out);
                            }
                            _ => {}
                        }
                        index += 1;
                    }
                    BindingPattern::Missing(_) => index += 1,
                },
            }
        }
    }

    pub(super) fn make_declarator(
        &mut self,
        ident: IdentifierNode,
        initializer: Option<Expr>,
        range: TextRange,
    ) -> VariableDeclaratorNode {
        let binding = self.node(ident.range(), BindingPattern::Identifier(ident));
        self.node(
            range,
            VariableDeclarator {
                binding,
                definite: false,
                type_annotation: None,
                initializer: initializer.map(Box::new),
            },
        )
    }

    /// `object[<computed expression>]`.
    pub(super) fn member_computed(
        &mut self,
        object: &IdentifierNode,
        key: &Expr,
        range: TextRange,
    ) -> Expr {
        let object_expr = self.node(object.range(), Expression::Identifier(object.clone()));
        self.node(
            range,
            Expression::Member(MemberExpression {
                object: Box::new(object_expr),
                property: MemberProperty::Computed(Box::new(key.clone())),
                optional: false,
            }),
        )
    }
}
