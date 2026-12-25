use super::*;

impl<'a> Rewriter<'a> {
    pub(super) fn super_forward_call(&mut self, range: TextRange) -> Stmt {
        let arguments = self.ident_expr("arguments");
        let callee = self.syn_node(range, Expression::Super);
        let call = self.syn_node(
            range,
            Expression::Call(CallExpression {
                callee: Box::new(callee),
                optional: false,
                type_arguments: None,
                arguments: vec![CallArgument::Spread(SpreadElement {
                    argument: Box::new(arguments),
                })],
            }),
        );
        self.syn_node(
            range,
            Statement::Expression(ExpressionStatement {
                expression: Box::new(call),
            }),
        )
    }

    pub(super) fn rewrite_function_like(
        &mut self,
        function: &FunctionLike,
        range: TextRange,
    ) -> FunctionLike {
        self.capture_scopes.push(CaptureScope::default());
        let mut rewritten = self.lower_function_like(function, range);
        let captures = self.capture_scopes.pop().unwrap_or_default();
        let declarations = self.capture_declarations(captures, range);
        if !declarations.is_empty() {
            rewritten.body = rewritten
                .body
                .map(|body| self.prepend_to_body(body, declarations, range));
        }
        rewritten
    }

    pub(super) fn prepend_to_body(
        &mut self,
        body: FunctionBody,
        mut declarations: Vec<Stmt>,
        range: TextRange,
    ) -> FunctionBody {
        match body {
            FunctionBody::Block(block) => {
                declarations.extend(block.data().statements.iter().cloned());
                FunctionBody::Block(self.syn_node(
                    block.range(),
                    Block {
                        statements: declarations,
                    },
                ))
            }
            FunctionBody::Expression(value) => {
                let returned = self.syn_node(
                    range,
                    Statement::Return(ReturnStatement {
                        argument: Some(value),
                    }),
                );
                declarations.push(returned);
                FunctionBody::Block(self.syn_node(
                    range,
                    Block {
                        statements: declarations,
                    },
                ))
            }
            FunctionBody::Missing(missing) => FunctionBody::Missing(missing),
        }
    }

    pub(super) fn lower_function_like(
        &mut self,
        function: &FunctionLike,
        range: TextRange,
    ) -> FunctionLike {
        let (parameters, rest_decls) = self.rewrite_parameters(&function.parameters);
        self.pending_body_decls.push(rest_decls);
        if function.is_async && Self::needs(LanguageFeature::AsyncFunctions, self.options) {
            let mut rewritten = function.clone();
            rewritten.parameters = parameters;
            let lowered = self.lower_async_function(&rewritten, range);
            self.pending_body_decls.pop();
            return lowered;
        }
        let body = function.body.as_ref().map(|body| self.rewrite_body(body));
        self.pending_body_decls.pop();
        let mut rewritten = FunctionLike {
            parameters,
            body,
            ..function.clone()
        };
        if rewritten.is_generator && Self::needs(LanguageFeature::Generators, self.options) {
            let lowered = self.lower_generator_function(&rewritten);
            if lowered.is_generator {
                self.diag(
                    codes::GENERATOR_REQUIRES_ES2015,
                    range,
                    "generators require ScriptTarget::Es2015 or later",
                );
            } else {
                rewritten = lowered;
            }
        }
        rewritten
    }

    /// Whether this target binds destructuring natively but lacks object
    /// rest: es2015 through es2017.
    pub(super) fn lowers_object_rest(&self) -> bool {
        Self::needs(LanguageFeature::ObjectRestSpread, self.options)
            && !Self::needs(LanguageFeature::Destructuring, self.options)
    }

    pub(super) fn rewrite_parameters(
        &mut self,
        parameters: &[ParameterNode],
    ) -> (Vec<ParameterNode>, Vec<VariableDeclaratorNode>) {
        let mut rest_decls = Vec::new();
        let parameters = parameters
            .iter()
            .map(|parameter| {
                let initializer = parameter.data().initializer.as_deref().map(|initializer| {
                    let depth = self.expression_temp_scopes.len();
                    self.parameter_initializer_depths.push(depth);
                    let rewritten = self.rewrite_expr(initializer);
                    let popped = self.parameter_initializer_depths.pop();
                    debug_assert_eq!(popped, Some(depth));
                    Box::new(rewritten)
                });
                let depth = self.expression_temp_scopes.len();
                self.parameter_initializer_depths.push(depth);
                let (binding, decls) = if self.lowers_object_rest()
                    && object_rest::object_rest_in_pattern(&parameter.data().binding)
                {
                    let temp = self.parameter_temp_ident();
                    let decls = self.flatten_binding_declarators(
                        &parameter.data().binding,
                        &temp,
                        parameter.range(),
                    );
                    (
                        self.node(parameter.range(), BindingPattern::Identifier(temp)),
                        decls,
                    )
                } else {
                    (self.rewrite_pattern(&parameter.data().binding), Vec::new())
                };
                let popped = self.parameter_initializer_depths.pop();
                debug_assert_eq!(popped, Some(depth));
                rest_decls.extend(decls);
                self.node(
                    parameter.range(),
                    Parameter {
                        binding,
                        initializer,
                        ..parameter.data().clone()
                    },
                )
            })
            .collect();
        (parameters, rest_decls)
    }

    pub(super) fn rewrite_body(&mut self, body: &FunctionBody) -> FunctionBody {
        match body {
            FunctionBody::Block(block) => {
                self.expression_temp_scopes.push(Vec::new());
                let mut statements = self.rewrite_statements(&block.data().statements);
                let temps = self.expression_temp_scopes.pop().unwrap_or_default();
                let rest_decls = self.pending_body_decls.last().cloned().unwrap_or_default();
                if !rest_decls.is_empty() {
                    self.prepend_rest_declaration(
                        &mut statements,
                        VariableKind::Var,
                        rest_decls,
                        block.range(),
                    );
                }
                let has_temps = !temps.is_empty();
                if let Some(declaration) = self.temp_declaration(temps, block.range()) {
                    statements.insert(0, declaration);
                }
                let block_node = if has_temps {
                    self.syn_node(block.range(), Block { statements })
                } else {
                    let child_marked = self.any_marked(statements.iter().map(|s| s.id()));
                    if child_marked {
                        self.syn_node(block.range(), Block { statements })
                    } else {
                        self.kept_block(block, statements)
                    }
                };
                FunctionBody::Block(block_node)
            }
            FunctionBody::Expression(expression) => {
                let rewritten = Box::new(self.rewrite_expr(expression));
                let rest_decls = self.pending_body_decls.last().cloned().unwrap_or_default();
                if rest_decls.is_empty() {
                    return FunctionBody::Expression(rewritten);
                }
                let declaration = self.rest_declaration_statement(
                    VariableKind::Var,
                    rest_decls,
                    expression.range(),
                );
                self.prepend_to_body(
                    FunctionBody::Expression(rewritten),
                    vec![declaration],
                    expression.range(),
                )
            }
            FunctionBody::Missing(missing) => FunctionBody::Missing(missing.clone()),
        }
    }

    /// The `var` or `let` statement carrying flattened rest-pattern
    /// declarators.
    pub(super) fn rest_declaration_statement(
        &mut self,
        kind: VariableKind,
        declarators: Vec<VariableDeclaratorNode>,
        range: TextRange,
    ) -> Stmt {
        self.node(
            range,
            Statement::Variable(VariableDeclaration {
                range,
                kind,
                declarations: declarators,
            }),
        )
    }

    /// Inserts a flattened rest-pattern declaration after the directive
    /// prologue of a statement list.
    pub(super) fn prepend_rest_declaration(
        &mut self,
        statements: &mut Vec<Stmt>,
        kind: VariableKind,
        declarators: Vec<VariableDeclaratorNode>,
        range: TextRange,
    ) {
        let declaration = self.rest_declaration_statement(kind, declarators, range);
        let index = statements
            .iter()
            .position(|statement| !is_prologue_statement(statement))
            .unwrap_or(statements.len());
        statements.insert(index, declaration);
    }

    pub(super) fn lower_async_function(
        &mut self,
        function: &FunctionLike,
        range: TextRange,
    ) -> FunctionLike {
        let (renamed, arguments_capture) = match function.body.as_ref() {
            Some(body) => {
                let (body, capture) = self.capture_arguments_reads(body);
                (Some(body), capture)
            }
            None => (None, None),
        };
        let previous = self.replace_await;
        self.replace_await = true;
        let inner_body = renamed
            .as_ref()
            .map(|body| self.rewrite_body(body))
            .unwrap_or_else(|| {
                FunctionBody::Block(self.syn_node(
                    range,
                    Block {
                        statements: Vec::new(),
                    },
                ))
            });
        self.replace_await = previous;
        let inner = FunctionLike {
            decorators: Vec::new(),
            name: None,
            is_async: false,
            is_generator: true,
            type_parameters: None,
            parameters: Vec::new(),
            return_type: None,
            body: Some(inner_body),
        };
        let inner = if Self::needs(LanguageFeature::Generators, self.options) {
            let lowered = self.lower_generator_function(&inner);
            if lowered.is_generator {
                // The machine declined; the inner stays a native generator
                // inside __awaiter, which the target cannot run. Signal it
                // instead of emitting ES2015+ syntax silently.
                self.diag(
                    codes::GENERATOR_REQUIRES_ES2015,
                    range,
                    "generators require ScriptTarget::Es2015 or later",
                );
            }
            lowered
        } else {
            inner
        };
        let inner = self.preserve_converted_body_lines(inner, renamed.as_ref());
        let inner_expr = self.syn_node(
            range,
            Expression::Function(FunctionExpression { function: inner }),
        );
        let awaiter = self.helper_ident(HelperKind::Awaiter);
        let this_arg = self.syn_node(range, Expression::This);
        let void_zero = self.void_zero(range);
        let promise = if Self::needs(LanguageFeature::Generators, self.options) {
            self.awaiter_promise_argument(function.return_type.as_ref(), range)
        } else {
            self.void_zero(range)
        };
        let call = self.syn_node(
            range,
            Expression::Call(CallExpression {
                callee: Box::new(awaiter),
                optional: false,
                type_arguments: None,
                arguments: vec![
                    CallArgument::Expression(Box::new(this_arg)),
                    CallArgument::Expression(Box::new(void_zero.clone())),
                    CallArgument::Expression(Box::new(promise)),
                    CallArgument::Expression(Box::new(inner_expr)),
                ],
            }),
        );
        let return_stmt = self.syn_node(
            range,
            Statement::Return(ReturnStatement {
                argument: Some(Box::new(call)),
            }),
        );
        let mut statements = Vec::new();
        if let Some(temp) = &arguments_capture {
            let arguments = self.ident_expr("arguments");
            statements.push(self.make_temp_declaration(temp.clone(), arguments, range));
        }
        statements.push(return_stmt);
        FunctionLike {
            is_async: false,
            is_generator: false,
            body: Some(FunctionBody::Block(
                self.syn_node(range, Block { statements }),
            )),
            ..function.clone()
        }
    }

    /// Rewraps a converted machine body in the original body's range so the
    /// printer keeps an authored single-line body on one line, as tsc's
    /// converted functions do; multi-line and missing bodies expand.
    pub(super) fn preserve_converted_body_lines(
        &mut self,
        mut lowered: FunctionLike,
        original: Option<&FunctionBody>,
    ) -> FunctionLike {
        let Some(FunctionBody::Block(machine)) = lowered.body.as_ref() else {
            return lowered;
        };
        let range = match original {
            Some(FunctionBody::Block(block)) => block.range(),
            Some(FunctionBody::Expression(expression)) => expression.range(),
            None | Some(FunctionBody::Missing(_)) => return lowered,
        };
        if range.start() == range.end() {
            return lowered;
        }
        let statements = machine.data().statements.clone();
        lowered.body = Some(FunctionBody::Block(self.node(range, Block { statements })));
        lowered
    }

    /// The body of an async function with its `arguments` reads moved to a
    /// hoisted copy, and that copy's name. The reads end up inside the
    /// generator closure, which has its own `arguments`. A body that never
    /// reads `arguments` comes back unchanged with no name.
    pub(super) fn capture_arguments_reads(
        &mut self,
        body: &FunctionBody,
    ) -> (FunctionBody, Option<IdentifierNode>) {
        let probe = self.ident("arguments");
        let probed = self.rename_arguments_in_body(body, &probe);
        let reads = match (body, &probed) {
            (FunctionBody::Block(before), FunctionBody::Block(after)) => {
                before.data().statements != after.data().statements
            }
            (FunctionBody::Expression(before), FunctionBody::Expression(after)) => before != after,
            _ => false,
        };
        if !reads {
            return (body.clone(), None);
        }
        let capture = self.capture_arguments_for_awaiter();
        (self.rename_arguments_in_body(body, &capture), Some(capture))
    }

    /// `__awaiter`'s promise constructor argument: the return type's name
    /// when the annotation also names a value, `void 0` otherwise. The
    /// intrinsic `Promise` reads as absent, and an imported name adopts its
    /// CommonJS alias.
    pub(super) fn awaiter_promise_argument(
        &mut self,
        annotation: Option<&TypeAnnotationNode>,
        range: TextRange,
    ) -> Expr {
        let named = annotation.and_then(|annotation| match annotation.data().type_node.data() {
            TypeNode::Reference(reference) => match &reference.name {
                EntityName::Identifier(ident) => Some(ident.clone()),
                EntityName::Qualified { .. } | EntityName::Missing(_) => None,
            },
            _ => None,
        });
        let Some(ident) = named else {
            return self.void_zero(range);
        };
        let symbol = self.model.and_then(|model| {
            model
                .symbol_references()
                .iter()
                .find(|(range, _)| *range == ident.range())
                .map(|(_, symbol)| *symbol)
        });
        let Some(symbol) = symbol.filter(|symbol| self.promise_names_a_value(*symbol)) else {
            return self.void_zero(range);
        };
        match self.promise_import_replacement(symbol, ident.range()) {
            Some(replacement) => replacement,
            None => self.node(ident.range(), Expression::Identifier(ident)),
        }
    }

    /// Whether the annotation's symbol also carries a value: value kinds do
    /// by themselves; type-only kinds need a same-named value declaration in
    /// their scope; intrinsics never do.
    pub(super) fn promise_names_a_value(&self, symbol: SymbolId) -> bool {
        let Some(model) = self.model else {
            return false;
        };
        let declared = model.symbol(symbol);
        match declared.kind() {
            SymbolKind::Variable(_)
            | SymbolKind::Function
            | SymbolKind::Class
            | SymbolKind::Enum
            | SymbolKind::EnumMember
            | SymbolKind::Import
            | SymbolKind::Namespace => true,
            SymbolKind::IntrinsicType | SymbolKind::IntrinsicValue => false,
            SymbolKind::TypeAlias
            | SymbolKind::Interface
            | SymbolKind::Parameter
            | SymbolKind::TypeParameter => model
                .lookup_value(declared.scope(), declared.name())
                .is_some(),
        }
    }

    /// `root` or `root.member` for an imported name, as value reads print.
    pub(super) fn promise_import_replacement(
        &mut self,
        symbol: SymbolId,
        range: TextRange,
    ) -> Option<Expr> {
        let (root, property) = {
            let plan = self.cjs.as_ref()?;
            let reference = plan.imports.get(&symbol)?.clone();
            (reference.root, reference.property)
        };
        let root_ident = self.ident(&root);
        let object = self.node(range, Expression::Identifier(root_ident));
        let Some(property) = property else {
            return Some(object);
        };
        let property = self.named_or_computed(&property, range);
        Some(self.node(
            range,
            Expression::Member(MemberExpression {
                object: Box::new(object),
                property,
                optional: false,
            }),
        ))
    }

    pub(super) fn void_zero(&mut self, range: TextRange) -> Expr {
        let zero = self.number_expr("0");
        self.node(
            range,
            Expression::Unary(UnaryExpression {
                operator: UnaryOperator::Void,
                argument: Box::new(zero),
            }),
        )
    }

    /// Lowers a generator body to a `__generator(this, function (_a) {...})`
    /// state machine for targets without native generators. Slice:
    /// statement-list bodies whose yields sit at statement level, or bodies
    /// with no yields at all; richer shapes keep the native generator (and
    /// the user path keeps its requires-es2015 diagnostic).
    pub(super) fn lower_generator_function(&mut self, function: &FunctionLike) -> FunctionLike {
        let Some(FunctionBody::Block(block)) = function.body.as_ref() else {
            return function.clone();
        };
        let Some((declarations, hoisted, state_name, temps, machine)) =
            self.generator_machine(block)
        else {
            return function.clone();
        };
        let range = block.range();
        let state = self.ident(&state_name);
        let binding = self.node(state.range(), BindingPattern::Identifier(state));
        let parameter = self.node(
            binding.range(),
            Parameter {
                decorators: Vec::new(),
                modifiers: ParameterModifiers {
                    accessibility: None,
                    is_readonly: false,
                    is_override: false,
                },
                binding,
                optional: false,
                type_annotation: None,
                initializer: None,
            },
        );
        let machine_function = FunctionLike {
            decorators: Vec::new(),
            name: None,
            is_async: false,
            is_generator: false,
            type_parameters: None,
            parameters: vec![parameter],
            return_type: None,
            body: Some(FunctionBody::Block(self.syn_node(
                range,
                Block {
                    statements: machine,
                },
            ))),
        };
        let machine_expr = self.syn_node(
            range,
            Expression::Function(FunctionExpression {
                function: machine_function,
            }),
        );
        let generator = self.helper_ident(HelperKind::Generator);
        let this_arg = self.syn_node(range, Expression::This);
        let call = self.syn_node(
            range,
            Expression::Call(CallExpression {
                callee: Box::new(generator),
                optional: false,
                type_arguments: None,
                arguments: vec![
                    CallArgument::Expression(Box::new(this_arg)),
                    CallArgument::Expression(Box::new(machine_expr)),
                ],
            }),
        );
        let return_stmt = self.syn_node(
            range,
            Statement::Return(ReturnStatement {
                argument: Some(Box::new(call)),
            }),
        );
        let mut names = hoisted;
        names.extend(temps.iter().cloned());
        let mut statements = declarations;
        if let Some(declaration) = self.temp_declaration(names, range) {
            statements.push(declaration);
        }
        statements.push(return_stmt);
        FunctionLike {
            is_generator: false,
            body: Some(FunctionBody::Block(
                self.syn_node(range, Block { statements }),
            )),
            ..function.clone()
        }
    }

    pub(super) fn generator_machine(&mut self, block: &BlockNode) -> Option<MachineParts> {
        // The state parameter and the machine's temps are placeholders, so the
        // printer allocates `_a`.. for the temps first and the state parameter
        // after them, as tsc does.
        let state = self.temp_ident_text();
        let mut ctx = MachineCtx::new(&state);
        self.machine_statements(block, &mut ctx)?;
        let range = block.range();
        let declarations = ctx.declarations.clone();
        let hoisted = ctx.hoisted.clone();
        let temps = ctx.temps.clone();
        if ctx.segments.len() == 1 {
            return Some((declarations, hoisted, state, temps, ctx.segments.pop()?));
        }
        let state_expr = self.ident_expr(&state);
        let label_name = self.ident("label");
        let label = self.member_expr(&state_expr, MemberProperty::Named(label_name), range);
        let mut cases = Vec::new();
        for (index, segment) in ctx.segments.into_iter().enumerate() {
            let test = self.number_expr(&index.to_string());
            cases.push(self.node(
                range,
                SwitchCase {
                    test: Some(Box::new(test)),
                    consequent: segment,
                },
            ));
        }
        let switch = self.syn_node(
            range,
            Statement::Switch(SwitchStatement {
                discriminant: Box::new(label),
                cases,
            }),
        );
        Some((ctx.declarations, hoisted, state, temps, vec![switch]))
    }

    /// Rewrites the block's statements into machine segments. Evaluation
    /// order is preserved by materializing already-computed sibling values
    /// into temps before a suspending sibling splits the segment.
    pub(super) fn machine_statements(
        &mut self,
        block: &BlockNode,
        ctx: &mut MachineCtx,
    ) -> Option<()> {
        if statements_contain_await(&block.data().statements) {
            // A leaked await means a conversion hole upstream; refusing
            // keeps the failure mode a wrong-but-valid generator instead
            // of `await` inside a plain function.
            return None;
        }
        let range = block.range();
        for statement in &block.data().statements {
            if ctx.terminated {
                return None;
            }
            self.machine_statement(statement, range, ctx)?;
        }
        if !ctx.terminated {
            let sentinel = self.return_sentinel(range);
            let ret = self.machine_return(sentinel, range);
            ctx.push(ret);
        }
        Some(())
    }

    /// Emits one expression as a statement, splitting any suspension. A
    /// comma sequence flattens only when it suspends: a clean sequence
    /// keeps its commas, as the downleveled for-of init prints them.
    pub(super) fn machine_emit_expression(
        &mut self,
        expression: &Expr,
        ctx: &mut MachineCtx,
    ) -> Option<()> {
        let range = expression.range();
        if !contains_yield(expression) {
            ctx.push(self.node(
                range,
                Statement::Expression(ExpressionStatement {
                    expression: Box::new(expression.clone()),
                }),
            ));
            return Some(());
        }
        if let Expression::Sequence(sequence) = expression.data() {
            for element in &sequence.expressions {
                self.machine_emit_expression(element, ctx)?;
            }
            return Some(());
        }
        let value = self.eval(expression, ctx)?;
        ctx.push(self.syn_node(
            range,
            Statement::Expression(ExpressionStatement {
                expression: Box::new(value),
            }),
        ));
        Some(())
    }

    /// Lowers an if-statement into the machine. A test-only suspension
    /// reassembles inline with no labels; a suspending branch builds the
    /// labeled shape: a negated-test break to the else label, the
    /// consequent (splitting naturally), a break to the end label, the
    /// alternate under the else label, an explicit end-label assignment
    /// marking the join fallthrough, and the end label itself. Labels
    /// number positionally: consequent resumes, else, alternate resumes,
    /// end.
    pub(super) fn machine_emit_if(
        &mut self,
        statement: &Stmt,
        if_statement: &IfStatement,
        ctx: &mut MachineCtx,
    ) -> Option<()> {
        let range = statement.range();
        let cons_block = block_statements(&if_statement.consequent)?;
        // A missing alternate is the empty else: fallthrough. Refusing
        // the whole generator over `if (c) { ... }` with no else clause
        // rejects one of the most common statement shapes.
        let alt_block: &[Stmt] = match if_statement.alternate.as_deref() {
            Some(alternate) => block_statements(alternate)?,
            None => &[],
        };
        if !branch_is_simple(cons_block) || !branch_is_simple(alt_block) {
            return None;
        }
        let cons_resumes = count_branch_yields(cons_block);
        let alt_resumes = count_branch_yields(alt_block);

        if cons_resumes == 0
            && alt_resumes == 0
            && !statements_contain_return(cons_block)
            && !statements_contain_return(alt_block)
        {
            // Inline reassembly: only the test can suspend.
            if !contains_yield(&if_statement.test) {
                ctx.push(statement.clone());
                return Some(());
            }
            let test = self.eval(&if_statement.test, ctx)?;
            let rebuilt = self.node(
                range,
                Statement::If(IfStatement {
                    test: Box::new(test),
                    consequent: if_statement.consequent.clone(),
                    alternate: if_statement.alternate.clone(),
                }),
            );
            ctx.push(rebuilt);
            return Some(());
        }
        if contains_yield(&if_statement.test) || ctx.terminated {
            return None;
        }
        let base = ctx.segments.len() as u32;
        let negated = self.node(
            if_statement.test.range(),
            Expression::Unary(UnaryExpression {
                operator: UnaryOperator::Not,
                argument: Box::new(if_statement.test.as_ref().clone()),
            }),
        );
        let else_label = base + cons_resumes;
        let end_label = else_label + 1 + alt_resumes;

        let jump = self.break_to(else_label, range);
        let guard = self.node(
            range,
            Statement::If(IfStatement {
                test: Box::new(negated),
                consequent: Box::new(jump),
                alternate: None,
            }),
        );
        ctx.push(guard);

        self.machine_emit_branch(cons_block, ctx)?;
        let cons_break = self.break_to(end_label, range);
        ctx.push(cons_break);
        ctx.segments.push(Vec::new());
        debug_assert_eq!(ctx.segments.len() as u32 - 1, else_label);
        self.machine_emit_branch(alt_block, ctx)?;
        let state = ctx.state.clone();
        let mark = self.label_assignment(end_label, &state, range);
        ctx.push(mark);

        ctx.segments.push(Vec::new());
        debug_assert_eq!(ctx.segments.len() as u32 - 1, end_label);
        Some(())
    }
    pub(super) fn machine_emit_labeled(
        &mut self,
        statement: &Stmt,
        body: &Stmt,
        ctx: &mut MachineCtx,
    ) -> Option<()> {
        let label_name = match statement.data() {
            Statement::Labeled(labeled) => self.identifier_name(&labeled.label)?,
            _ => return None,
        };
        match body.data() {
            Statement::While(while_statement) => {
                let body_block = block_statements(&while_statement.body)?;
                if count_yields(&while_statement.test) == 0
                    && count_branch_yields(body_block) == 0
                    && !statements_contain_return(body_block)
                {
                    // Clean loops stay inline, label attached.
                    for rewritten in self.machine_prepare_verbatim(statement, ctx)? {
                        ctx.push(rewritten);
                    }
                    return Some(());
                }
                self.machine_emit_while(body, while_statement, Some(&label_name), ctx)
            }
            Statement::DoWhile(do_statement) => {
                let body_block = block_statements(&do_statement.body)?;
                if count_yields(&do_statement.test) == 0
                    && count_branch_yields(body_block) == 0
                    && !statements_contain_return(body_block)
                {
                    for rewritten in self.machine_prepare_verbatim(statement, ctx)? {
                        ctx.push(rewritten);
                    }
                    return Some(());
                }
                self.machine_emit_do(body, do_statement, Some(&label_name), ctx)
            }
            Statement::For(for_statement) => {
                let body_block = block_statements(&for_statement.body)?;
                if for_clauses_are_clean(for_statement)
                    && count_branch_yields(body_block) == 0
                    && !statements_contain_return(body_block)
                {
                    let rebuilt =
                        self.inline_for_with_hoist(statement.range(), for_statement, ctx)?;
                    let rebuilt = self.node(
                        statement.range(),
                        Statement::Labeled(LabeledStatement {
                            label: match statement.data() {
                                Statement::Labeled(labeled) => labeled.label.clone(),
                                _ => return None,
                            },
                            body: Box::new(rebuilt),
                        }),
                    );
                    let rebuilt = self.machine_clean_jumps(rebuilt, ctx)?;
                    ctx.push(rebuilt);
                    return Some(());
                }
                self.machine_emit_for(body, for_statement, Some(&label_name), ctx)
            }
            _ => None,
        }
    }

    /// Lowers a while-loop into the machine. Clean loops stay inline;
    /// suspending ones build the labeled shape: the loop head holds the
    /// guard (after a suspending test resumes), `if (!test) return
    /// [3 /*break*/, exit];`, the body translates continue to a head jump
    /// and break to an exit jump, the body's completion loops back to the
    /// head, and the exit label continues the machine.
    pub(super) fn machine_emit_while(
        &mut self,
        statement: &Stmt,
        while_statement: &WhileStatement,
        label: Option<&str>,
        ctx: &mut MachineCtx,
    ) -> Option<()> {
        let range = statement.range();
        let body_block = block_statements(&while_statement.body)?;
        let test_resumes = count_yields(&while_statement.test);
        let body_resumes = count_branch_yields(body_block);
        if test_resumes == 0 && body_resumes == 0 && !statements_contain_return(body_block) {
            for rewritten in self.machine_prepare_verbatim(statement, ctx)? {
                ctx.push(rewritten);
            }
            return Some(());
        }
        if ctx.terminated {
            return None;
        }
        let head = ctx.segments.len() as u32 - 1;
        let exit_label = head + test_resumes + body_resumes + 1;
        if let Some(name) = label {
            ctx.loop_jumps.push((name.to_owned(), head, exit_label));
        }

        let test = self.eval(&while_statement.test, ctx)?;
        let negated = self.node(
            while_statement.test.range(),
            Expression::Unary(UnaryExpression {
                operator: UnaryOperator::Not,
                argument: Box::new(test),
            }),
        );
        let jump = self.break_to(exit_label, range);
        let guard = self.node(
            range,
            Statement::If(IfStatement {
                test: Box::new(negated),
                consequent: Box::new(jump),
                alternate: None,
            }),
        );
        ctx.push(guard);

        self.machine_emit_loop_body(body_block, head, exit_label, ctx)?;
        let body_terminated = ctx
            .segments
            .last()
            .and_then(|segment| segment.last())
            .is_some_and(|statement| matches!(statement.data(), Statement::Return(_)));
        if !body_terminated {
            let loop_back = self.break_to(head, range);
            ctx.push(loop_back);
        }

        ctx.segments.push(Vec::new());
        debug_assert_eq!(ctx.segments.len() as u32 - 1, exit_label);
        Some(())
    }

    /// Lowers a do-while loop into the machine. Clean loops stay inline.
    /// The body starts at the head; its completion marks the test label
    /// (a suspending test resumes into the guard), the guard is POSITIVE
    /// (`if (test) return [3 /*break*/, head];`) because the loop-back is
    /// the taken branch, and continue jumps to the test label rather than
    /// the head — JS do-while semantics.
    pub(super) fn machine_emit_do(
        &mut self,
        statement: &Stmt,
        do_statement: &DoWhileStatement,
        label: Option<&str>,
        ctx: &mut MachineCtx,
    ) -> Option<()> {
        let range = statement.range();
        let body_block = block_statements(&do_statement.body)?;
        let test_resumes = count_yields(&do_statement.test);
        let body_resumes = count_branch_yields(body_block);
        if test_resumes == 0 && body_resumes == 0 && !statements_contain_return(body_block) {
            for rewritten in self.machine_prepare_verbatim(statement, ctx)? {
                ctx.push(rewritten);
            }
            return Some(());
        }
        if ctx.terminated {
            return None;
        }
        let head = ctx.segments.len() as u32 - 1;
        let test_label = head + body_resumes + 1;
        let exit_label = test_label + test_resumes + 1;
        if let Some(name) = label {
            ctx.loop_jumps
                .push((name.to_owned(), test_label, exit_label));
        }

        self.machine_emit_loop_body(body_block, test_label, exit_label, ctx)?;
        let body_terminated = ctx
            .segments
            .last()
            .and_then(|segment| segment.last())
            .is_some_and(|statement| matches!(statement.data(), Statement::Return(_)));
        if !body_terminated {
            let state = ctx.state.clone();
            let mark = self.label_assignment(test_label, &state, range);
            ctx.push(mark);
        }

        ctx.segments.push(Vec::new());
        debug_assert_eq!(ctx.segments.len() as u32 - 1, test_label);
        let test = self.eval(&do_statement.test, ctx)?;

        // Positive guard: the loop-back is the taken branch. Re-mint the
        // test so a clean authored condition still hugs the head line.
        let guard_test = self.node(do_statement.test.range(), test.data().clone());
        let jump = self.break_to(head, range);
        let guard = self.node(
            range,
            Statement::If(IfStatement {
                test: Box::new(guard_test),
                consequent: Box::new(jump),
                alternate: None,
            }),
        );
        ctx.push(guard);
        let state = ctx.state.clone();
        let mark = self.label_assignment(exit_label, &state, range);
        ctx.push(mark);

        ctx.segments.push(Vec::new());
        debug_assert_eq!(ctx.segments.len() as u32 - 1, exit_label);
        Some(())
    }

    /// A clean for-loop whose head declares `var`s keeps tsc's shape: the
    /// declarations hoist to the machine's var section and the head keeps
    /// only an assignment initializer (`for (c = x; ...)`), or nothing.
    pub(super) fn inline_for_with_hoist(
        &mut self,
        range: TextRange,
        for_statement: &ForStatement,
        ctx: &mut MachineCtx,
    ) -> Option<Stmt> {
        let initializer = match &for_statement.initializer {
            Some(ForInitializer::Variable(declaration)) => {
                if declaration.declarations.len() != 1 {
                    return None;
                }
                let declarator = &declaration.declarations[0];
                let BindingPattern::Identifier(name) = declarator.data().binding.data() else {
                    return None;
                };
                let name = name.clone();
                ctx.hoisted.push(name.clone());
                match &declarator.data().initializer {
                    Some(initializer) => {
                        let assign = self.assign_statement(
                            &name,
                            initializer.as_ref().clone(),
                            initializer.range(),
                        );
                        let expression = match assign.data() {
                            Statement::Expression(expression) => expression.expression.clone(),
                            _ => return None,
                        };
                        Some(ForInitializer::Expression(expression))
                    }
                    None => None,
                }
            }
            other => other.clone(),
        };
        Some(self.node(
            range,
            Statement::For(ForStatement {
                initializer,
                test: for_statement.test.clone(),
                update: for_statement.update.clone(),
                body: for_statement.body.clone(),
            }),
        ))
    }

    /// Lowers a for-loop into the machine. The initializer runs at the
    /// head, the test label follows it (a suspending test resumes into the
    /// guard), the negated guard exits to the exit label, the body runs
    /// with continue targeting the update label (JS for semantics), the
    /// update label holds the increment and loops back to the test label,
    /// and the exit label continues the machine. Clean loops stay inline.
    pub(super) fn machine_emit_for(
        &mut self,
        statement: &Stmt,
        for_statement: &ForStatement,
        label: Option<&str>,
        ctx: &mut MachineCtx,
    ) -> Option<()> {
        let range = statement.range();
        let body_block = block_statements(&for_statement.body)?;
        if for_clauses_are_clean(for_statement)
            && count_branch_yields(body_block) == 0
            && !statements_contain_return(body_block)
        {
            let rebuilt = self.inline_for_with_hoist(range, for_statement, ctx)?;
            let rebuilt = self.machine_clean_jumps(rebuilt, ctx)?;
            ctx.push(rebuilt);
            return Some(());
        }
        let Some(test) = for_statement.test.as_deref() else {
            // No test clause: the machine shape is not specced here.
            return None;
        };
        if ctx.terminated {
            return None;
        }
        let init_resumes = match &for_statement.initializer {
            Some(ForInitializer::Expression(expression)) => count_yields(expression),
            Some(ForInitializer::Variable(declaration)) => declaration
                .declarations
                .iter()
                .map(|declarator| {
                    declarator
                        .data()
                        .initializer
                        .as_deref()
                        .map_or(0, count_yields)
                })
                .sum(),
            None => 0,
        };
        let test_resumes = count_yields(test);
        let update_resumes = for_statement.update.as_deref().map_or(0, count_yields);
        let body_resumes = count_branch_yields(body_block);
        let head = ctx.segments.len() as u32 - 1;
        let test_label = head + init_resumes + 1;
        let guard_label = test_label + test_resumes;
        let update_label = guard_label + body_resumes + 1;
        let exit_label = update_label + update_resumes + 1;
        if let Some(name) = label {
            ctx.loop_jumps
                .push((name.to_owned(), update_label, exit_label));
        }

        match &for_statement.initializer {
            Some(ForInitializer::Variable(declaration)) if init_resumes > 0 => {
                let wrapper = self.node(
                    range,
                    Statement::Variable(VariableDeclaration {
                        range: declaration.range,
                        kind: declaration.kind,
                        declarations: declaration.declarations.clone(),
                    }),
                );
                self.machine_emit_branch(std::slice::from_ref(&wrapper), ctx)?;
            }
            Some(ForInitializer::Variable(declaration)) => {
                let mut parts = Vec::new();
                for declarator in &declaration.declarations {
                    let BindingPattern::Identifier(name) = declarator.data().binding.data() else {
                        return None;
                    };
                    let name = name.clone();
                    ctx.hoisted.push(name.clone());
                    if let Some(initializer) = &declarator.data().initializer {
                        parts.push(self.assignment_expression(
                            &name,
                            initializer.as_ref().clone(),
                            declarator.range(),
                        ));
                    }
                }
                if let Some(joined) = self.sequence_expression(parts, range) {
                    ctx.push(self.node(
                        range,
                        Statement::Expression(ExpressionStatement {
                            expression: Box::new(joined),
                        }),
                    ));
                }
            }
            Some(ForInitializer::Expression(expression)) => {
                self.machine_emit_expression(expression, ctx)?;
            }
            None => {}
        }
        let state = ctx.state.clone();
        let mark = self.label_assignment(test_label, &state, range);
        ctx.push(mark);

        ctx.segments.push(Vec::new());
        debug_assert_eq!(ctx.segments.len() as u32 - 1, test_label);
        let evaluated = self.eval(test, ctx)?;
        let negated = self.node(
            test.range(),
            Expression::Unary(UnaryExpression {
                operator: UnaryOperator::Not,
                argument: Box::new(evaluated),
            }),
        );
        let jump = self.break_to(exit_label, range);
        let guard = self.node(
            range,
            Statement::If(IfStatement {
                test: Box::new(negated),
                consequent: Box::new(jump),
                alternate: None,
            }),
        );
        ctx.push(guard);

        self.machine_emit_loop_body(body_block, update_label, exit_label, ctx)?;
        let body_terminated = ctx
            .segments
            .last()
            .and_then(|segment| segment.last())
            .is_some_and(|statement| matches!(statement.data(), Statement::Return(_)));
        if !body_terminated {
            let state = ctx.state.clone();
            let mark = self.label_assignment(update_label, &state, range);
            ctx.push(mark);
        }

        ctx.segments.push(Vec::new());
        debug_assert_eq!(ctx.segments.len() as u32 - 1, update_label);
        if let Some(update) = for_statement.update.as_deref() {
            self.machine_emit_expression(update, ctx)?;
        }
        let back = self.break_to(test_label, range);
        ctx.push(back);

        ctx.segments.push(Vec::new());
        debug_assert_eq!(ctx.segments.len() as u32 - 1, exit_label);
        Some(())
    }
}
