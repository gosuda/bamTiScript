use super::*;

impl<'a> Rewriter<'a> {
    /// Lowers a switch-statement into the machine. A clean switch stays
    /// inline; a suspending discriminant with clean members reassembles
    /// inline around the resumed value. Otherwise the machine form: the
    /// discriminant is held in a temp, body labels run in source case
    /// order after the dispatch phases, clean tests join the head's
    /// dispatch switch, each suspending test closes it and yields and its
    /// resume opens the next holding the sent comparison plus later clean
    /// tests, and the chain falls through to the default body's label or
    /// the end. Bodies run at their labels; break jumps to the end and a
    /// break-less body marks the next body's label.
    pub(super) fn machine_emit_switch(
        &mut self,
        statement: &Stmt,
        switch_statement: &SwitchStatement,
        ctx: &mut MachineCtx,
    ) -> Option<()> {
        let range = statement.range();
        let case_test_suspends =
            |case: &SwitchCaseNode| case.data().test.as_deref().is_some_and(contains_yield);
        let case_body_resumes =
            |case: &SwitchCaseNode| count_branch_yields(&case.data().consequent);
        let disc_suspends = contains_yield(&switch_statement.discriminant);
        let any_test = switch_statement.cases.iter().any(case_test_suspends);
        let any_body = switch_statement
            .cases
            .iter()
            .any(|case| case_body_resumes(case) > 0);
        let any_return = switch_statement
            .cases
            .iter()
            .any(|case| statements_contain_return(&case.data().consequent));
        if !disc_suspends && !any_test && !any_body && !any_return {
            for rewritten in self.machine_prepare_verbatim(statement, ctx)? {
                ctx.push(rewritten);
            }
            return Some(());
        }
        if disc_suspends && !any_test && !any_body && !any_return {
            // Only the discriminant suspends: reassemble inline around
            // the resumed value, cases cloned.
            let discriminant = self.eval(&switch_statement.discriminant, ctx)?;
            let rebuilt = self.node(
                range,
                Statement::Switch(SwitchStatement {
                    discriminant: Box::new(discriminant),
                    cases: switch_statement.cases.clone(),
                }),
            );
            ctx.push(rebuilt);
            return Some(());
        }
        if disc_suspends {
            // A suspending discriminant alongside suspending members is
            // beyond this slice.
            return None;
        }
        for case in &switch_statement.cases {
            if !case.data().consequent.iter().all(|statement| {
                matches!(
                    statement.data(),
                    Statement::Expression(_)
                        | Statement::Variable(_)
                        | Statement::Break(_)
                        | Statement::Empty
                )
            }) {
                return None;
            }
        }
        if ctx.terminated {
            return None;
        }

        let head = ctx.segments.len() as u32 - 1;
        // One resume segment per yield node, not per suspending case: a
        // case test like `(yield a) + (yield b)` splits twice, and a
        // case-count under-count skews every dispatch target past it.
        let suspending_tests = switch_statement
            .cases
            .iter()
            .map(|case| case.data().test.as_deref().map_or(0, count_yields))
            .sum::<u32>();
        // Each suspending test's yield lands in the current segment and
        // its resume opens one new segment, so the dispatch phases span
        // head..head+suspending_tests and bodies start after.
        let mut cursor = head + 1 + suspending_tests;
        let mut body_labels = Vec::new();
        for case in &switch_statement.cases {
            body_labels.push(cursor);
            // A body occupies its own label plus one per resume phase
            // inside it; the next body starts after all of them.
            let resumes = case_body_resumes(case);
            cursor += resumes + 1;
        }
        let end_label = cursor;
        let default_label = switch_statement
            .cases
            .iter()
            .position(|case| case.data().test.is_none())
            .map(|index| body_labels[index]);

        // The discriminant is always held in a temp in machine form.
        let bank_range = self.bank.intern("switch");
        let disc_temp = self.materialize(
            switch_statement.discriminant.as_ref().clone(),
            ctx,
            bank_range,
        )?;

        // Dispatch chain.
        let mut clean_entries: Vec<(Expr, u32)> = Vec::new();
        let mut sent_entry: Option<(Expr, u32)> = None;
        for (index, case) in switch_statement.cases.iter().enumerate() {
            let target = body_labels[index];
            match case.data().test.as_deref() {
                Some(test) if contains_yield(test) => {
                    let dispatch = self.push_dispatch_switch(
                        &disc_temp,
                        &clean_entries,
                        sent_entry.take(),
                        range,
                    )?;
                    if let Some(dispatch) = dispatch {
                        ctx.push(dispatch);
                    }
                    clean_entries.clear();
                    // eval splits the suspension (`return [4, arg];`),
                    // opens the resume segment, and returns the resumed
                    // value — the sent comparison's test in the next phase.
                    let resumed = self.eval(test, ctx)?;
                    sent_entry = Some((resumed, target));
                }
                Some(test) => clean_entries.push((test.clone(), target)),
                None => {}
            }
        }
        let dispatch = self.push_dispatch_switch(&disc_temp, &clean_entries, sent_entry, range)?;
        if let Some(dispatch) = dispatch {
            ctx.push(dispatch);
        }
        let fallthrough_target = default_label.unwrap_or(end_label);
        let fallthrough = self.break_to(fallthrough_target, range);
        ctx.push(fallthrough);

        // Bodies at their labels, in source order.
        for (index, case) in switch_statement.cases.iter().enumerate() {
            let label = body_labels[index];
            ctx.segments.push(Vec::new());
            debug_assert_eq!(ctx.segments.len() as u32 - 1, label);
            self.machine_emit_switch_body(
                &case.data().consequent,
                end_label,
                index,
                &body_labels,
                case.range(),
                ctx,
            )?;
        }

        ctx.segments.push(Vec::new());
        debug_assert_eq!(ctx.segments.len() as u32 - 1, end_label);
        Some(())
    }

    /// The dispatch mini-switch: one inline jump case per clean entry, the
    /// sent comparison first when a suspending test just resumed. Tests
    /// carry bank-interned ranges so the printer's inline rule fires.
    pub(super) fn push_dispatch_switch(
        &mut self,
        disc_temp: &Expr,
        clean_entries: &[(Expr, u32)],
        sent_entry: Option<(Expr, u32)>,
        range: TextRange,
    ) -> Option<Option<Stmt>> {
        if clean_entries.is_empty() && sent_entry.is_none() {
            return Some(None);
        }
        let mut cases = Vec::new();
        if let Some((sent, target)) = sent_entry {
            // Re-mint with a bank range so the printer's inline rule
            // fires for the comparison case.
            let bank = self.bank.intern("sent");
            let minted = self.node(bank, sent.data().clone());
            let jump = self.break_to(target, range);
            let case = self.node(
                range,
                SwitchCase {
                    test: Some(Box::new(minted)),
                    consequent: vec![jump],
                },
            );
            cases.push(case);
        }
        for (test, target) in clean_entries {
            let bank = self.bank.intern("case");
            let minted = self.node(bank, test.data().clone());
            let jump = self.break_to(*target, range);
            let case = self.node(
                range,
                SwitchCase {
                    test: Some(Box::new(minted)),
                    consequent: vec![jump],
                },
            );
            cases.push(case);
        }
        let switch = self.syn_node(
            range,
            Statement::Switch(SwitchStatement {
                discriminant: Box::new(disc_temp.clone()),
                cases,
            }),
        );
        Some(Some(switch))
    }

    /// One case body: statements flow through the branch emitter, break
    /// jumps to the end, and a body ending without a break marks the next
    /// body's label (switch fallthrough).
    pub(super) fn machine_emit_switch_body(
        &mut self,
        statements: &[Stmt],
        end_label: u32,
        index: usize,
        body_labels: &[u32],
        case_range: TextRange,
        ctx: &mut MachineCtx,
    ) -> Option<()> {
        let mut fell_through = true;
        for statement in statements {
            match statement.data() {
                Statement::Break(_) => {
                    let bank_range = self.bank.intern("break");
                    let out = self.break_to(end_label, bank_range);
                    ctx.push(out);
                    fell_through = false;
                }
                Statement::Empty => {}
                Statement::Expression(_) | Statement::Variable(_) => {
                    self.machine_emit_branch(std::slice::from_ref(statement), ctx)?;
                }
                _ => return None,
            }
        }
        if fell_through {
            let next = body_labels.get(index + 1).copied().unwrap_or(end_label);
            let state = ctx.state.clone();
            let mark = self.label_assignment(next, &state, case_range);
            ctx.push(mark);
        }
        Some(())
    }

    /// Emits loop-body statements, translating continue/break jumps and
    /// single-jump if-guards; other statements flow through the shared
    /// branch emitter. Translated jumps carry bank ranges so authored
    /// same-line detection cannot claim them.
    pub(super) fn machine_emit_loop_body(
        &mut self,
        statements: &[Stmt],
        head: u32,
        exit: u32,
        ctx: &mut MachineCtx,
    ) -> Option<()> {
        for statement in statements {
            match statement.data() {
                Statement::Continue(jump) => {
                    self.jump_label_matches(&jump.label, ctx)?;
                    let target = self.jump_target(&jump.label, true, head, ctx);
                    let bank_range = self.bank.intern("continue");
                    let back = self.break_to(target, bank_range);
                    ctx.push(back);
                }
                Statement::Break(jump) => {
                    self.jump_label_matches(&jump.label, ctx)?;
                    let target = self.jump_target(&jump.label, false, exit, ctx);
                    let bank_range = self.bank.intern("break");
                    let out = self.break_to(target, bank_range);
                    ctx.push(out);
                }
                Statement::If(if_statement) if if_statement.alternate.is_none() => {
                    self.machine_emit_jump_guard(if_statement, head, exit, ctx)?;
                }
                Statement::Expression(_) | Statement::Variable(_) => {
                    self.machine_emit_branch(std::slice::from_ref(statement), ctx)?;
                }
                _ => return None,
            }
        }
        Some(())
    }

    /// `if (cond) continue|break;` — rewrites the jump into a labeled
    /// break with the body on its own line.
    pub(super) fn machine_emit_jump_guard(
        &mut self,
        if_statement: &IfStatement,
        head: u32,
        exit: u32,
        ctx: &mut MachineCtx,
    ) -> Option<()> {
        if contains_yield(&if_statement.test) {
            return None;
        }
        let branch: &[Stmt] = match if_statement.consequent.data() {
            Statement::Block(block) => &block.data().statements,
            _ => std::slice::from_ref(&if_statement.consequent),
        };
        if branch.len() != 1
            || !matches!(
                branch[0].data(),
                Statement::Continue(_) | Statement::Break(_)
            )
        {
            return None;
        }
        let bank_range = self.bank.intern("jump");
        let jump = match branch[0].data() {
            Statement::Continue(j) => {
                self.jump_label_matches(&j.label, ctx)?;
                self.break_to(head, bank_range)
            }
            Statement::Break(j) => {
                self.jump_label_matches(&j.label, ctx)?;
                self.break_to(exit, bank_range)
            }
            _ => return None,
        };
        let rebuilt = self.node(
            if_statement.consequent.range(),
            Statement::If(IfStatement {
                test: Box::new(if_statement.test.as_ref().clone()),
                consequent: Box::new(jump),
                alternate: None,
            }),
        );
        ctx.push(rebuilt);
        Some(())
    }

    /// A labeled jump must target an enclosing loop of this machine.
    pub(super) fn jump_label_matches(
        &self,
        label: &Option<IdentifierNode>,
        ctx: &MachineCtx,
    ) -> Option<()> {
        match label {
            None => Some(()),
            Some(label) => {
                let name = self.identifier_name(label)?;
                if ctx.loop_labels.iter().any(|candidate| candidate == &name) {
                    Some(())
                } else {
                    None
                }
            }
        }
    }

    /// A labeled jump targets the loop its label names; an unlabeled one
    /// targets the innermost loop's own head or exit.
    pub(super) fn jump_target(
        &self,
        label: &Option<IdentifierNode>,
        is_continue: bool,
        innermost: u32,
        ctx: &MachineCtx,
    ) -> u32 {
        let Some(label) = label else {
            return innermost;
        };
        let Some(name) = self.identifier_name(label) else {
            return innermost;
        };
        ctx.loop_jumps
            .iter()
            .rev()
            .find(|(candidate, _, _)| candidate == &name)
            .map_or(innermost, |(_, continue_target, break_target)| {
                if is_continue {
                    *continue_target
                } else {
                    *break_target
                }
            })
    }
    pub(super) fn machine_emit_branch(
        &mut self,
        statements: &[Stmt],
        ctx: &mut MachineCtx,
    ) -> Option<()> {
        for statement in statements {
            match statement.data() {
                Statement::Expression(expression) => {
                    self.machine_emit_expression(&expression.expression, ctx)?;
                }
                Statement::Variable(declaration) if declaration.kind == VariableKind::Var => {
                    for declarator in &declaration.declarations {
                        let BindingPattern::Identifier(name) = declarator.data().binding.data()
                        else {
                            return None;
                        };
                        let name = name.clone();
                        ctx.hoisted.push(name.clone());
                        if let Some(initializer) = &declarator.data().initializer {
                            let value = if contains_yield(initializer) {
                                self.eval(initializer, ctx)?
                            } else {
                                initializer.as_ref().clone()
                            };
                            let assign = self.assign_statement(&name, value, statement.range());
                            ctx.push(assign);
                        }
                    }
                }
                _ => return None,
            }
        }
        Some(())
    }

    /// `return [3 /*break*/, label];`
    pub(super) fn break_to(&mut self, label: u32, range: TextRange) -> Stmt {
        let sentinel = self.number_expr("3 /*break*/");
        let target = self.number_expr(&label.to_string());
        let array = self.array_literal(vec![sentinel, target], range);
        self.machine_return(array, range)
    }

    /// `<state>.label = <label>;`
    pub(super) fn label_assignment(&mut self, label: u32, state: &str, range: TextRange) -> Stmt {
        let state_ident = self.ident(state);
        let label_name = self.ident("label");
        let object = self.node(state_ident.range(), Expression::Identifier(state_ident));
        let left = self.node(
            range,
            AssignmentTarget::Member(AssignmentMemberTarget {
                object: Box::new(object),
                property: MemberProperty::Named(label_name),
            }),
        );
        let value = self.number_expr(&label.to_string());
        let assign = self.node(
            range,
            Expression::Assignment(AssignmentExpression {
                operator: AssignmentOperator::Assign,
                left,
                right: Box::new(value),
            }),
        );
        self.syn_node(
            range,
            Statement::Expression(ExpressionStatement {
                expression: Box::new(assign),
            }),
        )
    }

    /// Evaluates an expression for the machine: subexpressions evaluated
    /// before a suspension keep their values in temps, and the resume side
    /// reassembles the form with `<state>.sent()` at the suspension point.
    pub(super) fn eval(&mut self, expr: &Expr, ctx: &mut MachineCtx) -> Option<Expr> {
        if !contains_yield(expr) {
            return Some(expr.clone());
        }
        let range = expr.range();
        match expr.data() {
            Expression::Yield(yielded) => {
                if yielded.delegate {
                    return None;
                }
                // A bare `yield;` is the same protocol with void 0; refusing
                // the whole generator over the missing argument drops a
                // trivial, common shape.
                let void_argument = self.void_zero(expr.range());
                let argument = yielded
                    .argument
                    .as_ref()
                    .map_or(void_argument, |argument| argument.as_ref().clone());
                let evaluated = self.eval(&argument, ctx)?;
                let sentinel = self.number_expr("4 /*yield*/");
                let array = self.array_literal(vec![sentinel, evaluated], range);
                let terminator = self.machine_return(array, range);
                ctx.push(terminator);
                ctx.segments.push(Vec::new());
                Some(self.state_sent_call(&ctx.state, range))
            }
            Expression::Binary(binary) => {
                let left = self.eval_sibling(&binary.left, contains_yield(&binary.right), ctx)?;
                let left = self.paren_if_sent(left, range);
                let right = self.eval(&binary.right, ctx)?;
                let right = self.paren_if_sent(right, range);
                Some(self.node(
                    range,
                    Expression::Binary(BinaryExpression {
                        operator: binary.operator,
                        left: Box::new(left),
                        right: Box::new(right),
                    }),
                ))
            }
            Expression::Logical(logical) => self.machine_logical(logical, ctx, range),
            Expression::Conditional(conditional) => {
                self.machine_conditional(conditional, ctx, range)
            }
            Expression::Assignment(assignment) => {
                match assignment.left.data() {
                    AssignmentTarget::Member(member) => {
                        let base_suspends = contains_yield(&member.object)
                            || matches!(&member.property, MemberProperty::Computed(key) if contains_yield(key));
                        if base_suspends {
                            return None;
                        }
                    }
                    // Pattern and invalid targets are beyond this slice.
                    AssignmentTarget::Object(_)
                    | AssignmentTarget::Array(_)
                    | AssignmentTarget::Missing(_)
                    | AssignmentTarget::Invalid(_) => return None,
                    AssignmentTarget::Identifier(_) => {}
                }
                let right = self.eval(&assignment.right, ctx)?;
                Some(self.node(
                    range,
                    Expression::Assignment(AssignmentExpression {
                        operator: assignment.operator,
                        left: assignment.left.clone(),
                        right: Box::new(right),
                    }),
                ))
            }
            Expression::Unary(unary) => {
                let argument = self.eval(&unary.argument, ctx)?;
                Some(self.node(
                    range,
                    Expression::Unary(UnaryExpression {
                        operator: unary.operator,
                        argument: Box::new(argument),
                    }),
                ))
            }
            Expression::Parenthesized(inner) => {
                let value = self.eval(inner, ctx)?;
                Some(self.node(range, Expression::Parenthesized(Box::new(value))))
            }
            Expression::As(cast) => {
                let value = self.eval(&cast.expression, ctx)?;
                Some(self.node(
                    range,
                    Expression::As(AsExpression {
                        expression: Box::new(value),
                        type_node: cast.type_node.clone(),
                    }),
                ))
            }
            Expression::NonNull(non_null) => {
                let value = self.eval(&non_null.expression, ctx)?;
                Some(self.node(
                    range,
                    Expression::NonNull(NonNullExpression {
                        expression: Box::new(value),
                    }),
                ))
            }
            Expression::Sequence(sequence) => {
                let mut parts = Vec::new();
                for (index, element) in sequence.expressions.iter().enumerate() {
                    let later = sequence.expressions[index + 1..].iter().any(contains_yield);
                    parts.push(self.eval_sibling(element, later, ctx)?);
                }
                self.sequence_expression(parts, range)
            }
            Expression::Template(template) => {
                let mut expressions = Vec::new();
                for (index, expression) in template.expressions.iter().enumerate() {
                    let later = template.expressions[index + 1..].iter().any(contains_yield);
                    expressions.push(self.eval_sibling(expression, later, ctx)?);
                }
                Some(self.node(
                    range,
                    Expression::Template(TemplateLiteral {
                        elements: template.elements.clone(),
                        expressions,
                    }),
                ))
            }
            Expression::Array(array) => self.eval_array(array, ctx, range),
            Expression::Object(object) => self.eval_object(object, ctx, range),
            Expression::Member(member) => {
                let key_suspends = matches!(&member.property, MemberProperty::Computed(key) if contains_yield(key));
                let object_expr = if contains_yield(&member.object) {
                    let value = self.eval(&member.object, ctx)?;
                    self.paren_if_sent(value, range)
                } else if key_suspends {
                    let value = member.object.as_ref().clone();
                    self.materialize(value, ctx, range)?
                } else {
                    member.object.as_ref().clone()
                };
                let property = match &member.property {
                    MemberProperty::Computed(key) if contains_yield(key) => {
                        MemberProperty::Computed(Box::new(self.eval(key, ctx)?))
                    }
                    other => other.clone(),
                };
                Some(self.node(
                    range,
                    Expression::Member(MemberExpression {
                        object: Box::new(object_expr),
                        property,
                        optional: member.optional,
                    }),
                ))
            }
            Expression::Call(call) => {
                let first_susp = call.arguments.iter().position(call_argument_suspends);
                let has_spread = call
                    .arguments
                    .iter()
                    .any(|argument| matches!(argument, CallArgument::Spread(_)));
                let Some(first_susp) = first_susp else {
                    // No suspending argument: a suspending callee reassembles
                    // inline; arguments pass through unchanged.
                    let callee = if contains_yield(&call.callee) {
                        let value = self.eval(&call.callee, ctx)?;
                        self.paren_if_sent(value, range)
                    } else {
                        call.callee.as_ref().clone()
                    };
                    let arguments = call.arguments.clone();
                    return Some(self.node(
                        range,
                        Expression::Call(CallExpression {
                            callee: Box::new(callee),
                            optional: call.optional,
                            type_arguments: call.type_arguments.clone(),
                            arguments,
                        }),
                    ));
                };
                if has_spread || contains_yield(&call.callee) {
                    return None;
                }
                // tsc's protocol for suspending arguments: the callee is
                // held in a temp — for a member callee the object is held
                // too, through a parenthesized temp assignment, and becomes
                // the apply receiver. Arguments before the suspension are
                // held in one temp array; resumption concats the rest.
                let (apply_callee, receiver) = match call.callee.data() {
                    Expression::Identifier(_) => {
                        let temp = self.materialize(call.callee.as_ref().clone(), ctx, range)?;
                        let void_zero = self.void_zero(range);
                        (temp, void_zero)
                    }
                    Expression::Member(member)
                        if !contains_yield(&member.object)
                            && !matches!(&member.property, MemberProperty::Computed(_)) =>
                    {
                        let (ident, assign) =
                            self.alloc_temp(member.object.as_ref().clone(), ctx, range)?;
                        let parenthesized =
                            self.node(range, Expression::Parenthesized(Box::new(assign)));
                        let member_expr = self.node(
                            range,
                            Expression::Member(MemberExpression {
                                object: Box::new(parenthesized),
                                property: member.property.clone(),
                                optional: member.optional,
                            }),
                        );
                        let temp = self.materialize(member_expr, ctx, range)?;
                        let reference = self.node(ident.range(), Expression::Identifier(ident));
                        (temp, reference)
                    }
                    _ => return None,
                };
                let prior_form = if first_susp > 0 {
                    let prior = call.arguments[..first_susp]
                        .iter()
                        .map(|argument| match argument {
                            CallArgument::Expression(value) => Some(value.as_ref().clone()),
                            _ => None,
                        })
                        .collect::<Option<Vec<_>>>()?;
                    let prior_array = self.array_literal(prior, range);
                    Some(self.materialize(prior_array, ctx, range)?)
                } else {
                    None
                };
                let mut rest = Vec::new();
                for (index, argument) in call.arguments.iter().skip(first_susp).enumerate() {
                    let offset = first_susp + index;
                    let later = call.arguments[offset + 1..]
                        .iter()
                        .any(call_argument_suspends);
                    match argument {
                        CallArgument::Expression(value) => {
                            let evaluated = self.eval_sibling(value, later, ctx)?;
                            rest.push(evaluated);
                        }
                        _ => return None,
                    }
                }
                let args_form = if let Some(temp) = prior_form {
                    let rest_array = self.array_literal(rest, range);
                    let concat = self.member_access(temp, "concat", range);
                    self.node(
                        range,
                        Expression::Call(CallExpression {
                            callee: Box::new(concat),
                            optional: false,
                            type_arguments: None,
                            arguments: vec![CallArgument::Expression(Box::new(rest_array))],
                        }),
                    )
                } else {
                    self.array_literal(rest, range)
                };
                let apply = self.member_access(apply_callee, "apply", range);
                Some(self.node(
                    range,
                    Expression::Call(CallExpression {
                        callee: Box::new(apply),
                        optional: false,
                        type_arguments: None,
                        arguments: vec![
                            CallArgument::Expression(Box::new(receiver)),
                            CallArgument::Expression(Box::new(args_form)),
                        ],
                    }),
                ))
            }
            Expression::New(new) => {
                if new.arguments.iter().any(call_argument_suspends) {
                    // The bind protocol for suspending `new` arguments is
                    // beyond this slice.
                    return None;
                }
                let callee = if contains_yield(&new.callee) {
                    let value = self.eval(&new.callee, ctx)?;
                    self.paren_if_sent(value, range)
                } else {
                    new.callee.as_ref().clone()
                };
                Some(self.node(
                    range,
                    Expression::New(NewExpression {
                        callee: Box::new(callee),
                        type_arguments: new.type_arguments.clone(),
                        arguments: new.arguments.clone(),
                    }),
                ))
            }
            Expression::Import(import) => {
                // Source operands run before the options suspend; a clean
                // source with side effects must materialize into a temp
                // ahead of the split, or its effects slip into the resume
                // segment and run after the suspension.
                let options_suspends = import.options.as_deref().is_some_and(contains_yield);
                let source = match self.eval(&import.source, ctx)? {
                    value if options_suspends => self.materialize(value, ctx, range)?,
                    value => value,
                };
                let options = match &import.options {
                    Some(options) if contains_yield(options) => {
                        Some(Box::new(self.eval(options, ctx)?))
                    }
                    other => other.clone(),
                };
                Some(self.node(
                    range,
                    Expression::Import(ImportExpression {
                        source: Box::new(source),
                        options,
                    }),
                ))
            }
            _ => None,
        }
    }

    /// Evaluates one sibling, materializing its value into a temp when a
    /// later sibling suspends across it.
    pub(super) fn eval_sibling(
        &mut self,
        expr: &Expr,
        later_suspends: bool,
        ctx: &mut MachineCtx,
    ) -> Option<Expr> {
        let value = self.eval(expr, ctx)?;
        if later_suspends {
            self.materialize(value, ctx, expr.range())
        } else {
            Some(value)
        }
    }

    /// Array literals split at the first suspending element: suspension at
    /// index 0 reassembles inline, a later suspension holds the evaluated
    /// prefix in a temp and resumes through `.concat`.
    pub(super) fn eval_array(
        &mut self,
        array: &ArrayLiteral,
        ctx: &mut MachineCtx,
        range: TextRange,
    ) -> Option<Expr> {
        let first = array.elements.iter().position(
            |element| matches!(element, ArrayElement::Expression(value) if contains_yield(value)),
        );
        let first = first?;
        let mut elements = Vec::new();
        for (index, element) in array.elements.iter().enumerate() {
            match element {
                ArrayElement::Expression(value) => {
                    let evaluated = if index < first {
                        self.eval(value, ctx)?
                    } else {
                        let later = array.elements[index + 1..]
                            .iter()
                            .any(|element| matches!(element, ArrayElement::Expression(value) if contains_yield(value)));
                        self.eval_sibling(value, later, ctx)?
                    };
                    elements.push(ArrayElement::Expression(Box::new(evaluated)));
                }
                ArrayElement::Spread(_) if contains_yield_array(array) => return None,
                other => elements.push(other.clone()),
            }
        }
        if first == 0 {
            return Some(self.node(range, Expression::Array(ArrayLiteral { elements })));
        }
        let prefix = array.elements[..first].to_vec();
        let prefix_literal = self.node(range, Expression::Array(ArrayLiteral { elements: prefix }));
        let temp = self.materialize(prefix_literal, ctx, range)?;
        let rest = elements
            .into_iter()
            .skip(first)
            .map(|element| match element {
                ArrayElement::Expression(value) => Some(*value),
                _ => None,
            })
            .collect::<Option<Vec<_>>>()?;
        let rest_array = self.array_literal(rest, range);
        let concat = self.member_access(temp, "concat", range);
        Some(self.node(
            range,
            Expression::Call(CallExpression {
                callee: Box::new(concat),
                optional: false,
                type_arguments: None,
                arguments: vec![CallArgument::Expression(Box::new(rest_array))],
            }),
        ))
    }

    /// Object literals hold the evaluated prefix in a temp and resume by
    /// assigning properties in order, ending with the temp.
    pub(super) fn eval_object(
        &mut self,
        object: &ObjectLiteral,
        ctx: &mut MachineCtx,
        range: TextRange,
    ) -> Option<Expr> {
        if !object.members.iter().all(|member| {
            matches!(member.data(), ObjectMember::Property(property) if !matches!(&property.name, PropertyName::Computed(_)))
        }) {
            return None;
        }
        let first = object
            .members
            .iter()
            .position(|member| {
                matches!(member.data(), ObjectMember::Property(property) if contains_yield(&property.value))
            })?;
        let prefix = object.members[..first].to_vec();
        let prefix_literal =
            self.node(range, Expression::Object(ObjectLiteral { members: prefix }));
        let temp = self.materialize(prefix_literal, ctx, range)?;
        let mut parts = Vec::new();
        for member in &object.members[first..] {
            let ObjectMember::Property(property) = member.data() else {
                return None;
            };
            let value = &property.value;
            let evaluated = self.eval(value, ctx)?;
            parts.push(self.temp_property_assign(&temp, property, evaluated, range)?);
        }
        parts.push(temp);
        self.sequence_expression(parts, range)
    }

    /// `<state>.sent()`
    pub(super) fn state_sent_call(&mut self, state: &str, range: TextRange) -> Expr {
        let state_expr = self.ident_expr(state);
        let sent_name = self.ident("sent");
        let sent = self.member_expr(&state_expr, MemberProperty::Named(sent_name), range);
        self.syn_node(
            range,
            Expression::Call(CallExpression {
                callee: Box::new(sent),
                optional: false,
                type_arguments: None,
                arguments: Vec::new(),
            }),
        )
    }

    /// Wraps a `<state>.sent()` call in parentheses at the positions tsc
    /// parenthesizes them: operands and member/new bases.
    pub(super) fn paren_if_sent(&mut self, expr: Expr, range: TextRange) -> Expr {
        let sent_range = self.bank.intern("sent");
        let is_sent = matches!(
            expr.data(),
            Expression::Call(call)
                if matches!(
                    call.callee.data(),
                    Expression::Member(member)
                        if matches!(&member.property, MemberProperty::Named(name)
                            if name.data().token().range() == sent_range)
                )
        );
        if is_sent {
            self.node(range, Expression::Parenthesized(Box::new(expr)))
        } else {
            expr
        }
    }

    pub(super) fn member_access(&mut self, object: Expr, property: &str, range: TextRange) -> Expr {
        let name = self.ident(property);
        self.node(
            range,
            Expression::Member(MemberExpression {
                object: Box::new(object),
                property: MemberProperty::Named(name),
                optional: false,
            }),
        )
    }

    pub(super) fn sequence_expression(
        &mut self,
        parts: Vec<Expr>,
        range: TextRange,
    ) -> Option<Expr> {
        if parts.len() < 2 {
            return None;
        }
        Some(self.node(
            range,
            Expression::Sequence(SequenceExpression { expressions: parts }),
        ))
    }

    /// `<temp>.<name> = <value>`
    pub(super) fn temp_property_assign(
        &mut self,
        temp: &Expr,
        property: &ObjectProperty,
        value: Expr,
        range: TextRange,
    ) -> Option<Expr> {
        let name = match &property.name {
            PropertyName::Identifier(name) => name.clone(),
            PropertyName::String(_) => {
                return None;
            }
            _ => return None,
        };
        let left = self.node(
            range,
            AssignmentTarget::Member(AssignmentMemberTarget {
                object: Box::new(temp.clone()),
                property: MemberProperty::Named(name),
            }),
        );
        Some(self.node(
            range,
            Expression::Assignment(AssignmentExpression {
                operator: AssignmentOperator::Assign,
                left,
                right: Box::new(value),
            }),
        ))
    }

    /// Holds an already-computed value in a fresh temp assignment so it
    /// survives the suspension, and returns the temp reference.
    pub(super) fn materialize(
        &mut self,
        value: Expr,
        ctx: &mut MachineCtx,
        range: TextRange,
    ) -> Option<Expr> {
        let (name, assign) = self.alloc_temp(value, ctx, range)?;
        let statement = self.syn_node(
            range,
            Statement::Expression(ExpressionStatement {
                expression: Box::new(assign),
            }),
        );
        ctx.push(statement);
        Some(self.node(name.range(), Expression::Identifier(name)))
    }

    /// Allocates a temp and builds `<temp> = <value>` as an expression,
    /// without emitting it: member-callee saving inlines the assignment in
    /// parentheses instead of as a statement.
    pub(super) fn alloc_temp(
        &mut self,
        value: Expr,
        ctx: &mut MachineCtx,
        range: TextRange,
    ) -> Option<(IdentifierNode, Expr)> {
        let name = self.temp_ident();
        ctx.temps.push(name.clone());
        let left = self.node(name.range(), AssignmentTarget::Identifier(name.clone()));
        let assign = self.node(
            range,
            Expression::Assignment(AssignmentExpression {
                operator: AssignmentOperator::Assign,
                left,
                right: Box::new(value),
            }),
        );
        Some((name, assign))
    }

    /// `name = value;`
    pub(super) fn assign_statement(
        &mut self,
        target: &IdentifierNode,
        value: Expr,
        range: TextRange,
    ) -> Stmt {
        let left = self.node(target.range(), AssignmentTarget::Identifier(target.clone()));
        let assignment = self.syn_node(
            range,
            Expression::Assignment(AssignmentExpression {
                operator: AssignmentOperator::Assign,
                left,
                right: Box::new(value),
            }),
        );
        self.syn_node(
            range,
            Statement::Expression(ExpressionStatement {
                expression: Box::new(assignment),
            }),
        )
    }

    /// `<target> = <value>` as an expression, for comma-joined for-init
    /// slots.
    pub(super) fn assignment_expression(
        &mut self,
        target: &IdentifierNode,
        value: Expr,
        range: TextRange,
    ) -> Expr {
        let left = self.node(target.range(), AssignmentTarget::Identifier(target.clone()));
        self.node(
            range,
            Expression::Assignment(AssignmentExpression {
                operator: AssignmentOperator::Assign,
                left,
                right: Box::new(value),
            }),
        )
    }

    /// `return <argument>;`
    pub(super) fn machine_return(&mut self, argument: Expr, range: TextRange) -> Stmt {
        self.syn_node(
            range,
            Statement::Return(ReturnStatement {
                argument: Some(Box::new(argument)),
            }),
        )
    }

    /// `[2 /*return*/]`
    pub(super) fn return_sentinel(&mut self, range: TextRange) -> Expr {
        let sentinel = self.number_expr("2 /*return*/");
        self.array_literal(vec![sentinel], range)
    }

    pub(super) fn array_literal(&mut self, elements: Vec<Expr>, range: TextRange) -> Expr {
        let elements = elements
            .into_iter()
            .map(|element| ArrayElement::Expression(Box::new(element)))
            .collect();
        self.node(range, Expression::Array(ArrayLiteral { elements }))
    }

    pub(super) fn is_class_self_reference(
        &self,
        id: NodeId,
        name: &IdentifierNode,
        original: &str,
        class: Option<SymbolId>,
    ) -> bool {
        if self.identifier_name(name).as_deref() != Some(original) {
            return false;
        }
        match (class, self.model.and_then(|model| model.reference(id))) {
            (Some(expected), Some(actual)) => expected == actual,
            _ => true,
        }
    }
}
