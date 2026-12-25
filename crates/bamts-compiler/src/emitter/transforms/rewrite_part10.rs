use super::*;

impl<'a> Rewriter<'a> {
    pub(super) fn same_static_name(&self, left: &PropertyName, right: &PropertyName) -> bool {
        let text = |name: &PropertyName| match name {
            PropertyName::Identifier(identifier) => {
                Some(self.token_text(identifier.data().token()))
            }
            PropertyName::String(literal) => Some(self.token_text(literal.data().token())),
            PropertyName::Number(literal) => Some(self.token_text(literal.data().token())),
            _ => None,
        };
        text(left).is_some_and(|left| text(right) == Some(left))
    }

    pub(super) fn rewrite_object_member(&mut self, member: &ObjectMemberNode) -> ObjectMemberNode {
        let rewritten = match member.data() {
            ObjectMember::Property(property) => {
                let name = self.rewrite_property_name(&property.name);
                let value = self.rewrite_expr(&property.value);
                // A shorthand that no longer reads its own name has to spell
                // the value out.
                let shorthand =
                    property.shorthand && matches!(value.data(), Expression::Identifier(_));
                ObjectMember::Property(ObjectProperty {
                    name,
                    value: Box::new(value),
                    modifier: property.modifier,
                    shorthand,
                })
            }
            ObjectMember::Method(method)
                if (method.function.is_generator
                    && Self::needs(LanguageFeature::Generators, self.options))
                    || (method.function.is_async
                        && Self::needs(LanguageFeature::AsyncFunctions, self.options)) =>
            {
                // A method owns its suspensions, so a target without them
                // keeps the method as written rather than lowering it here.
                return member.clone();
            }
            ObjectMember::Method(method) => {
                let name = self.rewrite_property_name(&method.name);
                let previous = self.replace_await;
                self.replace_await = false;
                let function = self.rewrite_function_like(&method.function, member.range());
                self.replace_await = previous;
                ObjectMember::Method(ObjectMethod {
                    name,
                    modifier: method.modifier,
                    function,
                })
            }
            ObjectMember::Spread(spread) => ObjectMember::Spread(SpreadElement {
                argument: Box::new(self.rewrite_expr(&spread.argument)),
            }),
            ObjectMember::Missing(_) => return member.clone(),
        };
        self.node(member.range(), rewritten)
    }

    /// The object that holds an identifier target when no local does: `exports`
    /// for an exported variable, or a namespace's parameter for its member.
    pub(super) fn identifier_target_owner(
        &self,
        target: &AssignmentTargetNode,
        identifier: &IdentifierNode,
    ) -> Option<String> {
        self.namespace_member_parameter(target.id())
            .or_else(|| self.namespace_member_parameter(identifier.id()))
            .or_else(|| {
                self.cjs_reads_exported_variable(identifier.id())
                    .then(|| "exports".to_owned())
            })
    }

    /// A read of what an identifier target writes, for a lowering that reads the
    /// target too. A copy of the identifier would name a local that may not exist.
    pub(super) fn read_of_identifier_target(
        &mut self,
        target: &AssignmentTargetNode,
        identifier: &IdentifierNode,
    ) -> Expr {
        let range = identifier.range();
        let owner = self.identifier_target_owner(target, identifier);
        match (owner, self.identifier_name(identifier)) {
            (Some(owner), Some(name)) => self.namespace_member(&owner, &name, range),
            _ => self.node(range, Expression::Identifier(identifier.clone())),
        }
    }

    /// An assignment target with its nested expressions rewritten. A member
    /// target is how a suspending target reaches the machine as a visible
    /// refusal instead of a live `await` in ES5 output.
    pub(super) fn rewrite_assignment_target(
        &mut self,
        target: &AssignmentTargetNode,
    ) -> AssignmentTargetNode {
        let rewritten = match target.data() {
            AssignmentTarget::Identifier(ident) => {
                let parameter = self.identifier_target_owner(target, ident);
                let (Some(parameter), Some(name)) = (parameter, self.identifier_name(ident)) else {
                    return target.clone();
                };
                let object = self.ident_expr(&parameter);
                let property = MemberProperty::Named(self.ident(&name));
                AssignmentTarget::Member(AssignmentMemberTarget {
                    object: Box::new(object),
                    property,
                })
            }
            AssignmentTarget::Member(member) => {
                return self.rewrite_member_target(member, target.range());
            }
            AssignmentTarget::Object(pattern) => {
                let properties = pattern
                    .properties
                    .iter()
                    .map(|property| AssignmentObjectProperty {
                        name: self.rewrite_property_name(&property.name),
                        target: self.rewrite_assignment_target(&property.target),
                        initializer: property
                            .initializer
                            .as_deref()
                            .map(|value| Box::new(self.rewrite_expr(value))),
                        rest: property.rest,
                    })
                    .collect();
                AssignmentTarget::Object(AssignmentObjectPattern { properties })
            }
            AssignmentTarget::Array(pattern) => {
                let elements = pattern
                    .elements
                    .iter()
                    .map(|element| match element {
                        AssignmentArrayElement::Target(target) => {
                            AssignmentArrayElement::Target(self.rewrite_assignment_target(target))
                        }
                        AssignmentArrayElement::Rest(target) => {
                            AssignmentArrayElement::Rest(self.rewrite_assignment_target(target))
                        }
                        other => other.clone(),
                    })
                    .collect();
                AssignmentTarget::Array(AssignmentArrayPattern { elements })
            }
            _ => return target.clone(),
        };
        self.node(target.range(), rewritten)
    }

    pub(super) fn rewrite_member_target(
        &mut self,
        member: &AssignmentMemberTarget,
        range: TextRange,
    ) -> AssignmentTargetNode {
        let object = self.rewrite_expr(&member.object);
        let property = match &member.property {
            MemberProperty::Computed(key) => {
                MemberProperty::Computed(Box::new(self.rewrite_expr(key)))
            }
            other => other.clone(),
        };
        self.node(
            range,
            AssignmentTarget::Member(AssignmentMemberTarget {
                object: Box::new(object),
                property,
            }),
        )
    }

    /// `Math.pow(base, exponent)` — the ES2016 exponentiation downlevel form.
    pub(super) fn math_pow(&mut self, base: Expr, exponent: Expr, range: TextRange) -> Expr {
        let math = self.ident("Math");
        let callee = self.member_ident(&math, "pow", range);
        self.node(
            range,
            Expression::Call(CallExpression {
                callee: Box::new(callee),
                optional: false,
                type_arguments: None,
                arguments: vec![
                    CallArgument::Expression(Box::new(base)),
                    CallArgument::Expression(Box::new(exponent)),
                ],
            }),
        )
    }

    /// Lowers `a ?? b` below ES2020 to
    /// `a !== null && a !== void 0 ? a : b`.
    ///
    /// Baseline `nullishCoalescingOperator1.js` (default ES5 target) shows the
    /// canonical identifier form `a1 !== null && a1 !== void 0 ? a1 : 'whatever'`.
    /// Baseline `nullishCoalescingOperator2.js` (target=es2015) keeps the same
    /// lowered form at ES2015.  Counterexample side: at ES2020+ the native `??`
    /// is preserved (see the sampler's es2020-target cases emitting `??`
    /// verbatim).  A non-identifier left operand is captured once through an
    /// expression temp — tsc emits `var _a; (_a = f()) !== null && _a !==
    /// void 0 ? _a : rhs` — so the operand evaluates exactly once.
    ///
    /// `left` and `right` arrive already rewritten by the caller; this method
    /// must not rewrite either again.
    pub(super) fn lower_nullish_coalescing(
        &mut self,
        left: Expr,
        right: Expr,
        range: TextRange,
    ) -> Expr {
        let (read, consequent) = if matches!(left.data(), Expression::Identifier(_)) {
            (left.clone(), left)
        } else {
            let temp = self.expression_temp();
            let reference = self.node(temp.range(), Expression::Identifier(temp.clone()));
            let target = self.node(temp.range(), AssignmentTarget::Identifier(temp));
            let capture = self.node(
                range,
                Expression::Assignment(AssignmentExpression {
                    operator: AssignmentOperator::Assign,
                    left: target,
                    right: Box::new(left),
                }),
            );
            (
                self.node(range, Expression::Parenthesized(Box::new(capture))),
                reference,
            )
        };
        let null_check = self.strict_not_equal_null(&read, range);
        let void_check = self.strict_not_equal_void(&consequent, range);
        let test = self.node(
            range,
            Expression::Logical(LogicalExpression {
                operator: LogicalOperator::And,
                left: Box::new(null_check),
                right: Box::new(void_check),
            }),
        );
        self.node(
            range,
            Expression::Conditional(ConditionalExpression {
                test: Box::new(test),
                consequent: Box::new(consequent),
                alternate: Box::new(right),
            }),
        )
    }
    /// `left !== null` — one piece of the nullish coalescing lowering.
    pub(super) fn strict_not_equal_null(&mut self, left: &Expr, range: TextRange) -> Expr {
        let null_lit = self.null_expr();
        self.node(
            range,
            Expression::Binary(BinaryExpression {
                operator: BinaryOperator::StrictNotEqual,
                left: Box::new(left.clone()),
                right: Box::new(null_lit),
            }),
        )
    }
    /// `left !== void 0` — the other piece of the nullish coalescing lowering.
    pub(super) fn strict_not_equal_void(&mut self, left: &Expr, range: TextRange) -> Expr {
        let void_zero = self.void_zero(range);
        self.node(
            range,
            Expression::Binary(BinaryExpression {
                operator: BinaryOperator::StrictNotEqual,
                left: Box::new(left.clone()),
                right: Box::new(void_zero),
            }),
        )
    }

    /// `left === null` — the is-nullish check for optional-chain lowering.
    pub(super) fn strict_equal_null(&mut self, left: &Expr, range: TextRange) -> Expr {
        let null_lit = self.null_expr();
        self.node(
            range,
            Expression::Binary(BinaryExpression {
                operator: BinaryOperator::StrictEqual,
                left: Box::new(left.clone()),
                right: Box::new(null_lit),
            }),
        )
    }

    /// `left === void 0` — the is-undefined check for optional-chain lowering.
    pub(super) fn strict_equal_void(&mut self, left: &Expr, range: TextRange) -> Expr {
        let void_zero = self.void_zero(range);
        self.node(
            range,
            Expression::Binary(BinaryExpression {
                operator: BinaryOperator::StrictEqual,
                left: Box::new(left.clone()),
                right: Box::new(void_zero),
            }),
        )
    }

    /// Lowers `a ||= b`, `a &&= b`, and `a ??= b` below ES2021.
    ///
    /// Identifier targets: `a || (a = b)`, `a && (a = b)`, and
    /// `a !== null && a !== void 0 ? a : (a = b)`.
    ///
    /// Baseline `equalityWithtNullishCoalescingAssignment(strict=false).js`
    /// shows `??=` lowered to `a !== null && a !== void 0 ? a : (a = true)`.
    /// Member targets base-capture through an expression temp so the object
    /// (and computed key) evaluate once, matching tsc's
    /// `(_a = obj).prop || (_a.prop = rhs)` shape.
    pub(super) fn lower_logical_assignment(
        &mut self,
        expression: &Expr,
        assignment: &AssignmentExpression,
    ) -> Expr {
        let range = expression.range();
        let right = self.rewrite_expr(&assignment.right);
        match assignment.left.data() {
            AssignmentTarget::Identifier(identifier) => {
                let read = self.read_of_identifier_target(&assignment.left, identifier);
                let plain_read = self.read_of_identifier_target(&assignment.left, identifier);
                let left = self.rewrite_assignment_target(&assignment.left);
                let inner_assign = self.node(
                    range,
                    Expression::Assignment(AssignmentExpression {
                        operator: AssignmentOperator::Assign,
                        left,
                        right: Box::new(right),
                    }),
                );
                self.compose_logical_assignment(
                    assignment.operator,
                    read,
                    plain_read,
                    inner_assign,
                    range,
                )
            }
            AssignmentTarget::Member(member) => {
                // JS evaluates `read` first in `read || assign`, so the
                // capture assignments belong to the READ side; the inner
                // assignment writes through plain temp references.
                let ((captured_target, captured_read), (reference_target, reference_read)) =
                    self.capture_member_parts(member);
                let _ = captured_target;
                let (first_read, plain_read) =
                    if assignment.operator == AssignmentOperator::NullishAssign {
                        let val_temp = self.expression_temp();
                        let val_ref =
                            self.node(val_temp.range(), Expression::Identifier(val_temp.clone()));
                        let val_target =
                            self.node(val_temp.range(), AssignmentTarget::Identifier(val_temp));
                        let val_capture = self.node(
                            range,
                            Expression::Assignment(AssignmentExpression {
                                operator: AssignmentOperator::Assign,
                                left: val_target,
                                right: Box::new(captured_read),
                            }),
                        );
                        (
                            self.node(range, Expression::Parenthesized(Box::new(val_capture))),
                            val_ref,
                        )
                    } else {
                        (captured_read, reference_read)
                    };
                let inner_assign = self.node(
                    range,
                    Expression::Assignment(AssignmentExpression {
                        operator: AssignmentOperator::Assign,
                        left: reference_target,
                        right: Box::new(right),
                    }),
                );
                self.compose_logical_assignment(
                    assignment.operator,
                    first_read,
                    plain_read,
                    inner_assign,
                    range,
                )
            }
            AssignmentTarget::Object(_)
            | AssignmentTarget::Array(_)
            | AssignmentTarget::Missing(_)
            | AssignmentTarget::Invalid(_) => expression.clone(),
        }
    }

    /// Wraps single-evaluation reads and the plain assignment into the
    /// target's logical-assignment lowering form.  `first_read` sits in the
    /// position JS evaluates first (the logical test, and for `??=` the
    /// conditional test); `plain_read` is used where the operand is read
    /// again after the capture has run (the `??=` consequent).
    pub(super) fn compose_logical_assignment(
        &mut self,
        operator: AssignmentOperator,
        first_read: Expr,
        plain_read: Expr,
        assign: Expr,
        range: TextRange,
    ) -> Expr {
        match operator {
            AssignmentOperator::LogicalOrAssign => self.node(
                range,
                Expression::Logical(LogicalExpression {
                    operator: LogicalOperator::Or,
                    left: Box::new(first_read),
                    right: Box::new(assign),
                }),
            ),
            AssignmentOperator::LogicalAndAssign => self.node(
                range,
                Expression::Logical(LogicalExpression {
                    operator: LogicalOperator::And,
                    left: Box::new(first_read),
                    right: Box::new(assign),
                }),
            ),
            AssignmentOperator::NullishAssign => {
                let null_check = self.strict_not_equal_null(&first_read, range);
                let void_check = self.strict_not_equal_void(&plain_read, range);
                let test = self.node(
                    range,
                    Expression::Logical(LogicalExpression {
                        operator: LogicalOperator::And,
                        left: Box::new(null_check),
                        right: Box::new(void_check),
                    }),
                );
                // The alternate is an assignment inside a conditional: wrap it
                // so the printer keeps tsc's `(a = b)` parens (`a ??= b` →
                // `a !== null && a !== void 0 ? a : (a = b)`).
                let alternate = self.node(range, Expression::Parenthesized(Box::new(assign)));
                self.node(
                    range,
                    Expression::Conditional(ConditionalExpression {
                        test: Box::new(test),
                        consequent: Box::new(plain_read),
                        alternate: Box::new(alternate),
                    }),
                )
            }
            _ => first_read,
        }
    }

    /// Captures a member assignment target for single evaluation: the base
    /// object (and every computed key) is stored into an expression temp.
    /// Returns `((captured_target, captured_read), (reference_target,
    /// reference_read))`.  The `captured` pair embeds the temp assignments —
    /// use it on the position JS evaluates FIRST (an assignment's left side,
    /// or a logical chain's left operand).  The `reference` pair reads the
    /// temps plainly — use it on later positions.  tsc's member-target
    /// logical-assignment form is `(_a = obj).prop || (_a.prop = rhs)`:
    /// `captured_read` is the left of `||`, `reference_target` is the left of
    /// the inner `=`.  Compound exponentiation mirrors this: `(_a =
    /// obj).v = Math.pow(_a.v, rhs)`.
    pub(super) fn capture_member_parts(
        &mut self,
        member: &AssignmentMemberTarget,
    ) -> ((AssignmentTargetNode, Expr), (AssignmentTargetNode, Expr)) {
        let range = member.object.range();
        let object = self.rewrite_expr(&member.object);
        let (capture_object, reference_object) = if matches!(object.data(), Expression::Super) {
            (object.clone(), object)
        } else {
            let base = self.expression_temp();
            let base_reference = self.node(base.range(), Expression::Identifier(base.clone()));
            let base_target = self.node(base.range(), AssignmentTarget::Identifier(base));
            let base_assignment = self.node(
                object.range(),
                Expression::Assignment(AssignmentExpression {
                    operator: AssignmentOperator::Assign,
                    left: base_target,
                    right: Box::new(object),
                }),
            );
            (base_assignment, base_reference)
        };
        let (capture_property, reference_property) = match &member.property {
            MemberProperty::Computed(key) => {
                let coerced_key = self.coerce_property_key(key);
                let key_range = coerced_key.range();
                let key_temp = self.expression_temp();
                let key_reference =
                    self.node(key_temp.range(), Expression::Identifier(key_temp.clone()));
                let key_target =
                    self.node(key_temp.range(), AssignmentTarget::Identifier(key_temp));
                let key_assignment = self.node(
                    key_range,
                    Expression::Assignment(AssignmentExpression {
                        operator: AssignmentOperator::Assign,
                        left: key_target,
                        right: Box::new(coerced_key),
                    }),
                );
                (
                    MemberProperty::Computed(Box::new(key_assignment)),
                    MemberProperty::Computed(Box::new(key_reference)),
                )
            }
            other => (other.clone(), other.clone()),
        };
        let captured_read = self.member_expr(&capture_object, capture_property.clone(), range);
        let captured_target = self.node(
            range,
            AssignmentTarget::Member(AssignmentMemberTarget {
                object: Box::new(capture_object),
                property: capture_property,
            }),
        );
        let reference_read = self.member_expr(&reference_object, reference_property.clone(), range);
        let reference_target = self.node(
            range,
            AssignmentTarget::Member(AssignmentMemberTarget {
                object: Box::new(reference_object),
                property: reference_property,
            }),
        );
        (
            (captured_target, captured_read),
            (reference_target, reference_read),
        )
    }

    /// Lowers an optional chain below ES2020.
    ///
    /// Rule: `a?.b` becomes `a === null || a === void 0 ? void 0 : a.b`.
    /// Proven by baseline `optionalChainingInArrow(target=es5).js`:
    /// `names === null || names === void 0 ? void 0 : names.filter(...)`.
    /// The check covers the chain BEFORE the first optional link; every
    /// later link — the optional one included — moves into the consequent,
    /// so `a?.b.c` short-circuits the whole chain.  The checked prefix is
    /// captured through an expression temp whenever it is not a bare
    /// identifier read, matching tsc's single-evaluation guarantee.
    pub(super) fn lower_optional_chain(&mut self, expression: &Expr) -> Expr {
        self.lower_optional_chain_with_delete(expression, false, expression.range())
    }

    pub(super) fn capture_optional_value(&mut self, expr: Expr, range: TextRange) -> (Expr, Expr) {
        if matches!(expr.data(), Expression::Identifier(_) | Expression::Super) {
            return (expr.clone(), expr);
        }
        let temp = self.expression_temp();
        let reference = self.node(temp.range(), Expression::Identifier(temp.clone()));
        let target = self.node(temp.range(), AssignmentTarget::Identifier(temp));
        let capture = self.node(
            expr.range(),
            Expression::Assignment(AssignmentExpression {
                operator: AssignmentOperator::Assign,
                left: target,
                right: Box::new(expr),
            }),
        );
        (
            self.node(range, Expression::Parenthesized(Box::new(capture))),
            reference,
        )
    }

    pub(super) fn lower_optional_chain_with_delete(
        &mut self,
        expression: &Expr,
        is_delete: bool,
        full_range: TextRange,
    ) -> Expr {
        let (root, segments) = collect_chain(expression);
        if !segments.iter().any(ChainSegment::optional) {
            return expression.clone();
        }
        let base = self.rewrite_expr(&root);
        self.lower_optional_segments(base, None, &segments, is_delete, full_range)
    }

    pub(super) fn lower_optional_segments(
        &mut self,
        mut current: Expr,
        mut receiver: Option<Expr>,
        segments: &[ChainSegment],
        is_delete: bool,
        full_range: TextRange,
    ) -> Expr {
        for (idx, segment) in segments.iter().enumerate() {
            let is_last = idx + 1 == segments.len();
            let next_is_optional_call = matches!(
                segments.get(idx + 1),
                Some(ChainSegment::Call { optional: true, .. })
            );
            if !segment.optional() {
                match segment {
                    ChainSegment::Member {
                        property,
                        range: segment_range,
                        ..
                    } => {
                        let property = match property {
                            MemberProperty::Computed(key) => {
                                MemberProperty::Computed(Box::new(self.rewrite_expr(key)))
                            }
                            other => other.clone(),
                        };
                        let base_for_member = if next_is_optional_call {
                            let (first_recv, plain_recv) =
                                self.capture_optional_value(current, *segment_range);
                            receiver = Some(plain_recv);
                            first_recv
                        } else {
                            receiver = None;
                            current
                        };
                        let member = self.member_expr(&base_for_member, property, *segment_range);
                        current = if is_last && is_delete {
                            self.node(
                                full_range,
                                Expression::Unary(UnaryExpression {
                                    operator: UnaryOperator::Delete,
                                    argument: Box::new(member),
                                }),
                            )
                        } else {
                            member
                        };
                    }
                    ChainSegment::Call {
                        arguments,
                        range: segment_range,
                        ..
                    } => {
                        receiver = None;
                        let arguments = self.rewrite_call_arguments(arguments);
                        let call = self.node(
                            *segment_range,
                            Expression::Call(CallExpression {
                                callee: Box::new(current),
                                optional: false,
                                type_arguments: None,
                                arguments,
                            }),
                        );
                        current = if is_last && is_delete {
                            self.node(
                                full_range,
                                Expression::Unary(UnaryExpression {
                                    operator: UnaryOperator::Delete,
                                    argument: Box::new(call),
                                }),
                            )
                        } else {
                            call
                        };
                    }
                }
                continue;
            }

            let rest = &segments[idx + 1..];
            let consequent = if is_delete {
                self.boolean_expr(true)
            } else {
                self.void_zero(full_range)
            };

            match segment {
                ChainSegment::Member {
                    property,
                    range: segment_range,
                    ..
                } => {
                    let (first_obj, plain_obj) = self.capture_optional_value(current, full_range);
                    let null_check = self.strict_equal_null(&first_obj, full_range);
                    let void_check = self.strict_equal_void(&plain_obj, full_range);
                    let test = self.node(
                        full_range,
                        Expression::Logical(LogicalExpression {
                            operator: LogicalOperator::Or,
                            left: Box::new(null_check),
                            right: Box::new(void_check),
                        }),
                    );
                    let property = match property {
                        MemberProperty::Computed(key) => {
                            MemberProperty::Computed(Box::new(self.rewrite_expr(key)))
                        }
                        other => other.clone(),
                    };
                    let next_recv = next_is_optional_call.then(|| plain_obj.clone());
                    let member = self.member_expr(&plain_obj, property, *segment_range);
                    let alternate = if rest.is_empty() {
                        if is_delete {
                            self.node(
                                full_range,
                                Expression::Unary(UnaryExpression {
                                    operator: UnaryOperator::Delete,
                                    argument: Box::new(member),
                                }),
                            )
                        } else {
                            member
                        }
                    } else {
                        self.lower_optional_segments(member, next_recv, rest, is_delete, full_range)
                    };
                    return self.node(
                        full_range,
                        Expression::Conditional(ConditionalExpression {
                            test: Box::new(test),
                            consequent: Box::new(consequent),
                            alternate: Box::new(alternate),
                        }),
                    );
                }
                ChainSegment::Call {
                    arguments,
                    range: segment_range,
                    ..
                } => {
                    let (first_callee, plain_callee) = if receiver.is_some()
                        || !matches!(current.data(), Expression::Identifier(_))
                    {
                        self.capture_optional_value(current, full_range)
                    } else {
                        (current.clone(), current)
                    };
                    let null_check = self.strict_equal_null(&first_callee, full_range);
                    let void_check = self.strict_equal_void(&plain_callee, full_range);
                    let test = self.node(
                        full_range,
                        Expression::Logical(LogicalExpression {
                            operator: LogicalOperator::Or,
                            left: Box::new(null_check),
                            right: Box::new(void_check),
                        }),
                    );
                    let mut rewritten_args = self.rewrite_call_arguments(arguments);
                    let callee = if let Some(recv) = receiver.take() {
                        rewritten_args.insert(0, CallArgument::Expression(Box::new(recv)));
                        self.member_access(plain_callee, "call", *segment_range)
                    } else {
                        plain_callee
                    };
                    let call = self.node(
                        *segment_range,
                        Expression::Call(CallExpression {
                            callee: Box::new(callee),
                            optional: false,
                            type_arguments: None,
                            arguments: rewritten_args,
                        }),
                    );
                    let alternate = if rest.is_empty() {
                        if is_delete {
                            self.node(
                                full_range,
                                Expression::Unary(UnaryExpression {
                                    operator: UnaryOperator::Delete,
                                    argument: Box::new(call),
                                }),
                            )
                        } else {
                            call
                        }
                    } else {
                        self.lower_optional_segments(call, None, rest, is_delete, full_range)
                    };
                    return self.node(
                        full_range,
                        Expression::Conditional(ConditionalExpression {
                            test: Box::new(test),
                            consequent: Box::new(consequent),
                            alternate: Box::new(alternate),
                        }),
                    );
                }
            }
        }
        current
    }

    pub(super) fn coerce_property_key(&mut self, key: &Expr) -> Expr {
        let key = self.rewrite_expr(key);
        let range = key.range();
        let prop_key = self.helper_ident(HelperKind::PropKey);
        self.node(
            range,
            Expression::Call(CallExpression {
                callee: Box::new(prop_key),
                optional: false,
                type_arguments: None,
                arguments: vec![CallArgument::Expression(Box::new(key))],
            }),
        )
    }

    /// Lowers `lhs **= rhs` below ES2016 to `lhs = Math.pow(lhs, rhs)`.
    /// Identifier targets read the binding directly. Member targets capture
    /// the base and every computed key so getters and right-hand expressions
    /// cannot redirect the assignment by mutating either value.
    pub(super) fn lower_compound_exponentiation(
        &mut self,
        expression: &Expr,
        assignment: &AssignmentExpression,
    ) -> Expr {
        let right = self.rewrite_expr(&assignment.right);
        match assignment.left.data() {
            AssignmentTarget::Identifier(identifier) => {
                let read = self.read_of_identifier_target(&assignment.left, identifier);
                let left = self.rewrite_assignment_target(&assignment.left);
                let lowered = Expression::Assignment(AssignmentExpression {
                    operator: AssignmentOperator::Assign,
                    left,
                    right: Box::new(self.math_pow(read, right, expression.range())),
                });
                self.node(expression.range(), lowered)
            }
            AssignmentTarget::Member(member) => {
                if self
                    .parameter_initializer_depths
                    .last()
                    .is_some_and(|depth| *depth == self.expression_temp_scopes.len())
                    && let MemberProperty::Computed(key) = &member.property
                    && !matches!(member.object.data(), Expression::Super)
                {
                    return self.lower_parameter_computed_exponentiation(
                        expression, assignment, member, key, right,
                    );
                }
                // JS evaluates an assignment's left side before its right,
                // so the capture assignments belong to the assignment target.
                let ((captured_target, _), (_, reference_read)) = self.capture_member_parts(member);
                let read = reference_read;
                let lowered = Expression::Assignment(AssignmentExpression {
                    operator: AssignmentOperator::Assign,
                    left: captured_target,
                    right: Box::new(self.math_pow(read, right, expression.range())),
                });
                self.node(expression.range(), lowered)
            }
            AssignmentTarget::Object(_)
            | AssignmentTarget::Array(_)
            | AssignmentTarget::Missing(_)
            | AssignmentTarget::Invalid(_) => expression.clone(),
        }
    }

    pub(super) fn lower_parameter_computed_exponentiation(
        &mut self,
        expression: &Expr,
        assignment: &AssignmentExpression,
        member: &AssignmentMemberTarget,
        key: &Expr,
        right: Expr,
    ) -> Expr {
        let (target, read) = self.parameter_computed_reference(expression, assignment, member, key);
        let powered = self.math_pow(read, right, expression.range());
        self.node(
            expression.range(),
            Expression::Assignment(AssignmentExpression {
                operator: AssignmentOperator::Assign,
                left: target,
                right: Box::new(powered),
            }),
        )
    }

    pub(super) fn parameter_computed_reference(
        &mut self,
        expression: &Expr,
        assignment: &AssignmentExpression,
        member: &AssignmentMemberTarget,
        key: &Expr,
    ) -> (AssignmentTargetNode, Expr) {
        let object = self.rewrite_expr(&member.object);
        let key = self.coerce_property_key(key);
        let frame = self.expression_temp();
        let frame_reference = self.node(frame.range(), Expression::Identifier(frame.clone()));
        let frame_target = self.node(frame.range(), AssignmentTarget::Identifier(frame));
        let frame_value = self.node(
            expression.range(),
            Expression::Array(ArrayLiteral {
                elements: vec![
                    ArrayElement::Expression(Box::new(object)),
                    ArrayElement::Expression(Box::new(key)),
                ],
            }),
        );
        // Assign only after key coercion returns. A recursive default initializer can then
        // overwrite the shared temp without corrupting this invocation's reference.
        let frame_assignment = self.node(
            expression.range(),
            Expression::Assignment(AssignmentExpression {
                operator: AssignmentOperator::Assign,
                left: frame_target,
                right: Box::new(frame_value),
            }),
        );
        let target = {
            let object = self.reference_frame_slot(&frame_assignment, "0", expression.range());
            let property = MemberProperty::Computed(Box::new(self.reference_frame_slot(
                &frame_reference,
                "1",
                expression.range(),
            )));
            self.node(
                assignment.left.range(),
                AssignmentTarget::Member(AssignmentMemberTarget {
                    object: Box::new(object),
                    property,
                }),
            )
        };
        let read = {
            let object = self.reference_frame_slot(&frame_reference, "0", expression.range());
            let property = MemberProperty::Computed(Box::new(self.reference_frame_slot(
                &frame_reference,
                "1",
                expression.range(),
            )));
            self.member_expr(&object, property, expression.range())
        };
        (target, read)
    }

    pub(super) fn reference_frame_slot(
        &mut self,
        frame: &Expr,
        index: &str,
        range: TextRange,
    ) -> Expr {
        let index = self.number_expr(index);
        self.member_expr(frame, MemberProperty::Computed(Box::new(index)), range)
    }

    pub(super) fn rewrite_arrow(&mut self, expression: &Expr, arrow: &ArrowFunction) -> Expr {
        let lowers_to_function = Self::needs(LanguageFeature::ArrowFunctions, self.options)
            && !(arrow.is_async && Self::needs(LanguageFeature::AsyncFunctions, self.options));
        if lowers_to_function && let Some(scope) = self.capture_scopes.last_mut() {
            scope.arrow_depth += 1;
        }
        let (parameters, rest_decls) = self.rewrite_parameters(&arrow.parameters);
        self.pending_body_decls.push(rest_decls);
        if arrow.is_async && Self::needs(LanguageFeature::AsyncFunctions, self.options) {
            let lowers_arrow = Self::needs(LanguageFeature::ArrowFunctions, self.options);
            let (renamed_body, arguments_capture) = if lowers_arrow {
                self.capture_arguments_reads(&arrow.body)
            } else {
                (arrow.body.clone(), None)
            };
            let previous = self.replace_await;
            self.replace_await = true;
            let read_outside = self
                .capture_scopes
                .last_mut()
                .is_some_and(|scope| std::mem::take(&mut scope.reads_this));
            let body = match &renamed_body {
                FunctionBody::Expression(expr) => {
                    self.expression_temp_scopes.push(Vec::new());
                    let rewritten = self.rewrite_expr(expr);
                    let temps = self.expression_temp_scopes.pop().unwrap_or_default();
                    let rest_decls = self.pending_body_decls.last().cloned().unwrap_or_default();
                    let mut statements = Vec::new();
                    if let Some(declaration) = self.temp_declaration(temps, expression.range()) {
                        statements.push(declaration);
                    }
                    if !rest_decls.is_empty() {
                        statements.push(self.rest_declaration_statement(
                            VariableKind::Var,
                            rest_decls,
                            expression.range(),
                        ));
                    }
                    statements.push(self.syn_node(
                        expression.range(),
                        Statement::Return(ReturnStatement {
                            argument: Some(Box::new(rewritten)),
                        }),
                    ));
                    let block = self.syn_node(expression.range(), Block { statements });
                    FunctionBody::Block(block)
                }
                other => self.rewrite_body(other),
            };
            self.replace_await = previous;
            let reads_this = self.capture_scopes.last_mut().is_some_and(|scope| {
                let read_inside = scope.reads_this;
                scope.reads_this |= read_outside;
                read_inside
            });
            let this_capture =
                (lowers_arrow && reads_this).then(|| self.capture_this_for_awaiter());
            let inner = FunctionLike {
                decorators: Vec::new(),
                name: None,
                is_async: false,
                is_generator: true,
                type_parameters: None,
                parameters: Vec::new(),
                return_type: None,
                body: Some(body),
            };
            let inner = if Self::needs(LanguageFeature::Generators, self.options) {
                let lowered = self.lower_generator_function(&inner);
                if lowered.is_generator {
                    // Same contract as the named-function path: the machine
                    // declined and the inner stays a native generator inside
                    // __awaiter, which the target cannot run — signal it.
                    self.diag(
                        codes::GENERATOR_REQUIRES_ES2015,
                        expression.range(),
                        "generators require ScriptTarget::Es2015 or later",
                    );
                }
                lowered
            } else {
                inner
            };
            let inner_expr = self.syn_node(
                expression.range(),
                Expression::Function(FunctionExpression { function: inner }),
            );
            // ES5 has no arrows: the lowered arrow becomes a function
            // expression returning the awaiter. The receiver is the
            // captured `_this` when the body reads `this`, else `void 0`;
            // a body reading `arguments` hoists `var arguments_N =
            // arguments;` into the lowered function. A body with complex
            // parameters keeps the arrow.
            let plain_parameters = arrow.parameters.iter().all(|parameter| {
                matches!(
                    parameter.data().binding.data(),
                    BindingPattern::Identifier(_)
                ) && parameter.data().initializer.is_none()
            });
            let lower_to_function = lowers_arrow && plain_parameters;
            let this_arg = if lower_to_function {
                match &this_capture {
                    Some(name) => self.node(name.range(), Expression::Identifier(name.clone())),
                    None => self.void_zero(expression.range()),
                }
            } else {
                self.syn_node(expression.range(), Expression::This)
            };
            let awaiter = self.helper_ident(HelperKind::Awaiter);
            let void_zero = self.void_zero(expression.range());
            let call = self.syn_node(
                expression.range(),
                Expression::Call(CallExpression {
                    callee: Box::new(awaiter),
                    optional: false,
                    type_arguments: None,
                    arguments: vec![
                        CallArgument::Expression(Box::new(this_arg)),
                        CallArgument::Expression(Box::new(void_zero.clone())),
                        CallArgument::Expression(Box::new(void_zero)),
                        CallArgument::Expression(Box::new(inner_expr)),
                    ],
                }),
            );
            if lower_to_function {
                let function = match &arguments_capture {
                    Some(temp) => {
                        // `var arguments_N = arguments;` precedes the
                        // awaiter inside the lowered function, as tsc
                        // reserves the name while the machine body would
                        // otherwise shadow it.
                        let arguments = self.ident_expr("arguments");
                        let declaration =
                            self.make_temp_declaration(temp.clone(), arguments, expression.range());
                        let returned = self.syn_node(
                            expression.range(),
                            Statement::Return(ReturnStatement {
                                argument: Some(Box::new(call)),
                            }),
                        );
                        self.pending_body_decls.pop();
                        let function = FunctionLike {
                            decorators: Vec::new(),
                            name: None,
                            is_async: false,
                            is_generator: false,
                            type_parameters: None,
                            parameters,
                            return_type: None,
                            body: Some(FunctionBody::Block(self.syn_node(
                                expression.range(),
                                Block {
                                    statements: vec![declaration, returned],
                                },
                            ))),
                        };
                        return self.syn_node(
                            expression.range(),
                            Expression::Function(FunctionExpression { function }),
                        );
                    }
                    None => {
                        // The expression body keeps tsc's converted-arrow layout:
                        // `function (params) { return awaiter; }` prints inline.
                        FunctionLike {
                            decorators: Vec::new(),
                            name: None,
                            is_async: false,
                            is_generator: false,
                            type_parameters: None,
                            parameters,
                            return_type: None,
                            body: Some(FunctionBody::Expression(Box::new(call))),
                        }
                    }
                };
                self.pending_body_decls.pop();
                return self.syn_node(
                    expression.range(),
                    Expression::Function(FunctionExpression { function }),
                );
            }
            self.pending_body_decls.pop();
            return self.syn_node(
                expression.range(),
                Expression::Arrow(ArrowFunction {
                    is_async: false,
                    type_parameters: None,
                    parameters,
                    return_type: None,
                    body: FunctionBody::Expression(Box::new(call)),
                }),
            );
        }
        let body = match &arrow.body {
            FunctionBody::Expression(expr) => {
                self.expression_temp_scopes.push(Vec::new());
                let rewritten = self.rewrite_expr(expr);
                let temps = self.expression_temp_scopes.pop().unwrap_or_default();
                let rest_decls = self.pending_body_decls.last().cloned().unwrap_or_default();
                if temps.is_empty() && rest_decls.is_empty() {
                    FunctionBody::Expression(Box::new(rewritten))
                } else {
                    let mut statements = Vec::new();
                    if let Some(declaration) = self.temp_declaration(temps, expression.range()) {
                        statements.push(declaration);
                    }
                    if !rest_decls.is_empty() {
                        statements.push(self.rest_declaration_statement(
                            VariableKind::Var,
                            rest_decls,
                            expression.range(),
                        ));
                    }
                    statements.push(self.syn_node(
                        expression.range(),
                        Statement::Return(ReturnStatement {
                            argument: Some(Box::new(rewritten)),
                        }),
                    ));
                    FunctionBody::Block(self.syn_node(expression.range(), Block { statements }))
                }
            }
            other => self.rewrite_body(other),
        };
        if lowers_to_function {
            if let Some(scope) = self.capture_scopes.last_mut() {
                scope.arrow_depth -= 1;
            }
            let function = FunctionLike {
                decorators: Vec::new(),
                name: None,
                is_async: false,
                is_generator: false,
                type_parameters: None,
                parameters,
                return_type: None,
                body: Some(body),
            };
            self.pending_body_decls.pop();
            return self.syn_node(
                expression.range(),
                Expression::Function(FunctionExpression { function }),
            );
        }
        let body_marked = match &body {
            FunctionBody::Block(block) => self.synthesized_ids.contains(&block.id()),
            FunctionBody::Expression(expr) => self.synthesized_ids.contains(&expr.id()),
            FunctionBody::Missing(_) => false,
        };
        self.pending_body_decls.pop();
        self.wrap_marked(
            expression.range(),
            Expression::Arrow(ArrowFunction {
                parameters,
                body,
                ..arrow.clone()
            }),
            body_marked,
        )
    }
}
