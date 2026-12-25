use super::*;

pub(super) fn is_super_call_expression(expression: &Expr) -> bool {
    let Expression::Call(call) = expression.data() else {
        return false;
    };
    matches!(call.callee.data(), Expression::Super)
}

/// One member/call link of an optional-chain spine, ordered root-outward.
pub(super) enum ChainSegment {
    Member {
        property: MemberProperty,
        optional: bool,
        range: TextRange,
    },
    Call {
        arguments: Vec<CallArgument>,
        optional: bool,
        range: TextRange,
    },
}

/// The statements of a block branch, or None for non-block shapes this
/// slice does not lower.
pub(super) fn block_statements(statement: &Stmt) -> Option<&[Stmt]> {
    match statement.data() {
        Statement::Block(block) => Some(&block.data().statements),
        _ => None,
    }
}

/// Whether a for-loop's clauses carry no suspensions (the body may).
pub(super) fn for_clauses_are_clean(for_statement: &ForStatement) -> bool {
    let init_clean = match &for_statement.initializer {
        Some(ForInitializer::Expression(expression)) => !contains_yield(expression),
        Some(ForInitializer::Variable(declaration)) => {
            declaration.declarations.iter().all(|declarator| {
                declarator
                    .data()
                    .initializer
                    .as_deref()
                    .is_none_or(|init| !contains_yield(init))
                    && count_binding_yields(&declarator.data().binding) == 0
            })
        }
        None => true,
    };
    let test_clean = for_statement
        .test
        .as_deref()
        .is_none_or(|test| !contains_yield(test));
    let update_clean = for_statement
        .update
        .as_deref()
        .is_none_or(|update| !contains_yield(update));
    init_clean && test_clean && update_clean
}

/// One `__rest` exclusion entry: a static property name or the temp
/// holding an evaluated computed key (excluded at runtime via tsc's
/// symbol-aware coercion).
pub(super) enum RestExcludeKey {
    Static(String),
    Computed(IdentifierNode),
}

/// Suspensions inside a binding pattern: default initializers and
/// computed key expressions. Destructuring lowering erases nothing once
/// these count — a clean pattern lowers to ternary declarators, a
/// suspending one to machine-owned branch statements.
pub(super) fn count_binding_yields(pattern: &Pattern) -> u32 {
    match pattern.data() {
        BindingPattern::Identifier(_) | BindingPattern::Missing(_) => 0,
        BindingPattern::Object(object) => object
            .properties
            .iter()
            .map(|property| {
                let key = match &property.name {
                    PropertyName::Computed(key) => count_yields(key),
                    _ => 0,
                };
                let default = property.initializer.as_deref().map_or(0, count_yields);
                key + default + count_binding_yields(&property.binding)
            })
            .sum(),
        BindingPattern::Array(array) => array
            .elements
            .iter()
            .map(|element| match element {
                ArrayBindingElement::Elision | ArrayBindingElement::Missing(_) => 0,
                ArrayBindingElement::Binding(binding) => count_binding_yields(binding),
            })
            .sum(),
        BindingPattern::Rest(rest) => count_binding_yields(&rest.argument),
        BindingPattern::Assignment(assignment) => {
            count_yields(&assignment.right) + count_binding_yields(&assignment.left)
        }
    }
}

/// Every identifier a pattern binds, in source order.
pub(super) fn collect_binding_names(pattern: &Pattern, names: &mut Vec<IdentifierNode>) {
    match pattern.data() {
        BindingPattern::Identifier(ident) => names.push(ident.clone()),
        BindingPattern::Missing(_) => {}
        BindingPattern::Object(object) => {
            for property in &object.properties {
                collect_binding_names(&property.binding, names);
            }
        }
        BindingPattern::Array(array) => {
            for element in &array.elements {
                if let ArrayBindingElement::Binding(binding) = element {
                    collect_binding_names(binding, names);
                }
            }
        }
        BindingPattern::Rest(rest) => collect_binding_names(&rest.argument, names),
        BindingPattern::Assignment(assignment) => {
            collect_binding_names(&assignment.left, names);
        }
    }
}

/// The await view of the same binding-pattern walk.
pub(super) fn binding_contains_await(pattern: &Pattern) -> bool {
    match pattern.data() {
        BindingPattern::Identifier(_) | BindingPattern::Missing(_) => false,
        BindingPattern::Object(object) => object.properties.iter().any(|property| {
            matches!(&property.name, PropertyName::Computed(key) if contains_await(key))
                || property.initializer.as_deref().is_some_and(contains_await)
                || binding_contains_await(&property.binding)
        }),
        BindingPattern::Array(array) => array.elements.iter().any(|element| match element {
            ArrayBindingElement::Elision | ArrayBindingElement::Missing(_) => false,
            ArrayBindingElement::Binding(binding) => binding_contains_await(binding),
        }),
        BindingPattern::Rest(rest) => binding_contains_await(&rest.argument),
        BindingPattern::Assignment(assignment) => {
            contains_await(&assignment.right) || binding_contains_await(&assignment.left)
        }
    }
}

/// Whether every branch statement is a shape the labeled if slice emits.
pub(super) fn branch_is_simple(statements: &[Stmt]) -> bool {
    statements.iter().all(|statement| {
        matches!(
            statement.data(),
            Statement::Expression(_) | Statement::Variable(_)
        )
    })
}

/// The number of yield splits a branch's statements produce. Zero gates
/// the inline verbatim clone, so a statement shape the loop-body emitter
/// cannot lower must report non-zero (it refuses, keeping the native
/// form) — never zero.
pub(super) fn count_branch_yields(statements: &[Stmt]) -> u32 {
    statements
        .iter()
        .map(|statement| match statement.data() {
            Statement::Expression(expression) => count_yields(&expression.expression),
            Statement::Variable(declaration) => declaration
                .declarations
                .iter()
                .map(|declarator| {
                    declarator
                        .data()
                        .initializer
                        .as_deref()
                        .map_or(0, count_yields)
                        + count_binding_yields(&declarator.data().binding)
                })
                .sum(),
            Statement::Continue(_) | Statement::Break(_) | Statement::Empty => 0,
            Statement::Return(ret) => ret.argument.as_deref().map_or(0, count_yields),
            Statement::Throw(throw) => count_yields(&throw.argument),
            Statement::Block(block) => count_branch_yields(&block.data().statements),
            // Clean nested control flow clones correctly inside a machine
            // body, so it counts precisely; suspending nested shapes route
            // to the body emitter, which refuses what it cannot lower.
            Statement::If(if_statement) => {
                count_yields(&if_statement.test)
                    + count_branch_yields(branch_statements(&if_statement.consequent))
                    + if_statement
                        .alternate
                        .as_ref()
                        .map_or(0, |alt| count_branch_yields(branch_statements(alt)))
            }
            Statement::While(while_statement) => {
                count_yields(&while_statement.test)
                    + count_branch_yields(branch_statements(&while_statement.body))
            }
            Statement::DoWhile(do_statement) => {
                count_yields(&do_statement.test)
                    + count_branch_yields(branch_statements(&do_statement.body))
            }
            Statement::Labeled(labeled) => count_branch_yields(branch_statements(&labeled.body)),
            _ => 1,
        })
        .sum()
}

/// The statements of a branch or loop body: a block flattens, any other
/// statement is a single-statement branch. Counters and the return guard
/// must see through non-block bodies, or a nested `while (x) return z;`
/// hides its return and the clone gate drops the value.
pub(super) fn branch_statements(statement: &Stmt) -> &[Stmt] {
    match statement.data() {
        Statement::Block(block) => &block.data().statements,
        _ => std::slice::from_ref(statement),
    }
}

/// Whether any statement in this region returns — at any nesting depth,
/// but never inside a nested function-like (those own their returns).
/// A cloned raw return exits the machine's inner function directly and
/// the runtime silently drops the value, so clone gates must refuse.
pub(super) fn statements_contain_return(statements: &[Stmt]) -> bool {
    statements.iter().any(|statement| match statement.data() {
        Statement::Return(_) => true,
        Statement::Block(block) => statements_contain_return(&block.data().statements),
        Statement::If(if_statement) => {
            statements_contain_return(branch_statements(&if_statement.consequent))
                || if_statement
                    .alternate
                    .as_ref()
                    .is_some_and(|alt| statements_contain_return(branch_statements(alt)))
        }
        Statement::While(while_statement) => {
            statements_contain_return(branch_statements(&while_statement.body))
        }
        Statement::DoWhile(do_statement) => {
            statements_contain_return(branch_statements(&do_statement.body))
        }
        Statement::Labeled(labeled) => statements_contain_return(branch_statements(&labeled.body)),
        Statement::Switch(switch_statement) => switch_statement
            .cases
            .iter()
            .any(|case| statements_contain_return(&case.data().consequent)),
        _ => false,
    })
}

impl ChainSegment {
    pub(super) const fn optional(&self) -> bool {
        match self {
            Self::Member { optional, .. } | Self::Call { optional, .. } => *optional,
        }
    }
}

/// The enclosing-context code of a class: decorators, the heritage
/// expression, computed member names, and field initializers. Method,
/// constructor, and static-block bodies are function boundaries and own
/// their suspensions, so they stay opaque to the enclosing walkers.
pub(super) fn count_class_context_yields(class: &ClassDeclaration) -> u32 {
    let decorators: u32 = class
        .decorators
        .iter()
        .map(|decorator| count_yields(&decorator.data().expression))
        .sum();
    let heritage = class
        .extends
        .as_ref()
        .map(|heritage| count_yields(&heritage.expression))
        .unwrap_or(0);
    let members: u32 = class
        .members
        .iter()
        .map(|member| match member.data() {
            ClassMember::Method(method) => match &method.name {
                PropertyName::Computed(key) => count_yields(key),
                _ => 0,
            },
            ClassMember::Property(property) => match &property.name {
                PropertyName::Computed(key) => count_yields(key),
                _ => property.initializer.as_deref().map_or(0, count_yields),
            },
            ClassMember::AutoAccessor(accessor) => match &accessor.name {
                PropertyName::Computed(key) => count_yields(key),
                _ => accessor.initializer.as_deref().map_or(0, count_yields),
            },
            _ => 0,
        })
        .sum();
    decorators + heritage + members
}

/// The await view of the same class-context walk.
pub(super) fn class_context_contains_await(class: &ClassDeclaration) -> bool {
    if class
        .decorators
        .iter()
        .any(|decorator| contains_await(&decorator.data().expression))
        || class
            .extends
            .as_ref()
            .is_some_and(|heritage| contains_await(&heritage.expression))
    {
        return true;
    }
    class.members.iter().any(|member| match member.data() {
        ClassMember::Method(method) => {
            matches!(&method.name, PropertyName::Computed(key) if contains_await(key))
        }
        ClassMember::Property(property) => {
            matches!(&property.name, PropertyName::Computed(key) if contains_await(key))
                || property.initializer.as_deref().is_some_and(contains_await)
        }
        ClassMember::AutoAccessor(accessor) => {
            matches!(&accessor.name, PropertyName::Computed(key) if contains_await(key))
                || accessor.initializer.as_deref().is_some_and(contains_await)
        }
        _ => false,
    })
}

/// The yield view of the same class-context walk.
pub(super) fn class_context_contains_yield(class: &ClassDeclaration) -> bool {
    if class
        .decorators
        .iter()
        .any(|decorator| contains_yield(&decorator.data().expression))
        || class
            .extends
            .as_ref()
            .is_some_and(|heritage| contains_yield(&heritage.expression))
    {
        return true;
    }
    class.members.iter().any(|member| match member.data() {
        ClassMember::Method(method) => {
            matches!(&method.name, PropertyName::Computed(key) if contains_yield(key))
        }
        ClassMember::Property(property) => {
            matches!(&property.name, PropertyName::Computed(key) if contains_yield(key))
                || property.initializer.as_deref().is_some_and(contains_yield)
        }
        ClassMember::AutoAccessor(accessor) => {
            matches!(&accessor.name, PropertyName::Computed(key) if contains_yield(key))
                || accessor.initializer.as_deref().is_some_and(contains_yield)
        }
        _ => false,
    })
}

/// Counts the yield nodes of this function's body (nested function-likes
/// own their own yields).
pub(super) fn count_yields(expression: &Expr) -> u32 {
    match expression.data() {
        Expression::Yield(yielded) => 1 + yielded.argument.as_deref().map_or(0, count_yields),
        Expression::Identifier(_) | Expression::This | Expression::Super => 0,
        Expression::Literal(_) | Expression::Meta(_) | Expression::Missing(_) => 0,
        Expression::Function(_) | Expression::Arrow(_) => 0,
        // Heritage, computed names, and field initializers run in the
        // enclosing context; bodies stay owned.
        Expression::Class(class) => count_class_context_yields(&class.class),
        Expression::Template(template) => template.expressions.iter().map(count_yields).sum(),
        Expression::Array(array) => array
            .elements
            .iter()
            .map(|element| match element {
                ArrayElement::Expression(value) => count_yields(value),
                ArrayElement::Spread(spread) => count_yields(&spread.argument),
                _ => 0,
            })
            .sum(),
        Expression::Object(object) => object
            .members
            .iter()
            .map(|member| match member.data() {
                ObjectMember::Property(property) => {
                    count_yields(&property.value)
                        + match &property.name {
                            PropertyName::Computed(key) => count_yields(key),
                            _ => 0,
                        }
                }
                // A spread element carries an expression; method-like
                // members (methods/getters/setters) own their own
                // suspensions, just like nested function-likes, so the
                // wildcard below is safe for them.
                ObjectMember::Spread(spread) => count_yields(&spread.argument),
                // A method's computed name executes in the enclosing
                // function; its body owns its own suspensions.
                ObjectMember::Method(method) => match &method.name {
                    PropertyName::Computed(key) => count_yields(key),
                    _ => 0,
                },
                _ => 0,
            })
            .sum(),
        Expression::Call(call) => {
            count_yields(&call.callee)
                + call
                    .arguments
                    .iter()
                    .map(|argument| match argument {
                        CallArgument::Expression(value) => count_yields(value),
                        CallArgument::Spread(spread) => count_yields(&spread.argument),
                        _ => 0,
                    })
                    .sum::<u32>()
        }
        Expression::Member(member) => {
            count_yields(&member.object)
                + match &member.property {
                    MemberProperty::Computed(key) => count_yields(key),
                    _ => 0,
                }
        }
        Expression::New(new) => {
            count_yields(&new.callee)
                + new
                    .arguments
                    .iter()
                    .map(|argument| match argument {
                        CallArgument::Expression(value) => count_yields(value),
                        CallArgument::Spread(spread) => count_yields(&spread.argument),
                        _ => 0,
                    })
                    .sum::<u32>()
        }
        Expression::Await(awaited) => count_yields(&awaited.argument),
        Expression::Unary(unary) => count_yields(&unary.argument),
        Expression::Update(update) => match update.argument.data() {
            AssignmentTarget::Member(member) => {
                count_yields(&member.object)
                    + match &member.property {
                        MemberProperty::Computed(key) => count_yields(key),
                        _ => 0,
                    }
            }
            // Pattern and invalid targets can carry yields in computed
            // keys and defaults; a sentinel count routes them to eval,
            // which refuses, rather than the inline verbatim clone.
            AssignmentTarget::Identifier(_) => 0,
            _ => 1,
        },
        Expression::Binary(binary) => count_yields(&binary.left) + count_yields(&binary.right),
        Expression::Logical(logical) => count_yields(&logical.left) + count_yields(&logical.right),
        Expression::Conditional(conditional) => {
            count_yields(&conditional.test)
                + count_yields(&conditional.consequent)
                + count_yields(&conditional.alternate)
        }
        Expression::Assignment(assignment) => {
            count_yields(&assignment.right)
                + match assignment.left.data() {
                    AssignmentTarget::Member(member) => {
                        count_yields(&member.object)
                            + match &member.property {
                                MemberProperty::Computed(key) => count_yields(key),
                                _ => 0,
                            }
                    }
                    // Pattern and invalid targets can carry yields; a
                    // sentinel count routes them to eval, which refuses,
                    // rather than the inline verbatim clone.
                    AssignmentTarget::Identifier(_) => 0,
                    _ => 1,
                }
        }
        Expression::Sequence(sequence) => sequence.expressions.iter().map(count_yields).sum(),
        Expression::Parenthesized(inner) => count_yields(inner),
        Expression::As(cast) => count_yields(&cast.expression),
        Expression::NonNull(non_null) => count_yields(&non_null.expression),
        Expression::Import(import) => {
            count_yields(&import.source) + import.options.as_deref().map_or(0, count_yields)
        }
        // Unknown shapes report non-zero: zero means provably clean and
        // gates the inline verbatim clone; unknown routes to eval, whose
        // refusal keeps the native form.
        _ => 1,
    }
}

/// Splits a member/call spine into `(root, segments)` ordered root-outward.
/// Returns `None` only when the walk cannot proceed; callers guard with
/// [`spine_has_optional`] first.
pub(super) fn collect_chain(expression: &Expr) -> (Expr, Vec<ChainSegment>) {
    let mut segments = Vec::new();
    let mut current = expression;
    loop {
        match current.data() {
            Expression::Member(member) => {
                segments.push(ChainSegment::Member {
                    property: member.property.clone(),
                    optional: member.optional,
                    range: current.range(),
                });
                current = &member.object;
            }
            Expression::Call(call) => {
                segments.push(ChainSegment::Call {
                    arguments: call.arguments.clone(),
                    optional: call.optional,
                    range: current.range(),
                });
                current = &call.callee;
            }
            _ => break,
        }
    }
    segments.reverse();
    (current.clone(), segments)
}

/// Whether any link of the member/call spine is optional (`?.`).
pub(super) fn spine_has_optional(expression: &Expr) -> bool {
    let mut current = expression;
    loop {
        match current.data() {
            Expression::Member(member) => {
                if member.optional {
                    return true;
                }
                current = &member.object;
            }
            Expression::Call(call) => {
                if call.optional {
                    return true;
                }
                current = &call.callee;
            }
            _ => return false,
        }
    }
}

/// Converts a UTF-16 offset into a byte offset for plain-source text.
pub(super) fn utf16_to_byte(text: &str, offset: usize) -> Option<usize> {
    if offset == 0 {
        return Some(0);
    }
    let mut units = 0usize;
    for (index, character) in text.char_indices() {
        if units == offset {
            return Some(index);
        }
        units += character.len_utf16();
    }
    if units == offset {
        return Some(text.len());
    }
    None
}

/// Raw token text taken straight from the source file.
pub(super) fn raw_token_text(file: &SourceFile, token: &Token) -> String {
    let start = file
        .source_text()
        .utf16_to_byte(token.range().start())
        .unwrap_or(0);
    let end = file
        .source_text()
        .utf16_to_byte(token.range().end())
        .unwrap_or(0);
    file.source_text()
        .as_str()
        .get(start..end)
        .unwrap_or("")
        .to_owned()
}

/// The machine built from one generator body: hoisted function
/// declarations, hoisted user names, the state parameter name, temp names,
/// and the machine statements.
pub(super) type MachineParts = (
    Vec<Stmt>,
    Vec<IdentifierNode>,
    String,
    Vec<IdentifierNode>,
    Vec<Stmt>,
);

/// Builder state for one `__generator` machine pass.
pub(super) struct MachineCtx {
    pub(super) hoisted: Vec<IdentifierNode>,
    pub(super) temps: Vec<IdentifierNode>,
    pub(super) segments: Vec<Vec<Stmt>>,
    pub(super) terminated: bool,
    pub(super) state: String,
    pub(super) loop_labels: Vec<String>,
    /// Function declarations hoisted above the machine, in source order.
    pub(super) declarations: Vec<Stmt>,
    /// `(name, continue target, break target)` of the machine loops the
    /// body's clean loops may jump out of.
    pub(super) loop_jumps: Vec<(String, u32, u32)>,
}

impl MachineCtx {
    pub(super) fn new(state: &str) -> Self {
        Self {
            hoisted: Vec::new(),
            temps: Vec::new(),
            segments: vec![Vec::new()],
            terminated: false,
            loop_labels: Vec::new(),
            declarations: Vec::new(),
            loop_jumps: Vec::new(),
            state: state.to_string(),
        }
    }

    pub(super) fn push(&mut self, statement: Stmt) {
        self.segments
            .last_mut()
            .expect("open segment")
            .push(statement);
    }
}

pub(super) fn call_argument_suspends(argument: &CallArgument) -> bool {
    match argument {
        CallArgument::Expression(value) => contains_yield(value),
        CallArgument::Spread(spread) => contains_yield(&spread.argument),
        _ => false,
    }
}

/// Whether an assignment target subtree still holds an await, so the
/// left-side conversion only rebuilds targets it must touch.
pub(super) fn target_contains_await(object: &Expr, property: &MemberProperty) -> bool {
    let key = match property {
        MemberProperty::Computed(key) => contains_await(key),
        _ => false,
    };
    contains_await(object) || key
}

/// Whether an expression still holds an await of THIS function (nested
/// function-likes own their own awaits).
pub(super) fn contains_await(expression: &Expr) -> bool {
    match expression.data() {
        Expression::Await(_) => true,
        Expression::Identifier(_) | Expression::This | Expression::Super => false,
        Expression::Literal(_) | Expression::Meta(_) | Expression::Missing(_) => false,
        Expression::Function(_) | Expression::Arrow(_) => false,
        // Heritage, computed names, and field initializers run in the
        // enclosing context; bodies stay owned.
        Expression::Class(class) => class_context_contains_await(&class.class),
        Expression::Yield(yielded) => yielded.argument.as_deref().is_some_and(contains_await),
        Expression::Template(template) => template.expressions.iter().any(contains_await),
        Expression::Array(array) => array.elements.iter().any(|element| match element {
            ArrayElement::Expression(value) => contains_await(value),
            ArrayElement::Spread(spread) => contains_await(&spread.argument),
            _ => false,
        }),
        Expression::Object(object) => object.members.iter().any(|member| match member.data() {
            ObjectMember::Property(property) => {
                contains_await(&property.value)
                    || matches!(&property.name, PropertyName::Computed(key) if contains_await(key))
            }
            ObjectMember::Spread(spread) => contains_await(&spread.argument),
            // A method's computed name executes in the enclosing function;
            // its body owns its own suspensions.
            ObjectMember::Method(method) => {
                matches!(&method.name, PropertyName::Computed(key) if contains_await(key))
            }
            _ => false,
        }),
        Expression::Call(call) => {
            contains_await(&call.callee)
                || call.arguments.iter().any(|argument| match argument {
                    CallArgument::Expression(value) => contains_await(value),
                    CallArgument::Spread(spread) => contains_await(&spread.argument),
                    _ => false,
                })
        }
        Expression::Member(member) => target_contains_await(&member.object, &member.property),
        Expression::New(new) => {
            contains_await(&new.callee)
                || new.arguments.iter().any(|argument| match argument {
                    CallArgument::Expression(value) => contains_await(value),
                    CallArgument::Spread(spread) => contains_await(&spread.argument),
                    _ => false,
                })
        }
        Expression::Unary(unary) => contains_await(&unary.argument),
        Expression::Import(import) => {
            contains_await(&import.source) || import.options.as_deref().is_some_and(contains_await)
        }
        Expression::Update(update) => match update.argument.data() {
            AssignmentTarget::Member(member) => {
                target_contains_await(&member.object, &member.property)
            }
            // Pattern and invalid targets can carry expressions in
            // computed keys and defaults; report containment so the
            // machine refuses rather than clones.
            AssignmentTarget::Identifier(_) => false,
            _ => true,
        },
        Expression::Binary(binary) => contains_await(&binary.left) || contains_await(&binary.right),
        Expression::Logical(logical) => {
            contains_await(&logical.left) || contains_await(&logical.right)
        }
        Expression::Conditional(conditional) => {
            contains_await(&conditional.test)
                || contains_await(&conditional.consequent)
                || contains_await(&conditional.alternate)
        }
        Expression::Assignment(assignment) => {
            contains_await(&assignment.right)
                || match assignment.left.data() {
                    AssignmentTarget::Member(member) => {
                        target_contains_await(&member.object, &member.property)
                    }
                    // Pattern and invalid targets can carry expressions in
                    // computed keys and defaults; report containment so the
                    // machine refuses rather than clones.
                    AssignmentTarget::Identifier(_) => false,
                    _ => true,
                }
        }
        Expression::Sequence(sequence) => sequence.expressions.iter().any(contains_await),
        Expression::Parenthesized(inner) => contains_await(inner),
        Expression::As(cast) => contains_await(&cast.expression),
        Expression::NonNull(non_null) => contains_await(&non_null.expression),
        _ => true,
    }
}

/// Whether any statement still holds an await. Walks exactly the
/// statement shapes the machine accepts; other shapes report true, which
/// is consistent because the machine refuses them regardless.
pub(super) fn statements_contain_await(statements: &[Stmt]) -> bool {
    statements.iter().any(|statement| match statement.data() {
        Statement::Expression(expression) => contains_await(&expression.expression),
        Statement::Variable(declaration) => declaration.declarations.iter().any(|declarator| {
            declarator
                .data()
                .initializer
                .as_deref()
                .is_some_and(contains_await)
                || binding_contains_await(&declarator.data().binding)
        }),
        Statement::Return(returned) => returned.argument.as_deref().is_some_and(contains_await),
        Statement::Block(block) => statements_contain_await(&block.data().statements),
        Statement::If(if_statement) => {
            contains_await(&if_statement.test)
                || branch_awaits(&if_statement.consequent)
                || if_statement.alternate.as_deref().is_some_and(branch_awaits)
        }
        Statement::While(while_statement) => {
            contains_await(&while_statement.test) || branch_awaits(&while_statement.body)
        }
        Statement::DoWhile(do_statement) => {
            contains_await(&do_statement.test) || branch_awaits(&do_statement.body)
        }
        Statement::For(for_statement) => {
            let init = match &for_statement.initializer {
                Some(ForInitializer::Expression(expression)) => contains_await(expression),
                Some(ForInitializer::Variable(declaration)) => {
                    declaration.declarations.iter().any(|declarator| {
                        declarator
                            .data()
                            .initializer
                            .as_deref()
                            .is_some_and(contains_await)
                            || binding_contains_await(&declarator.data().binding)
                    })
                }
                None => false,
            };
            let test = for_statement.test.as_deref().is_some_and(contains_await);
            let update = for_statement.update.as_deref().is_some_and(contains_await);
            init || test || update || branch_awaits(&for_statement.body)
        }
        Statement::Switch(switch_statement) => {
            contains_await(&switch_statement.discriminant)
                || switch_statement.cases.iter().any(|case| {
                    case.data().test.as_deref().is_some_and(contains_await)
                        || statements_contain_await(&case.data().consequent)
                })
        }
        Statement::Try(try_statement) => {
            statements_contain_await(&try_statement.block.data().statements)
                || try_statement.handler.as_ref().is_some_and(|handler| {
                    statements_contain_await(&handler.data().body.data().statements)
                })
                || try_statement
                    .finalizer
                    .as_ref()
                    .is_some_and(|finalizer| statements_contain_await(&finalizer.data().statements))
        }
        Statement::Labeled(labeled) => branch_awaits(&labeled.body),
        // Jumps and empties hold no expressions.
        Statement::Break(_) | Statement::Continue(_) | Statement::Empty => false,
        // The machine helper wraps the body in try/catch, so a cloned raw
        // throw is protocol-safe; only its argument's awaits matter.
        Statement::Throw(throw_statement) => contains_await(&throw_statement.argument),
        _ => true,
    })
}

/// A branch's awaits: blocks walk their statements; other shapes report
/// true, matching the machine's refusal of them.
pub(super) fn branch_awaits(statement: &Stmt) -> bool {
    match statement.data() {
        Statement::Break(_) | Statement::Continue(_) | Statement::Empty => false,
        // Delegate to the full statement walker so labeled and bare
        // control-flow bodies share one coverage set.
        _ => statements_contain_await(std::slice::from_ref(statement)),
    }
}

pub(super) fn contains_yield_array(array: &ArrayLiteral) -> bool {
    array.elements.iter().any(|element| match element {
        ArrayElement::Expression(value) => contains_yield(value),
        ArrayElement::Spread(spread) => contains_yield(&spread.argument),
        _ => false,
    })
}

pub(super) fn contains_yield(expression: &Expr) -> bool {
    match expression.data() {
        Expression::Yield(_) => true,
        Expression::Identifier(_) | Expression::This | Expression::Super => false,
        Expression::Literal(_) | Expression::Meta(_) | Expression::Missing(_) => false,
        // A yield inside a nested function belongs to that function.
        Expression::Function(_) | Expression::Arrow(_) => false,
        // Heritage, computed names, and field initializers run in the
        // enclosing context; bodies stay owned.
        Expression::Class(class) => class_context_contains_yield(&class.class),
        Expression::Template(template) => template.expressions.iter().any(contains_yield),
        Expression::TaggedTemplate(_) => true,
        Expression::Array(array) => contains_yield_array(array),
        Expression::Object(object) => object.members.iter().any(|member| match member.data() {
            ObjectMember::Property(property) => {
                contains_yield(&property.value)
                    || matches!(&property.name, PropertyName::Computed(key) if contains_yield(key))
            }
            ObjectMember::Spread(spread) => contains_yield(&spread.argument),
            // A method's computed name executes in the enclosing function;
            // its body owns its own suspensions.
            ObjectMember::Method(method) => {
                matches!(&method.name, PropertyName::Computed(key) if contains_yield(key))
            }
            _ => false,
        }),
        Expression::Call(call) => {
            contains_yield(&call.callee)
                || call.arguments.iter().any(|argument| match argument {
                    CallArgument::Expression(nested) => contains_yield(nested),
                    CallArgument::Spread(spread) => contains_yield(&spread.argument),
                    _ => false,
                })
        }
        Expression::Member(member) => {
            contains_yield(&member.object)
                || matches!(&member.property, MemberProperty::Computed(key) if contains_yield(key))
        }
        Expression::New(new) => {
            contains_yield(&new.callee)
                || new.arguments.iter().any(|argument| match argument {
                    CallArgument::Expression(nested) => contains_yield(nested),
                    CallArgument::Spread(spread) => contains_yield(&spread.argument),
                    _ => false,
                })
        }
        Expression::Await(awaited) => contains_yield(&awaited.argument),
        Expression::Unary(unary) => contains_yield(&unary.argument),
        Expression::Update(update) => match update.argument.data() {
            AssignmentTarget::Member(member) => {
                contains_yield(&member.object)
                    || matches!(&member.property, MemberProperty::Computed(key) if contains_yield(key))
            }
            // Pattern and invalid targets can carry expressions in
            // computed keys and defaults; report containment so the
            // machine refuses rather than clones.
            AssignmentTarget::Identifier(_) => false,
            _ => true,
        },
        Expression::Binary(binary) => contains_yield(&binary.left) || contains_yield(&binary.right),
        Expression::Logical(logical) => {
            contains_yield(&logical.left) || contains_yield(&logical.right)
        }
        Expression::Conditional(conditional) => {
            contains_yield(&conditional.test)
                || contains_yield(&conditional.consequent)
                || contains_yield(&conditional.alternate)
        }
        Expression::Assignment(assignment) => {
            contains_yield(&assignment.right)
                || match assignment.left.data() {
                    AssignmentTarget::Member(member) => {
                        contains_yield(&member.object)
                            || matches!(&member.property, MemberProperty::Computed(key) if contains_yield(key))
                    }
                    // Pattern and invalid targets can carry expressions in
                    // computed keys and defaults; report containment so the
                    // machine refuses rather than clones.
                    AssignmentTarget::Object(_)
                    | AssignmentTarget::Array(_)
                    | AssignmentTarget::Missing(_)
                    | AssignmentTarget::Invalid(_) => true,
                    AssignmentTarget::Identifier(_) => false,
                }
        }
        Expression::Sequence(sequence) => sequence.expressions.iter().any(contains_yield),
        Expression::Parenthesized(nested) => contains_yield(nested),
        Expression::As(cast) => contains_yield(&cast.expression),
        Expression::Satisfies(_) | Expression::TypeAssertion(_) => true,
        Expression::NonNull(non_null) => contains_yield(&non_null.expression),
        Expression::Import(import) => {
            contains_yield(&import.source) || import.options.as_deref().is_some_and(contains_yield)
        }
        Expression::JsxElement(_)
        | Expression::JsxFragment(_)
        | Expression::JsxSelfClosingElement(_) => true,
    }
}
