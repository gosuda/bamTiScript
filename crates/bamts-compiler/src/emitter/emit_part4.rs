use super::*;

impl<'a> Emitter<'a> {
    pub(super) fn emit_exponentiate(&mut self, binary: &BinaryExpression) {
        let left = self.unwrap_expression(&binary.left);
        if matches!(left.data(), Expression::Unary(_) | Expression::Await(_))
            || matches!(left.data(), Expression::Update(update) if update.prefix)
        {
            self.raw("(");
            self.emit_expression_prec(left, 0);
            self.raw(")");
        } else {
            self.emit_expression_prec(&binary.left, P_EXPONENT + 1);
        }
        self.raw_mapped_pos(" ** ", binary.left.range().end());
        self.emit_expression_prec(&binary.right, P_EXPONENT);
    }

    pub(super) fn emit_binary_chain(&mut self, binary: &BinaryExpression) {
        let mut frames: Vec<&BinaryExpression> = Vec::new();
        let mut cursor = binary;
        loop {
            frames.push(cursor);
            match cursor.left.data() {
                Expression::Binary(next)
                    if !matches!(next.operator, BinaryOperator::Exponentiate) =>
                {
                    cursor = next;
                }
                _ => break,
            }
        }
        let mut opened: Vec<bool> = Vec::with_capacity(frames.len());
        let mut parent: Option<&BinaryExpression> = None;
        for frame in frames.iter() {
            let need = parent
                .is_some_and(|outer| binary_prec(frame.operator) < binary_prec(outer.operator));
            if need {
                self.raw("(");
            }
            opened.push(need);
            parent = Some(*frame);
        }
        let Some(inner) = frames.last() else { return };
        self.emit_expression_prec(&inner.left, binary_prec(inner.operator));
        for (frame, open) in frames.iter().rev().zip(opened.iter().rev()) {
            let prec = binary_prec(frame.operator);
            let operator_text = binary_str(frame.operator);
            let op_pos = self
                .source_pos_of(
                    TextRange::new(frame.left.range().end(), frame.right.range().start())
                        .unwrap_or(self.anchor),
                    operator_text.chars().next().unwrap_or('+'),
                )
                .unwrap_or(frame.left.range().end())
                .get()
                .saturating_sub(1);
            let op_pos = Utf16Pos::new(op_pos);
            self.raw_mapped_token(
                &format!(" {operator_text} "),
                op_pos,
                operator_text.chars().count(),
            );
            self.emit_expression_prec(&frame.right, prec + 1);
            if *open {
                self.raw(")");
            }
        }
    }

    pub(super) fn emit_logical(&mut self, logical: &LogicalExpression) {
        self.emit_logical_chain(logical);
    }

    pub(super) fn logical_prec(operator: LogicalOperator) -> u8 {
        match operator {
            LogicalOperator::And => P_LOGICAL_AND,
            LogicalOperator::Or => P_LOGICAL_OR,
            LogicalOperator::Nullish => P_NULLISH,
        }
    }

    pub(super) fn emit_logical_chain(&mut self, logical: &LogicalExpression) {
        let mut frames: Vec<&LogicalExpression> = Vec::new();
        let mut cursor = logical;
        loop {
            frames.push(cursor);
            match cursor.left.data() {
                Expression::Logical(next) => {
                    cursor = next;
                }
                _ => break,
            }
        }
        let Some(inner) = frames.last() else { return };
        let left_starts_paren = self.starts_parenthesized(&inner.left);
        let mut opened: Vec<bool> = Vec::with_capacity(frames.len());
        let mut parent: Option<LogicalOperator> = None;
        for frame in frames.iter() {
            let prec = Self::logical_prec(frame.operator);
            let need = match parent {
                None => false,
                Some(outer) => {
                    let outer_prec = Self::logical_prec(outer);
                    let mixed = matches!(outer, LogicalOperator::Nullish)
                        != matches!(frame.operator, LogicalOperator::Nullish);
                    prec < outer_prec || (mixed && !left_starts_paren)
                }
            };
            if need {
                self.raw("(");
            }
            opened.push(need);
            parent = Some(frame.operator);
        }
        self.emit_logical_operand(
            &inner.left,
            inner.operator,
            Self::logical_prec(inner.operator),
            true,
        );
        for (frame, open) in frames.iter().rev().zip(opened.iter().rev()) {
            let prec = Self::logical_prec(frame.operator);
            let operator_text = logical_str(frame.operator);
            let op_pos = self
                .source_pos_of(
                    TextRange::new(frame.left.range().end(), frame.right.range().start())
                        .unwrap_or(self.anchor),
                    operator_text.chars().next().unwrap_or('&'),
                )
                .unwrap_or(frame.left.range().end())
                .get()
                .saturating_sub(1);
            let op_pos = Utf16Pos::new(op_pos);
            self.raw_mapped_token(
                &format!(" {operator_text} "),
                op_pos,
                operator_text.chars().count(),
            );
            self.emit_logical_operand(&frame.right, frame.operator, prec, false);
            if *open {
                self.raw(")");
            }
        }
    }

    pub(super) fn emit_logical_operand(
        &mut self,
        operand: &Expr,
        parent: LogicalOperator,
        prec: u8,
        is_left: bool,
    ) {
        if self.coalesce_mix(parent, operand) && !self.starts_parenthesized(operand) {
            self.raw("(");
            self.emit_expression_prec(operand, 0);
            self.raw(")");
            return;
        }
        let min_prec = if is_left { prec } else { prec + 1 };
        self.emit_expression_prec(operand, min_prec);
    }

    pub(super) fn coalesce_mix(&self, parent: LogicalOperator, operand: &Expr) -> bool {
        if let Expression::Logical(child) = self.unwrap_expression(operand).data() {
            let parent_nullish = matches!(parent, LogicalOperator::Nullish);
            let child_nullish = matches!(child.operator, LogicalOperator::Nullish);
            parent_nullish != child_nullish
        } else {
            false
        }
    }

    pub(super) fn emit_conditional(&mut self, conditional: &ConditionalExpression) {
        self.emit_expression_prec(&conditional.test, P_CONDITIONAL + 1);
        let question_pos = self
            .source_pos_of(
                TextRange::new(
                    conditional.test.range().end(),
                    conditional.consequent.range().start(),
                )
                .unwrap_or(self.anchor),
                '?',
            )
            .unwrap_or(conditional.test.range().end());
        self.raw_mapped_token(" ? ", question_pos, 1);
        self.emit_expression_prec(&conditional.consequent, P_ASSIGN);
        let colon_pos = self
            .source_pos_of(
                TextRange::new(
                    conditional.consequent.range().end(),
                    conditional.alternate.range().start(),
                )
                .unwrap_or(self.anchor),
                ':',
            )
            .unwrap_or(conditional.consequent.range().end());
        self.raw_mapped_token(" : ", colon_pos, 1);
        self.emit_expression_prec(&conditional.alternate, P_ASSIGN);
    }

    pub(super) fn emit_assignment(&mut self, assignment: &AssignmentExpression) {
        let operator_text = assignment_str(assignment.operator);
        self.emit_assignment_target(&assignment.left);
        let op_pos = self
            .source_pos_of(
                TextRange::new(
                    assignment.left.range().end(),
                    assignment.right.range().start(),
                )
                .unwrap_or(self.anchor),
                operator_text.chars().next().unwrap_or('='),
            )
            .unwrap_or(assignment.left.range().end())
            .get()
            .saturating_sub(1);
        let op_pos = Utf16Pos::new(op_pos);
        self.raw_mapped_token(
            &format!(" {operator_text} "),
            op_pos,
            operator_text.chars().count(),
        );
        self.emit_expression_prec(&assignment.right, P_ASSIGN);
    }

    pub(super) fn emit_sequence(&mut self, expression: &Expr) {
        let Expression::Sequence(sequence) = expression.data() else {
            unreachable!("emit_sequence takes a sequence expression");
        };
        let multiline = self
            .expanded_sequences
            .is_some_and(|sequences| sequences.contains(&expression.id()));
        if !multiline {
            let mut previous_end: Option<Utf16Pos> = None;
            for element in sequence.expressions.iter() {
                if let Some(end) = previous_end {
                    self.mapped_list_separator_from(end, element.range().start());
                }
                self.emit_expression_prec(element, P_ASSIGN);
                previous_end = Some(element.range().end());
            }
            return;
        }
        self.indent += 1;
        let mut first = true;
        for element in sequence.expressions.iter() {
            if !first {
                self.raw(",");
                self.newline();
            }
            self.emit_expression_prec(element, P_ASSIGN);
            first = false;
        }
        self.indent -= 1;
    }

    // ---- assignment targets / patterns ------------------------------------

    pub(super) fn emit_assignment_target(&mut self, target: &AssignmentTargetNode) {
        match target.data() {
            AssignmentTarget::Identifier(ident) => self.emit_ident(ident),
            AssignmentTarget::Member(member) => {
                let dotted = !matches!(member.property, MemberProperty::Computed(_));
                self.emit_access_object(&member.object, dotted);
                match &member.property {
                    MemberProperty::Named(name) => {
                        self.raw(".");
                        self.emit_ident(name);
                    }
                    MemberProperty::Private(private) => {
                        self.raw(".");
                        self.emit_token(private.data().token());
                    }
                    MemberProperty::Computed(expression) => {
                        self.raw("[");
                        self.emit_expression_prec(expression, 0);
                        self.raw("]");
                    }
                }
            }
            AssignmentTarget::Object(pattern) => {
                self.raw("{");
                for (index, property) in pattern.properties.iter().enumerate() {
                    if index > 0 {
                        self.raw(", ");
                    } else {
                        self.raw(" ");
                    }
                    self.emit_assignment_object_property(property);
                }
                if pattern.properties.is_empty() {
                    self.raw("}");
                } else {
                    self.raw(" }");
                }
            }
            AssignmentTarget::Array(pattern) => {
                self.raw("[");
                for (index, element) in pattern.elements.iter().enumerate() {
                    if index > 0 {
                        self.raw(", ");
                    }
                    match element {
                        AssignmentArrayElement::Target(target) => {
                            self.emit_assignment_target(target)
                        }
                        AssignmentArrayElement::Rest(target) => {
                            self.raw("...");
                            self.emit_assignment_target(target);
                        }
                        AssignmentArrayElement::Elision => {}
                        AssignmentArrayElement::Missing(_) => {
                            self.diag_here(codes::MISSING_TARGET, "cannot emit a missing target");
                        }
                    }
                }
                if matches!(
                    pattern.elements.last(),
                    Some(AssignmentArrayElement::Elision)
                ) {
                    self.raw(",");
                }
                self.raw("]");
            }
            AssignmentTarget::Missing(_) => {
                self.diag_here(
                    codes::MISSING_TARGET,
                    "cannot emit a missing assignment target",
                );
            }
            AssignmentTarget::Invalid(operand) => {
                self.emit_expression_prec(operand, 0);
            }
        }
    }

    pub(super) fn emit_assignment_object_property(&mut self, property: &AssignmentObjectProperty) {
        if property.rest {
            self.raw("...");
            self.emit_assignment_target(&property.target);
            return;
        }
        let shorthand = property.initializer.is_none()
            && self.target_matches_name(&property.name, &property.target);
        if shorthand {
            self.emit_property_name(&property.name);
        } else {
            self.emit_property_name(&property.name);
            self.raw(": ");
            self.emit_assignment_target(&property.target);
        }
        if let Some(initializer) = &property.initializer {
            self.raw(" = ");
            self.emit_expression_prec(initializer, P_ASSIGN);
        }
    }

    pub(super) fn emit_pattern(&mut self, pattern: &Pattern) {
        let pattern_range = pattern.range();
        match pattern.data() {
            BindingPattern::Identifier(ident) => self.emit_ident(ident),
            BindingPattern::Object(object) => {
                if object.properties.is_empty() {
                    self.raw_mapped_char_end("{}", pattern_range, '{');
                    return;
                }
                self.raw_mapped_char("{ ", pattern_range, '{', 1);
                let mut previous_end: Option<Utf16Pos> = None;
                for property in object.properties.iter() {
                    let property_range = object_binding_property_range(property);
                    match (previous_end, property_range) {
                        (Some(end), Some(next)) => self.raw_mapped_list_separator(end, next),
                        (Some(end), None) => self.raw_mapped_pos(", ", end),
                        (None, _) => {}
                    }
                    self.emit_object_binding_property(property);
                    previous_end = property_range.map(|range| range.end());
                }
                self.raw_mapped_char_end(" }", pattern_range, '}');
            }
            BindingPattern::Array(array) => {
                self.raw_mapped_char("[", pattern_range, '[', 1);
                let mut cursor = Utf16Pos::new(pattern_range.start().get().saturating_add(1));
                for (index, element) in array.elements.iter().enumerate() {
                    let element_range = array_binding_element_range(element);
                    if index > 0 {
                        let limit = element_range.map_or(pattern_range.end(), |r| r.start());
                        cursor = self.mapped_list_separator_from(cursor, limit);
                    }
                    match element {
                        ArrayBindingElement::Binding(binding) => {
                            self.emit_leading_element_comments(binding.range().start());
                            self.emit_pattern(binding);
                            self.emit_trailing_element_comments(binding.range().end());
                        }
                        ArrayBindingElement::Elision => {}
                        ArrayBindingElement::Missing(_) => {
                            self.diag_here(codes::MISSING_BINDING, "cannot emit a missing binding");
                        }
                    }
                    if let Some(element_range) = element_range {
                        cursor = element_range.end();
                    }
                }
                if matches!(array.elements.last(), Some(ArrayBindingElement::Elision)) {
                    self.raw_mapped_char_end(",", pattern_range, ',');
                }
                self.raw_mapped_char_end("]", pattern_range, ']');
            }
            BindingPattern::Rest(rest) => {
                let rest_argument = rest.argument.range();
                self.raw_mapped_char("...", rest_argument, '.', 3);
                self.emit_pattern(&rest.argument);
            }
            BindingPattern::Assignment(assignment) => {
                self.emit_pattern(&assignment.left);
                self.raw_mapped_pos(" = ", assignment.left.range().end());
                self.emit_expression_prec(&assignment.right, P_ASSIGN);
            }
            BindingPattern::Missing(_) => {
                self.diag_here(
                    codes::MISSING_BINDING,
                    "cannot emit a missing binding pattern",
                );
            }
        }
    }

    pub(super) fn emit_object_binding_property(&mut self, property: &ObjectBindingProperty) {
        if let BindingPattern::Rest(rest) = property.binding.data() {
            self.raw("...");
            self.emit_pattern(&rest.argument);
            return;
        }
        let shorthand = self.binding_matches_name(&property.name, &property.binding);
        if shorthand {
            self.emit_property_name(&property.name);
        } else {
            self.emit_property_name(&property.name);
            self.raw(": ");
            self.emit_pattern(&property.binding);
        }
        if let Some(initializer) = &property.initializer {
            self.raw(" = ");
            self.emit_expression_prec(initializer, P_ASSIGN);
        }
    }

    // ---- shorthand / name matching helpers --------------------------------

    pub(super) fn module_name_matches_ident(
        &self,
        name: &ModuleExportName,
        ident: &IdentifierNode,
    ) -> bool {
        match name {
            ModuleExportName::Identifier(imported) => self.same_ident_text(imported, ident),
            _ => false,
        }
    }

    pub(super) fn module_names_match(
        &self,
        left: &ModuleExportName,
        right: &ModuleExportName,
    ) -> bool {
        match (left, right) {
            (ModuleExportName::Identifier(a), ModuleExportName::Identifier(b)) => {
                self.same_ident_text(a, b)
            }
            _ => false,
        }
    }

    pub(super) fn target_matches_name(
        &self,
        name: &PropertyName,
        target: &AssignmentTargetNode,
    ) -> bool {
        if let (PropertyName::Identifier(a), AssignmentTarget::Identifier(b)) =
            (name, target.data())
        {
            self.same_ident_text(a, b)
        } else {
            false
        }
    }

    pub(super) fn binding_matches_name(&self, name: &PropertyName, binding: &Pattern) -> bool {
        if let (PropertyName::Identifier(a), BindingPattern::Identifier(b)) = (name, binding.data())
        {
            self.same_ident_text(a, b)
        } else {
            false
        }
    }

    pub(super) fn same_ident_text(&self, left: &IdentifierNode, right: &IdentifierNode) -> bool {
        match (
            self.text(left.data().token()),
            self.text(right.data().token()),
        ) {
            (Some(a), Some(b)) => a == b,
            _ => false,
        }
    }

    pub(super) fn emit_module_export_name(&mut self, name: &ModuleExportName) {
        match name {
            ModuleExportName::Identifier(ident) => self.emit_ident(ident),
            ModuleExportName::String(string) => self.emit_string(string),
            ModuleExportName::Missing(_) => {
                self.diag_here(
                    codes::MISSING_NAME,
                    "cannot emit a missing module export name",
                );
            }
        }
    }

    pub(super) fn emit_entity_name(&mut self, name: &EntityName) {
        match name {
            EntityName::Identifier(ident) => self.emit_ident(ident),
            EntityName::Qualified { left, right } => {
                self.emit_entity_name(left);
                self.raw(".");
                self.emit_ident(right);
            }
            EntityName::Missing(_) => {
                self.diag_here(codes::MISSING_NAME, "cannot emit a missing entity name");
            }
        }
    }

    // ---- expression classification ----------------------------------------

    pub(super) fn unwrap_expression<'e>(&self, expression: &'e Expr) -> &'e Expr {
        let mut current = expression;
        loop {
            match current.data() {
                Expression::Parenthesized(inner) => current = inner,
                Expression::As(as_expr) => current = &as_expr.expression,
                Expression::Satisfies(satisfies) => current = &satisfies.expression,
                Expression::TypeAssertion(assertion) => current = &assertion.expression,
                Expression::NonNull(non_null) => current = &non_null.expression,
                _ => return current,
            }
        }
    }

    pub(super) fn chain_has_optional(&self, expression: &Expr) -> bool {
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
                Expression::NonNull(non_null) => current = &non_null.expression,
                Expression::Parenthesized(inner) => current = inner,
                Expression::As(as_expr) => current = &as_expr.expression,
                Expression::Satisfies(satisfies) => current = &satisfies.expression,
                Expression::TypeAssertion(assertion) => current = &assertion.expression,
                _ => return false,
            }
        }
    }

    pub(super) fn transparent_child(expression: &Expr) -> Option<&Expr> {
        match expression.data() {
            Expression::Parenthesized(inner) => Some(inner),
            Expression::As(as_expr) => Some(&as_expr.expression),
            Expression::Satisfies(satisfies) => Some(&satisfies.expression),
            Expression::TypeAssertion(assertion) => Some(&assertion.expression),
            Expression::NonNull(non_null) => Some(&non_null.expression),
            _ => None,
        }
    }

    pub(super) fn left_position_child(expression: &Expr) -> Option<&Expr> {
        match expression.data() {
            Expression::Binary(binary) => Some(&binary.left),
            Expression::Logical(logical) => Some(&logical.left),
            Expression::Conditional(conditional) => Some(&conditional.test),
            Expression::Call(call) => Some(&call.callee),
            Expression::Member(member) => Some(&member.object),
            Expression::TaggedTemplate(tagged) => Some(&tagged.tag),
            Expression::Sequence(sequence) => sequence.expressions.first(),
            _ => None,
        }
    }

    pub(super) fn leads_with_bad_token(&self, expression: &Expr) -> bool {
        self.leads_with_bad_token_impl(expression, false)
    }

    pub(super) fn leads_with_bad_token_objects_only(&self, expression: &Expr) -> bool {
        self.leads_with_bad_token_impl(expression, true)
    }

    pub(super) fn leads_with_bad_token_impl(&self, expression: &Expr, objects_only: bool) -> bool {
        let mut current = expression;
        loop {
            match current.data() {
                Expression::Object(_) => return true,
                Expression::Function(_) | Expression::Class(_) => return !objects_only,
                Expression::Assignment(assignment) => {
                    return self.target_leads_with_object(&assignment.left);
                }
                Expression::Update(update) => {
                    return !update.prefix && self.target_leads_with_object(&update.argument);
                }
                _ => (),
            }
            if let Some(next) = Self::transparent_child(current) {
                current = next;
                continue;
            }
            match Self::left_position_child(current) {
                Some(next) => current = next,
                None => return false,
            }
        }
    }

    pub(super) fn target_leads_with_object(&self, target: &AssignmentTargetNode) -> bool {
        match target.data() {
            AssignmentTarget::Object(_) => true,
            AssignmentTarget::Member(member) => self.leads_with_bad_token(&member.object),
            _ => false,
        }
    }
    pub(super) fn starts_parenthesized(&self, expression: &Expr) -> bool {
        let mut current = expression;
        loop {
            match current.data() {
                Expression::Parenthesized(_) => return true,
                Expression::Update(update) if !update.prefix => {
                    return self.target_starts_parenthesized(&update.argument);
                }
                Expression::Assignment(assignment) => {
                    return self.target_starts_parenthesized(&assignment.left);
                }
                _ => (),
            }
            if let Some(next) = Self::transparent_child(current) {
                current = next;
                continue;
            }
            match Self::left_position_child(current) {
                Some(next) => current = next,
                None => return false,
            }
        }
    }

    pub(super) fn target_starts_parenthesized(&self, target: &AssignmentTargetNode) -> bool {
        match target.data() {
            AssignmentTarget::Member(member) => self.starts_parenthesized(&member.object),
            _ => false,
        }
    }

    // =======================================================================
    // Declaration (.d.ts) emit
    // =======================================================================

    pub(super) fn emit_declaration(&mut self, statement: &Stmt) -> bool {
        let previous = self.anchor;
        self.anchor = statement.range();
        // Emit leading JSDoc comments for declarations that retain them.
        let needs_jsdoc = matches!(
            statement.data(),
            Statement::Variable(_)
                | Statement::Function(_)
                | Statement::Class(_)
                | Statement::Interface(_)
                | Statement::TypeAlias(_)
                | Statement::Enum(_)
                | Statement::Namespace(_)
                | Statement::Export(_)
        );
        if needs_jsdoc {
            self.emit_jsdoc_for_range(self.anchor);
        }
        let emitted = match statement.data() {
            Statement::Import(import) => self.emit_import(import, true),
            Statement::ImportEquals(import) => {
                self.emit_import_equals_decl(import);
                true
            }
            Statement::Export(export) => self.emit_export_decl(export),
            Statement::Variable(declaration) => {
                self.emit_variable_decl(declaration);
                true
            }
            Statement::Function(function) => {
                self.emit_declare_prefix();
                self.emit_function_signature_decl(&function.function);
                true
            }
            Statement::Class(class) => {
                self.emit_decorators_block(&class.decorators);
                self.emit_declare_prefix();
                self.emit_class_core_decl(class);
                true
            }
            Statement::Interface(interface) => {
                self.emit_interface_decl(interface);
                true
            }
            Statement::TypeAlias(alias) => {
                self.emit_type_alias_decl(alias);
                true
            }
            Statement::Enum(declaration) => {
                self.emit_enum_decl(declaration);
                true
            }
            Statement::Namespace(namespace) => {
                self.emit_namespace_decl(statement.id(), namespace);
                true
            }
            Statement::Declare(inner) => {
                let saved = self.decl_first_start.replace(self.anchor.start());
                let emitted = self.emit_declaration(inner);
                self.decl_first_start = saved;
                emitted
            }
            Statement::Missing(_) => {
                self.diag_here(
                    codes::MISSING_STATEMENT,
                    "cannot emit a missing statement node",
                );
                false
            }
            _ => false,
        };
        self.anchor = previous;
        emitted
    }

    pub(super) fn decl_statement_emits(&self, statement: &Stmt) -> bool {
        matches!(
            statement.data(),
            Statement::Import(_)
                | Statement::ImportEquals(_)
                | Statement::Variable(_)
                | Statement::Function(_)
                | Statement::Class(_)
                | Statement::Interface(_)
                | Statement::TypeAlias(_)
                | Statement::Enum(_)
                | Statement::Namespace(_)
                | Statement::Declare(_)
        )
    }

    pub(super) fn emit_declare_prefix(&mut self) {
        if self.decl_ambient {
            let start = self.anchor.start();
            self.raw_decl_leading("declare ", start);
        }
    }

    pub(super) fn emit_import_equals_decl(&mut self, import: &ImportEqualsDeclaration) {
        self.emit_declare_prefix();
        let start = self.anchor.start();
        self.raw_decl_leading("import ", start);
        if import.is_type_only {
            self.raw("type ");
        }
        self.emit_ident(&import.local);
        self.raw(" = ");
        match &import.reference {
            ExternalModuleReference::Require(source) => {
                self.raw("require(");
                self.emit_string(source);
                self.raw(")");
            }
            ExternalModuleReference::Qualified(name) => self.emit_entity_name(name),
            ExternalModuleReference::Missing(_) => {
                self.diag_here(
                    codes::MISSING_NAME,
                    "cannot emit a missing module reference",
                );
            }
        }
        self.raw(";");
    }

    pub(super) fn emit_export_decl(&mut self, export: &ExportDeclaration) -> bool {
        match export {
            ExportDeclaration::Named(ExportNamedDeclaration::Declaration(inner)) => {
                if !self.decl_statement_emits(inner) {
                    return false;
                }
                // tsc prefixes exported declarations of a TypeScript source with
                // `declare`, but not those of a JavaScript source. Inside a
                // namespace body `decl_ambient` is already false, so no prefix
                // is emitted there either. An explicit `export declare X` in
                // the source keeps its prefix through `Statement::Declare`;
                // `export import X = ...` never takes the ambient prefix.
                let saved_ambient = self.decl_ambient;
                let is_import_equals = matches!(inner.data(), Statement::ImportEquals(_));
                self.decl_ambient = (saved_ambient && !self.decl_source_is_js && !is_import_equals)
                    || matches!(inner.data(), Statement::Declare(_));
                // Identifier-named namespaces and `global` bodies drop the
                // `export` keyword from member declarations; the container is
                // the public surface.
                let export_keyword = if self.decl_drop_member_export && !is_import_equals {
                    ""
                } else {
                    "export "
                };
                let saved_first = self.decl_first_start.take();
                if let Statement::Class(class) = inner.data() {
                    self.emit_decorators_block(&class.decorators);
                    if export_keyword.is_empty() {
                        self.decl_first_start = Some(self.anchor.start());
                    } else {
                        self.raw_decl_leading(export_keyword, self.anchor.start());
                    }
                    self.emit_declare_prefix();
                    self.emit_class_core_decl(class);
                    self.decl_ambient = saved_ambient;
                    self.decl_first_start = saved_first;
                    return true;
                }
                if export_keyword.is_empty() {
                    self.decl_first_start = Some(self.anchor.start());
                } else {
                    self.raw_decl_leading(export_keyword, self.anchor.start());
                }
                let emitted = self.emit_declaration(inner);
                self.decl_ambient = saved_ambient;
                self.decl_first_start = saved_first;
                emitted
            }
            ExportDeclaration::Named(ExportNamedDeclaration::Specifiers {
                type_only,
                specifiers,
                source,
                attributes,
            }) => {
                let start = self.anchor.start();
                self.raw_decl_leading("export ", start);
                if *type_only {
                    self.raw("type ");
                }
                if specifiers.is_empty() {
                    self.raw("{}");
                } else {
                    self.raw("{ ");
                    for (index, specifier) in specifiers.iter().enumerate() {
                        if index > 0 {
                            self.raw(", ");
                        }
                        self.emit_export_specifier(specifier.data(), !*type_only);
                    }
                    self.raw(" }");
                }
                if let Some(source) = source {
                    self.raw(" from ");
                    self.emit_string(source);
                    if let Some(attributes) = attributes {
                        self.emit_import_attributes(attributes);
                    }
                }
                self.raw(";");
                true
            }
            ExportDeclaration::All(all) => {
                let start = self.anchor.start();
                self.raw_decl_leading("export ", start);
                if all.type_only {
                    self.raw("type ");
                }
                self.raw("* ");
                if let Some(name) = &all.exported {
                    self.raw("as ");
                    self.emit_module_export_name(name);
                    self.raw(" ");
                }
                self.raw("from ");
                self.emit_string(&all.source);
                if let Some(attributes) = &all.attributes {
                    self.emit_import_attributes(attributes);
                }
                self.raw(";");
                true
            }
            ExportDeclaration::Default(default) => match &default.value {
                ExportDefaultValue::Function(function) => {
                    let start = self.anchor.start();
                    self.raw_decl_leading("export default ", start);
                    self.emit_function_signature_decl(function);
                    true
                }
                ExportDefaultValue::Class(class) => {
                    let start = self.anchor.start();
                    self.raw_decl_leading("export default ", start);
                    self.emit_class_core_decl(class);
                    true
                }
                ExportDefaultValue::Interface(interface) => {
                    let start = self.anchor.start();
                    self.raw_decl_leading("export default ", start);
                    self.emit_interface_decl(interface);
                    true
                }
                ExportDefaultValue::Expression(expression) => {
                    let start = self.anchor.start();
                    self.raw_decl_leading("export default ", start);
                    self.emit_expression_prec(expression, P_ASSIGN);
                    self.raw(";");
                    true
                }
                ExportDefaultValue::Missing(_) => {
                    self.diag_here(
                        codes::MISSING_EXPRESSION,
                        "cannot emit a missing default export",
                    );
                    false
                }
            },
            ExportDeclaration::Assignment(expression) => {
                let start = self.anchor.start();
                self.raw_decl_leading("export = ", start);
                self.emit_expression_prec(expression, P_ASSIGN);
                self.raw(";");
                true
            }
        }
    }

    /// Extracts all consecutive `/** ... */` JSDoc comments immediately
    /// preceding `range`, in source order. Multiple adjacent JSDoc blocks
    /// separated only by whitespace are all retained (e.g. `@import defer`
    /// followed by `@type`).
    pub(super) fn extract_jsdoc(&self, range: TextRange) -> Option<String> {
        let source = self.source;
        let byte_start = source.utf16_to_byte(range.start()).ok()?;
        let text = source.as_str();

        // Walk backwards from the declaration, collecting consecutive JSDoc
        // blocks separated only by whitespace.
        let mut comments: Vec<&str> = Vec::new();
        let mut cursor = byte_start;
        loop {
            let before = text.get(..cursor)?;
            // Skip trailing whitespace between the comment end and cursor.
            let trimmed_end = before.trim_end();
            if trimmed_end.len() == before.len() {
                // No whitespace before cursor — no comment here.
                break;
            }
            let after_trim = text.get(trimmed_end.len()..cursor)?;
            if !after_trim.chars().all(|ch| ch.is_whitespace()) {
                break;
            }
            // Find the last `/**` before the trimmed position.
            let Some(comment_start) = trimmed_end.rfind("/**") else {
                break;
            };
            let after_open = text.get(comment_start..)?;
            if after_open.starts_with("/**/") {
                break;
            }
            let Some(close_offset) = after_open.find("*/") else {
                break;
            };
            let comment_end = comment_start + close_offset + 2;
            // Verify only whitespace between comment end and cursor.
            let between = text.get(comment_end..cursor)?;
            if !between.chars().all(|ch| ch.is_whitespace()) {
                break;
            }
            comments.push(text.get(comment_start..comment_end)?);
            cursor = comment_start;
        }
        if comments.is_empty() {
            None
        } else {
            // Reverse to get source order (earliest first).
            comments.reverse();
            Some(comments.join("\n"))
        }
    }

    /// Emits all JSDoc comments preceding a declaration at `range`, if any
    /// exist in the source text. Each comment is printed on its own line
    /// with the current indentation, followed by a newline.
    pub(super) fn emit_jsdoc_for_range(&mut self, range: TextRange) {
        if let Some(jsdoc) = self.extract_jsdoc(range) {
            self.raw(&jsdoc);
            self.newline();
        }
    }

    /// Returns `true` if `expression` is a bare `Symbol()` call.
    pub(super) fn is_symbol_call(&self, expression: &crate::syntax::Expression) -> bool {
        if let crate::syntax::Expression::Call(call) = expression
            && let crate::syntax::Expression::Identifier(ident) = call.callee.data()
        {
            return self.text(ident.data().token()) == Some("Symbol");
        }
        false
    }

    /// Renders a type for declaration emit, widening literal types for
    /// `let`/`var` bindings as tsc does.
    pub(super) fn render_inferred_type(&self, type_id: TypeId, kind: VariableKind) -> String {
        match (self.model.types().get(type_id), kind) {
            (Type::BooleanLiteral(_), VariableKind::Let | VariableKind::Var) => {
                "boolean".to_owned()
            }
            (Type::NumberLiteral(_), VariableKind::Let | VariableKind::Var) => "number".to_owned(),
            (Type::StringLiteral(_), VariableKind::Let | VariableKind::Var) => "string".to_owned(),
            (Type::BigIntLiteral(_), VariableKind::Let | VariableKind::Var) => "bigint".to_owned(),
            _ => render_type_declaration(self.model, type_id, self.current_indent_spaces()),
        }
    }

    pub(super) fn emit_variable_decl(&mut self, declaration: &VariableDeclaration) {
        self.emit_declare_prefix();
        let kind = variable_kind_str(declaration.kind);
        let start = self.anchor.start();
        self.flush_indent();
        if self.generated_column == self.current_indent_spaces() {
            self.raw_decl_leading(kind, start);
        } else {
            self.raw_mapped_token(kind, start, utf16_len(kind));
        }
        self.raw(" ");
        for (index, declarator) in declaration.declarations.iter().enumerate() {
            if index > 0 {
                self.raw(", ");
            }
            let declarator = declarator.data();
            self.emit_pattern(&declarator.binding);
            if let Some(annotation) = &declarator.type_annotation {
                self.raw(": ");
                self.emit_type(&annotation.data().type_node);
            } else if let Some(initializer) = &declarator.initializer {
                // No explicit annotation: infer the type from the initializer
                // as tsc does in `.d.ts` emit.
                if self.is_symbol_call(initializer.data()) {
                    if declaration.kind == VariableKind::Const {
                        self.raw(": unique symbol");
                    } else {
                        self.raw(": symbol");
                    }
                } else if declaration.kind == VariableKind::Const
                    && let Some(literal) = self.render_literal_initializer(initializer)
                {
                    self.raw(" = ");
                    self.raw(&literal);
                } else if let Some(type_id) = self.model.node_type(initializer.id()) {
                    let rendered = self.render_inferred_type(type_id, declaration.kind);
                    if !rendered.is_empty() {
                        self.raw(": ");
                        self.raw(&rendered);
                    }
                }
            } else {
                self.raw(": any");
            }
        }
        self.raw(";");
    }
}
