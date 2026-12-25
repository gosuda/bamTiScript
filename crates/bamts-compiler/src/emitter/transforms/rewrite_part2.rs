use super::*;

impl<'a> Rewriter<'a> {
    /// `exports.name = local;` for what a statement just declared.
    pub(super) fn cjs_publish_declared(&mut self, statement: &Stmt) -> Vec<Stmt> {
        let pairs = self
            .cjs
            .as_mut()
            .and_then(|plan| plan.declared_exports.remove(&statement.id()))
            .unwrap_or_default();
        pairs
            .iter()
            .map(|(exported, local)| self.cjs_export_assignment(exported, local, statement.range()))
            .collect()
    }

    /// Exported names of what an assignment target writes, as `(local, names)`.
    pub(super) fn live_exports_of(
        &self,
        target: &AssignmentTargetNode,
    ) -> Vec<(String, Vec<String>)> {
        let (Some(plan), Some(model)) = (&self.cjs, self.model) else {
            return Vec::new();
        };
        let mut identifiers = Vec::new();
        collect_target_identifiers(target, &mut identifiers);
        identifiers
            .into_iter()
            .filter_map(|identifier| {
                let names = plan.live_locals.get(&model.reference(identifier.id())?)?;
                Some((identifier_text(self.file, identifier), names.clone()))
            })
            .collect()
    }

    /// `exports.a = exports.b = value`.
    pub(super) fn cjs_assign_exports(
        &mut self,
        names: &[String],
        value: Expr,
        range: TextRange,
    ) -> Expr {
        names.iter().fold(value, |value, name| {
            let left = self.cjs_export_target(name, range);
            self.syn_node(
                range,
                Expression::Assignment(AssignmentExpression {
                    operator: AssignmentOperator::Assign,
                    left,
                    right: Box::new(value),
                }),
            )
        })
    }

    pub(super) fn sequence(&mut self, expressions: Vec<Expr>, range: TextRange) -> Expr {
        self.syn_node(
            range,
            Expression::Sequence(SequenceExpression { expressions }),
        )
    }

    /// `temp = value`.
    pub(super) fn store_temp(
        &mut self,
        temp: &IdentifierNode,
        value: Expr,
        range: TextRange,
    ) -> Expr {
        let left = self.syn_node(range, AssignmentTarget::Identifier(temp.clone()));
        self.syn_node(
            range,
            Expression::Assignment(AssignmentExpression {
                operator: AssignmentOperator::Assign,
                left,
                right: Box::new(value),
            }),
        )
    }

    /// Under CommonJS a local exported by `export { x }` has a copy on `exports`,
    /// so a write to it also writes there, in the forms upstream prints.
    pub(super) fn publish_local_writes(&mut self, source: &Expr, rewritten: Expr) -> Expr {
        let range = source.range();
        match source.data() {
            Expression::Assignment(assignment) => {
                let written = self.live_exports_of(&assignment.left);
                if let AssignmentTarget::Identifier(_) = assignment.left.data() {
                    return match written.into_iter().next() {
                        Some((_, names)) => self.cjs_assign_exports(&names, rewritten, range),
                        None => rewritten,
                    };
                }
                if written.is_empty() {
                    return rewritten;
                }
                let temp = self.expression_temp();
                let mut steps = vec![self.store_temp(&temp, rewritten, range)];
                for (local, names) in written {
                    let value = self.ident_expr(&local);
                    steps.push(self.cjs_assign_exports(&names, value, range));
                }
                let result = self.node(range, Expression::Identifier(temp));
                steps.push(result);
                self.sequence(steps, range)
            }
            Expression::Update(update) => {
                let Some((local, names)) = self.live_exports_of(&update.argument).pop() else {
                    return rewritten;
                };
                if update.prefix {
                    return self.cjs_assign_exports(&names, rewritten, range);
                }
                let current = self.ident_expr(&local);
                if self.statement_expression == Some(source.id()) {
                    let value = self.sequence(vec![rewritten, current], range);
                    return self.cjs_assign_exports(&names, value, range);
                }
                let temp = self.expression_temp();
                let store = self.store_temp(&temp, rewritten, range);
                let value = self.sequence(vec![store, current], range);
                let publish = self.cjs_assign_exports(&names, value, range);
                let result = self.node(range, Expression::Identifier(temp));
                self.sequence(vec![publish, result], range)
            }
            _ => rewritten,
        }
    }

    /// An import or re-export's lines, as a statement the printer fills in.
    pub(super) fn cjs_statement_lines(&mut self, statement: &Stmt) -> Vec<Stmt> {
        let lines = self
            .cjs
            .as_mut()
            .and_then(|plan| plan.statement_lines.remove(&statement.id()));
        let Some(lines) = lines else {
            return Vec::new();
        };
        let marker = self.node(statement.range(), Statement::Empty);
        self.inline_lines.insert(marker.id(), lines);
        vec![marker]
    }

    /// Raw source text of a token, with escapes kept verbatim.
    pub(super) fn token_text(&self, token: &Token) -> &str {
        let range = token.range();
        let start = range.start().get();
        let end = range.end().get();
        let start_byte = utf16_to_byte(&self.source_text, start);
        let end_byte = utf16_to_byte(&self.source_text, end);
        match (start_byte, end_byte) {
            (Some(start), Some(end)) => self.source_text.get(start..end).unwrap_or(""),
            _ => "",
        }
    }

    pub(super) fn ident(&mut self, name: &str) -> IdentifierNode {
        let range = self.bank.intern(name);
        let token = Token::new(TokenKind::Identifier, range);
        Node::new(self.alloc_id(), range, Identifier::new(token))
    }

    pub(super) fn alloc_id(&mut self) -> NodeId {
        self.ids.fresh()
    }

    pub(super) fn ident_expr(&mut self, name: &str) -> Expr {
        let ident = self.ident(name);
        let range = ident.range();
        Node::new(self.alloc_id(), range, Expression::Identifier(ident))
    }

    pub(super) fn use_helper(&mut self, kind: HelperKind) {
        if !self.used_helpers.contains(&kind) {
            self.used_helpers.push(kind);
        }
    }

    pub(super) fn helper_ident(&mut self, kind: HelperKind) -> Expr {
        self.use_helper(kind);
        if self.tslib_helpers && kind.can_import() {
            let binding = self
                .tslib_binding
                .clone()
                .unwrap_or_else(|| String::from("tslib_1"));
            let namespace = self.ident_expr(&binding);
            let range = namespace.range();
            return self.member_access(namespace, kind.ident(), range);
        }
        self.ident_expr(kind.ident())
    }

    /// The authored spelling of an identifier, from the original text.
    pub(super) fn identifier_name(&self, ident: &IdentifierNode) -> Option<String> {
        let token = ident.data().token();
        let start = self.source.utf16_to_byte(token.range().start()).ok()?;
        let end = self.source.utf16_to_byte(token.range().end()).ok()?;
        self.source.as_str().get(start..end).map(str::to_owned)
    }

    pub(super) fn number_expr(&mut self, lexeme: &str) -> Expr {
        let range = self.bank.intern(lexeme);
        let token = Token::new(TokenKind::NumericLiteral, range);
        let literal = Node::new(self.alloc_id(), range, NumericLiteral::new(token));
        Node::new(
            self.alloc_id(),
            range,
            Expression::Literal(Literal::Number(literal)),
        )
    }
    pub(super) fn boolean_expr(&mut self, value: bool) -> Expr {
        let (lexeme, kind) = if value {
            ("true", TokenKind::KwTrue)
        } else {
            ("false", TokenKind::KwFalse)
        };
        let range = self.bank.intern(lexeme);
        let token = Token::new(kind, range);
        let literal = Node::new(self.alloc_id(), range, BooleanLiteral::new(token));
        Node::new(
            self.alloc_id(),
            range,
            Expression::Literal(Literal::Boolean(literal)),
        )
    }

    pub(super) fn null_expr(&mut self) -> Expr {
        let range = self.bank.intern("null");
        let token = Token::new(TokenKind::KwNull, range);
        let literal = Node::new(self.alloc_id(), range, NullLiteral::new(token));
        Node::new(
            self.alloc_id(),
            range,
            Expression::Literal(Literal::Null(literal)),
        )
    }

    pub(super) fn string_literal(&mut self, unquoted: &str) -> StringLiteralNode {
        let lexeme = format!("\"{unquoted}\"");
        let range = self.bank.intern(&lexeme);
        let token = Token::new(TokenKind::StringLiteral, range);
        Node::new(self.alloc_id(), range, StringLiteral::new(token))
    }

    /// A placeholder for a compiler temporary; the printer gives it tsc's
    /// name (`_a`, `_b`, …) for its function scope.
    pub(super) fn temp_ident(&mut self) -> IdentifierNode {
        let name = self.temp_ident_text();
        self.ident(&name)
    }

    pub(super) fn temp_ident_text(&mut self) -> String {
        let name = format!("_t{}", self.next_temp);
        self.next_temp += 1;
        name
    }

    /// A placeholder for a loop index, which tsc names `_i` once per scope.
    pub(super) fn loop_index_ident(&mut self) -> IdentifierNode {
        let name = format!("_tl{}", self.next_temp);
        self.next_temp += 1;
        self.ident(&name)
    }

    /// A placeholder for a parameter that replaces a pattern; the printer
    /// names it in the scope of the function it belongs to.
    pub(super) fn parameter_temp_ident(&mut self) -> IdentifierNode {
        let name = format!("_tp{}", self.next_temp);
        self.next_temp += 1;
        self.ident(&name)
    }

    /// `base_1`, `base_2`, …: tsc's name for what an identifier's value is
    /// copied into, unique within the file.
    pub(super) fn source_name_ident(&mut self, base: &str) -> IdentifierNode {
        let file = self.file;
        let occupied = self
            .occupied_names
            .get_or_insert_with(|| identifier_names(file));
        let mut suffix = 1;
        let name = loop {
            let candidate = format!("{base}_{suffix}");
            if occupied.insert(candidate.clone()) {
                break candidate;
            }
            suffix += 1;
        };
        self.ident(&name)
    }

    pub(super) fn expression_temp(&mut self) -> IdentifierNode {
        let temp = self.temp_ident();
        if let Some(scope) = self.expression_temp_scopes.last_mut() {
            scope.push(temp.clone());
        }
        temp
    }

    /// A temporary whose name nested functions must not reuse: tsc reserves
    /// the ones it hands to class and namespace lowering that way.
    pub(super) fn reserved_temp(&mut self) -> IdentifierNode {
        let temp = self.reserved_temp_ident();
        if let Some(scope) = self.expression_temp_scopes.last_mut() {
            scope.push(temp.clone());
        }
        temp
    }

    /// Mints a reserved temp without hoisting it; the caller pushes it when
    /// its lowering keeps it.
    pub(super) fn reserved_temp_ident(&mut self) -> IdentifierNode {
        let name = format!("_tr{}", self.next_temp);
        self.next_temp += 1;
        self.ident(&name)
    }

    pub(super) fn temp_declaration(
        &mut self,
        temps: Vec<IdentifierNode>,
        range: TextRange,
    ) -> Option<Stmt> {
        if temps.is_empty() {
            return None;
        }
        let declarations = temps
            .into_iter()
            .map(|temp| self.make_declarator(temp, None, range))
            .collect();
        let declaration = VariableDeclaration {
            range,
            kind: VariableKind::Var,
            declarations,
        };
        Some(self.syn_node(range, Statement::Variable(declaration)))
    }

    pub(super) fn rewrite_root_statements(
        &mut self,
        statements: &[Stmt],
        range: TextRange,
    ) -> Vec<Stmt> {
        if self.system_active() {
            return self.rewrite_root_statements_system(statements, range);
        }
        self.expression_temp_scopes.push(Vec::new());
        self.capture_scopes.push(CaptureScope::default());
        let mut rewritten = match self.open_disposal_environment(statements) {
            Some(disposal) => self.rewrite_root_resources(statements, disposal, range),
            None => self.rewrite_statements(statements),
        };
        rewritten.extend(self.export_assignment.take());
        let temps = self.expression_temp_scopes.pop().unwrap_or_default();
        if let Some(declaration) = self.temp_declaration(temps, range) {
            rewritten.insert(0, declaration);
        }
        let captures = self.capture_scopes.pop().unwrap_or_default();
        let declarations = self.capture_declarations(captures, range);
        rewritten.splice(0..0, declarations);
        rewritten
    }

    /// `var _this = this;` and `var _arguments = arguments;` for what a
    /// function's lowered arrows captured.
    pub(super) fn capture_declarations(
        &mut self,
        captures: CaptureScope,
        range: TextRange,
    ) -> Vec<Stmt> {
        let mut declarations = Vec::new();
        if let Some(name) = captures.this {
            let value = self.syn_node(range, Expression::This);
            declarations.push(self.make_temp_declaration(name, value, range));
        }
        if let Some(name) = captures.arguments {
            let value = self.ident_expr("arguments");
            declarations.push(self.make_temp_declaration(name, value, range));
        }
        declarations
    }

    /// The name tsc gives a captured `this` or `arguments`: the plain name
    /// unless the program already writes it.
    pub(super) fn capture_name(&mut self, base: &str) -> IdentifierNode {
        let name = self.unique_authored_name(base);
        self.ident(&name)
    }

    /// The plain name unless the program already writes it, then `_1`, `_2`,
    /// and so on: how tsc keeps a synthesized name out of the file's own.
    pub(super) fn unique_authored_name(&mut self, base: &str) -> String {
        let file = self.file;
        let occupied = self
            .occupied_names
            .get_or_insert_with(|| identifier_names(file));
        let mut name = base.to_owned();
        let mut suffix = 0;
        while occupied.contains(&name) {
            suffix += 1;
            name = format!("{base}_{suffix}");
        }
        name
    }

    /// The next `e_N` exception temp: always suffixed, skipping names the
    /// program already writes.
    pub(super) fn next_catch_temp_name(&mut self) -> String {
        let file = self.file;
        let occupied = self
            .occupied_names
            .get_or_insert_with(|| identifier_names(file));
        loop {
            self.catch_temp_count += 1;
            let name = format!("e_{}", self.catch_temp_count);
            if !occupied.contains(&name) {
                return name;
            }
        }
    }

    /// A `this` inside a lowered arrow reads the enclosing function's capture.
    pub(super) fn rewrite_this(&mut self, expression: &Expr) -> Expr {
        if let Some(scope) = self.capture_scopes.last_mut() {
            scope.reads_this = true;
        }
        if !self
            .capture_scopes
            .last()
            .is_some_and(|scope| scope.arrow_depth > 0 || scope.this_always)
        {
            return expression.clone();
        }
        let existing = self
            .capture_scopes
            .last()
            .and_then(|scope| scope.this.clone());
        let name = match existing {
            Some(name) => name,
            None => {
                let name = self.capture_name("_this");
                if let Some(scope) = self.capture_scopes.last_mut() {
                    scope.this = Some(name.clone());
                }
                name
            }
        };
        self.syn_node(expression.range(), Expression::Identifier(name))
    }

    /// `arguments` inside a lowered arrow reads the enclosing function's; a file
    /// has none to capture.
    pub(super) fn rewrite_arguments(&mut self, expression: &Expr) -> Option<Expr> {
        if self.capture_scopes.len() < 2
            || !self
                .capture_scopes
                .last()
                .is_some_and(|scope| scope.arrow_depth > 0)
        {
            return None;
        }
        let existing = self
            .capture_scopes
            .last()
            .and_then(|scope| scope.arguments.clone());
        let name = match existing {
            Some(name) => name,
            None => {
                let name = self.capture_name("_arguments");
                if let Some(scope) = self.capture_scopes.last_mut() {
                    scope.arguments = Some(name.clone());
                }
                name
            }
        };
        Some(self.syn_node(expression.range(), Expression::Identifier(name)))
    }

    pub(super) fn node<T>(&mut self, range: TextRange, data: T) -> Node<T> {
        Node::new(self.alloc_id(), range, data)
    }
    /// Like [`node`](Self::node) but records the minted id as synthesized.
    pub(super) fn syn_node<T>(&mut self, range: TextRange, data: T) -> Node<T> {
        let id = self.alloc_id();
        self.synthesized_ids.insert(id);
        Node::new(id, range, data)
    }

    /// Whether any of `ids` is recorded as synthesized.
    pub(super) fn any_marked(&self, ids: impl IntoIterator<Item = NodeId>) -> bool {
        ids.into_iter().any(|id| self.synthesized_ids.contains(&id))
    }

    /// Mints a wrapper marked when `child_marked` is true, otherwise unmarked.
    pub(super) fn wrap_marked<T>(
        &mut self,
        range: TextRange,
        data: T,
        child_marked: bool,
    ) -> Node<T> {
        if child_marked {
            self.syn_node(range, data)
        } else {
            self.node(range, data)
        }
    }

    /// Rebuilds an authored block that only gained leading statements, keeping
    /// its authored id and range: the authored content inside — including the
    /// comments that trail it before the closing brace — stays attached to the
    /// node the printer maps those positions onto.
    pub(super) fn kept_block(&self, block: &BlockNode, statements: Vec<Stmt>) -> BlockNode {
        Node::new(block.id(), block.range(), Block { statements })
    }

    pub(super) fn diag(&mut self, code: DiagnosticCode, range: TextRange, message: &'static str) {
        self.diagnostics
            .push(Diagnostic::error(code, self.source_id, range, message));
    }

    pub(super) fn finish_source(
        &self,
    ) -> Result<(Arc<SourceText>, Token, TextRange), SourcePositionError> {
        let source = Arc::new(SourceText::new(self.bank.text.clone())?);
        let len = source.len_utf16();
        let range =
            TextRange::new(Utf16Pos::ZERO, len).expect("source length is an ordered full range");
        let eof = Token::new(
            TokenKind::EndOfFile,
            TextRange::new(len, len).expect("equal source endpoints are ordered"),
        );
        Ok((source, eof, range))
    }

    pub(super) fn needs(feature: LanguageFeature, options: &TransformOptions) -> bool {
        !options.target.supports(feature)
    }

    pub(super) fn rewrite_statements(&mut self, statements: &[Stmt]) -> Vec<Stmt> {
        self.declared_names.push(BTreeSet::new());
        let disposal = self.open_disposal_environment(statements);
        let mut out = Vec::new();
        for statement in statements {
            self.record_declaration(statement);
            out.extend(self.rewrite_statement(statement));
            if self.system_active() {
                out.extend(self.system_publish_declared(statement));
            } else {
                out.extend(self.cjs_publish_declared(statement));
            }
        }
        self.declared_names.pop();
        match (disposal, statements.first()) {
            (Some(disposal), Some(first)) => {
                self.close_disposal_environment(out, disposal, first.range())
            }
            _ => out,
        }
    }

    pub(super) fn rewrite_statement(&mut self, statement: &Stmt) -> Vec<Stmt> {
        match statement.data() {
            Statement::Class(class) => self.rewrite_class_statement(statement, class),
            Statement::Function(function) if self.system_active() && self.system_module_level() => {
                self.system_module_function(statement.range(), &function.function)
            }
            Statement::Function(function) => {
                let function = self.rewrite_function_like(&function.function, statement.range());
                vec![self.node(
                    statement.range(),
                    Statement::Function(FunctionDeclaration { function }),
                )]
            }
            Statement::Variable(declaration)
                if self.system_active() && self.system_module_level() =>
            {
                self.system_variable_statement(statement, declaration)
            }
            Statement::Variable(declaration) => {
                self.rewrite_variable_statement(statement, declaration)
            }
            Statement::Export(ExportDeclaration::Named(ExportNamedDeclaration::Declaration(
                inner,
            ))) => self.rewrite_export_named_declaration(statement, inner),
            Statement::Export(ExportDeclaration::Default(default)) if self.system_active() => {
                self.system_default_export(default, statement.range())
            }
            Statement::Export(ExportDeclaration::Default(default)) => match &default.value {
                ExportDefaultValue::Class(class) => {
                    if self.cjs.is_some() {
                        return self.cjs_default_class(statement.range(), class);
                    }
                    self.rewrite_default_export_class(statement, class)
                }
                ExportDefaultValue::Function(function) => {
                    if self.cjs.is_some() {
                        return self.cjs_default_function(statement.range(), function);
                    }
                    vec![statement.clone()]
                }
                ExportDefaultValue::Expression(value) => {
                    // `export default T` of a type has no runtime form.
                    if let Expression::Identifier(identifier) = value.data()
                        && self.exports_only_a_type(self.token_text(identifier.data().token()))
                    {
                        return Vec::new();
                    }
                    if self.cjs.is_some() {
                        let value = self.rewrite_expr(value);
                        return vec![self.cjs_export_default_assignment(statement.range(), value)];
                    }
                    let value = self.rewrite_expr(value);
                    vec![self.node(
                        statement.range(),
                        Statement::Export(ExportDeclaration::Default(ExportDefaultDeclaration {
                            value: ExportDefaultValue::Expression(Box::new(value)),
                        })),
                    )]
                }
                ExportDefaultValue::Interface(_) | ExportDefaultValue::Missing(_) => {
                    vec![statement.clone()]
                }
            },
            Statement::Export(ExportDeclaration::Named(ExportNamedDeclaration::Specifiers {
                type_only,
                specifiers,
                source,
                ..
            })) if self.system_active() => {
                if source.is_none() && !type_only {
                    self.system_export_specifiers(specifiers)
                } else {
                    Vec::new()
                }
            }
            Statement::Export(ExportDeclaration::All(_)) if self.system_active() => Vec::new(),
            Statement::Export(ExportDeclaration::Assignment(_)) if self.system_active() => {
                Vec::new()
            }
            Statement::Export(ExportDeclaration::Named(ExportNamedDeclaration::Specifiers {
                type_only,
                specifiers,
                source,
                ..
            })) => {
                if self.cjs.is_none() {
                    if *type_only || self.options.verbatim_module_syntax {
                        return vec![statement.clone()];
                    }
                    return self.rewrite_esm_export_specifiers(statement, specifiers, source);
                }
                if source.is_none() && !*type_only {
                    return self.cjs_export_specifiers(specifiers);
                }
                // A type-only re-export has no lines, so it is gone.
                self.cjs_statement_lines(statement)
            }
            Statement::Export(ExportDeclaration::All(_)) if self.cjs.is_some() => {
                self.cjs_statement_lines(statement)
            }
            Statement::Export(ExportDeclaration::Assignment(value)) if self.cjs.is_some() => {
                // Upstream runs it after the module body, whatever its position.
                let erased = matches!(value.data(), Expression::Identifier(identifier)
                    if self.exports_only_a_type(self.token_text(identifier.data().token())));
                if !erased {
                    self.export_assignment =
                        Some(self.cjs_export_assignment_statement(statement.range(), value));
                }
                Vec::new()
            }
            Statement::Export(ExportDeclaration::Assignment(_)) if self.cjs.is_none() => Vec::new(),
            Statement::Import(import) if self.system_active() => {
                if import.type_only {
                    return Vec::new();
                }
                self.cjs_statement_lines(statement)
            }
            Statement::Import(import) => {
                if self.cjs.is_none() {
                    return self.rewrite_esm_import(statement, import);
                }
                if import.type_only {
                    // Type-only imports carry no runtime form.
                    return Vec::new();
                }
                self.cjs_statement_lines(statement)
            }
            Statement::ImportEquals(import)
                if self.cjs.is_none()
                    && matches!(import.reference, ExternalModuleReference::Require(_))
                    && self.import_reads.as_ref().is_some_and(|reads| {
                        !reads.contains(&identifier_text(self.file, &import.local))
                    }) =>
            {
                Vec::new()
            }
            Statement::Block(block) => {
                let statements = self.rewrite_statements(&block.data().statements);
                let block = self.node(block.range(), Block { statements });
                vec![self.node(statement.range(), Statement::Block(block))]
            }
            Statement::Return(ret) => {
                let argument = ret
                    .argument
                    .as_ref()
                    .map(|expression| Box::new(self.rewrite_expr(expression)));
                vec![self.node(
                    statement.range(),
                    Statement::Return(ReturnStatement { argument }),
                )]
            }
            Statement::Expression(expr) => {
                self.statement_expression = Some(expr.expression.id());
                let mut candidate = &*expr.expression;
                while let Expression::Parenthesized(value) = candidate.data() {
                    candidate = value;
                }
                if Self::needs(LanguageFeature::Destructuring, self.options)
                    && let Expression::Assignment(assignment) = candidate.data()
                    && matches!(
                        assignment.left.data(),
                        AssignmentTarget::Object(_) | AssignmentTarget::Array(_)
                    )
                {
                    return self.lower_assignment_destructuring(statement.range(), assignment);
                }
                if Self::needs(LanguageFeature::ObjectRestSpread, self.options)
                    && !Self::needs(LanguageFeature::Destructuring, self.options)
                    && let Expression::Assignment(assignment) = candidate.data()
                    && assignment.operator == AssignmentOperator::Assign
                    && matches!(
                        assignment.left.data(),
                        AssignmentTarget::Object(_) | AssignmentTarget::Array(_)
                    )
                    && object_rest::object_rest_in_target(&assignment.left)
                {
                    let expression =
                        self.lower_rest_assignment(assignment, statement.range(), false);
                    return vec![self.node(
                        statement.range(),
                        Statement::Expression(ExpressionStatement {
                            expression: Box::new(expression),
                        }),
                    )];
                }
                let expression = Box::new(self.rewrite_expr(&expr.expression));
                vec![self.node(
                    statement.range(),
                    Statement::Expression(ExpressionStatement { expression }),
                )]
            }
            Statement::If(value) => {
                let test = self.rewrite_expr(&value.test);
                let consequent = self.rewrite_single_statement(&value.consequent);
                let alternate = value
                    .alternate
                    .as_deref()
                    .map(|statement| Box::new(self.rewrite_single_statement(statement)));
                vec![self.node(
                    statement.range(),
                    Statement::If(IfStatement {
                        test: Box::new(test),
                        consequent: Box::new(consequent),
                        alternate,
                    }),
                )]
            }
            Statement::While(value) => {
                let test = self.rewrite_expr(&value.test);
                let body = self.rewrite_single_statement(&value.body);
                vec![self.node(
                    statement.range(),
                    Statement::While(WhileStatement {
                        test: Box::new(test),
                        body: Box::new(body),
                    }),
                )]
            }
            Statement::DoWhile(value) => {
                let body = self.rewrite_single_statement(&value.body);
                let test = self.rewrite_expr(&value.test);
                vec![self.node(
                    statement.range(),
                    Statement::DoWhile(DoWhileStatement {
                        body: Box::new(body),
                        test: Box::new(test),
                    }),
                )]
            }
            Statement::With(value) => {
                let object = self.rewrite_expr(&value.object);
                let body = self.rewrite_single_statement(&value.body);
                vec![self.node(
                    statement.range(),
                    Statement::With(WithStatement {
                        object: Box::new(object),
                        body: Box::new(body),
                    }),
                )]
            }
            Statement::Labeled(value) => {
                let body = self.rewrite_single_statement(&value.body);
                vec![self.node(
                    statement.range(),
                    Statement::Labeled(LabeledStatement {
                        label: value.label.clone(),
                        body: Box::new(body),
                    }),
                )]
            }
            Statement::Throw(value) => {
                let argument = self.rewrite_expr(&value.argument);
                vec![self.node(
                    statement.range(),
                    Statement::Throw(ThrowStatement {
                        argument: Box::new(argument),
                    }),
                )]
            }
            Statement::ForOf(for_of) => {
                if for_of.mode == ForOfMode::Async
                    && Self::needs(LanguageFeature::AsyncIteration, self.options)
                {
                    self.diag(
                        codes::ASYNC_ITERATION_REQUIRES_ES2018,
                        statement.range(),
                        "for-await-of requires ScriptTarget::Es2018 or later",
                    );
                }
                // tsc's default ES5 for-of: index the iterable
                // (`for (var _i = 0, src = it; _i < src.length; _i++)`).
                // The binding moves into the body as a declaration, so
                // destructuring bindings and defaults compose through
                // the ordinary destructuring lowering.
                if for_of.mode == ForOfMode::Sync
                    && Self::needs(LanguageFeature::ForOf, self.options)
                {
                    return self.lower_sync_for_of(statement, for_of);
                }
                if let ForBinding::Variable(declaration) = &for_of.binding
                    && self.lowers_resources(declaration.kind)
                {
                    return self.lower_resource_for_of(statement, for_of, declaration);
                }
                let mut for_rest_decls: Option<(VariableKind, Vec<VariableDeclaratorNode>)> = None;
                let mut for_rest_seq: Option<Expr> = None;
                let binding = match &for_of.binding {
                    ForBinding::Target(target) => {
                        if self.lowers_object_rest() && object_rest::object_rest_in_target(target) {
                            let temp = self.temp_ident();
                            let mut parts = Vec::new();
                            self.flatten_assignment_target_parts(
                                target,
                                &temp,
                                statement.range(),
                                &mut parts,
                            );
                            for_rest_seq = Some(self.rest_sequence(parts, statement.range()));
                            ForBinding::Variable(VariableDeclaration {
                                range: target.range(),
                                kind: VariableKind::Let,
                                declarations: vec![self.make_declarator(
                                    temp,
                                    None,
                                    target.range(),
                                )],
                            })
                        } else {
                            ForBinding::Target(self.rewrite_assignment_target(target))
                        }
                    }
                    ForBinding::Variable(declaration) => {
                        if self.lowers_object_rest()
                            && let [declarator] = declaration.declarations.as_slice()
                            && object_rest::object_rest_in_pattern(&declarator.data().binding)
                        {
                            let temp = self.temp_ident();
                            let decls = self.flatten_binding_declarators(
                                &declarator.data().binding,
                                &temp,
                                declaration.range,
                            );
                            for_rest_decls = Some((declaration.kind, decls));
                            ForBinding::Variable(VariableDeclaration {
                                range: declaration.range,
                                kind: declaration.kind,
                                declarations: vec![self.make_declarator(
                                    temp,
                                    None,
                                    declaration.range,
                                )],
                            })
                        } else {
                            ForBinding::Variable(self.rewrite_for_declaration(declaration))
                        }
                    }
                };
                let iterable = self.rewrite_expr(&for_of.iterable);
                let body = self.rewrite_single_statement(&for_of.body);
                let body = if for_rest_seq.is_some() || for_rest_decls.is_some() {
                    let prepend = if let Some(seq) = for_rest_seq {
                        self.node(
                            statement.range(),
                            Statement::Expression(ExpressionStatement {
                                expression: Box::new(seq),
                            }),
                        )
                    } else {
                        let (kind, decls) = for_rest_decls.expect("for-of rest state");
                        self.rest_declaration_statement(kind, decls, statement.range())
                    };
                    let block_statements = match body.data() {
                        Statement::Block(block) => Some(block.data().statements.clone()),
                        _ => None,
                    };
                    match block_statements {
                        Some(mut statements) => {
                            let index = statements
                                .iter()
                                .position(|s| !is_prologue_statement(s))
                                .unwrap_or(statements.len());
                            statements.insert(index, prepend);
                            let Statement::Block(rewritten) = body.data() else {
                                unreachable!("block statements imply a block body");
                            };
                            let block_node = self.kept_block(rewritten, statements);
                            self.node(body.range(), Statement::Block(block_node))
                        }
                        None => {
                            let block_node = self.node(
                                statement.range(),
                                Block {
                                    statements: vec![prepend, body],
                                },
                            );
                            self.node(statement.range(), Statement::Block(block_node))
                        }
                    }
                } else {
                    body
                };
                vec![self.node(
                    statement.range(),
                    Statement::ForOf(ForOfStatement {
                        mode: for_of.mode,
                        binding,
                        iterable: Box::new(iterable),
                        body: Box::new(body),
                    }),
                )]
            }
            Statement::ForIn(for_in) => {
                // The for-in construct is native ES5; only the head's
                // const/let binding needs var conversion there.
                let binding = match &for_in.binding {
                    ForBinding::Variable(declaration) => {
                        let mut declaration = self.rewrite_for_declaration(declaration);
                        if self.options.target <= ScriptTarget::Es5 {
                            declaration.kind = VariableKind::Var;
                        }
                        ForBinding::Variable(declaration)
                    }
                    ForBinding::Target(target) => {
                        ForBinding::Target(self.rewrite_assignment_target(target))
                    }
                };
                let object = self.rewrite_expr(&for_in.object);
                let body = self.rewrite_single_statement(&for_in.body);
                vec![self.node(
                    statement.range(),
                    Statement::ForIn(ForInStatement {
                        binding,
                        object: Box::new(object),
                        body: Box::new(body),
                    }),
                )]
            }
            Statement::For(value)
                if matches!(&value.initializer, Some(ForInitializer::Variable(declaration))
                    if self.lowers_resources(declaration.kind)) =>
            {
                self.lower_resource_for(statement, value)
            }
            Statement::For(value) => {
                let initializer = value
                    .initializer
                    .as_ref()
                    .map(|initializer| match initializer {
                        ForInitializer::Expression(expression) => {
                            ForInitializer::Expression(Box::new(self.rewrite_expr(expression)))
                        }
                        ForInitializer::Variable(declaration) => {
                            ForInitializer::Variable(self.rewrite_for_declaration(declaration))
                        }
                    });
                let test = value
                    .test
                    .as_deref()
                    .map(|expression| Box::new(self.rewrite_expr(expression)));
                let update = value
                    .update
                    .as_deref()
                    .map(|expression| Box::new(self.rewrite_expr(expression)));
                let body = self.rewrite_single_statement(&value.body);
                vec![self.node(
                    statement.range(),
                    Statement::For(ForStatement {
                        initializer,
                        test,
                        update,
                        body: Box::new(body),
                    }),
                )]
            }
            Statement::Try(value) => {
                let block = self.rewrite_block(&value.block);
                let handler = value.handler.as_ref().map(|handler| {
                    let (binding, catch_decls) = match handler.data().binding.as_ref() {
                        Some(binding)
                            if self.lowers_object_rest()
                                && object_rest::object_rest_in_pattern(binding) =>
                        {
                            let temp = self.temp_ident();
                            let decls =
                                self.flatten_binding_declarators(binding, &temp, handler.range());
                            (
                                Some(self.node(binding.range(), BindingPattern::Identifier(temp))),
                                decls,
                            )
                        }
                        other => (
                            other.map(|binding| self.rewrite_pattern(binding)),
                            Vec::new(),
                        ),
                    };
                    let mut body = self.rewrite_block(&handler.data().body);
                    if !catch_decls.is_empty() {
                        let mut statements = body.data().statements.clone();
                        self.prepend_rest_declaration(
                            &mut statements,
                            VariableKind::Var,
                            catch_decls,
                            handler.range(),
                        );
                        body = self.kept_block(&body, statements);
                    }
                    self.node(handler.range(), CatchClause { binding, body })
                });
                let finalizer = value
                    .finalizer
                    .as_ref()
                    .map(|block| self.rewrite_block(block));
                vec![self.node(
                    statement.range(),
                    Statement::Try(TryStatement {
                        block,
                        handler,
                        finalizer,
                    }),
                )]
            }
            Statement::Switch(value) => {
                let discriminant = self.rewrite_expr(&value.discriminant);
                let cases = value
                    .cases
                    .iter()
                    .map(|case| {
                        let test = case
                            .data()
                            .test
                            .as_deref()
                            .map(|value| Box::new(self.rewrite_expr(value)));
                        let consequent = self.rewrite_statements(&case.data().consequent);
                        self.node(case.range(), SwitchCase { test, consequent })
                    })
                    .collect();
                vec![self.node(
                    statement.range(),
                    Statement::Switch(SwitchStatement {
                        discriminant: Box::new(discriminant),
                        cases,
                    }),
                )]
            }
            Statement::Declare(inner) => {
                let erased = match inner.data() {
                    Statement::Enum(_) | Statement::Namespace(_) => true,
                    Statement::Variable(declaration) => declaration.kind == VariableKind::Var,
                    _ => false,
                };
                if erased {
                    Vec::new()
                } else {
                    vec![statement.clone()]
                }
            }
            Statement::Namespace(namespace) => self.lower_namespace(
                statement,
                namespace,
                ContainerBinding::Local,
                statement.range(),
            ),
            Statement::Enum(declaration) => self.lower_enum(
                statement,
                declaration,
                ContainerBinding::Local,
                statement.range(),
            ),
            Statement::ImportEquals(_)
                if self.cjs.as_ref().is_some_and(|plan| {
                    plan.amd
                        .as_ref()
                        .is_some_and(|amd| amd.erased_imports.contains(&statement.id()))
                }) =>
            {
                Vec::new()
            }
            Statement::ImportEquals(import) if self.system_active() => {
                self.system_alias_statement(statement, import)
            }
            Statement::ImportEquals(import) => self.lower_alias(statement, import),
            Statement::Export(_)
            | Statement::Interface(_)
            | Statement::TypeAlias(_)
            | Statement::Empty
            | Statement::Break(_)
            | Statement::Continue(_)
            | Statement::Debugger
            | Statement::Missing(_) => vec![statement.clone()],
        }
    }
}
