use super::*;

impl<'a> Emitter<'a> {
    pub(super) fn emit_block_body(
        &mut self,
        block: &BlockNode,
        range: TextRange,
        layout: BlockLayout,
    ) {
        let map_open_brace = layout != BlockLayout::FunctionBody;
        let may_preserve = layout != BlockLayout::Statement;
        if block.data().statements.is_empty() {
            if map_open_brace {
                self.raw_mapped_char("{", range, '{', 1);
            } else {
                self.raw("{");
            }
            // Authority: forInStatement1 and catchClauseWithInitializer1 keep
            // `{\n}` for statement blocks, ParameterList6 for function bodies;
            // an empty block authored on one line prints `{ }`, its space
            // synthesized and unmapped.
            if self.is_synthesized(block.id())
                || (self.node_spans_authored_lines(block)
                    && self.source.spans_multiple_lines(block.range()))
            {
                self.newline();
            } else {
                self.raw(" ");
            }
            self.raw_mapped_char_end("}", range, '}');
            return;
        }
        // Preservation: a non-empty declaration-family body (function,
        // arrow, static initialization block; ctor checks separately)
        // authored on one line stays on one line (`{ stmt; stmt; }`).
        // Statement-position blocks (standalone, try arms, control bodies)
        // always expand: parser768531's baseline expands an authored
        // single-line `{ a: 3; }`. Synthesized, past-authored-text, or
        // multi-line-authored bodies take the expanded path below.
        if may_preserve && self.node_preserves_single_line(block) {
            if map_open_brace {
                self.raw_mapped_char("{", range, '{', 1);
            } else {
                self.raw("{");
            }
            self.raw(" ");
            for statement in &block.data().statements {
                let _ = self.emit_statement(statement);
                self.raw(" ");
            }
            self.raw_mapped_char_end("}", range, '}');
            return;
        }
        if map_open_brace {
            self.raw_mapped_char("{", range, '{', 1);
        } else {
            self.raw("{");
        }
        self.newline();
        self.indent += 1;
        self.emit_statement_list(&block.data().statements);
        if !self.is_synthesized(block.id()) {
            let closing_brace = Utf16Pos::new(block.range().end().get().saturating_sub(1));
            self.queue_leading_comments(closing_brace);
            self.flush_comments();
        }
        self.indent -= 1;
        self.raw_mapped_char_end("}", range, '}');
    }
    pub(super) fn emit_switch(&mut self, switch: &SwitchStatement) {
        let range = self.anchor;
        let open_pos = self.source_pos_of(range, '(').unwrap_or(range.end());
        self.emit_keyword_open_paren("switch", range, "switch (", open_pos);
        self.emit_glued_leading_comments(switch.discriminant.range().start());
        self.emit_expression(&switch.discriminant);
        self.emit_trailing_element_comments(switch.discriminant.range().end());
        self.raw_mapped_pos(") ", switch.discriminant.range().end());
        if switch.cases.is_empty() {
            // Authority: switchStatements.js expands every empty switch to
            // `{\n}` even when authored single-line (`switch ('') { }`).
            self.raw_mapped_char("{", range, '{', 1);
            self.newline();
            self.raw_mapped_char_end("}", range, '}');
            return;
        }
        self.raw_mapped_char("{", range, '{', 1);
        self.newline();
        self.indent += 1;
        for case_node in &switch.cases {
            let case = case_node.data();
            let case_range = case_node.range();
            match &case.test {
                Some(test) => {
                    self.raw_mapped("case ", case_range);
                    self.emit_expression(test);
                    self.raw_mapped_pos(":", test.range().end());
                }
                None => self.raw_mapped("default:", case_range),
            }
            let inline = match case.consequent.as_slice() {
                [only] => {
                    case.test
                        .as_ref()
                        .is_some_and(|test| test.range().end() > self.authored_len)
                        || self.starts_on_the_clause_line(case_range, only)
                }
                _ => false,
            };
            if inline {
                self.raw(" ");
                self.emit_statement(&case.consequent[0]);
                self.newline();
                continue;
            }
            self.newline();
            if !case.consequent.is_empty() {
                self.indent += 1;
                self.emit_statement_list(&case.consequent);
                self.indent -= 1;
            }
        }
        self.indent -= 1;
        self.raw_mapped_char_end("}", range, '}');
    }

    pub(super) fn emit_for(&mut self, statement: &ForStatement) {
        let open_pos = self
            .source_pos_of(self.anchor, '(')
            .unwrap_or(self.anchor.end());
        self.emit_keyword_open_paren("for", self.anchor, "for (", open_pos);
        match &statement.initializer {
            Some(ForInitializer::Variable(declaration)) => {
                self.emit_glued_leading_comments(declaration.range.start());
                self.emit_variable_head(declaration);
            }
            Some(ForInitializer::Expression(expression)) => {
                self.emit_glued_leading_comments(expression.range().start());
                self.emit_expression_prec(expression, 0);
                self.emit_trailing_element_comments(expression.range().end());
            }
            None => {}
        }
        self.raw(";");
        if let Some(test) = &statement.test {
            self.raw(" ");
            self.emit_leading_element_comments(test.range().start());
            self.emit_expression(test);
            self.emit_trailing_element_comments(test.range().end());
        }
        self.raw(";");
        if let Some(update) = &statement.update {
            self.raw(" ");
            self.emit_leading_element_comments(update.range().start());
            self.emit_expression(update);
            self.emit_trailing_element_comments(update.range().end());
        }
        self.raw_mapped_pos(")", self.anchor.end());
        self.emit_control_body(&statement.body);
    }

    pub(super) fn emit_for_in(&mut self, statement: &ForInStatement) {
        let range = self.anchor;
        let open_pos = self.source_pos_of(range, '(').unwrap_or(range.end());
        self.emit_keyword_open_paren("for", range, "for (", open_pos);
        self.emit_for_binding(&statement.binding);
        let in_pos = self
            .keyword_start_before(statement.object.range().start(), "in")
            .unwrap_or(range.end());
        self.raw_mapped_token(" in ", Utf16Pos::new(in_pos.get().saturating_sub(1)), 2);
        self.emit_leading_element_comments(statement.object.range().start());
        self.emit_expression_prec(&statement.object, P_ASSIGN);
        self.emit_trailing_element_comments(statement.object.range().end());
        self.raw_mapped_pos(")", statement.object.range().end());
        self.emit_control_body(&statement.body);
    }

    pub(super) fn emit_for_of(&mut self, statement: &ForOfStatement) {
        let range = self.anchor;
        let open_pos = self.source_pos_of(range, '(').unwrap_or(range.end());
        let (keyword, combined) = if matches!(statement.mode, ForOfMode::Async) {
            ("for await", "for await (")
        } else {
            ("for", "for (")
        };
        self.emit_keyword_open_paren(keyword, range, combined, open_pos);
        self.emit_for_binding(&statement.binding);
        let of_pos = self
            .keyword_start_before(statement.iterable.range().start(), "of")
            .unwrap_or(range.end());
        self.raw_mapped_token(" of ", Utf16Pos::new(of_pos.get().saturating_sub(1)), 2);
        self.emit_leading_element_comments(statement.iterable.range().start());
        self.emit_expression_prec(&statement.iterable, P_ASSIGN);
        self.emit_trailing_element_comments(statement.iterable.range().end());
        self.raw_mapped_pos(")", statement.iterable.range().end());
        self.emit_control_body(&statement.body);
    }

    pub(super) fn emit_for_binding(&mut self, binding: &ForBinding) {
        match binding {
            ForBinding::Variable(declaration) => {
                self.emit_glued_leading_comments(declaration.range.start());
                self.emit_variable_head(declaration);
            }
            ForBinding::Target(target) => {
                self.emit_glued_leading_comments(target.range().start());
                self.emit_assignment_target(target);
                self.emit_trailing_element_comments(target.range().end());
            }
        }
    }

    pub(super) fn emit_try(&mut self, statement: &TryStatement) {
        self.raw_mapped("try ", self.anchor);
        self.emit_block(&statement.block);
        if let Some(handler) = &statement.handler {
            let handler_range = handler.range();
            let handler = handler.data();
            self.newline();
            self.raw_mapped("catch", handler_range);
            if let Some(binding) = &handler.binding {
                self.raw(" (");
                self.emit_glued_leading_comments(binding.range().start());
                self.emit_pattern(binding);
                self.emit_trailing_element_comments(binding.range().end());
                self.raw_mapped_pos(")", binding.range().end());
            }
            self.raw(" ");
            self.emit_block(&handler.body);
        }
        if let Some(finalizer) = &statement.finalizer {
            self.newline();
            self.raw_mapped("finally ", finalizer.range());
            self.emit_block(finalizer);
        }
    }

    pub(super) fn emit_variable_head(&mut self, declaration: &VariableDeclaration) {
        self.raw_mapped(variable_kind_str(declaration.kind), declaration.range);
        self.raw(" ");
        for (index, declarator_node) in declaration.declarations.iter().enumerate() {
            if index > 0 {
                self.raw(", ");
            }
            let declarator = declarator_node.data();
            self.emit_leading_element_comments(declarator.binding.range().start());
            self.emit_pattern(&declarator.binding);
            if let Some(initializer) = &declarator.initializer {
                self.raw_mapped_pos(" = ", declarator.binding.range().end());
                self.emit_expression_prec(initializer, P_ASSIGN);
            }
            let declarator_end = declarator.initializer.as_ref().map_or_else(
                || declarator.binding.range().end(),
                |initializer| initializer.range().end(),
            );
            self.emit_trailing_element_comments(declarator_end);
        }
    }

    // ---- imports / exports (JavaScript) -----------------------------------

    pub(super) fn emit_import(&mut self, import: &ImportDeclaration, keep_types: bool) -> bool {
        if import.type_only && !keep_types {
            return false;
        }

        // A clause that resolves to no value bindings is fully type-only and is
        // erased in JavaScript (a bare side-effect import keeps its clause-less
        // form below).
        if !keep_types
            && !self.options.verbatim_module_syntax
            && let Some(clause) = &import.clause
        {
            let has_value = clause.default.is_some()
                || matches!(&clause.binding, Some(ImportBinding::Namespace(_)))
                || matches!(
                    &clause.binding,
                    Some(ImportBinding::Named(specifiers))
                        if specifiers
                            .iter()
                            .any(|s| matches!(s.data().mode, ImportSpecifierMode::Value))
                );
            if !has_value {
                return false;
            }
        }

        if keep_types {
            let start = self.anchor.start();
            self.raw_decl_leading("import ", start);
        } else {
            self.raw("import ");
        }
        if keep_types && import.type_only {
            self.raw("type ");
        }
        if let Some(clause) = &import.clause {
            let mut wrote = false;
            if let Some(default) = &clause.default {
                self.emit_ident(default);
                wrote = true;
            }
            if let Some(binding) = &clause.binding {
                match binding {
                    ImportBinding::Namespace(name) => {
                        if wrote {
                            self.raw(", ");
                        }
                        self.raw("* as ");
                        self.emit_ident(name);
                    }
                    ImportBinding::Named(specifiers) => {
                        if wrote {
                            self.raw(", ");
                        }
                        self.emit_named_imports(specifiers, keep_types);
                    }
                }
            }
            self.raw(" from ");
        }
        self.emit_string(&import.source);
        if let Some(attributes) = &import.attributes {
            self.emit_import_attributes(attributes);
        }
        self.raw(";");
        true
    }

    pub(super) fn emit_named_imports(
        &mut self,
        specifiers: &[ImportSpecifierNode],
        keep_types: bool,
    ) {
        let visible: Vec<&ImportSpecifierNode> = specifiers
            .iter()
            .filter(|s| keep_types || matches!(s.data().mode, ImportSpecifierMode::Value))
            .collect();
        if visible.is_empty() {
            self.raw("{}");
            return;
        }
        self.raw("{ ");
        for (index, specifier) in visible.iter().enumerate() {
            if index > 0 {
                self.raw(", ");
            }
            let specifier = specifier.data();
            if keep_types && matches!(specifier.mode, ImportSpecifierMode::TypeOnly) {
                self.raw("type ");
            }
            if self.module_name_matches_ident(&specifier.imported, &specifier.local) {
                self.emit_ident(&specifier.local);
            } else {
                self.emit_module_export_name(&specifier.imported);
                self.raw(" as ");
                self.emit_ident(&specifier.local);
            }
        }
        self.raw(" }");
    }

    pub(super) fn emit_import_attributes(&mut self, attributes: &ImportAttributes) {
        if attributes.entries.is_empty() {
            return;
        }
        self.raw(" with { ");
        for (index, entry) in attributes.entries.iter().enumerate() {
            if index > 0 {
                self.raw(", ");
            }
            self.emit_module_export_name(&entry.name);
            self.raw(": ");
            self.emit_string(&entry.value);
        }
        self.raw(" }");
    }

    pub(super) fn emit_double_quoted_string(&mut self, literal: &StringLiteralNode) {
        let requoted = self
            .generated_text(literal.id())
            .is_none()
            .then(|| self.source_slice(literal.range()))
            .flatten()
            .and_then(|text| text.strip_prefix('\'')?.strip_suffix('\''))
            .filter(|inner| !inner.contains(['"', '\\']))
            .map(|inner| format!("\"{inner}\""));
        match requoted {
            Some(text) => self.raw_mapped(&text, literal.range()),
            None => self.emit_string(literal),
        }
    }

    pub(super) fn emit_import_equals_js(&mut self, import: &ImportEqualsDeclaration) {
        self.raw("const ");
        self.emit_ident(&import.local);
        self.raw(" = ");
        match &import.reference {
            ExternalModuleReference::Require(source) => {
                self.raw("require(");
                self.emit_double_quoted_string(source);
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

    pub(super) fn emit_export_js(&mut self, export: &ExportDeclaration) -> bool {
        match export {
            ExportDeclaration::Named(ExportNamedDeclaration::Declaration(inner)) => {
                if !self.js_statement_emits(inner) {
                    // Trigger any recovery diagnostics without a dangling `export`.
                    self.emit_statement(inner);
                    return false;
                }
                if let Statement::Class(class) = inner.data() {
                    self.emit_decorators_block(&class.decorators);
                    self.raw("export ");
                    self.emit_class_core_js(class);
                    return true;
                }
                self.raw("export ");
                self.emit_statement(inner)
            }
            ExportDeclaration::Named(ExportNamedDeclaration::Specifiers {
                type_only,
                specifiers,
                source,
                attributes,
            }) => {
                if *type_only {
                    return false;
                }
                let visible: Vec<&ExportSpecifierNode> = specifiers
                    .iter()
                    .filter(|s| matches!(s.data().mode, ExportSpecifierMode::Value))
                    .collect();
                let loads_module = self.options.verbatim_module_syntax && source.is_some();
                if visible.is_empty() && !loads_module {
                    return false;
                }
                if visible.is_empty() {
                    self.raw("export {}");
                } else {
                    self.raw("export { ");
                    for (index, specifier) in visible.iter().enumerate() {
                        if index > 0 {
                            self.raw(", ");
                        }
                        self.emit_export_specifier(specifier.data(), false);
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
                if all.type_only {
                    return false;
                }
                self.raw("export * ");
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
                    self.raw("export default ");
                    let function_range = self
                        .keyword_start_before(self.anchor.end(), "function")
                        .map_or(self.anchor, |start| {
                            TextRange::new(start, self.anchor.end()).unwrap_or(self.anchor)
                        });
                    self.emit_function_declaration_js(function, function_range);
                    true
                }
                ExportDefaultValue::Class(class) => {
                    self.emit_decorators_block(&class.decorators);
                    self.raw("export default ");
                    self.emit_class_core_js(class);
                    true
                }
                ExportDefaultValue::Interface(_) => false,
                ExportDefaultValue::Expression(expression) => {
                    self.raw("export default ");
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
                self.raw("export default ");
                self.emit_expression_prec(expression, P_ASSIGN);
                self.raw(";");
                true
            }
        }
    }

    pub(super) fn emit_export_specifier(&mut self, specifier: &ExportSpecifier, keep_type: bool) {
        if keep_type && matches!(specifier.mode, ExportSpecifierMode::TypeOnly) {
            self.raw("type ");
        }
        if self.module_names_match(&specifier.local, &specifier.exported) {
            self.emit_module_export_name(&specifier.local);
        } else {
            self.emit_module_export_name(&specifier.local);
            self.raw(" as ");
            self.emit_module_export_name(&specifier.exported);
        }
    }

    pub(super) fn js_statement_emits(&self, statement: &Stmt) -> bool {
        match statement.data() {
            Statement::Interface(_)
            | Statement::TypeAlias(_)
            | Statement::Declare(_)
            | Statement::Namespace(_)
            | Statement::Empty => false,
            Statement::Function(function) => function.function.body.is_some(),
            Statement::Import(import) => !import.type_only,
            Statement::Enum(declaration) => !declaration.is_const,
            _ => true,
        }
    }

    // =======================================================================
    // enum lowering (JavaScript)
    // =======================================================================

    /// The rewriter lowers every enum it has facts for, so one that reaches
    /// the printer is either erased or has none.
    pub(super) fn emit_enum_js(&mut self, declaration: &EnumDeclaration) -> bool {
        if !declaration.is_const {
            self.diag_here(
                codes::ENUM_FACTS_UNAVAILABLE,
                "runtime enum lowering requires checked enum facts",
            );
        }
        false
    }

    pub(super) fn emit_enum_scalar(&mut self, scalar: &EnumScalar) {
        match scalar {
            EnumScalar::Number(value) => self.raw(&enum_number_lexeme(value.to_f64())),
            EnumScalar::String(value) => self.emit_enum_string(value),
        }
    }

    pub(super) fn emit_enum_string(&mut self, value: &bamts_bytecode::EcmaString) {
        self.raw("\"");
        self.raw(&enum_string_lexeme(value));
        self.raw("\"");
    }

    // =======================================================================
    // functions / classes (JavaScript)
    // =======================================================================

    pub(super) fn emit_function_declaration_js(
        &mut self,
        function: &FunctionLike,
        range: TextRange,
    ) {
        if function.is_async {
            self.raw_mapped_char("async ", range, 'a', 5);
        }
        let keyword_pos = function
            .name
            .as_ref()
            .and_then(|name| self.keyword_start_before(name.range().start(), "function"))
            .unwrap_or(range.start());
        self.raw_mapped_token("function", keyword_pos, 8);
        if function.is_generator {
            self.raw_mapped_char("*", range, '*', 1);
        }
        if let Some(name) = &function.name {
            self.raw(" ");
            self.emit_ident(name);
        }
        let temp_scope = self.open_param_temp_scope(&function.parameters);
        self.emit_params_js(&function.parameters, range);
        self.raw(" ");
        self.emit_function_body_js(function.body.as_ref());
        if temp_scope {
            self.close_param_temp_scope();
        }
    }

    pub(super) fn emit_function_expression_js(
        &mut self,
        function: &FunctionLike,
        range: TextRange,
    ) {
        if function.is_async {
            self.raw_mapped_char("async ", range, 'a', 5);
        }
        let keyword_pos = function
            .name
            .as_ref()
            .and_then(|name| self.keyword_start_before(name.range().start(), "function"))
            .unwrap_or(range.start());
        self.raw_mapped_token("function", keyword_pos, 8);
        if function.is_generator {
            self.raw_mapped_char("*", range, '*', 1);
        }
        if let Some(name) = &function.name {
            self.raw(" ");
            self.emit_ident(name);
        } else {
            // Anonymous expressions carry a synthesized space before the
            // parameter list (`function (val)`, `function* ()`, even async):
            // authority FunctionExpression1_es6, asyncAwaitIsolatedModules,
            // and 2dArrays all print it; named forms bind the space to the
            // name instead.
            self.raw(" ");
        }
        let temp_scope = self.open_param_temp_scope(&function.parameters);
        self.emit_params_js(&function.parameters, range);
        self.raw(" ");
        self.emit_function_body_js(function.body.as_ref());
        if temp_scope {
            self.close_param_temp_scope();
        }
    }

    pub(super) fn emit_arrow_js(&mut self, arrow: &ArrowFunction, range: TextRange) {
        if arrow.is_async {
            self.raw_mapped_char("async ", range, 'a', 5);
        }
        let temp_scope = self.open_param_temp_scope(&arrow.parameters);
        if self.arrow_params_authored_bare(arrow) {
            // tsc preserves the authored bare form for a single plain
            // identifier parameter (`props => {`); parenthesized forms keep
            // their parens (arrowFunctionContexts).
            if let Some(parameter) = arrow.parameters.first() {
                self.emit_pattern(&parameter.data().binding);
            }
        } else {
            self.emit_params_js(&arrow.parameters, range);
        }
        let arrow_pos = self
            .source_pos_of(
                TextRange::new(self.params_source_end(&arrow.parameters), range.end())
                    .unwrap_or(range),
                '=',
            )
            .unwrap_or(range.end());
        self.raw_mapped_token(" => ", arrow_pos, 2);
        match &arrow.body {
            FunctionBody::Block(block) => {
                self.emit_block_with_braces(block, block.range(), BlockLayout::FunctionBody);
            }
            FunctionBody::Expression(expression) => {
                if !self.starts_parenthesized(expression)
                    && self.leads_with_bad_token_objects_only(expression)
                {
                    self.raw("(");
                    self.emit_expression_prec(expression, 0);
                    self.raw(")");
                } else {
                    self.emit_expression_prec(expression, P_ASSIGN);
                }
            }
            FunctionBody::Missing(_) => {
                self.diag_here(
                    codes::MISSING_STATEMENT,
                    "cannot emit a missing function body",
                );
                self.raw("{}");
            }
        }
        if temp_scope {
            self.close_param_temp_scope();
        }
    }
    /// Whether a parameter list carries a rest-lowering temporary: its
    /// binding is a bare `_t` placeholder that must resolve inside the
    /// function's own temp scope, which opens before the parameter list.
    pub(super) fn params_need_temp_scope(&self, parameters: &[ParameterNode]) -> bool {
        parameters
            .iter()
            .any(|parameter| match parameter.data().binding.data() {
                BindingPattern::Identifier(ident) => self
                    .text(ident.data().token())
                    .is_some_and(TempNames::is_parameter_placeholder),
                _ => false,
            })
    }

    /// Opens the function temp scope before the parameter list when it
    /// carries a rest temporary; the matching [`Self::close_param_temp_scope`]
    /// runs after the body.
    pub(super) fn open_param_temp_scope(&mut self, parameters: &[ParameterNode]) -> bool {
        if !self.params_need_temp_scope(parameters) {
            return false;
        }
        self.temp_names.enter();
        self.param_scope_marks.push(self.temp_names.depth());
        true
    }

    /// Closes a scope [`Self::open_param_temp_scope`] opened. A block body
    /// already consumed the mark and reused the scope, so only an
    /// expression or missing body still holds it.
    pub(super) fn close_param_temp_scope(&mut self) {
        if self.param_scope_marks.last() == Some(&self.temp_names.depth()) {
            self.param_scope_marks.pop();
        }
        self.temp_names.exit();
    }

    pub(super) fn emit_function_body_js(&mut self, body: Option<&FunctionBody>) {
        match body {
            Some(FunctionBody::Block(block)) => {
                self.emit_block_with_braces(block, block.range(), BlockLayout::FunctionBody);
            }
            Some(FunctionBody::Expression(expression)) => {
                self.raw("{ return ");
                self.emit_expression_prec(expression, 0);
                self.raw("; }");
            }
            Some(FunctionBody::Missing(_)) | None => {
                self.diag_here(
                    codes::MISSING_STATEMENT,
                    "cannot emit a missing function body",
                );
                self.raw("{}");
            }
        }
    }

    pub(super) fn emit_params_js(&mut self, parameters: &[ParameterNode], window: TextRange) {
        // tsc leaves an empty parameter list unmapped: only the callee name
        // carries a segment (e.g. `constructor() {`), while each token of a
        // non-empty list (`(`, params, separators, `)`) is mapped individually.
        let has_params = parameters
            .iter()
            .any(|parameter| !self.is_this_parameter(parameter.data()));
        if !has_params {
            match self.source_pos_of(window, '(') {
                Some(open) => {
                    let open_end = Utf16Pos::new(open.get().saturating_add(1));
                    let close = TextRange::new(open_end, window.end())
                        .ok()
                        .and_then(|after| self.source_pos_of(after, ')'))
                        .unwrap_or(open_end);
                    self.raw("(");
                    self.emit_empty_paren_comments(open_end, close);
                    self.raw(")");
                }
                None => self.raw("()"),
            }
            return;
        }
        let open = self.source_pos_of(window, '(').unwrap_or(window.start());
        self.raw_mapped_token("(", open, 1);
        let mut cursor = Utf16Pos::new(open.get().saturating_add(1));
        let mut first = true;
        let mut last_end = cursor;
        for parameter in parameters {
            let parameter = parameter.data();
            if self.is_this_parameter(parameter) {
                continue;
            }
            if !first {
                let limit = parameter.binding.range().start();
                self.emit_trailing_element_comments(last_end);
                self.emit_list_break_before(cursor, limit, ',');
                self.mapped_list_separator_from(cursor, limit);
            }
            first = false;
            let element_start = parameter.decorators.first().map_or_else(
                || parameter.binding.range().start(),
                |decorator| decorator.range().start(),
            );
            self.emit_leading_element_comments(element_start);
            self.emit_decorators_inline(&parameter.decorators);
            self.emit_pattern(&parameter.binding);
            if let Some(initializer) = &parameter.initializer {
                self.raw_mapped_pos(" = ", parameter.binding.range().end());
                self.emit_expression_prec(initializer, P_ASSIGN);
            }
            last_end = parameter.initializer.as_ref().map_or_else(
                || parameter.binding.range().end(),
                |initializer| initializer.range().end(),
            );
            cursor = last_end;
        }
        self.emit_trailing_element_comments(last_end);
        let close = self
            .source_pos_of(
                TextRange::new(last_end, window.end()).unwrap_or(window),
                ')',
            )
            .unwrap_or(last_end);
        let break_from = if self.options.remove_comments {
            last_end
        } else {
            self.trailing_element_comments(last_end)
                .last()
                .map_or(last_end, |comment| comment.end())
        };
        let past_close = Utf16Pos::new(close.get().saturating_add(1));
        self.emit_list_break_before(break_from, past_close, ')');
        self.raw_mapped_token(")", close, 1);
    }
    pub(super) fn is_this_parameter(&self, parameter: &Parameter) -> bool {
        if let BindingPattern::Identifier(ident) = parameter.binding.data() {
            matches!(self.text(ident.data().token()), Some("this"))
        } else {
            false
        }
    }

    pub(super) fn emit_decorator(&mut self, decorator: &DecoratorNode) {
        self.raw("@");
        self.emit_expression_prec(&decorator.data().expression, P_ASSIGN);
    }

    pub(super) fn emit_decorators_inline(&mut self, decorators: &[DecoratorNode]) {
        for decorator in decorators {
            self.emit_decorator(decorator);
            self.raw(" ");
        }
    }

    pub(super) fn emit_decorators_block(&mut self, decorators: &[DecoratorNode]) {
        for decorator in decorators {
            self.emit_decorator(decorator);
            self.newline();
        }
    }

    pub(super) fn emit_class_js(&mut self, class: &ClassDeclaration) {
        self.emit_decorators_block(&class.decorators);
        self.emit_class_core_js(class);
    }

    pub(super) fn emit_class_core_js(&mut self, class: &ClassDeclaration) {
        let range = self.anchor;
        let keyword_pos = class
            .name
            .as_ref()
            .and_then(|name| self.keyword_start_before(name.range().start(), "class"))
            .unwrap_or(range.start());
        self.raw_mapped_token("class", keyword_pos, 5);
        if let Some(name) = &class.name {
            self.raw(" ");
            self.emit_ident(name);
        }
        if let Some(heritage) = &class.extends {
            let extends_pos = self
                .keyword_start_before(heritage.expression.range().start(), "extends")
                .unwrap_or(range.end());
            self.raw_mapped_token(" extends ", extends_pos, 7);
            self.emit_expression_prec(&heritage.expression, P_CALL_MEMBER);
        }
        self.raw(" ");
        self.emit_class_body_js(&class.members, range);
    }

    pub(super) fn emit_class_body_js(&mut self, members: &[ClassMemberNode], range: TextRange) {
        self.raw("{");
        let has = members
            .iter()
            .any(|member| self.class_member_emits_js(member.data()));
        if has {
            self.newline();
            self.indent += 1;
        }
        for member in members {
            if self.class_member_emits_js(member.data()) {
                self.queue_member_comments(member.range().start());
            }
            let emitted = self.emit_class_member_js(member.data());
            self.pending_comments.clear();
            if emitted {
                self.newline();
            }
        }
        if has {
            self.indent -= 1;
        } else {
            self.newline();
        }
        self.raw_mapped_eol("}", range, '}');
    }

    pub(super) fn class_member_emits_js(&self, member: &ClassMember) -> bool {
        match member {
            ClassMember::Constructor(_) | ClassMember::StaticBlock(_) | ClassMember::Semicolon => {
                true
            }
            ClassMember::Method(method) => {
                method.function.body.is_some() && !method.modifiers.is_abstract
            }
            ClassMember::Property(property) => {
                !property.modifiers.is_abstract && !property.modifiers.is_declare
            }
            ClassMember::AutoAccessor(accessor) => {
                !accessor.modifiers.is_abstract && !accessor.modifiers.is_declare
            }
            ClassMember::IndexSignature(_) | ClassMember::Missing(_) => false,
        }
    }

    pub(super) fn emit_class_member_js(&mut self, member: &ClassMember) -> bool {
        match member {
            ClassMember::Constructor(constructor) => {
                self.emit_decorators_block(&constructor.decorators);
                self.emit_constructor_js(constructor);
                true
            }
            ClassMember::Method(method) => {
                if method.function.body.is_none() || method.modifiers.is_abstract {
                    return false;
                }
                self.emit_decorators_block(&method.function.decorators);
                self.emit_method_js(method);
                true
            }
            ClassMember::Property(property) => {
                if property.modifiers.is_abstract || property.modifiers.is_declare {
                    return false;
                }
                self.emit_decorators_block(&property.decorators);
                if property.modifiers.is_static {
                    self.raw("static ");
                }
                self.emit_property_name(&property.name);
                if let Some(initializer) = &property.initializer {
                    self.raw(" = ");
                    self.emit_expression_prec(initializer, P_ASSIGN);
                }
                self.raw(";");
                true
            }
            ClassMember::AutoAccessor(accessor) => {
                if accessor.modifiers.is_abstract || accessor.modifiers.is_declare {
                    return false;
                }
                self.emit_decorators_block(&accessor.decorators);
                if accessor.modifiers.is_static {
                    self.raw("static ");
                }
                self.raw("accessor ");
                self.emit_property_name(&accessor.name);
                if let Some(initializer) = &accessor.initializer {
                    self.raw(" = ");
                    self.emit_expression_prec(initializer, P_ASSIGN);
                }
                self.raw(";");
                true
            }
            ClassMember::StaticBlock(block) => {
                self.raw("static ");
                self.emit_block_with_braces(block, block.range(), BlockLayout::StaticInitBody);
                true
            }
            ClassMember::IndexSignature(_) => false,
            ClassMember::Missing(_) => {
                self.diag_here(codes::MISSING_MEMBER, "cannot emit a missing class member");
                false
            }
            ClassMember::Semicolon => {
                self.raw(";");
                true
            }
        }
    }

    pub(super) fn emit_method_js(&mut self, method: &MethodDeclaration) {
        let range = self.anchor;
        if method.modifiers.is_static {
            self.raw_mapped_char("static ", range, 's', 6);
        }
        match method.modifier {
            PropertyModifier::Get => self.raw_mapped_char("get ", range, 'g', 3),
            PropertyModifier::Set => self.raw_mapped_char("set ", range, 's', 3),
            PropertyModifier::None => {
                if method.function.is_async {
                    self.raw_mapped_char("async ", range, 'a', 5);
                }
                if method.function.is_generator {
                    self.raw_mapped_char("*", range, '*', 1);
                }
            }
        }
        self.emit_property_name(&method.name);
        let temp_scope = self.open_param_temp_scope(&method.function.parameters);
        self.emit_params_js(&method.function.parameters, self.anchor);
        self.raw(" ");
        self.emit_function_body_js(method.function.body.as_ref());
        if temp_scope {
            self.close_param_temp_scope();
        }
    }

    pub(super) fn emit_constructor_js(&mut self, constructor: &ConstructorDeclaration) {
        let range = self.anchor;
        let keyword_pos = self.source_pos_of(range, 'c').unwrap_or(range.start());
        self.raw_mapped_token("constructor", keyword_pos, 11);
        let temp_scope = self.open_param_temp_scope(&constructor.parameters);
        self.emit_params_js(&constructor.parameters, self.anchor);
        self.raw(" ");

        let injections: Vec<&ParameterNode> = constructor
            .parameters
            .iter()
            .filter(|parameter| is_parameter_property(parameter.data()))
            .collect();
        let body = constructor.body.data();
        // An injection-free constructor body is an ordinary function-family
        // body: empty, preserved-single-line, and expanded layouts all come
        // from the one shared block rule (the next census correction lands
        // there alone). Injections keep the expanded path below.
        if injections.is_empty() {
            self.emit_block_with_braces(
                &constructor.body,
                constructor.body.range(),
                BlockLayout::FunctionBody,
            );
            if temp_scope {
                self.close_param_temp_scope();
            }
            return;
        }
        self.raw("{");
        self.newline();
        self.indent += 1;
        for parameter in injections {
            if let BindingPattern::Identifier(name) = parameter.data().binding.data() {
                self.raw("this.");
                self.emit_ident(name);
                self.raw(" = ");
                self.emit_ident(name);
                self.raw(";");
                self.newline();
            } else {
                self.diag(
                    codes::MISSING_TARGET,
                    "parameter property must bind a plain identifier",
                    parameter.range(),
                );
            }
        }
        self.emit_statement_list(&body.statements);
        self.indent -= 1;
        self.raw_mapped_char_end("}", range, '}');
        if temp_scope {
            self.close_param_temp_scope();
        }
    }
}
