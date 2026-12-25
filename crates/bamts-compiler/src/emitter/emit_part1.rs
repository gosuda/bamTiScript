use super::*;

impl<'a> Emitter<'a> {
    // ---- low level output -------------------------------------------------

    pub(super) fn raw(&mut self, text: &str) {
        if text.is_empty() {
            return;
        }
        self.flush_indent();
        self.write_text(text);
    }

    /// Writes `text` and records a source-map mapping from the current
    /// generated position to the source position of `range.start()`.
    ///
    /// Unlike the old `mark` + `raw` deferred pattern, this records the
    /// mapping immediately after flushing indentation but before writing
    /// the text, so the generated column is exactly where `text` begins.
    /// `range` should be the source range of the token or node being
    /// written; `range.end()` is tracked for the next EOL mapping.
    pub(super) fn raw_mapped(&mut self, text: &str, range: TextRange) {
        if text.is_empty() {
            return;
        }
        self.flush_indent();
        self.record_mapping(range);
        self.last_mapped_end = Some(range);
        self.write_text(text);
    }

    /// Like `raw_mapped` but records the mapping at a specific source position
    /// rather than a range start. Used for synthetic punctuation whose source
    /// position is derived (e.g. the space before `=` in `var x = 1`).
    pub(super) fn raw_mapped_pos(&mut self, text: &str, pos: Utf16Pos) {
        if text.is_empty() {
            return;
        }
        let range = TextRange::new(pos, pos)
            .unwrap_or(TextRange::new(Utf16Pos::ZERO, Utf16Pos::ZERO).unwrap());
        self.raw_mapped(text, range);
    }

    /// Writes `text` and maps it to a source token of `width` UTF-16 units
    /// starting at `pos`, advancing `last_mapped_end` past the token so the
    /// following end-of-line mapping lands just after it, as in tsc segments.
    pub(super) fn raw_mapped_token(&mut self, text: &str, pos: Utf16Pos, width: usize) {
        if text.is_empty() {
            return;
        }
        let end = Utf16Pos::new(pos.get().saturating_add(width));
        match TextRange::new(pos, end) {
            Ok(range) => self.raw_mapped(text, range),
            Err(_) => self.raw_mapped_pos(text, pos),
        }
    }

    /// UTF-16 position of the first `ch` occurring in the source within `range`.
    pub(super) fn source_pos_of(&self, range: TextRange, ch: char) -> Option<Utf16Pos> {
        let start_byte = self.source.utf16_to_byte(range.start()).ok()?;
        let end_byte = self.source.utf16_to_byte(range.end()).ok()?;
        let text = self.source.as_str().get(start_byte..end_byte)?;
        let index = text.find(ch)?;
        Some(Utf16Pos::new(
            range.start().get() + utf16_len(&text[..index]),
        ))
    }

    /// UTF-16 position of the last `ch` occurring in the source within `range`.
    pub(super) fn source_pos_of_last(&self, range: TextRange, ch: char) -> Option<Utf16Pos> {
        let start_byte = self.source.utf16_to_byte(range.start()).ok()?;
        let end_byte = self.source.utf16_to_byte(range.end()).ok()?;
        let text = self.source.as_str().get(start_byte..end_byte)?;
        let index = text.rfind(ch)?;
        Some(Utf16Pos::new(
            range.start().get() + utf16_len(&text[..index]),
        ))
    }

    /// Whether a clause's statement was authored on the line of its `case`
    /// or `default`; tsc keeps a clause's only statement there.
    pub(super) fn starts_on_the_clause_line(&self, clause: TextRange, statement: &Stmt) -> bool {
        if statement.range().end() > self.authored_len {
            return false;
        }
        TextRange::new(clause.start(), statement.range().start())
            .is_ok_and(|lead| !self.source.spans_multiple_lines(lead))
    }
    /// Whether `id` is a synthesized node produced by the rewriter.
    pub(super) fn is_synthesized(&self, id: NodeId) -> bool {
        self.synthesized.is_some_and(|set| set.contains(&id))
    }

    pub(super) fn takes_alternate_layout(&self, id: NodeId) -> bool {
        self.alternate_layout.is_some_and(|set| set.contains(&id))
    }

    /// Whether a node with `id` and `range` preserves single-line emit:
    /// not synthesized, range non-empty, range within authored text, and
    /// the source text does not span multiple lines.
    pub(super) fn preserves_single_line(&self, id: NodeId, range: TextRange) -> bool {
        if self.is_synthesized(id) {
            return false;
        }
        if range.start() == range.end() {
            return false;
        }
        // Mint gate: a parser-assigned id (below the rewriter floor) must
        // have a range within the authored content. NameBank::intern appends
        // to the extended text, so a range past `authored_len` on a
        // non-synthesized id indicates a lowering bug.
        debug_assert!(
            id.get() >= self.synthesized_floor || range.end() <= self.authored_len,
            "parser id {id:?} has range past authored_len"
        );
        if range.end() > self.authored_len {
            return false;
        }
        !self.source.spans_multiple_lines(range)
    }

    /// Whether a node is authored (not synthesized, range within the
    /// authored text). The empty-body layout gate keys on this before
    /// consulting authored line structure.
    pub(super) fn node_spans_authored_lines<T>(&self, node: &Node<T>) -> bool {
        if self.is_synthesized(node.id()) {
            return false;
        }
        node.range().end() <= self.authored_len
    }

    /// Thin wrapper: checks a single AST node by its id and range.
    pub(super) fn node_preserves_single_line<T>(&self, node: &Node<T>) -> bool {
        self.preserves_single_line(node.id(), node.range())
    }

    /// Maps `text` to the source position of `ch` inside `range`, falling back
    /// to `range.start()` when the character cannot be located.
    pub(super) fn raw_mapped_char(&mut self, text: &str, range: TextRange, ch: char, width: usize) {
        let pos = self.source_pos_of(range, ch).unwrap_or(range.start());
        self.raw_mapped_token(text, pos, width);
    }

    /// Maps `text` to the last `ch` inside `range` (closing punctuation sits at
    /// the tail of the owning node), falling back to the last unit of `range`.
    pub(super) fn raw_mapped_char_end(&mut self, text: &str, range: TextRange, ch: char) {
        let pos = self
            .source_pos_of_last(range, ch)
            .unwrap_or_else(|| Utf16Pos::new(range.end().get().saturating_sub(1)));
        self.raw_mapped_token(text, pos, 1);
    }

    /// Writes `text` without a glyph segment, then sets `last_mapped_end` to
    /// the source position just past the last `ch` in `range`. The next
    /// `newline()` emits an EOL segment at that position — matching tsc's
    /// convention for class-body close braces, which get an EOL segment but no
    /// glyph segment.
    pub(super) fn raw_mapped_eol(&mut self, text: &str, range: TextRange, ch: char) {
        self.raw(text);
        let pos = self
            .source_pos_of_last(range, ch)
            .unwrap_or_else(|| Utf16Pos::new(range.end().get().saturating_sub(1)));
        if let Ok(end) = TextRange::new(pos, Utf16Pos::new(pos.get() + 1)) {
            self.last_mapped_end = Some(end);
        }
    }

    /// Maps the `, ` separator to the comma between two list elements.
    pub(super) fn raw_mapped_list_separator(&mut self, previous_end: Utf16Pos, next: TextRange) {
        if let Some(window) = TextRange::new(previous_end, next.start())
            .ok()
            .filter(|range| !range.is_empty())
            && let Some(pos) = self.source_pos_of(window, ',')
        {
            self.raw_mapped_token(", ", pos, 1);
            return;
        }
        self.raw_mapped_pos(", ", next.start());
    }

    /// Emits the `, ` separator preceding a list element, anchoring the comma
    /// to its own source position found between `cursor` and `limit`. Returns
    /// the position just past the comma, or `cursor` when it cannot be located.
    pub(super) fn mapped_list_separator_from(
        &mut self,
        cursor: Utf16Pos,
        limit: Utf16Pos,
    ) -> Utf16Pos {
        if let Some(window) = TextRange::new(cursor, limit)
            .ok()
            .filter(|range| !range.is_empty())
            && let Some(pos) = self.source_pos_of(window, ',')
        {
            self.raw_mapped_token(", ", pos, 1);
            return Utf16Pos::new(pos.get().saturating_add(1));
        }
        self.raw_mapped_pos(", ", cursor);
        cursor
    }

    /// Start position of `keyword` when it is the word immediately preceding
    /// `pos` in the source, ignoring intervening whitespace.
    pub(super) fn keyword_start_before(&self, pos: Utf16Pos, keyword: &str) -> Option<Utf16Pos> {
        let end_byte = self.source.utf16_to_byte(pos).ok()?;
        let text = self.source.as_str().get(..end_byte)?;
        let trimmed = text.trim_end();
        let start = trimmed.len().checked_sub(keyword.len())?;
        if !trimmed[start..].starts_with(keyword) {
            return None;
        }
        let boundary_ok = trimmed[..start].chars().next_back().is_none_or(|previous| {
            !(previous.is_alphanumeric() || previous == '_' || previous == '$')
        });
        if !boundary_ok {
            return None;
        }
        self.source.byte_to_utf16(start).ok()
    }

    /// End position of the last parameter, for use as a scan window start.
    pub(super) fn params_source_end(&self, parameters: &[ParameterNode]) -> Utf16Pos {
        parameters.last().map_or(Utf16Pos::ZERO, |parameter| {
            let parameter = parameter.data();
            parameter.initializer.as_ref().map_or_else(
                || parameter.binding.range().end(),
                |initializer| initializer.range().end(),
            )
        })
    }

    /// Records an end-of-line mapping: the current generated column
    /// (after the last token on this line, before the newline) maps to
    /// the source position just past the last mapped token's end.
    pub(super) fn end_of_line(&mut self) {
        let Some(builder) = self.map.as_mut() else {
            return;
        };
        let Some(range) = self.last_mapped_end else {
            return;
        };
        let Ok((line, column)) = self.source.line_column(range.end()) else {
            return;
        };
        builder.add_mapping(
            self.source_name,
            LineColumn::new(self.generated_line, self.generated_column),
            LineColumn::new(line, column),
            None,
        );
    }

    pub(super) fn newline(&mut self) {
        if self.map.is_some() {
            self.end_of_line();
        }
        self.out.push_str(self.options.newline.as_str());
        if self.map.is_some() {
            self.generated_line += 1;
            self.generated_column = 0;
            self.pending_cr = false;
        }
        self.pending_indent = true;
    }

    /// Flushes pending indentation, updating `generated_column`.
    pub(super) fn flush_indent(&mut self) {
        if !self.pending_comments.is_empty() {
            self.flush_comments();
        }
        if self.pending_indent {
            let spaces = self.indent * self.options.indent_width as usize;
            for _ in 0..spaces {
                self.out.push(' ');
            }
            if self.map.is_some() {
                if spaces > 0 {
                    self.pending_cr = false;
                }
                self.generated_column += spaces;
            }
            self.pending_indent = false;
        }
    }

    /// Writes text to `out`, tracking `generated_line` / `generated_column`
    /// across all five ECMAScript line terminators including split CRLF pairs.
    pub(super) fn write_text(&mut self, text: &str) {
        if self.map.is_some() {
            for ch in text.chars() {
                match ch {
                    '\r' => {
                        self.generated_line += 1;
                        self.generated_column = 0;
                        self.pending_cr = true;
                    }
                    '\n' => {
                        if self.pending_cr {
                            self.pending_cr = false;
                        } else {
                            self.generated_line += 1;
                            self.generated_column = 0;
                        }
                    }
                    '\u{2028}' | '\u{2029}' => {
                        self.generated_line += 1;
                        self.generated_column = 0;
                        self.pending_cr = false;
                    }
                    _ => {
                        self.pending_cr = false;
                        self.generated_column += ch.len_utf16();
                    }
                }
            }
        }
        self.out.push_str(text);
    }

    /// Returns the current indentation level in spaces.
    pub(super) fn current_indent_spaces(&self) -> usize {
        self.indent * self.options.indent_width as usize
    }
    /// Records the current generated position against the original position
    /// of `range.start()`.
    pub(super) fn record_mapping(&mut self, range: TextRange) {
        let Some(builder) = self.map.as_mut() else {
            return;
        };
        let Ok((line, column)) = self.source.line_column(range.start()) else {
            return;
        };
        builder.add_mapping(
            self.source_name,
            LineColumn::new(self.generated_line, self.generated_column),
            LineColumn::new(line, column),
            None,
        );
    }

    pub(super) fn raw_decl_leading(&mut self, text: &str, start: Utf16Pos) {
        self.flush_indent();
        if self.generated_column == self.current_indent_spaces() {
            let anchor = self.decl_first_start.take().unwrap_or(start);
            let end = Utf16Pos::new(anchor.get().saturating_add(utf16_len(text)));
            if let Ok(range) = TextRange::new(anchor, end) {
                self.raw_mapped(text, range);
                return;
            }
        }
        self.raw(text);
    }

    pub(super) fn diag(&mut self, code: DiagnosticCode, message: &'static str, range: TextRange) {
        self.diagnostics
            .push(Diagnostic::error(code, self.source_id, range, message));
    }

    pub(super) fn diag_here(&mut self, code: DiagnosticCode, message: &'static str) {
        let range = self.anchor;
        self.diag(code, message, range);
    }

    /// Zero-copy lexeme for a token, or `None` for an invalid slice.
    pub(super) fn text(&self, token: &Token) -> Option<&'a str> {
        if token.is_missing() {
            return Some("");
        }
        let source: &'a SourceText = self.source;
        let range = token.range();
        let start = source.utf16_to_byte(range.start()).ok()?;
        let end = source.utf16_to_byte(range.end()).ok()?;
        source.as_str().get(start..end)
    }

    pub(super) fn emit_token(&mut self, token: &Token) {
        let range = token.range();
        match self.text(token) {
            Some(text) => self.raw_mapped(text, range),
            None => {
                self.diag(
                    codes::UNRESOLVED_TOKEN,
                    "token text is not a valid slice of the source",
                    range,
                );
            }
        }
    }

    /// The final name of a rewriter temporary placeholder, or `None` for any
    /// other identifier.
    pub(super) fn temp_name(&mut self, ident: &IdentifierNode) -> Option<String> {
        if ident.id().get() < self.synthesized_floor {
            return None;
        }
        let text = self.text(ident.data().token())?;
        TempNames::is_placeholder(text).then(|| self.temp_names.resolve(text))
    }

    pub(super) fn emit_ident(&mut self, ident: &IdentifierNode) {
        let range = ident.range();
        if let Some(text) = self.generated_text(ident.id()).map(str::to_owned) {
            self.raw_mapped(&text, range);
        } else if let Some(name) = self.temp_name(ident) {
            self.raw_mapped(&name, range);
        } else {
            self.emit_token(ident.data().token());
        }
    }

    pub(super) fn emit_string(&mut self, literal: &StringLiteralNode) {
        if let Some(text) = self.generated_text(literal.id()) {
            let mut quoted = String::with_capacity(text.len() + 2);
            quoted.push('"');
            for character in text.chars() {
                match character {
                    '"' => quoted.push_str("\\\""),
                    '\\' => quoted.push_str("\\\\"),
                    '\n' => quoted.push_str("\\n"),
                    '\r' => quoted.push_str("\\r"),
                    '\t' => quoted.push_str("\\t"),
                    '\u{2028}' => quoted.push_str("\\u2028"),
                    '\u{2029}' => quoted.push_str("\\u2029"),
                    character if character.is_control() => {
                        use std::fmt::Write;
                        write!(quoted, "\\u{:04x}", character as u32)
                            .expect("writing to a String cannot fail");
                    }
                    character => quoted.push(character),
                }
            }
            quoted.push('"');
            self.raw_mapped(&quoted, literal.range());
        } else {
            self.emit_token(literal.data().token());
        }
    }

    pub(super) fn generated_text(&self, id: NodeId) -> Option<&str> {
        self.jsx_plan.and_then(|plan| plan.generated_text.get(id))
    }

    // ---- module drivers ---------------------------------------------------

    /// Whether `statement` is the rewriter's `var <temporaries>;` for the file.
    pub(super) fn is_hoisted_temp_declaration(&self, statement: &Stmt) -> bool {
        let Statement::Variable(declaration) = statement.data() else {
            return false;
        };
        statement.id().get() >= self.synthesized_floor
            && declaration.kind == VariableKind::Var
            && !declaration.declarations.is_empty()
            && declaration.declarations.iter().all(|declarator| {
                let data = declarator.data();
                data.initializer.is_none()
                    && matches!(
                        data.binding.data(),
                        BindingPattern::Identifier(name)
                            if self
                                .text(name.data().token())
                                .is_some_and(TempNames::is_placeholder)
                    )
            })
    }

    pub(super) fn emit_lines(&mut self, text: &str) {
        for line in text.lines() {
            self.raw(line);
            self.newline();
        }
    }

    pub(super) fn emit_prelude_tail(&mut self) {
        if let Some(tail) = self.prelude_tail.filter(|tail| !tail.is_empty()) {
            self.emit_lines(tail);
        }
    }

    pub(super) fn emit_module_js(&mut self, statements: &[Stmt]) {
        let directives = statements
            .iter()
            .take_while(|statement| is_directive(statement))
            .count();
        let lead = directives
            + usize::from(
                statements
                    .get(directives)
                    .is_some_and(|statement| self.is_hoisted_temp_declaration(statement)),
            );
        let wrapper = self.module_wrapper;
        if let Some(wrapper) = wrapper {
            self.write_detached_comments();
            self.emit_lines(&wrapper.head);
            self.indent += 1;
            self.emit_lines(&wrapper.inner);
            if let Some(hoisted) = wrapper.hoisted {
                self.emit_statement_list(hoisted);
            }
            self.emit_lines(&wrapper.mid);
            self.indent += wrapper.body_indent;
        }
        if wrapper.is_none() {
            self.write_detached_comments();
        }
        self.emit_statement_list(&statements[..lead]);
        self.emit_prelude_tail();
        self.emit_statement_list(&statements[lead..]);
        if self.options.module_marker && !self.emitted_module_syntax {
            self.raw("export {};");
            self.newline();
        }
        self.write_closing_comments();
        if let Some(wrapper) = wrapper {
            self.indent -= wrapper.body_indent;
            self.indent -= 1;
            self.emit_lines(&wrapper.tail);
        }
    }

    pub(super) fn emit_module_decl(&mut self, file: &SourceFile) {
        self.decl_ambient = true;
        let is_module = crate::checker::source_is_module(file);
        let mut marks = ModuleScopeMarks::default();
        let mut deferred = Vec::new();
        for statement in file.statements() {
            if is_module && self.map.is_none() {
                let names = self.declared_names(statement);
                if !names.is_empty() {
                    deferred.push(DeferredDeclaration {
                        offset: self.out.len(),
                        statement,
                        names,
                    });
                    continue;
                }
            }
            if self.emit_declaration(statement) {
                self.newline();
                marks.record(statement);
            }
        }
        self.restore_referenced_declarations(&deferred, &mut marks);
        if is_module && marks.needs_marker() {
            self.raw("export {};");
            self.newline();
        }
    }

    /// A module's declaration file keeps a non-exported declaration only when
    /// the rest of the output names it, and an import only for the bindings
    /// that are named. Naming one declaration can name another, so this
    /// repeats until nothing more joins.
    pub(super) fn restore_referenced_declarations(
        &mut self,
        deferred: &[DeferredDeclaration<'_>],
        marks: &mut ModuleScopeMarks,
    ) {
        if deferred.is_empty() {
            return;
        }
        let mut used = declaration_identifiers(&self.out);
        let mut rendered: Vec<Option<String>> = vec![None; deferred.len()];
        let mut changed = true;
        while changed {
            changed = false;
            for (index, item) in deferred.iter().enumerate() {
                let is_import = matches!(item.statement.data(), Statement::Import(_));
                if rendered[index].is_some()
                    || is_import
                    || !item.names.iter().any(|name| used.contains(name))
                {
                    continue;
                }
                let Some(text) = self.render_declaration(item.statement) else {
                    continue;
                };
                used.extend(declaration_identifiers(&text));
                marks.record(item.statement);
                rendered[index] = Some(text);
                changed = true;
            }
        }
        for (index, item) in deferred.iter().enumerate() {
            if let Statement::Import(import) = item.statement.data()
                && let Some(pruned) = self.prune_import(import, &used)
            {
                marks.record(item.statement);
                rendered[index] = Some(self.render_import(&pruned));
            }
        }
        for (item, text) in deferred.iter().zip(rendered).rev() {
            if let Some(text) = text {
                self.out.insert_str(item.offset, &text);
            }
        }
    }

    pub(super) fn render_declaration(&mut self, statement: &Stmt) -> Option<String> {
        let saved = std::mem::take(&mut self.out);
        let emitted = self.emit_declaration(statement);
        if emitted {
            self.newline();
        }
        let text = std::mem::replace(&mut self.out, saved);
        emitted.then_some(text)
    }

    pub(super) fn render_import(&mut self, import: &ImportDeclaration) -> String {
        let saved = std::mem::take(&mut self.out);
        self.emit_import(import, true);
        self.newline();
        std::mem::replace(&mut self.out, saved)
    }

    /// The names a top-level declaration, or an import, binds. Empty for what
    /// a declaration file always keeps: exports, global and module
    /// augmentations, and side-effect imports.
    pub(super) fn declared_names(&self, statement: &Stmt) -> Vec<String> {
        let name = |ident: &IdentifierNode| self.text(ident.data().token()).map(str::to_owned);
        let single = |ident: Option<&IdentifierNode>| ident.and_then(name).into_iter().collect();
        match statement.data() {
            Statement::Variable(declaration) => {
                let mut names = Vec::new();
                for declarator in &declaration.declarations {
                    self.collect_pattern_names(&declarator.data().binding, &mut names);
                }
                names
            }
            Statement::Function(function) => single(function.function.name.as_ref()),
            Statement::Class(class) => single(class.name.as_ref()),
            Statement::Interface(interface) => single(Some(&interface.name)),
            Statement::TypeAlias(alias) => single(Some(&alias.name)),
            Statement::Enum(declaration) => single(Some(&declaration.name)),
            Statement::Namespace(namespace) => match &namespace.name {
                NamespaceName::Identifier { name, .. } => single(Some(name)),
                _ => Vec::new(),
            },
            Statement::ImportEquals(import) => single(Some(&import.local)),
            Statement::Import(import) => {
                let Some(clause) = &import.clause else {
                    return Vec::new();
                };
                let mut names: Vec<String> = clause.default.iter().filter_map(name).collect();
                match &clause.binding {
                    Some(ImportBinding::Namespace(local)) => names.extend(name(local)),
                    Some(ImportBinding::Named(specifiers)) => {
                        names.extend(specifiers.iter().filter_map(|s| name(&s.data().local)));
                    }
                    None => {}
                }
                names
            }
            Statement::Declare(inner) => self.declared_names(inner),
            _ => Vec::new(),
        }
    }

    pub(super) fn collect_pattern_names(&self, pattern: &Pattern, names: &mut Vec<String>) {
        match pattern.data() {
            BindingPattern::Identifier(ident) => {
                names.extend(self.text(ident.data().token()).map(str::to_owned));
            }
            BindingPattern::Object(object) => {
                for property in &object.properties {
                    self.collect_pattern_names(&property.binding, names);
                }
            }
            BindingPattern::Array(array) => {
                for element in &array.elements {
                    if let ArrayBindingElement::Binding(inner) = element {
                        self.collect_pattern_names(inner, names);
                    }
                }
            }
            BindingPattern::Rest(rest) => self.collect_pattern_names(&rest.argument, names),
            BindingPattern::Assignment(assignment) => {
                self.collect_pattern_names(&assignment.left, names);
            }
            BindingPattern::Missing(_) => {}
        }
    }

    pub(super) fn prune_import(
        &self,
        import: &ImportDeclaration,
        used: &BTreeSet<String>,
    ) -> Option<ImportDeclaration> {
        let clause = import.clause.as_ref()?;
        let is_used = |name: &IdentifierNode| {
            self.text(name.data().token())
                .is_some_and(|text| used.contains(text))
        };
        let default = clause.default.clone().filter(is_used);
        let binding = match &clause.binding {
            Some(ImportBinding::Namespace(name)) if is_used(name) => clause.binding.clone(),
            Some(ImportBinding::Named(specifiers)) => {
                let kept: Vec<_> = specifiers
                    .iter()
                    .filter(|specifier| is_used(&specifier.data().local))
                    .cloned()
                    .collect();
                (!kept.is_empty()).then_some(ImportBinding::Named(kept))
            }
            _ => None,
        };
        (default.is_some() || binding.is_some()).then(|| ImportDeclaration {
            clause: Some(ImportClause { default, binding }),
            ..import.clone()
        })
    }

    // =======================================================================
    // JavaScript statements
    // =======================================================================

    pub(super) fn emit_statement(&mut self, statement: &Stmt) -> bool {
        if let Some(lines) = self
            .inline_lines
            .and_then(|lines| lines.get(&statement.id()))
        {
            for (index, line) in lines.lines().enumerate() {
                if index > 0 {
                    self.newline();
                }
                self.raw(line);
            }
            return true;
        }
        let previous = self.anchor;
        self.anchor = statement.range();
        let stmt_range = self.anchor;
        let emitted = match statement.data() {
            Statement::Import(import) => {
                let emitted = self.emit_import(import, false);
                self.emitted_module_syntax |= emitted;
                emitted
            }
            Statement::ImportEquals(import) => {
                if import.is_type_only {
                    false
                } else {
                    self.emit_import_equals_js(import);
                    self.emitted_module_syntax = true;
                    true
                }
            }
            Statement::Export(export) => {
                let emitted = self.emit_export_js(export);
                self.emitted_module_syntax |= emitted;
                emitted
            }
            Statement::Variable(declaration) => {
                self.emit_variable_head(declaration);
                let semi_start = Utf16Pos::new(stmt_range.end().get().saturating_sub(1));
                let semi_end = stmt_range.end();
                let semi_range = TextRange::new(semi_start, semi_end).unwrap_or(stmt_range);
                self.raw_mapped(";", semi_range);
                true
            }
            Statement::Function(function) => {
                if function.function.body.is_none() {
                    false
                } else {
                    self.emit_function_declaration_js(&function.function, stmt_range);
                    true
                }
            }
            Statement::Class(class) => {
                self.emit_class_js(class);
                true
            }
            Statement::Interface(_) | Statement::TypeAlias(_) | Statement::Declare(_) => false,
            Statement::Enum(declaration) => self.emit_enum_js(declaration),
            Statement::Namespace(_) => {
                self.diag_here(
                    codes::NAMESPACE_UNLOWERED,
                    "namespace runtime lowering requires semantic analysis",
                );
                false
            }
            Statement::Block(block) => {
                self.emit_block(block);
                true
            }
            Statement::Empty if statement.id().get() < self.synthesized_floor => {
                self.raw_mapped(";", stmt_range);
                true
            }
            Statement::Empty => false,
            Statement::Expression(statement) => {
                self.emit_expression_statement(statement);
                true
            }
            Statement::If(_) => {
                self.emit_if(statement);
                true
            }
            Statement::Switch(switch) => {
                self.emit_switch(switch);
                true
            }
            Statement::For(statement) => {
                self.emit_for(statement);
                true
            }
            Statement::ForIn(statement) => {
                self.emit_for_in(statement);
                true
            }
            Statement::ForOf(statement) => {
                self.emit_for_of(statement);
                true
            }
            Statement::While(statement) => {
                let open_pos = self
                    .source_pos_of(self.anchor, '(')
                    .unwrap_or(self.anchor.end());
                self.emit_keyword_open_paren("while", self.anchor, "while (", open_pos);
                self.emit_glued_leading_comments(statement.test.range().start());
                self.emit_expression(&statement.test);
                self.emit_trailing_element_comments(statement.test.range().end());
                self.raw_mapped_pos(")", statement.test.range().end());
                self.emit_control_body(&statement.body);
                true
            }
            Statement::DoWhile(statement) => {
                self.raw_mapped_char("do", self.anchor, 'd', 2);
                self.emit_control_body(&statement.body);
                self.emit_trailing_element_comments(statement.body.range().end());
                let while_pos = self
                    .keyword_start_before(statement.test.range().start(), "while")
                    .unwrap_or(self.anchor.end());
                let while_end = Utf16Pos::new(while_pos.get().saturating_add(5));
                let while_range = TextRange::new(while_pos, while_end).unwrap_or(self.anchor);
                let open_pos = self
                    .source_pos_of(
                        TextRange::new(while_end, statement.test.range().start())
                            .unwrap_or(self.anchor),
                        '(',
                    )
                    .unwrap_or(statement.test.range().start());
                self.emit_keyword_open_paren("while", while_range, " while (", open_pos);
                self.emit_glued_leading_comments(statement.test.range().start());
                self.emit_expression(&statement.test);
                self.emit_trailing_element_comments(statement.test.range().end());
                self.raw_mapped_pos(");", statement.test.range().end());
                true
            }
            Statement::Try(statement) => {
                self.emit_try(statement);
                true
            }
            Statement::With(statement) => {
                let open_pos = self
                    .source_pos_of(self.anchor, '(')
                    .unwrap_or(self.anchor.end());
                self.emit_keyword_open_paren("with", self.anchor, "with (", open_pos);
                self.emit_glued_leading_comments(statement.object.range().start());
                self.emit_expression(&statement.object);
                self.emit_trailing_element_comments(statement.object.range().end());
                self.raw(")");
                self.emit_control_body(&statement.body);
                true
            }
            Statement::Labeled(statement) => {
                self.emit_ident(&statement.label);
                self.raw(": ");
                self.emit_statement(&statement.body);
                true
            }
            Statement::Break(jump) => {
                self.raw_mapped_char("break", self.anchor, 'b', 5);
                if let Some(label) = &jump.label {
                    self.raw(" ");
                    self.emit_ident(label);
                }
                self.raw_mapped_pos(
                    ";",
                    Utf16Pos::new(self.anchor.end().get().saturating_sub(1)),
                );
                true
            }
            Statement::Continue(jump) => {
                self.raw_mapped_char("continue", self.anchor, 'c', 8);
                if let Some(label) = &jump.label {
                    self.raw(" ");
                    self.emit_ident(label);
                }
                self.raw_mapped_pos(
                    ";",
                    Utf16Pos::new(self.anchor.end().get().saturating_sub(1)),
                );
                true
            }
            Statement::Return(statement) => {
                self.raw_mapped_char("return", self.anchor, 'r', 6);
                if let Some(argument) = &statement.argument {
                    self.raw(" ");
                    self.emit_expression(argument);
                }
                self.raw_mapped_pos(
                    ";",
                    Utf16Pos::new(self.anchor.end().get().saturating_sub(1)),
                );
                true
            }
            Statement::Throw(statement) => {
                self.raw_mapped_char("throw ", self.anchor, 't', 5);
                self.emit_expression(&statement.argument);
                self.raw_mapped_pos(
                    ";",
                    Utf16Pos::new(self.anchor.end().get().saturating_sub(1)),
                );
                true
            }
            Statement::Debugger => {
                self.raw_mapped_char("debugger", self.anchor, 'd', 8);
                self.raw_mapped_pos(
                    ";",
                    Utf16Pos::new(self.anchor.end().get().saturating_sub(1)),
                );
                true
            }
            Statement::Missing(_) => {
                self.diag_here(
                    codes::MISSING_STATEMENT,
                    "cannot emit a missing statement node",
                );
                self.raw(";");
                true
            }
        };
        self.anchor = previous;
        emitted
    }

    pub(super) fn emit_expression_statement(&mut self, statement: &ExpressionStatement) {
        let expression = &statement.expression;
        // Manual wrapping is only needed when emission would otherwise start
        // with a bare `{`, `function`, or `class`: a printed `(` anywhere on
        // the left edge already protects the statement position.
        let wrap = !self.starts_parenthesized(expression) && self.leads_with_bad_token(expression);
        if wrap {
            self.raw("(");
            self.emit_expression_prec(expression, 0);
            self.raw(")");
        } else {
            self.emit_expression_prec(expression, 0);
        }
        let semi_start = Utf16Pos::new(self.anchor.end().get().saturating_sub(1));
        let semi_end = self.anchor.end();
        let semi_range = TextRange::new(semi_start, semi_end).unwrap_or(self.anchor);
        self.raw_mapped(";", semi_range);
    }

    pub(super) fn emit_if(&mut self, statement: &Stmt) {
        let Statement::If(if_statement) = statement.data() else {
            return;
        };
        let open_pos = self
            .source_pos_of(self.anchor, '(')
            .unwrap_or(self.anchor.end());
        self.emit_keyword_open_paren("if", self.anchor, "if (", open_pos);
        self.emit_glued_leading_comments(if_statement.test.range().start());
        self.emit_expression(&if_statement.test);
        self.emit_trailing_element_comments(if_statement.test.range().end());
        self.raw_mapped_pos(")", if_statement.test.range().end());
        let hug = if_statement.test.id().get() >= self.synthesized_floor
            && !self.takes_alternate_layout(statement.id());
        self.emit_control_body_hug(&if_statement.consequent, hug);
        let machine_if = statement.id().get() >= self.synthesized_floor;
        if let Some(alternate) = &if_statement.alternate {
            self.emit_trailing_element_comments(if_statement.consequent.range().end());
            let alt_range = alternate.range();
            let else_if = matches!(alternate.data(), Statement::If(_));
            let keyword = if else_if { "else " } else { "else" };
            self.newline();
            if machine_if {
                self.raw(keyword);
            } else {
                self.raw_mapped_pos(keyword, if_statement.consequent.range().end());
            }
            if else_if {
                let prev = self.anchor;
                self.anchor = alt_range;
                self.emit_if(alternate);
                self.anchor = prev;
            } else {
                self.emit_control_body(alternate);
            }
        }
    }

    pub(super) fn emit_control_body(&mut self, statement: &Stmt) {
        self.emit_control_body_hug(statement, true)
    }

    /// Emits a control body. A block hugs the head. Any other body, authored
    /// or translated, breaks to its own indented line, an empty one printing
    /// `;`, except that `hug` keeps a fully synthesized guard
    /// (`if (!x) return [3 /*break*/, 2];`) on the head's line.
    pub(super) fn emit_control_body_hug(&mut self, statement: &Stmt, hug: bool) {
        let synthesized = statement.id().get() >= self.synthesized_floor;
        self.emit_glued_leading_comments(statement.range().start());
        match statement.data() {
            Statement::Block(block) => {
                self.raw(" ");
                self.emit_block_with_braces(block, self.anchor, BlockLayout::Statement);
            }
            Statement::Empty if synthesized => self.raw(" {}"),
            _ if synthesized && hug => {
                self.raw(" ");
                self.emit_statement(statement);
            }
            _ => {
                self.newline();
                self.indent += 1;
                if matches!(statement.data(), Statement::Empty) {
                    self.raw(";");
                } else {
                    self.emit_statement(statement);
                }
                self.indent -= 1;
            }
        }
    }

    pub(super) fn emit_block(&mut self, block: &BlockNode) {
        let range = block.range();
        self.emit_block_with_braces(block, range, BlockLayout::Statement);
    }

    pub(super) fn emit_block_with_braces(
        &mut self,
        block: &BlockNode,
        range: TextRange,
        layout: BlockLayout,
    ) {
        let function_scope = layout != BlockLayout::Statement;
        let covered =
            function_scope && self.param_scope_marks.last() == Some(&self.temp_names.depth());
        if covered {
            self.param_scope_marks.pop();
        } else if function_scope {
            self.temp_names.enter();
        }
        self.emit_block_body(block, range, layout);
        if function_scope && !covered {
            self.temp_names.exit();
        }
    }
}
