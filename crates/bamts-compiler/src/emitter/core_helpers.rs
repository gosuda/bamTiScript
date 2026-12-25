use super::*;
impl Emitter<'_> {
    /// The authored single-line comment between `after` and `limit` on
    /// `after`'s source line, if one exists (tsc preserves these with
    /// `removeComments` off, attached to the last statement on the line).
    /// The bound stops a comment from duplicating onto every statement that
    /// shares its line; `partition_point` keeps the scan logarithmic.
    pub(super) fn trailing_line_comment(
        &self,
        after: Utf16Pos,
        limit: Utf16Pos,
    ) -> Option<TextRange> {
        let line = self.source.line_column(after).ok()?.0;
        let start = self
            .line_comments
            .partition_point(|range| range.start() < after);
        self.line_comments[start..]
            .iter()
            .take_while(|range| range.start() < limit)
            .find(|range| {
                self.source
                    .line_column(range.start())
                    .is_ok_and(|(other, _)| other == line)
            })
            .copied()
    }

    /// The authored source text covered by `range`, when it lies wholly in
    /// the source text.
    pub(super) fn source_slice(&self, range: TextRange) -> Option<&str> {
        let start = self.source.utf16_to_byte(range.start()).ok()?;
        let end = self.source.utf16_to_byte(range.end()).ok()?;
        self.source.as_str().get(start..end)
    }

    pub(super) fn is_comment(token: &Token) -> bool {
        matches!(
            token.kind(),
            TokenKind::LineComment | TokenKind::BlockComment
        )
    }

    pub(super) fn is_trivia(token: &Token) -> bool {
        Self::is_comment(token) || token.kind() == TokenKind::Whitespace
    }

    /// The comments before `position` back to the previous code token, which
    /// comes with them. That token still exists for code that erased, which is
    /// what keeps a comment from reaching past the declaration it belongs to.
    pub(super) fn comments_after_previous_token(
        &self,
        position: Utf16Pos,
    ) -> (Vec<TextRange>, Option<&Token>) {
        let end = self
            .tokens
            .partition_point(|token| token.range().start() < position);
        let previous = self.tokens[..end]
            .iter()
            .rposition(|token| !Self::is_trivia(token));
        let first = previous.map_or(0, |index| index + 1);
        let comments = self.tokens[first..end]
            .iter()
            .filter(|token| Self::is_comment(token) && token.range().start() >= self.comment_cursor)
            .map(|token| token.range())
            .collect();
        (comments, previous.map(|index| &self.tokens[index]))
    }

    pub(super) fn source_line(&self, position: Utf16Pos) -> Option<usize> {
        self.source.line_column(position).ok().map(|(line, _)| line)
    }

    /// The comments that lead the code at `position`. One on the line of the
    /// previous token trails that token instead, unless that token opens a block.
    pub(super) fn leading_comments(&self, position: Utf16Pos) -> Vec<TextRange> {
        let (comments, previous) = self.comments_after_previous_token(position);
        let trailing_line = previous
            .filter(|token| token.kind() != TokenKind::LBrace)
            .and_then(|token| self.source_line(token.range().end()));
        comments
            .into_iter()
            .filter(|comment| {
                trailing_line.is_none() || self.source_line(comment.start()) != trailing_line
            })
            .collect()
    }

    /// Queues the comments before a statement. They print on its first write.
    pub(super) fn queue_leading_comments(&mut self, start: Utf16Pos) {
        if self.options.remove_comments || start > self.authored_len {
            return;
        }
        self.pending_comments = self.leading_comments(start);
        self.comment_cursor = self.comment_cursor.max(start);
    }

    /// Queues the comments before a class or object member. One on the line of
    /// the previous token never leads a member, even after the opening brace.
    pub(super) fn queue_member_comments(&mut self, start: Utf16Pos) {
        self.queue_leading_comments(start);
        let (_, previous) = self.comments_after_previous_token(start);
        let Some(line) = previous.and_then(|token| self.source_line(token.range().end())) else {
            return;
        };
        let pending = std::mem::take(&mut self.pending_comments);
        self.pending_comments = pending
            .into_iter()
            .filter(|comment| self.source_line(comment.start()) != Some(line))
            .collect();
    }

    /// The comments that lead a list element: everything back to the
    /// previous code token. Unlike statements, an element never cedes a
    /// same-line comment to its predecessor.
    pub(super) fn list_element_leading_comments(&self, start: Utf16Pos) -> Vec<TextRange> {
        let (comments, _) = self.comments_after_previous_token(start);
        comments
    }
    /// Prints the source gap between two positions: a newline when the gap
    /// spans lines, the gap text verbatim otherwise.
    pub(super) fn emit_comment_gap(&mut self, from: Utf16Pos, to: Utf16Pos) {
        let gap = TextRange::new(from, to)
            .ok()
            .and_then(|range| self.source_slice(range));
        match gap {
            Some(gap) if gap.contains('\n') => self.newline(),
            Some(gap) if gap.is_empty() || self.out.ends_with(' ') => {}
            Some(_) => self.raw(" "),
            None => self.raw(" "),
        }
    }

    /// Prints the comments that lead a list element with source-faithful
    /// spacing, then leaves the cursor past them. A run that starts on the
    /// anchor's line stays on one line; a run reaching past it keeps its
    /// line breaks.
    pub(super) fn emit_leading_element_comments(&mut self, element_start: Utf16Pos) {
        if self.options.remove_comments || element_start > self.authored_len {
            return;
        }
        let comments = self.list_element_leading_comments(element_start);
        if comments.is_empty() {
            return;
        }
        let mut anchor_end = self
            .comments_after_previous_token(element_start)
            .1
            .map_or(element_start, |token| token.range().end());
        let mut multiline = false;
        let mut first = true;
        for comment in &comments {
            let newline = TextRange::new(anchor_end, comment.start())
                .ok()
                .and_then(|range| self.source_slice(range))
                .is_some_and(|text| text.contains('\n'));
            if newline && (first || multiline) {
                self.newline();
                multiline = true;
            } else if !newline {
                self.emit_comment_gap(anchor_end, comment.start());
            } else {
                self.raw(" ");
            }
            self.write_comment(*comment);
            self.comment_cursor = self.comment_cursor.max(comment.end());
            anchor_end = comment.end();
            first = false;
        }
        let newline = TextRange::new(anchor_end, element_start)
            .ok()
            .and_then(|range| self.source_slice(range))
            .is_some_and(|text| text.contains('\n'));
        if newline && multiline {
            self.newline();
        } else if !newline {
            self.emit_comment_gap(anchor_end, element_start);
        } else {
            self.raw(" ");
        }

        self.comment_cursor = self.comment_cursor.max(element_start);
    }

    /// Prints the comments that lead a lone parenthesized expression with
    /// source-faithful spacing, glued to the element: unlike list elements,
    /// nothing separates the last comment from what follows it.
    pub(super) fn emit_glued_leading_comments(&mut self, element_start: Utf16Pos) {
        if self.options.remove_comments || element_start > self.authored_len {
            return;
        }
        let comments = self.list_element_leading_comments(element_start);
        if comments.is_empty() {
            return;
        }
        let mut anchor_end = self
            .comments_after_previous_token(element_start)
            .1
            .map_or(element_start, |token| token.range().end());
        for comment in &comments {
            self.emit_comment_gap(anchor_end, comment.start());
            self.write_comment(*comment);
            self.comment_cursor = self.comment_cursor.max(comment.end());
            anchor_end = comment.end();
        }
        self.comment_cursor = self.comment_cursor.max(element_start);
    }

    /// Block comments between an element's end and its separator or closer,
    /// stopping at the first other token. They trail the element: they lead
    /// neither the separator nor the next element, so the leading queue
    /// never sees them.
    pub(super) fn trailing_element_comments(&self, after: Utf16Pos) -> Vec<TextRange> {
        let mut comments = Vec::new();
        let start = self
            .tokens
            .partition_point(|token| token.range().start() < after);
        for token in &self.tokens[start..] {
            match token.kind() {
                TokenKind::Whitespace => {}
                TokenKind::BlockComment => comments.push(token.range()),
                _ => break,
            }
        }
        comments
    }

    /// Prints trailing comments of a list element with source-faithful
    /// spacing. The separator or closer the caller prints next follows
    /// directly.
    pub(super) fn emit_trailing_element_comments(&mut self, after: Utf16Pos) {
        if self.options.remove_comments {
            return;
        }
        let comments = self.trailing_element_comments(after);
        let mut anchor_end = after;
        for comment in &comments {
            self.emit_comment_gap(anchor_end, comment.start());
            self.write_comment(*comment);
            self.comment_cursor = self.comment_cursor.max(comment.end());
            anchor_end = comment.end();
        }
    }

    /// Prints the comments inside an empty parameter or argument list, which
    /// carry no element to lead or trail (`a( /*1*/)`).
    pub(super) fn emit_empty_paren_comments(&mut self, open_end: Utf16Pos, close_start: Utf16Pos) {
        if self.options.remove_comments
            || open_end > self.authored_len
            || close_start > self.authored_len
        {
            return;
        }
        let mut anchor_end = open_end;
        let mut printed = false;
        for comment in self.trailing_element_comments(open_end) {
            if comment.start() >= close_start {
                break;
            }
            self.emit_comment_gap(anchor_end, comment.start());
            self.write_comment(comment);
            self.comment_cursor = self.comment_cursor.max(comment.end());
            anchor_end = comment.end();
            printed = true;
        }
        if printed {
            self.emit_comment_gap(anchor_end, close_start);
        }
    }
    /// A newline before a list separator or closer that starts past the
    /// previous element's line, so multiline lists keep their line breaks.
    /// With `removeComments` a newline inside a removed comment does not
    /// break: only whitespace outside the removed comments counts.
    pub(super) fn emit_list_break_before(&mut self, from: Utf16Pos, limit: Utf16Pos, closer: char) {
        let comma = TextRange::new(from, limit)
            .ok()
            .and_then(|window| self.source_pos_of(window, closer));
        let Some(found) = comma else {
            return;
        };
        let start = self
            .tokens
            .partition_point(|token| token.range().start() < from);
        let end = self
            .tokens
            .partition_point(|token| token.range().start() < found);
        if !self.tokens[start..end].iter().all(Self::is_trivia) {
            return;
        }
        let newline = if self.options.remove_comments {
            self.tokens[start..end].iter().any(|token| {
                token.kind() == TokenKind::Whitespace
                    && self
                        .source_slice(token.range())
                        .is_some_and(|text| text.contains('\n'))
            })
        } else {
            TextRange::new(from, found)
                .ok()
                .and_then(|window| self.source_slice(window))
                .is_some_and(|text| text.contains('\n'))
        };
        if newline {
            self.newline();
        }
    }
    /// Prints a control keyword, the comments between it and its `(`, and
    /// the paren. Without comments this is byte- and map-identical to the
    /// plain combined print.
    pub(super) fn emit_keyword_open_paren(
        &mut self,
        keyword: &str,
        anchor: TextRange,
        combined: &str,
        open_pos: Utf16Pos,
    ) {
        let kw_start = self
            .keyword_start_before(open_pos, keyword)
            .unwrap_or(anchor.start());
        let kw_end = Utf16Pos::new(kw_start.get().saturating_add(keyword.len()));
        let comments: Vec<_> = self
            .trailing_element_comments(kw_end)
            .into_iter()
            .take_while(|comment| comment.start() < open_pos)
            .collect();
        if comments.is_empty() {
            self.raw_mapped(combined, anchor);
            return;
        }
        if let Ok(kw_range) = TextRange::new(kw_start, kw_end) {
            self.raw_mapped(keyword, kw_range);
        } else {
            self.raw(keyword);
        }
        let mut anchor_end = kw_end;
        for comment in &comments {
            self.emit_comment_gap(anchor_end, comment.start());
            self.write_comment(*comment);
            self.comment_cursor = self.comment_cursor.max(comment.end());
            anchor_end = comment.end();
        }
        self.emit_comment_gap(anchor_end, open_pos);
        self.raw_mapped_token("(", open_pos, 1);
    }

    /// Prints the comments that close a file.
    pub(super) fn write_closing_comments(&mut self) {
        self.queue_leading_comments(self.authored_len);
        self.flush_comments();
    }

    /// The start of the first code in the file, or its end if there is none.
    pub(super) fn first_code_position(&self) -> Utf16Pos {
        self.tokens
            .iter()
            .find(|token| !Self::is_trivia(token))
            .map_or(self.authored_len, |token| token.range().start())
    }

    /// Prints the comment header of a file: a run with no blank line inside it
    /// and a blank line after it survives whatever the first statement does.
    pub(super) fn write_detached_comments(&mut self) {
        if self.options.remove_comments {
            return;
        }
        let first_code = self.first_code_position();
        let (comments, _) = self.comments_after_previous_token(first_code);
        let starts_after = |emitter: &Self, index: usize| {
            let next = comments
                .get(index + 1)
                .map_or(first_code, |next| next.start());
            emitter
                .source_line(next)
                .zip(emitter.source_line(comments[index].end()))
                .is_some_and(|(next, end)| next >= end + 2)
        };
        let Some(last) = (0..comments.len()).find(|&index| starts_after(self, index)) else {
            return;
        };
        self.comment_cursor = comments[last].end();
        self.pending_comments = comments[..=last].to_vec();
        self.flush_comments();
    }

    /// Prints the `/// <reference ... />` style directives that lead a first
    /// statement the output erases; tsc keeps them when it drops the rest.
    pub(super) fn write_triple_slash_directives(&mut self) {
        let directives: Vec<TextRange> = std::mem::take(&mut self.pending_comments)
            .into_iter()
            .filter(|comment| self.is_triple_slash_directive(*comment))
            .collect();
        for comment in directives {
            self.write_comment(comment);
            self.newline();
        }
    }

    pub(super) fn is_triple_slash_directive(&self, comment: TextRange) -> bool {
        self.source_slice(comment)
            .and_then(|text| text.strip_prefix("///"))
            .map(str::trim_start)
            .is_some_and(|text| text.starts_with("<reference") || text.starts_with("<amd-"))
    }

    pub(super) fn flush_comments(&mut self) {
        for comment in std::mem::take(&mut self.pending_comments) {
            self.write_comment(comment);
            if self.comment_ends_its_line(comment) {
                self.newline();
            } else {
                self.raw(" ");
            }
        }
    }

    /// Whether code follows a comment on its own last line.
    pub(super) fn comment_ends_its_line(&self, comment: TextRange) -> bool {
        let start = self
            .tokens
            .partition_point(|token| token.range().start() < comment.end());
        let next = self.tokens[start..]
            .iter()
            .find(|token| !Self::is_trivia(token));
        next.is_none_or(|token| {
            self.source_line(token.range().start()) != self.source_line(comment.end())
        })
    }

    /// Writes a comment at the current indentation. The lines of a block comment
    /// keep their shape relative to where the comment began.
    pub(super) fn write_comment(&mut self, comment: TextRange) {
        let Some(text) = self.source_slice(comment).map(str::to_owned) else {
            return;
        };
        if text.starts_with("//") && !text.contains('\n') {
            self.raw_mapped(&text, comment);
            return;
        }
        let column = self
            .source
            .line_column(comment.start())
            .map_or(0, |(_, column)| column);
        if !text.contains('\n') {
            self.raw_mapped(&text, comment);
            return;
        }
        if text.starts_with("/*") {
            self.flush_indent();
            self.record_mapping(comment);
            self.last_mapped_end = None;
            for (index, line) in text.split('\n').enumerate() {
                let line = line.strip_suffix('\r').unwrap_or(line);
                let line = line.trim_end();
                if index > 0 {
                    self.newline();
                }
                let indent = line.len() - line.trim_start().len();
                self.raw(&line[if index == 0 { 0 } else { indent.min(column) }..]);
            }
            self.last_mapped_end = Some(comment);
            return;
        }
        for (index, line) in text.split('\n').enumerate() {
            let line = line.strip_suffix('\r').unwrap_or(line);
            if index > 0 {
                self.newline();
            }
            let indent = line.len() - line.trim_start().len();
            self.raw(&line[if index == 0 { 0 } else { indent.min(column) }..]);
        }
    }

    /// Prints a statement list with tsc's default comment preservation: a
    /// comment above a statement prints above it, and its same-line trailing
    /// comment follows it before the newline. Single-line-preserved bodies do
    /// not route here: tsc expands a body whose
    /// statement carries a trailing comment, a rule queued separately.
    pub(super) fn emit_statement_list(&mut self, statements: &[Stmt]) {
        for (index, statement) in statements.iter().enumerate() {
            self.queue_leading_comments(statement.range().start());
            let emitted = self.emit_statement(statement);
            if !emitted && statement.range().start() == self.first_code_position() {
                self.write_triple_slash_directives();
            }
            self.pending_comments.clear();
            if emitted {
                let limit = statements
                    .get(index + 1)
                    .map_or_else(|| Utf16Pos::new(usize::MAX), |next| next.range().start());
                if !self.options.remove_comments
                    && let Some(comment) =
                        self.trailing_line_comment(statement.range().end(), limit)
                {
                    self.raw(" ");
                    if let Some(text) = self.source_slice(comment) {
                        let text = text.to_owned();
                        self.raw_mapped(&text, comment);
                    }
                }
                self.newline();
            }
        }
    }
}

impl Emitter<'_> {
    /// Whether an arrow's single plain identifier parameter was authored
    /// without parentheses (`props =>`). The AST drops the distinction, so
    /// the token stream answers: a bare parameter has no `(` ending exactly
    /// where the binding starts.
    pub(super) fn arrow_params_authored_bare(&self, arrow: &ArrowFunction) -> bool {
        if arrow.parameters.len() != 1 {
            return false;
        }
        let parameter = arrow.parameters[0].data();
        if parameter.initializer.is_some()
            || parameter.type_annotation.is_some()
            || parameter.optional
            || !parameter.decorators.is_empty()
        {
            return false;
        }
        if !matches!(parameter.binding.data(), BindingPattern::Identifier(_)) {
            return false;
        }
        let range = parameter.binding.range();
        let first_at_or_after = |position| {
            self.tokens
                .partition_point(|token| token.range().start() < position)
        };
        let Some(before) = first_at_or_after(range.start())
            .checked_sub(1)
            .and_then(|index| self.tokens.get(index))
        else {
            return true;
        };
        let after = self.tokens.get(first_at_or_after(range.end()));
        let wrapped_in_parens = before.kind() == TokenKind::LParen
            && before.range().end() == range.start()
            && after.is_some_and(|token| {
                token.kind() == TokenKind::RParen && token.range().start() == range.end()
            });
        !wrapped_in_parens
    }
}

// ---- free helpers ---------------------------------------------------------

/// UTF-16 length of `text`, for width arithmetic in mapping positions.
pub(super) fn utf16_len(text: &str) -> usize {
    text.chars().map(char::len_utf16).sum()
}

/// Source range of an array-literal element, `None` for elisions and missing
/// placeholders, neither of which has a source token.
pub(super) fn array_element_range(element: &ArrayElement) -> Option<TextRange> {
    match element {
        ArrayElement::Expression(expression) => Some(expression.range()),
        ArrayElement::Spread(spread) => Some(spread.argument.range()),
        _ => None,
    }
}

/// Source range of an array binding-pattern element.
pub(super) fn array_binding_element_range(element: &ArrayBindingElement) -> Option<TextRange> {
    match element {
        ArrayBindingElement::Binding(binding) => Some(binding.range()),
        _ => None,
    }
}

/// Source range of a call argument.
pub(super) fn call_argument_range(argument: &CallArgument) -> Option<TextRange> {
    match argument {
        CallArgument::Expression(expression) => Some(expression.range()),
        CallArgument::Spread(spread) => Some(spread.argument.range()),
        CallArgument::Missing(_) => None,
    }
}

/// Source range of a binding-property name, `None` for a missing name.
pub(super) fn property_name_range(name: &PropertyName) -> Option<TextRange> {
    match name {
        PropertyName::Identifier(node) => Some(node.range()),
        PropertyName::Private(node) => Some(node.range()),
        PropertyName::String(node) => Some(node.range()),
        PropertyName::Number(node) => Some(node.range()),
        PropertyName::Computed(expression) => Some(expression.range()),
        PropertyName::Missing(_) => None,
    }
}

/// Source range spanning one object binding property: name through initializer.
pub(super) fn object_binding_property_range(property: &ObjectBindingProperty) -> Option<TextRange> {
    let start = property_name_range(&property.name)?;
    let end = property.initializer.as_ref().map_or_else(
        || property.binding.range().end(),
        |initializer| initializer.range().end(),
    );
    TextRange::new(start.start(), end).ok()
}

pub(super) fn is_parameter_property(parameter: &Parameter) -> bool {
    parameter.modifiers.accessibility.is_some()
        || parameter.modifiers.is_readonly
        || parameter.modifiers.is_override
}

/// A string-literal expression statement, which heads a file as a directive
/// and so stays ahead of every generated prelude line.
pub(super) fn is_directive(statement: &Stmt) -> bool {
    matches!(
        statement.data(),
        Statement::Expression(statement)
            if matches!(statement.expression.data(), Expression::Literal(Literal::String(_)))
    )
}

/// A module-level declaration whose place in the output waits on whether the
/// rest of the output names it.
pub(super) struct DeferredDeclaration<'s> {
    pub(super) offset: usize,
    pub(super) statement: &'s Stmt,
    pub(super) names: Vec<String>,
}

/// What a declaration file's top level says about its module-ness. tsc ends a
/// module with `export {};` when nothing in the output marks it as a module,
/// or when non-exported declarations remain beside no export declaration.
#[derive(Default)]
pub(super) struct ModuleScopeMarks {
    pub(super) has_module_syntax: bool,
    pub(super) has_scope_marker: bool,
    pub(super) has_unexported_declaration: bool,
}

impl ModuleScopeMarks {
    pub(super) fn record(&mut self, statement: &Stmt) {
        match statement.data() {
            Statement::Import(_) => self.has_module_syntax = true,
            Statement::ImportEquals(import)
                if matches!(import.reference, ExternalModuleReference::Require(_)) =>
            {
                self.has_module_syntax = true;
            }
            Statement::Export(ExportDeclaration::Named(ExportNamedDeclaration::Declaration(_))) => {
                self.has_module_syntax = true
            }
            Statement::Export(ExportDeclaration::Default(default)) => {
                self.has_module_syntax = true;
                self.has_scope_marker |= matches!(default.value, ExportDefaultValue::Expression(_));
            }
            Statement::Export(_) => {
                self.has_module_syntax = true;
                self.has_scope_marker = true;
            }
            Statement::Declare(inner) => self.record(inner),
            _ => self.has_unexported_declaration = true,
        }
    }

    pub(super) const fn needs_marker(&self) -> bool {
        !self.has_module_syntax || (self.has_unexported_declaration && !self.has_scope_marker)
    }
}

/// The words of declaration output that could name an import: identifiers
/// outside strings and comments that do not follow a `.`.
pub(super) fn declaration_identifiers(text: &str) -> BTreeSet<String> {
    let bytes = text.as_bytes();
    let mut words = BTreeSet::new();
    let mut index = 0;
    while index < bytes.len() {
        let byte = bytes[index];
        match byte {
            b'"' | b'\'' | b'`' => {
                index += 1;
                while index < bytes.len() && bytes[index] != byte {
                    index += if bytes[index] == b'\\' { 2 } else { 1 };
                }
                index += 1;
            }
            b'/' if bytes.get(index + 1) == Some(&b'/') => {
                while index < bytes.len() && bytes[index] != b'\n' {
                    index += 1;
                }
            }
            b'/' if bytes.get(index + 1) == Some(&b'*') => {
                index += 2;
                while index + 1 < bytes.len() && !(bytes[index] == b'*' && bytes[index + 1] == b'/')
                {
                    index += 1;
                }
                index += 2;
            }
            _ if byte.is_ascii_alphanumeric() || byte == b'_' || byte == b'$' || byte >= 0x80 => {
                let start = index;
                while index < bytes.len()
                    && (bytes[index].is_ascii_alphanumeric()
                        || matches!(bytes[index], b'_' | b'$')
                        || bytes[index] >= 0x80)
                {
                    index += 1;
                }
                let after_dot = start > 0 && bytes[start - 1] == b'.';
                if !after_dot && !byte.is_ascii_digit() {
                    words.insert(text[start..index].to_owned());
                }
            }
            _ => index += 1,
        }
    }
    words
}

pub(super) const fn variable_kind_str(kind: VariableKind) -> &'static str {
    match kind {
        VariableKind::Var => "var",
        VariableKind::Let => "let",
        VariableKind::Const => "const",
        VariableKind::Using => "using",
        VariableKind::AwaitUsing => "await using",
    }
}

pub(super) fn literal_range(literal: &Literal) -> TextRange {
    match literal {
        Literal::String(node) => node.range(),
        Literal::Number(node) => node.range(),
        Literal::BigInt(node) => node.range(),
        Literal::Boolean(node) => node.range(),
        Literal::Null(node) => node.range(),
        Literal::Regex(node) => node.range(),
    }
}

pub(super) const fn accessibility_str(accessibility: Accessibility) -> &'static str {
    match accessibility {
        Accessibility::Public => "public",
        Accessibility::Protected => "protected",
        Accessibility::Private => "private",
    }
}

pub(super) const fn binary_prec(operator: BinaryOperator) -> u8 {
    match operator {
        BinaryOperator::BitOr => P_BIT_OR,
        BinaryOperator::BitXor => P_BIT_XOR,
        BinaryOperator::BitAnd => P_BIT_AND,
        BinaryOperator::Equal
        | BinaryOperator::NotEqual
        | BinaryOperator::StrictEqual
        | BinaryOperator::StrictNotEqual => P_EQUALITY,
        BinaryOperator::LessThan
        | BinaryOperator::LessThanOrEqual
        | BinaryOperator::GreaterThan
        | BinaryOperator::GreaterThanOrEqual
        | BinaryOperator::In
        | BinaryOperator::Instanceof => P_RELATIONAL,
        BinaryOperator::LeftShift
        | BinaryOperator::SignedRightShift
        | BinaryOperator::UnsignedRightShift => P_SHIFT,
        BinaryOperator::Add | BinaryOperator::Subtract => P_ADDITIVE,
        BinaryOperator::Multiply | BinaryOperator::Divide | BinaryOperator::Remainder => {
            P_MULTIPLICATIVE
        }
        BinaryOperator::Exponentiate => P_EXPONENT,
    }
}

pub(super) const fn binary_str(operator: BinaryOperator) -> &'static str {
    match operator {
        BinaryOperator::Add => "+",
        BinaryOperator::Subtract => "-",
        BinaryOperator::Multiply => "*",
        BinaryOperator::Divide => "/",
        BinaryOperator::Remainder => "%",
        BinaryOperator::Exponentiate => "**",
        BinaryOperator::LeftShift => "<<",
        BinaryOperator::SignedRightShift => ">>",
        BinaryOperator::UnsignedRightShift => ">>>",
        BinaryOperator::LessThan => "<",
        BinaryOperator::LessThanOrEqual => "<=",
        BinaryOperator::GreaterThan => ">",
        BinaryOperator::GreaterThanOrEqual => ">=",
        BinaryOperator::In => "in",
        BinaryOperator::Instanceof => "instanceof",
        BinaryOperator::Equal => "==",
        BinaryOperator::NotEqual => "!=",
        BinaryOperator::StrictEqual => "===",
        BinaryOperator::StrictNotEqual => "!==",
        BinaryOperator::BitAnd => "&",
        BinaryOperator::BitXor => "^",
        BinaryOperator::BitOr => "|",
    }
}

pub(super) const fn logical_str(operator: LogicalOperator) -> &'static str {
    match operator {
        LogicalOperator::And => "&&",
        LogicalOperator::Or => "||",
        LogicalOperator::Nullish => "??",
    }
}

pub(super) const fn assignment_str(operator: AssignmentOperator) -> &'static str {
    match operator {
        AssignmentOperator::Assign => "=",
        AssignmentOperator::AddAssign => "+=",
        AssignmentOperator::SubtractAssign => "-=",
        AssignmentOperator::MultiplyAssign => "*=",
        AssignmentOperator::DivideAssign => "/=",
        AssignmentOperator::RemainderAssign => "%=",
        AssignmentOperator::ExponentiateAssign => "**=",
        AssignmentOperator::LeftShiftAssign => "<<=",
        AssignmentOperator::SignedRightShiftAssign => ">>=",
        AssignmentOperator::UnsignedRightShiftAssign => ">>>=",
        AssignmentOperator::BitAndAssign => "&=",
        AssignmentOperator::BitXorAssign => "^=",
        AssignmentOperator::BitOrAssign => "|=",
        AssignmentOperator::LogicalAndAssign => "&&=",
        AssignmentOperator::LogicalOrAssign => "||=",
        AssignmentOperator::NullishAssign => "??=",
    }
}

pub(super) const fn unary_operator_str(operator: UnaryOperator) -> &'static str {
    match operator {
        UnaryOperator::Plus => "+",
        UnaryOperator::Minus => "-",
        UnaryOperator::Not => "!",
        UnaryOperator::BitNot => "~",
        UnaryOperator::Typeof => "typeof ",
        UnaryOperator::Void => "void ",
        UnaryOperator::Delete => "delete ",
    }
}

pub(super) const fn keyword_type_str(keyword: KeywordType) -> &'static str {
    match keyword {
        KeywordType::Any => "any",
        KeywordType::Unknown => "unknown",
        KeywordType::Never => "never",
        KeywordType::Void => "void",
        KeywordType::Undefined => "undefined",
        KeywordType::Null => "null",
        KeywordType::Boolean => "boolean",
        KeywordType::Number => "number",
        KeywordType::BigInt => "bigint",
        KeywordType::String => "string",
        KeywordType::Symbol => "symbol",
        KeywordType::Object => "object",
        KeywordType::Intrinsic => "intrinsic",
    }
}

pub(super) const fn type_operator_str(operator: TypeOperator) -> &'static str {
    match operator {
        TypeOperator::Keyof => "keyof",
        TypeOperator::Unique => "unique",
        TypeOperator::Readonly => "readonly",
    }
}

pub(super) fn access_link_object(expression: &Expr) -> Option<&Expr> {
    match expression.data() {
        Expression::Call(call) => Some(&call.callee),
        Expression::Member(member) => Some(&member.object),
        _ => None,
    }
}

pub(super) fn is_low_precedence_type(ty: &Ty) -> bool {
    matches!(
        ty.data(),
        TypeNode::Function(_)
            | TypeNode::Constructor(_)
            | TypeNode::Conditional(_)
            | TypeNode::Infer(_)
    )
}
