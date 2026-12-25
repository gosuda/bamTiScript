pub mod semantic;

use std::{
    borrow::Cow,
    collections::{BTreeMap, BTreeSet},
};

use crate::{
    checker::{ProgramSemanticModel, SemanticModel},
    diagnostic::Diagnostic,
    lint::{CompilerLintOptions, LintProfile, LintTable, SourceDialect, rule_by_code},
    source::{ScriptKind, SourceId, TextRange, Utf16Pos},
    syntax::{
        ArrayBindingElement, ArrayElement, AssignmentArrayElement, AssignmentTarget,
        BindingPattern, CallArgument, ClassDeclaration, ClassMember, ExportDeclaration,
        ExportDefaultValue, ExportNamedDeclaration, Expr, Expression, ForBinding, ForInitializer,
        FunctionBody, FunctionLike, InterfaceDeclaration, JsxAttributeInitializer,
        JsxAttributeItem, JsxChild, KeywordType, MemberProperty, ObjectMember, ParameterNode,
        Pattern, PropertyName, SourceFile, Statement, Stmt, TokenKind, TypeAnnotationNode,
        TypeMember, TypeNode, TypeParameterList,
    },
};

#[derive(Clone, Copy)]
struct SyntaxToken<'a> {
    kind: TokenKind,
    text: &'a str,
    range: TextRange,
}

impl SyntaxToken<'_> {
    fn is(self, text: &str) -> bool {
        self.text == text
    }

    fn identifier(self) -> bool {
        matches!(
            self.kind,
            TokenKind::Identifier
                | TokenKind::EscapedContextualKeyword
                | TokenKind::PrivateIdentifier
        )
    }
}

/// Runs every syntax-only lint enabled by `levels`.
///
/// Rule identity and severity come exclusively from [`crate::lint::RULES`].
/// Checks whether `// bamts-allow: <slug-or-code>` on the diagnostic line or
/// immediately preceding line suppresses `rule` (never suppressing `Forbid`).
#[must_use]
pub(crate) fn is_suppressed_by_comment(
    source_text: &crate::source::SourceText,
    pos: Utf16Pos,
    rule: crate::lint::RuleId,
    level: crate::lint::LintLevel,
) -> bool {
    if level == crate::lint::LintLevel::Forbid || level == crate::lint::LintLevel::Allow {
        return false;
    }
    let Ok((target_line, _)) = source_text.line_column(pos) else {
        return false;
    };
    let lines: Vec<&str> = source_text.as_str().lines().collect();
    let candidates = [
        lines.get(target_line).copied(),
        target_line
            .checked_sub(1)
            .and_then(|prev| lines.get(prev).copied()),
    ];
    for line in candidates.into_iter().flatten() {
        let Some(idx) = line.find("bamts-allow:") else {
            continue;
        };
        let rest = line[idx + "bamts-allow:".len()..]
            .trim_end_matches("*/")
            .trim();
        for selector in rest.split([',', ' ', '\t']).filter(|s| !s.is_empty()) {
            if selector == "*"
                || selector.eq_ignore_ascii_case(rule.code())
                || selector == rule.slug()
            {
                return true;
            }
        }
    }
    false
}

#[must_use]
pub fn analyze(source: &SourceFile, levels: &LintTable) -> Vec<Diagnostic> {
    let dialect = match source.script_kind() {
        ScriptKind::JavaScript | ScriptKind::JavaScriptReact => SourceDialect::JavaScript,
        ScriptKind::TypeScript | ScriptKind::TypeScriptReact | ScriptKind::Json => {
            SourceDialect::TypeScript
        }
    };
    if crate::lint::RULES
        .iter()
        .all(|rule| levels.level_for_source(rule.id(), dialect) == crate::lint::LintLevel::Allow)
    {
        return Vec::new();
    }
    let mut cooked_identifiers = BTreeMap::new();
    for token in source.tokens() {
        if matches!(
            token.kind(),
            TokenKind::Identifier | TokenKind::EscapedContextualKeyword
        ) && let Some(Cow::Owned(text)) = source.identifier_text(token)
        {
            let range = token.range();
            cooked_identifiers.insert((range.start().get(), range.end().get()), text);
        }
    }
    let mut tokens = Vec::with_capacity(source.tokens().len());
    let mut comments = Vec::new();
    for token in source.tokens() {
        match token.kind() {
            TokenKind::Whitespace => {}
            TokenKind::LineComment | TokenKind::BlockComment => {
                if let Some(text) = source.token_text(token) {
                    comments.push(SyntaxToken {
                        kind: token.kind(),
                        text,
                        range: token.range(),
                    });
                }
            }
            _ => {
                let range = token.range();
                let text = if cooked_identifiers.is_empty() {
                    source.token_text(token)
                } else {
                    cooked_identifiers
                        .get(&(range.start().get(), range.end().get()))
                        .map(String::as_str)
                        .or_else(|| source.token_text(token))
                };
                if let Some(text) = text {
                    tokens.push(SyntaxToken {
                        kind: token.kind(),
                        text,
                        range,
                    });
                }
            }
        }
    }
    let mut findings = Vec::<(&'static str, TextRange, &'static str)>::new();

    find_escape_hatches(&tokens, &comments, &mut findings);
    find_non_erasable_and_legacy(source.script_kind(), &tokens, &mut findings);
    find_modules(&tokens, &mut findings);
    find_class_fields(&tokens, &mut findings);
    find_enums(&tokens, &mut findings);
    find_declaration_merges(&tokens, &mut findings);
    find_hygiene(source, &tokens, &mut findings);
    find_syntactic_footguns(&tokens, &mut findings);
    find_catalog_completion(source, &tokens, &comments, &mut findings);

    let mut diagnostics = findings
        .into_iter()
        .filter_map(|(code, range, message)| {
            let rule = rule_by_code(code).expect("syntax rule code must be registered");
            let level = levels.level_for_source(rule.id(), dialect);
            if is_suppressed_by_comment(source.source_text(), range.start(), rule.id(), level) {
                return None;
            }
            Diagnostic::lint(level, rule.id(), source.source_id(), range, message)
        })
        .collect::<Vec<_>>();
    diagnostics.sort();
    diagnostics
}

/// Runs every checker-dependent rule over the frozen semantic model.
#[must_use]
pub fn analyze_semantic(
    source: &SourceFile,
    model: &SemanticModel,
    program: Option<&ProgramSemanticModel>,
    levels: &LintTable,
) -> Vec<Diagnostic> {
    semantic::analyze(source, model, program, levels)
}

/// Runs syntax rules with their settled default levels.
#[must_use]
pub fn analyze_default(source: &SourceFile) -> Vec<Diagnostic> {
    analyze(source, &LintTable::new(LintProfile::Default))
}

/// Runs compiler-option rules at the configuration boundary.
#[must_use]
pub fn analyze_compiler_options(
    options: CompilerLintOptions,
    levels: &LintTable,
    source_id: SourceId,
) -> Vec<Diagnostic> {
    let mut diagnostics = Vec::new();
    for (enabled, code, message) in [
        (
            options.preserve_const_enums,
            "BAMTS-W082",
            "preserveConstEnums retains runtime enum objects while inlining uses",
        ),
        (
            options.emit_decorator_metadata,
            "BAMTS-W083",
            "emitDecoratorMetadata couples runtime reflection to compiler types",
        ),
        (
            !options.use_define_for_class_fields,
            "BAMTS-W084",
            "useDefineForClassFields=false selects legacy setter-invoking semantics",
        ),
    ] {
        if !enabled {
            continue;
        }
        let rule = rule_by_code(code).expect("configuration rule code must be registered");
        if let Some(diagnostic) = Diagnostic::lint(
            levels.level(rule.id()),
            rule.id(),
            source_id,
            TextRange::new(Utf16Pos::ZERO, Utf16Pos::ZERO).expect("zero range is valid"),
            message,
        ) {
            diagnostics.push(diagnostic);
        }
    }
    diagnostics.sort();
    diagnostics
}

fn push(
    findings: &mut Vec<(&'static str, TextRange, &'static str)>,
    code: &'static str,
    token: SyntaxToken<'_>,
    message: &'static str,
) {
    findings.push((code, token.range, message));
}

fn find_escape_hatches(
    tokens: &[SyntaxToken<'_>],
    comments: &[SyntaxToken<'_>],
    findings: &mut Vec<(&'static str, TextRange, &'static str)>,
) {
    for (index, token) in tokens.iter().copied().enumerate() {
        if token.kind == TokenKind::KwAny {
            push(
                findings,
                "BAMTS-W017",
                token,
                "explicit any bypasses static checking",
            );
        }
        if token.kind == TokenKind::KwAs
            && tokens
                .get(index + 1)
                .is_some_and(|next| next.is("any") || next.is("unknown"))
            && tokens
                .get(index + 2)
                .is_some_and(|next| next.kind == TokenKind::KwAs)
        {
            push(
                findings,
                "BAMTS-W020",
                token,
                "double assertion bypasses type compatibility",
            );
        }
        if token.kind == TokenKind::Bang
            && index > 0
            && tokens[index - 1].identifier()
            && !tokens
                .get(index + 1)
                .is_some_and(|next| next.kind == TokenKind::Colon)
        {
            push(
                findings,
                "BAMTS-W021",
                token,
                "non-null assertion bypasses nullability proof",
            );
        }
        if token.kind == TokenKind::Bang
            && index > 0
            && tokens[index - 1].identifier()
            && tokens
                .get(index + 1)
                .is_some_and(|next| next.kind == TokenKind::Colon)
        {
            push(
                findings,
                "BAMTS-W022",
                token,
                "definite-assignment assertion bypasses initialization proof",
            );
        }
    }
    for comment in comments {
        if ["@ts-ignore", "@ts-expect-error", "@ts-nocheck"]
            .iter()
            .any(|directive| comment.text.contains(directive))
        {
            push(
                findings,
                "BAMTS-W023",
                *comment,
                "diagnostic suppression directive hides compiler findings",
            );
        }
    }
}

fn find_non_erasable_and_legacy(
    script_kind: ScriptKind,
    tokens: &[SyntaxToken<'_>],
    findings: &mut Vec<(&'static str, TextRange, &'static str)>,
) {
    for (index, token) in tokens.iter().copied().enumerate() {
        if token.kind == TokenKind::KwNamespace
            && let Some((start, end)) =
                delimited_after(tokens, index, TokenKind::LBrace, TokenKind::RBrace)
            && tokens[start + 1..end].iter().any(|inner| {
                matches!(
                    inner.kind,
                    TokenKind::KwConst
                        | TokenKind::KwLet
                        | TokenKind::KwVar
                        | TokenKind::KwFunction
                        | TokenKind::KwClass
                        | TokenKind::KwEnum
                )
            })
        {
            push(
                findings,
                "BAMTS-W024",
                token,
                "runtime namespace requires non-erasable emit",
            );
        }
        if token.kind == TokenKind::KwConstructor
            && let Some((start, end)) =
                delimited_after(tokens, index, TokenKind::LParen, TokenKind::RParen)
            && tokens[start + 1..end].iter().any(|parameter| {
                matches!(
                    parameter.kind,
                    TokenKind::KwPublic
                        | TokenKind::KwPrivate
                        | TokenKind::KwProtected
                        | TokenKind::KwReadonly
                )
            })
        {
            push(
                findings,
                "BAMTS-W025",
                token,
                "parameter property requires runtime field synthesis",
            );
        }
        if token.kind == TokenKind::At {
            push(
                findings,
                "BAMTS-W026",
                token,
                "decorator syntax depends on legacy transform semantics",
            );
        }
        if token.kind == TokenKind::LessThan
            && assertion_can_start_at(tokens, index)
            && tokens.get(index + 1).is_some_and(|next| {
                next.identifier()
                    || matches!(
                        next.kind,
                        TokenKind::KwAny
                            | TokenKind::KwBigint
                            | TokenKind::KwBoolean
                            | TokenKind::KwNever
                            | TokenKind::KwNumber
                            | TokenKind::KwObject
                            | TokenKind::KwString
                            | TokenKind::KwSymbol
                            | TokenKind::KwUnknown
                    )
            })
            && tokens
                .get(index + 2)
                .is_some_and(|next| next.kind == TokenKind::GreaterThan)
            && tokens.get(index + 3).is_some_and(|next| {
                next.identifier()
                    || matches!(
                        next.kind,
                        TokenKind::NumericLiteral | TokenKind::StringLiteral | TokenKind::LParen
                    )
            })
        {
            push(
                findings,
                "BAMTS-W027",
                token,
                "angle-bracket assertion is ambiguous with JSX",
            );
        }
    }
    if matches!(
        script_kind,
        ScriptKind::TypeScriptReact | ScriptKind::JavaScriptReact
    ) {
        for (index, token) in tokens.iter().copied().enumerate() {
            if token.kind == TokenKind::LessThan && looks_like_jsx(tokens, index) {
                push(
                    findings,
                    "BAMTS-W029",
                    token,
                    "JSX syntax requires a runtime transform",
                );
                break;
            }
        }
    }
}

fn find_modules(
    tokens: &[SyntaxToken<'_>],
    findings: &mut Vec<(&'static str, TextRange, &'static str)>,
) {
    let esm = tokens.iter().enumerate().any(|(index, token)| {
        (token.kind == TokenKind::KwExport
            && !tokens
                .get(index + 1)
                .is_some_and(|next| next.kind == TokenKind::Eq))
            || (token.kind == TokenKind::KwImport
                && !tokens
                    .get(index + 1)
                    .is_some_and(|next| next.kind == TokenKind::LParen))
    });
    let common_js = tokens.iter().enumerate().find_map(|(index, token)| {
        ((token.is("require")
            && tokens
                .get(index + 1)
                .is_some_and(|next| next.kind == TokenKind::LParen))
            || (token.is("module")
                && tokens
                    .get(index + 1)
                    .is_some_and(|next| next.kind == TokenKind::Dot)
                && tokens.get(index + 2).is_some_and(|next| next.is("exports")))
            || (token.is("exports")
                && tokens
                    .get(index + 1)
                    .is_some_and(|next| next.kind == TokenKind::Dot)))
        .then_some(*token)
    });

    for (index, token) in tokens.iter().copied().enumerate() {
        if (token.kind == TokenKind::KwImport
            && tokens[index + 1..tokens.len().min(index + 8)]
                .iter()
                .any(|next| next.kind == TokenKind::Eq))
            || (token.kind == TokenKind::KwExport
                && tokens
                    .get(index + 1)
                    .is_some_and(|next| next.kind == TokenKind::Eq))
        {
            push(
                findings,
                "BAMTS-W030",
                token,
                "import/export equals requires module rewriting",
            );
        }
        if token.kind == TokenKind::StringLiteral
            && is_module_source(tokens, index)
            && extensionless_relative(token.text)
        {
            push(
                findings,
                "BAMTS-W036",
                token,
                "relative ESM import omits its runtime file extension",
            );
        }
    }
    if esm {
        if let Some(token) = common_js {
            push(
                findings,
                "BAMTS-W033",
                token,
                "CommonJS binding appears in an ES module",
            );
        }
    } else if let Some(token) = tokens.first().copied() {
        push(
            findings,
            "BAMTS-W034",
            token,
            "file has implicit script rather than module semantics",
        );
    }
}

fn find_class_fields(
    tokens: &[SyntaxToken<'_>],
    findings: &mut Vec<(&'static str, TextRange, &'static str)>,
) {
    for (class_index, class_token) in tokens.iter().copied().enumerate() {
        if class_token.kind != TokenKind::KwClass {
            continue;
        }
        let Some((start, end)) =
            delimited_after(tokens, class_index, TokenKind::LBrace, TokenKind::RBrace)
        else {
            continue;
        };
        let body = &tokens[start + 1..end];
        let mut nested = 0usize;
        for (index, token) in body.iter().copied().enumerate() {
            if matches!(
                token.kind,
                TokenKind::RBrace | TokenKind::RBracket | TokenKind::RParen
            ) {
                nested = nested.saturating_sub(1);
                continue;
            }
            if nested == 0 {
                if token.identifier()
                    && body
                        .get(index + 1)
                        .is_some_and(|next| next.kind == TokenKind::Colon)
                    && field_terminator_without_initializer(body, index + 2)
                {
                    push(
                        findings,
                        "BAMTS-W039",
                        token,
                        "uninitialized field has standard define-time runtime presence",
                    );
                }
                if matches!(token.kind, TokenKind::KwPrivate | TokenKind::KwProtected)
                    && body.get(index + 1).is_some_and(|next| next.identifier())
                    && body.get(index + 2).is_some_and(|next| {
                        matches!(
                            next.kind,
                            TokenKind::Colon | TokenKind::Eq | TokenKind::Semicolon
                        )
                    })
                {
                    push(
                        findings,
                        "BAMTS-W042",
                        token,
                        "TypeScript private field is erased rather than runtime-private",
                    );
                }
            }
            if matches!(
                token.kind,
                TokenKind::LBrace | TokenKind::LBracket | TokenKind::LParen
            ) {
                nested += 1;
            }
        }
    }
}

fn find_enums(
    tokens: &[SyntaxToken<'_>],
    findings: &mut Vec<(&'static str, TextRange, &'static str)>,
) {
    for (index, token) in tokens.iter().copied().enumerate() {
        if token.kind != TokenKind::KwEnum {
            continue;
        }
        let is_const = index > 0 && tokens[index - 1].kind == TokenKind::KwConst;
        push(
            findings,
            if is_const { "BAMTS-W044" } else { "BAMTS-W043" },
            token,
            if is_const {
                "const enum requires compile-time use inlining"
            } else {
                "non-const enum creates a runtime object"
            },
        );
        let Some((start, end)) =
            delimited_after(tokens, index, TokenKind::LBrace, TokenKind::RBrace)
        else {
            continue;
        };
        let mut kinds = BTreeSet::new();
        for member in split_top_level(&tokens[start + 1..end], TokenKind::Comma) {
            let Some(equal) = member.iter().position(|item| item.kind == TokenKind::Eq) else {
                continue;
            };
            let initializer = &member[equal + 1..];
            if let Some(first) = initializer.first().copied() {
                if first.kind == TokenKind::StringLiteral {
                    kinds.insert("string");
                } else if first.kind == TokenKind::NumericLiteral
                    || (first.kind == TokenKind::Minus
                        && initializer
                            .get(1)
                            .is_some_and(|next| next.kind == TokenKind::NumericLiteral))
                {
                    kinds.insert("number");
                } else if initializer
                    .iter()
                    .any(|item| item.kind == TokenKind::LParen)
                {
                    push(
                        findings,
                        "BAMTS-W047",
                        first,
                        "computed enum member is not a constant expression",
                    );
                }
            }
        }
        if kinds.len() > 1 {
            push(
                findings,
                "BAMTS-W046",
                token,
                "enum mixes string and numeric members",
            );
        }
    }
}

fn find_declaration_merges(
    tokens: &[SyntaxToken<'_>],
    findings: &mut Vec<(&'static str, TextRange, &'static str)>,
) {
    let mut interfaces = BTreeMap::<&str, SyntaxToken<'_>>::new();
    let mut values = BTreeMap::<&str, SyntaxToken<'_>>::new();
    let mut namespaces = BTreeMap::<&str, SyntaxToken<'_>>::new();
    for (index, token) in tokens.iter().copied().enumerate() {
        let Some(name) = tokens
            .get(index + 1)
            .copied()
            .filter(|next| next.identifier())
        else {
            continue;
        };
        match token.kind {
            TokenKind::KwInterface => {
                if interfaces.insert(name.text, name).is_some() {
                    push(
                        findings,
                        "BAMTS-W049",
                        name,
                        "same-scope interface declarations merge",
                    );
                }
            }
            TokenKind::KwClass | TokenKind::KwFunction | TokenKind::KwEnum => {
                values.insert(name.text, name);
            }
            TokenKind::KwNamespace => {
                namespaces.insert(name.text, name);
            }
            _ => {}
        }
    }
    for (name, token) in namespaces {
        if values.contains_key(name) {
            push(
                findings,
                "BAMTS-W050",
                token,
                "namespace merges with a runtime value declaration",
            );
        }
    }
    for (index, token) in tokens.iter().copied().enumerate() {
        if token.kind != TokenKind::KwDeclare {
            continue;
        }
        match tokens.get(index + 1).map(|next| next.kind) {
            Some(TokenKind::Identifier) if tokens[index + 1].is("global") => push(
                findings,
                "BAMTS-W051",
                token,
                "global augmentation mutates the global declaration environment",
            ),
            Some(TokenKind::Identifier) if tokens[index + 1].is("module") => push(
                findings,
                "BAMTS-W052",
                token,
                "module augmentation mutates another module's declarations",
            ),
            Some(
                TokenKind::KwConst
                | TokenKind::KwLet
                | TokenKind::KwVar
                | TokenKind::KwFunction
                | TokenKind::KwClass,
            ) => push(
                findings,
                "BAMTS-W053",
                token,
                "ambient value declaration has no locally verifiable runtime provider",
            ),
            _ => {}
        }
    }
}

fn find_hygiene(
    source: &SourceFile,
    tokens: &[SyntaxToken<'_>],
    findings: &mut Vec<(&'static str, TextRange, &'static str)>,
) {
    for (index, token) in tokens.iter().copied().enumerate() {
        if token.identifier()
            && tokens
                .get(index + 1)
                .is_some_and(|next| next.kind == TokenKind::Colon)
            && tokens.get(index + 2).is_some_and(|statement| {
                matches!(
                    statement.kind,
                    TokenKind::KwDo
                        | TokenKind::KwFor
                        | TokenKind::KwIf
                        | TokenKind::KwSwitch
                        | TokenKind::KwTry
                        | TokenKind::KwWhile
                        | TokenKind::KwWith
                )
            })
            && !tokens.iter().enumerate().any(|(use_index, candidate)| {
                matches!(candidate.kind, TokenKind::KwBreak | TokenKind::KwContinue)
                    && tokens
                        .get(use_index + 1)
                        .is_some_and(|label| label.text == token.text)
            })
        {
            push(
                findings,
                "BAMTS-W068",
                token,
                "label is never targeted by break or continue",
            );
        }
    }

    let mut use_counts = std::collections::HashMap::<&str, usize>::with_capacity(tokens.len() / 2);
    for token in tokens {
        if token.identifier() {
            *use_counts.entry(token.text).or_insert(0) += 1;
        }
    }
    let exported = inline_exported_binding_ranges(source);
    for (index, token) in tokens.iter().copied().enumerate() {
        if matches!(
            token.kind,
            TokenKind::KwConst | TokenKind::KwLet | TokenKind::KwVar
        ) && let Some(name) = tokens
            .get(index + 1)
            .copied()
            .filter(|next| next.identifier())
            && use_counts.get(name.text).copied().unwrap_or(0) == 1
            && !exported.contains(&(name.range.start(), name.range.end()))
        {
            push(findings, "BAMTS-W069", name, "local binding is never read");
        }
        if token.kind == TokenKind::KwFunction
            && let Some((start, end)) =
                delimited_after(tokens, index, TokenKind::LParen, TokenKind::RParen)
        {
            for parameter in split_top_level(&tokens[start + 1..end], TokenKind::Comma) {
                if let Some(name) = parameter.iter().copied().find(|item| item.identifier())
                    && use_counts.get(name.text).copied().unwrap_or(0) == 1
                {
                    push(findings, "BAMTS-W070", name, "parameter is never read");
                }
            }
        }
    }
}

fn find_syntactic_footguns(
    tokens: &[SyntaxToken<'_>],
    findings: &mut Vec<(&'static str, TextRange, &'static str)>,
) {
    for (index, token) in tokens.iter().copied().enumerate() {
        if matches!(token.kind, TokenKind::EqEqEq | TokenKind::BangEqEq)
            && (tokens
                .get(index.wrapping_sub(1))
                .is_some_and(|side| side.is("NaN"))
                || tokens.get(index + 1).is_some_and(|side| side.is("NaN")))
        {
            push(
                findings,
                "BAMTS-W079",
                token,
                "strict comparison with NaN is always false",
            );
        }
    }
}
fn assertion_can_start_at(tokens: &[SyntaxToken<'_>], index: usize) -> bool {
    index == 0
        || tokens.get(index - 1).is_some_and(|previous| {
            matches!(
                previous.kind,
                TokenKind::Arrow
                    | TokenKind::Colon
                    | TokenKind::Comma
                    | TokenKind::Eq
                    | TokenKind::LBracket
                    | TokenKind::LParen
                    | TokenKind::KwReturn
            )
        })
}

fn looks_like_jsx(tokens: &[SyntaxToken<'_>], index: usize) -> bool {
    let Some(next) = tokens.get(index + 1).copied() else {
        return false;
    };
    let fragment = next.kind == TokenKind::GreaterThan;
    if !fragment && !next.identifier() {
        return false;
    }
    let tag = next.text;
    let limit = tokens.len().min(index + 64);
    for cursor in index + 2..limit {
        if tokens[cursor].kind == TokenKind::Semicolon {
            return false;
        }
        if tokens[cursor].kind != TokenKind::GreaterThan {
            continue;
        }
        if tokens
            .get(cursor.wrapping_sub(1))
            .is_some_and(|token| token.kind == TokenKind::Slash)
        {
            return true;
        }
        return tokens[cursor + 1..limit]
            .windows(if fragment { 3 } else { 4 })
            .any(|closing| {
                closing[0].kind == TokenKind::LessThan
                    && closing[1].kind == TokenKind::Slash
                    && if fragment {
                        closing[2].kind == TokenKind::GreaterThan
                    } else {
                        closing[2].text == tag && closing[3].kind == TokenKind::GreaterThan
                    }
            });
    }
    false
}

fn delimited_after(
    tokens: &[SyntaxToken<'_>],
    index: usize,
    open: TokenKind,
    close: TokenKind,
) -> Option<(usize, usize)> {
    let start = tokens[index..]
        .iter()
        .position(|token| token.kind == open)?
        + index;
    let mut depth = 0usize;
    for (offset, token) in tokens[start..].iter().enumerate() {
        if token.kind == open {
            depth += 1;
        } else if token.kind == close {
            depth -= 1;
            if depth == 0 {
                return Some((start, start + offset));
            }
        }
    }
    None
}

fn split_top_level<'tokens, 'source>(
    tokens: &'tokens [SyntaxToken<'source>],
    separator: TokenKind,
) -> Vec<&'tokens [SyntaxToken<'source>]> {
    let mut result = Vec::new();
    let mut start = 0usize;
    let mut depth = 0usize;
    for (index, token) in tokens.iter().enumerate() {
        match token.kind {
            TokenKind::LParen | TokenKind::LBracket | TokenKind::LBrace => depth += 1,
            TokenKind::RParen | TokenKind::RBracket | TokenKind::RBrace => {
                depth = depth.saturating_sub(1)
            }
            kind if kind == separator && depth == 0 => {
                result.push(&tokens[start..index]);
                start = index + 1;
            }
            _ => {}
        }
    }
    result.push(&tokens[start..]);
    result
}

fn field_terminator_without_initializer(tokens: &[SyntaxToken<'_>], start: usize) -> bool {
    for token in &tokens[start..] {
        match token.kind {
            TokenKind::Eq => return false,
            TokenKind::Semicolon | TokenKind::RBrace => return true,
            _ => {}
        }
    }
    false
}

fn is_module_source(tokens: &[SyntaxToken<'_>], index: usize) -> bool {
    index > 0
        && (tokens[index - 1].kind == TokenKind::KwFrom
            || tokens[index - 1].kind == TokenKind::KwImport
            || (index > 1
                && tokens[index - 2].kind == TokenKind::KwExport
                && tokens[index - 1].kind == TokenKind::Star))
}

fn extensionless_relative(literal: &str) -> bool {
    let value = literal.trim_matches(['\'', '"']);
    if !(value.starts_with("./") || value.starts_with("../")) {
        return false;
    }
    let last = value.rsplit('/').next().unwrap_or(value);
    !last.contains('.')
}

/// Inline exports are identified by their parsed binding ranges. A property
/// named export cannot export an adjacent declaration, and namespace exports
/// belong to their own statement lists. Ambient declarations wrap their
/// payload in `Statement::Declare`, so unwrap those wrappers before matching:
/// otherwise `declare namespace` and `declare module` bodies never contribute
/// their explicit exports.
fn inline_exported_binding_ranges(source: &SourceFile) -> BTreeSet<(Utf16Pos, Utf16Pos)> {
    let mut exported = BTreeSet::new();
    let mut pending: Vec<_> = source.statements().iter().collect();
    while let Some(statement) = pending.pop() {
        let mut statement = statement;
        while let Statement::Declare(inner) = statement.data() {
            statement = inner;
        }
        let statement = match statement.data() {
            Statement::Export(ExportDeclaration::Named(ExportNamedDeclaration::Declaration(
                inner,
            ))) => {
                if let Statement::Variable(declaration) = inner.data() {
                    for declarator in &declaration.declarations {
                        collect_exported_binding_ranges(&declarator.data().binding, &mut exported);
                    }
                }
                inner
            }
            _ => statement,
        };
        if let Statement::Namespace(namespace) = statement.data() {
            pending.extend(&namespace.body.data().statements);
        }
    }
    exported
}

fn collect_exported_binding_ranges(
    pattern: &Pattern,
    exported: &mut BTreeSet<(Utf16Pos, Utf16Pos)>,
) {
    match pattern.data() {
        BindingPattern::Identifier(identifier) => {
            exported.insert((identifier.range().start(), identifier.range().end()));
        }
        BindingPattern::Object(object) => {
            for property in &object.properties {
                collect_exported_binding_ranges(&property.binding, exported);
            }
        }
        BindingPattern::Array(array) => {
            for element in &array.elements {
                if let ArrayBindingElement::Binding(inner) = element {
                    collect_exported_binding_ranges(inner, exported);
                }
            }
        }
        BindingPattern::Rest(rest) => {
            collect_exported_binding_ranges(&rest.argument, exported);
        }
        BindingPattern::Assignment(assignment) => {
            collect_exported_binding_ranges(&assignment.left, exported);
        }
        BindingPattern::Missing(_) => {}
    }
}

fn find_catalog_completion(
    source: &SourceFile,
    tokens: &[SyntaxToken<'_>],
    comments: &[SyntaxToken<'_>],
    findings: &mut Vec<(&'static str, TextRange, &'static str)>,
) {
    let anchor = tokens.first().map_or(source.range(), |token| token.range);
    if matches!(
        source.script_kind(),
        ScriptKind::JavaScript | ScriptKind::JavaScriptReact
    ) {
        findings.push((
            "BAMTS-W054",
            anchor,
            "JavaScript source enters the typed program",
        ));
    }
    for comment in comments {
        if comment.text.contains("@type {") || comment.text.contains("@typedef {") {
            push(
                findings,
                "BAMTS-W055",
                *comment,
                "JSDoc comment carries JavaScript type syntax",
            );
        }
        if comment.text.contains("@ts-check") {
            push(
                findings,
                "BAMTS-W057",
                *comment,
                "per-file ts-check directive changes checking policy",
            );
        }
    }
    for window in tokens.windows(7) {
        if window[0].identifier()
            && window[1].kind == TokenKind::Dot
            && window[2].is("prototype")
            && window[3].kind == TokenKind::Dot
            && window[4].identifier()
            && window[5].kind == TokenKind::Eq
            && window[6].is("function")
        {
            push(
                findings,
                "BAMTS-W056",
                window[2],
                "prototype assignment implements class-like behavior",
            );
        }
    }
    visit_statement_list(source.statements(), source.script_kind(), findings);
}

mod ast_walk;
use self::ast_walk::*;

#[cfg(test)]
mod tests;
