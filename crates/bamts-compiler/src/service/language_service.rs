use std::{
    borrow::Cow,
    collections::{BTreeMap, BTreeSet, HashSet},
    path::{Path, PathBuf},
    sync::Arc,
};

use super::{DocumentSnapshot, ServiceError, ServiceState, filesystem::FileSystem};
use crate::checker::binder::{PropertyAnchor, PropertyAnchorKind, PropertyId};
use crate::{
    checker::{
        PropertyType, SemanticModel, SymbolId, SymbolKind, Type, TypeId, TypeTable, render_type,
    },
    diagnostic::DiagnosticSeverity,
    scanner,
    source::{MAX_SOURCE_BYTES, ScriptKind, SourceId, SourceText, TextRange, Utf16Pos},
    syntax::{Accessibility, Token, TokenKind, VariableKind},
};

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Completion {
    pub name: String,
    pub kind: SymbolKind,
    pub replacement: TextRange,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Location {
    pub path: PathBuf,
    pub range: TextRange,
    /// Whether this location is the symbol's declaration rather than a use.
    pub is_declaration: bool,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DocumentEdit {
    pub path: PathBuf,
    pub range: TextRange,
    pub replacement: String,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RenameEdit {
    pub edits: Vec<DocumentEdit>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RenameResult {
    pub symbol: String,
    pub edit: RenameEdit,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DiagnosticEntry {
    pub path: PathBuf,
    pub range: TextRange,
    pub code: &'static str,
    pub severity: DiagnosticSeverity,
    pub message: String,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum QuickInfoKind {
    Symbol(SymbolKind),
    Property,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct QuickInfo {
    pub name: String,
    pub kind: QuickInfoKind,
    pub type_display: String,
    pub range: TextRange,
}

impl QuickInfo {
    #[must_use]
    pub fn display(&self) -> String {
        let kind = match self.kind {
            QuickInfoKind::Symbol(SymbolKind::Variable(VariableKind::Const)) => "const",
            QuickInfoKind::Symbol(SymbolKind::Variable(VariableKind::Let)) => "let",
            QuickInfoKind::Symbol(SymbolKind::Variable(VariableKind::Var)) => "var",
            QuickInfoKind::Symbol(SymbolKind::Variable(VariableKind::Using)) => "using",
            QuickInfoKind::Symbol(SymbolKind::Variable(VariableKind::AwaitUsing)) => "await using",
            QuickInfoKind::Symbol(SymbolKind::Function) => "function",
            QuickInfoKind::Symbol(SymbolKind::Class) => "class",
            QuickInfoKind::Symbol(SymbolKind::Interface) => "interface",
            QuickInfoKind::Symbol(SymbolKind::TypeAlias) => "type",
            QuickInfoKind::Symbol(SymbolKind::Enum) => "enum",
            QuickInfoKind::Symbol(SymbolKind::EnumMember) => "enum member",
            QuickInfoKind::Symbol(SymbolKind::Parameter) => "parameter",
            QuickInfoKind::Symbol(SymbolKind::TypeParameter) => "type parameter",
            QuickInfoKind::Symbol(SymbolKind::Import) => "alias",
            QuickInfoKind::Symbol(SymbolKind::Namespace) => "namespace",
            QuickInfoKind::Symbol(SymbolKind::IntrinsicValue | SymbolKind::IntrinsicType) => {
                "symbol"
            }
            QuickInfoKind::Property => "property",
        };
        format!("{kind} {}: {}", self.name, self.type_display)
    }
}

impl<F: FileSystem> ServiceState<F> {
    /// Completes the name in the slot at `position`. In a member slot
    /// (`receiver.|` or `receiver.pre|`) the entries are the receiver
    /// type's accessible members filtered by the typed prefix, matching the
    /// fourslash member-completion rule (`isMemberCompletion`). Everywhere
    /// else the entries are the in-scope symbols filtered by the typed
    /// prefix, exactly as before. A member slot the model cannot resolve
    /// keeps the symbol list, so unmodeled receivers behave as they did.
    pub fn completions(
        &mut self,
        path: impl AsRef<Path>,
        position: Utf16Pos,
    ) -> Result<Vec<Completion>, ServiceError> {
        let document = self.ensure_document(path.as_ref())?;
        validate_position(&document, position)?;
        let (prefix, replacement) = completion_prefix(&document, position);
        if let Some(dot) = member_access_dot(&document, position)
            && let Some(receiver) = member_receiver_type(document.semantic(), dot)
            && let Some(members) = member_entries(document.semantic().types(), receiver)
        {
            let mut seen = BTreeSet::new();
            let mut completions = members
                .into_iter()
                .filter(|(name, _)| name.starts_with(prefix.as_str()))
                .filter(|(name, _)| seen.insert(name.clone()))
                .map(|(name, kind)| Completion {
                    name,
                    kind,
                    replacement,
                })
                .collect::<Vec<_>>();
            completions.sort_by(|left, right| left.name.cmp(&right.name));
            return Ok(completions);
        }
        let mut seen = BTreeSet::new();
        let mut completions = document
            .semantic()
            .symbols()
            .iter()
            .filter(|symbol| symbol.name().starts_with(prefix.as_str()))
            .filter(|symbol| seen.insert(symbol.name().to_owned()))
            .map(|symbol| Completion {
                name: symbol.name().to_owned(),
                kind: symbol.kind(),
                replacement,
            })
            .collect::<Vec<_>>();
        completions.sort_by(|left, right| left.name.cmp(&right.name));
        Ok(completions)
    }

    pub fn definition(
        &mut self,
        path: impl AsRef<Path>,
        position: Utf16Pos,
    ) -> Result<Option<Location>, ServiceError> {
        let document = self.ensure_document(path.as_ref())?;
        let Some(symbol) = symbol_at(&document, position)? else {
            return Ok(property_definition_location(&document, position));
        };
        Ok(Some(Location {
            path: document.path().to_path_buf(),
            range: document.semantic().symbol(symbol).range(),
            is_declaration: true,
        }))
    }

    pub fn quick_info(
        &mut self,
        path: impl AsRef<Path>,
        position: Utf16Pos,
    ) -> Result<Option<QuickInfo>, ServiceError> {
        let document = self.ensure_document(path.as_ref())?;
        let symbol = symbol_at(&document, position)?;
        let Some(token) = token_at(&document, position) else {
            return Ok(None);
        };
        let Some(symbol) = symbol else {
            return Ok(property_quick_info(&document, token));
        };
        let model = document.semantic();
        let target = model.symbol(symbol);
        let type_id = model.symbol_type(symbol);
        if matches!(model.types().get(type_id), crate::checker::Type::Error) {
            return Ok(None);
        }
        Ok(Some(QuickInfo {
            name: target.name().to_owned(),
            kind: QuickInfoKind::Symbol(target.kind()),
            type_display: render_type(model, type_id),
            range: token.range(),
        }))
    }

    pub fn references(
        &mut self,
        path: impl AsRef<Path>,
        position: Utf16Pos,
    ) -> Result<Vec<Location>, ServiceError> {
        let document = self.ensure_document(path.as_ref())?;
        let Some(symbol) = symbol_at(&document, position)? else {
            let Some(property_id) = property_anchor_at(&document, position) else {
                return Ok(Vec::new());
            };
            return Ok(property_reference_locations(&document, property_id));
        };
        Ok(reference_locations(&document, symbol))
    }

    pub fn rename(
        &mut self,
        path: impl AsRef<Path>,
        position: Utf16Pos,
        new_name: &str,
    ) -> Result<RenameResult, ServiceError> {
        let Some(name) = rename_identifier(new_name) else {
            return Err(ServiceError::InvalidRename(format!(
                "rename target is not an identifier: {new_name}"
            )));
        };
        let new_name = name.as_ref();
        let document = self.ensure_document(path.as_ref())?;
        validate_position(&document, position)?;
        if let Some(property_id) = property_anchor_at(&document, position) {
            return rename_property(&document, property_id, new_name);
        }
        if !is_binding_identifier(new_name) {
            return Err(ServiceError::InvalidRename(format!(
                "rename target is not a binding identifier: {new_name}"
            )));
        }
        let symbol = symbol_at(&document, position)?.ok_or(ServiceError::RenameUnavailable)?;
        let target = document.semantic().symbol(symbol);
        let old_name = target.name();
        let model = document.semantic();
        if model
            .symbols()
            .iter()
            .enumerate()
            .any(|(index, candidate)| {
                index != symbol_index(symbol)
                    && candidate.scope() == target.scope()
                    && candidate.name() == new_name
            })
        {
            return Err(ServiceError::InvalidRename(format!(
                "rename would conflict with existing symbol `{new_name}`"
            )));
        }
        let shorthand_refs = collect_shorthand_value_references(document.source(), model);
        let locations = reference_locations_with_shorthand(&document, symbol, &shorthand_refs);
        let shorthand_ranges: HashSet<TextRange> = model
            .property_anchors()
            .iter()
            .filter(|anchor| matches!(anchor.kind, PropertyAnchorKind::Shorthand))
            .map(|anchor| anchor.range)
            .collect();
        let edits: Vec<DocumentEdit> = locations
            .iter()
            .map(|location| {
                let replacement =
                    if !location.is_declaration && shorthand_ranges.contains(&location.range) {
                        format!("{old_name}: {new_name}")
                    } else {
                        new_name.to_owned()
                    };
                DocumentEdit {
                    path: location.path.clone(),
                    range: location.range,
                    replacement,
                }
            })
            .collect();
        verify_rename_alpha_equivalence(
            &document,
            symbol,
            old_name,
            new_name,
            &locations,
            &edits,
            &shorthand_refs,
            &shorthand_ranges,
        )?;
        Ok(RenameResult {
            symbol: old_name.to_owned(),
            edit: RenameEdit { edits },
        })
    }

    pub fn diagnostics(
        &mut self,
        path: impl AsRef<Path>,
    ) -> Result<Vec<DiagnosticEntry>, ServiceError> {
        let document = self.ensure_document(path.as_ref())?;
        Ok(document
            .diagnostics()
            .iter()
            .map(|diagnostic| DiagnosticEntry {
                path: document.path().to_path_buf(),
                range: diagnostic.range(),
                code: diagnostic.code().as_str(),
                severity: diagnostic.severity(),
                message: diagnostic.message().to_owned(),
            })
            .collect())
    }
}

fn validate_position(document: &DocumentSnapshot, position: Utf16Pos) -> Result<(), ServiceError> {
    document
        .source()
        .source_text()
        .utf16_to_byte(position)
        .map(|_| ())
        .map_err(|_| ServiceError::InvalidPosition {
            path: document.path().to_path_buf(),
            offset: position.get(),
        })
}

fn completion_prefix(document: &DocumentSnapshot, position: Utf16Pos) -> (String, TextRange) {
    let Some(token) = token_at(document, position) else {
        return (
            String::new(),
            TextRange::new(position, position).expect("ordered empty range"),
        );
    };
    if identifier_text(document, token).is_none() {
        return (
            String::new(),
            TextRange::new(position, position).expect("ordered empty range"),
        );
    };
    if position < token.range().start() || position > token.range().end() {
        return (
            String::new(),
            TextRange::new(position, position).expect("ordered empty range"),
        );
    }
    let end = document
        .source()
        .source_text()
        .utf16_to_byte(position)
        .expect("position validated");
    let start = document
        .source()
        .source_text()
        .utf16_to_byte(token.range().start())
        .expect("token boundary");
    let prefix = document.source().source_text().as_str()[start..end].to_owned();
    (prefix, token.range())
}

/// When `position` sits in a member-name slot (`receiver.|` or
/// `receiver.pre|`), returns the range of the `.` or `?.` that opens the
/// slot. Any other slot (including a receiver name before its dot) yields
/// `None`, keeping the global symbol list.
fn member_access_dot(document: &DocumentSnapshot, position: Utf16Pos) -> Option<TextRange> {
    let tokens = document.source().tokens();
    if let Some(token) = token_at(document, position)
        && identifier_text(document, token).is_some()
    {
        let index = tokens
            .iter()
            .position(|candidate| candidate.range() == token.range())?;
        let dot = tokens.get(index.checked_sub(1)?)?;
        return matches!(dot.kind(), TokenKind::Dot | TokenKind::QuestionDot)
            .then_some(dot.range());
    }
    let (index, dot) = tokens.iter().enumerate().rfind(|(_, token)| {
        !token.is_missing()
            && matches!(token.kind(), TokenKind::Dot | TokenKind::QuestionDot)
            && token.range().end() <= position
    })?;
    let blocked = tokens[index + 1..]
        .iter()
        .any(|token| !token.is_missing() && token.range().start() < position);
    (!blocked).then_some(dot.range())
}

/// Resolves the receiver of the member slot opened by `dot`: the longest
/// typed expression ending where the dot starts. `None` means the receiver
/// has no recorded type and the slot keeps the symbol list.
fn member_receiver_type(model: &SemanticModel, dot: TextRange) -> Option<TypeId> {
    model
        .typed_expressions()
        .iter()
        .filter(|(range, _)| range.start() < dot.start() && range.end() == dot.start())
        .max_by_key(|(range, _)| range.len())
        .map(|(_, type_id)| *type_id)
}

/// The closest existing symbol kind for a member entry. The `Completion`
/// surface carries `SymbolKind`, so methods read as functions, `readonly`
/// members as constants, and every other member as a mutable binding.
fn member_kind(property: &PropertyType) -> SymbolKind {
    if property.is_method() {
        SymbolKind::Function
    } else if property.readonly() {
        SymbolKind::Variable(VariableKind::Const)
    } else {
        SymbolKind::Variable(VariableKind::Let)
    }
}

/// Enumerates the accessible member names of `receiver` without mutating
/// the type table, so this runs on the immutable service snapshot. Objects
/// and concrete records contribute their properties. Class heads contribute
/// template members and constructor types contribute their static side. A
/// union keeps the members every part shares (the checker's own
/// property-read rule); an intersection offers every part's members.
/// `private` members never complete outside the declaring class.
/// Anything else (primitives, arrays, tuples, enums, aliases the table
/// has not reduced) yields no entries and the slot keeps the symbol list.
fn member_entries(table: &TypeTable, receiver: TypeId) -> Option<Vec<(String, SymbolKind)>> {
    let view = table.named_structural_view(receiver);
    if let Some(object) = table.current_object_view(view) {
        return Some(
            object
                .properties()
                .iter()
                .filter(|property| !matches!(property.access(), Accessibility::Private))
                .map(|property| (property.name().to_owned(), member_kind(property)))
                .collect(),
        );
    }
    match table.get(view) {
        Type::Named(symbol) | Type::AppliedClass { symbol, .. } => Some(
            table
                .class_template_properties(*symbol)
                .iter()
                .filter(|property| !matches!(property.access(), Accessibility::Private))
                .map(|property| (property.name().to_owned(), member_kind(property)))
                .collect(),
        ),
        Type::ConstructorType { structural, .. } => member_entries(table, *structural),
        Type::Union(members) => {
            let mut resolved = Vec::with_capacity(members.len());
            for member in members {
                resolved.push(
                    member_entries(table, *member)?
                        .into_iter()
                        .collect::<BTreeMap<_, _>>(),
                );
            }
            let mut iter = resolved.into_iter();
            let Some(mut common) = iter.next() else {
                return Some(Vec::new());
            };
            for entries in iter {
                common.retain(|name, _| entries.contains_key(name));
            }
            Some(common.into_iter().collect())
        }
        Type::Intersection(members) => {
            let mut seen = BTreeSet::new();
            let mut union = Vec::new();
            let mut any_modeled = false;
            for member in members {
                if let Some(entries) = member_entries(table, *member) {
                    any_modeled = true;
                    for (name, kind) in entries {
                        if seen.insert(name.clone()) {
                            union.push((name, kind));
                        }
                    }
                }
            }
            any_modeled.then_some(union)
        }
        _ => None,
    }
}

fn symbol_at(
    document: &DocumentSnapshot,
    position: Utf16Pos,
) -> Result<Option<SymbolId>, ServiceError> {
    validate_position(document, position)?;
    let Some(token) = token_at(document, position) else {
        return Ok(None);
    };
    if identifier_text(document, token).is_none() {
        return Ok(None);
    }
    let model = document.semantic();

    if let Some((index, _)) = model
        .symbols()
        .iter()
        .enumerate()
        .find(|(_, symbol)| symbol.range() == token.range())
    {
        let index = u32::try_from(index).expect("symbol table exceeds u32");
        return Ok(Some(SymbolId::new(index)));
    }

    if property_anchor_at(document, token.range().start()).is_some() {
        return Ok(None);
    }
    Ok(model
        .symbol_references()
        .iter()
        .find_map(|(range, symbol)| (*range == token.range()).then_some(*symbol)))
}

struct ShorthandValueCollector<'a> {
    model: &'a SemanticModel,
    refs: Vec<(TextRange, SymbolId)>,
}

impl<'ast> crate::public_ast::visitor::Visitor<'ast> for ShorthandValueCollector<'_> {
    type Break = std::convert::Infallible;

    fn visit(
        &mut self,
        node: crate::public_ast::NodeRef<'ast>,
    ) -> std::ops::ControlFlow<Self::Break> {
        if let crate::public_ast::NodeRef::ObjectMember(member) = node
            && let crate::syntax::ObjectMember::Property(property) = member.data()
            && property.shorthand
        {
            let resolved = match property.value.data() {
                crate::syntax::Expression::Identifier(ident) => self
                    .model
                    .reference(ident.id())
                    .or_else(|| self.model.reference(property.value.id())),
                _ => self.model.reference(property.value.id()),
            };
            if let Some(symbol) = resolved {
                self.refs.push((property.value.range(), symbol));
            }
        }
        std::ops::ControlFlow::Continue(())
    }
}

fn collect_shorthand_value_references(
    source: &crate::syntax::SourceFile,
    model: &SemanticModel,
) -> Vec<(TextRange, SymbolId)> {
    let mut collector = ShorthandValueCollector {
        model,
        refs: Vec::new(),
    };
    let _ = crate::public_ast::visitor::visit_source_file(source, &mut collector);
    collector.refs
}

fn shift_utf16_pos(pos: Utf16Pos, sorted_edits: &[DocumentEdit]) -> Utf16Pos {
    let mut delta: isize = 0;
    for edit in sorted_edits {
        if edit.range.end() <= pos {
            let new_len = edit.replacement.encode_utf16().count() as isize;
            let old_len = edit.range.len() as isize;
            delta += new_len - old_len;
        } else {
            break;
        }
    }
    let shifted = (pos.get() as isize + delta).max(0) as usize;
    Utf16Pos::new(shifted)
}

fn shift_untouched_range(range: TextRange, sorted_edits: &[DocumentEdit]) -> Option<TextRange> {
    let start = shift_utf16_pos(range.start(), sorted_edits);
    let end = shift_utf16_pos(range.end(), sorted_edits);
    TextRange::new(start, end).ok()
}

#[expect(
    clippy::too_many_arguments,
    reason = "rename alpha-equivalence verification inputs"
)]
fn verify_rename_alpha_equivalence(
    document: &DocumentSnapshot,
    symbol: SymbolId,
    old_name: &str,
    new_name: &str,
    locations: &[Location],
    edits: &[DocumentEdit],
    shorthand_refs: &[(TextRange, SymbolId)],
    shorthand_ranges: &HashSet<TextRange>,
) -> Result<(), ServiceError> {
    if old_name == new_name || edits.is_empty() {
        return Ok(());
    }
    let source_text = document.source().source_text();
    let raw = source_text.as_str();
    let mut sorted_edits = edits.to_vec();
    sorted_edits.sort_by_key(|edit| (edit.range.start(), edit.range.end()));

    let mut rewritten = raw.to_owned();
    for edit in sorted_edits.iter().rev() {
        let byte_start = source_text.utf16_to_byte(edit.range.start())?;
        let byte_end = source_text.utf16_to_byte(edit.range.end())?;
        rewritten.replace_range(byte_start..byte_end, &edit.replacement);
    }

    let updated_source = Arc::new(
        SourceText::new(rewritten)?.with_declaration_file(source_text.is_declaration_file()),
    );
    let scanned = scanner::scan(
        document.source().source_id(),
        document.source().script_kind(),
        updated_source,
    );
    let parsed = crate::parser::parse(scanned);
    let checked = crate::checker::check_source(parsed.product());
    let new_model = checked.product();
    let orig_model = document.semantic();

    let orig_dups = document
        .diagnostics()
        .iter()
        .filter(|d| d.code() == crate::checker::DUPLICATE_DECLARATION)
        .count();
    let new_dups = checked
        .diagnostics()
        .iter()
        .filter(|d| d.code() == crate::checker::DUPLICATE_DECLARATION)
        .count();
    if new_dups > orig_dups {
        return Err(ServiceError::InvalidRename(format!(
            "rename would conflict with existing symbol `{new_name}`"
        )));
    }

    let target_symbol = orig_model.symbol(symbol);
    let decl_start = shift_utf16_pos(target_symbol.range().start(), &sorted_edits);
    let new_utf16_len = new_name.encode_utf16().count();
    let old_utf16_len = old_name.encode_utf16().count();
    let shifted_target_decl =
        TextRange::new(decl_start, Utf16Pos::new(decl_start.get() + new_utf16_len))?;

    let new_target = new_model
        .symbols()
        .iter()
        .enumerate()
        .find(|(_, candidate)| {
            candidate.range() == shifted_target_decl && candidate.kind() == target_symbol.kind()
        })
        .or_else(|| {
            new_model
                .symbols()
                .iter()
                .enumerate()
                .find(|(_, candidate)| {
                    candidate.range() == shifted_target_decl && candidate.name() == new_name
                })
        })
        .map(|(idx, _)| SymbolId::new(u32::try_from(idx).expect("symbol table exceeds u32")))
        .ok_or_else(|| {
            ServiceError::InvalidRename(format!(
                "rename of `{old_name}` to `{new_name}` invalidated target declaration"
            ))
        })?;

    let new_shorthand_refs = collect_shorthand_value_references(parsed.product(), new_model);
    let new_all_refs: Vec<(TextRange, SymbolId)> = new_model
        .symbol_references()
        .iter()
        .copied()
        .chain(new_shorthand_refs)
        .collect();

    for location in locations.iter().filter(|loc| !loc.is_declaration) {
        let edit_start = shift_utf16_pos(location.range.start(), &sorted_edits);
        let value_start = if shorthand_ranges.contains(&location.range) {
            Utf16Pos::new(edit_start.get() + old_utf16_len + 2)
        } else {
            edit_start
        };
        let expected_range = TextRange::new(
            value_start,
            Utf16Pos::new(value_start.get() + new_utf16_len),
        )?;
        if !new_all_refs
            .iter()
            .any(|&(r, s)| r == expected_range && s == new_target)
        {
            return Err(ServiceError::InvalidRename(format!(
                "rename of `{old_name}` to `{new_name}` captured by nested `{new_name}`"
            )));
        }
    }

    for &(orig_range, orig_sym) in orig_model
        .symbol_references()
        .iter()
        .chain(shorthand_refs.iter())
    {
        if orig_sym == symbol || orig_model.symbol(orig_sym).name() != new_name {
            continue;
        }
        let Some(shifted_ref) = shift_untouched_range(orig_range, &sorted_edits) else {
            continue;
        };
        if new_all_refs
            .iter()
            .any(|&(r, s)| r == shifted_ref && s == new_target)
        {
            return Err(ServiceError::InvalidRename(format!(
                "rename of `{old_name}` to `{new_name}` would capture outer `{new_name}`"
            )));
        }
        if let Some(shifted_orig_decl) =
            shift_untouched_range(orig_model.symbol(orig_sym).range(), &sorted_edits)
            && !new_all_refs
                .iter()
                .any(|&(r, s)| r == shifted_ref && new_model.symbol(s).range() == shifted_orig_decl)
        {
            return Err(ServiceError::InvalidRename(format!(
                "rename of `{old_name}` to `{new_name}` would capture outer `{new_name}`"
            )));
        }
    }

    Ok(())
}

fn reference_locations(document: &DocumentSnapshot, symbol: SymbolId) -> Vec<Location> {
    let shorthand_refs = collect_shorthand_value_references(document.source(), document.semantic());
    reference_locations_with_shorthand(document, symbol, &shorthand_refs)
}

fn reference_locations_with_shorthand(
    document: &DocumentSnapshot,
    symbol: SymbolId,
    shorthand_refs: &[(TextRange, SymbolId)],
) -> Vec<Location> {
    let model = document.semantic();
    let mut ranges = Vec::with_capacity(model.symbol_references().len() + shorthand_refs.len() + 1);
    ranges.push((model.symbol(symbol).range(), true));
    ranges.extend(
        model
            .symbol_references()
            .iter()
            .chain(shorthand_refs.iter())
            .filter_map(|(range, target)| (*target == symbol).then_some((*range, false))),
    );
    ranges.sort_by_key(|(range, _)| (range.start(), range.end()));
    ranges.dedup();
    ranges
        .into_iter()
        .map(|(range, is_declaration)| Location {
            path: document.path().to_path_buf(),
            range,
            is_declaration,
        })
        .collect()
}

fn property_quick_info(document: &DocumentSnapshot, token: &Token) -> Option<QuickInfo> {
    let tokens = document.source().tokens();
    let index = tokens
        .iter()
        .position(|candidate| candidate.range() == token.range())?;
    let previous = index.checked_sub(1).and_then(|index| tokens.get(index))?;
    if !matches!(previous.kind(), TokenKind::Dot | TokenKind::QuestionDot) {
        return None;
    }

    let model = document.semantic();
    let (_, type_id) = model
        .typed_expressions()
        .iter()
        .filter(|(range, _)| {
            range.start() < token.range().start() && range.end() == token.range().end()
        })
        .min_by_key(|(range, _)| range.len())?;
    if matches!(model.types().get(*type_id), crate::checker::Type::Error) {
        return None;
    }
    Some(QuickInfo {
        name: identifier_text(document, token)?,
        kind: QuickInfoKind::Property,
        type_display: render_type(model, *type_id),
        range: token.range(),
    })
}

/// Finds the property anchor at `position`. The anchor's bare range either
/// equals the token range (identifier keys) or sits strictly inside it
/// (string-literal keys whose interior is the bare span).
fn property_anchor_at(document: &DocumentSnapshot, position: Utf16Pos) -> Option<PropertyId> {
    let token = token_at(document, position)?;
    let model = document.semantic();
    let token_range = token.range();
    model
        .property_anchors()
        .iter()
        .find(|anchor| {
            anchor.range == token_range
                || (token_range.start() < anchor.range.start()
                    && anchor.range.end() < token_range.end())
        })
        .map(|anchor| anchor.property_id)
}

/// Resolves the property identity anchored at `position` to its declaration
/// location. Returns `None` when no anchor sits at the position or the
/// identity has no recorded declaration anchor.
fn property_definition_location(
    document: &DocumentSnapshot,
    position: Utf16Pos,
) -> Option<Location> {
    let property_id = property_anchor_at(document, position)?;
    let model = document.semantic();
    let anchor = model
        .property_anchors()
        .iter()
        .filter(|anchor| anchor.property_id == property_id)
        .find(|anchor| anchor.declaration)?;
    Some(Location {
        path: document.path().to_path_buf(),
        range: anchor.range,
        is_declaration: true,
    })
}

/// Collects every anchored occurrence of a property identity, ordered like
/// symbol reference locations, with declaration flags preserved for
/// `includeDeclaration` filtering.
fn property_reference_locations(
    document: &DocumentSnapshot,
    property_id: PropertyId,
) -> Vec<Location> {
    let model = document.semantic();
    let mut ranges = model
        .property_anchors()
        .iter()
        .filter(|anchor| anchor.property_id == property_id)
        .map(|anchor| (anchor.range, anchor.declaration))
        .collect::<Vec<_>>();
    ranges.sort_by_key(|(range, _)| (range.start(), range.end()));
    ranges.dedup();
    ranges
        .into_iter()
        .map(|(range, is_declaration)| Location {
            path: document.path().to_path_buf(),
            range,
            is_declaration,
        })
        .collect()
}

/// Builds the rename edit set for a property identity. Owner-local collision
/// checks, completeness guards, and shorthand expansion all resolve here.
fn rename_property(
    document: &DocumentSnapshot,
    property_id: PropertyId,
    new_name: &str,
) -> Result<RenameResult, ServiceError> {
    let model = document.semantic();
    let site = model
        .property_site(property_id)
        .ok_or(ServiceError::RenameUnavailable)?;
    let old_name = site.name.to_string();
    if new_name == old_name {
        return Ok(RenameResult {
            symbol: old_name,
            edit: RenameEdit { edits: Vec::new() },
        });
    }
    if model
        .property_sites()
        .iter()
        .any(|other| other.owner == site.owner && other.name.as_ref() == new_name)
    {
        return Err(ServiceError::InvalidRename(format!(
            "rename would conflict with existing property `{new_name}`"
        )));
    }
    let anchors: Vec<&PropertyAnchor> = model
        .property_anchors()
        .iter()
        .filter(|anchor| anchor.property_id == property_id)
        .collect();
    if !anchors.iter().any(|anchor| anchor.declaration) {
        return Err(ServiceError::RenameUnavailable);
    }
    if new_name == "constructor"
        && anchors
            .iter()
            .any(|anchor| matches!(anchor.kind, PropertyAnchorKind::ClassMember { .. }))
    {
        return Err(ServiceError::InvalidRename(
            "rename to `constructor` is not supported for class members".to_owned(),
        ));
    }
    let quote_declaration_name = !is_binding_identifier(new_name);
    let edits = anchors
        .iter()
        .map(|anchor| {
            let (range, replacement) = match anchor.kind {
                PropertyAnchorKind::ClassMember { name_range }
                | PropertyAnchorKind::TypeMember { name_range }
                    if quote_declaration_name =>
                {
                    (name_range, format!("\"{new_name}\""))
                }
                PropertyAnchorKind::Plain
                | PropertyAnchorKind::ClassMember { .. }
                | PropertyAnchorKind::TypeMember { .. } => (anchor.range, new_name.to_owned()),
                PropertyAnchorKind::Shorthand => (anchor.range, format!("{new_name}: {old_name}")),
            };
            DocumentEdit {
                path: document.path().to_path_buf(),
                range,
                replacement,
            }
        })
        .collect();
    Ok(RenameResult {
        symbol: old_name,
        edit: RenameEdit { edits },
    })
}

fn token_at(document: &DocumentSnapshot, position: Utf16Pos) -> Option<&Token> {
    let tokens = document.source().tokens();
    tokens
        .iter()
        .find(|token| {
            !token.is_missing()
                && token.range().start() < position
                && position < token.range().end()
        })
        .or_else(|| {
            tokens.iter().find(|token| {
                !token.is_missing()
                    && token.range().start() == position
                    && identifier_text(document, token).is_some()
            })
        })
        .or_else(|| {
            tokens.iter().find(|token| {
                !token.is_missing()
                    && token.range().end() == position
                    && identifier_text(document, token).is_some()
            })
        })
        .or_else(|| {
            tokens.iter().find(|token| {
                !token.is_missing()
                    && token.range().start() <= position
                    && position <= token.range().end()
            })
        })
}

fn identifier_text<'a>(document: &'a DocumentSnapshot, token: &'a Token) -> Option<String> {
    let text = document.source().identifier_text(token)?.into_owned();
    is_identifier(&text).then_some(text)
}

fn is_identifier(text: &str) -> bool {
    let mut characters = text.chars();
    let Some(first) = characters.next() else {
        return false;
    };
    scanner::is_id_start(first) && characters.all(scanner::is_id_continue)
}

fn rename_identifier(text: &str) -> Option<Cow<'_, str>> {
    if text.len() > MAX_SOURCE_BYTES {
        return None;
    }
    let name = crate::syntax::cook_identifier_text(text)?;
    is_identifier(&name).then_some(name)
}

fn is_binding_identifier(text: &str) -> bool {
    let Ok(source) = SourceText::new(text) else {
        return false;
    };
    let scanned = scanner::scan(
        SourceId::new(u32::MAX),
        ScriptKind::TypeScript,
        Arc::new(source),
    );
    scanned.diagnostics().is_empty()
        && matches!(scanned.product().tokens(), [token] if token.kind() == TokenKind::Identifier)
}

const fn symbol_index(symbol: SymbolId) -> usize {
    symbol.get() as usize
}

#[cfg(test)]
mod tests;
