use std::cmp::Reverse;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::ops::ControlFlow;
use std::sync::Arc;

use serde_json::to_vec;

use bamts_compiler::checker::{SymbolId, Type, render_type};
use bamts_compiler::pipeline::{FrontendMode, FrontendOutput, compile_program_frontend};
use bamts_compiler::program::ProgramLoader;
use bamts_compiler::project::{canonical::slash_text, effective::EffectiveProject};
use bamts_compiler::public_ast::{
    NodeRef,
    is::is_keyword_token,
    utils::contains_range,
    visitor::{Visitor, visit_source_file},
};
use bamts_compiler::service::filesystem::OsFileSystem;
use bamts_compiler::source::TextRange;
use bamts_compiler::syntax::{
    AssignmentTarget, BindingPattern, ClassMember, EntityName, Expression, Literal, MemberProperty,
    NodeId, PropertyName, SourceFile, Statement, Stmt, TokenKind, TypeNode,
};

use super::mismatch;
use crate::{Result, oracles::tsc::ObservableKind, schema::sha256_hex};

pub(super) fn measure(
    project: &EffectiveProject,
    fs: &OsFileSystem,
    facet: ObservableKind,
) -> Result<BTreeMap<String, String>> {
    if !matches!(facet, ObservableKind::Types | ObservableKind::Symbols) {
        return Err(mismatch(format!("not a semantic facet: {facet:?}")));
    }
    let program =
        ProgramLoader::with_file_system(project.root(), project.options(), Arc::new(fs.clone()))
            .and_then(|loader| {
                loader
                    .tolerating_unresolved_imports()
                    .load_roots(project.source_files())
            })
            .map_err(|error| mismatch(format!("cannot load semantic program: {error}")))?;
    if program
        .roots()
        .iter()
        .map(|&id| program.module(id).map(|module| module.path()))
        .ne(project
            .source_files()
            .iter()
            .map(|path| Some(path.as_path())))
    {
        return Err(mismatch("semantic program substituted configured roots"));
    }
    let checked = compile_program_frontend(&program, FrontendMode::Check);
    let mut artifacts = BTreeMap::new();
    for module in program.modules() {
        let relative = module
            .path()
            .strip_prefix(program.root().path())
            .map_err(|_| {
                mismatch(format!(
                    "foreign semantic source: {}",
                    module.path().display()
                ))
            })?;
        if relative.to_str().is_none() {
            return Err(mismatch("semantic source path is not UTF-8"));
        }
        let path = slash_text(relative);
        let output = checked
            .module(module.source_id())
            .ok_or_else(|| mismatch(format!("{path}: missing checked module")))?;
        let digest = file_digest(&path, output, facet)?;
        if artifacts.insert(path, digest).is_some() {
            return Err(mismatch("duplicate semantic source path"));
        }
    }
    if artifacts.is_empty() {
        return Err(mismatch("semantic program has no sources"));
    }
    Ok(artifacts)
}

#[derive(Default)]
struct Sites {
    types: bool,
    required: HashSet<TextRange>,
    declaration_names: HashMap<NodeId, TextRange>,
    reference_names: HashMap<TextRange, Option<TextRange>>,
    type_nodes: Vec<(TextRange, NodeId)>,
}

impl Sites {
    fn statement(&mut self, statement: &Stmt) {
        let range = match statement.data() {
            Statement::ImportEquals(import) => {
                self.declaration_names
                    .insert(statement.id(), import.local.range());
                import.local.range()
            }
            Statement::Interface(interface) => interface.name.range(),
            Statement::TypeAlias(alias) => alias.name.range(),
            Statement::Enum(declaration) => declaration.name.range(),
            Statement::Namespace(namespace) => namespace.name.range(),
            Statement::Function(declaration) => {
                let Some(name) = &declaration.function.name else {
                    return;
                };
                name.range()
            }
            Statement::Class(class) => {
                let Some(name) = &class.name else {
                    return;
                };
                name.range()
            }
            _ => return,
        };
        self.required.insert(range);
    }

    fn type_site(&mut self, node: NodeRef<'_>) {
        match node {
            NodeRef::Expression(_) | NodeRef::Identifier(_) => {}
            NodeRef::TypeNode(ty) => match ty.data() {
                TypeNode::Reference(reference) => {
                    let mut name = &reference.name;
                    while let EntityName::Qualified { left, right } = name {
                        self.required.insert(right.range());
                        name = left;
                    }
                    if let EntityName::Identifier(identifier) = name {
                        self.required.insert(identifier.range());
                        return;
                    }
                }
                TypeNode::Literal(_) => self.type_nodes.push((ty.range(), ty.id())),
                _ => return,
            },
            _ => return,
        }
        self.required.insert(node.range());
    }

    fn reference_site(&mut self, node: NodeRef<'_>) {
        match node {
            NodeRef::Expression(expression) => match expression.data() {
                Expression::This => {
                    self.reference_names.insert(expression.range(), None);
                }
                Expression::Member(member) => self.member(expression.range(), &member.property),
                _ => {}
            },
            NodeRef::AssignmentTarget(target) => {
                if let AssignmentTarget::Member(member) = target.data() {
                    self.member(target.range(), &member.property);
                }
            }
            _ => {}
        }
    }

    fn member(&mut self, path: TextRange, property: &MemberProperty) {
        match property {
            MemberProperty::Named(name) => {
                self.reference_names.insert(path, Some(name.range()));
            }
            MemberProperty::Private(name) => {
                self.reference_names.insert(path, Some(name.range()));
            }
            MemberProperty::Computed(key) => {
                if matches!(
                    key.data(),
                    Expression::Literal(Literal::Number(_) | Literal::String(_))
                ) {
                    self.reference_names.insert(key.range(), None);
                }
            }
        }
    }
}

impl<'ast> Visitor<'ast> for Sites {
    type Break = TextRange;

    fn visit(&mut self, node: NodeRef<'ast>) -> ControlFlow<TextRange> {
        match node {
            NodeRef::Statement(statement) => self.statement(statement),
            NodeRef::EnumMember(member) => {
                let range = match &member.data().name {
                    PropertyName::Identifier(name) => name.range(),
                    PropertyName::Private(name) => name.range(),
                    PropertyName::String(name) => name.range(),
                    PropertyName::Number(name) => name.range(),
                    PropertyName::Computed(_) | PropertyName::Missing(_) => {
                        return ControlFlow::Break(member.range());
                    }
                };
                self.declaration_names.insert(member.id(), range);
                self.required.insert(range);
            }
            NodeRef::BindingPattern(pattern) => match pattern.data() {
                BindingPattern::Identifier(name) => {
                    self.required.insert(name.range());
                }
                BindingPattern::Object(_) | BindingPattern::Array(_) if self.types => {
                    self.required.insert(pattern.range());
                }
                _ => {}
            },
            NodeRef::TypeParameter(parameter) => {
                self.required.insert(parameter.data().name.range());
            }
            NodeRef::ClassMember(member) => {
                let name = match member.data() {
                    ClassMember::Method(method) => Some(&method.name),
                    ClassMember::Property(property) => Some(&property.name),
                    ClassMember::AutoAccessor(accessor) => Some(&accessor.name),
                    _ => None,
                };
                if let Some(PropertyName::Private(name)) = name {
                    self.declaration_names.insert(member.id(), name.range());
                    self.required.insert(name.range());
                }
            }
            _ if self.types => self.type_site(node),
            _ => self.reference_site(node),
        }
        ControlFlow::Continue(())
    }
}

fn name_token(source: &SourceFile, range: TextRange) -> Option<TokenKind> {
    let tokens = source.tokens();
    let index = tokens.partition_point(|token| token.range().start() < range.start());
    let token = tokens.get(index)?;
    (token.range() == range && !token.is_missing() && !range.is_empty()).then_some(token.kind())
}

fn identifier(kind: Option<TokenKind>) -> bool {
    kind.is_some_and(|kind| {
        is_keyword_token(kind)
            || matches!(
                kind,
                TokenKind::Identifier
                    | TokenKind::PrivateIdentifier
                    | TokenKind::EscapedReservedWord
                    | TokenKind::EscapedContextualKeyword
            )
    })
}

fn declarations(
    path: &str,
    output: &FrontendOutput,
    sites: &mut Sites,
) -> Result<Vec<(TextRange, SymbolId)>> {
    let model = output.semantic_model();
    let mut names = Vec::new();
    let mut covered = HashSet::new();
    for occurrence in model.declaration_occurrences() {
        if !contains_range(occurrence.declaration_range, occurrence.name_range)
            || model
                .symbols()
                .get(occurrence.symbol.get() as usize)
                .is_none()
        {
            return Err(mismatch(format!(
                "{path}: invalid declaration occurrence {occurrence:?}"
            )));
        }
        names.push((occurrence.name_range, occurrence.symbol));
        covered.insert((occurrence.symbol, occurrence.declaration));
    }
    for (index, symbol) in model.symbols().iter().enumerate() {
        if symbol.declaration() == NodeId::default() {
            continue;
        }
        let id = SymbolId::new(
            u32::try_from(index).map_err(|_| mismatch("semantic symbol index overflow"))?,
        );
        if covered.contains(&(id, symbol.declaration())) {
            continue;
        }
        let range = sites
            .declaration_names
            .get(&symbol.declaration())
            .copied()
            .or_else(|| (!symbol.range().is_empty()).then_some(symbol.range()))
            .ok_or_else(|| {
                mismatch(format!(
                    "{path}: missing local declaration anchor for {} at {:?}",
                    symbol.name(),
                    symbol.range()
                ))
            })?;
        names.push((range, id));
    }
    for &(range, id) in &names {
        let token = name_token(output.source_file(), range);
        if !identifier(token)
            && !matches!(
                token,
                Some(TokenKind::StringLiteral | TokenKind::NumericLiteral)
            )
        {
            return Err(mismatch(format!(
                "{path}: unsupported declaration of {} at {range:?}",
                model.symbol(id).name()
            )));
        }
        sites.required.remove(&range);
    }
    Ok(names)
}

#[derive(Default)]
struct Records {
    rows: Vec<(usize, Reverse<usize>, Vec<u8>)>,
}

impl Records {
    fn push(
        &mut self,
        range: TextRange,
        encode: impl FnOnce(usize, usize) -> serde_json::Result<Vec<u8>>,
    ) -> Result<()> {
        let (start, end) = (range.start().get(), range.end().get());
        let row = encode(start, end)
            .map_err(|error| mismatch(format!("cannot encode semantic record: {error}")))?;
        self.rows.push((start, Reverse(end), row));
        Ok(())
    }

    fn digest(mut self) -> String {
        self.rows.sort_unstable();
        self.rows.dedup();
        let mut json = Vec::with_capacity(
            2 + self
                .rows
                .iter()
                .map(|(_, _, row)| row.len() + 1)
                .sum::<usize>(),
        );
        json.push(b'[');
        let mut separator: &[u8] = b"";
        for (_, _, row) in self.rows {
            json.extend_from_slice(separator);
            json.extend_from_slice(&row);
            separator = b",";
        }
        json.push(b']');
        sha256_hex(&json)
    }
}

fn type_records(
    path: &str,
    output: &FrontendOutput,
    sites: &mut Sites,
    declarations: &[(TextRange, SymbolId)],
) -> Result<Records> {
    let model = output.semantic_model();
    let source = output.source_file().source_text();
    let mut records = Records::default();
    sites
        .required
        .extend(model.symbol_references().iter().map(|&(range, _)| range));
    let mut emit = |range: TextRange, ty| -> Result<()> {
        if range.is_empty()
            || source.range(range.start(), range.end()).is_err()
            || matches!(model.types().get(ty), Type::Error)
        {
            return Err(mismatch(format!(
                "{path}: no representable type at {range:?}"
            )));
        }
        sites.required.remove(&range);
        records.push(range, |start, end| {
            to_vec(&(start, end, render_type(model, ty)))
        })
    };
    for &(range, id) in declarations {
        emit(range, model.symbol_type(id))?;
    }
    for &(range, ty) in model.typed_expressions() {
        emit(range, ty)?;
    }
    for &(range, node) in &sites.type_nodes {
        let ty = model
            .resolved_type(node)
            .ok_or_else(|| mismatch(format!("{path}: missing type at {range:?}")))?;
        emit(range, ty)?;
    }
    Ok(records)
}

fn symbol_records(
    path: &str,
    output: &FrontendOutput,
    sites: &Sites,
    declarations: &[(TextRange, SymbolId)],
) -> Result<Records> {
    let mut anchors = HashMap::<SymbolId, Vec<_>>::new();
    for &(range, id) in declarations {
        anchors
            .entry(id)
            .or_default()
            .push((path, range.start().get(), range.end().get()));
    }
    for locations in anchors.values_mut() {
        locations.sort_unstable();
        locations.dedup();
    }
    let model = output.semantic_model();
    let mut records = Records::default();
    let mut emit = |range: TextRange, id: SymbolId| -> Result<()> {
        let locations = anchors.get(&id).ok_or_else(|| {
            mismatch(format!(
                "{path}: no concrete local declaration span for {id:?} at {range:?}; foreign or synthetic symbol is unsupported"
            ))
        })?;
        records.push(range, |start, end| {
            to_vec(&(start, end, model.symbol(id).name(), locations))
        })
    };
    for &(range, id) in declarations {
        emit(range, id)?;
    }
    for &(range, id) in model.symbol_references() {
        let Some(name) = sites
            .reference_names
            .get(&range)
            .copied()
            .unwrap_or(Some(range))
        else {
            continue;
        };
        if !identifier(name_token(output.source_file(), name)) {
            return Err(mismatch(format!(
                "{path}: unsupported reference at {range:?}"
            )));
        }
        emit(name, id)?;
    }
    Ok(records)
}

fn file_digest(path: &str, output: &FrontendOutput, facet: ObservableKind) -> Result<String> {
    let mut sites = Sites {
        types: facet == ObservableKind::Types,
        ..Sites::default()
    };
    if let ControlFlow::Break(range) = visit_source_file(output.source_file(), &mut sites) {
        return Err(mismatch(format!(
            "{path}: unsupported declaration at {range:?}"
        )));
    }
    let names = declarations(path, output, &mut sites)?;
    let records = if sites.types {
        type_records(path, output, &mut sites, &names)?
    } else {
        symbol_records(path, output, &sites, &names)?
    };
    if let Some(range) = sites
        .required
        .iter()
        .min_by_key(|range| (range.start(), Reverse(range.end())))
    {
        return Err(mismatch(format!(
            "{path}: incomplete semantic measurement at {range:?}"
        )));
    }
    Ok(records.digest())
}
