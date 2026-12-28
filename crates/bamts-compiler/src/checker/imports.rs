use super::*;
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(super) struct LinkedEnum {
    pub(super) source: SourceId,
    pub(super) symbol: SymbolId,
}

#[derive(Clone, Debug)]
pub(super) enum ImportTarget {
    Named {
        source: SourceId,
        name: EcmaString,
        specifier: Option<NodeId>,
    },
    Namespace {
        source: SourceId,
    },
}

#[derive(Clone, Debug)]
pub(super) enum ExportTarget {
    Local(SymbolId),
    Forward { source: SourceId, name: EcmaString },
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(super) struct LinkedExport {
    pub(super) source: SourceId,
    pub(super) symbol: SymbolId,
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(super) enum ExportCandidate {
    Const(LinkedEnum),
    Value(LinkedExport),
    Namespace(SourceId),
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(super) enum ExportResolution {
    Const(LinkedEnum),
    /// An ordinary enum remains a runtime import and is not a const-enum failure.
    NotConst,
    Namespace(SourceId),
    Unresolved,
    Cycle,
    Ambiguous,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum ImportedMemberBaseResolution {
    Export(ExportResolution),
    Scalar,
}

#[derive(Default)]
pub(super) struct ExportStars {
    pub(super) namespace_exports: HashMap<(SourceId, EcmaString), SourceId>,
    pub(super) targets: HashMap<SourceId, Vec<SourceId>>,
}

#[derive(Default)]
pub(super) struct ExportResolutionSet {
    pub(super) candidates: HashSet<ExportCandidate>,
    pub(super) has_cycle: bool,
}

impl ExportResolutionSet {
    pub(super) fn candidate(candidate: ExportCandidate) -> Self {
        let mut candidates = HashSet::new();
        let inserted = candidates.insert(candidate);
        debug_assert!(inserted);
        Self {
            candidates,
            has_cycle: false,
        }
    }

    pub(super) fn cycle() -> Self {
        Self {
            candidates: HashSet::new(),
            has_cycle: true,
        }
    }

    pub(super) fn extend(&mut self, other: Self) {
        self.candidates.extend(other.candidates);
        self.has_cycle |= other.has_cycle;
    }

    pub(super) fn into_resolution(self) -> ExportResolution {
        match self.candidates.len() {
            0 if self.has_cycle => ExportResolution::Cycle,
            0 => ExportResolution::Unresolved,
            1 => match self
                .candidates
                .iter()
                .next()
                .expect("one export candidate exists")
            {
                ExportCandidate::Const(linked) => ExportResolution::Const(*linked),
                ExportCandidate::Value(_) => ExportResolution::NotConst,
                ExportCandidate::Namespace(source) => ExportResolution::Namespace(*source),
            },
            _ => ExportResolution::Ambiguous,
        }
    }
}

#[cfg(test)]
std::thread_local! {
    static IMPORT_PROBE_ARMED: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    static IMPORT_INDEX_BUILDS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    static IMPORT_MEMBER_COMPUTES: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

#[cfg(test)]
pub(super) struct ImportProbe {
    pub(super) _private: (),
}

#[cfg(test)]
impl ImportProbe {
    pub(super) fn arm() -> Self {
        IMPORT_PROBE_ARMED.with(|armed| armed.set(true));
        IMPORT_INDEX_BUILDS.with(|count| count.set(0));
        IMPORT_MEMBER_COMPUTES.with(|count| count.set(0));
        ImportProbe { _private: () }
    }
    pub(super) fn index_builds(&self) -> usize {
        IMPORT_INDEX_BUILDS.with(|count| count.get())
    }
    pub(super) fn member_computes(&self) -> usize {
        IMPORT_MEMBER_COMPUTES.with(|count| count.get())
    }
}

#[cfg(test)]
impl Drop for ImportProbe {
    fn drop(&mut self) {
        IMPORT_PROBE_ARMED.with(|armed| armed.set(false));
    }
}

pub(super) fn build_export_name_index(
    exports: &HashMap<(SourceId, EcmaString), ExportTarget>,
) -> HashMap<SourceId, Vec<EcmaString>> {
    #[cfg(test)]
    if IMPORT_PROBE_ARMED.with(|armed| armed.get()) {
        IMPORT_INDEX_BUILDS.with(|count| count.set(count.get() + 1));
    }
    let mut direct_index: HashMap<SourceId, Vec<EcmaString>> = HashMap::new();
    for (source, name) in exports.keys() {
        direct_index.entry(*source).or_default().push(name.clone());
    }
    direct_index
}

pub(super) fn namespace_export_names(
    target: SourceId,
    direct_index: &HashMap<SourceId, Vec<EcmaString>>,
    export_stars: &ExportStars,
) -> Vec<EcmaString> {
    let default_name = EcmaString::encode("default");
    let mut seen_sources = HashSet::new();
    let mut seen_names = HashSet::new();
    let mut names = Vec::new();
    let mut stack = vec![target];
    while let Some(source) = stack.pop() {
        if !seen_sources.insert(source) {
            continue;
        }
        let is_target = source == target;
        if let Some(direct) = direct_index.get(&source) {
            for name in direct {
                if !is_target && *name == default_name {
                    continue;
                }
                if seen_names.insert(name.clone()) {
                    names.push(name.clone());
                }
            }
        }
        if let Some(targets) = export_stars.targets.get(&source) {
            for next in targets {
                if !seen_sources.contains(next) {
                    stack.push(*next);
                }
            }
        }
    }
    names.sort();
    names
}

pub(super) fn namespace_member_types(
    target: SourceId,
    files: &BTreeMap<SourceId, SemanticModel>,
    imports: &HashMap<(SourceId, SymbolId), ImportTarget>,
    exports: &HashMap<(SourceId, EcmaString), ExportTarget>,
    export_stars: &ExportStars,
    direct_index: &HashMap<SourceId, Vec<EcmaString>>,
    cache: &mut HashMap<SourceId, Vec<(EcmaString, TypeId)>>,
) -> Vec<(EcmaString, TypeId)> {
    if let Some(cached) = cache.get(&target) {
        return cached.clone();
    }
    #[cfg(test)]
    if IMPORT_PROBE_ARMED.with(|armed| armed.get()) {
        IMPORT_MEMBER_COMPUTES.with(|count| count.set(count.get() + 1));
    }
    let names = namespace_export_names(target, direct_index, export_stars);
    let mut members = Vec::with_capacity(names.len());
    for name in names {
        let mut visited = HashSet::new();
        let resolution = resolve_export_candidates(
            target,
            &name,
            imports,
            exports,
            export_stars,
            files,
            &mut visited,
        );
        let mut values = HashSet::new();
        for candidate in &resolution.candidates {
            if let ExportCandidate::Value(linked) = candidate {
                values.insert(*linked);
            }
        }
        if values.len() != 1 {
            continue;
        }
        let linked = values.into_iter().next().expect("one value candidate");
        let Some(source_model) = files.get(&linked.source) else {
            continue;
        };
        let value = source_model.value_side_type(linked.symbol);
        if matches!(source_model.types().get(value), Type::Error) {
            continue;
        }
        members.push((name, value));
    }
    cache.insert(target, members.clone());
    members
}

pub(super) struct CrossFileImportTables<'a> {
    pub(super) imports: &'a HashMap<(SourceId, SymbolId), ImportTarget>,
    pub(super) exports: &'a HashMap<(SourceId, EcmaString), ExportTarget>,
    pub(super) export_stars: &'a ExportStars,
    pub(super) files: &'a BTreeMap<SourceId, SemanticModel>,
    pub(super) direct_index: &'a HashMap<SourceId, Vec<EcmaString>>,
}

/// Builds the [`ImportedSymbolType`] facts for one source file by translating
/// each import binding into the structural type of its resolved source export.
/// Named, default, and namespace imports all follow existing symbol identities;
/// cross-table types are copied through [`TypeTable::import_type`] at bind time.
/// Missing exports are skipped so the binder retains its current diagnostics.
pub(super) fn collect_imported_types_for_source<'a>(
    source_id: SourceId,
    source: &SourceFile,
    tables: &CrossFileImportTables<'a>,
    member_cache: &mut HashMap<SourceId, Vec<(EcmaString, TypeId)>>,
) -> Vec<ImportedSymbolType<'a>> {
    let files = tables.files;
    let Some(model) = files.get(&source_id) else {
        return Vec::new();
    };
    let mut imported_types = Vec::new();
    for statement in source.statements() {
        if let Statement::ImportEquals(import) = statement.data() {
            if import.is_type_only
                || !matches!(&import.reference, ExternalModuleReference::Require(_))
            {
                continue;
            }
            let Some(symbol) = lookup_identifier(model, source, &import.local) else {
                continue;
            };
            let Some(ImportTarget::Namespace {
                source: target_source,
            }) = tables.imports.get(&(source_id, symbol))
            else {
                continue;
            };
            let target_source = *target_source;
            let members = namespace_member_types(
                target_source,
                tables.files,
                tables.imports,
                tables.exports,
                tables.export_stars,
                tables.direct_index,
                member_cache,
            );
            if members.is_empty() {
                continue;
            }
            let Some(target_model) = files.get(&target_source) else {
                continue;
            };
            imported_types.push(ImportedSymbolType {
                symbol,
                source_model: target_model,
                value_type_id: target_model.types().object(),
                type_parameters: &[],
                type_plane_id: None,
                const_key_type_id: None,
                namespace_members: members,
            });
            continue;
        }
        let Statement::Import(import) = statement.data() else {
            continue;
        };
        let Some(clause) = &import.clause else {
            continue;
        };
        if let Some(default) = &clause.default {
            let Some(symbol) = lookup_identifier(model, source, default) else {
                continue;
            };
            if let Some(imported) =
                build_imported_symbol_type(source_id, symbol, tables, member_cache)
            {
                imported_types.push(imported);
            }
        }
        match &clause.binding {
            Some(ImportBinding::Namespace(local)) => {
                let Some(symbol) = lookup_identifier(model, source, local) else {
                    continue;
                };
                let Some(target) = tables.imports.get(&(source_id, symbol)) else {
                    continue;
                };
                let ImportTarget::Namespace {
                    source: target_source,
                } = *target
                else {
                    continue;
                };
                let Some(target_model) = files.get(&target_source) else {
                    continue;
                };
                let namespace_type = target_model.types().object();
                imported_types.push(ImportedSymbolType {
                    symbol,
                    source_model: target_model,
                    value_type_id: namespace_type,
                    type_parameters: &[],
                    type_plane_id: None,
                    const_key_type_id: None,
                    namespace_members: namespace_member_types(
                        target_source,
                        tables.files,
                        tables.imports,
                        tables.exports,
                        tables.export_stars,
                        tables.direct_index,
                        member_cache,
                    ),
                });
            }
            Some(ImportBinding::Named(specifiers)) => {
                for specifier in specifiers {
                    let specifier_data = specifier.data();
                    let Some(symbol) = lookup_identifier(model, source, &specifier_data.local)
                    else {
                        continue;
                    };
                    if let Some(imported) =
                        build_imported_symbol_type(source_id, symbol, tables, member_cache)
                    {
                        imported_types.push(imported);
                    }
                }
            }
            None => {}
        }
    }
    imported_types
}

/// Resolves one imported binding to its source export's structural type fact.
/// A named import of a namespace re-export (`export * as ns from './m'`)
/// answers the namespace's member list, so member access keeps each type.
pub(super) fn build_imported_symbol_type<'a>(
    source_id: SourceId,
    symbol: SymbolId,
    tables: &CrossFileImportTables<'a>,
    member_cache: &mut HashMap<SourceId, Vec<(EcmaString, TypeId)>>,
) -> Option<ImportedSymbolType<'a>> {
    let target = tables.imports.get(&(source_id, symbol))?;
    let (target_source, target_name) = match target {
        ImportTarget::Named { source, name, .. } => (*source, name.clone()),
        ImportTarget::Namespace { .. } => return None,
    };
    let mut visited = HashSet::new();
    let resolution = resolve_export_candidates(
        target_source,
        &target_name,
        tables.imports,
        tables.exports,
        tables.export_stars,
        tables.files,
        &mut visited,
    );
    if resolution.candidates.len() != 1 {
        return None;
    }
    match resolution
        .candidates
        .iter()
        .next()
        .expect("checked single candidate")
    {
        ExportCandidate::Value(linked) => {
            let linked = *linked;
            let source_model = tables.files.get(&linked.source)?;
            let symbol_kind = source_model.symbol(linked.symbol).kind();
            // Classes and enums answer their constructor on the value plane;
            // the helper owns that rule for every reader.
            let value_type_id = source_model.value_side_type(linked.symbol);
            let value_type = source_model.types().get(value_type_id);
            let has_variance_template = symbol_kind == SymbolKind::TypeAlias
                && !source_model
                    .generic_type_parameters(linked.symbol)
                    .is_empty()
                && source_model
                    .types()
                    .alias_variance_template_raw(linked.symbol)
                    .is_some_and(|tpl| !matches!(source_model.types().get(tpl), Type::Error));
            if matches!(value_type, Type::Error | Type::Any | Type::Unknown)
                && !has_variance_template
            {
                return None;
            }
            let type_plane_id = match (symbol_kind, value_type) {
                (SymbolKind::Class, Type::ConstructorType { structural, .. }) => {
                    let Type::ObjectType(object) = source_model.types().get(*structural) else {
                        return None;
                    };
                    let mut signatures = object.construct_signatures.iter();
                    signatures.next().and_then(|first| {
                        let return_type = first.signature.return_type();
                        matches!(
                            source_model.types().get(return_type),
                            Type::AppliedClass { symbol, .. } if *symbol == linked.symbol
                        )
                        .then_some(return_type)
                        .filter(|_| {
                            signatures.all(|entry| entry.signature.return_type() == return_type)
                        })
                    })
                }
                (SymbolKind::Interface | SymbolKind::TypeAlias, _) => Some(value_type_id),
                // Enums split planes like classes: the value plane is the
                // constructor, the type plane stays the scalar enum type.
                (SymbolKind::Enum, _) => Some(source_model.symbol_type(linked.symbol)),
                _ => None,
            };
            Some(ImportedSymbolType {
                symbol,
                source_model,
                value_type_id,
                type_parameters: source_model.generic_type_parameters(linked.symbol),
                type_plane_id,
                const_key_type_id: source_model.const_key_type(linked.symbol),
                namespace_members: Vec::new(),
            })
        }
        ExportCandidate::Namespace(namespace_source) => {
            let namespace_source = *namespace_source;
            let members = namespace_member_types(
                namespace_source,
                tables.files,
                tables.imports,
                tables.exports,
                tables.export_stars,
                tables.direct_index,
                member_cache,
            );
            if members.is_empty() {
                return None;
            }
            let namespace_model = tables.files.get(&namespace_source)?;
            Some(ImportedSymbolType {
                symbol,
                source_model: namespace_model,
                value_type_id: namespace_model.types().object(),
                type_parameters: &[],
                type_plane_id: None,
                const_key_type_id: None,
                namespace_members: members,
            })
        }
        ExportCandidate::Const(_) => None,
    }
}

pub(super) fn collect_imported_const_enum_facts(
    sources: &[Recovered<SourceFile>],
    edges: &[ResolvedModuleEdge],
    files: &mut BTreeMap<SourceId, SemanticModel>,
    diagnostics: &mut Vec<Diagnostic>,
) {
    let edge_targets: HashMap<_, _> = edges
        .iter()
        .map(|edge| ((edge.from, edge.specifier), edge.to))
        .collect();
    let imports = collect_import_targets(sources, files, &edge_targets);
    let exports = collect_export_targets(sources, files, &edge_targets);
    let export_stars = collect_export_stars(sources, &edge_targets);
    let mut sites: Vec<_> = files
        .iter()
        .flat_map(|(&source, model)| {
            model
                .enum_facts()
                .imported_member_uses()
                .map(move |(member, site)| (source, member, site.clone()))
        })
        .filter(|(source, _, site)| {
            !matches!(
                site.base(),
                enum_plan::ImportedEnumMemberBase::Import(symbol)
                    if matches!(imports.get(&(*source, symbol)), Some(ImportTarget::Namespace { .. }))
            )
        })
        .collect();
    sites.sort_by_key(|(source, member, _)| (source.get(), member.get()));
    let mut values: BTreeMap<_, _> = sites
        .iter()
        .map(|(source, member, _)| {
            (
                (*source, *member),
                enum_plan::ImportedConstEnumValue::Pending,
            )
        })
        .collect();
    loop {
        let mut changed = false;
        for (source, member, site) in &sites {
            let value = resolve_imported_const_enum_value(
                *source,
                site,
                &imports,
                &exports,
                &export_stars,
                files,
            );
            let slot = values
                .get_mut(&(*source, *member))
                .expect("every imported member site has a value slot");
            if matches!(slot, enum_plan::ImportedConstEnumValue::Pending)
                && !matches!(value, enum_plan::ImportedConstEnumValue::Pending)
            {
                *slot = value;
                changed = true;
            }
        }
        if !changed {
            for value in values.values_mut() {
                if matches!(value, enum_plan::ImportedConstEnumValue::Pending) {
                    *value = enum_plan::ImportedConstEnumValue::Cycle;
                }
            }
            rebuild_program_enum_facts(sources, files, &values, diagnostics);
            break;
        }
        rebuild_program_enum_facts(sources, files, &values, diagnostics);
    }
    for ((source, _), target) in &imports {
        let ImportTarget::Named {
            specifier: Some(specifier),
            ..
        } = target
        else {
            continue;
        };
        if matches!(
            resolve_import_target(
                *source,
                target,
                &imports,
                &exports,
                &export_stars,
                files,
                &mut HashSet::new(),
            ),
            ExportResolution::Const(_)
        ) {
            files
                .get_mut(source)
                .expect("every import source has a semantic model")
                .enum_facts
                .elide_import_specifier(*specifier);
        }
    }
    for (source, member, site) in sites {
        let value = values
            .remove(&(source, member))
            .expect("fixed point covers every imported member");
        let is_const_enum = matches!(
            &value,
            enum_plan::ImportedConstEnumValue::Constant(_)
                | enum_plan::ImportedConstEnumValue::Nonconstant
                | enum_plan::ImportedConstEnumValue::Cycle,
        );
        let model = files
            .get_mut(&source)
            .expect("candidate source has a semantic model");
        if is_const_enum && model.enum_facts.is_imported_member_target(member) {
            model.enum_facts.add_import_const_enum_member_target(member);
        }
        match value {
            enum_plan::ImportedConstEnumValue::Constant(value) => {
                model.enum_facts.add_import_const_use(member, value);
            }
            enum_plan::ImportedConstEnumValue::Nonconstant => {
                diagnostics.push(imported_enum_error(
                    source,
                    IMPORTED_CONST_ENUM_NONCONSTANT,
                    site.range(),
                    "Imported const-enum member is not a constant.",
                ))
            }
            enum_plan::ImportedConstEnumValue::Unresolved => diagnostics.push(imported_enum_error(
                source,
                IMPORTED_CONST_ENUM_UNRESOLVED,
                site.range(),
                "Imported const-enum member could not be resolved.",
            )),
            enum_plan::ImportedConstEnumValue::Ambiguous => diagnostics.push(imported_enum_error(
                source,
                IMPORTED_CONST_ENUM_AMBIGUOUS,
                site.range(),
                "Imported const-enum member is ambiguous.",
            )),
            enum_plan::ImportedConstEnumValue::Cycle => diagnostics.push(imported_enum_error(
                source,
                IMPORTED_CONST_ENUM_CYCLE,
                site.range(),
                "Imported const-enum dependency is cyclic.",
            )),
            enum_plan::ImportedConstEnumValue::NotConst => {}
            enum_plan::ImportedConstEnumValue::Pending => {
                unreachable!("fixed point classifies every imported dependency")
            }
        }
    }
}

pub(super) fn rebuild_program_enum_facts(
    sources: &[Recovered<SourceFile>],
    files: &mut BTreeMap<SourceId, SemanticModel>,
    values: &BTreeMap<(SourceId, NodeId), enum_plan::ImportedConstEnumValue>,
    diagnostics: &mut Vec<Diagnostic>,
) {
    for recovered in sources {
        let source = recovered.product();
        let source_id = source.source_id();
        let imported_values: HashMap<_, _> = values
            .iter()
            .filter(|&(&(candidate_source, _), _)| candidate_source == source_id)
            .map(|(&(_, node), value)| (node, value.clone()))
            .collect();
        let model = files
            .get_mut(&source_id)
            .expect("every source has a semantic model");
        for diagnostic in rebuild_file_enum_facts(source, model, &imported_values) {
            let duplicate = diagnostics.iter().any(|existing| {
                existing.source_id() == diagnostic.source_id()
                    && existing.range() == diagnostic.range()
                    && existing.code() == diagnostic.code()
            });
            if !duplicate {
                diagnostics.push(diagnostic);
            }
        }
    }
}

pub(super) fn rebuild_file_enum_facts(
    source: &SourceFile,
    model: &mut SemanticModel,
    imported_values: &HashMap<NodeId, enum_plan::ImportedConstEnumValue>,
) -> Vec<Diagnostic> {
    let direct_member_uses: HashSet<_> = model.enum_facts().member_uses().collect();
    let local_member_targets: HashMap<_, _> = model.enum_facts().local_member_targets().collect();
    let imported_member_targets: HashSet<_> =
        model.enum_facts().imported_member_targets().collect();
    let imported_member_uses: HashMap<_, _> = model
        .enum_facts()
        .imported_member_uses()
        .map(|(node, site)| (node, site.clone()))
        .collect();
    let mut bindings = Vec::new();
    for statement in source.statements() {
        collect_enum_rebuild_bindings(statement, model, false, &mut bindings);
    }
    let mut member_symbols = HashMap::new();
    let mut member_names = HashMap::new();
    for binding in &bindings {
        for member in &binding.declaration.members {
            if let Some(symbol) = model.enum_facts().member_symbol(member.id()) {
                member_symbols.insert(member.id(), symbol);
            }
            if let Some(name) = enum_plan::cook_member_name(source, &member.data().name) {
                member_names.insert(member.id(), name);
            }
        }
    }
    let (facts, diagnostics) = enum_plan::build_with_imports(
        model,
        source,
        source.source_id(),
        &bindings,
        &member_symbols,
        &member_names,
        &direct_member_uses,
        &local_member_targets,
        &imported_member_uses,
        &imported_member_targets,
        imported_values,
    );
    model.enum_facts = facts;
    diagnostics
}

pub(super) fn collect_enum_rebuild_bindings<'src>(
    statement: &'src crate::syntax::Stmt,
    model: &SemanticModel,
    ambient: bool,
    bindings: &mut Vec<EnumDeclarationBinding<'src>>,
) {
    match statement.data() {
        Statement::Enum(declaration) => {
            if let Some(symbol) = model.enum_facts().declaration_symbol(statement.id()) {
                bindings.push(EnumDeclarationBinding {
                    declaration,
                    declaration_id: statement.id(),
                    symbol,
                    ambient,
                });
            }
        }
        Statement::Declare(inner) => {
            collect_enum_rebuild_bindings(inner, model, true, bindings);
        }
        Statement::Export(crate::syntax::ExportDeclaration::Named(
            crate::syntax::ExportNamedDeclaration::Declaration(inner),
        )) => {
            collect_enum_rebuild_bindings(inner, model, ambient, bindings);
        }
        _ => {}
    }
}
pub(super) fn resolve_imported_const_enum_value(
    source: SourceId,
    site: &enum_plan::ImportedEnumMemberUse,
    imports: &HashMap<(SourceId, SymbolId), ImportTarget>,
    exports: &HashMap<(SourceId, EcmaString), ExportTarget>,
    export_stars: &ExportStars,
    files: &BTreeMap<SourceId, SemanticModel>,
) -> enum_plan::ImportedConstEnumValue {
    let candidates: HashMap<_, _> = files
        .get(&source)
        .expect("every candidate source has an enum source")
        .enum_facts()
        .imported_member_uses()
        .map(|(node, candidate)| (node, candidate.clone()))
        .collect();
    match resolve_imported_member_base(
        source,
        site,
        &candidates,
        imports,
        exports,
        export_stars,
        files,
        &mut HashSet::new(),
    ) {
        ImportedMemberBaseResolution::Export(ExportResolution::Const(enum_id)) => files
            .get(&enum_id.source)
            .expect("resolved enum source has a semantic model")
            .enum_facts()
            .const_enum_members(enum_id.symbol)
            .and_then(|members| members.member(site.name()))
            .map_or(
                enum_plan::ImportedConstEnumValue::Unresolved,
                |member| match member {
                    enum_plan::ConstEnumMember::Constant(value) => {
                        enum_plan::ImportedConstEnumValue::Constant(value.clone())
                    }
                    enum_plan::ConstEnumMember::Nonconstant => {
                        enum_plan::ImportedConstEnumValue::Nonconstant
                    }
                    enum_plan::ConstEnumMember::Pending => {
                        enum_plan::ImportedConstEnumValue::Pending
                    }
                },
            ),
        ImportedMemberBaseResolution::Export(ExportResolution::NotConst)
        | ImportedMemberBaseResolution::Export(ExportResolution::Namespace(_))
        | ImportedMemberBaseResolution::Scalar => enum_plan::ImportedConstEnumValue::NotConst,
        ImportedMemberBaseResolution::Export(ExportResolution::Unresolved) => {
            enum_plan::ImportedConstEnumValue::Unresolved
        }
        ImportedMemberBaseResolution::Export(ExportResolution::Ambiguous) => {
            enum_plan::ImportedConstEnumValue::Ambiguous
        }
        ImportedMemberBaseResolution::Export(ExportResolution::Cycle) => {
            enum_plan::ImportedConstEnumValue::Cycle
        }
    }
}

pub(super) fn collect_import_targets(
    sources: &[Recovered<SourceFile>],
    files: &BTreeMap<SourceId, SemanticModel>,
    edges: &HashMap<(SourceId, NodeId), SourceId>,
) -> HashMap<(SourceId, SymbolId), ImportTarget> {
    let mut targets = HashMap::new();
    for recovered in sources {
        let source = recovered.product();
        let source_id = source.source_id();
        let Some(model) = files.get(&source_id) else {
            continue;
        };
        for statement in source.statements() {
            if let Statement::ImportEquals(import) = statement.data()
                && let ExternalModuleReference::Require(_) = &import.reference
            {
                let Some(symbol) = lookup_identifier(model, source, &import.local) else {
                    continue;
                };
                let Some(target_source) = edges.get(&(source_id, statement.id())).copied() else {
                    continue;
                };
                targets.insert(
                    (source_id, symbol),
                    ImportTarget::Namespace {
                        source: target_source,
                    },
                );
                continue;
            }
            let Statement::Import(import) = statement.data() else {
                continue;
            };
            let Some(target_source) = edges
                .get(&(source_id, statement.id()))
                .or_else(|| edges.get(&(source_id, import.source.id())))
                .copied()
            else {
                continue;
            };
            let Some(clause) = &import.clause else {
                continue;
            };
            if let Some(default) = &clause.default
                && let Some(symbol) = lookup_identifier(model, source, default)
            {
                targets.insert(
                    (source_id, symbol),
                    ImportTarget::Named {
                        source: target_source,
                        name: EcmaString::encode("default"),
                        specifier: None,
                    },
                );
            }
            match &clause.binding {
                Some(ImportBinding::Namespace(local)) => {
                    if let Some(symbol) = lookup_identifier(model, source, local) {
                        targets.insert(
                            (source_id, symbol),
                            ImportTarget::Namespace {
                                source: target_source,
                            },
                        );
                    }
                }
                Some(ImportBinding::Named(specifiers)) => {
                    for specifier in specifiers {
                        let specifier_data = specifier.data();
                        let Some(symbol) = lookup_identifier(model, source, &specifier_data.local)
                        else {
                            continue;
                        };
                        let Some(name) = module_export_name(source, &specifier_data.imported)
                        else {
                            continue;
                        };
                        targets.insert(
                            (source_id, symbol),
                            ImportTarget::Named {
                                source: target_source,
                                name,
                                specifier: Some(specifier.id()),
                            },
                        );
                    }
                }
                None => {}
            }
        }
    }
    targets
}

pub(super) fn collect_export_targets(
    sources: &[Recovered<SourceFile>],
    files: &BTreeMap<SourceId, SemanticModel>,
    edges: &HashMap<(SourceId, NodeId), SourceId>,
) -> HashMap<(SourceId, EcmaString), ExportTarget> {
    let mut targets = HashMap::new();
    for recovered in sources {
        let source = recovered.product();
        let source_id = source.source_id();
        let Some(model) = files.get(&source_id) else {
            continue;
        };
        for statement in source.statements() {
            let Statement::Export(export) = statement.data() else {
                continue;
            };
            match export {
                crate::syntax::ExportDeclaration::Named(named) => match named {
                    crate::syntax::ExportNamedDeclaration::Declaration(inner) => {
                        if let Some((declaration, declaration_id)) =
                            enum_plan::enum_declaration(inner)
                        {
                            let Some(symbol) =
                                model.enum_facts().declaration_symbol(declaration_id)
                            else {
                                continue;
                            };
                            let Some(name) = source
                                .identifier_text(declaration.name.data().token())
                                .map(|name| EcmaString::encode(name.as_ref()))
                            else {
                                continue;
                            };
                            targets.insert((source_id, name), ExportTarget::Local(symbol));
                        } else {
                            for name in crate::lower::declared_names(source, inner) {
                                let Some(symbol) = model.lookup_value(model.module_scope(), &name)
                                else {
                                    continue;
                                };
                                targets.insert(
                                    (source_id, EcmaString::encode(&name)),
                                    ExportTarget::Local(symbol),
                                );
                            }
                        }
                        let declaration = match inner.data() {
                            Statement::Declare(declaration) => declaration.data(),
                            declaration => declaration,
                        };
                        let type_name = match declaration {
                            Statement::Interface(interface) => Some(&interface.name),
                            Statement::TypeAlias(alias) => Some(&alias.name),
                            _ => None,
                        };
                        if let Some(name) = type_name
                            && let Some(name) = source.identifier_text(name.data().token())
                            && let Some(symbol) =
                                model.lookup_type(model.module_scope(), name.as_ref())
                        {
                            targets.insert(
                                (source_id, EcmaString::encode(name.as_ref())),
                                ExportTarget::Local(symbol),
                            );
                        }
                    }
                    crate::syntax::ExportNamedDeclaration::Specifiers {
                        type_only,
                        specifiers,
                        source: reexport_source,
                        ..
                    } if !type_only => {
                        let target_source = reexport_source.as_ref().and_then(|source| {
                            edges
                                .get(&(source_id, statement.id()))
                                .or_else(|| edges.get(&(source_id, source.id())))
                                .copied()
                        });
                        for specifier in specifiers {
                            let specifier = specifier.data();
                            if specifier.mode == crate::syntax::ExportSpecifierMode::TypeOnly {
                                continue;
                            }
                            let Some(exported) = module_export_name(source, &specifier.exported)
                            else {
                                continue;
                            };
                            let target = if let Some(target_source) = target_source {
                                let Some(name) = module_export_name(source, &specifier.local)
                                else {
                                    continue;
                                };
                                ExportTarget::Forward {
                                    source: target_source,
                                    name,
                                }
                            } else {
                                let Some(symbol) =
                                    lookup_module_export_name(model, source, &specifier.local)
                                else {
                                    continue;
                                };
                                ExportTarget::Local(symbol)
                            };
                            targets.insert((source_id, exported), target);
                        }
                    }
                    _ => {}
                },
                crate::syntax::ExportDeclaration::Default(default) => {
                    let name = match &default.value {
                        crate::syntax::ExportDefaultValue::Function(function) => {
                            function.name.as_ref()
                        }
                        crate::syntax::ExportDefaultValue::Class(class) => class.name.as_ref(),
                        _ => None,
                    };
                    let Some(name) = name else {
                        continue;
                    };
                    let Some(symbol) = lookup_identifier(model, source, name) else {
                        continue;
                    };
                    targets.insert(
                        (source_id, EcmaString::encode("default")),
                        ExportTarget::Local(symbol),
                    );
                }
                _ => {}
            }
        }
    }
    targets
}

pub(super) fn collect_export_stars(
    sources: &[Recovered<SourceFile>],
    edges: &HashMap<(SourceId, NodeId), SourceId>,
) -> ExportStars {
    let mut stars = ExportStars::default();
    for recovered in sources {
        let source = recovered.product();
        let source_id = source.source_id();
        for statement in source.statements() {
            let Statement::Export(crate::syntax::ExportDeclaration::All(all)) = statement.data()
            else {
                continue;
            };
            if all.type_only {
                continue;
            }
            let Some(target) = edges
                .get(&(source_id, statement.id()))
                .or_else(|| edges.get(&(source_id, all.source.id())))
                .copied()
            else {
                continue;
            };
            if let Some(exported) = all
                .exported
                .as_ref()
                .and_then(|name| module_export_name(source, name))
            {
                stars
                    .namespace_exports
                    .insert((source_id, exported), target);
            } else {
                stars.targets.entry(source_id).or_default().push(target);
            }
        }
    }
    stars
}

#[expect(
    clippy::too_many_arguments,
    reason = "imported member base resolution threads the shared import/export lookup tables"
)]
pub(super) fn resolve_imported_member_base(
    source: SourceId,
    site: &enum_plan::ImportedEnumMemberUse,
    candidates: &HashMap<NodeId, enum_plan::ImportedEnumMemberUse>,
    imports: &HashMap<(SourceId, SymbolId), ImportTarget>,
    exports: &HashMap<(SourceId, EcmaString), ExportTarget>,
    export_stars: &ExportStars,
    files: &BTreeMap<SourceId, SemanticModel>,
    visited: &mut HashSet<(SourceId, EcmaString)>,
) -> ImportedMemberBaseResolution {
    match site.base() {
        enum_plan::ImportedEnumMemberBase::Import(symbol) => {
            let Some(target) = imports.get(&(source, symbol)) else {
                // No in-program target means an external runtime import. `Unresolved` is
                // reserved for an import target whose export/member lookup fails.
                return ImportedMemberBaseResolution::Export(ExportResolution::NotConst);
            };
            ImportedMemberBaseResolution::Export(resolve_import_target(
                source,
                target,
                imports,
                exports,
                export_stars,
                files,
                visited,
            ))
        }
        enum_plan::ImportedEnumMemberBase::MemberResult(member) => candidates.get(&member).map_or(
            ImportedMemberBaseResolution::Export(ExportResolution::Unresolved),
            |candidate| {
                resolve_imported_member_result(
                    source,
                    candidate,
                    candidates,
                    imports,
                    exports,
                    export_stars,
                    files,
                    visited,
                )
            },
        ),
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "imported member result resolution threads the shared import/export lookup tables"
)]
pub(super) fn resolve_imported_member_result(
    source: SourceId,
    site: &enum_plan::ImportedEnumMemberUse,
    candidates: &HashMap<NodeId, enum_plan::ImportedEnumMemberUse>,
    imports: &HashMap<(SourceId, SymbolId), ImportTarget>,
    exports: &HashMap<(SourceId, EcmaString), ExportTarget>,
    export_stars: &ExportStars,
    files: &BTreeMap<SourceId, SemanticModel>,
    visited: &mut HashSet<(SourceId, EcmaString)>,
) -> ImportedMemberBaseResolution {
    match resolve_imported_member_base(
        source,
        site,
        candidates,
        imports,
        exports,
        export_stars,
        files,
        visited,
    ) {
        ImportedMemberBaseResolution::Export(
            ExportResolution::Const(_) | ExportResolution::NotConst,
        )
        | ImportedMemberBaseResolution::Scalar => ImportedMemberBaseResolution::Scalar,
        ImportedMemberBaseResolution::Export(ExportResolution::Namespace(source)) => {
            ImportedMemberBaseResolution::Export(resolve_export(
                source,
                site.name(),
                imports,
                exports,
                export_stars,
                files,
                visited,
            ))
        }
        ImportedMemberBaseResolution::Export(resolution) => {
            ImportedMemberBaseResolution::Export(resolution)
        }
    }
}

pub(super) fn resolve_import_target(
    _source: SourceId,
    target: &ImportTarget,
    imports: &HashMap<(SourceId, SymbolId), ImportTarget>,
    exports: &HashMap<(SourceId, EcmaString), ExportTarget>,
    export_stars: &ExportStars,
    files: &BTreeMap<SourceId, SemanticModel>,
    visited: &mut HashSet<(SourceId, EcmaString)>,
) -> ExportResolution {
    resolve_import_target_candidates(target, imports, exports, export_stars, files, visited)
        .into_resolution()
}

pub(super) fn resolve_import_target_candidates(
    target: &ImportTarget,
    imports: &HashMap<(SourceId, SymbolId), ImportTarget>,
    exports: &HashMap<(SourceId, EcmaString), ExportTarget>,
    export_stars: &ExportStars,
    files: &BTreeMap<SourceId, SemanticModel>,
    visited: &mut HashSet<(SourceId, EcmaString)>,
) -> ExportResolutionSet {
    match target {
        ImportTarget::Named { source, name, .. } => resolve_export_candidates(
            *source,
            name,
            imports,
            exports,
            export_stars,
            files,
            visited,
        ),
        ImportTarget::Namespace { source } => {
            ExportResolutionSet::candidate(ExportCandidate::Namespace(*source))
        }
    }
}

pub(super) fn resolve_export(
    source: SourceId,
    name: &EcmaString,
    imports: &HashMap<(SourceId, SymbolId), ImportTarget>,
    exports: &HashMap<(SourceId, EcmaString), ExportTarget>,
    export_stars: &ExportStars,
    files: &BTreeMap<SourceId, SemanticModel>,
    visited: &mut HashSet<(SourceId, EcmaString)>,
) -> ExportResolution {
    resolve_export_candidates(source, name, imports, exports, export_stars, files, visited)
        .into_resolution()
}

pub(super) fn resolve_export_candidates(
    source: SourceId,
    name: &EcmaString,
    imports: &HashMap<(SourceId, SymbolId), ImportTarget>,
    exports: &HashMap<(SourceId, EcmaString), ExportTarget>,
    export_stars: &ExportStars,
    files: &BTreeMap<SourceId, SemanticModel>,
    visited: &mut HashSet<(SourceId, EcmaString)>,
) -> ExportResolutionSet {
    let key = (source, name.clone());
    if !visited.insert(key.clone()) {
        return ExportResolutionSet::cycle();
    }
    let result = match exports.get(&key) {
        Some(ExportTarget::Forward { source, name }) => resolve_export_candidates(
            *source,
            name,
            imports,
            exports,
            export_stars,
            files,
            visited,
        ),
        Some(ExportTarget::Local(symbol)) => resolve_exported_symbol_candidates(
            source,
            *symbol,
            imports,
            exports,
            export_stars,
            files,
            visited,
        ),
        None => match export_stars.namespace_exports.get(&key) {
            Some(source) => ExportResolutionSet::candidate(ExportCandidate::Namespace(*source)),
            None => {
                let mut candidates = ExportResolutionSet::default();
                for target in export_stars.targets.get(&source).into_iter().flatten() {
                    candidates.extend(resolve_export_candidates(
                        *target,
                        name,
                        imports,
                        exports,
                        export_stars,
                        files,
                        visited,
                    ));
                }
                candidates
            }
        },
    };
    visited.remove(&key);
    result
}

pub(super) fn resolve_exported_symbol_candidates(
    source: SourceId,
    symbol: SymbolId,
    imports: &HashMap<(SourceId, SymbolId), ImportTarget>,
    exports: &HashMap<(SourceId, EcmaString), ExportTarget>,
    export_stars: &ExportStars,
    files: &BTreeMap<SourceId, SemanticModel>,
    visited: &mut HashSet<(SourceId, EcmaString)>,
) -> ExportResolutionSet {
    let Some(model) = files.get(&source) else {
        return ExportResolutionSet::default();
    };
    if model.enum_facts().const_enum_members(symbol).is_some() {
        return ExportResolutionSet::candidate(ExportCandidate::Const(LinkedEnum {
            source,
            symbol,
        }));
    }
    let value = ExportCandidate::Value(LinkedExport { source, symbol });
    match model.symbol(symbol).kind() {
        SymbolKind::Import => {
            imports
                .get(&(source, symbol))
                .map_or_else(ExportResolutionSet::default, |target| {
                    resolve_import_target_candidates(
                        target,
                        imports,
                        exports,
                        export_stars,
                        files,
                        visited,
                    )
                })
        }
        _ => ExportResolutionSet::candidate(value),
    }
}
pub(super) fn lookup_identifier(
    model: &SemanticModel,
    source: &SourceFile,
    identifier: &IdentifierNode,
) -> Option<SymbolId> {
    source
        .identifier_text(identifier.data().token())
        .and_then(|name| model.lookup_value(model.module_scope(), name.as_ref()))
}

pub(super) fn module_export_name(
    source: &SourceFile,
    name: &ModuleExportName,
) -> Option<EcmaString> {
    match name {
        ModuleExportName::Identifier(identifier) => source
            .identifier_text(identifier.data().token())
            .map(|name| EcmaString::encode(name.as_ref())),
        ModuleExportName::String(string) => source
            .token_text(string.data().token())
            .and_then(crate::literal::string_value),
        ModuleExportName::Missing(_) => None,
    }
}

pub(super) fn lookup_module_export_name(
    model: &SemanticModel,
    source: &SourceFile,
    name: &ModuleExportName,
) -> Option<SymbolId> {
    match name {
        ModuleExportName::Identifier(identifier) => lookup_identifier(model, source, identifier),
        ModuleExportName::String(_) | ModuleExportName::Missing(_) => None,
    }
}

pub(super) fn imported_enum_error(
    source: SourceId,
    code: DiagnosticCode,
    range: TextRange,
    message: &'static str,
) -> Diagnostic {
    Diagnostic::error(code, source, range, message)
}
