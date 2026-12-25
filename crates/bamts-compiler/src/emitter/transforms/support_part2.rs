use super::*;

/// Parentheses around a type assertion print as the asserted expression, with
/// parentheses only where its precedence asks for them.
pub(super) fn wraps_type_assertion(expression: &Expr) -> bool {
    match expression.data() {
        Expression::Parenthesized(inner) => wraps_type_assertion(inner),
        Expression::As(_) | Expression::Satisfies(_) | Expression::TypeAssertion(_) => true,
        _ => false,
    }
}

/// The expression left once parentheses and type assertions are erased.
pub(super) fn asserted_operand(expression: &Expr) -> &Expr {
    match expression.data() {
        Expression::Parenthesized(inner) => asserted_operand(inner),
        Expression::As(cast) => asserted_operand(&cast.expression),
        Expression::Satisfies(cast) => asserted_operand(&cast.expression),
        Expression::TypeAssertion(cast) => asserted_operand(&cast.expression),
        _ => expression,
    }
}

/// An expression whose first token would start a declaration or a block when
/// it leads a statement, so it keeps the parentheses it was written with.
pub(super) fn opens_a_statement(expression: &Expr) -> bool {
    matches!(
        expression.data(),
        Expression::Object(_) | Expression::Function(_) | Expression::Class(_)
    )
}

/// Every identifier the file spells, which a generated name has to avoid.
pub(super) fn identifier_names(file: &SourceFile) -> BTreeSet<String> {
    file.tokens()
        .iter()
        .filter(|token| token.kind() == TokenKind::Identifier)
        .filter_map(|token| {
            let start = file
                .source_text()
                .utf16_to_byte(token.range().start())
                .ok()?;
            let end = file.source_text().utf16_to_byte(token.range().end()).ok()?;
            file.source_text()
                .as_str()
                .get(start..end)
                .map(str::to_owned)
        })
        .collect()
}

pub(super) fn identifier_text(file: &SourceFile, ident: &IdentifierNode) -> String {
    raw_token_text(file, ident.data().token())
}

/// Plain ASCII only: `exports["é"]` means the same as `exports.é`, while
/// telling `x²` from a real identifier would take the Unicode tables.
pub(super) fn is_identifier_name(name: &str) -> bool {
    let mut characters = name.chars();
    characters
        .next()
        .is_some_and(|first| first.is_ascii_alphabetic() || first == '_' || first == '$')
        && characters.all(|rest| rest.is_ascii_alphanumeric() || rest == '_' || rest == '$')
}

/// A double-quoted JavaScript string for already decoded text.
pub(super) fn quote_string(text: &str) -> String {
    let mut quoted = String::with_capacity(text.len() + 2);
    quoted.push('"');
    for character in text.chars() {
        match character {
            '"' => quoted.push_str("\\\""),
            '\\' => quoted.push_str("\\\\"),
            '\n' => quoted.push_str("\\n"),
            '\r' => quoted.push_str("\\r"),
            '\u{2028}' => quoted.push_str("\\u2028"),
            '\u{2029}' => quoted.push_str("\\u2029"),
            character => quoted.push(character),
        }
    }
    quoted.push('"');
    quoted
}

/// `exports.name`, or `exports["a b"]` for a name that is no identifier.
pub(super) fn exports_member(name: &str) -> String {
    if is_identifier_name(name) {
        format!("exports.{name}")
    } else {
        format!("exports[{}]", quote_string(name))
    }
}

/// A getter on `exports` that reads through to a module, so it stays live.
pub(super) fn live_export(exported: &str, module: &str, imported: &str) -> String {
    let read = if is_identifier_name(imported) {
        format!("{module}.{imported}")
    } else {
        format!("{module}[{}]", quote_string(imported))
    };
    format!(
        "Object.defineProperty(exports, {}, {{ enumerable: true, \
         get: function () {{ return {read}; }} }});",
        quote_string(exported)
    )
}

pub(super) fn module_export_text(file: &SourceFile, name: &ModuleExportName) -> String {
    match name {
        ModuleExportName::Identifier(ident) => identifier_text(file, ident),
        ModuleExportName::String(literal) => {
            let raw = raw_token_text(file, literal.data().token());
            crate::literal::string_value(&raw)
                .map_or_else(|| raw.clone(), |text| text.to_utf8_lossy())
        }
        ModuleExportName::Missing(_) => String::new(),
    }
}

/// What each local is exported as through `export { local as name }`.
pub(super) fn exported_locals(file: &SourceFile) -> BTreeMap<String, Vec<String>> {
    let mut locals: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for statement in file.statements() {
        let Statement::Export(ExportDeclaration::Named(ExportNamedDeclaration::Specifiers {
            type_only: false,
            specifiers,
            source: None,
            ..
        })) = statement.data()
        else {
            continue;
        };
        for specifier in specifiers {
            let specifier = specifier.data();
            if let (ExportSpecifierMode::Value, ModuleExportName::Identifier(local)) =
                (&specifier.mode, &specifier.local)
            {
                locals
                    .entry(identifier_text(file, local))
                    .or_default()
                    .push(module_export_text(file, &specifier.exported));
            }
        }
    }
    locals
}

/// Plans `export { local }` of the file's own declarations: each publishes
/// right after its statement, and writes to it stay in step.
pub(super) fn plan_cjs_declared_exports(
    file: &SourceFile,
    model: &SemanticModel,
    exported_locals: &BTreeMap<String, Vec<String>>,
    plan: &mut CjsPlan,
) {
    let scope = model.scope(model.module_scope());
    let imports = imported_bindings(file);
    for (local, names) in exported_locals {
        if !imports.contains_key(local)
            && let Some(symbol) = scope.value(local)
            && !plan.exported_variables.contains(&symbol)
        {
            plan.live_locals.insert(symbol, names.clone());
        }
    }
    for statement in file.statements() {
        // An ambient declaration has nothing to publish; its `void 0` stands.
        if let Statement::Declare(inner) = statement.data() {
            let mut locals = declared_binding_names(file, inner);
            if let Statement::Class(class) = inner.data() {
                locals.extend(class.name.iter().map(|name| identifier_text(file, name)));
            }
            for local in locals {
                let names = exported_locals.get(&local).into_iter().flatten();
                plan.published_locals.extend(names.cloned());
            }
            continue;
        }
        let declared = match statement.data() {
            Statement::Class(class) => class
                .name
                .iter()
                .map(|name| identifier_text(file, name))
                .collect(),
            _ => declared_binding_names(file, statement),
        };
        let pairs: Vec<(String, String)> = declared
            .iter()
            .flat_map(|local| {
                let names = exported_locals.get(local).into_iter().flatten();
                names.map(|name| (name.clone(), local.clone()))
            })
            .collect();
        if !pairs.is_empty() {
            plan.published_locals
                .extend(pairs.iter().map(|(name, _)| name.clone()));
            plan.declared_exports.insert(statement.id(), pairs);
        }
    }
}

/// The identifiers an assignment target writes, through any destructuring.
pub(super) fn collect_target_identifiers<'t>(
    target: &'t AssignmentTargetNode,
    identifiers: &mut Vec<&'t IdentifierNode>,
) {
    match target.data() {
        AssignmentTarget::Identifier(identifier) => identifiers.push(identifier),
        AssignmentTarget::Object(object) => {
            for property in &object.properties {
                collect_target_identifiers(&property.target, identifiers);
            }
        }
        AssignmentTarget::Array(array) => {
            for element in &array.elements {
                if let AssignmentArrayElement::Target(inner) | AssignmentArrayElement::Rest(inner) =
                    element
                {
                    collect_target_identifiers(inner, identifiers);
                }
            }
        }
        AssignmentTarget::Invalid(operand) => {
            if let Expression::Assignment(assignment) = operand.data() {
                collect_target_identifiers(&assignment.left, identifiers);
            }
        }
        _ => {}
    }
}

/// Whether `export { name } from` still has something to publish.
pub(super) fn reexport_survives(
    file: &SourceFile,
    specifier: &ExportSpecifier,
    module: &str,
    erased: &BTreeSet<(String, String)>,
) -> bool {
    matches!(specifier.mode, ExportSpecifierMode::Value)
        && !erased.contains(&(
            module.to_owned(),
            module_export_text(file, &specifier.local),
        ))
}

/// Plans a re-export's lines: a star export copies the module's names, and a named one reads through to the
/// module, so it stays a live binding.
pub(super) fn plan_cjs_reexport(
    file: &SourceFile,
    export: &ExportDeclaration,
    names: &mut RequireNames,
    plan: &mut CjsPlan,
    erased: &BTreeSet<(String, String)>,
) {
    let quoted =
        |source: &StringLiteralNode| quote_module_specifier(&module_specifier(file, source));
    match export {
        ExportDeclaration::All(all) if !all.type_only => {
            let module = quoted(&all.source);
            match &all.exported {
                Some(name) => {
                    let name = module_export_text(file, name);
                    let required = if plan.es_module_interop {
                        plan.helpers.insert(HelperKind::ImportStar);
                        let helper = cjs_helper_callee(
                            plan.tslib_binding.as_deref(),
                            HelperKind::ImportStar,
                        );
                        format!("{helper}(require({module}))")
                    } else {
                        format!("require({module})")
                    };
                    plan.requires
                        .push(format!("{} = {required};", exports_member(&name)));
                    plan.void_0.push(name);
                }
                None => {
                    plan.helpers.insert(HelperKind::ExportStar);
                    let helper =
                        cjs_helper_callee(plan.tslib_binding.as_deref(), HelperKind::ExportStar);
                    plan.requires
                        .push(format!("{helper}(require({module}), exports);"));
                }
            }
        }
        ExportDeclaration::Named(ExportNamedDeclaration::Specifiers {
            type_only: false,
            specifiers,
            source: Some(source),
            ..
        }) => {
            let module = module_specifier(file, source);
            let kept: Vec<_> = specifiers
                .iter()
                .map(|specifier| specifier.data())
                .filter(|specifier| reexport_survives(file, specifier, &module, erased))
                .collect();
            if kept.is_empty() {
                return;
            }
            let local = names.allocate(&module);
            plan.requires
                .push(format!("var {local} = require({});", quoted(source)));
            for specifier in kept {
                let imported = module_export_text(file, &specifier.local);
                let exported = module_export_text(file, &specifier.exported);
                if plan.es_module_interop && imported == "default" {
                    plan.helpers.insert(HelperKind::ImportDefault);
                    let helper =
                        cjs_helper_callee(plan.tslib_binding.as_deref(), HelperKind::ImportDefault);
                    plan.requires.push(live_export(
                        &exported,
                        &format!("{helper}({local})"),
                        &imported,
                    ));
                } else {
                    plan.requires
                        .push(live_export(&exported, &local, &imported));
                }
                plan.void_0.push(exported);
            }
        }
        _ => {}
    }
}

pub(super) fn is_type_only_export(model: &SemanticModel, name: &str) -> bool {
    let scope = model.scope(model.module_scope());
    scope.value(name).is_none() && scope.type_binding(name).is_some()
}

/// The names that keep an import in this file. JavaScript keeps every import,
/// as does `verbatimModuleSyntax`, so those files have no answer.
pub(super) fn import_reads(
    file: &SourceFile,
    options: &TransformOptions,
    model: Option<&SemanticModel>,
) -> Option<BTreeSet<String>> {
    if options.verbatim_module_syntax
        || options.keeps_imports
        || file.source_text().as_str().contains("@jsx")
        || matches!(
            file.script_kind(),
            crate::source::ScriptKind::JavaScript | crate::source::ScriptKind::JavaScriptReact
        )
    {
        return None;
    }
    // tsc rejects reading a type as a value, so a read proves the name is one,
    // whatever another file's exports appear to say. Only an export of the name
    // is legal for a type, so only exports ask.
    let lowered_async = !options.target.supports(LanguageFeature::Generators);
    let mut reads =
        crate::lower::value_read_names(file, model.map(SemanticModel::enum_facts), lowered_async);
    let erased = erased_import_locals(file, options);
    let exported = exported_locals(file)
        .into_keys()
        .chain(default_export_name(file));
    reads.extend(exported.filter(|name| !erased.contains(name)));
    // The classic JSX factories read a name the source never spells.
    if matches!(
        options.jsx,
        Some(JsxEmit::React | JsxEmit::Preserve | JsxEmit::ReactNative)
    ) {
        for factory in [&options.jsx_factory, &options.jsx_fragment_factory] {
            let factory = factory.as_deref().unwrap_or("React");
            reads.extend(factory.split('.').next().map(str::to_owned));
        }
    }
    Some(reads)
}

/// The name in `export default x` or `export = x`.
pub(super) fn default_export_name(file: &SourceFile) -> Vec<String> {
    file.statements()
        .iter()
        .filter_map(|statement| match statement.data() {
            Statement::Export(ExportDeclaration::Default(default)) => match &default.value {
                ExportDefaultValue::Expression(value) => Some(value),
                _ => None,
            },
            Statement::Export(ExportDeclaration::Assignment(value)) => Some(value),
            _ => None,
        })
        .filter_map(|value| match value.data() {
            Expression::Identifier(identifier) => Some(identifier_text(file, identifier)),
            _ => None,
        })
        .collect()
}

/// How a CommonJS import reaches its module, as tsc's esModuleInterop decides.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum ImportInterop {
    Plain,
    Default,
    Star,
}

/// `__importStar` for a namespace, or for default and named bindings read
/// together; `__importDefault` for a default read alone; none otherwise.
pub(super) fn import_interop(file: &SourceFile, clause: &ImportClause) -> ImportInterop {
    let has_default = clause.default.is_some();
    match &clause.binding {
        Some(ImportBinding::Namespace(_)) => ImportInterop::Star,
        Some(ImportBinding::Named(specifiers)) => {
            let imported: Vec<String> = specifiers
                .iter()
                .filter(|specifier| matches!(specifier.data().mode, ImportSpecifierMode::Value))
                .map(|specifier| module_export_text(file, &specifier.data().imported))
                .collect();
            let defaults = imported.iter().filter(|name| *name == "default").count();
            let others = imported.len() - defaults;
            if (defaults > 0 && others > 0) || (others > 0 && has_default) {
                ImportInterop::Star
            } else if has_default || defaults > 0 {
                ImportInterop::Default
            } else {
                ImportInterop::Plain
            }
        }
        None if has_default => ImportInterop::Default,
        None => ImportInterop::Plain,
    }
}

/// An import clause without the bindings nothing reads, or `None` if none remain.
pub(super) fn kept_import_clause(
    file: &SourceFile,
    clause: &ImportClause,
    reads: &BTreeSet<String>,
) -> Option<ImportClause> {
    let read = |name: &IdentifierNode| reads.contains(&identifier_text(file, name));
    let default = clause.default.clone().filter(read);
    let binding = match &clause.binding {
        Some(ImportBinding::Namespace(name)) if read(name) => clause.binding.clone(),
        Some(ImportBinding::Named(specifiers)) => {
            let kept: Vec<_> = specifiers
                .iter()
                .filter(|specifier| {
                    let specifier = specifier.data();
                    matches!(specifier.mode, ImportSpecifierMode::Value) && read(&specifier.local)
                })
                .cloned()
                .collect();
            (!kept.is_empty()).then_some(ImportBinding::Named(kept))
        }
        _ => None,
    };
    (default.is_some() || binding.is_some()).then_some(ImportClause { default, binding })
}

/// What a module's own text exports.
#[derive(Clone, Default)]
pub(crate) struct ModuleExports {
    /// Names with no runtime form: types and const enums.
    pub(crate) types: BTreeSet<String>,
    /// Names with a runtime value.
    pub(crate) values: BTreeSet<String>,
    /// Specifiers of `export * from`.
    pub(crate) stars: Vec<String>,
    /// `(exported, module, imported)`: a name whose kind another module decides.
    pub(crate) forwards: Vec<(String, String, String)>,
}

/// Reads exports rather than declarations: `interface Foo {}` beside
/// `export { value as Foo }` exports a value.
pub(crate) fn module_exports(file: &SourceFile, model: &SemanticModel) -> ModuleExports {
    let scope = model.scope(model.module_scope());
    let const_enums: BTreeSet<String> = const_enum_names(file).into_iter().collect();
    let erased_local = |name: &str| {
        const_enums.contains(name)
            || (scope.value(name).is_none() && scope.type_binding(name).is_some())
    };
    let imports = imported_bindings(file);
    let type_imports = declared_type_imports(file);
    let local_values = local_value_names(file);
    let mut exports = ModuleExports::default();
    for statement in file.statements() {
        let Statement::Export(export) = statement.data() else {
            continue;
        };
        match export {
            ExportDeclaration::Named(ExportNamedDeclaration::Declaration(inner)) => {
                let (inner, ambient) = match inner.data() {
                    Statement::Declare(declared) => (declared, true),
                    _ => (inner, false),
                };
                match inner.data() {
                    Statement::Interface(declaration) => {
                        exports
                            .types
                            .insert(identifier_text(file, &declaration.name));
                    }
                    Statement::TypeAlias(declaration) => {
                        exports
                            .types
                            .insert(identifier_text(file, &declaration.name));
                    }
                    Statement::Enum(declaration) => {
                        let name = raw_token_text(file, declaration.name.data().token());
                        if declaration.is_const {
                            exports.types.insert(name);
                        } else {
                            exports.values.insert(name);
                        }
                    }
                    Statement::Namespace(declaration) => {
                        if let NamespaceName::Identifier { name, .. } = &declaration.name {
                            // An ambient namespace can declare values too.
                            let bearing = ambient
                                || model
                                    .namespace_facts()
                                    .declaration(inner.id())
                                    .is_some_and(|plan| plan.is_value_bearing());
                            let name = identifier_text(file, name);
                            if bearing {
                                exports.values.insert(name);
                            } else {
                                exports.types.insert(name);
                            }
                        }
                    }
                    Statement::Class(class) => {
                        exports
                            .values
                            .extend(class.name.iter().map(|name| identifier_text(file, name)));
                    }
                    Statement::Function(declaration) => {
                        exports.values.extend(
                            declaration
                                .function
                                .name
                                .iter()
                                .map(|name| identifier_text(file, name)),
                        );
                    }
                    _ => exports.values.extend(declared_binding_names(file, inner)),
                }
            }
            ExportDeclaration::Named(ExportNamedDeclaration::Specifiers {
                type_only,
                specifiers,
                source,
                ..
            }) => {
                for specifier in specifiers {
                    let specifier = specifier.data();
                    let local = module_export_text(file, &specifier.local);
                    let exported = module_export_text(file, &specifier.exported);
                    if *type_only || !matches!(specifier.mode, ExportSpecifierMode::Value) {
                        exports.types.insert(exported);
                    } else if let Some(source) = source {
                        let module = module_specifier(file, source);
                        exports.forwards.push((exported, module, local));
                    } else if local_values.contains(&local) {
                        exports.values.insert(exported);
                    } else if type_imports.contains(&local) {
                        exports.types.insert(exported);
                    } else if let Some((module, imported)) = imports.get(&local) {
                        exports
                            .forwards
                            .push((exported, module.clone(), imported.clone()));
                    } else if erased_local(&local) {
                        exports.types.insert(exported);
                    } else {
                        exports.values.insert(exported);
                    }
                }
            }
            ExportDeclaration::All(all) => match &all.exported {
                _ if all.type_only => {}
                Some(name) => {
                    exports.values.insert(module_export_text(file, name));
                }
                None => exports.stars.push(module_specifier(file, &all.source)),
            },
            ExportDeclaration::Default(default) => {
                let read = match &default.value {
                    ExportDefaultValue::Expression(value) => match value.data() {
                        Expression::Identifier(identifier) => {
                            Some(identifier_text(file, identifier))
                        }
                        _ => None,
                    },
                    _ => None,
                };
                let read = read.filter(|name| !local_values.contains(name));
                if let Some((module, imported)) = read.as_ref().and_then(|name| imports.get(name)) {
                    let default = String::from("default");
                    exports
                        .forwards
                        .push((default, module.clone(), imported.clone()));
                    continue;
                }
                let erased = matches!(default.value, ExportDefaultValue::Interface(_))
                    || read.is_some_and(|name| erased_local(&name) || type_imports.contains(&name));
                let names = if erased {
                    &mut exports.types
                } else {
                    &mut exports.values
                };
                names.insert(String::from("default"));
            }
            _ => {}
        }
    }
    exports
}

/// Each imported local, by the module and name it comes from.
pub(super) fn imported_bindings(file: &SourceFile) -> BTreeMap<String, (String, String)> {
    let mut bindings = BTreeMap::new();
    for statement in file.statements() {
        let Statement::Import(import) = statement.data() else {
            continue;
        };
        let Some(clause) = &import.clause else {
            continue;
        };
        let module = module_specifier(file, &import.source);
        if let Some(default) = &clause.default {
            bindings.insert(
                identifier_text(file, default),
                (module.clone(), String::from("default")),
            );
        }
        if let Some(ImportBinding::Named(specifiers)) = &clause.binding {
            for specifier in specifiers {
                let specifier = specifier.data();
                bindings.insert(
                    identifier_text(file, &specifier.local),
                    (
                        module.clone(),
                        module_export_text(file, &specifier.imported),
                    ),
                );
            }
        }
    }
    bindings
}

/// The file's const enums, which emit erases.
#[must_use]
pub(crate) fn const_enum_names(file: &SourceFile) -> Vec<String> {
    file.statements()
        .iter()
        .filter_map(|statement| match statement.data() {
            Statement::Enum(declaration) => Some(declaration),
            Statement::Export(ExportDeclaration::Named(ExportNamedDeclaration::Declaration(
                inner,
            ))) => match inner.data() {
                Statement::Enum(declaration) => Some(declaration),
                _ => None,
            },
            _ => None,
        })
        .filter(|declaration| declaration.is_const)
        .map(|declaration| raw_token_text(file, declaration.name.data().token()))
        .collect()
}

pub(super) fn cjs_helper_callee(tslib_binding: Option<&str>, helper: HelperKind) -> String {
    match tslib_binding {
        Some(binding) if helper.can_import() => format!("{binding}.{}", helper.ident()),
        _ => helper.ident().to_owned(),
    }
}

pub(super) fn module_specifier(file: &SourceFile, source: &StringLiteralNode) -> String {
    let raw = raw_token_text(file, source.data().token());
    crate::literal::string_value(&raw).map_or_else(
        || {
            raw.strip_prefix('"')
                .and_then(|rest| rest.strip_suffix('"'))
                .or_else(|| {
                    raw.strip_prefix('\'')
                        .and_then(|rest| rest.strip_suffix('\''))
                })
                .unwrap_or(&raw)
                .to_owned()
        },
        |decoded| decoded.to_utf8_lossy(),
    )
}

/// Local names with no runtime value: `import type` bindings, imports of a
/// name its module erases, and const enums.
pub(super) fn type_import_names(file: &SourceFile, options: &TransformOptions) -> BTreeSet<String> {
    let mut names: BTreeSet<String> = const_enum_names(file).into_iter().collect();
    names.extend(erased_import_locals(file, options));
    names.extend(declared_type_imports(file));
    // A local value of the same name is the one an export means.
    let values = local_value_names(file);
    names.retain(|name| !values.contains(name));
    names
}

/// Locals bound to what the imported module erases.
pub(super) fn erased_import_locals(
    file: &SourceFile,
    options: &TransformOptions,
) -> BTreeSet<String> {
    imported_bindings(file)
        .into_iter()
        .filter(|(_, binding)| options.erased_imports.contains(binding))
        .map(|(local, _)| local)
        .collect()
}

/// What the file's own top-level statements declare as values.
pub(super) fn local_value_names(file: &SourceFile) -> BTreeSet<String> {
    let mut names = hoisted_function_names(file);
    for statement in file.statements() {
        let statement = match statement.data() {
            Statement::Export(ExportDeclaration::Named(ExportNamedDeclaration::Declaration(
                inner,
            ))) => inner,
            _ => statement,
        };
        names.extend(declared_binding_names(file, statement));
        match statement.data() {
            Statement::Class(class) => {
                names.extend(class.name.iter().map(|name| identifier_text(file, name)));
            }
            Statement::Namespace(NamespaceDeclaration {
                name: NamespaceName::Identifier { name, .. },
                ..
            }) => {
                names.insert(identifier_text(file, name));
            }
            _ => {}
        }
    }
    names
}

/// The names `import type` and `import { type x }` bind.
pub(super) fn declared_type_imports(file: &SourceFile) -> BTreeSet<String> {
    let mut names = BTreeSet::new();
    for statement in file.statements() {
        let Statement::Import(import) = statement.data() else {
            continue;
        };
        let Some(clause) = &import.clause else {
            continue;
        };
        if import.type_only {
            names.extend(
                clause
                    .default
                    .iter()
                    .map(|name| identifier_text(file, name)),
            );
        }
        match &clause.binding {
            Some(ImportBinding::Namespace(name)) if import.type_only => {
                names.insert(identifier_text(file, name));
            }
            Some(ImportBinding::Named(specifiers)) => {
                names.extend(
                    specifiers
                        .iter()
                        .map(|specifier| specifier.data())
                        .filter(|specifier| {
                            import.type_only
                                || matches!(specifier.mode, ImportSpecifierMode::TypeOnly)
                        })
                        .map(|specifier| identifier_text(file, &specifier.local)),
                );
            }
            _ => {}
        }
    }
    names
}

/// A function declaration with a body hoists; a signature is not a binding.
pub(super) fn hoisted_function_name(file: &SourceFile, function: &FunctionLike) -> Option<String> {
    function.body.as_ref()?;
    function
        .name
        .as_ref()
        .map(|name| identifier_text(file, name))
}

/// The module's top-level functions, which `export { f }` hoists like
/// `export function f`.
pub(super) fn hoisted_function_names(file: &SourceFile) -> BTreeSet<String> {
    file.statements()
        .iter()
        .filter_map(|statement| match statement.data() {
            Statement::Function(declaration) => hoisted_function_name(file, &declaration.function),
            Statement::Export(ExportDeclaration::Named(ExportNamedDeclaration::Declaration(
                inner,
            ))) => match inner.data() {
                Statement::Function(declaration) => {
                    hoisted_function_name(file, &declaration.function)
                }
                _ => None,
            },
            _ => None,
        })
        .collect()
}

/// The module's top-level `declare function` names, which claim no `void 0`
/// in the export prelude.
pub(super) fn ambient_declare_names(file: &SourceFile) -> BTreeSet<String> {
    file.statements()
        .iter()
        .filter_map(|statement| {
            let Statement::Declare(inner) = statement.data() else {
                return None;
            };
            let Statement::Function(declaration) = inner.data() else {
                return None;
            };
            let name = declaration.function.name.as_ref()?;
            Some(identifier_text(file, name))
        })
        .collect()
}

/// Plans a local export's prelude line: a function's assignment, or the
/// `void 0` that claims a specifier's name before any star export runs. A
/// name only a `declare` binds claims nothing, because it has no runtime
/// form for the prelude to claim.
pub(super) fn plan_cjs_local_exports(
    file: &SourceFile,
    export: &ExportDeclaration,
    hoisted_functions: &BTreeSet<String>,
    ambient_names: &BTreeSet<String>,
    binds_type: impl Fn(&str) -> bool,
    plan: &mut CjsPlan,
) {
    match export {
        ExportDeclaration::Named(ExportNamedDeclaration::Declaration(inner)) => {
            if let Statement::Function(declaration) = inner.data()
                && let Some(name) = hoisted_function_name(file, &declaration.function)
            {
                plan.hoisted_exports.push((name.clone(), name));
            }
        }
        ExportDeclaration::Default(ExportDefaultDeclaration {
            value: ExportDefaultValue::Function(function),
        }) if function.body.is_some() => {
            let local =
                hoisted_function_name(file, function).unwrap_or_else(|| String::from("default_1"));
            plan.hoisted_exports.push((String::from("default"), local));
        }
        ExportDeclaration::Named(ExportNamedDeclaration::Specifiers {
            type_only: false,
            specifiers,
            source: None,
            ..
        }) => {
            for specifier in specifiers {
                let specifier = specifier.data();
                let ModuleExportName::Identifier(local) = &specifier.local else {
                    continue;
                };
                let local = identifier_text(file, local);
                if matches!(specifier.mode, ExportSpecifierMode::TypeOnly) || binds_type(&local) {
                    continue;
                }
                let exported = module_export_text(file, &specifier.exported);
                if hoisted_functions.contains(&local) {
                    plan.hoisted_exports.push((exported, local));
                } else if !ambient_names.contains(&local) {
                    plan.void_0.push(exported);
                }
            }
        }
        _ => {}
    }
}

/// Whether a statement is a directive-prologue member: a string-literal
/// expression statement.
pub(super) fn is_prologue_statement(statement: &Stmt) -> bool {
    matches!(
        statement.data(),
        Statement::Expression(statement)
            if matches!(statement.expression.data(), Expression::Literal(Literal::String(_)))
    )
}

/// Whether every declarator binds a name to an anonymous function or class.
/// Such an initializer keeps its inferred name only while it stays in a local
/// declaration, so the export publishes the local binding afterwards.
pub(super) fn names_anonymous_functions(declaration: &VariableDeclaration) -> bool {
    !declaration.declarations.is_empty()
        && declaration.declarations.iter().all(|declarator| {
            let declarator = declarator.data();
            matches!(declarator.binding.data(), BindingPattern::Identifier(_))
                && declarator.initializer.as_ref().is_some_and(|initializer| {
                    matches!(
                        initializer.data(),
                        Expression::Arrow(_) | Expression::Function(_) | Expression::Class(_)
                    )
                })
        })
}
