use super::*;

impl<'a> Rewriter<'a> {
    pub(super) fn new(
        file: &'a SourceFile,
        options: &'a TransformOptions,
        model: Option<&'a SemanticModel>,
        ids: &'a mut NodeIdSource,
    ) -> Self {
        let cjs = if matches!(
            options.module_kind,
            Some(ModuleKind::CommonJs | ModuleKind::Amd | ModuleKind::Umd | ModuleKind::System)
        ) {
            model.and_then(|model| Self::build_cjs_plan(file, options, model))
        } else {
            None
        };
        let used_helpers = cjs
            .as_ref()
            .map_or_else(Vec::new, |plan| plan.helpers.iter().copied().collect());
        let synthesized_floor = ids.position();
        Self {
            options,
            model,
            source_id: file.source_id(),
            source: file.source_text().clone(),
            source_text: file.source_text().as_str().to_owned(),
            bank: NameBank::new(file.source_text()),
            ids,
            synthesized_floor,
            next_temp: 0,
            diagnostics: Vec::new(),
            replace_await: false,
            used_helpers,
            key_prelude: Vec::new(),
            expression_temp_scopes: Vec::new(),
            expanded_sequences: BTreeSet::new(),
            capture_scopes: Vec::new(),
            class_iifes: BTreeSet::new(),
            alternate_layout: BTreeSet::new(),
            super_contexts: Vec::new(),
            parameter_initializer_depths: Vec::new(),
            pending_body_decls: Vec::new(),
            tslib_helpers: binds_helpers_to_tslib(options, file),
            tslib_binding: cjs.as_ref().and_then(|plan| plan.tslib_binding.clone()),
            cjs,
            system_hoisted: Vec::new(),
            type_imports: type_import_names(file, options),
            import_reads: import_reads(file, options, model),
            inline_lines: HashMap::new(),
            statement_expression: None,
            export_assignment: None,
            synthesized_ids: BTreeSet::new(),
            file,
            namespace_frames: Vec::new(),
            declared_names: Vec::new(),
            disposal_environments: Vec::new(),
            occupied_names: None,
            catch_temp_count: 0,
            value_symbol_ranges: None,
            read_aliases: None,
            published_aliases: BTreeMap::new(),
            node_require_names: None,
            private_class_scopes: Vec::new(),
        }
    }
    /// Scans top-level module syntax into a CommonJS lowering plan.
    pub(super) fn build_cjs_plan(
        file: &SourceFile,
        options: &TransformOptions,
        model: &SemanticModel,
    ) -> Option<CjsPlan> {
        let mut names = RequireNames::new(identifier_names(file));
        let tslib_binding = binds_helpers_to_tslib(options, file)
            .then(|| names.allocate(&options.helpers.module_specifier));
        let mut plan = CjsPlan {
            es_module_interop: options.es_module_interop,
            tslib_binding,
            amd: match options.module_kind {
                Some(ModuleKind::Amd) => Some(AmdPlan {
                    module_name: options
                        .bundle_module_name
                        .as_ref()
                        .map(|name| name.to_string()),
                    ..AmdPlan::default()
                }),
                Some(ModuleKind::Umd) => Some(AmdPlan {
                    umd: true,
                    module_name: options
                        .bundle_module_name
                        .as_ref()
                        .map(|name| name.to_string()),
                    ..AmdPlan::default()
                }),
                _ => None,
            },
            system: match options.module_kind {
                Some(ModuleKind::System) => {
                    let directive =
                        amd_module::source_directives(file.source_text().as_str()).module_name;
                    let module_name = directive.or_else(|| {
                        options
                            .bundle_module_name
                            .as_ref()
                            .map(|name| name.to_string())
                    });
                    Some(SystemPlan {
                        module_name,
                        ..SystemPlan::default()
                    })
                }
                _ => None,
            },
            ..CjsPlan::default()
        };
        let module_scope = model.module_scope();
        let symbol_of = |name: &str| model.scope(module_scope).value(name);
        let hoisted_functions = hoisted_function_names(file);
        let ambient_names = ambient_declare_names(file);
        let type_imports = type_import_names(file, options);
        let reads = import_reads(file, options, Some(model));
        let exported_locals = exported_locals(file);
        for statement in file.statements() {
            match statement.data() {
                Statement::Import(import) => {
                    if import.type_only {
                        continue;
                    }
                    plan.is_module = true;
                    let decoded = module_specifier(file, &import.source);
                    let module = decoded.as_str();
                    // Upstream re-quotes decoded module specifiers with double
                    // quotes in every require form.
                    let quoted = quote_module_specifier(module);
                    let Some(clause) = &import.clause else {
                        if let Some(system) = plan.system.as_mut() {
                            system.dependency(&quoted);
                            continue;
                        }
                        match plan.amd.as_mut() {
                            Some(amd) if !amd.umd => amd.dependencies.push(AmdDependency {
                                specifier: quoted,
                                alias: None,
                            }),
                            Some(amd) => {
                                amd.dependencies.push(AmdDependency {
                                    specifier: quoted.clone(),
                                    alias: None,
                                });
                                plan.statement_lines
                                    .insert(statement.id(), format!("require({quoted});"));
                            }
                            None => {
                                plan.statement_lines
                                    .insert(statement.id(), format!("require({quoted});"));
                            }
                        }
                        continue;
                    };
                    let clause = match &reads {
                        Some(reads) => kept_import_clause(file, clause, reads),
                        None => Some(clause.clone()),
                    };
                    let Some(clause) = &clause else {
                        continue;
                    };
                    let interop = if plan.es_module_interop && plan.system.is_none() {
                        import_interop(file, clause)
                    } else {
                        ImportInterop::Plain
                    };
                    let declare = if options.target <= ScriptTarget::Es5 {
                        "var"
                    } else {
                        "const"
                    };
                    let namespace_alone = clause.default.is_none()
                        && matches!(clause.binding, Some(ImportBinding::Namespace(_)));
                    let local = match &clause.binding {
                        Some(ImportBinding::Namespace(name)) if namespace_alone => {
                            identifier_text(file, name)
                        }
                        _ => names.allocate(module),
                    };
                    let required = match interop {
                        ImportInterop::Star => {
                            plan.helpers.insert(HelperKind::ImportStar);
                            let helper = cjs_helper_callee(
                                plan.tslib_binding.as_deref(),
                                HelperKind::ImportStar,
                            );
                            format!("{helper}(require({quoted}))")
                        }
                        ImportInterop::Default => {
                            plan.helpers.insert(HelperKind::ImportDefault);
                            let helper = cjs_helper_callee(
                                plan.tslib_binding.as_deref(),
                                HelperKind::ImportDefault,
                            );
                            format!("{helper}(require({quoted}))")
                        }
                        ImportInterop::Plain => format!("require({quoted})"),
                    };
                    if plan.system.is_none() {
                        plan.requires
                            .push(format!("{declare} {local} = {required};"));
                        plan.require_roots.insert(local.clone());
                    } else {
                        system_module::register_import(&mut plan, statement.id(), &quoted, &local);
                    }
                    if let Some(default) = &clause.default {
                        let text = identifier_text(file, default);
                        for exported in exported_locals.get(&text).into_iter().flatten() {
                            plan.import_exports.insert(exported.clone());
                            let commonjs =
                                format!("{} = {local}.default;", exports_member(exported));
                            system_module::publish_import_reexport(
                                &mut plan,
                                exported,
                                &local,
                                Some("default"),
                                commonjs,
                            );
                        }
                        if let Some(symbol) = symbol_of(&text) {
                            system_module::mark_reexported(&mut plan, symbol);
                            plan.imports.insert(
                                symbol,
                                CjsImportRef {
                                    root: local.clone(),
                                    property: Some(String::from("default")),
                                },
                            );
                        }
                    }
                    match &clause.binding {
                        Some(ImportBinding::Namespace(name)) => {
                            let text = identifier_text(file, name);
                            let root = if namespace_alone {
                                local.clone()
                            } else {
                                if plan.system.is_none() {
                                    plan.requires.push(format!("{declare} {text} = {local};"));
                                    plan.require_roots.insert(text.clone());
                                }
                                text.clone()
                            };
                            for exported in exported_locals.get(&text).into_iter().flatten() {
                                plan.import_exports.insert(exported.clone());
                                let commonjs = format!("{} = {root};", exports_member(exported));
                                system_module::publish_import_reexport(
                                    &mut plan, exported, &root, None, commonjs,
                                );
                            }
                            if let Some(symbol) = symbol_of(&text) {
                                system_module::mark_reexported(&mut plan, symbol);
                                plan.imports.insert(
                                    symbol,
                                    CjsImportRef {
                                        root,
                                        property: None,
                                    },
                                );
                            }
                        }
                        Some(ImportBinding::Named(specifiers)) => {
                            for specifier in specifiers {
                                let specifier_id = specifier.id();
                                let specifier = specifier.data();
                                if !matches!(specifier.mode, ImportSpecifierMode::Value) {
                                    continue;
                                }
                                let property = module_export_text(file, &specifier.imported);
                                let text = identifier_text(file, &specifier.local);
                                let target = match &specifier.imported {
                                    ModuleExportName::Identifier(imported) => model
                                        .reference(imported.id())
                                        .or_else(|| model.reference(specifier_id)),
                                    _ => None,
                                };
                                let type_only = system_module::import_reexport_is_type_only(
                                    model,
                                    target,
                                    &text,
                                    &type_imports,
                                );
                                for exported in exported_locals.get(&text).into_iter().flatten() {
                                    plan.import_exports.insert(exported.clone());
                                    if type_only {
                                        continue;
                                    }
                                    let commonjs = live_export(exported, &local, &property);
                                    system_module::publish_import_reexport(
                                        &mut plan,
                                        exported,
                                        &local,
                                        Some(&property),
                                        commonjs,
                                    );
                                }
                                if let Some(symbol) = symbol_of(&text) {
                                    system_module::mark_reexported(&mut plan, symbol);
                                    plan.imports.insert(
                                        symbol,
                                        CjsImportRef {
                                            root: local.clone(),
                                            property: Some(property),
                                        },
                                    );
                                }
                            }
                        }
                        None => {}
                    }
                }
                Statement::ImportEquals(import) => {
                    plan.is_module |= !import.is_type_only
                        && matches!(import.reference, ExternalModuleReference::Require(_));
                    if let Some(amd) = plan.amd.as_mut()
                        && !import.is_type_only
                        && let ExternalModuleReference::Require(source) = &import.reference
                    {
                        let local = identifier_text(file, &import.local);
                        if reads.as_ref().is_none_or(|reads| reads.contains(&local)) {
                            amd.dependencies.push(AmdDependency {
                                specifier: quote_module_specifier(&module_specifier(file, source)),
                                alias: Some(local),
                            });
                            if !amd.umd {
                                amd.erased_imports.insert(statement.id());
                            }
                        }
                    }
                    if plan.system.is_some()
                        && !import.is_type_only
                        && let ExternalModuleReference::Require(source) = &import.reference
                    {
                        let local = identifier_text(file, &import.local);
                        let specifier = quote_module_specifier(&module_specifier(file, source));
                        system_module::register_import(
                            &mut plan,
                            statement.id(),
                            &specifier,
                            &local,
                        );
                    }
                }
                Statement::Export(export) => {
                    plan.is_module = true;
                    plan.export_assignment |= matches!(export, ExportDeclaration::Assignment(_));
                    if plan.system.is_some() {
                        system_module::plan_export(file, export, &mut names, &mut plan);
                    } else {
                        plan_cjs_reexport(
                            file,
                            export,
                            &mut names,
                            &mut plan,
                            &options.erased_imports,
                        );
                    }
                    let binds_type = |name: &str| {
                        type_imports.contains(name) || is_type_only_export(model, name)
                    };
                    plan_cjs_local_exports(
                        file,
                        export,
                        &hoisted_functions,
                        &ambient_names,
                        binds_type,
                        &mut plan,
                    );
                    if let ExportDeclaration::Named(ExportNamedDeclaration::Declaration(inner)) =
                        export
                    {
                        match inner.data() {
                            Statement::Class(class) => {
                                if let Some(name) = &class.name {
                                    plan.void_0.push(identifier_text(file, name));
                                }
                            }
                            Statement::Function(_)
                            | Statement::Interface(_)
                            | Statement::TypeAlias(_) => {}
                            Statement::ImportEquals(import) if is_qualified_alias(import) => {
                                if alias_target_bears_value(Some(model), inner) {
                                    let name = identifier_text(file, &import.local);
                                    plan.exported_variables.extend(symbol_of(&name));
                                    plan.void_0.push(name);
                                }
                            }
                            Statement::ImportEquals(ImportEqualsDeclaration {
                                is_type_only: false,
                                local,
                                reference: ExternalModuleReference::Require(source),
                                ..
                            }) => {
                                let name = identifier_text(file, local);
                                plan.exported_variables.extend(symbol_of(&name));
                                plan.requires.push(format!(
                                    "{} = require({});",
                                    exports_member(&name),
                                    quote_module_specifier(&module_specifier(file, source))
                                ));
                            }
                            Statement::Namespace(namespace) => {
                                if let NamespaceName::Identifier { name, .. } = &namespace.name
                                    && model
                                        .namespace_facts()
                                        .declaration(inner.id())
                                        .is_some_and(|plan| plan.is_value_bearing())
                                {
                                    plan.void_0.push(identifier_text(file, name));
                                }
                            }
                            _ => {
                                let names = declared_binding_names(file, inner);
                                if plan.system.is_some() {
                                    for name in &names {
                                        if let Some(symbol) = symbol_of(name) {
                                            plan.live_locals
                                                .entry(symbol)
                                                .or_default()
                                                .push(name.clone());
                                        }
                                    }
                                } else if matches!(inner.data(), Statement::Variable(declaration) if !names_anonymous_functions(declaration))
                                {
                                    plan.exported_variables
                                        .extend(names.iter().filter_map(|name| symbol_of(name)));
                                }
                                plan.void_0.extend(names);
                            }
                        }
                    }
                }
                _ => {}
            }
            if !plan.requires.is_empty() {
                let requires = std::mem::take(&mut plan.requires);
                let lines = match plan.amd.as_mut() {
                    None => requires,
                    Some(amd) if amd.umd => {
                        for line in &requires {
                            amd_module::scan_requires(line, amd);
                        }
                        requires
                    }
                    Some(amd) => requires
                        .iter()
                        .filter_map(|line| {
                            amd_module::amd_line(line, amd, |specifier| {
                                names.allocate(specifier.trim_matches('"'))
                            })
                        })
                        .collect(),
                };
                if !lines.is_empty() {
                    plan.statement_lines
                        .insert(statement.id(), lines.join("\n"));
                }
            }
        }
        plan_cjs_declared_exports(file, model, &exported_locals, &mut plan);
        // Script files keep the plan too: the marker stays off until a
        // require prelude (for example the JSX runtime) forces module form.
        let mut seen = HashSet::new();
        plan.void_0.retain(|name| seen.insert(name.clone()));
        Some(plan)
    }

    /// `exports.<exported> = <local>;`
    pub(super) fn cjs_export_assignment(
        &mut self,
        exported: &str,
        local: &str,
        range: TextRange,
    ) -> Stmt {
        let left = self.cjs_export_target(exported, range);
        let right = self.ident_expr(local);
        let assignment = self.syn_node(
            range,
            Expression::Assignment(AssignmentExpression {
                operator: AssignmentOperator::Assign,
                left,
                right: Box::new(right),
            }),
        );
        self.syn_node(
            range,
            Statement::Expression(ExpressionStatement {
                expression: Box::new(assignment),
            }),
        )
    }

    /// `exports.default = <value>;`
    pub(super) fn cjs_export_default_assignment(&mut self, range: TextRange, value: Expr) -> Stmt {
        let left = self.cjs_export_target("default", range);
        let assignment = self.syn_node(
            range,
            Expression::Assignment(AssignmentExpression {
                operator: AssignmentOperator::Assign,
                left,
                right: Box::new(value),
            }),
        );
        self.syn_node(
            range,
            Statement::Expression(ExpressionStatement {
                expression: Box::new(assignment),
            }),
        )
    }

    pub(super) fn cjs_export_target(
        &mut self,
        exported: &str,
        range: TextRange,
    ) -> AssignmentTargetNode {
        let exports_ident = self.ident("exports");
        let object = self.syn_node(range, Expression::Identifier(exports_ident));
        let property = self.named_or_computed(exported, range);
        self.syn_node(
            range,
            AssignmentTarget::Member(AssignmentMemberTarget {
                object: Box::new(object),
                property,
            }),
        )
    }

    /// Replaces `export <declaration>` with assignments around the
    /// declaration. A function's assignment is hoisted into the prelude;
    /// classes and variables receive the `void 0` preamble instead.
    pub(super) fn cjs_export_declaration(&mut self, range: TextRange, inner: &Stmt) -> Vec<Stmt> {
        match inner.data() {
            Statement::Function(_) => self.rewrite_statement(inner),
            Statement::Class(class) => {
                let Some(name) = class
                    .name
                    .as_ref()
                    .map(|ident| self.token_text(ident.data().token()).to_owned())
                else {
                    return self.rewrite_statement(inner);
                };
                if let Some(statements) = self.lower_legacy_decorated_class(
                    range,
                    inner.range(),
                    class,
                    ExportWrapper::Named,
                ) {
                    return statements;
                }
                let mut out = self.rewrite_statement(inner);
                out.push(self.cjs_export_assignment(&name, &name, range));
                out
            }
            Statement::Variable(declaration) if !names_anonymous_functions(declaration) => self
                .namespace_export_variables(
                    declaration,
                    ExportSink::Container(String::from("exports")),
                    range,
                ),
            _ => {
                let names = declared_binding_names(self.file, inner);
                let mut out = self.rewrite_statement(inner);
                for name in &names {
                    out.push(self.cjs_export_assignment(name, name, range));
                }
                out
            }
        }
    }

    /// `export default class C {}` / anonymous `default_1` renaming.
    pub(super) fn cjs_default_class(
        &mut self,
        range: TextRange,
        class: &ClassDeclaration,
    ) -> Vec<Stmt> {
        let (class, name) = match &class.name {
            Some(ident) => (
                class.clone(),
                self.token_text(ident.data().token()).to_owned(),
            ),
            None => {
                let ident = self.ident("default_1");
                let mut renamed = class.clone();
                renamed.name = Some(ident);
                (renamed, String::from("default_1"))
            }
        };
        if let Some(statements) =
            self.lower_legacy_decorated_class(range, range, &class, ExportWrapper::Default)
        {
            return statements;
        }
        let statement = self.syn_node(range, Statement::Class(class));
        let mut out = self.rewrite_statement(&statement);
        let default_value = self.ident_expr(&name);
        out.push(self.cjs_export_default_assignment(range, default_value));
        out
    }

    /// `export { a, b as c };` becomes one assignment per specifier.
    pub(super) fn cjs_export_specifiers(
        &mut self,
        specifiers: &[ExportSpecifierNode],
    ) -> Vec<Stmt> {
        let mut out = Vec::new();
        for specifier in specifiers {
            let specifier = specifier.data();
            if matches!(specifier.mode, ExportSpecifierMode::TypeOnly) {
                continue;
            }
            let local_range = match &specifier.local {
                ModuleExportName::Identifier(local) => local.range(),
                _ => continue,
            };
            let ModuleExportName::Identifier(local) = &specifier.local else {
                continue;
            };
            let local = self.token_text(local.data().token()).to_owned();
            let exported = module_export_text(self.file, &specifier.exported);
            if self.exports_only_a_type(&local) {
                continue;
            }
            let published = self.cjs.as_ref().is_some_and(|plan| {
                plan.import_exports.contains(&exported)
                    || plan.published_locals.contains(&exported)
                    || plan
                        .hoisted_exports
                        .iter()
                        .any(|(name, value)| *name == exported && *value == local)
            });
            if published {
                continue;
            }
            let value = self.cjs_local_value(&local, local_range);
            let left = self.cjs_export_target(&exported, local_range);
            let assignment = self.syn_node(
                local_range,
                Expression::Assignment(AssignmentExpression {
                    operator: AssignmentOperator::Assign,
                    left,
                    right: Box::new(value),
                }),
            );
            out.push(self.syn_node(
                local_range,
                Statement::Expression(ExpressionStatement {
                    expression: Box::new(assignment),
                }),
            ));
        }
        out
    }

    /// An ES import keeps only the bindings something reads as a value, and
    /// goes away with the last one: naming a type would fail at load.
    pub(super) fn rewrite_esm_import(
        &mut self,
        statement: &Stmt,
        import: &ImportDeclaration,
    ) -> Vec<Stmt> {
        let (Some(reads), Some(clause), false) =
            (&self.import_reads, &import.clause, import.type_only)
        else {
            return vec![statement.clone()];
        };
        let Some(kept) = kept_import_clause(self.file, clause, reads) else {
            return Vec::new();
        };
        if kept == *clause {
            return vec![statement.clone()];
        }
        vec![self.node(
            statement.range(),
            Statement::Import(ImportDeclaration {
                clause: Some(kept),
                ..import.clone()
            }),
        )]
    }

    pub(super) fn exports_only_a_type(&self, local: &str) -> bool {
        self.type_imports.contains(local)
            || self
                .model
                .is_some_and(|model| is_type_only_export(model, local))
    }

    /// `export { I }` of an interface or alias has no runtime form, so an ES
    /// module must not name it, and a re-export with nothing left goes away.
    pub(super) fn rewrite_esm_export_specifiers(
        &mut self,
        statement: &Stmt,
        specifiers: &[ExportSpecifierNode],
        source: &Option<StringLiteralNode>,
    ) -> Vec<Stmt> {
        let module = source
            .as_ref()
            .map(|source| module_specifier(self.file, source));
        let kept: Vec<ExportSpecifierNode> = specifiers
            .iter()
            .filter(|specifier| match (&module, &specifier.data().local) {
                (Some(module), _) => reexport_survives(
                    self.file,
                    specifier.data(),
                    module,
                    &self.options.erased_imports,
                ),
                (None, ModuleExportName::Identifier(local)) => {
                    !self.exports_only_a_type(self.token_text(local.data().token()))
                }
                (None, _) => true,
            })
            .cloned()
            .collect();
        if kept.len() == specifiers.len() {
            return vec![statement.clone()];
        }
        if kept.is_empty() && module.is_some() {
            return Vec::new();
        }
        let Statement::Export(ExportDeclaration::Named(ExportNamedDeclaration::Specifiers {
            attributes,
            ..
        })) = statement.data()
        else {
            return vec![statement.clone()];
        };
        vec![self.node(
            statement.range(),
            Statement::Export(ExportDeclaration::Named(
                ExportNamedDeclaration::Specifiers {
                    type_only: false,
                    specifiers: kept,
                    source: source.clone(),
                    attributes: attributes.clone(),
                },
            )),
        )]
    }

    /// What a module-scope name reads under CommonJS, where an exported
    /// variable lives on `exports` and an import on its required module.
    pub(super) fn cjs_local_value(&mut self, local: &str, range: TextRange) -> Expr {
        let symbol = self
            .model
            .and_then(|model| model.scope(model.module_scope()).value(local));
        let reference = symbol.and_then(|symbol| {
            let plan = self.cjs.as_ref()?;
            if plan.exported_variables.contains(&symbol) {
                return Some(("exports".to_owned(), Some(local.to_owned())));
            }
            let import = plan.imports.get(&symbol)?;
            Some((import.root.clone(), import.property.clone()))
        });
        match reference {
            Some((root, Some(property))) => self.namespace_member(&root, &property, range),
            Some((root, None)) => self.ident_expr(&root),
            None => self.ident_expr(local),
        }
    }

    /// Declared value names of a statement, via the rewrite text.
    pub(super) fn rewrite_export_named_declaration(
        &mut self,
        statement: &Stmt,
        inner: &Stmt,
    ) -> Vec<Stmt> {
        if self
            .cjs
            .as_ref()
            .is_some_and(|plan| plan.statement_lines.contains_key(&statement.id()))
        {
            return self.cjs_statement_lines(statement);
        }
        if self.system_active() {
            return self.system_export_declaration(statement, inner);
        }
        let binding = if self.cjs.is_some() {
            ContainerBinding::CommonJs
        } else {
            ContainerBinding::Export
        };
        match inner.data() {
            Statement::Namespace(namespace) => {
                return self.lower_namespace(inner, namespace, binding, statement.range());
            }
            Statement::Enum(declaration) if declaration.is_const => return Vec::new(),
            Statement::Enum(declaration) => {
                return self.lower_enum(inner, declaration, binding, statement.range());
            }
            Statement::ImportEquals(import) if is_qualified_alias(import) => {
                return self.lower_exported_alias(inner, import, binding, statement.range());
            }
            Statement::ImportEquals(import) if self.node_esm_require(import) => {
                return self.lower_exported_node_require(inner, import);
            }
            _ => {}
        }
        if self.cjs.is_some() {
            return self.cjs_export_declaration(statement.range(), inner);
        }
        match inner.data() {
            Statement::Class(class) => self.rewrite_named_export_class(statement, inner, class),
            _ => self
                .rewrite_statement(inner)
                .into_iter()
                .map(|inner| {
                    self.node(
                        statement.range(),
                        Statement::Export(ExportDeclaration::Named(
                            ExportNamedDeclaration::Declaration(Box::new(inner)),
                        )),
                    )
                })
                .collect(),
        }
    }
    /// `export default function f() {}` / anonymous `default_1` renaming.
    pub(super) fn cjs_default_function(
        &mut self,
        range: TextRange,
        function: &FunctionLike,
    ) -> Vec<Stmt> {
        let mut function = function.clone();
        if function.name.is_none() {
            function.name = Some(self.ident("default_1"));
        }
        let function = self.rewrite_function_like(&function, range);
        vec![self.node(range, Statement::Function(FunctionDeclaration { function }))]
    }

    pub(super) fn is_const_enum_use(&self, reference: NodeId) -> bool {
        self.model
            .is_some_and(|model| model.enum_facts().const_use(reference).is_some())
    }

    /// Whether a use resolved to a binding that lives only on `exports`.
    pub(super) fn cjs_reads_exported_variable(&self, reference: NodeId) -> bool {
        self.cjs.as_ref().is_some_and(|plan| {
            self.model
                .and_then(|model| model.reference(reference))
                .is_some_and(|symbol| plan.exported_variables.contains(&symbol))
        })
    }

    /// Rewrites a resolved import reference to its CommonJS member form.
    pub(super) fn cjs_identifier_replacement(&mut self, expression: &Expr) -> Option<Expr> {
        let (root, property) = {
            let plan = self.cjs.as_ref()?;
            let symbol = self.model?.reference(expression.id())?;
            let reference = plan.imports.get(&symbol)?;
            (reference.root.clone(), reference.property.clone())
        };
        let range = expression.range();
        let root_ident = self.ident(&root);
        let object = self.node(range, Expression::Identifier(root_ident));
        let Some(property) = property else {
            return Some(object);
        };
        let property = self.named_or_computed(&property, range);
        Some(self.node(
            range,
            Expression::Member(MemberExpression {
                object: Box::new(object),
                property,
                optional: false,
            }),
        ))
    }

    /// Whether a call's original callee identifier maps to an imported
    /// binding, so the rewritten member call becomes `(0, m.p)(...)`. A System
    /// module calls the member directly.
    pub(super) fn cjs_call_needs_safe_wrap(&self, original_callee: &Expr) -> bool {
        let Some(plan) = self.cjs.as_ref().filter(|plan| plan.system.is_none()) else {
            return false;
        };
        let Expression::Identifier(ident) = original_callee.data() else {
            return false;
        };
        let Some(symbol) = self.model.and_then(|model| model.reference(ident.id())) else {
            return false;
        };
        if plan.exported_variables.contains(&symbol) {
            return true;
        }
        plan.imports
            .get(&symbol)
            .is_some_and(|reference| reference.property.is_some())
    }

    pub(super) fn cjs_wrap_callee(&mut self, callee: Expr) -> Expr {
        let range = callee.range();
        let zero = self.number_expr("0");
        self.node(
            range,
            Expression::Sequence(SequenceExpression {
                expressions: vec![zero, callee],
            }),
        )
    }

    /// `import("m")` under CommonJS: a promise resolved on the next turn that
    /// requires the module, wrapped by `__importStar` when interop is on.
    pub(super) fn lower_commonjs_dynamic_import(
        &mut self,
        range: TextRange,
        source: &Expr,
    ) -> Option<Expr> {
        let plan = self.cjs.as_ref()?;
        let interop = plan.es_module_interop;
        if plan.amd.is_some()
            || self.options.node_module_mode
            || self.options.target < ScriptTarget::Es2015
            || !matches!(source.data(), Expression::Literal(Literal::String(_)))
        {
            return None;
        }
        let require = self.ident_expr("require");
        let required = self.call_expression(range, require, vec![source.clone()]);
        let body = if interop {
            let star = self.helper_ident(HelperKind::ImportStar);
            self.call_expression(range, star, vec![required])
        } else {
            required
        };
        let continuation = self.node(
            range,
            Expression::Arrow(ArrowFunction {
                is_async: false,
                type_parameters: None,
                parameters: Vec::new(),
                return_type: None,
                body: FunctionBody::Expression(Box::new(body)),
            }),
        );
        let promise = self.ident_expr("Promise");
        let resolve = self.member_access(promise, "resolve", range);
        let resolved = self.call_expression(range, resolve, Vec::new());
        let then = self.member_access(resolved, "then", range);
        Some(self.call_expression(range, then, vec![continuation]))
    }

    pub(super) fn call_expression(
        &mut self,
        range: TextRange,
        callee: Expr,
        arguments: Vec<Expr>,
    ) -> Expr {
        self.node(
            range,
            Expression::Call(CallExpression {
                callee: Box::new(callee),
                optional: false,
                type_arguments: None,
                arguments: arguments
                    .into_iter()
                    .map(|argument| CallArgument::Expression(Box::new(argument)))
                    .collect(),
            }),
        )
    }

    /// The AMD, UMD, or System factory around the module body.
    pub(super) fn module_wrapper<'b>(
        &self,
        file: &SourceFile,
        options: &TransformOptions,
        inner: String,
        hoisted: &'b [Stmt],
    ) -> Option<ModuleWrapper<'b>> {
        if let Some(system) = self.cjs.as_ref().and_then(|plan| plan.system.as_ref()) {
            let reserved = authored_identifiers(file, file.source_text().as_str());
            return Some(system.wrapper(&reserved, hoisted));
        }
        let amd = self.cjs.as_ref()?.amd.as_ref()?;
        let directives = amd_module::source_directives(file.source_text().as_str());
        let indent = " ".repeat(usize::from(options.indent_width));
        Some(amd.wrapper(&directives, inner, &indent, options.newline.as_str()))
    }

    /// The `__esModule` marker plus the `void 0` export preamble.
    pub(super) fn cjs_marker_prelude(&self, force_module: bool) -> String {
        let Some(plan) = &self.cjs else {
            return String::new();
        };
        if !(plan.is_module || force_module) || plan.system.is_some() {
            return String::new();
        }
        let mut prelude = if plan.export_assignment {
            String::new()
        } else {
            String::from("Object.defineProperty(exports, \"__esModule\", { value: true });\n")
        };
        for chunk in plan.void_0.chunks(VOID_0_EXPORTS_PER_STATEMENT) {
            let members: Vec<String> = chunk
                .iter()
                .rev()
                .map(|name| exports_member(name))
                .collect();
            prelude.push_str(&members.join(" = "));
            prelude.push_str(" = void 0;\n");
        }
        for (exported, local) in &plan.hoisted_exports {
            prelude.push_str(&format!("{} = {local};\n", exports_member(exported)));
        }
        if let Some(amd) = &plan.amd {
            for line in &amd.interop {
                prelude.push_str(line);
                prelude.push('\n');
            }
        }
        prelude
    }

    /// `.name`, or `["a b"]` for a name that is no identifier.
    pub(super) fn named_or_computed(&mut self, name: &str, range: TextRange) -> MemberProperty {
        if is_identifier_name(name) {
            return MemberProperty::Named(self.ident(name));
        }
        let quoted = quote_string(name);
        let literal = self.string_literal(&quoted[1..quoted.len() - 1]);
        let key = self.syn_node(range, Expression::Literal(Literal::String(literal)));
        MemberProperty::Computed(Box::new(key))
    }

    /// `module.exports = value;`, which `export =` means under CommonJS.
    pub(super) fn cjs_export_assignment_statement(
        &mut self,
        range: TextRange,
        value: &Expr,
    ) -> Stmt {
        let value = self.rewrite_expr(value);
        if self.cjs.as_ref().is_some_and(|plan| plan.amd.is_some()) {
            return self.syn_node(
                range,
                Statement::Return(ReturnStatement {
                    argument: Some(Box::new(value)),
                }),
            );
        }
        let module = self.ident("module");
        let object = self.syn_node(range, Expression::Identifier(module));
        let property = MemberProperty::Named(self.ident("exports"));
        let left = self.syn_node(
            range,
            AssignmentTarget::Member(AssignmentMemberTarget {
                object: Box::new(object),
                property,
            }),
        );
        let assignment = self.syn_node(
            range,
            Expression::Assignment(AssignmentExpression {
                operator: AssignmentOperator::Assign,
                left,
                right: Box::new(value),
            }),
        );
        self.syn_node(
            range,
            Statement::Expression(ExpressionStatement {
                expression: Box::new(assignment),
            }),
        )
    }
}
