use super::*;
/// Controls deterministic project-reference traversal.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ProjectBuildOptions {
    pub force: bool,
    pub stop_on_error: bool,
}

impl Default for ProjectBuildOptions {
    fn default() -> Self {
        Self {
            force: false,
            stop_on_error: true,
        }
    }
}

/// One dependency-first project result in a build report.
#[derive(Clone, Debug)]
pub struct ProjectBuildEntry {
    pub config_path: PathBuf,
    pub result: ProjectCompileResult,
}

/// Canonical reference-build report.
#[derive(Clone, Debug, Default)]
pub struct ProjectBuildReport {
    pub projects: Vec<ProjectBuildEntry>,
    pub blocked: Arc<[PathBuf]>,
}

/// Compiles a reference closure in deterministic dependency-first order.
pub fn compile_project_references<F: FileSystem + Clone>(
    root: &ProjectRoot,
    initial_config_paths: &[PathBuf],
    cwd: &Path,
    options: ProjectBuildOptions,
    fs: &F,
) -> Result<ProjectBuildReport, ProjectCompileError> {
    let (_, graph) = load_reference_closure(root, initial_config_paths, fs)?;
    let order = graph
        .topological_order()
        .map_err(|error| ProjectCompileError::Reference(Arc::from([error])))?;
    let mut signatures = BTreeMap::new();
    let mut projects = Vec::new();
    let mut blocked = Vec::new();
    let mut failed = false;
    for config_path in order {
        if failed && options.stop_on_error {
            blocked.push(config_path);
            continue;
        }
        let project = EffectiveProject::load(
            &ProjectLoadRequest {
                config_path: Some(config_path.clone()),
                cwd: cwd.to_path_buf(),
                overrides: ProjectOptionOverrides::default(),
                allow_missing_config: false,
                source_files: None,
            },
            fs,
        )?;
        let upstream_signatures = graph
            .node(&config_path)
            .into_iter()
            .flat_map(|node| node.references.iter())
            .filter_map(|reference| {
                signatures
                    .get(reference.path())
                    .cloned()
                    .map(|signature| (reference.path().to_path_buf(), signature))
            })
            .collect();
        let result = compile_project(
            &project,
            &ProjectCompileOptions {
                emit: true,
                force: options.force,
                upstream_signatures,
            },
            fs,
        )?;
        failed = result
            .diagnostics
            .iter()
            .any(|diagnostic| !diagnostic.is_warning());
        if let Some((_, info)) = &result.build_info {
            signatures.insert(config_path.clone(), Arc::clone(&info.signature));
        }
        projects.push(ProjectBuildEntry {
            config_path,
            result,
        });
    }
    Ok(ProjectBuildReport {
        projects,
        blocked: blocked.into(),
    })
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum MaterializeError {
    FilesListEmpty {
        config_path: PathBuf,
    },
    NoInputs {
        config_path: PathBuf,
        include: Arc<[Arc<str>]>,
        exclude: Arc<[Arc<str>]>,
    },
    MissingFiles {
        config_path: PathBuf,
        paths: Arc<[PathBuf]>,
    },
    Path(PathError),
    FileSystem(FileSystemError),
}

impl fmt::Display for MaterializeError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::FilesListEmpty { config_path } => write!(
                formatter,
                "TS18002: The 'files' list in config file '{}' is empty.",
                slash_text(config_path)
            ),
            Self::NoInputs {
                config_path,
                include,
                exclude,
            } => write!(
                formatter,
                "TS18003: No inputs were found in config file '{}'. Specified 'include' paths were '{:?}' and 'exclude' paths were '{:?}'.",
                slash_text(config_path),
                include,
                exclude
            ),
            Self::MissingFiles { config_path, paths } => write!(
                formatter,
                "config file '{}' names missing input files: {}",
                config_path.display(),
                paths
                    .iter()
                    .map(|path| path.display().to_string())
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
            Self::Path(error) => error.fmt(formatter),
            Self::FileSystem(error) => error.fmt(formatter),
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ProjectCompileError {
    ConfigNotFound { path: PathBuf },
    Config(TsConfigError),
    Materialize(MaterializeError),
    Reference(Arc<[ReferenceError]>),
    Load(Arc<str>),
    Emit(Arc<str>),
    Output(OutputMapError),
    UnsupportedOption { option: &'static str },
    Path(PathError),
    FileSystem(FileSystemError),
}

impl fmt::Display for ProjectCompileError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ConfigNotFound { path } => {
                write!(formatter, "project config not found: {}", path.display())
            }
            Self::Config(error) => error.fmt(formatter),
            Self::Materialize(error) => error.fmt(formatter),
            Self::Reference(errors) => {
                for (index, error) in errors.iter().enumerate() {
                    if index != 0 {
                        formatter.write_str("; ")?;
                    }
                    error.fmt(formatter)?;
                }
                Ok(())
            }
            Self::Load(message) => formatter.write_str(message),
            Self::Emit(message) => write!(formatter, "project emit failed: {message}"),
            Self::Output(error) => error.fmt(formatter),
            Self::UnsupportedOption { option } => {
                write!(
                    formatter,
                    "compiler option '{option}' is unsupported for project compilation"
                )
            }
            Self::Path(error) => error.fmt(formatter),
            Self::FileSystem(error) => error.fmt(formatter),
        }
    }
}

impl std::error::Error for ProjectCompileError {}

impl From<MaterializeError> for ProjectCompileError {
    fn from(error: MaterializeError) -> Self {
        Self::Materialize(error)
    }
}

#[derive(Default)]
pub(super) struct ConfigPathOrigins {
    pub(super) include: Option<PatternSource>,
    pub(super) exclude: Option<PatternSource>,
    pub(super) paths: Option<PathBuf>,
}

pub(super) struct PatternSource {
    pub(super) directory: PathBuf,
    pub(super) values: Arc<[Arc<str>]>,
}

impl ConfigPathOrigins {
    pub(super) fn capture(&mut self, raw: &JsonObject, config_path: &Path) {
        let Some(directory) = config_path.parent() else {
            return;
        };
        if let Some(values) = raw_pattern_list(raw, "include") {
            self.include = Some(PatternSource {
                directory: directory.to_path_buf(),
                values,
            });
        }
        if let Some(values) = raw_pattern_list(raw, "exclude") {
            self.exclude = Some(PatternSource {
                directory: directory.to_path_buf(),
                values,
            });
        }
        if raw
            .get("compilerOptions")
            .and_then(JsonValue::as_object)
            .is_some_and(|options| options.get("paths").is_some())
        {
            self.paths = Some(directory.to_path_buf());
        }
    }
}

pub(super) fn raw_pattern_list(raw: &JsonObject, name: &str) -> Option<Arc<[Arc<str>]>> {
    raw.get(name).and_then(JsonValue::as_array).map(|values| {
        Arc::from(
            values
                .iter()
                .filter_map(JsonValue::as_str)
                .map(Arc::<str>::from)
                .collect::<Vec<_>>(),
        )
    })
}

pub(super) fn load_merged_raw(
    root: &ProjectRoot,
    config_path: &Path,
    source: &str,
    fs: &dyn FileSystem,
) -> Result<(JsonObject, ConfigPathOrigins, Arc<str>), ProjectCompileError> {
    let chain = resolve_extends(
        root,
        config_path,
        source,
        &|path| fs.read(path).ok().map(Arc::from),
        128,
    )
    .map_err(ProjectCompileError::Config)?;
    let derived = parse_object(source).map_err(ProjectCompileError::Config)?;
    let (merged, patterns) = merge_config_layers(root, &chain, config_path, &derived)?;
    Ok((merged, patterns, Arc::from(source)))
}

pub(super) fn parse_object(source: &str) -> Result<JsonObject, TsConfigError> {
    let value = crate::project::parse_jsonc(source).map_err(TsConfigError::from)?;
    value
        .as_object()
        .cloned()
        .ok_or_else(|| crate::project::tsconfig::TsConfigDiagnostic::RootNotObject.into())
}

pub(super) fn merge_config_layers(
    root: &ProjectRoot,
    chain: &[ResolvedExtends],
    derived_path: &Path,
    derived_raw: &JsonObject,
) -> Result<(JsonObject, ConfigPathOrigins), ProjectCompileError> {
    let mut merged = JsonObject::from_entries(Vec::new());
    let mut patterns = ConfigPathOrigins::default();
    for layer in chain {
        let raw = parse_object(layer.source()).map_err(ProjectCompileError::Config)?;
        patterns.capture(&raw, layer.path());
        let rewritten = rewrite_layer_paths(root, layer.path(), &raw, false)?;
        merged = merge_objects(&merged, &rewritten);
    }
    patterns.capture(derived_raw, derived_path);
    let rewritten = rewrite_layer_paths(root, derived_path, derived_raw, true)?;
    Ok((merge_objects(&merged, &rewritten), patterns))
}

pub(super) fn merge_objects(base: &JsonObject, derived: &JsonObject) -> JsonObject {
    let mut entries = base.entries().to_vec();
    for (key, value) in derived.entries() {
        let value = if key.as_ref() == "compilerOptions" {
            match (
                entries
                    .iter()
                    .find(|(candidate, _)| candidate.as_ref() == key.as_ref())
                    .and_then(|(_, value)| value.as_object()),
                value.as_object(),
            ) {
                (Some(base), Some(derived)) => JsonValue::Object(merge_objects(base, derived)),
                _ => value.clone(),
            }
        } else {
            value.clone()
        };
        set_entry(&mut entries, key, value);
    }
    JsonObject::from_entries(entries)
}

pub(super) fn rewrite_layer_paths(
    root: &ProjectRoot,
    config_path: &Path,
    raw: &JsonObject,
    keep_references: bool,
) -> Result<JsonObject, ProjectCompileError> {
    let directory = config_path.parent().ok_or_else(|| {
        ProjectCompileError::Path(PathError::PathHasNoParent {
            path: config_path.to_path_buf(),
        })
    });
    let directory = directory?;
    let mut entries = raw.entries().to_vec();
    for field in ["files", "include", "exclude"] {
        if let Some(value) = raw.get(field) {
            set_named_entry(
                &mut entries,
                field,
                rewrite_string_array(root, directory, value)?,
            );
        }
    }
    match (keep_references, raw.get("references")) {
        (true, Some(value)) => {
            set_named_entry(
                &mut entries,
                "references",
                rewrite_references(root, directory, value)?,
            );
        }
        (true, None) => {}
        (false, _) => {
            entries.retain(|(key, _)| key.as_ref() != "references");
        }
    }
    if let Some(value) = raw.get("compilerOptions") {
        let compiler = value.as_object().ok_or_else(|| {
            ProjectCompileError::Config(
                TsConfigError::from(crate::project::ConfigError::InvalidField {
                    field: Arc::from("compilerOptions"),
                    expected: "an object",
                })
                .with_config_path(config_path),
            )
        })?;
        let rewritten = rewrite_compiler_paths(root, directory, compiler)?;
        set_named_entry(
            &mut entries,
            "compilerOptions",
            JsonValue::Object(rewritten),
        );
    }
    Ok(JsonObject::from_entries(entries))
}

pub(super) fn rewrite_compiler_paths(
    root: &ProjectRoot,
    directory: &Path,
    compiler: &JsonObject,
) -> Result<JsonObject, ProjectCompileError> {
    let mut entries = compiler.entries().to_vec();
    if let Some(value) = compiler.get("baseUrl")
        && !matches!(value, JsonValue::Null)
    {
        let value = value
            .as_str()
            .ok_or_else(|| invalid_config_field("baseUrl"))?;
        let path = root.resolve_output_from(directory, value);
        set_named_entry(
            &mut entries,
            "baseUrl",
            JsonValue::String(path_to_arc(&path)),
        );
    }
    for field in [
        "rootDir",
        "outDir",
        "declarationDir",
        "outFile",
        "tsBuildInfoFile",
    ] {
        if let Some(value) = compiler.get(field) {
            set_named_entry(
                &mut entries,
                field,
                rewrite_path_value(root, directory, value, field)?,
            );
        }
    }
    for field in ["mapRoot", "sourceRoot"] {
        if let Some(value) = compiler.get(field) {
            let value = value.as_str().ok_or_else(|| invalid_config_field(field))?;
            set_named_entry(&mut entries, field, JsonValue::String(Arc::from(value)));
        }
    }
    if let Some(value) = compiler.get("typeRoots") {
        set_named_entry(
            &mut entries,
            "typeRoots",
            rewrite_string_array(root, directory, value)?,
        );
    }
    if let Some(value) = compiler.get("paths") {
        let mappings = value
            .as_object()
            .ok_or_else(|| invalid_config_field("paths"))?;
        let mut rewritten = Vec::with_capacity(mappings.entries().len());
        for (pattern, targets) in mappings.entries() {
            rewritten.push((
                Arc::clone(pattern),
                rewrite_string_array(root, directory, targets)?,
            ));
        }
        set_named_entry(
            &mut entries,
            "paths",
            JsonValue::Object(JsonObject::from_entries(rewritten)),
        );
    }
    Ok(JsonObject::from_entries(entries))
}

pub(super) fn invalid_config_field(field: &'static str) -> ProjectCompileError {
    ProjectCompileError::Config(
        crate::project::ConfigError::InvalidField {
            field: Arc::from(field),
            expected: "a path string",
        }
        .into(),
    )
}

pub(super) fn rewrite_path_value(
    root: &ProjectRoot,
    directory: &Path,
    value: &JsonValue,
    field: &'static str,
) -> Result<JsonValue, ProjectCompileError> {
    let value = value.as_str().ok_or_else(|| invalid_config_field(field))?;
    let path = root
        .resolve_from(directory, value)
        .map_err(ProjectCompileError::Path)?;
    Ok(JsonValue::String(path_to_arc(&path)))
}

pub(super) fn rewrite_string_array(
    root: &ProjectRoot,
    directory: &Path,
    value: &JsonValue,
) -> Result<JsonValue, ProjectCompileError> {
    let values = value
        .as_array()
        .ok_or_else(|| invalid_config_field("path list"))?;
    let mut rewritten = Vec::with_capacity(values.len());
    for value in values {
        let value = value
            .as_str()
            .ok_or_else(|| invalid_config_field("path list"))?;
        let path = root
            .resolve_from(directory, value)
            .map_err(ProjectCompileError::Path)?;
        rewritten.push(JsonValue::String(path_to_arc(&path)));
    }
    Ok(JsonValue::Array(Arc::from(rewritten)))
}

pub(super) fn rewrite_references(
    root: &ProjectRoot,
    directory: &Path,
    value: &JsonValue,
) -> Result<JsonValue, ProjectCompileError> {
    let references = value
        .as_array()
        .ok_or_else(|| invalid_config_field("references"))?;
    let mut rewritten = Vec::with_capacity(references.len());
    for reference in references {
        let object = reference
            .as_object()
            .ok_or_else(|| invalid_config_field("references"))?;
        let mut entries = object.entries().to_vec();
        if let Some(path) = object.get("path") {
            set_named_entry(
                &mut entries,
                "path",
                rewrite_path_value(root, directory, path, "references.path")?,
            );
        }
        rewritten.push(JsonValue::Object(JsonObject::from_entries(entries)));
    }
    Ok(JsonValue::Array(Arc::from(rewritten)))
}

pub(super) fn apply_overrides(
    root: &ProjectRoot,
    cwd: &Path,
    raw: JsonObject,
    overrides: &ProjectOptionOverrides,
) -> Result<JsonObject, ProjectCompileError> {
    let mut top = raw.entries().to_vec();
    let mut compiler = raw
        .get("compilerOptions")
        .and_then(JsonValue::as_object)
        .map_or_else(Vec::new, |object| object.entries().to_vec());
    for (key, value) in [
        ("noEmit", overrides.no_emit),
        ("noEmitOnError", overrides.no_emit_on_error),
        ("declaration", overrides.declaration),
        ("declarationMap", overrides.declaration_map),
        ("sourceMap", overrides.source_map),
        ("inlineSourceMap", overrides.inline_source_map),
        ("inlineSources", overrides.inline_sources),
        ("strict", overrides.strict),
        ("noImplicitAny", overrides.no_implicit_any),
        ("strictNullChecks", overrides.strict_null_checks),
        (
            "strictPropertyInitialization",
            overrides.strict_property_initialization,
        ),
        ("allowJs", overrides.allow_js),
        ("checkJs", overrides.check_js),
        ("alwaysStrict", overrides.always_strict),
        ("emitDeclarationOnly", overrides.emit_declaration_only),
        ("incremental", overrides.incremental),
        ("composite", overrides.composite),
        ("esModuleInterop", overrides.es_module_interop),
        ("isolatedModules", overrides.isolated_modules),
        ("verbatimModuleSyntax", overrides.verbatim_module_syntax),
        ("traceResolution", overrides.trace_resolution),
        ("importHelpers", overrides.import_helpers),
        ("resolveJsonModule", overrides.resolve_json_module),
    ] {
        if let Some(value) = value {
            set_named_entry(&mut compiler, key, JsonValue::Bool(value));
        }
    }
    for (key, value) in [
        ("outDir", overrides.out_dir.as_deref()),
        ("rootDir", overrides.root_dir.as_deref()),
        ("outFile", overrides.out_file.as_deref()),
        ("tsBuildInfoFile", overrides.ts_build_info_file.as_deref()),
        ("declarationDir", overrides.declaration_dir.as_deref()),
    ] {
        if let Some(value) = value {
            let value = root
                .resolve_from(cwd, value)
                .map_err(ProjectCompileError::Path)?;
            set_named_entry(&mut compiler, key, JsonValue::String(path_to_arc(&value)));
        }
    }
    if let Some(base_url) = &overrides.base_url {
        let value = match base_url {
            Some(path) => JsonValue::String(path_to_arc(&root.resolve_output_from(cwd, path))),
            None => JsonValue::Null,
        };
        set_named_entry(&mut compiler, "baseUrl", value);
    }
    compiler.retain(|(key, value)| key.as_ref() != "baseUrl" || !matches!(value, JsonValue::Null));
    for (key, value) in [
        ("mapRoot", overrides.map_root.as_deref()),
        ("sourceRoot", overrides.source_root.as_deref()),
        ("jsx", overrides.jsx.as_deref()),
        ("target", overrides.target.as_deref()),
        ("module", overrides.module.as_deref()),
        ("moduleResolution", overrides.module_resolution.as_deref()),
        ("moduleDetection", overrides.module_detection.as_deref()),
        ("newLine", overrides.new_line.as_deref()),
        ("jsxFactory", overrides.jsx_factory.as_deref()),
        (
            "jsxFragmentFactory",
            overrides.jsx_fragment_factory.as_deref(),
        ),
        ("jsxImportSource", overrides.jsx_import_source.as_deref()),
    ] {
        if let Some(value) = value {
            set_named_entry(&mut compiler, key, JsonValue::String(Arc::from(value)));
        }
    }
    if let Some(lib) = &overrides.lib {
        let entries: Vec<JsonValue> = lib
            .iter()
            .map(|item| JsonValue::String(Arc::from(item.as_str())))
            .collect();
        set_named_entry(&mut compiler, "lib", JsonValue::Array(Arc::from(entries)));
    }
    if !compiler.is_empty() || raw.get("compilerOptions").is_some() {
        set_named_entry(
            &mut top,
            "compilerOptions",
            JsonValue::Object(JsonObject::from_entries(compiler)),
        );
    }
    Ok(JsonObject::from_entries(top))
}

pub(super) fn normalize_composite_options(raw: JsonObject) -> JsonObject {
    let Some(options) = raw.get("compilerOptions").and_then(JsonValue::as_object) else {
        return raw;
    };
    if options.get("composite").and_then(JsonValue::as_bool) != Some(true) {
        return raw;
    }
    let mut compiler = options.entries().to_vec();
    for key in ["declaration", "incremental"] {
        if options.get(key).is_none() {
            set_named_entry(&mut compiler, key, JsonValue::Bool(true));
        }
    }
    let mut top = raw.entries().to_vec();
    set_named_entry(
        &mut top,
        "compilerOptions",
        JsonValue::Object(JsonObject::from_entries(compiler)),
    );
    JsonObject::from_entries(top)
}

pub(super) fn set_entry(
    entries: &mut Vec<(Arc<str>, JsonValue)>,
    key: &Arc<str>,
    value: JsonValue,
) {
    if let Some((_, current)) = entries
        .iter_mut()
        .find(|(candidate, _)| candidate.as_ref() == key.as_ref())
    {
        *current = value;
    } else {
        entries.push((Arc::clone(key), value));
    }
}

pub(super) fn set_named_entry(
    entries: &mut Vec<(Arc<str>, JsonValue)>,
    key: &'static str,
    value: JsonValue,
) {
    let key = Arc::<str>::from(key);
    set_entry(entries, &key, value);
}

pub(super) fn path_to_arc(path: &Path) -> Arc<str> {
    Arc::from(path.to_string_lossy().as_ref())
}

pub(super) fn materialize_explicit_sources(
    root: &ProjectRoot,
    paths: &[PathBuf],
) -> Result<Arc<[PathBuf]>, MaterializeError> {
    let mut sources = BTreeSet::new();
    for path in paths {
        let path = root.resolve(path).map_err(MaterializeError::Path)?;
        sources.insert(path);
    }
    Ok(sources.into_iter().collect::<Vec<_>>().into())
}

pub(super) fn materialize_sources(
    root: &ProjectRoot,
    config: &TsConfig,
    diagnostic_patterns: &ConfigPathOrigins,
    fs: &dyn FileSystem,
) -> Result<Arc<[PathBuf]>, MaterializeError> {
    let project = config.config();
    let raw = project.raw();
    let has_non_empty_include = raw
        .get("include")
        .and_then(JsonValue::as_array)
        .is_some_and(|items| !items.is_empty());
    if raw
        .get("files")
        .and_then(JsonValue::as_array)
        .is_some_and(<[JsonValue]>::is_empty)
        && !has_non_empty_include
    {
        if !config.references().is_empty() {
            return Ok(Arc::from([]));
        }
        return Err(MaterializeError::FilesListEmpty {
            config_path: project.path().to_path_buf(),
        });
    }

    let mut sources = BTreeSet::new();
    let mut missing = BTreeSet::new();
    for path in project.files() {
        match fs.metadata(path) {
            Ok(_) => {
                let path = fs.normalize(path).map_err(MaterializeError::FileSystem)?;
                sources.insert(root.confine(path).map_err(MaterializeError::Path)?);
            }
            Err(error) if error.kind() == ErrorKind::NotFound => {
                missing.insert(path.clone());
            }
            Err(error) => return Err(MaterializeError::FileSystem(error)),
        }
    }
    if !missing.is_empty() {
        return Err(MaterializeError::MissingFiles {
            config_path: project.path().to_path_buf(),
            paths: Arc::from(missing.into_iter().collect::<Vec<_>>()),
        });
    }

    let directory = project.path().parent().ok_or_else(|| {
        MaterializeError::Path(PathError::PathHasNoParent {
            path: project.path().to_path_buf(),
        })
    })?;
    let render_patterns = |source: &PatternSource| {
        Arc::from(
            source
                .values
                .iter()
                .map(|value| {
                    let value_path = Path::new(value.as_ref());
                    if value_path.is_absolute() {
                        return Arc::clone(value);
                    }
                    Arc::<str>::from(slash_text(&relative_path_between(
                        directory,
                        &source.directory.join(value_path),
                    )))
                })
                .collect::<Vec<_>>(),
        )
    };
    let diagnostic_include = diagnostic_patterns
        .include
        .as_ref()
        .map(&render_patterns)
        .unwrap_or_else(|| {
            if raw.get("files").is_none() {
                Arc::from([Arc::<str>::from("**/*")])
            } else {
                Arc::from([])
            }
        });
    let diagnostic_exclude = diagnostic_patterns
        .exclude
        .as_ref()
        .map(render_patterns)
        .unwrap_or_else(|| Arc::from([]));
    let include: Arc<[Arc<str>]> = if raw.get("include").is_none() && raw.get("files").is_none() {
        Arc::from([Arc::<str>::from(
            directory.join("**/*").to_string_lossy().as_ref(),
        )])
    } else {
        Arc::from(project.include())
    };
    let mut exclude: Vec<Arc<str>> = if raw.get("exclude").is_none() {
        ["node_modules", "bower_components", "jspm_packages"]
            .into_iter()
            .map(|name| Arc::from(directory.join(name).join("**/*").to_string_lossy().as_ref()))
            .collect()
    } else {
        project.exclude().to_vec()
    };
    for pattern in &mut exclude {
        if contains_wildcard(pattern) {
            continue;
        }
        match fs.read_dir(Path::new(pattern.as_ref())) {
            Ok(_) => {
                *pattern = Arc::from(
                    Path::new(pattern.as_ref())
                        .join("**/*")
                        .to_string_lossy()
                        .as_ref(),
                );
            }
            Err(error)
                if matches!(error.kind(), ErrorKind::NotFound | ErrorKind::NotADirectory) => {}
            Err(error) => return Err(MaterializeError::FileSystem(error)),
        }
    }
    if let Some(out_dir) = project.options().out_dir() {
        exclude.push(Arc::from(out_dir.join("**/*").to_string_lossy().as_ref()));
    }

    for pattern in include.iter() {
        expand_include(
            root,
            pattern.as_ref(),
            &exclude,
            project.options().allow_js(),
            fs,
            &mut sources,
        )?;
    }
    if sources.is_empty() {
        return Err(MaterializeError::NoInputs {
            config_path: project.path().to_path_buf(),
            include: diagnostic_include,
            exclude: diagnostic_exclude,
        });
    }
    Ok(Arc::from(sources.into_iter().collect::<Vec<_>>()))
}

pub(super) fn expand_include(
    root: &ProjectRoot,
    pattern: &str,
    exclude: &[Arc<str>],
    allow_js: bool,
    fs: &dyn FileSystem,
    sources: &mut BTreeSet<PathBuf>,
) -> Result<(), MaterializeError> {
    let path = Path::new(pattern);
    if !contains_wildcard(pattern) {
        if supported_extension(path, allow_js) {
            if fs.metadata(path).is_ok() && !excluded(path, exclude) {
                let normalized = fs.normalize(path).map_err(MaterializeError::FileSystem)?;
                sources.insert(root.confine(normalized).map_err(MaterializeError::Path)?);
            }
            return Ok(());
        }
        match fs.read_dir(path) {
            Ok(_) => return walk_directory(root, path, None, exclude, allow_js, fs, sources),
            Err(error)
                if matches!(error.kind(), ErrorKind::NotFound | ErrorKind::NotADirectory) =>
            {
                return Ok(());
            }
            Err(error) => return Err(MaterializeError::FileSystem(error)),
        }
    }

    let prefix = wildcard_prefix(path);
    match fs.read_dir(&prefix) {
        Ok(_) => walk_directory(root, &prefix, Some(pattern), exclude, allow_js, fs, sources),
        Err(error) if matches!(error.kind(), ErrorKind::NotFound | ErrorKind::NotADirectory) => {
            Ok(())
        }
        Err(error) => Err(MaterializeError::FileSystem(error)),
    }
}

pub(super) fn walk_directory(
    root: &ProjectRoot,
    directory: &Path,
    pattern: Option<&str>,
    exclude: &[Arc<str>],
    allow_js: bool,
    fs: &dyn FileSystem,
    sources: &mut BTreeSet<PathBuf>,
) -> Result<(), MaterializeError> {
    let mut pending = vec![directory.to_path_buf()];
    while let Some(directory) = pending.pop() {
        let mut entries = fs
            .read_dir(&directory)
            .map_err(MaterializeError::FileSystem)?;
        entries.sort();
        for entry in entries.into_iter().rev() {
            match fs.metadata(&entry) {
                Ok(_) => {
                    if supported_extension(&entry, allow_js)
                        && pattern.is_none_or(|pattern| glob_matches(pattern, &entry))
                        && !excluded(&entry, exclude)
                    {
                        let normalized =
                            fs.normalize(&entry).map_err(MaterializeError::FileSystem)?;
                        sources.insert(root.confine(normalized).map_err(MaterializeError::Path)?);
                    }
                }
                Err(error) if error.kind() == ErrorKind::InvalidInput => {
                    if !excluded_directory(&entry, exclude) {
                        pending.push(entry);
                    }
                }
                Err(error) if error.kind() == ErrorKind::NotFound => {}
                Err(error) => return Err(MaterializeError::FileSystem(error)),
            }
        }
    }
    Ok(())
}

pub(super) fn contains_wildcard(pattern: &str) -> bool {
    pattern.bytes().any(|byte| matches!(byte, b'*' | b'?'))
}

pub(super) fn wildcard_prefix(path: &Path) -> PathBuf {
    let mut prefix = PathBuf::new();
    for component in path.components() {
        let text = component.as_os_str().to_string_lossy();
        if contains_wildcard(&text) {
            break;
        }
        prefix.push(component.as_os_str());
    }
    prefix
}

pub(super) fn supported_extension(path: &Path, allow_js: bool) -> bool {
    let name = path
        .file_name()
        .and_then(|name| name.to_str())
        .unwrap_or("");
    let always = [".d.ts", ".d.mts", ".d.cts", ".ts", ".tsx", ".mts", ".cts"];
    always.iter().any(|extension| name.ends_with(extension))
        || (allow_js
            && [".js", ".jsx", ".mjs", ".cjs"]
                .iter()
                .any(|extension| name.ends_with(extension)))
}

pub(super) fn excluded(path: &Path, patterns: &[Arc<str>]) -> bool {
    patterns.iter().any(|pattern| glob_matches(pattern, path))
}

pub(super) fn excluded_directory(path: &Path, patterns: &[Arc<str>]) -> bool {
    patterns
        .iter()
        .any(|pattern| pattern_excludes_directory(pattern, path))
}

pub(super) fn pattern_excludes_directory(pattern: &str, directory: &Path) -> bool {
    if glob_matches(pattern, directory) {
        return true;
    }
    let components: Vec<String> = Path::new(pattern)
        .components()
        .map(|component| component.as_os_str().to_string_lossy().into_owned())
        .collect();
    let dir_prefix = match components.as_slice() {
        [prefix @ .., last] if last == "**" => Some(prefix),
        [prefix @ .., prev, last] if prev == "**" && last == "*" => Some(prefix),
        _ => None,
    };
    let Some(dir_prefix) = dir_prefix else {
        return false;
    };
    let path: Vec<String> = directory
        .components()
        .map(|component| component.as_os_str().to_string_lossy().into_owned())
        .collect();
    let mut tree_pattern = dir_prefix.to_vec();
    tree_pattern.push(String::from("**"));
    glob_segments(&tree_pattern, &path)
}

pub(super) fn glob_matches(pattern: &str, path: &Path) -> bool {
    let pattern: Vec<String> = Path::new(pattern)
        .components()
        .map(|component| component.as_os_str().to_string_lossy().into_owned())
        .collect();
    let path: Vec<String> = path
        .components()
        .map(|component| component.as_os_str().to_string_lossy().into_owned())
        .collect();
    glob_segments(&pattern, &path)
}

pub(super) fn glob_segments(pattern: &[String], path: &[String]) -> bool {
    match pattern.split_first() {
        None => path.is_empty(),
        Some((head, tail)) if head == "**" => {
            glob_segments(tail, path)
                || path
                    .split_first()
                    .is_some_and(|(_, rest)| glob_segments(pattern, rest))
        }
        Some((head, tail)) => path.split_first().is_some_and(|(candidate, rest)| {
            segment_matches(head, candidate) && glob_segments(tail, rest)
        }),
    }
}

pub(super) fn segment_matches(pattern: &str, candidate: &str) -> bool {
    let pattern = pattern.as_bytes();
    let candidate = candidate.as_bytes();
    let mut current = vec![false; candidate.len() + 1];
    current[0] = true;
    for token in pattern {
        let mut next = vec![false; candidate.len() + 1];
        match token {
            b'*' => {
                let mut reachable = false;
                for index in 0..=candidate.len() {
                    reachable |= current[index];
                    next[index] = reachable;
                }
            }
            b'?' => {
                next[1..].copy_from_slice(&current[..candidate.len()]);
            }
            literal => {
                for index in 0..candidate.len() {
                    next[index + 1] = current[index] && candidate[index] == *literal;
                }
            }
        }
        current = next;
    }
    current[candidate.len()]
}

pub fn load_reference_closure(
    root: &ProjectRoot,
    initial_config_paths: &[PathBuf],
    fs: &dyn FileSystem,
) -> Result<(Vec<TsConfig>, ReferenceGraph), ProjectCompileError> {
    let mut queue: VecDeque<PathBuf> = initial_config_paths
        .iter()
        .map(|path| canonical_config_path(root, path, fs))
        .collect::<Result<BTreeSet<_>, _>>()?
        .into_iter()
        .collect();
    let mut configs = BTreeMap::new();
    while let Some(path) = queue.pop_front() {
        if configs.contains_key(&path) {
            continue;
        }
        let source = fs.read(&path).map_err(|error| {
            if error.kind() == ErrorKind::NotFound {
                ProjectCompileError::ConfigNotFound { path: path.clone() }
            } else {
                ProjectCompileError::FileSystem(error)
            }
        })?;
        let (raw, ..) = load_merged_raw(root, &path, &source, fs)?;
        let raw = apply_overrides(root, root.path(), raw, &ProjectOptionOverrides::default())?;
        let config =
            TsConfig::parse_value(root, &path, raw).map_err(ProjectCompileError::Config)?;
        let mut referenced = BTreeSet::new();
        for reference in config.references() {
            referenced.insert(canonical_config_path(root, reference.path(), fs)?);
        }
        queue.extend(referenced);
        configs.insert(path, config);
    }
    let configs: Vec<TsConfig> = configs.into_values().collect();
    let borrowed: Vec<&TsConfig> = configs.iter().collect();
    let graph = ReferenceGraph::from_tsconfigs(root, &borrowed)
        .map_err(|error| ProjectCompileError::Reference(Arc::from([error])))?;
    let diagnostics = graph.validate();
    if !diagnostics.is_empty() {
        return Err(ProjectCompileError::Reference(Arc::from(diagnostics)));
    }
    graph
        .topological_order()
        .map_err(|error| ProjectCompileError::Reference(Arc::from([error])))?;
    Ok((configs, graph))
}

pub(super) fn canonical_config_path(
    root: &ProjectRoot,
    path: &Path,
    fs: &dyn FileSystem,
) -> Result<PathBuf, ProjectCompileError> {
    let path = resolve_config_file_name(path.to_path_buf());
    let confined = root.confine(path).map_err(ProjectCompileError::Path)?;
    fs.normalize(&confined)
        .map_err(ProjectCompileError::FileSystem)
}

pub(super) fn effective_build_info_path(
    root: &ProjectRoot,
    config: &TsConfig,
) -> Result<Option<PathBuf>, ProjectCompileError> {
    let graph = ReferenceGraph::from_tsconfigs(root, &[config])
        .map_err(|error| ProjectCompileError::Reference(Arc::from([error])))?;
    Ok(graph
        .node(config.config().path())
        .and_then(|node| node.build_info_path.clone()))
}
