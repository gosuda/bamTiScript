use super::{
    CompilerOptions, JsonObject, JsonValue, PackageJson, PathError, ProjectRoot,
    build_mode::{
        BUILD_INFO_SCHEMA, BuildInfo, BuildOutputs, is_project_up_to_date, options_signature,
        project_signature, source_signature,
    },
    canonical::slash_text,
    output::{ArtifactKind, ArtifactSelection, OutputMapError, PlanRequest, map_output_paths},
    references::{ReferenceError, ReferenceGraph, resolve_config_file_name},
    tsconfig::{ProjectReference, ResolvedExtends, TsConfig, TsConfigError, resolve_extends},
};
use crate::{
    diagnostic::Diagnostic,
    emitter::{self, EmitFileNames, EmitOptions, ModuleKind},
    lint::{LintProfile, LintTable},
    pipeline::{FrontendMode, compile_program_frontend_with_lints},
    program::{JsxRoutingDecision, ProgramLoader, ProgramOutputKind},
    service::filesystem::{FileSystem, FileSystemError},
    source::{JsxEmit, SourceId, SourceText, TextRange, Utf16Pos},
};
use std::{
    collections::{BTreeMap, BTreeSet, HashMap, VecDeque},
    fmt,
    io::ErrorKind,
    path::{Path, PathBuf},
    sync::Arc,
};

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct ProjectOptionOverrides {
    pub no_emit: Option<bool>,
    pub no_emit_on_error: Option<bool>,
    pub declaration_map: Option<bool>,
    pub inline_source_map: Option<bool>,
    pub inline_sources: Option<bool>,
    pub declaration: Option<bool>,
    pub source_map: Option<bool>,
    pub out_dir: Option<PathBuf>,
    pub root_dir: Option<PathBuf>,
    pub map_root: Option<Arc<str>>,
    pub out_file: Option<PathBuf>,
    pub ts_build_info_file: Option<PathBuf>,
    pub strict: Option<bool>,
    pub no_implicit_any: Option<bool>,
    pub strict_null_checks: Option<bool>,
    pub strict_property_initialization: Option<bool>,
    pub always_strict: Option<bool>,
    pub allow_js: Option<bool>,
    pub check_js: Option<bool>,
    pub jsx: Option<Arc<str>>,
    pub source_root: Option<Arc<str>>,
    // Enum / string-valued compiler options forwarded from argv.
    pub target: Option<Arc<str>>,
    pub module: Option<Arc<str>>,
    pub module_resolution: Option<Arc<str>>,
    pub module_detection: Option<Arc<str>>,
    pub new_line: Option<Arc<str>>,
    pub jsx_factory: Option<Arc<str>>,
    pub jsx_fragment_factory: Option<Arc<str>>,
    pub jsx_import_source: Option<Arc<str>>,
    pub resolve_json_module: Option<bool>,
    pub declaration_dir: Option<PathBuf>,
    /// Absent preserves the config value; `Some(None)` clears it as argv `null`.
    pub base_url: Option<Option<PathBuf>>,
    // Boolean compiler options forwarded from argv.
    pub emit_declaration_only: Option<bool>,
    pub incremental: Option<bool>,
    pub composite: Option<bool>,
    pub es_module_interop: Option<bool>,
    pub isolated_modules: Option<bool>,
    pub verbatim_module_syntax: Option<bool>,
    pub trace_resolution: Option<bool>,
    pub import_helpers: Option<bool>,
    // List-valued compiler option forwarded from argv.
    pub lib: Option<Arc<[String]>>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProjectLoadRequest {
    pub config_path: Option<PathBuf>,
    pub cwd: PathBuf,
    pub overrides: ProjectOptionOverrides,
    pub allow_missing_config: bool,
    /// Explicit roots supplied by direct CLI compilation.
    pub source_files: Option<Vec<PathBuf>>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EffectiveProject {
    root: ProjectRoot,
    config_path: PathBuf,
    options: CompilerOptions,
    source_files: Arc<[PathBuf]>,
    references: Arc<[ProjectReference]>,
    build_info_path: Option<PathBuf>,
    config: TsConfig,
    /// The tsconfig text this project was loaded from, when one exists.
    /// Diagnostics that must anchor inside the configuration read it.
    config_source: Option<Arc<str>>,
    paths_base_directory: Option<PathBuf>,
}

impl EffectiveProject {
    pub fn load(
        request: &ProjectLoadRequest,
        fs: &dyn FileSystem,
    ) -> Result<Self, ProjectCompileError> {
        let cwd = fs
            .normalize(&request.cwd)
            .map_err(ProjectCompileError::FileSystem)?;
        let root = ProjectRoot::new(&cwd).map_err(ProjectCompileError::Path)?;
        let requested = request
            .config_path
            .as_deref()
            .unwrap_or_else(|| Path::new("tsconfig.json"));
        let config_path = root
            .resolve_from(&cwd, requested)
            .map_err(ProjectCompileError::Path)?;
        // Direct CLI compilation supplies its own roots and no configuration
        // document: the effective options come only from the overrides.
        let (raw, path_origins, config_source) = match &request.source_files {
            Some(_) => (
                JsonObject::from_entries(Vec::new()),
                ConfigPathOrigins::default(),
                None,
            ),
            None => {
                let source = match fs.read(&config_path) {
                    Ok(source) => source,
                    Err(error)
                        if error.kind() == ErrorKind::NotFound && request.allow_missing_config =>
                    {
                        String::from("{}")
                    }
                    Err(error) if error.kind() == ErrorKind::NotFound => {
                        return Err(ProjectCompileError::ConfigNotFound { path: config_path });
                    }
                    Err(error) => return Err(ProjectCompileError::FileSystem(error)),
                };
                let (raw, patterns, merged_source) =
                    load_merged_raw(&root, &config_path, &source, fs)?;
                (raw, patterns, Some(merged_source))
            }
        };
        let raw = apply_overrides(&root, &cwd, raw, &request.overrides)?;
        let raw = normalize_composite_options(raw);
        let config =
            TsConfig::parse_value(&root, &config_path, raw).map_err(ProjectCompileError::Config)?;
        let source_files = match &request.source_files {
            Some(paths) => materialize_explicit_sources(&root, paths)?,
            None => materialize_sources(&root, &config, &path_origins, fs)?,
        };
        let build_info_path = effective_build_info_path(&root, &config)?;

        Ok(Self {
            root,
            config_path,
            options: config.options().clone(),
            source_files,
            references: Arc::from(config.references()),
            build_info_path,
            config,
            config_source,
            paths_base_directory: path_origins.paths,
        })
    }

    #[must_use]
    pub const fn root(&self) -> &ProjectRoot {
        &self.root
    }

    #[must_use]
    pub fn config_path(&self) -> &Path {
        &self.config_path
    }

    #[must_use]
    pub const fn options(&self) -> &CompilerOptions {
        &self.options
    }

    #[must_use]
    pub fn source_files(&self) -> &[PathBuf] {
        &self.source_files
    }

    #[must_use]
    pub fn references(&self) -> &[ProjectReference] {
        &self.references
    }

    #[must_use]
    pub fn build_info_path(&self) -> Option<&Path> {
        self.build_info_path.as_deref()
    }

    #[must_use]
    pub(crate) const fn config_source(&self) -> Option<&Arc<str>> {
        self.config_source.as_ref()
    }

    #[must_use]
    pub const fn config(&self) -> &TsConfig {
        &self.config
    }

    /// The declaring directory of the effective `paths` option. TypeScript 7
    /// resolves substitutions there independently of the removed `baseUrl`.
    #[must_use]
    pub fn paths_base_directory(&self) -> Option<&Path> {
        self.paths_base_directory.as_deref()
    }

    /// Reports removed compiler options without reading source files. The
    /// frontend selects these only after source syntax has been validated.
    #[must_use]
    pub fn option_diagnostics(&self) -> (Vec<Diagnostic>, Option<ProjectSource>) {
        let has_base_url = self
            .config()
            .config()
            .raw()
            .get("compilerOptions")
            .and_then(JsonValue::as_object)
            .and_then(|options| options.get("baseUrl"))
            .and_then(JsonValue::as_str)
            .is_some();
        let mut diagnostics = Vec::new();
        let mut source = None;
        for (name, present) in [
            ("outFile", self.options().out_file().is_some()),
            ("baseUrl", has_base_url),
        ] {
            if !present {
                continue;
            }
            let catalog = crate::checker::diagnostic_messages::by_u32(5102)
                .expect("TS5102 is in the generated catalog");
            let range = option_diagnostic_range(self, name);
            let mut message = catalog
                .format(crate::checker::diagnostic_messages::Args::new([name]))
                .expect("arity matches");
            if name == "baseUrl" && self.config_source().is_some() {
                let directory = self
                    .config_path()
                    .parent()
                    .expect("a project config has a parent directory");
                let target = self.options().base_url().join("*");
                let relative = if directory.components().next() == target.components().next() {
                    relative_path_between(directory, &target)
                } else {
                    target
                };
                let pattern = if relative.is_absolute() || relative.starts_with("..") {
                    slash_text(&relative)
                } else {
                    format!("./{}", slash_text(&relative))
                };
                let pattern =
                    super::build_mode::canonical_json(&JsonValue::String(Arc::from(pattern)));
                message.push_str(&format!(
                    "\n  Use '\"paths\": {{\"*\": [{pattern}]}}' instead."
                ));
            }
            diagnostics.push(Diagnostic::error(
                catalog.diagnostic_code(),
                SourceId::new(u32::MAX),
                range,
                message,
            ));
            if source.is_none() {
                source = option_diagnostic_source(self, range);
            }
        }
        (diagnostics, source)
    }
}

/// Controls one canonical project compilation.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProjectCompileOptions {
    /// Produce configured artifacts. `noEmit` still takes precedence.
    pub emit: bool,
    /// Ignore an otherwise valid incremental build-info record.
    pub force: bool,
    /// Already-built reference signatures, keyed by referenced config path.
    pub upstream_signatures: BTreeMap<PathBuf, Arc<str>>,
}

impl Default for ProjectCompileOptions {
    fn default() -> Self {
        Self {
            emit: true,
            force: false,
            upstream_signatures: BTreeMap::new(),
        }
    }
}

/// A source retained from the one shared resolved program graph.
#[derive(Clone, Debug)]
pub struct ProjectSource {
    pub id: SourceId,
    pub path: PathBuf,
    pub text: Arc<SourceText>,
}

/// Canonical project compilation output.
#[derive(Clone, Debug)]
pub struct ProjectCompileResult {
    pub diagnostics: Vec<Diagnostic>,
    pub sources: Arc<[ProjectSource]>,
    /// The tsconfig text anchoring a positioned configuration diagnostic.
    /// Rendering uses it for the file location; `--listFiles` never lists it.
    pub tsconfig_source: Option<ProjectSource>,
    pub outputs: BuildOutputs,
    pub emitted: bool,
    pub up_to_date: bool,
    pub build_info: Option<(PathBuf, BuildInfo)>,
}

/// Loads, checks, and emits a materialized project through one shared program graph.
pub fn compile_project<F: FileSystem + Clone>(
    project: &EffectiveProject,
    options: &ProjectCompileOptions,
    fs: &F,
) -> Result<ProjectCompileResult, ProjectCompileError> {
    let (option_diagnostics, tsconfig_source) = project.option_diagnostics();
    if project.options().source_map() && project.options().inline_source_map() {
        return Err(ProjectCompileError::UnsupportedOption {
            option: "sourceMap with inlineSourceMap",
        });
    }
    if project.options().inline_sources()
        && !project.options().source_map()
        && !project.options().inline_source_map()
    {
        return Err(ProjectCompileError::UnsupportedOption {
            option: "inlineSources without sourceMap or inlineSourceMap",
        });
    }
    if project.source_files().is_empty() {
        return Ok(ProjectCompileResult {
            diagnostics: option_diagnostics,
            sources: Arc::from([]),
            tsconfig_source,
            outputs: BuildOutputs::default(),
            emitted: false,
            up_to_date: false,
            build_info: None,
        });
    }

    let loader =
        ProgramLoader::with_file_system(project.root(), project.options(), Arc::new(fs.clone()))
            .map_err(|error| ProjectCompileError::Load(Arc::from(error.to_string())))?;
    let loader = if option_diagnostics.is_empty() {
        loader
    } else {
        loader.tolerating_unresolved_imports()
    };
    let program = loader
        .load_roots(project.source_files())
        .map_err(|error| ProjectCompileError::Load(Arc::from(error.to_string())))?;
    let sources: Arc<[ProjectSource]> = program
        .modules()
        .iter()
        .map(|module| ProjectSource {
            id: module.source_id(),
            path: module.path().to_path_buf(),
            text: Arc::clone(module.source()),
        })
        .collect::<Vec<_>>()
        .into();
    let program_sources = sources
        .iter()
        .map(|source| source.path.clone())
        .collect::<Vec<_>>();

    let should_emit = options.emit && !project.options().no_emit();
    let selection = ArtifactSelection {
        javascript: should_emit && !project.options().emit_declaration_only(),
        declaration: should_emit
            && (project.options().declaration()
                || project.options().composite()
                || project.options().emit_declaration_only()),
        source_map: should_emit
            && !project.options().emit_declaration_only()
            && project.options().source_map()
            && !project.options().inline_source_map(),
        declaration_map: should_emit
            && (project.options().declaration()
                || project.options().composite()
                || project.options().emit_declaration_only())
            && project.options().declaration_map(),
    };
    // Root loading applies module-resolution extension substitution, so distinct configured
    // inputs can collapse to one program module before their output collision is visible.
    if should_emit && project.source_files().len() != program.roots().len() {
        map_output_paths(PlanRequest {
            project_root: project.root().path(),
            sources: project.source_files(),
            root_dir: project.options().root_dir(),
            out_dir: project.options().out_dir(),
            declaration_dir: project.options().declaration_dir(),
            jsx_preserve: project.options().jsx() == Some(JsxEmit::Preserve),
            artifacts: selection,
        })
        .map_err(ProjectCompileError::Output)?;
    }

    let output_plan = should_emit
        .then(|| {
            map_output_paths(PlanRequest {
                project_root: project.root().path(),
                sources: &program_sources,
                root_dir: project.options().root_dir(),
                out_dir: project.options().out_dir(),
                declaration_dir: project.options().declaration_dir(),
                jsx_preserve: project.options().jsx() == Some(JsxEmit::Preserve),
                artifacts: selection,
            })
        })
        .transpose()
        .map_err(ProjectCompileError::Output)?;

    let node_formats: HashMap<PathBuf, ModuleKind> =
        if project.options().module().and_then(emitter::parse_module) == Some(ModuleKind::Node) {
            program
                .modules()
                .iter()
                .map(|module| {
                    let path = module.path().to_path_buf();
                    let format = node_module_format(project, &path, fs);
                    (path, format)
                })
                .collect()
        } else {
            HashMap::new()
        };

    let bamts_toml = fs.read(&project.root().path().join("bamts.toml")).ok();
    let build_state = build_state(
        project,
        &program,
        output_plan.as_ref(),
        options,
        &node_formats,
        bamts_toml.as_deref(),
    )?;
    if option_diagnostics.is_empty()
        && !options.force
        && should_emit
        && let Some((path, current)) = &build_state
        && let Ok(encoded) = fs.read(path)
        && let Ok(previous) = BuildInfo::decode(encoded.as_bytes())
    {
        let outputs_present = previous
            .outputs
            .iter()
            .filter(|path| fs.metadata(path).is_ok())
            .cloned()
            .collect();
        let graph = single_project_graph(project)?;
        let node = graph
            .node(project.config_path())
            .expect("single-project graph contains its config");
        if is_project_up_to_date(
            &previous,
            node,
            &current.options,
            &current.sources,
            &options.upstream_signatures,
            &outputs_present,
        ) {
            return Ok(ProjectCompileResult {
                diagnostics: Vec::new(),
                sources,
                tsconfig_source: tsconfig_source.clone(),
                outputs: BuildOutputs::default(),
                emitted: false,
                up_to_date: true,
                build_info: Some((path.clone(), previous)),
            });
        }
    }

    let mut lint_table = LintTable::new(LintProfile::Default);
    if let Some(toml_src) = bamts_toml.as_deref()
        && let Ok(parsed_lints) = super::parse_bamts_toml(toml_src)
    {
        let _ = lint_table.apply_config(&parsed_lints);
    }
    let checked = compile_program_frontend_with_lints(&program, FrontendMode::Check, &lint_table);
    let mut diagnostics = checked.compilation_diagnostics(&option_diagnostics);
    if bamts_toml.is_some()
        && let Some(tsconfig) = &tsconfig_source
    {
        let preserve_const_enums = project
            .config()
            .config()
            .raw()
            .get("compilerOptions")
            .and_then(JsonValue::as_object)
            .and_then(|obj| obj.get("preserveConstEnums"))
            .and_then(JsonValue::as_bool)
            .unwrap_or(false);
        let lint_opts = crate::lint::CompilerLintOptions {
            preserve_const_enums,
            emit_decorator_metadata: project.options().emit_decorator_metadata(),
            use_define_for_class_fields: project
                .options()
                .use_define_for_class_fields()
                .unwrap_or(true),
        };
        diagnostics.extend(crate::rules::analyze_compiler_options(
            lint_opts,
            &lint_table,
            tsconfig.id,
        ));
    }
    let pre_emit_errors = diagnostics
        .iter()
        .any(|diagnostic| !diagnostic.is_warning());
    if !should_emit || (project.options().no_emit_on_error() && pre_emit_errors) {
        diagnostics.sort();
        diagnostics.dedup();
        return Ok(ProjectCompileResult {
            diagnostics,
            sources,
            tsconfig_source: tsconfig_source.clone(),
            outputs: BuildOutputs::default(),
            emitted: false,
            up_to_date: false,
            build_info: None,
        });
    }

    let plan = output_plan.expect("emitting project has an output plan");
    let mut planned_by_source: BTreeMap<PathBuf, BTreeMap<ArtifactKind, PathBuf>> = BTreeMap::new();
    for artifact in plan.artifacts.values() {
        planned_by_source
            .entry(artifact.source.clone())
            .or_default()
            .insert(artifact.kind, artifact.path.clone());
    }
    let jsx_route = program.jsx_routing_decision(ProgramOutputKind::JavaScript);
    let erased_exports = checked.erased_exports(&program);
    let mut source_path_by_id: HashMap<SourceId, &Path> = HashMap::with_capacity(sources.len());
    for source in sources.iter() {
        source_path_by_id
            .entry(source.id)
            .or_insert(source.path.as_path());
    }
    let mut outputs = BuildOutputs::default();
    for module in checked.modules() {
        let source_path = source_path_by_id
            .get(&module.source_file().source_id())
            .copied()
            .expect("frontend output retains every resolved module");
        let Some(planned) = planned_by_source.get(source_path) else {
            continue;
        };
        let (mut emit_options, option_diagnostics) = per_module_emit_options(
            project.options(),
            &program,
            &checked,
            &erased_exports,
            jsx_route,
            module.source_file().source_id(),
        );
        emit_options.declaration = selection.declaration;
        emit_options.emit_declaration_only = selection.declaration && !selection.javascript;
        if emit_options.module == Some(ModuleKind::Node) {
            emit_options.module = Some(
                node_formats
                    .get(source_path)
                    .copied()
                    .unwrap_or_else(|| node_module_format(project, source_path, fs)),
            );
        }
        diagnostics.extend(option_diagnostics);
        match jsx_route {
            JsxRoutingDecision::Emit | JsxRoutingDecision::TransformAndEmit => {}
            JsxRoutingDecision::Lower | JsxRoutingDecision::RejectPreservedNative => {
                unreachable!("JavaScript output never selects a native JSX route");
            }
        }
        let names = source_map_names(source_path, planned, &plan, project.options());
        let emitted = emitter::emit_checked(
            module.source_file(),
            module.semantic_model(),
            &emit_options,
            &names,
        );
        diagnostics.extend(emitted.diagnostics.iter().cloned());
        for (kind, path) in planned {
            let bytes = match kind {
                ArtifactKind::JavaScript => emitted
                    .javascript
                    .as_ref()
                    .map(|file| file.code.as_bytes().to_vec()),
                ArtifactKind::Declaration => emitted
                    .declaration
                    .as_ref()
                    .map(|file| file.code.as_bytes().to_vec()),
                ArtifactKind::SourceMap => emitted
                    .javascript
                    .as_ref()
                    .and_then(|file| file.source_map.as_ref())
                    .map(|map| map.to_json().into_bytes()),
                ArtifactKind::DeclarationMap => emitted
                    .declaration
                    .as_ref()
                    .and_then(|file| file.source_map.as_ref())
                    .map(|map| map.to_json().into_bytes()),
            };
            if let Some(bytes) = bytes {
                outputs.files.insert(path.clone(), bytes);
            }
        }
    }
    diagnostics.sort();
    diagnostics.dedup();
    let has_errors = diagnostics
        .iter()
        .any(|diagnostic| !diagnostic.is_warning());
    if project.options().no_emit_on_error() && has_errors {
        outputs.files.clear();
    }
    let emitted = !outputs.files.is_empty();
    Ok(ProjectCompileResult {
        diagnostics,
        sources,
        tsconfig_source,
        outputs,
        emitted,
        up_to_date: false,
        build_info: (emitted && !has_errors).then_some(build_state).flatten(),
    })
}

/// The tsconfig source anchoring `range`, when `range` points into the loaded
/// configuration text. An empty range is unanchored: no source is returned
/// so rendering prints a bare `error TS5102` with no file prefix.
fn option_diagnostic_source(project: &EffectiveProject, range: TextRange) -> Option<ProjectSource> {
    if range == TextRange::new(Utf16Pos::ZERO, Utf16Pos::ZERO).expect("zero-width range is valid") {
        return None;
    }
    let source = Arc::clone(project.config_source()?);
    let text = Arc::new(crate::source::SourceText::new(source).ok()?);
    Some(ProjectSource {
        id: SourceId::new(u32::MAX),
        path: project.config_path().to_path_buf(),
        text,
    })
}

/// The UTF-16 range anchoring a removed-option diagnostic: the option's
/// key inside `compilerOptions` when the loaded text declares it, else the
/// `compilerOptions` key itself, else an empty range.
fn option_diagnostic_range(project: &EffectiveProject, name: &str) -> TextRange {
    let empty =
        || TextRange::new(Utf16Pos::ZERO, Utf16Pos::ZERO).expect("zero-width range is valid");
    let Some(source) = project.config_source() else {
        return empty();
    };
    let Some(compiler_options) = config_key_offset(source, "compilerOptions") else {
        return empty();
    };
    let position = match config_object_value_offset(source, compiler_options) {
        Some(value) => config_key_offset(&source[value..], name)
            .map_or(compiler_options, |offset| value + offset),
        None => compiler_options,
    };
    let offset = super::tsconfig::utf16_offset(source, position);
    TextRange::new(Utf16Pos::new(offset), Utf16Pos::new(offset)).expect("endpoints are ordered")
}

/// Byte offset of the value following the `key: ` pair whose key opens at
/// `key_offset` (the opening-quote offset [`config_key_offset`] returned).
fn config_object_value_offset(source: &str, key_offset: usize) -> Option<usize> {
    let bytes = source.as_bytes();
    let mut index = key_offset;
    while bytes.get(index) != Some(&b'"') {
        index += 1;
    }
    index += 1;
    while bytes.get(index) != Some(&b'"') {
        if bytes.get(index) == Some(&b'\\') {
            index += 1;
        }
        index += 1;
    }
    index += 1;
    skip_json_trivia(bytes, &mut index);
    if bytes.get(index) != Some(&b':') {
        return None;
    }
    index += 1;
    skip_json_trivia(bytes, &mut index);
    (bytes.get(index) == Some(&b'{')).then_some(index)
}

/// Byte offset of `key`'s opening quote among the top-level entries of the
/// JSON object that starts at `source`. `source` begins at the opening brace
/// of that object. Strings and comments are skipped; a key only counts when
/// a colon follows it.
fn config_key_offset(source: &str, key: &str) -> Option<usize> {
    let bytes = source.as_bytes();
    let mut index = 0;
    skip_json_trivia(bytes, &mut index);
    if bytes.get(index) != Some(&b'{') {
        return None;
    }
    index += 1;
    loop {
        skip_json_trivia(bytes, &mut index);
        match bytes.get(index) {
            None => return None,
            Some(b'}') => return None,
            Some(b'"') => {
                let start = index;
                index += 1;
                let mut closed = false;
                while let Some(&byte) = bytes.get(index) {
                    if byte == b'\\' {
                        index += 2;
                    } else if byte == b'"' {
                        closed = true;
                        break;
                    } else {
                        index += 1;
                    }
                }
                if !closed {
                    return None;
                }
                let matches_key = source.get(start + 1..index) == Some(key);
                index += 1;
                skip_json_trivia(bytes, &mut index);
                if bytes.get(index) != Some(&b':') {
                    return None;
                }
                index += 1;
                if matches_key {
                    return Some(start);
                }
                skip_json_value(bytes, &mut index);
                skip_json_trivia(bytes, &mut index);
                if bytes.get(index) == Some(&b',') {
                    index += 1;
                }
            }
            _ => return None,
        }
    }
}

fn skip_json_trivia(bytes: &[u8], index: &mut usize) {
    loop {
        match bytes.get(*index) {
            Some(b' ' | b'\t' | b'\r' | b'\n') => *index += 1,
            Some(b'/') if bytes.get(*index + 1) == Some(&b'/') => {
                while let Some(&byte) = bytes.get(*index) {
                    if byte == b'\n' {
                        break;
                    }
                    *index += 1;
                }
            }
            Some(b'/') if bytes.get(*index + 1) == Some(&b'*') => {
                *index += 2;
                while let Some(&byte) = bytes.get(*index) {
                    if byte == b'*' && bytes.get(*index + 1) == Some(&b'/') {
                        *index += 2;
                        break;
                    }
                    *index += 1;
                }
            }
            _ => return,
        }
    }
}

fn skip_json_value(bytes: &[u8], index: &mut usize) {
    skip_json_trivia(bytes, index);
    match bytes.get(*index) {
        Some(b'"') => {
            *index += 1;
            while let Some(&byte) = bytes.get(*index) {
                if byte == b'\\' {
                    *index += 2;
                } else if byte == b'"' {
                    *index += 1;
                    return;
                } else {
                    *index += 1;
                }
            }
        }
        Some(b'{') | Some(b'[') => {
            let (open, close) = if bytes[*index] == b'{' {
                (b'{', b'}')
            } else {
                (b'[', b']')
            };
            let mut depth = 0usize;
            loop {
                match bytes.get(*index) {
                    Some(b'"') => {
                        *index += 1;
                        let mut closed = false;
                        while let Some(&byte) = bytes.get(*index) {
                            if byte == b'\\' {
                                *index += 2;
                            } else if byte == b'"' {
                                *index += 1;
                                closed = true;
                                break;
                            } else {
                                *index += 1;
                            }
                        }
                        if !closed {
                            return;
                        }
                    }
                    Some(&byte) if byte == open => {
                        depth += 1;
                        *index += 1;
                    }
                    Some(&byte) if byte == close => {
                        depth -= 1;
                        *index += 1;
                        if depth == 0 {
                            return;
                        }
                    }
                    Some(_) => *index += 1,
                    None => return,
                }
            }
        }
        Some(_) => {
            while let Some(&byte) = bytes.get(*index) {
                if matches!(byte, b',' | b'}' | b']') {
                    break;
                }
                *index += 1;
            }
        }
        None => {}
    }
}

/// One surface's source-map naming computed at the emitter boundary.
struct SurfaceMapNames {
    source_name: Option<Arc<str>>,
    source_map_url: Option<Arc<str>>,
}

/// Joins `segments` onto `base` with one separating slash, trimming both edges.
fn join_url_segments(base: &str, suffix: &str) -> String {
    let trimmed_base = base.trim_end_matches('/');
    let trimmed_suffix = suffix.trim_start_matches('/');
    let mut joined = String::with_capacity(trimmed_base.len() + trimmed_suffix.len() + 1);
    joined.push_str(trimmed_base);
    joined.push('/');
    joined.push_str(trimmed_suffix);
    joined
}

/// Returns true when `value` looks like a scheme-qualified URL rather than a path.
fn is_url_like(value: &str) -> bool {
    if let Some((scheme, rest)) = value.split_once(':') {
        return scheme.len() >= 2
            && scheme
                .bytes()
                .all(|byte| byte.is_ascii_alphanumeric() || matches!(byte, b'+' | b'-' | b'.'))
            && scheme
                .bytes()
                .next()
                .is_some_and(|byte| byte.is_ascii_alphabetic())
            && (rest.starts_with("//") || scheme.eq_ignore_ascii_case("file"));
    }
    false
}

/// Computes the map `sources` entry and `sourceMappingURL` for one output surface.
///
/// * Without `sourceRoot`, `sources` carries the lexical path from the physical
///   map file's directory back to the original source.
/// * With any `sourceRoot`, `sources` is relative to the common source base and
///   the raw normalized `sourceRoot` rides in the map JSON.
/// * `mapRoot` only rewrites `sourceMappingURL`. Relative roots resolve from the
///   common source base (rootDir when configured, else the derived common
///   directory); absolute and URL roots keep their identity.
fn surface_map_names(
    source_path: &Path,
    output_path: &Path,
    map_path: &Path,
    map_root: Option<&str>,
    source_root: Option<&str>,
    common_source_dir: &Path,
    has_explicit_source_root: bool,
) -> SurfaceMapNames {
    // Keep the source-relative directory, but take the complete output file
    // name verbatim so dotted source basenames do not duplicate suffixes.
    let output_name = output_path.file_name().unwrap_or_default();
    let mut output_relative = match source_path.strip_prefix(common_source_dir) {
        Ok(relative) => relative.to_path_buf(),
        Err(_) => PathBuf::from(output_name),
    };
    output_relative.set_file_name(output_name);
    // The map `sources` entry keeps the original source path relative to the
    // common source base, independent of the emitted surface.
    let source_relative = match source_path.strip_prefix(common_source_dir) {
        Ok(relative) => relative.to_path_buf(),
        Err(_) => source_path
            .file_name()
            .map(PathBuf::from)
            .unwrap_or_default(),
    };

    // With any explicit sourceRoot the map `sources` entry is the source path
    // relative to the common source base; without one it is the path from the
    // map directory back to the original source.
    let source_name = match source_root {
        Some(root) if has_explicit_source_root && !root.is_empty() => {
            Some(Arc::<str>::from(slash_text(&source_relative)))
        }
        _ => {
            let map_directory = map_path.parent().unwrap_or_else(|| Path::new(""));
            let relative_to_map = relative_path_between(map_directory, source_path);
            Some(Arc::<str>::from(slash_text(&relative_to_map)))
        }
    };

    let source_map_url = map_root.map(|root| {
        let source_relative_identity = format!("{}.map", slash_text(&output_relative));
        if is_url_like(root) || root.starts_with('/') {
            Arc::<str>::from(join_url_segments(root, &source_relative_identity))
        } else {
            let base = common_source_dir.join(root);
            let output_directory = output_path.parent().unwrap_or_else(|| Path::new(""));
            let url =
                relative_path_between(output_directory, &base.join(&source_relative_identity));
            Arc::<str>::from(slash_text(&url))
        }
    });

    SurfaceMapNames {
        source_name,
        source_map_url,
    }
}

/// Lexical relative path from `from` to `to`, using `..` segments when needed.
fn relative_path_between(from: &Path, to: &Path) -> PathBuf {
    let from = super::output::normalize_lexically(from)
        .expect("generated source-map base path is lexically valid");
    let to = super::output::normalize_lexically(to)
        .expect("generated source-map target path is lexically valid");
    let mut from_components = from
        .components()
        .filter(|component| matches!(component, std::path::Component::Normal(_)))
        .peekable();
    let mut to_components = to
        .components()
        .filter(|component| matches!(component, std::path::Component::Normal(_)))
        .peekable();
    let mut relative = PathBuf::new();
    while from_components.peek().is_some() && from_components.peek() == to_components.peek() {
        from_components.next();
        to_components.next();
    }
    for _ in from_components {
        relative.push("..");
    }
    for component in to_components {
        relative.push(component.as_os_str());
    }
    if relative.as_os_str().is_empty() {
        relative.push(".");
    }
    relative
}

/// Builds the per-surface `EmitFileNames` for one planned source.
fn source_map_names(
    source_path: &Path,
    planned: &BTreeMap<ArtifactKind, PathBuf>,
    plan: &super::super::project::output::OutputPlan,
    options: &CompilerOptions,
) -> EmitFileNames {
    let javascript = planned.get(&ArtifactKind::JavaScript);
    let declaration = planned.get(&ArtifactKind::Declaration);
    let js_map = planned.get(&ArtifactKind::SourceMap).cloned().or_else(|| {
        options.inline_source_map().then(|| {
            let mut path = javascript
                .expect("inline source map has JavaScript")
                .as_os_str()
                .to_os_string();
            path.push(".map");
            PathBuf::from(path)
        })
    });
    let declaration_map = planned.get(&ArtifactKind::DeclarationMap);
    let map_root = options.map_root().filter(|root| !root.is_empty());
    let source_root = options.source_root();
    let has_explicit_source_root = source_root.is_some_and(|root| !root.is_empty());

    let js_surface = js_map
        .as_ref()
        .zip(javascript)
        .map(|(map_path, js_path)| {
            surface_map_names(
                source_path,
                js_path,
                map_path,
                map_root,
                source_root,
                &plan.common_source_dir,
                has_explicit_source_root,
            )
        })
        .unwrap_or(SurfaceMapNames {
            source_name: None,
            source_map_url: None,
        });
    let declaration_surface = declaration_map
        .zip(declaration)
        .map(|(map_path, declaration_path)| {
            surface_map_names(
                source_path,
                declaration_path,
                map_path,
                map_root,
                source_root,
                &plan.common_source_dir,
                has_explicit_source_root,
            )
        })
        .unwrap_or(SurfaceMapNames {
            source_name: None,
            source_map_url: None,
        });

    EmitFileNames {
        source_name: path_to_arc(source_path),
        js_file_name: javascript
            .and_then(|path| path.file_name())
            .map(|name| Arc::from(name.to_string_lossy().as_ref())),
        declaration_file_name: declaration
            .and_then(|path| path.file_name())
            .map(|name| Arc::from(name.to_string_lossy().as_ref())),
        source_root: source_root.map(Arc::from),
        js_source_name: js_surface.source_name,
        js_source_map_url: js_surface.source_map_url,
        declaration_source_name: declaration_surface.source_name,
        declaration_source_map_url: declaration_surface.source_map_url,
    }
}

fn emit_options(options: &CompilerOptions, source_id: SourceId) -> (EmitOptions, Vec<Diagnostic>) {
    // All fields go through the directive parser so invalid-value diagnostics
    // are produced exactly as before. The shared fields (target, always_strict,
    // module) are then re-applied through `apply_emit_fields` — the single
    // mapping point the project (CLI) and program (lane) paths share — so the
    // two paths cannot diverge on downleveling or the strict-mode prologue.
    let mut directives = BTreeMap::new();
    for (name, value) in [
        ("target", options.target()),
        ("module", options.module()),
        ("jsx", options.jsx().map(JsxEmit::as_str)),
        ("newLine", options.new_line()),
    ] {
        if let Some(value) = value {
            directives.insert(name.to_owned(), value.to_owned());
        }
    }
    for (name, enabled) in [
        ("sourceMap", options.source_map()),
        ("inlineSourceMap", options.inline_source_map()),
        ("declarationMap", options.declaration_map()),
        ("inlineSources", options.inline_sources()),
        ("alwaysStrict", options.always_strict()),
        ("noEmitHelpers", options.no_emit_helpers()),
        ("removeComments", options.remove_comments()),
    ] {
        if enabled {
            directives.insert(name.to_owned(), String::from("true"));
        }
    }
    let (mut emit_options, diagnostics) = EmitOptions::from_directives(&directives, source_id);

    // Re-apply the shared fields through the single mapping point.
    let target = options
        .target()
        .and_then(emitter::parse_target)
        .unwrap_or(emitter::ScriptTarget::EsNext);
    let always_strict = options.always_strict();
    let module = options.module().and_then(emitter::parse_module);
    emit_options.apply_emit_fields(
        target,
        always_strict,
        module,
        options.use_define_for_class_fields(),
        options.import_helpers(),
    );
    emit_options.es_module_interop = options.es_module_interop().unwrap_or(true);

    (emit_options, diagnostics)
}

fn per_module_emit_options(
    options: &CompilerOptions,
    program: &crate::program::ResolvedProgram,
    checked: &crate::pipeline::ProgramFrontendOutput,
    erased_exports: &HashMap<SourceId, BTreeSet<String>>,
    jsx_route: JsxRoutingDecision,
    source_id: SourceId,
) -> (EmitOptions, Vec<Diagnostic>) {
    let (mut emit_options, diagnostics) = emit_options(options, source_id);
    emit_options.verbatim_module_syntax = options.verbatim_module_syntax();
    emit_options.keeps_imports = options.keeps_imports();
    emit_options.strict_null_checks = options.strict_null_checks();
    emit_options.erased_imports =
        Arc::new(checked.erased_imports(program, erased_exports, source_id));
    match jsx_route {
        JsxRoutingDecision::Emit | JsxRoutingDecision::TransformAndEmit => {
            emit_options.jsx = program.jsx();
            emit_options.jsx_factory = program.jsx_factory().map(Arc::from);
            emit_options.jsx_fragment_factory = program.jsx_fragment_factory().map(Arc::from);
            emit_options.jsx_import_source = program.jsx_import_source().map(Arc::from);
        }
        JsxRoutingDecision::Lower | JsxRoutingDecision::RejectPreservedNative => {}
    }
    (emit_options, diagnostics)
}

/// What a Node module mode emits for one file: the extension decides, then the
/// `type` of the nearest `package.json`, and a file with neither is CommonJS.
fn node_module_format(
    project: &EffectiveProject,
    source: &Path,
    fs: &dyn FileSystem,
) -> ModuleKind {
    match source.extension().and_then(|extension| extension.to_str()) {
        Some("mts" | "mjs") => return ModuleKind::EsNext,
        Some("cts" | "cjs") => return ModuleKind::CommonJs,
        _ => {}
    }
    let root = project.root();
    let package = source.ancestors().skip(1).find_map(|directory| {
        let path = directory.join("package.json");
        let text = fs.read(&path).ok()?;
        PackageJson::parse(root, &path, &text).ok()
    });
    if package.as_ref().and_then(PackageJson::package_type) == Some("module") {
        ModuleKind::EsNext
    } else {
        ModuleKind::CommonJs
    }
}

fn single_project_graph(project: &EffectiveProject) -> Result<ReferenceGraph, ProjectCompileError> {
    ReferenceGraph::from_tsconfigs(project.root(), &[project.config()])
        .map_err(|error| ProjectCompileError::Reference(Arc::from([error])))
}

fn build_state(
    project: &EffectiveProject,
    program: &crate::program::ResolvedProgram,
    output_plan: Option<&super::output::OutputPlan>,
    options: &ProjectCompileOptions,
    node_formats: &HashMap<PathBuf, ModuleKind>,
    bamts_toml: Option<&str>,
) -> Result<Option<(PathBuf, BuildInfo)>, ProjectCompileError> {
    let Some(path) = project.build_info_path() else {
        return Ok(None);
    };
    let graph = single_project_graph(project)?;
    let node = graph
        .node(project.config_path())
        .expect("single-project graph contains its config");
    let base_options = options_signature(project.config().config());
    let option_signature: Arc<str> = match bamts_toml {
        Some(toml_src) => Arc::from(format!(
            "{base_options}\0bamts.toml:{}",
            source_signature(toml_src)
        )),
        None => base_options,
    };
    let sources = program
        .modules()
        .iter()
        .map(|module| {
            let digest = match node_formats.get(module.path()) {
                Some(ModuleKind::EsNext) => {
                    source_signature(&format!("node-module:esm\0{}", module.source().as_str()))
                }
                Some(_) => {
                    source_signature(&format!("node-module:cjs\0{}", module.source().as_str()))
                }
                None => source_signature(module.source().as_str()),
            };
            (module.path().to_path_buf(), digest)
        })
        .collect();
    let outputs = output_plan
        .map(|plan| plan.artifacts.keys().cloned().collect())
        .unwrap_or_default();
    let signature = project_signature(
        node,
        &option_signature,
        &sources,
        &options.upstream_signatures,
    );
    Ok(Some((
        path.to_path_buf(),
        BuildInfo {
            version: Arc::from(BUILD_INFO_SCHEMA),
            options: option_signature,
            sources,
            outputs,
            signature,
        },
    )))
}

mod materialize;
use self::materialize::*;
pub use self::materialize::{
    MaterializeError, ProjectBuildEntry, ProjectBuildOptions, ProjectBuildReport,
    ProjectCompileError, compile_project_references, load_reference_closure,
};

#[cfg(test)]
mod tests;
#[cfg(test)]
mod serde_helpers {
    use crate::project::{JsonObject, JsonValue};

    pub struct MapView {
        pub source_root: Option<String>,
        pub sources: Vec<String>,
    }

    impl MapView {
        pub fn parse(bytes: &[u8]) -> MapView {
            let text = std::str::from_utf8(bytes).expect("UTF-8 map JSON");
            let object: JsonObject = crate::project::parse_jsonc(text)
                .expect("map JSON parses")
                .as_object()
                .expect("map JSON object")
                .clone();
            let source_root = object
                .get("sourceRoot")
                .and_then(JsonValue::as_str)
                .map(str::to_owned);
            let sources = object
                .get("sources")
                .and_then(JsonValue::as_array)
                .map(|values| {
                    values
                        .iter()
                        .map(|value| value.as_str().expect("string source").to_owned())
                        .collect()
                })
                .unwrap_or_default();
            MapView {
                source_root,
                sources,
            }
        }
    }
}
