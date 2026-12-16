use std::{
    collections::{BTreeMap, HashMap},
    path::{Component, MAIN_SEPARATOR, Path},
    sync::Arc,
};

use bamts_cli::cli::tsc_args::{ModeOptionClassification, TscDispatchMode, classify_option};
use bamts_compiler::{
    diagnostic::Diagnostic,
    diagnostics_parser::typescript_parse_code,
    program::ProgramLoader,
    project::{
        JsonValue,
        canonical::slash_text,
        effective::{
            EffectiveProject, ProjectCompileOptions, ProjectCompileResult, ProjectLoadRequest,
            compile_project,
        },
        resolution::ModuleResolutionKind,
        resolution_trace::display_path,
    },
    service::filesystem::OsFileSystem,
    source::{SourceId, TextRange},
};

use super::mismatch;
use crate::{
    Result,
    check_cells::collect_resolution_trace,
    facets::DiagnosticCodeMap,
    oracles::tsc::{
        CompilationPhase, DiagnosticCategory, DriverResponse, ObservableKind, RelatedInformation,
        StructuredDiagnostic, Utf16Span,
    },
    schema::sha256_hex,
};

pub(super) fn compare(
    root: &Path,
    facet: ObservableKind,
    expected: &DriverResponse,
    codes: &DiagnosticCodeMap,
) -> Result<String> {
    if expected.phase != CompilationPhase::Check {
        return Err(mismatch(
            "project compilation cannot measure a parse-only response",
        ));
    }
    let fs = OsFileSystem::new(root)
        .map_err(|error| mismatch(format!("candidate project root: {error}")))?;
    let root = fs.root();
    let request = ProjectLoadRequest {
        config_path: Some(root.join("tsconfig.json")),
        cwd: root.to_path_buf(),
        overrides: Default::default(),
        allow_missing_config: false,
        source_files: None,
    };
    let project = EffectiveProject::load(&request, &fs)
        .map_err(|error| mismatch(format!("candidate project load: {error}")))?;
    check_options(&project)?;
    let options = ProjectCompileOptions {
        force: true,
        ..ProjectCompileOptions::default()
    };
    let result = compile_project(&project, &options, &fs)
        .map_err(|error| mismatch(format!("candidate project compilation: {error}")))?;
    let diagnostics = checked_diagnostics(root, &result, &expected.diagnostics, codes)?;
    let actual = match facet {
        ObservableKind::Diagnostics => return digest_json(&diagnostics),
        ObservableKind::JavaScript | ObservableKind::Declaration | ObservableKind::SourceMap => {
            emitted_files(root, &result, facet)?
        }
        ObservableKind::BuildInfo => {
            let (path, info) = result
                .build_info
                .as_ref()
                .ok_or_else(|| mismatch("candidate compilation produced no build info"))?;
            let path = relative(root, path)?;
            let bytes = info
                .encode()
                .map_err(|error| mismatch(format!("candidate build info `{path}`: {error}")))?;
            BTreeMap::from([(path, sha256_hex(&bytes))])
        }
        ObservableKind::Trace => trace(&project, &fs)?,
        ObservableKind::Types | ObservableKind::Symbols => {
            super::semantics::measure(&project, &fs, facet)?
        }
        ObservableKind::WriteSet => {
            return Err(mismatch("write-set is not a historical compiler facet"));
        }
    };
    compare_artifacts(facet, expected, actual)
}

fn compare_artifacts(
    facet: ObservableKind,
    expected: &DriverResponse,
    actual: BTreeMap<String, String>,
) -> Result<String> {
    let expected = facet
        .as_artifact()
        .and_then(|kind| expected.artifacts.table(kind))
        .filter(|table| !table.is_empty())
        .ok_or_else(|| mismatch(format!("7.0.2 produced no {facet:?} artifacts")))?;
    for (path, digest) in expected {
        let observed = actual
            .get(path)
            .ok_or_else(|| mismatch(format!("candidate missing {facet:?} output `{path}`")))?;
        if observed != digest {
            return Err(mismatch(format!(
                "{facet:?} output `{path}` differs: expected {digest}, actual {observed}"
            )));
        }
    }
    if let Some(path) = actual.keys().find(|path| !expected.contains_key(*path)) {
        return Err(mismatch(format!(
            "unexpected candidate {facet:?} output `{path}`"
        )));
    }
    digest_json(&actual)
}

fn check_options(project: &EffectiveProject) -> Result<()> {
    ModuleResolutionKind::from_options(project.options())
        .map_err(|error| mismatch(format!("candidate project options: {error}")))?;
    let Some(options) = project
        .config()
        .config()
        .raw()
        .get("compilerOptions")
        .and_then(JsonValue::as_object)
    else {
        return Ok(());
    };
    for (name, _) in options.entries() {
        let name = name.as_ref();
        let config_only = matches!(
            name,
            "emitDecoratorMetadata"
                | "experimentalDecorators"
                | "noEmitHelpers"
                | "noUnusedLocals"
                | "noUnusedParameters"
                | "paths"
                | "reactNamespace"
                | "removeComments"
                | "typeRoots"
                | "useDefineForClassFields"
        );
        if !config_only
            && classify_option(name, TscDispatchMode::Project)
                == ModeOptionClassification::Unsupported
        {
            return Err(mismatch(format!(
                "unsupported candidate compiler option `{name}`"
            )));
        }
    }
    Ok(())
}

fn relative(root: &Path, path: &Path) -> Result<String> {
    let relative = path
        .strip_prefix(root)
        .ok()
        .filter(|path| {
            !path.as_os_str().is_empty()
                && path
                    .components()
                    .all(|part| matches!(part, Component::Normal(_)))
        })
        .ok_or_else(|| {
            mismatch(format!(
                "invalid candidate project path `{}`",
                path.display()
            ))
        })?;
    Ok(slash_text(relative))
}

fn candidate_code_phase(
    row: &Diagnostic,
    codes: &DiagnosticCodeMap,
) -> Result<(u32, CompilationPhase)> {
    let native = row.code().as_str();
    let parsed = typescript_parse_code(row.code(), row.message());
    let spelling = parsed.unwrap_or(row.code()).as_str();
    let mapped = codes.typescript_code(native);
    let digits = spelling
        .strip_prefix("TS")
        .or_else(|| spelling.strip_prefix("ts"))
        .unwrap_or(spelling);
    let numeric = digits
        .bytes()
        .all(|byte| byte.is_ascii_digit())
        .then(|| digits.parse::<u32>().ok())
        .flatten();
    if let (Some(code), Some(other)) = (numeric, mapped)
        && code != other
    {
        return Err(mismatch(format!(
            "ambiguous diagnostic {native}: TS{code} and TS{other}"
        )));
    }
    let code = numeric.or(mapped).ok_or_else(|| {
        mismatch(format!(
            "unmapped candidate diagnostic {native}: {}",
            row.message()
        ))
    })?;
    let phase =
        if parsed.is_some() || native.starts_with("BAMTS-L") || native.starts_with("BAMTS-P") {
            CompilationPhase::Parse
        } else {
            CompilationPhase::Check
        };
    Ok((code, phase))
}

fn virtual_message(root: &Path, text: &str) -> String {
    let cwd = root.to_string_lossy();
    let mut message = text
        .replace(&format!("{cwd}{MAIN_SEPARATOR}"), "")
        .replace(cwd.as_ref(), "/");
    if MAIN_SEPARATOR != '/' {
        let prefix = slash_text(root);
        message = message
            .replace(&format!("{prefix}/"), "")
            .replace(&prefix, "/");
    }
    message
}

fn candidate_diagnostics(
    root: &Path,
    result: &ProjectCompileResult,
    codes: &DiagnosticCodeMap,
) -> Result<Vec<StructuredDiagnostic>> {
    let mut actual = Vec::with_capacity(result.diagnostics.len());
    if result.diagnostics.is_empty() {
        return Ok(actual);
    }
    let sources: HashMap<_, _> = result
        .sources
        .iter()
        .chain(&result.tsconfig_source)
        .map(|source| (source.id, source))
        .collect();
    let location =
        |id: SourceId, range: TextRange| -> Result<(Option<String>, Option<Utf16Span>)> {
            let Some(source) = sources.get(&id) else {
                if id == SourceId::new(u32::MAX) && range.end().get() == 0 {
                    return Ok((None, None));
                }
                return Err(mismatch(format!(
                    "unknown diagnostic source {id:?} at {range:?}"
                )));
            };
            let path = relative(root, &source.path)?;
            source
                .text
                .range(range.start(), range.end())
                .map_err(|error| mismatch(format!("{path}: {error}")))?;
            let overflow = |_| mismatch(format!("UTF-16 span overflow at {range:?}"));
            let span = Utf16Span {
                start: range.start().get().try_into().map_err(overflow)?,
                end: range.end().get().try_into().map_err(overflow)?,
            };
            Ok((Some(path), Some(span)))
        };
    for row in &result.diagnostics {
        let native = row.code().as_str();
        if row.is_warning() && row.rule().is_some_and(|rule| rule.code() == native) {
            continue;
        }
        let (file, span) = location(row.source_id(), row.range())?;
        let (code, phase) = candidate_code_phase(row, codes)?;
        let mut related = Vec::new();
        for secondary in row.secondary_spans() {
            let (related_file, related_span) = location(secondary.source_id(), secondary.range())?;
            related.push(RelatedInformation {
                message: virtual_message(root, secondary.label()),
                file: related_file,
                span: related_span,
            });
        }
        for extra in [row.note(), row.help()].into_iter().flatten() {
            related.push(RelatedInformation {
                message: virtual_message(root, extra),
                file: None,
                span: None,
            });
        }
        actual.push(StructuredDiagnostic {
            code,
            category: if row.is_warning() {
                DiagnosticCategory::Warning
            } else {
                DiagnosticCategory::Error
            },
            message: virtual_message(root, row.message()),
            phase,
            file,
            span,
            related,
            message_chain: Vec::new(),
        });
    }
    Ok(actual)
}

fn checked_diagnostics(
    root: &Path,
    result: &ProjectCompileResult,
    expected: &[StructuredDiagnostic],
    codes: &DiagnosticCodeMap,
) -> Result<Vec<StructuredDiagnostic>> {
    let actual = candidate_diagnostics(root, result, codes)?;
    let matched = expected
        .iter()
        .zip(&actual)
        .take_while(|(left, right)| left == right)
        .count();
    if matched != expected.len() || matched != actual.len() {
        return Err(mismatch(format!(
            "diagnostic[{matched}] differs: expected {:?}, actual {:?} ({} expected, {} actual)",
            expected.get(matched),
            actual.get(matched),
            expected.len(),
            actual.len()
        )));
    }
    Ok(actual)
}

fn emitted_files(
    root: &Path,
    result: &ProjectCompileResult,
    facet: ObservableKind,
) -> Result<BTreeMap<String, String>> {
    let mut files = BTreeMap::new();
    for (path, bytes) in &result.outputs.files {
        let path = relative(root, path)?;
        let kind = if path.ends_with(".map") {
            ObservableKind::SourceMap
        } else if path.ends_with(".d.ts") || path.ends_with(".d.cts") || path.ends_with(".d.mts") {
            ObservableKind::Declaration
        } else if path.ends_with(".js")
            || path.ends_with(".jsx")
            || path.ends_with(".cjs")
            || path.ends_with(".mjs")
        {
            ObservableKind::JavaScript
        } else {
            return Err(mismatch(format!("unrecognized candidate output `{path}`")));
        };
        if kind == facet {
            files.insert(path, sha256_hex(bytes));
        }
    }
    Ok(files)
}

fn trace(project: &EffectiveProject, fs: &OsFileSystem) -> Result<BTreeMap<String, String>> {
    let program =
        ProgramLoader::with_file_system(project.root(), project.options(), Arc::new(fs.clone()))
            .and_then(|loader| loader.load_roots(project.source_files()))
            .map_err(|error| mismatch(format!("candidate trace load: {error}")))?;
    let log = collect_resolution_trace(&program, project.options());
    if !log.unsupported().is_empty() {
        return Err(mismatch(format!(
            "unsupported candidate resolution trace: {:?}",
            log.unsupported()
        )));
    }
    let prefix = display_path(project.root().path());
    let directory = format!("{prefix}/");
    let lines: Vec<_> = log
        .lines()
        .iter()
        .map(|line| line.replace(&directory, "/").replace(&prefix, "/"))
        .collect();
    Ok(BTreeMap::from([(
        "trace.json".to_owned(),
        digest_json(&lines)?,
    )]))
}

fn digest_json(value: &impl serde::Serialize) -> Result<String> {
    let bytes = serde_json::to_vec(value)
        .map_err(|error| mismatch(format!("observation encoding: {error}")))?;
    Ok(sha256_hex(&bytes))
}
