use std::{collections::BTreeSet, path::Path};

use bamts_cli::cli::tsc_args::{TscOptionValue, parse_tsc_args_with};
use serde_json::{Map, Value};

use super::mismatch;
use crate::{
    Result,
    catalog::CaseConfiguration,
    oracles::tsc::{CaseProject, REQUEST_FILE, VirtualFile},
    schema::parse_json,
    suite::{is_safe_logical_path, merged_fixture_config},
};

pub(super) fn sources(
    mut files: Vec<VirtualFile>,
    configuration: &CaseConfiguration,
    roots: Vec<String>,
) -> Result<CaseProject> {
    let mut options = compiler_options(configuration)?;
    let mut root_files = roots;
    if let Some(source) = take_config(&mut files)? {
        let (disk, explicit) = parse_config(&source)?;
        for (name, value) in disk {
            if options
                .get(&name)
                .is_some_and(|selected| selected != &value)
            {
                return Err(mismatch(format!(
                    "conflicting tsconfig and directive for `{name}`"
                )));
            }
            options.insert(name, value);
        }
        if let Some(explicit) = explicit {
            root_files = explicit;
        }
    }
    selected_project(files, root_files, options)
}

pub(super) fn project(mut files: Vec<VirtualFile>, fixture: &Value) -> Result<CaseProject> {
    let on_disk = take_config(&mut files)?;
    let merged = merged_fixture_config(on_disk.as_deref().unwrap_or("{}"), fixture, None)?;
    let (options, explicit) = parse_config(&merged)?;
    let root_files = if let Some(inputs) = fixture.get("inputFiles") {
        let inputs = file_list("inputFiles", inputs)?;
        if explicit.is_some_and(|roots| roots != inputs) {
            return Err(mismatch(
                "conflicting tsconfig files and fixture inputFiles",
            ));
        }
        inputs
    } else if let Some(roots) = explicit {
        roots
    } else {
        discover_roots(&files, &options)
    };
    selected_project(files, root_files, options)
}

fn compiler_options(configuration: &CaseConfiguration) -> Result<Map<String, Value>> {
    let mut options = Map::new();
    for (name, raw) in &configuration.options {
        if name == "noimplicitreferences" {
            if raw.eq_ignore_ascii_case("false") {
                continue;
            }
            return Err(mismatch(format!(
                "unsupported historical @noImplicitReferences: {raw}"
            )));
        }
        if name == "notypesandsymbols" {
            if !raw.eq_ignore_ascii_case("true") && !raw.eq_ignore_ascii_case("false") {
                return Err(mismatch(format!(
                    "invalid @noTypesAndSymbols value `{raw}`"
                )));
            }
            continue;
        }
        let (key, value) = if name == "paths" {
            (
                name.clone(),
                parse_json(Path::new("@paths"), raw.as_bytes())?,
            )
        } else {
            parse_option(name, raw)?
        };
        if options.insert(key, value).is_some() {
            return Err(mismatch(format!("duplicate compiler option `{name}`")));
        }
    }
    Ok(options)
}

fn parse_option(name: &str, raw: &str) -> Result<(String, Value)> {
    let invalid = || {
        mismatch(format!(
            "unsupported compiler option `{name}` with value `{raw}`"
        ))
    };
    if name == "composite" {
        return raw
            .parse::<bool>()
            .map(|value| (name.to_owned(), Value::Bool(value)))
            .map_err(|_| invalid());
    }
    let flag = format!("--{name}");
    let command = parse_tsc_args_with([flag.as_str(), raw], |_| {
        Err("response files are not inputs".to_owned())
    })
    .map_err(|error| mismatch(format!("invalid compiler option `{name}`: {error}")))?;
    if command.is_build || !command.file_names.is_empty() || command.options.len() != 1 {
        return Err(invalid());
    }
    let (key, value) = command.options.into_iter().next().ok_or_else(invalid)?;
    if !key.eq_ignore_ascii_case(name)
        || matches!(
            key.as_str(),
            "all"
                | "help"
                | "version"
                | "init"
                | "showConfig"
                | "ignoreConfig"
                | "project"
                | "watch"
                | "watchFile"
                | "watchDirectory"
                | "preserveWatchOutput"
                | "fallbackPolling"
                | "synchronousWatchDirectory"
                | "excludeFiles"
                | "excludeDirectories"
                | "listFilesOnly"
                | "generateCpuProfile"
                | "generateTrace"
                | "pprofDir"
                | "runExternalCode"
                | "locale"
                | "plugins"
        )
    {
        return Err(invalid());
    }
    let value = option_value(value, raw).ok_or_else(invalid)?;
    Ok((key, value))
}

fn option_value(value: TscOptionValue, raw: &str) -> Option<Value> {
    match value {
        TscOptionValue::Bool(_) => raw.parse().ok().map(Value::Bool),
        TscOptionValue::Number(number) => Some(number.into()),
        TscOptionValue::String(text) => Some(Value::String(text)),
        TscOptionValue::List(items) if raw.is_empty() || items.len() == raw.split(',').count() => {
            Some(items.into())
        }
        TscOptionValue::List(_) | TscOptionValue::Null => None,
    }
}

fn take_config(files: &mut Vec<VirtualFile>) -> Result<Option<String>> {
    let mut index = None;
    for (i, file) in files.iter().enumerate() {
        if !is_safe_logical_path(&file.path)
            || file.path.contains(['\\', ':', '\0'])
            || file.path.eq_ignore_ascii_case(REQUEST_FILE)
        {
            return Err(mismatch(format!("invalid virtual file `{}`", file.path)));
        }
        let name = file.path.rsplit('/').next().unwrap_or_default();
        if !name.eq_ignore_ascii_case("tsconfig.json") {
            continue;
        }
        if file.path != "tsconfig.json" || index.is_some() {
            return Err(mismatch(format!(
                "ambiguous or non-root config `{}`",
                file.path
            )));
        }
        index = Some(i);
    }
    Ok(index.map(|i| files.remove(i).text))
}

type ParsedConfig = (Map<String, Value>, Option<Vec<String>>);

fn parse_config(source: &str) -> Result<ParsedConfig> {
    let mut document: Map<String, Value> =
        parse_json(Path::new("tsconfig.json"), source.as_bytes())?;
    let mut options = match document.remove("compilerOptions") {
        Some(Value::Object(options)) => options,
        Some(_) => return Err(mismatch("tsconfig compilerOptions must be an object")),
        None => Map::new(),
    };
    let roots = document
        .remove("files")
        .map(|value| file_list("files", &value))
        .transpose()?;
    if let Some(name) = document.keys().next() {
        return Err(mismatch(format!("unsupported tsconfig field `{name}`")));
    }
    for (name, value) in &mut options {
        validate_typed_option(name, value)?;
    }
    Ok((options, roots))
}

fn validate_typed_option(name: &str, value: &mut Value) -> Result<()> {
    let invalid = || mismatch(format!("invalid typed tsconfig option `{name}`"));
    let argument = match value {
        Value::Bool(true) => "true",
        Value::Bool(false) => "false",
        Value::Number(number) => &number.to_string(),
        Value::String(text) => text.as_str(),
        Value::Array(items) => return validate_list(name, items),
        Value::Object(_) if name == "paths" => return Ok(()),
        Value::Null | Value::Object(_) => return Err(invalid()),
    };
    let (key, parsed) = parse_option(name, argument)?;
    if key != name || std::mem::discriminant(&parsed) != std::mem::discriminant(value) {
        return Err(invalid());
    }
    *value = parsed;
    Ok(())
}

fn validate_list(name: &str, items: &[Value]) -> Result<()> {
    let (key, parsed) = parse_option(name, "")?;
    let invalid = || mismatch(format!("invalid tsconfig list `{name}`"));
    if key != name || !parsed.is_array() {
        return Err(invalid());
    }
    for value in items {
        let item = value.as_str().ok_or_else(invalid)?;
        if name == "lib"
            && (item.is_empty()
                || item.contains(',')
                || parse_option(name, item)?
                    .1
                    .as_array()
                    .is_none_or(|libs| libs.len() != 1))
        {
            return Err(invalid());
        }
    }
    Ok(())
}

fn file_list(field: &str, value: &Value) -> Result<Vec<String>> {
    let invalid = || mismatch(format!("`{field}` must be a nonempty array of file names"));
    value
        .as_array()
        .filter(|items| !items.is_empty())
        .ok_or_else(invalid)?
        .iter()
        .map(|item| {
            let path = item.as_str().ok_or_else(invalid)?;
            check_path(field, item)?;
            Ok(path.trim_start_matches("./").to_owned())
        })
        .collect()
}

fn check_roots(files: &[VirtualFile], roots: &[String]) -> Result<()> {
    if roots.is_empty() {
        return Err(mismatch("historical project has no root files"));
    }
    let paths: BTreeSet<_> = files.iter().map(|file| file.path.as_str()).collect();
    if paths.len() != files.len() {
        return Err(mismatch("duplicate historical virtual file"));
    }
    let mut selected = BTreeSet::new();
    for root in roots {
        if !paths.contains(root.as_str()) || !selected.insert(root) {
            return Err(mismatch(format!(
                "invalid, missing or duplicate project root `{root}`"
            )));
        }
    }
    Ok(())
}

fn discover_roots(files: &[VirtualFile], options: &Map<String, Value>) -> Vec<String> {
    let allow_js =
        options.get("allowJs").or_else(|| options.get("checkJs")) == Some(&Value::Bool(true));
    let mut roots = Vec::new();
    for file in files {
        let path = Path::new(&file.path);
        if file.path.split('/').any(|part| {
            part.starts_with('.')
                || matches!(part, "node_modules" | "bower_components" | "jspm_packages")
        }) || ["outDir", "declarationDir"].iter().any(|key| {
            options
                .get(*key)
                .and_then(Value::as_str)
                .is_some_and(|dir| path.starts_with(dir.trim_start_matches("./")))
        }) {
            continue;
        }
        let extension = path.extension().and_then(|extension| extension.to_str());
        if matches!(extension, Some("ts" | "tsx" | "mts" | "cts"))
            || (allow_js && matches!(extension, Some("js" | "jsx" | "mjs" | "cjs")))
        {
            roots.push(file.path.clone());
        }
    }
    roots.sort();
    roots
}

fn selected_project(
    files: Vec<VirtualFile>,
    root_files: Vec<String>,
    options: Map<String, Value>,
) -> Result<CaseProject> {
    check_roots(&files, &root_files)?;
    for (name, value) in &options {
        match name.as_str() {
            "outDir" | "declarationDir" | "rootDir" | "baseUrl" | "outFile" | "sourceRoot"
            | "mapRoot" | "jsxImportSource" => check_path(name, value)?,
            "tsBuildInfoFile" => {
                check_path(name, value)?;
                if !value
                    .as_str()
                    .is_some_and(|path| path.ends_with(".tsbuildinfo"))
                {
                    return Err(mismatch(format!(
                        "invalid tsBuildInfoFile `{value}`: must end with `.tsbuildinfo`"
                    )));
                }
            }
            "rootDirs" | "typeRoots" | "types" => check_paths(name, value)?,
            "paths" => check_mappings(value)?,
            _ => {}
        }
    }
    Ok(CaseProject {
        files,
        root_files,
        options,
    })
}

fn check_mappings(value: &Value) -> Result<()> {
    let mappings = value
        .as_object()
        .ok_or_else(|| mismatch("paths must be an object"))?;
    for (pattern, targets) in mappings {
        if pattern.is_empty() || targets.as_array().is_none_or(Vec::is_empty) {
            return Err(mismatch(format!("invalid paths mapping `{pattern}`")));
        }
        check_paths(pattern, targets)?;
    }
    Ok(())
}

fn check_paths(name: &str, value: &Value) -> Result<()> {
    let paths = value
        .as_array()
        .ok_or_else(|| mismatch(format!("`{name}` must be an array of paths")))?;
    for item in paths {
        check_path(name, item)?;
    }
    Ok(())
}

fn check_path(name: &str, value: &Value) -> Result<()> {
    if !value.as_str().is_some_and(|path| {
        !path.is_empty()
            && !path.starts_with('/')
            && !path.contains(['\\', ':', '\0', '\r', '\n'])
            && !path.contains("${")
            && !path
                .split('/')
                .any(|part| part != "." && part.ends_with(['.', ' ']))
    }) {
        return Err(mismatch(format!(
            "unconfined historical path for `{name}`: {value}"
        )));
    }
    Ok(())
}
