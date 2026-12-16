use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
    sync::Arc,
};

use bamts_compiler::{
    scanner,
    source::{ScriptKind, SourceId, SourceText},
    syntax::TokenKind,
};
use serde_json::Value;

use super::{mismatch, options};
use crate::{
    Result,
    catalog::{
        CaseConfiguration, ObservableKind, is_transpile_file, is_ts_source,
        parse_case_configuration, parse_directive_line, transpile_observables,
    },
    check_cells::{directive_attributes, split_case_units},
    lane::LaneRequest,
    oracles::tsc::{CaseProject, VirtualFile},
    schema::{io_error, parse_json, read_bytes},
    suite::{
        AssetKind, SnapshotAssets, compiler_snapshot_input, decode_case_source,
        is_safe_logical_path, observable_kind, read_verified_snapshot_asset, split_configuration,
    },
};

#[derive(Debug)]
pub(super) enum Selection {
    Reuse,
    Live(CaseProject),
}

struct Inputs<'a, S: ?Sized> {
    authority: PathBuf,
    snapshot: &'a S,
    reusable: bool,
}

pub(super) fn select(
    workspace: &Path,
    snapshot: &(impl SnapshotAssets + ?Sized),
    request: &LaneRequest,
) -> Result<Selection> {
    let key = request.key();
    let (variant, observable) = split_configuration(key.configuration()).ok_or_else(|| {
        mismatch(format!(
            "invalid historical configuration `{}`",
            key.configuration()
        ))
    })?;
    let kind = observable_kind(observable)
        .ok_or_else(|| mismatch(format!("unknown historical observable `{observable}`")))?;
    let (runner, input) = case_path(key.case(), variant, kind)?;
    let mut inputs = Inputs {
        authority: checked_directory(
            workspace,
            &format!("target/authority/{}-tests", key.catalog()),
        )?,
        snapshot,
        reusable: runner != "transpile",
    };
    let bytes = read_file(&inputs.authority, input)?;
    if runner == "fourslash" {
        inputs.compare(input, AssetKind::CaseInput, &bytes)?;
        if inputs.reusable {
            return Ok(Selection::Reuse);
        }
        return Err(mismatch(format!(
            "historical fourslash input `{input}` has no identical 7.0.2 assertion"
        )));
    }
    let source = decode_case_source(&bytes);
    if runner == "project" {
        let fixture = parse_json(Path::new(input), source.as_bytes())?;
        inputs.compare(input, AssetKind::CaseInput, &bytes)?;
        return inputs.project(&fixture);
    }
    let mut configuration = parse_case_configuration(&source)?
        .into_iter()
        .find(|configuration| configuration.name == variant)
        .ok_or_else(|| mismatch(format!("case `{input}` has no configuration `{variant}`")))?;
    if runner == "transpile" {
        configuration.observables = transpile_observables(&configuration.options);
    }
    if !configuration.observables.contains(&kind) {
        return Err(mismatch(format!(
            "case `{input}` configuration `{variant}` does not declare `{observable}`"
        )));
    }
    let basename = input.rsplit('/').next().unwrap_or(input);
    validate_directives(&source, basename, &configuration)?;
    inputs.compare(input, AssetKind::CaseInput, &bytes)?;
    if inputs.reusable && !needs_scan(&source) {
        return Ok(Selection::Reuse);
    }
    inputs.sources(basename, &source, &configuration)
}

fn case_path<'a>(case: &'a str, variant: &str, kind: ObservableKind) -> Result<(&'a str, &'a str)> {
    let (runner, input) = case
        .split_once('/')
        .ok_or_else(|| mismatch(format!("invalid historical case `{case}`")))?;
    let valid = match runner {
        "compiler" | "conformance" => {
            compiler_snapshot_input(case).is_some() && is_ts_source(input)
        }
        "fourslash" => crate::catalog::is_fourslash_input(input),
        "transpile" => input.starts_with("tests/cases/transpile/") && is_transpile_file(input),
        "project" => {
            input
                .strip_prefix("tests/cases/project/")
                .and_then(|name| name.strip_suffix(".json"))
                .is_some_and(|stem| !stem.is_empty())
                && variant == "default"
                && matches!(
                    kind,
                    ObservableKind::Diagnostics
                        | ObservableKind::JavaScript
                        | ObservableKind::Declaration
                        | ObservableKind::Trace
                )
        }
        _ => false,
    };
    if !valid || !safe_path(input) {
        return Err(mismatch(format!(
            "unsupported historical compiler cell `{case}#{variant}#{kind}`"
        )));
    }
    Ok((runner, input))
}

fn validate_directives(
    source: &str,
    basename: &str,
    configuration: &CaseConfiguration,
) -> Result<()> {
    for directive in source
        .split(['\r', '\n'])
        .filter_map(|line| parse_directive_line(line.trim()))
    {
        let (name, value) = directive?;
        if matches!(
            name.as_str(),
            "link" | "symlink" | "libfiles" | "includebuiltfile"
        ) || value.contains("/.lib/")
            || value.contains("/.ts/")
        {
            return Err(mismatch(format!(
                "unsupported historical support directive `@{name}: {value}`"
            )));
        }
    }
    for (index, name) in configuration.virtual_files.iter().enumerate() {
        let path = name
            .strip_prefix('/')
            .or_else(|| name.strip_prefix("./"))
            .unwrap_or(name);
        if !safe_path(path)
            || path.starts_with(".lib/")
            || path.starts_with(".ts/")
            || index == 0 && path != basename && path.rsplit('/').next() == Some(basename)
        {
            return Err(mismatch(format!(
                "unrepresentable historical virtual path `{name}`"
            )));
        }
    }
    Ok(())
}

fn safe_path(path: &str) -> bool {
    is_safe_logical_path(path)
        && !path.contains(['\\', ':', '\0'])
        && !path.split('/').any(|part| part.ends_with(['.', ' ']))
}

fn checked_directory(root: &Path, logical: &str) -> Result<PathBuf> {
    if !safe_path(logical) {
        return Err(mismatch(format!("unsafe historical path `{logical}`")));
    }
    let mut path = root.to_path_buf();
    for part in logical.split('/') {
        path.push(part);
        if !fs::symlink_metadata(&path)
            .map_err(|error| io_error(&path, error))?
            .is_dir()
        {
            return Err(mismatch(format!(
                "not a regular historical directory: {}",
                path.display()
            )));
        }
    }
    Ok(path)
}

fn read_file(root: &Path, logical: &str) -> Result<Vec<u8>> {
    let (directory, name) = logical
        .rsplit_once('/')
        .filter(|(_, name)| safe_path(name))
        .ok_or_else(|| mismatch(format!("unsafe historical file `{logical}`")))?;
    let path = checked_directory(root, directory)?.join(name);
    if !fs::symlink_metadata(&path)
        .map_err(|error| io_error(&path, error))?
        .is_file()
    {
        return Err(mismatch(format!(
            "not a regular historical file: {}",
            path.display()
        )));
    }
    read_bytes(&path)
}

impl<S: SnapshotAssets + ?Sized> Inputs<'_, S> {
    fn compare(&mut self, path: &str, kind: AssetKind, bytes: &[u8]) -> Result<()> {
        if !self.reusable {
            return Ok(());
        }
        let entry = self.snapshot.index().entries.get(path);
        self.reusable = entry
            .is_some_and(|entry| entry.asset_kind == kind && entry.facet.is_none())
            && read_verified_snapshot_asset(self.snapshot, path)? == bytes;
        Ok(())
    }

    fn project(&mut self, fixture: &Value) -> Result<Selection> {
        let root = fixture
            .get("projectRoot")
            .and_then(Value::as_str)
            .filter(|path| path.starts_with("tests/cases/projects/") && safe_path(path))
            .ok_or_else(|| mismatch("missing or unsafe historical projectRoot"))?;
        if ["link", "links", "symlink", "symlinks"]
            .into_iter()
            .any(|name| fixture.get(name).is_some())
        {
            return Err(mismatch("unsupported historical project link"));
        }
        let mut files = self.project_files(root)?;
        if files.is_empty() {
            return Err(mismatch(format!("empty historical project `{root}`")));
        }
        if self.reusable {
            let prefix = format!("{root}/");
            self.reusable = self
                .snapshot
                .index()
                .entries
                .range(prefix.clone()..)
                .take_while(|(path, _)| path.starts_with(&prefix))
                .filter(|(path, _)| !path.ends_with("/.DS_Store"))
                .count()
                == files.len();
        }
        files.sort_unstable_by(|left, right| left.path.cmp(&right.path));
        let project = options::project(files, fixture)?;
        Ok(if self.reusable {
            Selection::Reuse
        } else {
            Selection::Live(project)
        })
    }

    fn project_files(&mut self, root: &str) -> Result<Vec<VirtualFile>> {
        let mut pending = vec![(checked_directory(&self.authority, root)?, String::new())];
        let mut files = Vec::new();
        while let Some((directory, prefix)) = pending.pop() {
            for entry in fs::read_dir(&directory).map_err(|error| io_error(&directory, error))? {
                let entry = entry.map_err(|error| io_error(&directory, error))?;
                let name = entry
                    .file_name()
                    .into_string()
                    .map_err(|_| mismatch("non-UTF-8 historical project path"))?;
                if !safe_path(&name) {
                    return Err(mismatch(format!(
                        "unsafe historical project entry `{name}`"
                    )));
                }
                let kind = entry
                    .file_type()
                    .map_err(|error| io_error(&entry.path(), error))?;
                if kind.is_dir() {
                    pending.push((entry.path(), format!("{prefix}{name}/")));
                    continue;
                }
                if !kind.is_file() {
                    return Err(mismatch(format!(
                        "non-regular historical project entry `{prefix}{name}`"
                    )));
                }
                if name == ".DS_Store" {
                    continue;
                }
                let path = format!("{prefix}{name}");
                let bytes = read_bytes(&entry.path())?;
                self.compare(&format!("{root}/{path}"), AssetKind::CaseInput, &bytes)?;
                let mut text = decode_case_source(&bytes);
                references(&path, &mut text, Origin::Project)?;
                files.push(VirtualFile { path, text });
            }
        }
        Ok(files)
    }

    fn sources(
        &mut self,
        basename: &str,
        source: &str,
        configuration: &CaseConfiguration,
    ) -> Result<Selection> {
        let mut files = Vec::new();
        let mut roots = Vec::new();
        let mut pending = Vec::new();
        for mut unit in split_case_units(basename, source) {
            if let Some(path) = unit.virtual_path.strip_prefix("./") {
                unit.virtual_path = path.to_owned();
            }
            if !safe_path(&unit.virtual_path) {
                return Err(mismatch(format!(
                    "unsafe historical unit `{}`",
                    unit.virtual_path
                )));
            }
            let targets = references(&unit.virtual_path, &mut unit.text, Origin::Case)?;
            if has_mount(&unit.text) {
                self.reusable = false;
            }
            if !targets.is_empty() {
                let dir = unit
                    .virtual_path
                    .rsplit_once('/')
                    .map_or("", |(dir, _)| dir);
                let prefix = if dir.is_empty() {
                    "lib/".to_owned()
                } else {
                    format!("{dir}/lib/")
                };
                pending.extend(targets.into_iter().map(|target| (prefix.clone(), target)));
            }
            if is_transpile_file(&unit.virtual_path) {
                roots.push(unit.virtual_path.clone());
            }
            files.push(VirtualFile {
                path: unit.virtual_path,
                text: unit.text,
            });
        }
        self.declarations(&mut files, pending)?;
        if self.reusable {
            return Ok(Selection::Reuse);
        }
        options::sources(files, configuration, roots).map(Selection::Live)
    }

    fn declarations(
        &mut self,
        files: &mut Vec<VirtualFile>,
        mut pending: Vec<(String, String)>,
    ) -> Result<()> {
        let mut loaded = BTreeMap::new();
        let direct: BTreeSet<_> = pending.iter().cloned().collect();
        while let Some(entry) = pending.pop() {
            self.reusable &= direct.contains(&entry);
            let (prefix, target) = entry;
            let path = format!("{prefix}{target}");
            if loaded.get(&path) == Some(&target) {
                continue;
            }
            if !safe_path(&target)
                || !target.to_ascii_lowercase().ends_with(".d.ts")
                || files.iter().any(|file| file.path == path)
            {
                return Err(mismatch(format!(
                    "unsafe or conflicting historical support `{path}`"
                )));
            }
            let logical = format!("tests/lib/{target}");
            let bytes = read_file(&self.authority, &logical)?;
            self.compare(&logical, AssetKind::SupportFile, &bytes)?;
            let mut text = decode_case_source(&bytes);
            let children = references(&target, &mut text, Origin::Declaration)?;
            pending.extend(children.into_iter().map(|child| (prefix.clone(), child)));
            loaded.insert(path.clone(), target);
            files.push(VirtualFile { path, text });
        }
        Ok(())
    }
}

fn has_mount(text: &str) -> bool {
    text.contains("/.lib/") || text.contains("/.ts/")
}

fn needs_scan(text: &str) -> bool {
    has_mount(text)
        || text.contains("../")
        || text.contains('\\')
        || text.contains("\"/")
        || text.contains("'/")
        || text.contains("`/")
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Origin {
    Case,
    Declaration,
    Project,
}

struct References<'a> {
    path: &'a str,
    origin: Origin,
    text: &'a mut String,
    targets: BTreeSet<String>,
}

fn references(path: &str, text: &mut String, origin: Origin) -> Result<BTreeSet<String>> {
    if !needs_scan(text) && origin != Origin::Declaration {
        return Ok(BTreeSet::new());
    }
    if path.ends_with(".json") {
        if has_mount(text) {
            return Err(mismatch(format!("unsupported mount in `{path}`")));
        }
        return Ok(BTreeSet::new());
    }
    let source = SourceText::new(text.as_str())
        .map_err(|_| mismatch(format!("oversize historical input `{path}`")))?;
    let scanned =
        scanner::scan(SourceId::new(0), ScriptKind::TypeScript, Arc::new(source)).into_product();
    let mut refs = References {
        path,
        origin,
        text,
        targets: BTreeSet::new(),
    };
    refs.scan(&scanned)?;
    Ok(refs.targets)
}

impl References<'_> {
    fn scan(&mut self, scanned: &scanner::ScannedSource) -> Result<()> {
        let mut previous = "";
        let mut before = "";
        for token in scanned.tokens() {
            let spelling = scanned
                .token_text(token)
                .ok_or_else(|| mismatch(format!("invalid token in `{}`", self.path)))?;
            match token.kind() {
                TokenKind::Whitespace
                | TokenKind::Shebang
                | TokenKind::BlockComment
                | TokenKind::Unknown => continue,
                TokenKind::LineComment if previous.is_empty() => {
                    let start = scanned
                        .source_text()
                        .utf16_to_byte(token.range().start())
                        .map_err(|error| mismatch(format!("{}: {error}", self.path)))?;
                    self.directive(spelling, start)?;
                    continue;
                }
                TokenKind::LineComment => continue,
                TokenKind::StringLiteral | TokenKind::NoSubstitutionTemplate
                    if matches!(previous, "from" | "import")
                        || previous == "(" && matches!(before, "import" | "require") =>
                {
                    self.import(spelling.trim_matches(['\'', '"', '`']))?
                }
                _ => {}
            }
            before = previous;
            previous = spelling;
        }
        Ok(())
    }

    fn directive(&mut self, comment: &str, start: usize) -> Result<()> {
        if !comment.starts_with("///") || comment.starts_with("////") {
            return Ok(());
        }
        for (name, value, offset) in directive_attributes(comment) {
            match name {
                "path" => self.reference_path(value, start + offset)?,
                "types" if self.origin == Origin::Declaration => {
                    return Err(mismatch(format!(
                        "unsupported declaration type reference `{value}`"
                    )));
                }
                "types" => confined_reference(self.path, value)?,
                _ => {}
            }
        }
        Ok(())
    }

    fn reference_path(&mut self, value: &str, start: usize) -> Result<()> {
        if self.origin == Origin::Case
            && let Some(target) = value.strip_prefix("/.lib/")
        {
            self.text
                .replace_range(start..start + "/.lib/".len(), "./lib/");
            self.targets.insert(target.to_owned());
            return Ok(());
        }
        confined_reference(self.path, value)?;
        if self.origin == Origin::Declaration {
            self.targets.insert(declaration_path(self.path, value)?);
        }
        Ok(())
    }

    fn import(&mut self, value: &str) -> Result<()> {
        confined_reference(self.path, value)?;
        if self.origin == Origin::Declaration && value.starts_with('.') {
            let stem = value
                .strip_suffix(".d.ts")
                .or_else(|| value.strip_suffix(".js"))
                .unwrap_or(value);
            self.targets
                .insert(declaration_path(self.path, &format!("{stem}.d.ts"))?);
        }
        Ok(())
    }
}

fn confined_reference(path: &str, value: &str) -> Result<()> {
    let mut depth = path.matches('/').count();
    let outside = || mismatch(format!("unconfined reference `{value}` in `{path}`"));
    if value.starts_with('/') || value.contains(['\\', '\0']) {
        return Err(outside());
    }
    for component in value.split('/') {
        match component {
            ".." => depth = depth.checked_sub(1).ok_or_else(outside)?,
            "." | "" => {}
            _ => depth += 1,
        }
    }
    Ok(())
}

fn declaration_path(path: &str, value: &str) -> Result<String> {
    let prefix = path.rfind('/').map_or("", |index| &path[..=index]);
    let relative = value.strip_prefix("./").unwrap_or(value);
    if !safe_path(relative) {
        return Err(mismatch(format!(
            "unsafe historical declaration reference `{value}`"
        )));
    }
    Ok(format!("{prefix}{relative}"))
}
