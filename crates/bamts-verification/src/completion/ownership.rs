use std::{
    collections::{BTreeMap, BTreeSet, btree_map::Entry},
    ffi::{OsStr, OsString},
    fs,
    path::{Path, PathBuf},
};

use super::{CompletionFailure, Leaf, Program};
use crate::rebuild::{RELEASE_INDEX_PATH, is_generated_run_output};

pub(super) fn validate(root: &Path, program: &Program, failures: &mut Vec<CompletionFailure>) {
    let mut dirs = directory_requests(
        program
            .leaf
            .iter()
            .flat_map(|leaf| &leaf.owns)
            .map(String::as_str),
    );
    let mut owners = BTreeMap::<String, &str>::new();
    let mut files = Vec::new();
    for leaf in &program.leaf {
        if leaf.owns.is_empty() && leaf.generated.is_empty() {
            failures.push(CompletionFailure::OwnershipPathGap {
                leaf: leaf.id.clone(),
            });
        }
        for source in &leaf.owns {
            let start = files.len();
            if expand(root, source, &mut dirs, &mut files).is_none()
                || files.len() == start
                || files[start..]
                    .iter()
                    .any(|file| is_generated_run_output(file.as_bytes()))
            {
                files.truncate(start);
                failures.push(CompletionFailure::OrphanOwnership {
                    leaf: leaf.id.clone(),
                    path: source.clone(),
                });
            }
        }
        register_generated(leaf, &mut files, failures);
        for path in files.drain(..) {
            match owners.entry(path) {
                Entry::Vacant(entry) => {
                    entry.insert(&leaf.id);
                }
                Entry::Occupied(entry) => failures.push(CompletionFailure::OwnershipConflict {
                    path: entry.key().clone(),
                    first: (*entry.get()).to_owned(),
                    second: leaf.id.clone(),
                }),
            }
        }
    }
}

fn register_generated(leaf: &Leaf, files: &mut Vec<String>, failures: &mut Vec<CompletionFailure>) {
    let orphan = |path: &str| CompletionFailure::OrphanOwnership {
        leaf: leaf.id.clone(),
        path: path.to_owned(),
    };
    if leaf.id == "F3.2" && leaf.generated.is_empty() {
        failures.push(orphan(RELEASE_INDEX_PATH));
    }
    for output in &leaf.generated {
        if leaf.id != "F3.2" || output != RELEASE_INDEX_PATH {
            failures.push(orphan(output));
        }
        files.push(output.clone());
    }
}

#[derive(Default)]
struct Directory<'a> {
    literals: BTreeSet<&'a OsStr>,
    globs: Vec<(&'a str, &'a str)>,
    entries: Option<BTreeMap<OsString, fs::FileType>>,
}

fn directory_requests<'a>(
    paths: impl Iterator<Item = &'a str>,
) -> BTreeMap<&'a str, Directory<'a>> {
    let mut dirs = BTreeMap::new();
    for source in paths {
        let mut start = 0;
        for part in source.split_terminator('/') {
            let dir = dirs
                .entry(&source[..start])
                .or_insert_with(Directory::default);
            if let Some(pattern) = part.split_once('*') {
                dir.globs.push(pattern);
                break;
            }
            dir.literals.insert(OsStr::new(part));
            start += part.len() + 1;
        }
    }
    dirs
}

fn matches_glob(name: &OsStr, (prefix, suffix): (&str, &str)) -> bool {
    name.as_encoded_bytes()
        .strip_prefix(prefix.as_bytes())
        .is_some_and(|rest| rest.ends_with(suffix.as_bytes()))
}

impl Directory<'_> {
    fn read(&mut self, path: &Path) -> Option<&BTreeMap<OsString, fs::FileType>> {
        if self.entries.is_none() {
            let mut entries = BTreeMap::new();
            for entry in path.read_dir().ok()? {
                let entry = entry.ok()?;
                let name = entry.file_name();
                if self.literals.contains(name.as_os_str())
                    || self
                        .globs
                        .iter()
                        .any(|&pattern| matches_glob(&name, pattern))
                {
                    entries.insert(name, entry.file_type().ok()?);
                }
            }
            self.entries = Some(entries);
        }
        self.entries.as_ref()
    }
}

fn resolve(
    root: &Path,
    relative: &str,
    dirs: &mut BTreeMap<&str, Directory<'_>>,
) -> Option<(PathBuf, fs::FileType)> {
    let mut path = root.to_owned();
    let mut kind = root.metadata().ok()?.file_type();
    let mut start = 0;
    for part in relative.split_terminator('/') {
        if !kind.is_dir() || matches!(part, "" | "." | "..") || part.contains(['\\', ':', '*']) {
            return None;
        }
        let dir = dirs.get_mut(&relative[..start])?;
        kind = *dir.read(&path)?.get(OsStr::new(part))?;
        path.push(part);
        start += part.len() + 1;
    }
    Some((path, kind))
}

pub(super) fn open_artifact(root: &Path, relative: &str) -> crate::Result<fs::File> {
    let invalid = || {
        crate::VerificationError::new(
            crate::ErrorCode::SetMismatch,
            format!("expected a regular repository artifact at `{relative}`"),
        )
    };
    if relative.is_empty() || relative.ends_with('/') {
        return Err(invalid());
    }
    let mut dirs = directory_requests(std::iter::once(relative));
    let (path, kind) = resolve(root, relative, &mut dirs).ok_or_else(invalid)?;
    if !kind.is_file() {
        return Err(invalid());
    }
    fs::File::open(&path).map_err(|error| crate::schema::io_error(&path, error))
}

fn expand(
    root: &Path,
    source: &str,
    dirs: &mut BTreeMap<&str, Directory<'_>>,
    files: &mut Vec<String>,
) -> Option<()> {
    if source.is_empty() || source == RELEASE_INDEX_PATH {
        return None;
    }
    if let Some(glob @ (_, suffix)) = source.split_once('*') {
        if suffix.contains(['*', '/']) || source.contains(['\\', ':']) {
            return None;
        }
        return expand_glob(root, glob, dirs, files);
    }
    let (path, kind) = resolve(root, source, dirs)?;
    if kind.is_file() && !source.ends_with('/') {
        fs::File::open(path).ok()?;
        files.push(source.to_owned());
        return Some(());
    }
    if !kind.is_dir() || Path::new(RELEASE_INDEX_PATH).starts_with(source) {
        return None;
    }
    expand_directory(root, path, files)
}

fn expand_glob(
    root: &Path,
    (stem, suffix): (&str, &str),
    dirs: &mut BTreeMap<&str, Directory<'_>>,
    files: &mut Vec<String>,
) -> Option<()> {
    let (base, prefix) = stem.split_at(stem.rfind('/').map_or(0, |slash| slash + 1));
    let pattern = (prefix, suffix);
    if let Some(output) = RELEASE_INDEX_PATH.strip_prefix(base)
        && !output.contains('/')
        && matches_glob(OsStr::new(output), pattern)
    {
        return None;
    }
    let (path, kind) = resolve(root, base, dirs)?;
    if !kind.is_dir() {
        return None;
    }
    for (name, kind) in dirs.get_mut(base)?.read(&path)? {
        if !matches_glob(name, pattern) {
            continue;
        }
        let name = name.to_str()?;
        if name.contains(['\\', ':', '*']) {
            return None;
        }
        if kind.is_file() {
            fs::File::open(path.join(name)).ok()?;
            files.push(format!("{base}{name}"));
        } else if !kind.is_dir() {
            return None;
        }
    }
    Some(())
}

fn expand_directory(root: &Path, path: PathBuf, files: &mut Vec<String>) -> Option<()> {
    let mut pending = vec![path];
    while let Some(dir) = pending.pop() {
        for entry in dir.read_dir().ok()? {
            let entry = entry.ok()?;
            if entry.file_name().to_str()?.contains(['\\', ':', '*']) {
                return None;
            }
            let kind = entry.file_type().ok()?;
            let path = entry.path();
            if kind.is_file() {
                fs::File::open(&path).ok()?;
                files.push(path.strip_prefix(root).ok()?.to_str()?.replace('\\', "/"));
            } else if kind.is_dir() {
                pending.push(path);
            } else {
                return None;
            }
        }
    }
    Some(())
}
