use std::{collections::BTreeSet, path::Path};

use super::{
    FormalCatalog, racket_tools, require_same_set, rooted_file, run_tool, verify_racket_pin,
};
use crate::{ErrorCode, Result, VerificationError};

pub(super) fn measure(root: &Path, catalog: &FormalCatalog) -> Result<BTreeSet<String>> {
    let (raco, racket) = racket_tools()?;
    verify_racket_pin(root, &racket)?;
    run_tool(
        root,
        &raco,
        &[
            "test".into(),
            "--process".into(),
            "--check-stderr".into(),
            "--timeout".into(),
            "120".into(),
            "formal/redex".into(),
        ],
        "raco test formal/redex",
    )?;
    observe(root, &racket, catalog)
}

pub(super) fn replay(root: &Path, catalog: &FormalCatalog) -> Result<BTreeSet<String>> {
    let (_, racket) = racket_tools()?;
    verify_racket_pin(root, &racket)?;
    observe(root, &racket, catalog)
}

fn observe(root: &Path, racket: &Path, catalog: &FormalCatalog) -> Result<BTreeSet<String>> {
    let script = rooted_file(root, "crates/bamts-verification/src/formal_gates/redex.rkt")?;
    let mut arguments = vec![script.into_os_string()];
    for file in &catalog.declared_files {
        rooted_file(&root.join("formal/redex"), file)?;
        arguments.push(file.into());
    }
    arguments.extend(catalog.identifiers.iter().map(Into::into));
    let output = run_tool(root, racket, &arguments, "named Redex checks")?;
    if !output.stderr.is_empty() {
        return Err(VerificationError::new(
            ErrorCode::ToolFailed,
            super::bounded_child_output(&output),
        ));
    }
    let text = std::str::from_utf8(&output.stdout).map_err(|error| {
        VerificationError::new(
            ErrorCode::ToolFailed,
            format!("invalid Redex output: {error}"),
        )
    })?;
    let mut observed = BTreeSet::new();
    for name in text.lines() {
        if !observed.insert(name.to_owned()) {
            return Err(VerificationError::new(
                ErrorCode::Duplicate,
                format!("duplicate Redex outcome `{name}`"),
            ));
        }
    }
    require_same_set(
        "executed Redex obligations",
        &catalog.identifiers,
        &observed,
    )?;
    Ok(observed)
}
