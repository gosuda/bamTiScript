use std::{
    collections::{BTreeMap, BTreeSet},
    path::Path,
};

use super::{
    FormalCatalog, LeanAxiomInput, STANDARD_LEAN_ASSUMPTIONS, find_path_tool, parse_lean_axioms,
    read_lean_assumptions, require_identifier, require_same_set, rooted_directory, rooted_file,
    run_tool, schema_error, string_set, validate_lean_assumptions,
};
use crate::{ErrorCode, Result, VerificationError};

pub(super) fn measure(root: &Path, catalog: &FormalCatalog) -> Result<BTreeSet<String>> {
    let assumptions = read_lean_assumptions(root)?;
    let theorems = validate_lean_assumptions(root, catalog, &assumptions)?;
    let dir = rooted_directory(root, "formal/lean")?;
    let lake = find_path_tool("lake")?;
    run_tool(&dir, &lake, &["build".into()], "lake build for G3")?;
    let source = LeanAxiomInput::create(&dir, &theorems)?;
    let output = run_tool(
        &dir,
        &lake,
        &[
            "env".into(),
            "lean".into(),
            source.path().as_os_str().into(),
        ],
        "lake env lean axiom audit",
    )?;
    let observed = parse_lean_axioms(&output, &theorems)?;
    let allowed = string_set(&STANDARD_LEAN_ASSUMPTIONS);
    let mut union = BTreeSet::new();
    let mut ids = BTreeSet::new();
    let declarations: BTreeMap<_, _> = theorems
        .iter()
        .map(|t| (t.full_name.as_str(), &t.id))
        .collect();
    for (name, axioms) in observed {
        if !axioms.is_subset(&allowed) {
            return Err(schema_error(
                &dir,
                format!("Lean theorem {name} has an unexpected kernel assumption"),
            ));
        }
        union.extend(axioms);
        let id = declarations
            .get(name.as_str())
            .ok_or_else(|| schema_error(&dir, format!("unbound Lean theorem {name}")))?;
        ids.insert((*id).clone());
    }
    if union != allowed {
        return Err(VerificationError::new(
            ErrorCode::Schema,
            "Lean audit did not observe exactly the approved kernel assumptions",
        ));
    }
    require_same_set("measured Lean theorems", &catalog.identifiers, &ids)?;
    Ok(ids)
}

pub(super) fn replay(root: &Path, catalog: &FormalCatalog) -> Result<BTreeSet<String>> {
    let ids = measure(root, catalog)?;
    let dir = rooted_directory(root, "formal/lean")?;
    let lake = find_path_tool("lake")?;
    let mut checked = BTreeSet::new();
    for file in &catalog.declared_files {
        let path = rooted_file(&dir, file)?;
        let stem = file
            .strip_suffix(".lean")
            .ok_or_else(|| schema_error(&path, "expected a Lean source file"))?;
        for component in stem.split('/') {
            require_identifier(component, "Lean module component", &path)?;
        }
        let module = stem.replace('/', ".");
        run_tool(
            &dir,
            &lake,
            &["env".into(), "leanchecker".into(), module.as_str().into()],
            &format!("kernel replay of {module}"),
        )?;
        checked.insert(file.as_str());
    }
    for id in &ids {
        if !id
            .split_once("::")
            .is_some_and(|(file, _)| checked.contains(file))
        {
            return Err(VerificationError::new(
                ErrorCode::Replay,
                format!("Lean theorem {id} has no checked module"),
            ));
        }
    }
    Ok(ids)
}
