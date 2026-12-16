use std::{collections::BTreeSet, path::Path};

use super::{FormalCatalog, MANIFEST_PATH, require_identifier, require_same_set};
use crate::{ErrorCode, Result, VerificationError};

pub(super) fn verify(lean: &FormalCatalog, redex: &FormalCatalog) -> Result<()> {
    let mut expected = BTreeSet::new();
    for id in &redex.identifiers {
        let Some(("ecmascript/semantics.rkt" | "ecmascript/modules.rkt", rule)) =
            id.split_once("::rule::")
        else {
            continue;
        };
        require_identifier(rule, "simulation rule", Path::new(MANIFEST_PATH))?;
        if !expected.insert(format!("Bamti/Compiler/Correctness.lean::simulate_{rule}")) {
            return Err(VerificationError::new(
                ErrorCode::Duplicate,
                format!("duplicate simulation target for {rule}"),
            ));
        }
    }
    let observed = lean
        .identifiers
        .iter()
        .filter(|id| id.contains("::simulate_"))
        .cloned()
        .collect();
    require_same_set("derived Lean simulation theorems", &expected, &observed)
}
