use std::{collections::BTreeMap, path::Path, sync::Arc};

use crate::{
    ErrorCode, Result, VerificationError,
    catalog::{PublicSurface, extract_catalog_cells},
    evidence::{EvidenceRow, TerminalState},
};

use super::{CellAssignment, NonPassState, load_catalog_assignments};

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct LockedPolicy {
    pub state: TerminalState,
    pub surface: PublicSurface,
    pub matcher: String,
    pub citation: String,
    pub owner: String,
    pub reason: String,
    pub evidence_sha256: String,
}

impl CellAssignment {
    pub(crate) fn into_policy(self, id: &str) -> Option<LockedPolicy> {
        let record = Arc::unwrap_or_clone(self.policy?);
        let state = match record.state {
            NonPassState::BlockingFail => TerminalState::BlockingFail,
            NonPassState::InapplicableLanguageService => TerminalState::InapplicableLanguageService,
            NonPassState::InapplicableOutOfScopeHostFeature => {
                TerminalState::InapplicableOutOfScopeHostFeature
            }
            NonPassState::InapplicableV8Internal => TerminalState::InapplicableV8Internal,
            NonPassState::InapplicableCatalogError => TerminalState::InapplicableCatalogError,
            NonPassState::ExternalBlocked => TerminalState::ExternalBlocked,
        };
        Some(LockedPolicy {
            state,
            surface: self.surface,
            matcher: record.matcher.unwrap_or_else(|| id.to_owned()),
            citation: record.citation,
            owner: record.owner,
            reason: record.reason,
            evidence_sha256: record.evidence_sha256,
        })
    }
}

impl LockedPolicy {
    pub(crate) fn detail(&self) -> String {
        serde_json::json!({
            "citation": self.citation,
            "matcher": self.matcher,
            "owner": self.owner,
            "public_surface": self.surface.as_str(),
            "reason": self.reason,
        })
        .to_string()
    }

    pub(crate) fn accepts(&self, row: &EvidenceRow) -> bool {
        self.state == row.state()
            && row.observables().len() == 1
            && row.artifacts().len() == 1
            && row
                .artifacts()
                .first_key_value()
                .is_some_and(|(facet, digest)| {
                    row.observables().contains(facet) && digest == &self.evidence_sha256
                })
            && row.detail() == self.detail()
    }
}

pub(crate) fn validate_policy_row(policy: Option<&LockedPolicy>, row: &EvidenceRow) -> Result<()> {
    let accepted = match policy {
        Some(locked) => locked.accepts(row),
        None => !matches!(
            row.state(),
            TerminalState::InapplicableLanguageService
                | TerminalState::InapplicableOutOfScopeHostFeature
                | TerminalState::InapplicableV8Internal
                | TerminalState::ExternalBlocked
        ),
    };
    if !accepted {
        return Err(VerificationError::new(
            ErrorCode::Transition,
            format!("receipt `{}` disagrees with its current policy", row.key()),
        ));
    }
    Ok(())
}

pub(crate) fn catalog_policies(
    root: &Path,
    catalog: &str,
    identifiers: &[String],
) -> Result<BTreeMap<String, LockedPolicy>> {
    let cells = extract_catalog_cells(root, catalog)?;
    let assignments = load_catalog_assignments(root, catalog, &cells)?;
    if assignments.keys().ne(identifiers) {
        return Err(VerificationError::new(
            ErrorCode::SetMismatch,
            format!("classification universe for `{catalog}` differs from the locked manifest"),
        ));
    }
    Ok(assignments
        .into_iter()
        .filter_map(|(id, assignment)| {
            let policy = assignment.into_policy(&id)?;
            Some((id, policy))
        })
        .collect())
}
