use std::{
    collections::{BTreeMap, BTreeSet},
    path::Path,
};

use super::{
    FormalCatalog, audit_forbidden_material, audit_g1, checked_add, controls, correspondence, lean,
    parse_redex_controls, redex, require_same_set, rooted_file, schema_error, simulation,
    validate_lean_catalog_authority, validate_quint_catalog_authority, validate_quint_controls,
    validate_redex_catalog_authority, validate_relative_path,
};
use crate::{
    ErrorCode, Gate, Result, VerificationError,
    catalog::load_local_catalog_inputs,
    formal_bridge::{audit_formal_artifacts, qualify_replay_canary},
    ledger_wiring::{
        FormalAuditReceipt, FormalObligation, assert_locked_p07_inventory, digest_named_artifact,
        formal_obligation, p07_universe,
    },
    schema::{self, Catalog, MANIFEST_PATH, VerificationManifest},
    shard::ObligationKey,
};

pub(super) struct Inventory {
    pub universe: Vec<FormalObligation>,
    quint: FormalCatalog,
    lean: FormalCatalog,
    redex: FormalCatalog,
}

impl Inventory {
    pub(super) fn read(root: &Path) -> Result<Self> {
        let path = root.join(MANIFEST_PATH);
        let bytes = schema::read_bytes(&path)?;
        let manifest: VerificationManifest = schema::parse_json(&path, &bytes)?;
        let (pins, digest) = schema::load_sources(root)?;
        schema::validate_manifest(&manifest, &path, &digest, &pins)?;
        let universe = p07_universe(&manifest)?;
        assert_locked_p07_inventory(&universe)?;
        let mut catalogs = BTreeMap::new();
        for catalog in load_local_catalog_inputs(root)? {
            if !manifest.catalogs.contains(&catalog) {
                return Err(VerificationError::new(
                    ErrorCode::Digest,
                    format!("{} differs from the current formal authority", catalog.id),
                ));
            }
            let checked = declarations(&path, &catalog)?;
            catalogs.insert(catalog.id, checked);
        }
        let mut take = |id: &str| {
            catalogs
                .remove(id)
                .ok_or_else(|| schema_error(&path, format!("missing catalog {id}")))
        };
        Ok(Self {
            universe,
            quint: take("formal-quint")?,
            lean: take("formal-lean")?,
            redex: take("formal-redex")?,
        })
    }

    pub(super) fn execute(&self, root: &Path, gate: Gate) -> Result<FormalAuditReceipt> {
        let digest = digest_named_artifact(root, gate)?;
        let (checks, covered) = match gate {
            Gate::G1 => (audit_g1(root)?, self.compiled_keys(root)?),
            Gate::G2 => keys("formal-quint", simulation::measure(root, &self.quint)?)?,
            Gate::G3 => keys("formal-lean", lean::measure(root, &self.lean)?)?,
            Gate::G4 => (self.authority(root)?, self.compiled_keys(root)?),
            Gate::G5 => keys("formal-redex", redex::measure(root, &self.redex)?)?,
            Gate::G6 => self.replay(root)?,
            Gate::G0 => {
                return Err(VerificationError::new(
                    ErrorCode::Usage,
                    "G0 is not a formal audit",
                ));
            }
        };
        FormalAuditReceipt::new(gate, checks, digest, covered)
    }

    fn compiled_keys(&self, root: &Path) -> Result<BTreeSet<ObligationKey>> {
        let mut keys = BTreeSet::new();
        for (name, catalog, folder) in [
            ("formal-quint", &self.quint, "formal/quint"),
            ("formal-lean", &self.lean, "formal/lean"),
            ("formal-redex", &self.redex, "formal/redex"),
        ] {
            let base = root.join(folder);
            for id in &catalog.identifiers {
                let label = id.strip_prefix("control::").unwrap_or(id);
                let (file, _) = label.split_once("::").ok_or_else(|| {
                    schema_error(&base, format!("invalid formal identifier {id}"))
                })?;
                if !catalog.declared_files.contains(file) {
                    return Err(schema_error(
                        &base,
                        format!("undeclared formal source for {id}"),
                    ));
                }
                rooted_file(&base, file)?;
                keys.insert(formal_obligation(name, id)?.key().clone());
            }
        }
        Ok(keys)
    }

    fn authority(&self, root: &Path) -> Result<usize> {
        let mut checks = audit_forbidden_material(root)?;
        for count in [
            validate_quint_catalog_authority(root, &self.quint)?,
            validate_lean_catalog_authority(root, &self.lean)?,
            validate_redex_catalog_authority(root, &self.redex)?,
            validate_quint_controls(root, &self.quint)?,
        ] {
            checks = checked_add(checks, count)?;
        }
        correspondence::verify(&self.lean, &self.redex)?;
        checked_add(checks, 1)
    }

    fn replay(&self, root: &Path) -> Result<(usize, BTreeSet<ObligationKey>)> {
        let reports = audit_formal_artifacts(root, &[Gate::G6])?;
        let [report] = reports.as_slice() else {
            return Err(VerificationError::new(
                ErrorCode::Replay,
                "missing G6 transition audit",
            ));
        };
        if report.gate != Gate::G6 || report.checks == 0 {
            return Err(VerificationError::new(
                ErrorCode::Replay,
                "invalid G6 transition audit",
            ));
        }
        qualify_replay_canary(root)?;
        let mut replayed = BTreeSet::new();
        for (catalog, ids) in [
            ("formal-quint", controls::replay(root, &self.quint)?),
            ("formal-redex", redex::replay(root, &self.redex)?),
            ("formal-lean", lean::replay(root, &self.lean)?),
        ] {
            replayed.extend(keys(catalog, ids)?.1);
        }
        Ok((checked_add(report.checks, replayed.len())?, replayed))
    }
}

fn keys(catalog: &str, ids: BTreeSet<String>) -> Result<(usize, BTreeSet<ObligationKey>)> {
    let keys = ids
        .iter()
        .map(|id| Ok(formal_obligation(catalog, id)?.key().clone()))
        .collect::<Result<_>>()?;
    Ok((ids.len(), keys))
}

fn declarations(path: &Path, catalog: &Catalog) -> Result<FormalCatalog> {
    let fields = super::json_object(&catalog.extractor, path, "formal extractor")?;
    let files = super::json_array(
        super::required_json(fields, "declared_files", path)?,
        path,
        "declared_files",
    )?;
    let mut declared_files = BTreeSet::new();
    for file in files {
        let name = super::json_string(file, path, "declared source")?;
        validate_relative_path(&name, "formal source", path)?;
        if !declared_files.insert(name) {
            return Err(VerificationError::new(
                ErrorCode::Duplicate,
                "duplicate formal source",
            ));
        }
    }
    let redex_controls = if catalog.id == "formal-redex" {
        let rules = super::json_array(
            super::required_json(fields, "named_rules", path)?,
            path,
            "named_rules",
        )?;
        let names = rules
            .iter()
            .map(|id| super::json_string(id, path, "rule id"))
            .collect::<Result<BTreeSet<_>>>()?;
        let expected = catalog
            .identifiers
            .iter()
            .filter(|id| id.contains("::rule::"))
            .cloned()
            .collect();
        require_same_set("named Redex rules", &expected, &names)?;
        if names.len() != rules.len() {
            return Err(VerificationError::new(
                ErrorCode::Duplicate,
                "duplicate Redex rule",
            ));
        }
        Some(parse_redex_controls(fields, path)?)
    } else {
        None
    };
    if catalog.id == "formal-lean" {
        let spec = super::json_object(
            super::required_json(fields, "derived_simulation_lemmas", path)?,
            path,
            "simulation extractor",
        )?;
        for (field, expected) in [
            ("source_catalog", "formal-redex"),
            (
                "source_match",
                r"^ecmascript/(semantics|modules)\.rkt::rule::(?P<rule>.+)$",
            ),
            (
                "transform",
                "Bamti/Compiler/Correctness.lean::simulate_<rule>",
            ),
        ] {
            if !spec.get(field).is_some_and(|value| value == expected) {
                return Err(schema_error(
                    path,
                    format!("unsupported simulation {field}"),
                ));
            }
        }
    }
    Ok(FormalCatalog {
        identifiers: catalog.identifiers.iter().cloned().collect(),
        declared_files,
        redex_controls,
    })
}
