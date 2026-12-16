use std::{
    collections::{BTreeMap, BTreeSet},
    path::Path,
};

use super::{
    FormalCatalog, QUINT_MUTATIONS_PATH, QUINT_WITNESSES_PATH, Value, catalog_id, io_error,
    parse_quint_count, parse_strict_json, quint_launcher, read_mutations, read_normal_witnesses,
    read_quint_runs, require_identifier, require_same_set, root_relative, rooted_file,
    rooted_qnt_path, run_tool, schema_error, simulation,
};
use crate::{ErrorCode, Result, VerificationError, suite::TempDir};

#[derive(PartialEq, Eq, PartialOrd, Ord)]
struct Run<'a> {
    file: &'a str,
    module: &'a str,
    seed: &'a str,
    samples: u64,
    steps: u64,
}

pub(super) fn replay(root: &Path, catalog: &FormalCatalog) -> Result<BTreeSet<String>> {
    let quint = quint_launcher(root)?;
    let mut observed = simulation::liveness(root, &quint, &read_quint_runs(root)?)?;
    let witnesses = read_normal_witnesses(root)?;
    let faults = read_mutations(root)?;
    let mut groups = BTreeMap::<Run<'_>, BTreeSet<String>>::new();
    let mut normal = BTreeSet::new();
    let mut killed = BTreeSet::new();
    let path = root.join(QUINT_WITNESSES_PATH);
    for case in witnesses.witnesses.iter().filter(|w| w.kind == "safety") {
        let name = case
            .run
            .as_ref()
            .ok_or_else(|| schema_error(&path, "missing normal run"))?;
        let run = Run {
            file: &case.witness_model,
            module: &case.main_module,
            seed: &case.seed,
            samples: case.max_samples,
            steps: case.max_steps,
        };
        normal.insert(catalog_id(&case.model, &case.invariant, &path)?);
        groups.entry(run).or_default().insert(name.clone());
    }
    let path = root.join(QUINT_MUTATIONS_PATH);
    for case in &faults.mutations {
        let run = Run {
            file: &case.fault_model,
            module: &case.main_module,
            seed: &case.seed,
            samples: case.max_samples,
            steps: case.max_steps,
        };
        killed.insert(catalog_id(&case.model, &case.invariant, &path)?);
        groups
            .entry(run)
            .or_default()
            .insert(case.fault_run.clone());
    }
    require_same_set("Quint normal and fault pairs", &normal, &killed)?;
    for (run, names) in groups {
        run.check(root, &quint, &names)?;
    }
    observed.extend(normal);
    require_same_set(
        "replayed Quint obligations",
        &catalog.identifiers,
        &observed,
    )?;
    Ok(observed)
}

impl Run<'_> {
    fn check(&self, root: &Path, quint: &Path, names: &BTreeSet<String>) -> Result<()> {
        let path = rooted_qnt_path(root, self.file)?;
        for name in names {
            require_identifier(name, "Quint test name", &path)?;
        }
        let temp = TempDir::new("quint-controls")?;
        let pattern = names
            .iter()
            .map(String::as_str)
            .collect::<Vec<_>>()
            .join("|");
        let output = run_tool(
            root,
            quint,
            &[
                "test".into(),
                root_relative(root, &path)?.into_os_string(),
                "--main".into(),
                self.module.into(),
                "--backend".into(),
                "rust".into(),
                "--seed".into(),
                self.seed.into(),
                "--max-samples".into(),
                self.samples.to_string().into(),
                "--match".into(),
                format!("^({pattern})$").into(),
                "--out-itf".into(),
                temp.path().join("{test}_{seq}.itf.json").into_os_string(),
            ],
            &format!("Quint controls {}", self.file),
        )?;
        let text = std::str::from_utf8(&output.stdout)
            .map_err(|e| schema_error(&path, format!("invalid Quint result: {e}")))?;
        let mut passed = BTreeSet::new();
        for result in text
            .lines()
            .filter_map(|line| line.trim().strip_prefix("ok "))
        {
            let (name, count) = result
                .strip_suffix(" test(s)")
                .and_then(|s| s.split_once(" passed "))
                .ok_or_else(|| schema_error(&path, "invalid Quint test output"))?;
            if parse_quint_count(count)? != self.samples || !passed.insert(name.to_owned()) {
                return Err(VerificationError::new(
                    ErrorCode::SetMismatch,
                    format!("unexpected Quint test result {result}"),
                ));
            }
        }
        require_same_set("executed Quint runs", names, &passed)?;
        self.verify_traces(temp.path(), names)
    }

    fn verify_traces(&self, directory: &Path, names: &BTreeSet<String>) -> Result<()> {
        let source = format!("formal/quint/{}", self.file);
        let mut traced = BTreeSet::new();
        for entry in std::fs::read_dir(directory).map_err(|e| io_error(directory, e))? {
            let entry = entry.map_err(|e| io_error(directory, e))?;
            let file_name = entry.file_name();
            let name = file_name
                .to_str()
                .ok_or_else(|| schema_error(directory, "invalid Quint trace file name"))?;
            let (test, seq) = name
                .strip_suffix(".itf.json")
                .and_then(|stem| stem.rsplit_once('_'))
                .ok_or_else(|| schema_error(directory, "invalid Quint trace file name"))?;
            if seq.is_empty() || !seq.bytes().all(|b| b.is_ascii_digit()) {
                return Err(schema_error(directory, "invalid Quint trace file name"));
            }
            if !traced.insert(test.to_owned()) {
                return Err(VerificationError::new(
                    ErrorCode::Duplicate,
                    format!("duplicate Quint trace for test {test}"),
                ));
            }
            let path = rooted_file(directory, name)?;
            self.verify_depth(&path, &source)?;
        }
        require_same_set("generated Quint traces", names, &traced)
    }

    fn verify_depth(&self, path: &Path, source: &str) -> Result<()> {
        let value = parse_strict_json(path)?;
        let meta = value
            .get("#meta")
            .and_then(Value::as_object)
            .ok_or_else(|| schema_error(path, "missing Quint trace metadata"))?;
        if meta.get("status").and_then(Value::as_str) != Some("ok")
            || meta.get("source").and_then(Value::as_str) != Some(source)
        {
            return Err(schema_error(path, "invalid Quint trace status or source"));
        }
        let states = value
            .get("states")
            .and_then(Value::as_array)
            .ok_or_else(|| schema_error(path, "missing Quint trace states"))?;
        let depth = u64::try_from(states.len())
            .map_err(|e| schema_error(path, format!("invalid Quint trace depth: {e}")))?;
        if depth < 2 || depth - 1 > self.steps {
            return Err(schema_error(
                path,
                format!(
                    "invalid Quint trace depth {} for maximum {} steps",
                    depth.saturating_sub(1),
                    self.steps
                ),
            ));
        }
        Ok(())
    }
}
