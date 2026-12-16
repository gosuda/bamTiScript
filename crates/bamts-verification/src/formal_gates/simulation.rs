use std::{collections::BTreeSet, ffi::OsString, path::Path};

use super::{
    FormalCatalog, QuintRun, QuintRunsDocument, Value, liveness_bindings, load_quint_models,
    parse_quint_witness_line, quint_launcher, read_bytes, read_quint_runs, require_same_set,
    root_relative, rooted_directory, rooted_file, rooted_qnt_path, run_tool, schema_error,
    validate_quint_liveness_output, validate_quint_runs, validate_simulated_catalog_coverage,
};
use crate::{ErrorCode, Result, VerificationError, schema, suite::TempDir};

pub(super) fn measure(root: &Path, catalog: &FormalCatalog) -> Result<BTreeSet<String>> {
    let runs = read_quint_runs(root)?;
    let models = load_quint_models(root)?;
    validate_quint_runs(root, &runs, &models)?;
    let live = liveness_bindings(&runs, &catalog.identifiers)?;
    let names = validate_simulated_catalog_coverage(&runs, catalog, &live)?;
    let quint = quint_launcher(root)?;
    let mut measured = liveness(root, &quint, &runs)?;
    for run in &runs.runs {
        for witness in safety(root, &quint, run)? {
            let id = names.get(&witness).ok_or_else(|| {
                VerificationError::new(
                    ErrorCode::SetMismatch,
                    format!("undeclared Quint witness {witness}"),
                )
            })?;
            if !measured.insert(id.clone()) {
                return Err(VerificationError::new(
                    ErrorCode::Duplicate,
                    format!("duplicate Quint result {id}"),
                ));
            }
        }
    }
    require_same_set("measured Quint properties", &catalog.identifiers, &measured)?;
    for (model, source) in models {
        if !source.runs.is_empty() {
            let path = rooted_qnt_path(root, &model)?;
            run_tool(
                root,
                &quint,
                &[
                    "test".into(),
                    root_relative(root, &path)?.into_os_string(),
                    "--backend".into(),
                    "rust".into(),
                ],
                &format!("Quint test {model}"),
            )?;
        }
    }
    Ok(measured)
}

fn arguments(model: &str, run: &QuintRun, steps: u64, samples: u64) -> Vec<OsString> {
    vec![
        "run".into(),
        model.into(),
        "--main".into(),
        run.main_module.as_str().into(),
        "--init".into(),
        run.init.as_str().into(),
        "--step".into(),
        run.step.as_str().into(),
        "--backend".into(),
        "rust".into(),
        "--n-threads".into(),
        "1".into(),
        "--max-steps".into(),
        steps.to_string().into(),
        "--max-samples".into(),
        samples.to_string().into(),
    ]
}

pub(super) fn liveness(
    root: &Path,
    quint: &Path,
    runs: &QuintRunsDocument,
) -> Result<BTreeSet<String>> {
    let mut observed = BTreeSet::new();
    for run in &runs.runs {
        let Some(witness) = &run.liveness_witness else {
            continue;
        };
        let path = rooted_qnt_path(root, &run.model)?;
        let mut argv = arguments(
            &super::path_to_utf8(&root_relative(root, &path)?, "Quint model")?,
            run,
            witness.max_steps,
            witness.max_samples,
        );
        argv.extend([
            "--seed".into(),
            witness.seed.as_str().into(),
            "--witnesses".into(),
            witness.name.as_str().into(),
        ]);
        let id = format!("{}::{}", run.model, witness.name);
        let output = run_tool(root, quint, &argv, &format!("Quint liveness {id}"))?;
        validate_quint_liveness_output(&output, witness)?;
        if !observed.insert(id.clone()) {
            return Err(VerificationError::new(
                ErrorCode::Duplicate,
                format!("duplicate liveness result {id}"),
            ));
        }
    }
    Ok(observed)
}

fn safety(root: &Path, quint: &Path, run: &QuintRun) -> Result<BTreeSet<String>> {
    rooted_qnt_path(root, &run.model)?;
    let path = rooted_file(root, &run.trace)?;
    let bytes = read_bytes(&path)?;
    if schema::sha256_hex(&bytes) != run.trace_sha256 {
        return Err(VerificationError::new(
            ErrorCode::Digest,
            format!("stale Quint trace {}", run.trace),
        ));
    }
    let stored = trace(&path, &bytes)?;
    let source = stored["#meta"]["source"]
        .as_str()
        .ok_or_else(|| schema_error(&path, "missing trace source"))?;
    let cwd = if source == run.model {
        rooted_directory(root, "formal/quint")?
    } else if source == format!("formal/quint/{}", run.model) {
        root.to_owned()
    } else {
        return Err(schema_error(
            &path,
            format!("trace belongs to {source}, not {}", run.model),
        ));
    };
    let temp = TempDir::new("named-quint")?;
    let mut argv = arguments(source, run, run.max_steps, run.max_samples);
    argv.extend(["--seed".into(), run.seed.as_str().into()]);
    if stored["vars"]
        .as_array()
        .is_some_and(|vars| vars.iter().any(|v| v == "mbt::actionTaken"))
    {
        argv.push("--mbt".into());
    }
    argv.extend([
        "--out-itf".into(),
        temp.path().join("trace_{seq}.itf.json").into_os_string(),
    ]);
    for flag in ["--invariants", "--witnesses"] {
        argv.push(flag.into());
        argv.extend(run.invariants.iter().map(OsString::from));
    }
    let output = run_tool(&cwd, quint, &argv, &format!("Quint safety {}", run.model))?;
    let generated = rooted_file(temp.path(), "trace_0.itf.json")?;
    if trace(&generated, &read_bytes(&generated)?)? != stored {
        return Err(VerificationError::new(
            ErrorCode::Replay,
            format!("Quint state replay differs for {}", run.model),
        ));
    }
    safety_witnesses(&output.stdout, run)
}

fn trace(path: &Path, bytes: &[u8]) -> Result<Value> {
    let mut value: Value = schema::parse_json(path, bytes)?;
    if value
        .get("states")
        .and_then(Value::as_array)
        .is_none_or(|s| s.len() < 2)
    {
        return Err(schema_error(
            path,
            "expected a nonempty Quint transition trace",
        ));
    }
    let meta = value
        .get_mut("#meta")
        .and_then(Value::as_object_mut)
        .ok_or_else(|| schema_error(path, "missing trace metadata"))?;
    if !meta.get("status").is_some_and(|v| v == "ok")
        || !meta.remove("description").is_some_and(|v| v.is_string())
        || !meta.remove("timestamp").is_some_and(|v| v.is_u64())
    {
        return Err(schema_error(path, "invalid Quint trace metadata"));
    }
    Ok(value)
}

fn safety_witnesses(bytes: &[u8], run: &QuintRun) -> Result<BTreeSet<String>> {
    let text = std::str::from_utf8(bytes).map_err(|e| {
        VerificationError::new(ErrorCode::ToolFailed, format!("Quint witnesses: {e}"))
    })?;
    let mut observed = BTreeSet::new();
    for line in text.lines().filter(|line| line.contains(" was witnessed")) {
        let witness = parse_quint_witness_line(line)?;
        if witness.witnessed != run.max_samples || witness.explored != run.max_samples {
            return Err(VerificationError::new(
                ErrorCode::ToolFailed,
                format!(
                    "incomplete Quint witness {} for {}",
                    witness.name, run.model
                ),
            ));
        }
        if !observed.insert(witness.name) {
            return Err(VerificationError::new(
                ErrorCode::Duplicate,
                format!("duplicate Quint witness in {}", run.model),
            ));
        }
    }
    require_same_set(
        "executed Quint invariants",
        &run.invariants.iter().cloned().collect(),
        &observed,
    )?;
    Ok(observed)
}
