use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    io::{BufWriter, ErrorKind},
    path::{Path, PathBuf},
};

use super::{inventory::Inventory, io_error, schema_error};
use crate::{
    ErrorCode, Gate, GateReport, Result, VerificationError,
    completion::observations::{formal_execution, source_revision},
    evidence::{EvidenceHeader, EvidenceRow, EvidenceWriter, ExecutionBinding, RunBinding},
    fsync,
    ledger_wiring::{FORMAL_CATALOGS, current_named_digests, evidence_rows, project_formal_ledger},
    shard::{ShardIdentity, ShardSpec},
    suite::completion::{current_run_bindings, resolve_runner},
};

pub fn capture_formal_evidence(root: &Path) -> Result<(Vec<GateReport>, Vec<PathBuf>)> {
    let catalogs = FORMAL_CATALOGS
        .map(str::to_owned)
        .into_iter()
        .collect::<BTreeSet<_>>();
    let bindings = current_run_bindings(root, &catalogs)?;
    let (execution, directory) = formal_execution(root, &bindings[FORMAL_CATALOGS[0]])?;
    let inventory = Inventory::read(root)?;
    let receipts = Gate::FORMAL_ORDER
        .into_iter()
        .map(|gate| inventory.execute(root, gate))
        .collect::<Result<Vec<_>>>()?;
    let projection = project_formal_ledger(
        &inventory.universe,
        &receipts,
        &current_named_digests(root)?,
    )?;
    if let Some(row) = projection.rows.iter().find(|row| !row.state.is_pass()) {
        return Err(VerificationError::new(
            ErrorCode::Replay,
            format!("missing named proof for {}", row.id),
        ));
    }
    let rows = evidence_rows(&projection)?;
    if source_revision(root)? != execution.source_sha()
        || current_run_bindings(root, &catalogs)? != bindings
    {
        return Err(VerificationError::new(
            ErrorCode::Digest,
            "candidate changed during formal audit",
        ));
    }
    prepare_parent(root, &directory)?;
    let files = publish(&root.join(directory), &rows, &bindings, &execution)?;
    let reports = receipts
        .into_iter()
        .map(|receipt| GateReport {
            gate: receipt.gate(),
            checks: receipt.checks(),
        })
        .collect();
    Ok((reports, files))
}

fn prepare_parent(root: &Path, relative: &Path) -> Result<()> {
    let parent = relative
        .parent()
        .ok_or_else(|| schema_error(relative, "missing attempt parent"))?;
    let mut current = root.to_owned();
    for part in parent {
        current.push(part);
        match fs::create_dir(&current) {
            Ok(()) => {}
            Err(error)
                if error.kind() == ErrorKind::AlreadyExists
                    && fs::symlink_metadata(&current)
                        .map_err(|e| io_error(&current, e))?
                        .is_dir() => {}
            Err(error) => return Err(io_error(&current, error)),
        }
    }
    Ok(())
}

fn publish(
    directory: &Path,
    rows: &[EvidenceRow],
    bindings: &BTreeMap<String, RunBinding>,
    execution: &ExecutionBinding,
) -> Result<Vec<PathBuf>> {
    let parent = directory
        .parent()
        .ok_or_else(|| schema_error(directory, "missing proof directory parent"))?;
    fs::create_dir(directory).map_err(|error| {
        if error.kind() == ErrorKind::AlreadyExists {
            schema_error(
                directory,
                "formal attempt already exists; start a new attempt",
            )
        } else {
            io_error(directory, error)
        }
    })?;
    fsync::sync_directory(parent).map_err(|e| io_error(parent, e))?;
    let staging = directory.join("streams.partial");
    let complete = directory.join("streams");
    fs::create_dir(&staging).map_err(|e| io_error(&staging, e))?;
    let host = bamts_platform::host_triple();
    let mut files = Vec::new();
    let mut groups = rows.chunk_by(|a, b| a.key().catalog() == b.key().catalog());
    for catalog in FORMAL_CATALOGS {
        let group = groups
            .next()
            .filter(|items| items[0].key().catalog() == catalog)
            .ok_or_else(|| schema_error(&staging, format!("missing evidence group {catalog}")))?;
        let runner = resolve_runner(catalog, "")?;
        let name = format!("{catalog}-{}-{host}.jsonl", runner.as_str());
        let path = staging.join(&name);
        write_catalog(&path, group, &bindings[catalog], execution)?;
        files.push(complete.join(name));
    }
    if groups.next().is_some() {
        return Err(schema_error(&staging, "unexpected formal proof group"));
    }
    fsync::sync_directory(&staging).map_err(|e| io_error(&staging, e))?;
    fs::rename(&staging, &complete).map_err(|e| io_error(&complete, e))?;
    fsync::sync_directory(directory).map_err(|e| io_error(directory, e))?;
    Ok(files)
}

fn write_catalog(
    path: &Path,
    group: &[EvidenceRow],
    binding: &RunBinding,
    execution: &ExecutionBinding,
) -> Result<()> {
    let keys = group
        .iter()
        .map(|row| row.key().clone())
        .collect::<Vec<_>>();
    let shard = ShardIdentity::plan(ShardSpec::unsharded(), &keys)?;
    let header = EvidenceHeader::new(shard, binding.clone(), execution.clone())?;
    let file = fs::File::create_new(path).map_err(|error| io_error(path, error))?;
    let mut writer = EvidenceWriter::new(BufWriter::new(file), header)?;
    for row in group {
        writer.write_row(row)?;
    }
    writer.finish()?;
    fsync::sync_file(path).map_err(|e| io_error(path, e))
}
