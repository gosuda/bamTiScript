use std::{
    collections::{BTreeMap, BTreeSet},
    path::Path,
};

use super::{
    Capture, CapturedCheck, CommandRecord, PRIMARY, invalid, native, observed_bytes, package,
    performance,
};
use crate::{
    Result,
    evidence::WorkingDirectoryPolicy,
    schema::{read_bytes, sha256_hex},
};

pub(super) const HOSTS: [(&str, &str); 5] = [
    (PRIMARY, "cli-darwin-arm64"),
    ("x86_64-apple-darwin", "cli-darwin-x64"),
    ("aarch64-unknown-linux-gnu", "cli-linux-arm64"),
    ("x86_64-unknown-linux-gnu", "cli-linux-x64"),
    ("x86_64-pc-windows-msvc", "cli-win32-x64"),
];

pub(super) struct Commands<'a> {
    pub(super) root: &'a Path,
    pub(super) capture: &'a Capture,
    pub(super) attempt: &'a str,
    remaining: BTreeMap<&'a str, BTreeMap<&'a str, &'a CommandRecord>>,
}

pub(super) fn verify(root: &Path, attempt: &str, check: &CapturedCheck) -> Result<()> {
    let mut commands = Commands {
        root,
        capture: &check.capture,
        attempt,
        remaining: BTreeMap::new(),
    };
    let mut paths = BTreeSet::new();
    for record in &check.commands {
        let producer = commands.remaining.entry(&record.host).or_default();
        if record.exit_code != 0
            || record.working_directory != WorkingDirectoryPolicy::RepositoryRoot
            || !paths.insert(&record.output.path)
            || producer.insert(&record.cell, record).is_some()
        {
            return Err(invalid(format!(
                "{}: failed, misplaced or duplicate command {}/{}",
                check.name, record.host, record.cell
            )));
        }
    }
    match check.name.as_str() {
        name @ ("package-exports" | "package-api" | "package-ast" | "package-install") => {
            package::verify(&mut commands, name)?
        }
        "native-execution" => native::execution(&mut commands)?,
        "target-objects" => native::objects(&mut commands)?,
        "performance" => performance::verify(&mut commands)?,
        "release-runbook" => runbook(&mut commands)?,
        name => return Err(invalid(format!("unsupported command check {name}"))),
    }
    if let Some(record) = commands
        .remaining
        .values()
        .flat_map(BTreeMap::values)
        .next()
    {
        return Err(invalid(format!(
            "{}: unexpected command {}/{}",
            check.name, record.host, record.cell
        )));
    }
    Ok(())
}

impl Commands<'_> {
    pub(super) fn output(&mut self, host: &str, cell: &str, argv: &[&str]) -> Result<Vec<u8>> {
        let record = self
            .remaining
            .get_mut(host)
            .and_then(|records| records.remove(cell))
            .ok_or_else(|| invalid(format!("missing command {host}/{cell}")))?;
        if record.argv.as_slice() != argv
            || matches!(argv, [.., "--out", path] if record.output.path != *path)
        {
            return Err(invalid(format!(
                "unexpected producer or output for {host}/{cell}: expected {argv:?}"
            )));
        }
        observed_bytes(self.root, self.attempt, &record.output)
    }
}

fn test_results<'a>(bytes: &'a [u8], names: &[&str]) -> Result<&'a str> {
    let text = std::str::from_utf8(bytes)
        .map_err(|error| invalid(error.to_string()))?
        .trim();
    let (body, summary) = text
        .rsplit_once('\n')
        .ok_or_else(|| invalid("missing test results"))?;
    let count = names.len();
    let prefix = format!("test result: ok. {count} passed; 0 failed; 0 ignored; 0 measured; ");
    let totals = summary
        .strip_prefix(&prefix)
        .and_then(|s| s.split_once(" filtered out; finished in "));
    if !totals.is_some_and(|(filtered, time)| {
        filtered.parse::<usize>().is_ok()
            && time
                .strip_suffix('s')
                .and_then(|s| s.parse::<f64>().ok())
                .is_some_and(|s| s.is_finite() && s >= 0.0)
    }) {
        return Err(invalid("incomplete or non-passing Rust test results"));
    }
    let mut lines = body.trim().lines();
    let plural = if count == 1 { "" } else { "s" };
    if lines.next() != Some(format!("running {count} test{plural}").as_str()) {
        return Err(invalid(format!("expected Rust tests {names:?}")));
    }
    let mut expected: BTreeSet<_> = names.iter().copied().collect();
    for _ in names {
        let name = lines
            .next()
            .and_then(|line| line.strip_prefix("test "))
            .and_then(|line| line.strip_suffix(" ... ok"));
        if !name.is_some_and(|name| expected.remove(name)) {
            return Err(invalid(format!(
                "missing or non-passing Rust tests {expected:?}"
            )));
        }
    }
    Ok(body.trim())
}

pub(super) fn test_output<'a>(bytes: &'a [u8], name: &str) -> Result<&'a str> {
    let body = test_results(bytes, &[name])?;
    let start =
        format!("running 1 test\ntest {name} ... ok\n\nsuccesses:\n\n---- {name} stdout ----\n");
    let end = format!("\n\nsuccesses:\n    {name}");
    body.strip_prefix(&start)
        .and_then(|s| s.strip_suffix(&end))
        .filter(|s| !s.trim().is_empty())
        .ok_or_else(|| invalid(format!("missing captured output from {name}")))
}

fn runbook(commands: &mut Commands<'_>) -> Result<()> {
    const DOC: &str = "docs/release/runbook.md";
    let bytes = read_bytes(&commands.root.join(DOC))?;
    let text = std::str::from_utf8(&bytes).map_err(|error| invalid(error.to_string()))?;
    let steps: Vec<_> = text
        .split("```bash\n")
        .skip(1)
        .filter_map(|block| block.split_once("\n```"))
        .flat_map(|(script, _)| script.lines())
        .collect();
    let position = |step: &str| {
        steps
            .iter()
            .position(|&line| line == step)
            .ok_or_else(|| invalid(format!("runbook omits {step}")))
    };
    position("just release-gate")?;
    position("cargo run -p bamts-verification -- ledger rebuild --check")?;
    let product = position("cargo run -p bamts-verification -- completion verify --root product")?;
    for leaf in ["F3.1", "F3.2"] {
        if position(&format!(
            "cargo run -p bamts-verification -- completion verify --leaf {leaf}"
        ))? >= product
        {
            return Err(invalid(format!("runbook checks product before {leaf}")));
        }
    }
    for root in ["authority", "compiler", "package", "runtime", "native"] {
        position(&format!(
            "cargo run -p bamts-verification -- completion verify --root {root}"
        ))?;
    }
    if commands.output(PRIMARY, "runbook", &["shasum", "-a", "256", DOC])?
        != format!("{}  {DOC}\n", sha256_hex(&bytes)).as_bytes()
    {
        return Err(invalid("missing or stale release runbook digest"));
    }
    let tests = commands.output(
        PRIMARY,
        "workflow_receipts",
        &[
            "cargo",
            "test",
            "--locked",
            "-p",
            "bamts-verification",
            "--test",
            "workflow_receipts",
        ],
    )?;
    let required = [
        "compiler_receipt_jobs_use_pinned_authority_and_shared_tools",
        "receipt_workflows_bind_attempt_and_merge_complete_matrices",
        "workers_cannot_mint_pass_or_upload_logs_as_receipts",
    ];
    if test_results(&tests, &required)?.lines().count() != required.len() + 1 {
        return Err(invalid("unexpected workflow test output"));
    }
    Ok(())
}
