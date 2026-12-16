use std::{
    collections::{BTreeMap, BTreeSet},
    path::Path,
};

use serde::{Deserialize, de::DeserializeOwned};

use super::{
    commands::{Commands, HOSTS, test_output},
    invalid,
};
use crate::{
    Result,
    corpus::{ExecutionMode, OracleOutcome, PINNED_CASE_IDS},
    schema::{parse_json, sha256_hex, validate_sha256},
};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct CorpusRow {
    host: String,
    id: String,
    mode: String,
    node: OracleOutcome,
    actual: OracleOutcome,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Executable {
    host: String,
    argv: [String; 1],
    exit_code: i32,
    stdout: Vec<u8>,
}

fn observation<T: DeserializeOwned>(host: &str, kind: &str, line: &str) -> Result<T> {
    let (_, json) = line
        .split_once(' ')
        .filter(|(tag, json)| *tag == kind && json.starts_with('{'))
        .ok_or_else(|| invalid(format!("expected {kind} observation on {host}")))?;
    parse_json(Path::new(kind), json.as_bytes())
}

fn corpus(host: &str, output: &str) -> Result<()> {
    let mut cases = BTreeMap::from(PINNED_CASE_IDS.map(|id| {
        let modes = BTreeSet::from(ExecutionMode::ALL.map(ExecutionMode::as_str));
        (id, (modes, None))
    }));
    let mut observed_stdout = false;
    for line in output.lines() {
        let row: CorpusRow = observation(host, "corpus", line)?;
        let Some((modes, oracle)) = cases.get_mut(row.id.as_str()) else {
            return Err(invalid(format!(
                "unexpected {host} corpus input {}",
                row.id
            )));
        };
        if row.host != host
            || !modes.remove(row.mode.as_str())
            || row.node.exit_code.is_none()
            || row.node.signal.is_some()
            || row.actual.signal.is_some()
            || !row.node.parity_matches(&row.actual)
        {
            return Err(invalid(format!(
                "invalid {host} corpus observation for {}/{}",
                row.id, row.mode
            )));
        }
        observed_stdout |= row.node.exit_code == Some(0) && !row.node.stdout.is_empty();
        if let Some((stdout, exit)) = oracle {
            if *exit != row.node.exit_code || *stdout != row.node.stdout {
                return Err(invalid(format!(
                    "inconsistent {host} Node oracle for {}",
                    row.id
                )));
            }
        } else {
            *oracle = Some((row.node.stdout, row.node.exit_code));
        }
    }
    for (id, (modes, _)) in cases {
        if let Some(mode) = modes.first() {
            return Err(invalid(format!(
                "missing {host} corpus observation for {id}/{mode}"
            )));
        }
    }
    if !observed_stdout {
        return Err(invalid(format!("no successful corpus output on {host}")));
    }
    Ok(())
}

fn executable(host: &str, output: &str) -> Result<()> {
    let mut lines = output.lines();
    let line = lines
        .next()
        .ok_or_else(|| invalid(format!("missing executable observation on {host}")))?;
    let row: Executable = observation(host, "executable", line)?;
    let basename = if host == "x86_64-pc-windows-msvc" {
        "hello.exe"
    } else {
        "hello"
    };
    if lines.next().is_some()
        || row.host != host
        || row.argv != [basename]
        || row.exit_code != 0
        || row.stdout != b"hello from bamts\n"
    {
        return Err(invalid(format!(
            "invalid direct executable observation on {host}"
        )));
    }
    Ok(())
}

pub(super) fn execution(commands: &mut Commands<'_>) -> Result<()> {
    const CORPUS: &str = "all_pinned_cases_match_node_in_every_execution_mode";
    const DIRECT: &str = "aot_fixture_matches_jit_stdout_and_exit_code";
    for (host, _) in HOSTS {
        let bytes = commands.output(
            host,
            "corpus",
            &[
                "cargo",
                "test",
                "--locked",
                "-p",
                "bamts-verification",
                "--test",
                "corpus_differential",
                "--",
                "--exact",
                CORPUS,
                "--show-output",
                "--test-threads=1",
            ],
        )?;
        corpus(host, test_output(&bytes, CORPUS)?)?;
        let bytes = commands.output(
            host,
            "executable",
            &[
                "cargo",
                "test",
                "--locked",
                "-p",
                "bamts-cli",
                "--test",
                "cli",
                "--",
                "--exact",
                DIRECT,
                "--show-output",
                "--test-threads=1",
            ],
        )?;
        executable(host, test_output(&bytes, DIRECT)?)?;
    }
    Ok(())
}

pub(super) fn objects(commands: &mut Commands<'_>) -> Result<()> {
    const TEST: &str = "aot::emission::tests::each_registered_target_emits_its_own_object_format";
    const EMISSION_INPUT_SHA256: &str =
        "31f0a4ceb9cabba1c185ac2b8236e1ab22b2ed03b8014e7fc1f5d7171e0267ec";
    let host = commands.capture.host.as_str();
    let bytes = commands.output(
        host,
        "codegen",
        &[
            "cargo",
            "test",
            "--locked",
            "-p",
            "bamts-codegen",
            "--features",
            "aot",
            "--lib",
            "--",
            "--exact",
            TEST,
            "--show-output",
            "--test-threads=1",
        ],
    )?;
    let mut targets: BTreeSet<_> = bamts_codegen::SUPPORTED_TARGET_TRIPLES
        .iter()
        .copied()
        .collect();
    let mut objects = BTreeSet::new();
    let empty = sha256_hex(&[]);
    for line in test_output(&bytes, TEST)?.lines() {
        let mut fields = line.split(' ');
        let [
            Some("object"),
            Some(producer),
            Some(target),
            Some(input),
            Some(first),
            Some(second),
            None,
        ] = std::array::from_fn::<_, 7, _>(|_| fields.next())
        else {
            return Err(invalid("invalid codegen object observation"));
        };
        if producer != host {
            return Err(invalid(format!(
                "object emission host {producer} does not match expected host {host}"
            )));
        }
        if !targets.remove(target) {
            return Err(invalid(format!(
                "unexpected or duplicate object target {target}"
            )));
        }
        validate_sha256(Path::new(target), "object", first)?;
        if input != EMISSION_INPUT_SHA256
            || first == empty
            || first == input
            || first != second
            || !objects.insert(first)
        {
            return Err(invalid(format!(
                "inconsistent object emission for {target}"
            )));
        }
    }
    if let Some(target) = targets.first() {
        return Err(invalid(format!("missing object emission for {target}")));
    }
    Ok(())
}
