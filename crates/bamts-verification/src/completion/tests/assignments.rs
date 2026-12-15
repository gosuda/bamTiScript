use super::*;

fn valid_program() -> (Scratch, toml::Value) {
    let f = fixture("PASS", None);
    assert_eq!(
        regenerate_completion_program(&f.0, RegenerateMode::Check).unwrap(),
        RegenerateOutcome::Identical
    );
    let program = toml::from_str(&program_text(&f)).unwrap();
    (f, program)
}

fn assert_rejected(f: &Scratch, program: &toml::Value, case: &str) {
    let invalid = toml::to_string(program).unwrap();
    fs::write(f.0.join(PROGRAM_PATH), &invalid).unwrap();
    let scope = CompletionScope::Leaf("B4.1".into());
    for error in [
        verify_completion(&f.0, &scope).expect_err(case),
        regenerate_completion_program(&f.0, RegenerateMode::Check).expect_err(case),
        regenerate_completion_program(&f.0, RegenerateMode::Write).expect_err(case),
    ] {
        assert!(
            matches!(&error, CompletionError::Invalid(failures) if !failures.is_empty()),
            "{case}: {error:?}"
        );
    }
    assert_eq!(program_text(f), invalid, "{case}");
}

fn reject_values(
    f: &Scratch,
    program: &mut toml::Value,
    id: &str,
    field: &str,
    replacements: &[&[&str]],
) {
    let index = program["leaf"]
        .as_array()
        .unwrap()
        .iter()
        .position(|leaf| leaf["id"].as_str() == Some(id))
        .unwrap();
    for &values in replacements {
        let replacement = toml::Value::try_from(values).unwrap();
        let slot = &mut program["leaf"][index][field];
        assert_ne!(*slot, replacement, "{id} {field}");
        let original = std::mem::replace(slot, replacement);
        assert_rejected(f, program, &format!("{id} {field} = {values:?}"));
        program["leaf"][index][field] = original;
    }
}

#[test]
fn regeneration_preserves_all_assignments_and_seven_catalogs_then_checks_without_writing() {
    let (f, program) = valid_program();
    let noncanonical = format!("\n{}", program_text(&f));
    fs::write(f.0.join(PROGRAM_PATH), &noncanonical).unwrap();
    assert!(matches!(
        regenerate_completion_program(&f.0, RegenerateMode::Check),
        Err(CompletionError::CheckMismatch { .. })
    ));
    assert_eq!(program_text(&f), noncanonical);
    let written = regenerate_completion_program(&f.0, RegenerateMode::Write).unwrap();
    let canonical = program_text(&f);
    assert_eq!(
        written,
        RegenerateOutcome::Written {
            bytes: canonical.len()
        }
    );
    assert_eq!(toml::from_str::<toml::Value>(&canonical).unwrap(), program);
    let catalogs: BTreeSet<_> = program["leaf"]
        .as_array()
        .unwrap()
        .iter()
        .flat_map(|leaf| leaf["catalogs"].as_array().unwrap())
        .map(|catalog| catalog.as_str().unwrap())
        .collect();
    assert_eq!(
        catalogs,
        BTreeSet::from([
            "typescript-7.0.2",
            "typescript-6.0.2",
            "typescript-5.9.3",
            "test262",
            "formal-lean",
            "formal-quint",
            "formal-redex",
        ])
    );
    assert_eq!(
        regenerate_completion_program(&f.0, RegenerateMode::Check).unwrap(),
        RegenerateOutcome::Identical
    );
    assert_eq!(program_text(&f), canonical);
}

#[test]
fn each_named_check_rejects_substitution_unknown_omission_and_duplication() {
    let (f, mut program) = valid_program();
    for (id, check, wrong) in [
        ("A1.1", "authority", "native-execution"),
        ("E3.4", "native-execution", "target-objects"),
        ("E3.1", "target-objects", "native-execution"),
        ("E3.6", "performance", "native-execution"),
        ("F2.1", "package-exports", "package-api"),
        ("F2.2", "package-api", "package-ast"),
        ("F2.3", "package-ast", "package-install"),
        ("F2.4", "package-install", "package-exports"),
        ("F3.1", "release-runbook", "release-evidence"),
        ("F3.2", "release-evidence", "release-runbook"),
    ] {
        reject_values(
            &f,
            &mut program,
            id,
            "checks",
            &[&[wrong], &["unknown-check"], &[], &[check, check]],
        );
    }
}

#[test]
fn catalog_bindings_reject_missing_extra_duplicate_and_mixed_obligations() {
    let (f, mut program) = valid_program();
    reject_values(
        &f,
        &mut program,
        "B1.1",
        "catalogs",
        &[
            &[],
            &["typescript-7.0.2", "undeclared"],
            &["typescript-7.0.2", "test262"],
            &["typescript-7.0.2", "typescript-7.0.2"],
        ],
    );
    reject_values(
        &f,
        &mut program,
        "B7.2",
        "catalogs",
        &[&["typescript-6.0.2"], &["typescript-5.9.3"]],
    );
    reject_values(&f, &mut program, "C9", "catalogs", &[&[]]);
    reject_values(
        &f,
        &mut program,
        "F1.1",
        "catalogs",
        &[
            &["formal-quint", "formal-redex"],
            &["formal-lean", "formal-redex"],
            &["formal-lean", "formal-quint"],
        ],
    );
    reject_values(&f, &mut program, "F1.2", "checks", &[&["authority"]]);
    reject_values(
        &f,
        &mut program,
        "F2.1",
        "catalogs",
        &[&["typescript-7.0.2"]],
    );
}

#[test]
fn removing_a_required_leaf_and_its_incoming_edge_cannot_erase_a_check() {
    for id in ["A2.7", "E3.6", "F2.4"] {
        let (f, mut program) = valid_program();
        let leaves = program["leaf"].as_array_mut().unwrap();
        let index = leaves
            .iter()
            .position(|leaf| leaf["id"].as_str() == Some(id))
            .unwrap();
        let leaf = leaves.remove(index);
        let cluster = program["node"]
            .as_array_mut()
            .unwrap()
            .iter_mut()
            .find(|node| node["id"] == leaf["cluster"])
            .unwrap();
        let children = cluster["children"].as_array_mut().unwrap();
        let edge = children
            .iter()
            .position(|child| child.as_str() == Some(id))
            .unwrap();
        children.remove(edge);
        assert_rejected(&f, &program, id);
    }
}

#[test]
fn swapping_package_checks_is_invalid_even_with_the_complete_check_set() {
    let (f, mut program) = valid_program();
    for leaf in program["leaf"].as_array_mut().unwrap() {
        let (expected, replacement) = match leaf["id"].as_str().unwrap() {
            "F2.1" => ("package-exports", "package-api"),
            "F2.2" => ("package-api", "package-exports"),
            _ => continue,
        };
        assert_eq!(leaf["checks"][0].as_str(), Some(expected));
        leaf["checks"][0] = replacement.into();
    }
    assert_rejected(&f, &program, "package exports and API exchanged");
}

#[test]
fn swapping_compiler_and_package_clusters_is_invalid_even_when_product_covers_both() {
    let (f, mut program) = valid_program();
    for node in program["node"].as_array_mut().unwrap() {
        for child in node["children"].as_array_mut().unwrap() {
            *child = match child.as_str().unwrap() {
                "cluster:F2" => "cluster:B1".into(),
                "cluster:B1" => "cluster:F2".into(),
                _ => continue,
            };
        }
    }
    assert_rejected(&f, &program, "compiler and package exchanged B1 and F2");
}

#[test]
fn authority_cannot_pass_on_regular_owners_without_pinned_sources() {
    let (f, _) = valid_program();
    let scope = CompletionScope::Root("authority".into());
    match verify_completion(&f.0, &scope) {
        Ok(report) => {
            assert_eq!(report.scope, scope);
            assert!(!report.is_pass(), "{report:?}");
        }
        Err(CompletionError::Invalid(failures)) => assert!(!failures.is_empty()),
        Err(CompletionError::Io { path, source }) => {
            assert_eq!(source.kind(), io::ErrorKind::NotFound);
            assert!(path.starts_with(&f.0), "{path:?}");
        }
        Err(error) => panic!("unexpected authority error: {error:?}"),
    }
}

const NAMED_MISSING_CHECKS: [&str; 9] = [
    "F3.2",
    "native-execution",
    "package-api",
    "package-ast",
    "package-exports",
    "package-install",
    "performance",
    "release-runbook",
    "target-objects",
];

fn missing(report: &CompletionReport) -> Vec<&str> {
    let mut ids: Vec<_> = report
        .failures
        .iter()
        .filter_map(|failure| match failure {
            CompletionFailure::MissingReceipt { id } => Some(id.as_str()),
            _ => None,
        })
        .collect();
    ids.sort_unstable();
    ids
}

#[test]
fn missing_named_observations_block_only_their_scopes_once() {
    let (f, _) = valid_program();
    let check = |scope: CompletionScope, expected: &[&str]| {
        let report = verify_completion(&f.0, &scope).unwrap();
        assert_eq!(report.scope, scope);
        let mut ids = missing(&report);
        ids.retain(|id| NAMED_MISSING_CHECKS.contains(id));
        assert_eq!(ids, expected, "{report:?}");
        if !expected.is_empty() {
            assert!(!report.is_pass());
        }
    };
    for (leaf, name) in [
        ("F2.1", "package-exports"),
        ("F2.2", "package-api"),
        ("F2.3", "package-ast"),
        ("F2.4", "package-install"),
        ("E2.2", "native-execution"),
        ("E3.2", "target-objects"),
        ("E3.6", "performance"),
        ("F3.1", "release-runbook"),
        ("F3.2", "F3.2"),
    ] {
        check(CompletionScope::Leaf(leaf.into()), &[name]);
    }
    check(CompletionScope::Leaf("B1.1".into()), &[]);
    check(
        CompletionScope::Root("package".into()),
        &[
            "package-api",
            "package-ast",
            "package-exports",
            "package-install",
        ],
    );
    check(
        CompletionScope::Root("native".into()),
        &["native-execution", "performance", "target-objects"],
    );
    check(
        CompletionScope::Root("product".into()),
        &NAMED_MISSING_CHECKS,
    );
}

#[test]
fn missing_ledger_preserves_independent_failures() {
    let (f, _) = valid_program();
    fs::remove_file(f.0.join(COMPLETENESS_LEDGER_PATH)).unwrap();
    let scope = CompletionScope::Root("product".into());
    let report = verify_completion(&f.0, &scope).unwrap();
    assert_eq!(report.scope, scope);
    let mut expected = NAMED_MISSING_CHECKS.to_vec();
    expected.push("completeness-ledger");
    expected.sort_unstable();
    assert_eq!(missing(&report), expected);
    assert!(!report.is_pass());
}

fn ledger_fixture() -> (Scratch, CompletionReport) {
    let (f, _) = valid_program();
    let package = verify_completion(&f.0, &CompletionScope::Root("package".into())).unwrap();
    (f, package)
}

fn assert_malformed_ledger(f: &Scratch, before: &CompletionReport, case: &str) {
    let after = verify_completion(&f.0, &before.scope).expect(case);
    assert_eq!(&after, before, "{case}");
    let native = ["native-execution", "performance", "target-objects"];
    let scopes = [
        (CompletionScope::Root("native".into()), native.as_slice()),
        (
            CompletionScope::Root("product".into()),
            NAMED_MISSING_CHECKS.as_slice(),
        ),
        (CompletionScope::Leaf("B1.1".into()), &[]),
    ];
    let results = scopes
        .each_ref()
        .map(|(scope, _)| verify_completion(&f.0, scope));
    for ((scope, expected), result) in scopes.into_iter().zip(results) {
        let report = result.expect(case);
        assert_eq!(report.scope, scope);
        assert!(!report.is_pass(), "{case}: {report:?}");
        assert_eq!(report.checked_obligations, 0, "{case}: {report:?}");
        assert_eq!(missing(&report), expected, "{case}: {report:?}");
        let ledger_failures = report.failures.iter().filter(|failure| {
            matches!(
                failure,
                CompletionFailure::CheckFailed { id, .. } if id == "completeness-ledger"
            )
        });
        assert_eq!(ledger_failures.count(), 1, "{case}: {report:?}");
    }
}

#[test]
fn malformed_ledgers_block_native_and_product_without_changing_package_reports() {
    let (f, before) = ledger_fixture();
    let path = f.0.join(COMPLETENESS_LEDGER_PATH);
    let mut ledger = fs::read_to_string(&path).unwrap();
    let truncated = ledger.trim_end().strip_suffix('}').unwrap().len();
    ledger.push_str("\n{}");

    for (case, contents) in [
        ("empty", ""),
        ("truncated after rows", &ledger[..truncated]),
        ("trailing JSON", ledger.as_str()),
    ] {
        fs::write(&path, contents).unwrap();
        assert_malformed_ledger(&f, &before, case);
    }
}

#[test]
fn positional_ledger_rows_block_only_dependent_scopes() {
    let (f, before) = ledger_fixture();
    let path = f.0.join(COMPLETENESS_LEDGER_PATH);
    let ledger = fs::read_to_string(&path).unwrap();
    let (before_id, after_id) = ledger.split_once(TS_OBLIGATION).unwrap();
    let (prefix, _) = before_id.rsplit_once('{').unwrap();
    let (_, suffix) = after_id.split_once('}').unwrap();
    let positional = format!(r#"{prefix}["{TS_OBLIGATION}","PASS",null]{suffix}"#);
    fs::write(path, positional).unwrap();
    assert_malformed_ledger(&f, &before, "positional row");
}

#[test]
fn ledger_directory_blocks_only_dependent_scopes() {
    let (f, before) = ledger_fixture();
    let path = f.0.join(COMPLETENESS_LEDGER_PATH);
    fs::remove_file(&path).unwrap();
    fs::create_dir(path).unwrap();
    assert_malformed_ledger(&f, &before, "directory");
}

#[cfg(unix)]
#[test]
fn ledger_symlink_to_valid_bytes_blocks_only_dependent_scopes() {
    let (f, before) = ledger_fixture();
    let path = f.0.join(COMPLETENESS_LEDGER_PATH);
    let target = path.with_extension("regular");
    fs::rename(&path, &target).unwrap();
    std::os::unix::fs::symlink(target.file_name().unwrap(), path).unwrap();
    assert_malformed_ledger(&f, &before, "symlink to valid ledger");
}
