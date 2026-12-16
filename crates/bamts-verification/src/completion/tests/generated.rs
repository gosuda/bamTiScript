use super::*;

const RELEASE_INDEX: &str = "verification/release/typescript-7.0.2.json";
const NONEMPTY_OBJECT: &[u8] = br#"{"release":"typescript-7.0.2"}"#;

fn release_fixture(id: &str, owns: &[&str], generated: &[&str]) -> Scratch {
    let f = fixture("PASS", None);
    let mut program = program_text(&f);
    let header = format!("id = {id:?}\ncluster = \"F3\"\n");
    let start = program.find(&header).unwrap() + header.len();
    let end = start + program[start..].find("catalogs = ").unwrap();
    program.replace_range(
        start..end,
        &format!("owns = {owns:?}\ngenerated = {generated:?}\n"),
    );
    fs::write(f.0.join(PROGRAM_PATH), program).unwrap();
    f
}

#[test]
fn regeneration_preserves_release_declaration_without_blocking_unrelated_leaves() {
    let f = fixture("PASS", None);
    let outcome = regenerate_completion_program(&f.0, RegenerateMode::Write).unwrap();
    assert!(matches!(outcome, RegenerateOutcome::Written { .. }));
    assert_eq!(
        regenerate_completion_program(&f.0, RegenerateMode::Check).unwrap(),
        RegenerateOutcome::Identical
    );
    let program: toml::Value = toml::from_str(&program_text(&f)).unwrap();
    let release = program["leaf"]
        .as_array()
        .unwrap()
        .iter()
        .find(|leaf| leaf["id"].as_str() == Some("F3.2"))
        .unwrap();
    assert!(release["owns"].as_array().unwrap().is_empty());
    assert!(release["catalogs"].as_array().unwrap().is_empty());
    assert!(matches!(
        release["checks"].as_array().unwrap().as_slice(),
        [check] if check.as_str() == Some("release-evidence")
    ));
    assert!(matches!(
        release["generated"].as_array().unwrap().as_slice(),
        [path] if path.as_str() == Some(RELEASE_INDEX)
    ));
    assert!(!f.0.join(RELEASE_INDEX).try_exists().unwrap());
    fs::remove_file(f.0.join(COMPLETENESS_LEDGER_PATH)).unwrap();
    let report = verify_completion(&f.0, &CompletionScope::Leaf("B1.1".into())).unwrap();
    assert_eq!(report.checked_leaves, 1);
    assert_eq!(report.checked_obligations, 0);
    assert_eq!(
        report.failures,
        [CompletionFailure::MissingReceipt {
            id: "completeness-ledger".into(),
        }]
    );
    let path = f.0.join(RELEASE_INDEX);
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(path, b"{").unwrap();
    assert_eq!(verify_completion(&f.0, &report.scope).unwrap(), report);
}

fn release_reports(f: &Scratch) -> impl Iterator<Item = CompletionReport> {
    let program: toml::Value = toml::from_str(&program_text(f)).unwrap();
    let product_leaves = program["leaf"].as_array().unwrap().len();
    [
        (CompletionScope::Leaf("F3.2".into()), 1),
        (CompletionScope::Cluster("F3".into()), 2),
        (CompletionScope::Root("product".into()), product_leaves),
    ]
    .into_iter()
    .map(move |(scope, leaves)| {
        let report = verify_completion(&f.0, &scope).unwrap();
        assert_eq!(report.scope, scope);
        assert_eq!(report.checked_leaves, leaves, "{report:?}");
        report
    })
}

fn assert_release_output_rejected(f: &Scratch, kind: &str, expected: &CompletionFailure) {
    for report in release_reports(f) {
        assert!(
            !report.is_pass() && report.failures.contains(expected),
            "{kind}: {report:?}"
        );
    }
}

#[test]
fn release_leaf_and_ancestors_require_nonempty_regular_output() {
    let f = fixture("PASS", None);
    let output = f.0.join(RELEASE_INDEX);
    let missing = CompletionFailure::MissingReceipt { id: "F3.2".into() };
    let stale = CompletionFailure::StaleEvidence { id: "F3.2".into() };
    assert_release_output_rejected(&f, "absent", &missing);
    fs::create_dir(output.parent().unwrap()).unwrap();
    for (kind, bytes) in [
        ("empty", ""),
        ("malformed", "{"),
        ("empty object", "{}"),
        ("non-object", "[1]"),
    ] {
        fs::write(&output, bytes).unwrap();
        assert_release_output_rejected(&f, kind, &stale);
    }
    fs::remove_file(&output).unwrap();
    fs::create_dir(&output).unwrap();
    assert_release_output_rejected(&f, "directory", &stale);
    fs::remove_dir(&output).unwrap();
    let wrong_case = output.with_file_name("TypeScript-7.0.2.json");
    fs::write(&wrong_case, NONEMPTY_OBJECT).unwrap();
    assert_release_output_rejected(&f, "wrong case", &missing);
}

#[test]
fn release_leaf_and_ancestors_reject_unbound_release_object() {
    let f = fixture("PASS", None);
    let output = f.0.join(RELEASE_INDEX);
    fs::create_dir(output.parent().unwrap()).unwrap();
    fs::write(&output, NONEMPTY_OBJECT).unwrap();
    for report in release_reports(&f) {
        assert!(
            !report.is_pass() && report.failures.iter().any(|failure| matches!(
                failure,
                CompletionFailure::MissingReceipt { id } | CompletionFailure::StaleEvidence { id }
                    if matches!(id.as_str(), "release-evidence" | "F3.2" | RELEASE_INDEX)
            )),
            "unbound release object: {report:?}"
        );
    }
}

#[cfg(unix)]
#[test]
fn release_leaf_and_ancestors_reject_linked_output_or_parent() {
    use std::os::unix::fs::symlink;

    for (link, expected) in [
        (
            RELEASE_INDEX,
            CompletionFailure::StaleEvidence { id: "F3.2".into() },
        ),
        (
            "verification/release",
            CompletionFailure::MissingReceipt { id: "F3.2".into() },
        ),
    ] {
        let f = fixture("PASS", None);
        let output = f.0.join(RELEASE_INDEX);
        fs::create_dir(output.parent().unwrap()).unwrap();
        fs::write(&output, NONEMPTY_OBJECT).unwrap();
        let path = f.0.join(link);
        let target = path.with_extension("real");
        fs::rename(&path, &target).unwrap();
        symlink(target.file_name().unwrap(), &path).unwrap();
        assert_eq!(fs::read(&output).unwrap(), NONEMPTY_OBJECT);
        assert_release_output_rejected(&f, link, &expected);
    }
}

fn assert_invalid_release_declaration(f: &Scratch) -> [Vec<CompletionFailure>; 2] {
    let before = program_text(f);
    let failures = [
        regenerate_completion_program(&f.0, RegenerateMode::Write).unwrap_err(),
        verify_completion(&f.0, &CompletionScope::Leaf("B1.1".into())).unwrap_err(),
    ]
    .map(|error| match error {
        CompletionError::Invalid(failures) => failures,
        other => panic!("{other:?}\n{before}"),
    });
    assert_eq!(program_text(f), before);
    failures
}

fn assert_orphan_ownership(f: &Scratch, leaf: &str, path: &str) {
    for failures in assert_invalid_release_declaration(f) {
        assert_eq!(
            failures,
            [CompletionFailure::OrphanOwnership {
                leaf: leaf.into(),
                path: path.into(),
            }]
        );
    }
}

#[test]
fn release_source_does_not_replace_mandatory_index_registration() {
    let f = release_fixture("F3.2", &["src/release.rs"], &[]);
    fs::write(f.0.join("src/release.rs"), b"fn release() {}").unwrap();
    let program = program_text(&f).replace("generated = []\n", "");
    fs::write(f.0.join(PROGRAM_PATH), program).unwrap();
    assert_orphan_ownership(&f, "F3.2", RELEASE_INDEX);
}

#[test]
fn another_leaf_cannot_claim_the_future_release_index_by_glob() {
    let f = fixture("PASS", None);
    let glob = "verification/release/*.json";
    let program = program_text(&f).replace("src/x.rs", glob);
    fs::write(f.0.join(PROGRAM_PATH), program).unwrap();
    let output = f.0.join(RELEASE_INDEX);
    fs::create_dir(output.parent().unwrap()).unwrap();
    fs::write(output.with_file_name("notes.json"), b"{}").unwrap();
    assert!(!output.try_exists().unwrap());
    assert_orphan_ownership(&f, "B1.1", glob);
}

#[test]
fn sources_cannot_claim_the_release_index_before_or_after_generation() {
    for source in [
        "verification/release",
        "verification/release/",
        "verification/release/*.json",
    ] {
        let f = release_fixture("F3.2", &[source], &[RELEASE_INDEX]);
        let output = f.0.join(RELEASE_INDEX);
        fs::create_dir(output.parent().unwrap()).unwrap();
        fs::write(output.with_file_name("notes.json"), b"{}").unwrap();
        assert_orphan_ownership(&f, "F3.2", source);
        assert!(!output.try_exists().unwrap());
        fs::write(&output, NONEMPTY_OBJECT).unwrap();
        assert_orphan_ownership(&f, "F3.2", source);
        assert_eq!(fs::read(&output).unwrap(), NONEMPTY_OBJECT);
    }
}

#[test]
fn invalid_release_declarations_fail_before_program_rewrite() {
    let orphan = |leaf: &str, path: &str| CompletionFailure::OrphanOwnership {
        leaf: leaf.into(),
        path: path.into(),
    };
    let wrong = "verification/release/typescript-7.0.1.json";
    let none: &[&str] = &[];
    let index: &[&str] = &[RELEASE_INDEX];
    for (id, owns, generated, expected) in [
        ("F3.1", none, index, orphan("F3.1", RELEASE_INDEX)),
        ("F3.2", none, &[wrong][..], orphan("F3.2", wrong)),
        (
            "F3.2",
            none,
            &[RELEASE_INDEX, RELEASE_INDEX][..],
            CompletionFailure::OwnershipConflict {
                path: RELEASE_INDEX.into(),
                first: "F3.2".into(),
                second: "F3.2".into(),
            },
        ),
        ("F3.2", index, index, orphan("F3.2", RELEASE_INDEX)),
        ("F3.2", index, none, orphan("F3.2", RELEASE_INDEX)),
        (
            "F3.2",
            none,
            none,
            CompletionFailure::OwnershipPathGap {
                leaf: "F3.2".into(),
            },
        ),
    ] {
        let f = release_fixture(id, owns, generated);
        if !owns.is_empty() {
            fs::create_dir(f.0.join("verification/release")).unwrap();
            fs::write(f.0.join(RELEASE_INDEX), b"conflicting source").unwrap();
        }
        for failures in assert_invalid_release_declaration(&f) {
            assert!(
                failures.contains(&expected),
                "{id} owns={owns:?} generated={generated:?}: {failures:?}"
            );
        }
    }
}
