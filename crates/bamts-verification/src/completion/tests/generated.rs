use super::*;

const RELEASE_INDEX: &str = "verification/release/typescript-7.0.2.json";
const NONEMPTY_OBJECT: &[u8] = br#"{"release":"typescript-7.0.2"}"#;

fn release_fixture(id: &str, owns: &[&str], generated: &[&str]) -> Scratch {
    let f = fixture("PASS", None);
    let mut program = program_text(&f).replace(
        r#"["root:authority"]"#,
        r#"["root:authority", "cluster:F3"]"#,
    );
    program.push_str(&format!(
        r#"[[leaf]]
id = "{id}"
cluster = "F3"
owns = {owns:?}
generated = {generated:?}
catalogs = []
[[node]]
kind = "cluster"
id = "F3"
children = ["{id}"]
"#
    ));
    fs::write(f.0.join(PROGRAM_PATH), program).unwrap();
    f
}

#[test]
fn regeneration_preserves_release_declaration_without_blocking_unrelated_leaves() {
    let f = release_fixture("F3.2", &[], &[RELEASE_INDEX]);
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
        release["generated"].as_array().unwrap().as_slice(),
        [path] if path.as_str() == Some(RELEASE_INDEX)
    ));
    assert!(!f.0.join(RELEASE_INDEX).try_exists().unwrap());
    let report = verify_completion(&f.0, &CompletionScope::Leaf("X1".into())).unwrap();
    assert!(report.is_pass(), "{report:?}");
    assert_eq!(report.checked_obligations, 1);
}

fn release_reports(f: &Scratch) -> impl Iterator<Item = CompletionReport> {
    [
        (CompletionScope::Leaf("F3.2".into()), 1),
        (CompletionScope::Cluster("F3".into()), 1),
        (CompletionScope::Root("product".into()), 2),
    ]
    .into_iter()
    .map(move |(scope, leaves)| {
        let report = verify_completion(&f.0, &scope).unwrap();
        assert_eq!(report.checked_leaves, leaves, "{report:?}");
        report
    })
}

fn is_release_output_failure(failure: &CompletionFailure) -> bool {
    match failure {
        CompletionFailure::OrphanOwnership { leaf, path } => {
            leaf == "F3.2" && path == RELEASE_INDEX
        }
        CompletionFailure::MissingReceipt { id } | CompletionFailure::StaleEvidence { id } => {
            id == "F3.2" || id == RELEASE_INDEX
        }
        _ => false,
    }
}

fn assert_release_output_rejected(f: &Scratch, kind: &str) {
    for report in release_reports(f) {
        assert!(
            !report.is_pass() && report.failures.iter().any(is_release_output_failure),
            "{kind}: {report:?}"
        );
    }
}

#[test]
fn release_leaf_and_ancestors_require_nonempty_regular_output() {
    let f = release_fixture("F3.2", &[], &[RELEASE_INDEX]);
    let output = f.0.join(RELEASE_INDEX);
    assert_release_output_rejected(&f, "absent");
    fs::create_dir(output.parent().unwrap()).unwrap();
    for (kind, bytes) in [
        ("empty", ""),
        ("malformed", "{"),
        ("empty object", "{}"),
        ("non-object", "[1]"),
    ] {
        fs::write(&output, bytes).unwrap();
        assert_release_output_rejected(&f, kind);
    }
    fs::remove_file(&output).unwrap();
    fs::create_dir(&output).unwrap();
    assert_release_output_rejected(&f, "directory");
    fs::remove_dir(&output).unwrap();
    let wrong_case = output.with_file_name("TypeScript-7.0.2.json");
    fs::write(&wrong_case, NONEMPTY_OBJECT).unwrap();
    for report in release_reports(&f) {
        assert!(
            report.failures.iter().any(|failure| {
                matches!(failure, CompletionFailure::MissingReceipt { id } if id == "F3.2")
            }),
            "wrong case: {report:?}"
        );
    }
    fs::remove_file(wrong_case).unwrap();
    fs::write(&output, NONEMPTY_OBJECT).unwrap();
    for report in release_reports(&f) {
        assert!(
            !report.failures.iter().any(is_release_output_failure),
            "nonempty object: {report:?}"
        );
    }
}

#[cfg(unix)]
#[test]
fn release_leaf_and_ancestors_reject_linked_output_or_parent() {
    use std::os::unix::fs::symlink;

    for link in [RELEASE_INDEX, "verification/release"] {
        let f = release_fixture("F3.2", &[], &[RELEASE_INDEX]);
        let output = f.0.join(RELEASE_INDEX);
        fs::create_dir(output.parent().unwrap()).unwrap();
        fs::write(&output, NONEMPTY_OBJECT).unwrap();
        let path = f.0.join(link);
        let target = path.with_extension("real");
        fs::rename(&path, &target).unwrap();
        symlink(target.file_name().unwrap(), &path).unwrap();
        assert_eq!(fs::read(&output).unwrap(), NONEMPTY_OBJECT);
        assert_release_output_rejected(&f, link);
    }
}

fn assert_invalid_release_declaration(f: &Scratch) -> [Vec<CompletionFailure>; 2] {
    let before = program_text(f);
    let failures = [
        regenerate_completion_program(&f.0, RegenerateMode::Write).unwrap_err(),
        verify_completion(&f.0, &CompletionScope::Leaf("X1".into())).unwrap_err(),
    ]
    .map(|error| match error {
        CompletionError::Invalid(failures) if !failures.is_empty() => failures,
        other => panic!("{other:?}\n{before}"),
    });
    assert_eq!(program_text(f), before);
    failures
}

#[test]
fn release_source_does_not_replace_mandatory_index_registration() {
    let f = release_fixture("F3.2", &["src/release.rs"], &[]);
    fs::write(f.0.join("src/release.rs"), b"fn release() {}").unwrap();
    let program = program_text(&f).replace("generated = []\n", "");
    fs::write(f.0.join(PROGRAM_PATH), program).unwrap();

    for failures in assert_invalid_release_declaration(&f) {
        assert_eq!(
            failures,
            [CompletionFailure::OrphanOwnership {
                leaf: "F3.2".into(),
                path: RELEASE_INDEX.into(),
            }]
        );
    }
}

#[test]
fn another_leaf_cannot_claim_the_future_release_index_by_glob() {
    let f = release_fixture("F3.2", &[], &[RELEASE_INDEX]);
    let glob = "verification/release/*.json";
    let program = program_text(&f).replace("src/x.rs", glob);
    fs::write(f.0.join(PROGRAM_PATH), program).unwrap();
    let output = f.0.join(RELEASE_INDEX);
    fs::create_dir(output.parent().unwrap()).unwrap();
    fs::write(output.with_file_name("notes.json"), b"{}").unwrap();
    assert!(!output.try_exists().unwrap());

    for failures in assert_invalid_release_declaration(&f) {
        assert_eq!(
            failures,
            [CompletionFailure::OrphanOwnership {
                leaf: "X1".into(),
                path: glob.into(),
            }]
        );
    }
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
        assert_invalid_release_declaration(&f);
        assert!(!output.try_exists().unwrap());
        fs::write(&output, NONEMPTY_OBJECT).unwrap();
        assert_invalid_release_declaration(&f);
        assert_eq!(fs::read(&output).unwrap(), NONEMPTY_OBJECT);
    }
}

#[test]
fn invalid_release_declarations_fail_before_program_rewrite() {
    let cases: &[(&str, &[&str], &[&str])] = &[
        ("F3.1", &[], &[RELEASE_INDEX]),
        ("F3.2", &[], &["verification/release/typescript-7.0.1.json"]),
        ("F3.2", &[], &[RELEASE_INDEX, RELEASE_INDEX]),
        ("F3.2", &[RELEASE_INDEX], &[RELEASE_INDEX]),
        ("F3.2", &[RELEASE_INDEX], &[]),
        ("F3.2", &[], &[]),
    ];
    for &(id, owns, generated) in cases {
        let f = release_fixture(id, owns, generated);
        if !owns.is_empty() {
            fs::create_dir(f.0.join("verification/release")).unwrap();
            fs::write(f.0.join(RELEASE_INDEX), b"conflicting source").unwrap();
        }
        assert_invalid_release_declaration(&f);
    }
}
