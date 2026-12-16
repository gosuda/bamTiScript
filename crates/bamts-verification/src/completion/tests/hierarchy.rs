use super::*;

fn assert_invalid_change(changes: &[(&str, &str)], expected: &[CompletionFailure]) {
    let f = fixture("PASS", None);
    let scope = CompletionScope::Leaf("B1.1".into());
    assert_eq!(
        regenerate_completion_program(&f.0, RegenerateMode::Check).unwrap(),
        RegenerateOutcome::Identical
    );
    let program: Program = toml::from_str(&program_text(&f)).unwrap();
    let selected = crate::completion::hierarchy::select(&program, &scope).unwrap();
    assert_eq!(
        selected
            .iter()
            .map(|leaf| leaf.id.as_str())
            .collect::<Vec<_>>(),
        ["B1.1"]
    );

    let original = program_text(&f);
    let mut invalid = original.clone();
    for &(from, to) in changes {
        let start = invalid
            .find(from)
            .unwrap_or_else(|| panic!("missing {from:?}"));
        invalid.replace_range(start..start + from.len(), to);
    }
    assert_ne!(original, invalid, "{changes:?}");
    fs::write(f.0.join(PROGRAM_PATH), &invalid).unwrap();
    for error in [
        verify_completion(&f.0, &scope).unwrap_err(),
        regenerate_completion_program(&f.0, RegenerateMode::Check).unwrap_err(),
        regenerate_completion_program(&f.0, RegenerateMode::Write).unwrap_err(),
    ] {
        assert!(
            matches!(&error, CompletionError::Invalid(failures)
                if failures.iter().any(|failure| expected.contains(failure))),
            "{changes:?}: expected one of {expected:?}, got {error:?}"
        );
    }
    assert_eq!(program_text(&f), invalid);
}

#[test]
fn rejects_root_self_cycle_before_leaf_verification_or_publication() {
    assert_invalid_change(
        &[(r#""root:runtime""#, r#""root:runtime", "root:product""#)],
        &[CompletionFailure::Cycle("root:product".into())],
    );
}

#[test]
fn rejects_cycle_across_roots_before_leaf_verification_or_publication() {
    assert_invalid_change(
        &[(r#""cluster:C9""#, r#""cluster:C9", "root:product""#)],
        &[
            CompletionFailure::Cycle("root:product".into()),
            CompletionFailure::Cycle("root:runtime".into()),
        ],
    );
}

#[test]
fn rejects_unreachable_root_even_when_all_leaves_are_reachable() {
    assert_invalid_change(
        &[("root:package", "cluster:F2")],
        &[CompletionFailure::Unreachable("root:package".into())],
    );
}

#[test]
fn rejects_unreachable_leaf_in_a_reachable_cluster() {
    assert_invalid_change(
        &[(r#""B1.2", "#, "")],
        &[CompletionFailure::Unreachable("leaf:B1.2".into())],
    );
}

#[test]
fn rejects_leaf_declaring_a_different_existing_cluster() {
    assert_invalid_change(
        &[(r#"cluster = "C9""#, r#"cluster = "C8""#)],
        &[CompletionFailure::HierarchyGap {
            parent: "leaf:C9".into(),
            child: "cluster:C8".into(),
        }],
    );
}

#[test]
fn rejects_missing_authority_and_invalid_edges_before_verification_or_publication() {
    let missing_authority = [CompletionFailure::HierarchyGap {
        parent: "root:product".into(),
        child: "root:authority".into(),
    }];
    assert_invalid_change(
        &[
            (
                r#"[[node]]
kind = "root"
id = "authority"
children = ["cluster:A1", "cluster:A2"]

"#,
                "",
            ),
            (r#""root:authority""#, r#""cluster:A1", "cluster:A2""#),
        ],
        &missing_authority,
    );
    assert_invalid_change(
        &[
            (r#""root:authority", "#, ""),
            (r#""cluster:B1""#, r#""root:authority", "cluster:B1""#),
        ],
        &missing_authority,
    );
    for children in [
        r#"["C9", "C9"]"#,
        r#"["leaf:C9", "leaf:C9"]"#,
        r#"["C9", "leaf:C9"]"#,
    ] {
        assert_invalid_change(
            &[(r#"["C9"]"#, children)],
            &[CompletionFailure::DuplicateEdge {
                parent: "cluster:C9".into(),
                child: "leaf:C9".into(),
            }],
        );
    }
    for (from, to, parent, child) in [
        (r#"["C9"]"#, r#"["C9", ""]"#, "cluster:C9", "leaf:"),
        (
            r#"["C9"]"#,
            r#"["C9", "leaf:missing"]"#,
            "cluster:C9",
            "leaf:missing",
        ),
        (r#"["cluster:F2"]"#, "[]", "root:package", ""),
    ] {
        assert_invalid_change(
            &[(from, to)],
            &[CompletionFailure::HierarchyGap {
                parent: parent.into(),
                child: child.into(),
            }],
        );
    }
    assert_invalid_change(
        &[
            (r#""root:native", "root:package", "#, ""),
            (r#""cluster:E1""#, r#""cluster:E1", "root:package""#),
            (r#""cluster:F2""#, r#""cluster:F2", "root:native""#),
        ],
        &[
            CompletionFailure::Cycle("root:native".into()),
            CompletionFailure::Cycle("root:package".into()),
        ],
    );
}

#[test]
fn same_named_cluster_and_leaf_resolve_bare_and_qualified_edges() {
    let f = fixture("PASS", None);
    let bare = program_text(&f);
    let qualified = bare.replacen(r#"["C9"]"#, r#"["leaf:C9"]"#, 1);
    assert_ne!(bare, qualified);
    let registered_program: Program = toml::from_str(&bare).unwrap();
    let runtime_ids: Vec<&str> = registered_program
        .leaf
        .iter()
        .filter(|leaf| leaf.catalogs == ["test262"])
        .map(|leaf| leaf.id.as_str())
        .collect();
    assert!(!runtime_ids.is_empty());
    for text in [bare, qualified] {
        fs::write(f.0.join(PROGRAM_PATH), &text).unwrap();
        let program: Program = toml::from_str(&text).unwrap();
        let selected =
            crate::completion::hierarchy::select(&program, &CompletionScope::Leaf("C9".into()))
                .unwrap();
        assert_eq!(
            selected
                .iter()
                .map(|leaf| leaf.id.as_str())
                .collect::<Vec<_>>(),
            ["C9"]
        );
        let selected =
            crate::completion::hierarchy::select(&program, &CompletionScope::Cluster("C9".into()))
                .unwrap();
        assert_eq!(
            selected
                .iter()
                .map(|leaf| leaf.id.as_str())
                .collect::<Vec<_>>(),
            ["C9"]
        );
        let selected = crate::completion::hierarchy::select(
            &program,
            &CompletionScope::Root("runtime".into()),
        )
        .unwrap();
        assert_eq!(
            selected
                .iter()
                .map(|leaf| leaf.id.as_str())
                .collect::<Vec<_>>(),
            runtime_ids
        );
        regenerate_completion_program(&f.0, RegenerateMode::Write).unwrap();
        assert_eq!(
            regenerate_completion_program(&f.0, RegenerateMode::Check).unwrap(),
            RegenerateOutcome::Identical
        );
    }
}
