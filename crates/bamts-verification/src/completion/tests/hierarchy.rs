use super::*;

fn hierarchy() -> Scratch {
    let f = fixture("PASS", None);
    fs::write(f.0.join("src/x2.rs"), "fn x2() {}").unwrap();
    fs::write(f.0.join("src/c9.rs"), "fn c9() {}").unwrap();
    let mut text = program_text(&f)
        .replace(r#"["X1"]"#, r#"["X1", "X2"]"#)
        .replace(
            r#"["root:authority"]"#,
            r#"["root:authority", "root:runtime"]"#,
        );
    text.push_str(
        r#"
[[leaf]]
id = "X2"
cluster = "X"
owns = ["src/x2.rs"]
catalogs = ["test"]

[[leaf]]
id = "C9"
cluster = "C9"
owns = ["src/c9.rs"]
catalogs = ["test"]

[[node]]
kind = "cluster"
id = "C9"
children = ["C9"]

[[node]]
kind = "root"
id = "runtime"
children = ["cluster:C9"]
"#,
    );
    fs::write(f.0.join(PROGRAM_PATH), text).unwrap();
    f
}

fn assert_invalid_change(from: &str, to: &str) {
    let f = hierarchy();
    let product = verify_completion(&f.0, &CompletionScope::Root("product".into())).unwrap();
    assert!(product.is_pass(), "{:?}", product.failures);
    assert_eq!(product.checked_leaves, 3);

    let invalid = program_text(&f).replace(from, to);
    fs::write(f.0.join(PROGRAM_PATH), &invalid).unwrap();
    let verified = verify_completion(&f.0, &CompletionScope::Leaf("X1".into()));
    let checked = regenerate_completion_program(&f.0, RegenerateMode::Check);
    let written = regenerate_completion_program(&f.0, RegenerateMode::Write);
    for error in [
        verified.expect_err(to),
        checked.expect_err(to),
        written.expect_err(to),
    ] {
        assert!(
            matches!(&error, CompletionError::Invalid(failures) if !failures.is_empty()),
            "{from} -> {to}: {error:?}"
        );
    }
    assert_eq!(program_text(&f), invalid);
}

#[test]
fn rejects_root_self_cycle_before_leaf_verification_or_publication() {
    assert_invalid_change(r#""root:runtime""#, r#""root:runtime", "root:product""#);
}

#[test]
fn rejects_cycle_across_roots_before_leaf_verification_or_publication() {
    assert_invalid_change(r#"["cluster:C9"]"#, r#"["cluster:C9", "root:product"]"#);
}

#[test]
fn rejects_unreachable_root_even_when_all_leaves_are_reachable() {
    assert_invalid_change("root:runtime", "cluster:C9");
}

#[test]
fn rejects_unreachable_leaf_in_a_reachable_cluster() {
    assert_invalid_change(r#"["X1", "X2"]"#, r#"["X1"]"#);
}

#[test]
fn rejects_leaf_declaring_a_different_existing_cluster() {
    assert_invalid_change(r#"cluster = "C9""#, r#"cluster = "X""#);
}

#[test]
fn rejects_missing_authority_and_invalid_edges_before_verification_or_publication() {
    for (from, to) in [
        ("authority", "other"),
        (
            r#"["root:authority", "root:runtime"]"#,
            r#"["root:bridge", "root:runtime"]

[[node]]
kind = "root"
id = "bridge"
children = ["root:authority"]"#,
        ),
        (r#"["C9"]"#, r#"["C9", "C9"]"#),
        (r#"["C9"]"#, r#"["leaf:C9", "leaf:C9"]"#),
        (r#"["C9"]"#, r#"["C9", "leaf:C9"]"#),
        (r#"["C9"]"#, r#"["C9", ""]"#),
        (r#"["C9"]"#, r#"["C9", "leaf:missing"]"#),
        (
            r#"["cluster:C9"]"#,
            r#"["cluster:C9", "root:empty"]

[[node]]
kind = "root"
id = "empty"
children = []"#,
        ),
        (
            r#"["cluster:C9"]"#,
            r#"["cluster:C9"]

[[node]]
kind = "root"
id = "left"
children = ["root:right"]

[[node]]
kind = "root"
id = "right"
children = ["root:left"]"#,
        ),
    ] {
        assert_invalid_change(from, to);
    }
}

#[test]
fn same_named_cluster_and_leaf_resolve_bare_and_qualified_edges() {
    let f = hierarchy();
    let text = program_text(&f);
    for child in ["C9", "leaf:C9"] {
        let program = text.replace(r#"["C9"]"#, &format!("[{child:?}]"));
        fs::write(f.0.join(PROGRAM_PATH), program).unwrap();
        let cluster = verify_completion(&f.0, &CompletionScope::Cluster("C9".into())).unwrap();
        assert!(cluster.is_pass(), "{:?}", cluster.failures);
        assert_eq!(
            (cluster.checked_leaves, cluster.checked_obligations),
            (1, 1)
        );

        regenerate_completion_program(&f.0, RegenerateMode::Write).unwrap();
        assert_eq!(
            regenerate_completion_program(&f.0, RegenerateMode::Check).unwrap(),
            RegenerateOutcome::Identical
        );
        let root = verify_completion(&f.0, &CompletionScope::Root("runtime".into())).unwrap();
        assert!(root.is_pass(), "{:?}", root.failures);
        assert_eq!((root.checked_leaves, root.checked_obligations), (1, 1));
    }
}
