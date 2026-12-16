use super::*;
use std::path::Path;

fn declare_owners(f: &Scratch, first: &[&str], second: &str) {
    let program = program_text(f)
        .replace(r#"owns = ["src/x.rs"]"#, &format!("owns = {first:?}"))
        .replace(
            r#"owns = ["owners/x2.rs"]"#,
            &format!("owns = [{second:?}]"),
        );
    fs::write(f.0.join(PROGRAM_PATH), program).unwrap();
}

fn assert_owner_resolved(root: &Path, leaf: &str) {
    let ledger = root.join(COMPLETENESS_LEDGER_PATH);
    if ledger.exists() {
        fs::remove_file(&ledger).unwrap();
    }
    let report = verify_completion(root, &CompletionScope::Leaf(leaf.into())).unwrap();
    assert_eq!(report.scope, CompletionScope::Leaf(leaf.into()));
    assert_eq!(report.checked_leaves, 1);
    assert_eq!(report.checked_obligations, 0);
    assert_eq!(
        report.failures,
        [CompletionFailure::MissingReceipt {
            id: "completeness-ledger".into(),
        }]
    );
}

fn assert_invalid_ownership(f: &Scratch, expected: CompletionFailure) {
    let leaf = verify_completion(&f.0, &CompletionScope::Leaf("B1.1".into()));
    let regeneration = regenerate_completion_program(&f.0, RegenerateMode::Write);
    assert!(
        matches!(&leaf, Err(CompletionError::Invalid(errors)) if errors.contains(&expected))
            && matches!(&regeneration, Err(CompletionError::Invalid(errors)) if errors.contains(&expected)),
        "expected {expected:?}, got {leaf:?} and {regeneration:?}"
    );
}

#[test]
fn every_source_must_expand_to_at_least_one_file() {
    for path in [
        "docs/*.rs",
        "empty",
        "src/missing.rs",
        "src/X.rs",
        "src/x.rs/child.rs",
        "src/x.rs/",
    ] {
        let f = fixture("PASS", None);
        fs::create_dir(f.0.join("empty")).unwrap();
        fs::create_dir(f.0.join("docs")).unwrap();
        fs::write(f.0.join("docs/notes.txt"), "notes").unwrap();
        declare_owners(&f, &["src/x.rs", path], "docs/notes.txt");
        assert_invalid_ownership(
            &f,
            CompletionFailure::OrphanOwnership {
                leaf: "B1.1".into(),
                path: path.into(),
            },
        );
    }
}

#[test]
fn ownership_requires_relative_paths_inside_the_root() {
    let outside = fixture("PASS", None);
    let sibling = outside.0.file_name().unwrap().to_str().unwrap();
    for absolute in [false, true] {
        let f = fixture("PASS", None);
        let path = if absolute {
            std::path::absolute(f.0.join("src/x.rs"))
                .unwrap()
                .to_str()
                .unwrap()
                .to_owned()
        } else {
            format!("../{sibling}/src/x.rs")
        };
        fs::write(f.0.join("src/other.rs"), "fn other() {}").unwrap();
        declare_owners(&f, &[&path], "src/other.rs");
        assert_invalid_ownership(
            &f,
            CompletionFailure::OrphanOwnership {
                leaf: "B1.1".into(),
                path,
            },
        );
    }
}

#[cfg(unix)]
#[test]
fn a_checkout_root_may_be_a_symlink_but_its_owned_source_may_not() {
    use std::os::unix::fs::symlink;

    let checkout = fixture("PASS", None);
    let links = Scratch::new("links");
    let alias = Scratch(links.0.join("checkout"));
    symlink(std::path::absolute(&checkout.0).unwrap(), &alias.0).unwrap();

    for root in [&checkout.0, &alias.0] {
        regenerate_completion_program(root, RegenerateMode::Write).unwrap();
        assert_eq!(
            regenerate_completion_program(root, RegenerateMode::Check).unwrap(),
            RegenerateOutcome::Identical
        );
        assert_owner_resolved(root, "B1.1");
    }

    let source = checkout.0.join("src/x.rs");
    fs::rename(&source, checkout.0.join("src/target.rs")).unwrap();
    symlink("target.rs", source).unwrap();
    assert_invalid_ownership(
        &alias,
        CompletionFailure::OrphanOwnership {
            leaf: "B1.1".into(),
            path: "src/x.rs".into(),
        },
    );
}

#[cfg(unix)]
#[test]
fn neither_a_source_nor_its_ancestor_may_link_outside_the_root() {
    use std::os::unix::fs::symlink;

    let outside = fixture("PASS", None);
    let dir = std::path::absolute(outside.0.join("src")).unwrap();
    for path in ["linked.rs", "linked/x.rs", "linked/*.rs"] {
        let f = fixture("PASS", None);
        symlink(dir.join("x.rs"), f.0.join("linked.rs")).unwrap();
        symlink(&dir, f.0.join("linked")).unwrap();
        declare_owners(&f, &[path], "src/x.rs");
        assert_invalid_ownership(
            &f,
            CompletionFailure::OrphanOwnership {
                leaf: "B1.1".into(),
                path: path.into(),
            },
        );
    }
}

#[test]
fn a_nested_directory_and_a_glob_leave_nonmatching_neighbors_available() {
    let f = fixture("PASS", None);
    fs::create_dir_all(f.0.join("tree/nested")).unwrap();
    fs::write(f.0.join("tree/nested/item.rs"), "fn item() {}").unwrap();
    fs::write(f.0.join("src/notes.txt"), "notes").unwrap();
    declare_owners(&f, &["tree", "src/*.rs"], "src/notes.txt");
    regenerate_completion_program(&f.0, RegenerateMode::Write).unwrap();
    assert_eq!(
        regenerate_completion_program(&f.0, RegenerateMode::Check).unwrap(),
        RegenerateOutcome::Identical
    );
    for id in ["B1.1", "B1.2"] {
        assert_owner_resolved(&f.0, id);
    }
    #[cfg(unix)]
    {
        std::os::unix::fs::symlink("item.rs", f.0.join("tree/nested/link.rs")).unwrap();
        assert_invalid_ownership(
            &f,
            CompletionFailure::OrphanOwnership {
                leaf: "B1.1".into(),
                path: "tree".into(),
            },
        );
    }
}

#[cfg(all(unix, not(target_vendor = "apple")))]
#[test]
fn a_non_utf8_neighbor_neither_invalidates_nor_satisfies_a_source_glob() {
    use std::ffi::OsStr;
    use std::os::unix::ffi::OsStrExt;

    let f = fixture("PASS", None);
    fs::write(
        f.0.join("src").join(OsStr::from_bytes(b"\xff.txt")),
        "notes",
    )
    .unwrap();
    fs::write(f.0.join("other.txt"), "other").unwrap();
    declare_owners(&f, &["src/*.rs"], "other.txt");
    regenerate_completion_program(&f.0, RegenerateMode::Write).unwrap();
    assert_eq!(
        regenerate_completion_program(&f.0, RegenerateMode::Check).unwrap(),
        RegenerateOutcome::Identical
    );
    assert_owner_resolved(&f.0, "B1.1");

    fs::remove_file(f.0.join("src/x.rs")).unwrap();
    assert_invalid_ownership(
        &f,
        CompletionFailure::OrphanOwnership {
            leaf: "B1.1".into(),
            path: "src/*.rs".into(),
        },
    );
}

#[test]
fn distinct_declarations_cannot_own_the_same_expanded_file() {
    for (first, second) in [
        ("tree", "tree/nested/item.rs"),
        ("tree", "tree/nested/*.rs"),
        ("tree/nested/*.rs", "tree/nested/item.rs"),
    ] {
        let f = fixture("PASS", None);
        fs::create_dir_all(f.0.join("tree/nested")).unwrap();
        fs::write(f.0.join("tree/nested/item.rs"), "fn item() {}").unwrap();
        declare_owners(&f, &["src/x.rs", first], second);
        assert_invalid_ownership(
            &f,
            CompletionFailure::OwnershipConflict {
                path: "tree/nested/item.rs".into(),
                first: "B1.1".into(),
                second: "B1.2".into(),
            },
        );
    }
}

#[test]
fn generated_run_output_cannot_serve_as_owned_source() {
    for declaration in [
        "proof/completeness-ledger.json",
        "proof/*.json",
        "proof",
        "verification/evidence/release/cases.jsonl",
        "verification/evidence/release/*.jsonl",
        "verification/evidence/release",
    ] {
        for sources in [&[declaration][..], &["src/x.rs", declaration][..]] {
            let f = fixture("PASS", None);
            fs::write(f.0.join("proof/source.rs"), "fn source() {}").unwrap();
            fs::create_dir_all(f.0.join("verification/evidence/release")).unwrap();
            fs::write(
                f.0.join("verification/evidence/release/cases.jsonl"),
                "{}\n",
            )
            .unwrap();
            fs::write(
                f.0.join("verification/evidence/release/source.rs"),
                "fn source() {}",
            )
            .unwrap();
            declare_owners(&f, sources, "owners/x2.rs");
            assert_invalid_ownership(
                &f,
                CompletionFailure::OrphanOwnership {
                    leaf: "B1.1".into(),
                    path: declaration.into(),
                },
            );
        }
    }
}
