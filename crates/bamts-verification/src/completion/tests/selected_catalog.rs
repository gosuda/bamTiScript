use super::*;
use crate::{rebuild::LEDGER_STATES, schema};
use serde_json::{Value, json};

const CATALOG: &str = "typescript-7.0.2";
const INTERNAL: &str = "typescript-7.0.2/fourslash/tests/cases/fourslash/a.ts#default#parse";
const PUBLIC: &str = "typescript-7.0.2/fourslash/tests/cases/fourslash/b.ts#default#diagnostics";
const HISTORICAL: [&str; 2] = ["typescript-6.0.2", "typescript-5.9.3"];

fn install_inputs(root: &Path) {
    let pins = include_bytes!("../../../../../vendor/sources.toml");
    let sources: schema::SourcesDocument =
        schema::parse_toml(Path::new(schema::SOURCES_PATH), pins).unwrap();
    for path in sources
        .source
        .iter()
        .filter_map(|pin| pin.vendored_path.as_ref())
    {
        fs::create_dir_all(root.join(path)).unwrap();
    }
    fs::write(root.join(schema::SOURCES_PATH), pins).unwrap();
    for catalog in [CATALOG, HISTORICAL[0], HISTORICAL[1]] {
        let cases = root.join(format!(
            "target/authority/{catalog}-tests/tests/cases/fourslash"
        ));
        fs::create_dir_all(&cases).unwrap();
        fs::write(cases.join("b.ts"), "//// const b = 2;\nverify.noErrors();").unwrap();
        if catalog == CATALOG {
            fs::write(cases.join("a.ts"), "//// const a = 1;\ngoTo.marker();").unwrap();
        }
    }
    let tests = root.join("target/authority/test262/test/built-ins/Array");
    fs::create_dir_all(&tests).unwrap();
    fs::write(tests.join("one.js"), "assert.sameValue([1].length, 1);").unwrap();
    fs::write(tests.join("two.js"), "assert.sameValue([1, 2].length, 2);").unwrap();
    let inputs: [(&str, &[u8]); 6] = [
        (
            "verification/catalog-inputs.json",
            include_bytes!("../../../../../verification/catalog-inputs.json"),
        ),
        (
            "formal/toolchains.toml",
            include_bytes!("../../../../../formal/toolchains.toml"),
        ),
        (
            "verification/formal/quint/runs.json",
            include_bytes!("../../../../../verification/formal/quint/runs.json"),
        ),
        (
            "proof/lean-assumptions.json",
            include_bytes!("../../../../../proof/lean-assumptions.json"),
        ),
        (
            "formal/redex/bytecode/step.rkt",
            include_bytes!("../../../../../formal/redex/bytecode/step.rkt"),
        ),
        (
            "verification/formal/trace-fixtures.jsonl",
            include_bytes!("../../../../../verification/formal/trace-fixtures.jsonl"),
        ),
    ];
    for (relative, bytes) in inputs {
        let file = root.join(relative);
        fs::create_dir_all(file.parent().unwrap()).unwrap();
        fs::write(file, bytes).unwrap();
    }
    catalog::regenerate_manifest(root, false).expect("fixture authority");
}

fn catalog_fixture() -> (Scratch, Value) {
    let scratch = fixture("PASS", None);
    let root = &scratch.0;
    install_inputs(root);
    let manifest = fs::read(root.join(schema::MANIFEST_PATH)).unwrap();
    let mut rows = vec![
        json!({"catalog":CATALOG,"id":format!("{CATALOG}:{INTERNAL}"),"state":"INAPPLICABLE_LANGUAGE_SERVICE","owner":"compiler","citation":"tests/cases/fourslash/a.ts","reason":"Internal fourslash DSL has no public operation.","matcher":INTERNAL}),
        json!({"catalog":CATALOG,"id":format!("{CATALOG}:{PUBLIC}"),"state":"PASS"}),
    ];
    for id in HISTORICAL {
        rows.push(json!({"catalog":id,"id":format!("{id}:{id}/fourslash/tests/cases/fourslash/b.ts#default#diagnostics"),"state":"PASS"}));
    }
    rows.push(json!({"catalog":"test262","id":"test262:test262/test262/test/built-ins/Array/one.js#default#runtime","state":"PASS"}));
    rows.push(json!({"catalog":"test262","id":"test262:test262/test262/test/built-ins/Array/two.js#default#runtime","state":"PASS"}));
    let authority: Value = serde_json::from_slice(include_bytes!(
        "../../../../../verification/catalog-inputs.json"
    ))
    .unwrap();
    for catalog in authority["catalogs"].as_array().unwrap() {
        let id = catalog["id"].as_str().unwrap();
        for name in catalog["identifiers"].as_array().unwrap() {
            let case = name.as_str().unwrap();
            rows.push(json!({"catalog":id,"id":format!("{id}:{case}"),"state":"PASS"}));
        }
    }
    let ledger = json!({"schema":crate::rebuild::LEDGER_SCHEMA,"states":LEDGER_STATES,"manifest_sha256":sha256_hex(&manifest),"rows":rows});
    (scratch, ledger)
}

fn inspect(scratch: &Scratch, ledger: &Value, scope: &CompletionScope) -> CompletionReport {
    fs::write(
        scratch.0.join(COMPLETENESS_LEDGER_PATH),
        serde_json::to_vec(ledger).unwrap(),
    )
    .unwrap();
    verify_completion(&scratch.0, scope).expect("valid completion program")
}

fn rejection(report: &CompletionReport, code: ErrorCode, marker: &str) {
    assert_eq!(report.checked_obligations, 0);
    let mut found = report.failures.iter().filter_map(|failure| match failure {
        CompletionFailure::CheckFailed { id, reason } if id == "completeness-ledger" => {
            Some(reason)
        }
        _ => None,
    });
    assert!(
        found
            .next()
            .is_some_and(|reason| reason.contains(code.as_str()) && reason.contains(marker)),
        "{report:?}"
    );
    assert_eq!(found.next(), None);
}

fn compiler_scopes() -> [CompletionScope; 4] {
    [
        CompletionScope::Leaf("B1.1".into()),
        CompletionScope::Cluster("B1".into()),
        CompletionScope::Root("compiler".into()),
        CompletionScope::Root("product".into()),
    ]
}

#[test]
fn a_matching_count_cannot_replace_the_selected_catalog_or_its_policy() {
    let (scratch, ledger) = catalog_fixture();
    let internal_id = format!("{CATALOG}:{INTERNAL}");
    let public_id = format!("{CATALOG}:{PUBLIC}");
    let foreign_id = format!("{public_id}.foreign");
    let mut altered = ledger.clone();
    altered["rows"][1]["id"] = json!(foreign_id);
    let mut duplicate = ledger.clone();
    duplicate["rows"]
        .as_array_mut()
        .unwrap()
        .push(ledger["rows"][1].clone());
    let mut extra = ledger.clone();
    extra["rows"]
        .as_array_mut()
        .unwrap()
        .push(altered["rows"][1].clone());
    let mut forged = ledger.clone();
    forged["rows"][0]["owner"] = json!("foreign");
    let mut hidden = ledger.clone();
    hidden["rows"][1] = ledger["rows"][0].clone();
    hidden["rows"][1]["id"] = json!(public_id);
    hidden["rows"][1]["matcher"] = json!(PUBLIC);
    let mut disguised = ledger.clone();
    disguised["rows"][0] = json!({"catalog":CATALOG,"id":internal_id,"state":"PASS"});
    let mut public_excluded = hidden.clone();
    public_excluded["rows"][1]["public_surface"] = json!("language-service-api");
    for scope in compiler_scopes() {
        let control = inspect(&scratch, &ledger, &scope);
        assert!(!control.failures.iter().any(|f| matches!(f, CompletionFailure::CheckFailed {id, ..} if id == "completeness-ledger")), "{control:?}");
        for (candidate, id) in [
            (&altered, &public_id),
            (&extra, &foreign_id),
            (&hidden, &public_id),
            (&disguised, &internal_id),
        ] {
            rejection(
                &inspect(&scratch, candidate, &scope),
                ErrorCode::SetMismatch,
                id,
            );
        }
        rejection(
            &inspect(&scratch, &duplicate, &scope),
            ErrorCode::SetMismatch,
            "duplicate",
        );
        rejection(
            &inspect(&scratch, &forged, &scope),
            ErrorCode::Transition,
            &internal_id,
        );
        let public = inspect(&scratch, &public_excluded, &scope);
        assert!(
            public
                .failures
                .contains(&CompletionFailure::PublicReachabilityExclusion {
                    obligation: public_id.clone(),
                    state: "INAPPLICABLE_LANGUAGE_SERVICE".into()
                }),
            "{public:?}"
        );
    }
}

#[test]
fn an_inconsistent_pass_names_the_offending_key_in_each_scope() {
    let (scratch, ledger) = catalog_fixture();
    let id = format!("{CATALOG}:{PUBLIC}");
    for (name, value) in [
        ("catalog", HISTORICAL[0]),
        ("citation", "borrowed"),
        ("reason", ""),
        ("public_surface", "internal-harness"),
    ] {
        let mut changed = ledger.clone();
        changed["rows"][1][name] = json!(value);
        for scope in compiler_scopes() {
            rejection(
                &inspect(&scratch, &changed, &scope),
                ErrorCode::SetMismatch,
                &id,
            );
        }
    }
}

#[test]
fn losing_one_key_fails_its_own_scope_and_product() {
    let (scratch, ledger) = catalog_fixture();
    for (id, root) in [
        (format!("{CATALOG}:{INTERNAL}"), "compiler"),
        (format!("{CATALOG}:{PUBLIC}"), "compiler"),
        (
            "test262:test262/test262/test/built-ins/Array/one.js#default#runtime".into(),
            "runtime",
        ),
        (
            "formal-lean:Bamti/Abi.lean::generation_never_wraps".into(),
            "native",
        ),
        (
            "formal-quint:atomics_waiters.qnt::WaiterTypeOK".into(),
            "native",
        ),
        (
            "formal-redex:control::bytecode/step.rkt::-->bc::observable-mutation".into(),
            "native",
        ),
    ] {
        let mut omission = ledger.clone();
        let rows = omission["rows"].as_array_mut().unwrap();
        let ordinal = rows
            .iter()
            .position(|r| r["id"] == id)
            .expect("declared key");
        rows.remove(ordinal);
        let id = id.as_str();
        for name in [root, "product"] {
            let scope = CompletionScope::Root(name.into());
            rejection(
                &inspect(&scratch, &omission, &scope),
                ErrorCode::SetMismatch,
                id,
            );
        }
        if root == "compiler" {
            for scope in [
                CompletionScope::Leaf("B1.1".into()),
                CompletionScope::Cluster("B1".into()),
            ] {
                rejection(
                    &inspect(&scratch, &omission, &scope),
                    ErrorCode::SetMismatch,
                    id,
                );
            }
        }
    }
}

#[test]
fn unselected_catalog_state_does_not_change_selected_leaf_evidence() {
    let (scratch, ledger) = catalog_fixture();
    let compiler = inspect(&scratch, &ledger, &CompletionScope::Root("compiler".into()));
    let expected = [HISTORICAL[1], HISTORICAL[0], CATALOG]
        .map(|id| CompletionFailure::MissingReceipt { id: id.into() });
    assert_eq!(compiler.failures, expected);
    let leaf = CompletionScope::Leaf("B1.1".into());
    let genuine = inspect(&scratch, &ledger, &leaf);
    assert_eq!(
        genuine.failures,
        [CompletionFailure::MissingReceipt { id: CATALOG.into() }]
    );
    let mut blocked = ledger.clone();
    blocked["rows"][2]["state"] = json!("BLOCKING_FAIL");
    assert_eq!(inspect(&scratch, &blocked, &leaf), genuine);
    let duplicate = blocked["rows"][2].clone();
    blocked["rows"].as_array_mut().unwrap().push(duplicate);
    assert_eq!(inspect(&scratch, &blocked, &leaf), genuine);
    let affected = inspect(
        &scratch,
        &blocked,
        &CompletionScope::Root("compiler".into()),
    );
    rejection(&affected, ErrorCode::SetMismatch, "duplicate");
}
