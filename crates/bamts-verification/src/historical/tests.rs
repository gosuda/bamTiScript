use std::{
    fs,
    path::{Path, PathBuf},
};

use crate::{
    ErrorCode, Result,
    check_cells::{CheckContext, baseline_groups},
    evidence::WorkingDirectoryPolicy,
    facets::load_diagnostic_code_map,
    historical::{HistoricalLane, is_historical, observe_historical_lane},
    lane::{LaneBinding, LaneOutcome, LaneRequest},
    shard::{ExecutionMode, ObligationKey},
    suite::{
        COMPILER_CATALOG, SuiteSnapshot, TempDir, materialize_from_extracted, verify_snapshot,
    },
};

const HISTORICAL: &str = "typescript-5.9.3";
const CASE: &str = "compiler/tests/cases/compiler/a.ts";
const SOURCE: &str = "tests/cases/compiler/a.ts";
const PROJECT: &str = "project/tests/cases/project/stable.json";
const MAIN: &str = "tests/cases/projects/main/a.ts";
const EXTRA: &str = "tests/cases/projects/main/unlisted.ts";
const CLEAN: &str = "export const answer: number = 42;\n";
const DIAGNOSTICS: &str = "default#diagnostics";

struct Fixture {
    _root: TempDir,
    authority: PathBuf,
    lane: HistoricalLane,
    snapshot: SuiteSnapshot,
    ctx: CheckContext,
    binding: LaneBinding,
}

impl Fixture {
    fn new(inputs: &[(&str, &str)]) -> Self {
        let root = TempDir::new("bamts-historical").expect("new workspace");
        let authority = root
            .path()
            .join(format!("target/authority/{HISTORICAL}-tests"));
        let extracted = root.path().join("extracted");
        let snapshot_root = root.path().join("snapshot");
        for &(logical, text) in inputs {
            write(&extracted.join(logical), text);
            if !logical.starts_with("tests/baselines/") {
                write(&authority.join(logical), text);
            }
        }
        write(&extracted.join("LICENSE"), "Apache-2.0\n");
        write(&root.path().join("vendor/sources.toml"), "[invalid");
        materialize_from_extracted(&snapshot_root, &extracted).expect("materialize snapshot");
        let verified = verify_snapshot(&snapshot_root).expect("verify snapshot");
        let binding = verified
            .bind_compiler_lane(LaneBinding::fresh().expect("run"))
            .expect("bind");
        let repository = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let ctx = CheckContext {
            code_map: load_diagnostic_code_map(&repository).expect("diagnostic code map"),
            baseline_groups: baseline_groups(&verified.snapshot.index),
        };
        let lane = HistoricalLane::new(root.path());
        Self {
            _root: root,
            authority,
            lane,
            snapshot: verified.snapshot,
            ctx,
            binding,
        }
    }

    fn observe(&self, case: &str, config: &str, facet: &str) -> Result<LaneOutcome> {
        let key = ObligationKey::new(
            HISTORICAL,
            case,
            config,
            ExecutionMode::Aot,
            "x86_64-unknown-linux-gnu",
        )?;
        let request = LaneRequest::new(
            self.binding.clone(),
            1,
            key,
            [facet.to_owned()].into(),
            vec!["ts_lane_worker".to_owned()],
            WorkingDirectoryPolicy::RepositoryRoot,
            5_000,
        )?;
        observe_historical_lane(&self.lane, &self.snapshot, &self.ctx, &request)
    }

    fn diagnostics(&self, case: &str) -> Result<LaneOutcome> {
        self.observe(case, DIAGNOSTICS, "diagnostics")
    }

    fn require_reuse(&self, case: &str) {
        let outcome = self.diagnostics(case).expect("stable measurement");
        let LaneOutcome::Reused { artifacts, .. } = outcome else {
            panic!("{outcome:?}")
        };
        assert_eq!(artifacts.len(), 1);
        assert!(crate::schema::is_lower_hex(&artifacts["diagnostics"], 64));
    }

    fn require_live_pins(&self, case: &str) {
        let error = self
            .diagnostics(case)
            .expect_err("the live source manifest is deliberately malformed");
        assert_eq!(error.code(), ErrorCode::Toml, "{case}: {error}");
    }
}

fn write(path: &Path, text: &str) {
    fs::create_dir_all(path.parent().expect("input parent")).expect("directories");
    fs::write(path, text).expect("fixture input");
}

#[test]
fn changed_or_dropped_inputs_require_live_pins_but_missing_originals_are_io_errors() {
    let f = Fixture::new(&[(SOURCE, CLEAN)]);
    f.require_reuse(CASE);
    write(
        &f.authority.join(SOURCE),
        "export const answer: number = 43;\n",
    );
    f.require_live_pins(CASE);
    write(&f.authority.join("tests/cases/compiler/dropped.ts"), CLEAN);
    f.require_live_pins("compiler/tests/cases/compiler/dropped.ts");
    fs::remove_file(f.authority.join(SOURCE)).expect("remove original");
    assert_eq!(
        f.diagnostics(CASE).expect_err("missing input").code(),
        ErrorCode::Io
    );
}

#[test]
fn reuse_requires_identical_shared_declarations_even_when_the_source_matches() {
    let lib = "tests/lib/custom.d.ts";
    let f = Fixture::new(&[
        (
            SOURCE,
            "/// <reference path=\"/.lib/custom.d.ts\" />\nexport const answer: number = 42;\n",
        ),
        (lib, "declare const supported: number;\n"),
    ]);
    f.require_reuse(CASE);
    write(&f.authority.join(lib), "declare const supported: string;\n");
    f.require_live_pins(CASE);
}

#[test]
fn a_matching_file_cannot_authorize_another_configuration_facet_or_partition() {
    let f = Fixture::new(&[(SOURCE, CLEAN)]);
    f.require_reuse(CASE);
    for (case, config, facet) in [
        (CASE, "target=es5#diagnostics", "diagnostics"),
        (CASE, DIAGNOSTICS, "types"),
        (CASE, "default#source-map", "source-map"),
        (
            "compiler/tests/cases/compiler/../a.ts",
            DIAGNOSTICS,
            "diagnostics",
        ),
        (
            "conformance/tests/cases/compiler/a.ts",
            DIAGNOSTICS,
            "diagnostics",
        ),
    ] {
        let error = f
            .observe(case, config, facet)
            .expect_err("wrong obligation");
        assert_eq!(
            error.code(),
            ErrorCode::SetMismatch,
            "{case} {config} {facet}"
        );
    }
}

#[test]
fn project_reuse_depends_on_the_exact_project_tree_not_siblings_or_finder_metadata() {
    let unrelated = "tests/cases/projects/other/other.ts";
    let f = Fixture::new(&[
        (
            "tests/cases/project/stable.json",
            r#"{"projectRoot":"tests/cases/projects/main","inputFiles":["a.ts"]}"#,
        ),
        (MAIN, CLEAN),
        (EXTRA, CLEAN),
        (unrelated, CLEAN),
        (
            "tests/baselines/reference/project/stable/amd/stable.errors.txt",
            "",
        ),
        (
            "tests/baselines/reference/project/stable/node/stable.errors.txt",
            "",
        ),
    ]);
    write(&f.authority.join(unrelated), "export const updated = 42;\n");
    write(
        &f.authority.join("tests/cases/projects/main/.DS_Store"),
        "finder",
    );
    f.require_reuse(PROJECT);
    let extra = f.authority.join(EXTRA);
    write(&extra, "export const changed = 43;\n");
    f.require_live_pins(PROJECT);
    fs::remove_file(&extra).expect("remove project support");
    f.require_live_pins(PROJECT);
    write(&extra, CLEAN);
    f.require_reuse(PROJECT);
    write(
        &f.authority.join("tests/cases/projects/main/sub/added.ts"),
        CLEAN,
    );
    f.require_live_pins(PROJECT);
}

#[test]
fn reuse_needs_the_same_transitive_support_in_both_programs() {
    let root = "/// <reference path=\"/.lib/a.d.ts\" />\n";
    let extra = "/// <reference path=\"/.lib/b.d.ts\" />\n";
    let indirect = format!("{root}{CLEAN}");
    let direct = format!("{root}{extra}{CLEAN}");
    let fixture = |source: &str| {
        Fixture::new(&[
            (SOURCE, source),
            ("tests/lib/a.d.ts", "/// <reference path=\"./b.d.ts\" />\n"),
            ("tests/lib/b.d.ts", "declare const b: number;\n"),
        ])
    };
    fixture(&indirect).require_live_pins(CASE);
    let f = fixture(&direct);
    f.require_reuse(CASE);
    write(
        &f.authority.join("tests/lib/b.d.ts"),
        "declare const b: string;\n",
    );
    f.require_live_pins(CASE);
}

#[test]
fn project_roots_must_exist_and_agree_before_reuse_or_live_measurement() {
    for roots in [
        r#"["absent.ts"]"#,
        r#"["a.ts","a.ts"]"#,
        r#"["unlisted.ts"]"#,
    ] {
        let fixture =
            format!(r#"{{"projectRoot":"tests/cases/projects/main","inputFiles":{roots}}}"#);
        let f = Fixture::new(&[
            ("tests/cases/project/stable.json", &fixture),
            (
                "tests/cases/projects/main/tsconfig.json",
                r#"{"files":["a.ts"]}"#,
            ),
            (MAIN, CLEAN),
            (EXTRA, CLEAN),
        ]);
        for n in [42, 43] {
            write(
                &f.authority.join(MAIN),
                &format!("export const answer: number = {n};\n"),
            );
            assert_eq!(
                f.diagnostics(PROJECT)
                    .expect_err("invalid project roots")
                    .code(),
                ErrorCode::SetMismatch,
                "inputFiles={roots}, answer={n}"
            );
        }
    }
}

#[test]
fn output_paths_cannot_silently_change_to_project_relative() {
    let f = Fixture::new(&[(SOURCE, CLEAN)]);
    for option in [
        "outDir",
        "declarationDir",
        "rootDir",
        "baseUrl",
        "tsBuildInfoFile",
    ] {
        let value = if option == "tsBuildInfoFile" {
            "x.tsbuildinfo"
        } else {
            "src"
        };
        write(
            &f.authority.join(SOURCE),
            &format!("// @{option}: /{value}\n{CLEAN}"),
        );
        let config = format!("{}=/{value}#diagnostics", option.to_ascii_lowercase());
        assert_eq!(
            f.observe(CASE, &config, "diagnostics")
                .expect_err("absolute path")
                .code(),
            ErrorCode::SetMismatch,
            "{option}"
        );
    }
}

#[test]
fn historical_support_lookalikes_do_not_load_authority_files() {
    let f = Fixture::new(&[(SOURCE, CLEAN)]);
    for data in [
        "const text = `/.lib/absent.d.ts`;",
        "// '/.lib/absent.d.ts'",
        "const text = \"/.lib/absent.d.ts\";",
    ] {
        write(&f.authority.join(SOURCE), &format!("{data}\n{CLEAN}"));
        f.require_live_pins(CASE);
    }
}

#[test]
fn only_the_two_historical_catalogs_are_historical() {
    assert!(is_historical("typescript-6.0.2"));
    assert!(is_historical(HISTORICAL));
    assert!(!is_historical(COMPILER_CATALOG));
    assert!(!is_historical("test262"));
}
