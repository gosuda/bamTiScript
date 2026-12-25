pub(super) use super::*;
use crate::service::filesystem::OsFileSystem;
use std::{
    fs,
    sync::atomic::{AtomicU64, Ordering},
};

pub(super) static NEXT_FIXTURE: AtomicU64 = AtomicU64::new(0);

pub(super) struct Fixture(PathBuf);

impl Fixture {
    pub(super) fn new() -> Self {
        let path = std::env::temp_dir().join(format!(
            "bamts-effective-{}-{}",
            std::process::id(),
            NEXT_FIXTURE.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&path).unwrap();
        Self(path)
    }

    pub(super) fn write(&self, path: &str, source: &str) {
        let path = self.0.join(path);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, source).unwrap();
    }

    pub(super) fn filesystem(&self) -> OsFileSystem {
        OsFileSystem::new(&self.0).unwrap()
    }

    pub(super) fn request(&self, config: &str) -> ProjectLoadRequest {
        ProjectLoadRequest {
            config_path: Some(PathBuf::from(config)),
            cwd: self.0.clone(),
            overrides: ProjectOptionOverrides::default(),
            allow_missing_config: false,
            source_files: None,
        }
    }

    pub(super) fn direct_request(&self, sources: &[&str]) -> ProjectLoadRequest {
        ProjectLoadRequest {
            config_path: None,
            cwd: self.0.clone(),
            overrides: ProjectOptionOverrides::default(),
            allow_missing_config: true,
            source_files: Some(sources.iter().map(PathBuf::from).collect()),
        }
    }
}

#[test]
pub(super) fn explicit_source_files_skip_the_config_document() {
    let fixture = Fixture::new();
    fixture.write("root.ts", "export const root = 1;\n");
    fixture.write("extra/extra.ts", "export const extra = 2;\n");
    fixture.write(
        "tsconfig.json",
        r#"{"include":["**/*"],"compilerOptions":{"declaration":true}}"#,
    );
    let filesystem = fixture.filesystem();
    let project = EffectiveProject::load(&fixture.direct_request(&["root.ts"]), &filesystem)
        .expect("inferred project loads");
    assert_eq!(project.source_files(), &[fixture.0.join("root.ts")]);
    assert!(!project.options().declaration());
    assert!(!project.options().source_map());
}

impl Drop for Fixture {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.0).ok();
    }
}

#[test]
pub(super) fn extends_preserves_path_origins_and_override_precedence() {
    let fixture = Fixture::new();
    fixture.write("base/src/base.ts", "export const base = 1;");
    fixture.write("app/src/base.ts", "export const decoy = 1;");
    fixture.write(
        "base/tsconfig.json",
        r#"{"compilerOptions":{"strict":true},"include":["src/**/*.ts"]}"#,
    );
    fixture.write(
        "app/tsconfig.json",
        r#"{"extends":"../base/tsconfig.json"}"#,
    );
    let fs = fixture.filesystem();
    let inherited = EffectiveProject::load(&fixture.request("app/tsconfig.json"), &fs).unwrap();
    assert!(inherited.options().strict());
    assert_eq!(
        inherited.source_files(),
        &[fixture.0.join("base/src/base.ts")]
    );

    let mut overridden = fixture.request("app/tsconfig.json");
    overridden.overrides.strict = Some(false);
    let overridden = EffectiveProject::load(&overridden, &fs).unwrap();
    assert!(!overridden.options().strict());
}

#[test]
pub(super) fn strict_family_cli_overrides_reach_effective_options() {
    // The native tsc command line pins the member names (TS showConfig
    // baselines: noImplicitAny 35227919..., strictNullChecks 385f6fd5...,
    // strictPropertyInitialization b3dadd75...): a `--strict` request with
    // explicit member opt-outs must keep those members off.
    let fixture = Fixture::new();
    fixture.write("src/a.ts", "export const a = 1;\n");
    fixture.write(
        "tsconfig.json",
        r#"{"files":["src/a.ts"],"compilerOptions":{}}"#,
    );
    let fs = fixture.filesystem();
    let mut request = fixture.request("tsconfig.json");
    request.overrides.strict = Some(true);
    request.overrides.no_implicit_any = Some(false);
    request.overrides.strict_null_checks = Some(false);
    request.overrides.strict_property_initialization = Some(false);

    let project = EffectiveProject::load(&request, &fs).unwrap();
    assert!(project.options().strict());
    assert!(!project.options().no_implicit_any());
    assert!(!project.options().strict_null_checks());
    assert!(!project.options().strict_property_initialization());
    assert!(
        project.options().always_strict(),
        "alwaysStrict inherits strict"
    );
}

#[test]
pub(super) fn import_helpers_override_reaches_effective_options() {
    // importHelpers(target=es5).js shows the authority: with the option
    // on, emit imports the helpers from `tslib` instead of inlining them
    // (`var tslib_1 = require("tslib");` and `tslib_1.__extends(B, _super)`).
    // The argv override must land in the effective options the way the
    // tsconfig value does; before `import_helpers` existed on
    // `ProjectOptionOverrides` the override was dropped on the floor.
    let fixture = Fixture::new();
    fixture.write("src/a.ts", "export class A { }\n");
    fixture.write(
        "tsconfig.json",
        r#"{"files":["src/a.ts"],"compilerOptions":{"target":"es5","module":"commonjs"}}"#,
    );
    let fs = fixture.filesystem();
    let mut request = fixture.request("tsconfig.json");
    request.overrides.import_helpers = Some(true);

    let project = EffectiveProject::load(&request, &fs).unwrap();
    assert_eq!(project.options().import_helpers(), Some(true));
}

#[test]
pub(super) fn derived_compiler_options_win_without_erasing_inherited_keys() {
    let fixture = Fixture::new();
    fixture.write("src/a.ts", "export {};\n");
    fixture.write(
        "base.json",
        r#"{"compilerOptions":{"strict":true,"allowJs":true},"include":["src/a.ts"]}"#,
    );
    fixture.write(
        "tsconfig.json",
        r#"{"extends":"./base.json","compilerOptions":{"strict":false}}"#,
    );
    let project =
        EffectiveProject::load(&fixture.request("tsconfig.json"), &fixture.filesystem()).unwrap();
    assert!(!project.options().strict());
    assert!(project.options().allow_js());
}
#[test]
pub(super) fn composite_normalization_preserves_explicit_false() {
    let fixture = Fixture::new();
    fixture.write("a.ts", "export {};\n");
    fixture.write(
        "tsconfig.json",
        r#"{
            "files":["a.ts"],
            "compilerOptions":{
                "composite":true,
                "declaration":false,
                "incremental":false
            }
        }"#,
    );
    let project =
        EffectiveProject::load(&fixture.request("tsconfig.json"), &fixture.filesystem()).unwrap();
    assert!(project.options().composite());
    assert!(!project.options().declaration());
    assert!(!project.options().incremental());
}

#[test]
pub(super) fn empty_files_reports_ts18002() {
    let fixture = Fixture::new();
    fixture.write("tsconfig.json", r#"{"files":[]}"#);
    let error = EffectiveProject::load(&fixture.request("tsconfig.json"), &fixture.filesystem())
        .unwrap_err();
    assert!(matches!(
        &error,
        ProjectCompileError::Materialize(MaterializeError::FilesListEmpty { .. })
    ));
    assert!(error.to_string().starts_with("TS18002:"));
}

#[test]
pub(super) fn empty_expansion_reports_ts18003() {
    let fixture = Fixture::new();
    fixture.write("tsconfig.json", r#"{"include":["missing/**/*.ts"]}"#);
    let error = EffectiveProject::load(&fixture.request("tsconfig.json"), &fixture.filesystem())
        .unwrap_err();
    assert!(matches!(
        &error,
        ProjectCompileError::Materialize(MaterializeError::NoInputs { .. })
    ));
    assert!(error.to_string().starts_with("TS18003:"));
}

#[test]
pub(super) fn files_include_exclude_allow_js_and_out_dir_are_deterministic() {
    let fixture = Fixture::new();
    fixture.write("forced/kept.ts", "export {};\n");
    fixture.write("src/a.ts", "export {};\n");
    fixture.write("src/z.js", "export {};\n");
    fixture.write("src/data.json", "{}\n");
    fixture.write("src/excluded/no.ts", "export {};\n");
    fixture.write("src/out/generated.ts", "export {};\n");
    fixture.write(
        "tsconfig.json",
        r#"{
            "files":["forced/kept.ts","forced/kept.ts"],
            "include":["src/**/*"],
            "exclude":["src/excluded","forced"],
            "compilerOptions":{"allowJs":true,"outDir":"src/out"}
        }"#,
    );
    let fs = fixture.filesystem();
    let first = EffectiveProject::load(&fixture.request("tsconfig.json"), &fs).unwrap();
    let second = EffectiveProject::load(&fixture.request("tsconfig.json"), &fs).unwrap();
    let expected = vec![
        fixture.0.join("forced/kept.ts"),
        fixture.0.join("src/a.ts"),
        fixture.0.join("src/z.js"),
    ];
    assert_eq!(first.source_files(), expected);
    assert_eq!(first.source_files(), second.source_files());
}

#[test]
pub(super) fn default_include_and_excludes_skip_dependency_directories_and_out_dir() {
    let fixture = Fixture::new();
    fixture.write("a.ts", "export {};\n");
    fixture.write("ignored.js", "export {};\n");
    fixture.write("node_modules/dep/index.ts", "export {};\n");
    fixture.write("dist/generated.ts", "export {};\n");
    fixture.write("tsconfig.json", r#"{"compilerOptions":{"outDir":"dist"}}"#);
    let project =
        EffectiveProject::load(&fixture.request("tsconfig.json"), &fixture.filesystem()).unwrap();
    assert_eq!(project.source_files(), &[fixture.0.join("a.ts")]);
}
#[test]
pub(super) fn reference_closure_is_recursive_and_dependency_first() {
    let fixture = Fixture::new();
    fixture.write("app/tsconfig.json", r#"{"references":[{"path":"../lib"}]}"#);
    fixture.write(
        "lib/tsconfig.json",
        r#"{"references":[{"path":"../shared"}]}"#,
    );
    fixture.write("shared/tsconfig.json", "{}");
    let root = ProjectRoot::new(&fixture.0).unwrap();
    let (configs, graph) = load_reference_closure(
        &root,
        &[fixture.0.join("app/tsconfig.json")],
        &fixture.filesystem(),
    )
    .unwrap();
    assert_eq!(configs.len(), 3);
    assert_eq!(
        graph.topological_order().unwrap(),
        vec![
            fixture.0.join("shared/tsconfig.json"),
            fixture.0.join("lib/tsconfig.json"),
            fixture.0.join("app/tsconfig.json"),
        ]
    );
}

#[test]
pub(super) fn malformed_compiler_options_are_rejected_before_merging_or_overrides() {
    for invalid in ["[]", "null", "false", "42", r#""invalid""#] {
        for inherited in [false, true] {
            let fixture = Fixture::new();
            fixture.write("main.ts", "export const value = 1;\n");
            let malformed = format!(r#"{{"compilerOptions":{invalid}}}"#);
            if inherited {
                fixture.write("base.json", &malformed);
                fixture.write(
                    "tsconfig.json",
                    r#"{"extends":"./base.json","files":["main.ts"],"compilerOptions":{}}"#,
                );
            } else {
                fixture.write("tsconfig.json", &malformed);
            }
            let filesystem = fixture.filesystem();
            let mut request = fixture.request("tsconfig.json");
            request.overrides.strict = Some(true);
            let root = ProjectRoot::new(&fixture.0).unwrap();
            let errors = [
                EffectiveProject::load(&request, &filesystem).unwrap_err(),
                load_reference_closure(&root, &[fixture.0.join("tsconfig.json")], &filesystem)
                    .unwrap_err(),
            ];
            for error in errors {
                let offending = if inherited {
                    "base.json"
                } else {
                    "tsconfig.json"
                };
                assert!(
                    error
                        .to_string()
                        .contains(&fixture.0.join(offending).display().to_string()),
                    "{error}"
                );
                assert!(
                    matches!(
                        error,
                        ProjectCompileError::Config(ref diagnostics)
                            if diagnostics.iter().any(|diagnostic| matches!(
                                diagnostic,
                                super::super::tsconfig::TsConfigDiagnostic::InvalidField {
                                    field,
                                    expected: "an object",
                                } if field.as_ref() == "compilerOptions"
                            ))
                    ),
                    "invalid={invalid}, inherited={inherited}: {error}"
                );
            }
        }
    }
}

#[test]
pub(super) fn reference_closure_reports_missing_config() {
    let fixture = Fixture::new();
    fixture.write("tsconfig.json", r#"{"references":[{"path":"./missing"}]}"#);
    let root = ProjectRoot::new(&fixture.0).unwrap();
    let error = load_reference_closure(
        &root,
        &[fixture.0.join("tsconfig.json")],
        &fixture.filesystem(),
    )
    .unwrap_err();
    assert!(matches!(error, ProjectCompileError::ConfigNotFound { .. }));
}

#[test]
pub(super) fn reference_closure_reports_cycle() {
    let fixture = Fixture::new();
    fixture.write(
        "a/tsconfig.json",
        r#"{"compilerOptions":{"composite":true},"references":[{"path":"../b"}]}"#,
    );
    fixture.write(
        "b/tsconfig.json",
        r#"{"compilerOptions":{"composite":true},"references":[{"path":"../a"}]}"#,
    );
    let root = ProjectRoot::new(&fixture.0).unwrap();
    let error = load_reference_closure(
        &root,
        &[fixture.0.join("a/tsconfig.json")],
        &fixture.filesystem(),
    )
    .unwrap_err();
    assert!(matches!(
        error,
        ProjectCompileError::Reference(ref errors)
            if errors.iter().any(|error| matches!(error, ReferenceError::Cycle { .. }))
    ));
}

#[test]
pub(super) fn package_extends_materializes_inherited_sources() {
    let fixture = Fixture::new();
    fixture.write(
        "app/node_modules/preset/tsconfig.json",
        r#"{"compilerOptions":{"strict":true},"files":["src/base.ts"]}"#,
    );
    fixture.write(
        "app/node_modules/preset/src/base.ts",
        "export const base = 1;\n",
    );
    fixture.write("app/tsconfig.json", r#"{"extends":"preset"}"#);

    let project =
        EffectiveProject::load(&fixture.request("app/tsconfig.json"), &fixture.filesystem())
            .unwrap();
    assert!(project.options().strict());
    assert_eq!(
        project.source_files(),
        &[fixture.0.join("app/node_modules/preset/src/base.ts")]
    );
}

#[test]
pub(super) fn inline_sources_requires_a_javascript_map_in_projects() {
    let fixture = Fixture::new();
    fixture.write("src/a.ts", "export const a = 1;\n");
    fixture.write(
        "tsconfig.json",
        r#"{"files":["src/a.ts"],"compilerOptions":{"inlineSources":true}}"#,
    );
    let filesystem = fixture.filesystem();
    let project = EffectiveProject::load(&fixture.request("tsconfig.json"), &filesystem).unwrap();
    let error = compile_project(&project, &ProjectCompileOptions::default(), &filesystem)
        .expect_err("inlineSources without a JavaScript map must fail");
    assert!(matches!(
        error,
        ProjectCompileError::UnsupportedOption {
            option: "inlineSources without sourceMap or inlineSourceMap"
        }
    ));
}

#[test]
pub(super) fn removed_out_file_reports_positioned_ts5102_and_emits_per_file() {
    let fixture = Fixture::new();
    fixture.write("src/a.ts", "export const a = 1;\n");
    fixture.write(
        "tsconfig.json",
        r#"{"files":["src/a.ts"],"compilerOptions":{"outFile":"dist/bundle.js"}}"#,
    );
    let filesystem = fixture.filesystem();
    let project = EffectiveProject::load(&fixture.request("tsconfig.json"), &filesystem).unwrap();
    let result = compile_project(&project, &ProjectCompileOptions::default(), &filesystem).unwrap();
    let diagnostic = result
        .diagnostics
        .iter()
        .find(|diagnostic| diagnostic.code().as_str() == "5102")
        .expect("TS5102 is reported");
    assert_eq!(
        diagnostic.message(),
        "Option 'outFile' has been removed. Please remove it from your configuration."
    );
    assert!(
        result.tsconfig_source.is_some(),
        "positioned at the tsconfig key"
    );
    assert!(
        result
            .outputs
            .files
            .contains_key(&fixture.0.join("src/a.js")),
        "per-file output still emits: {:?}",
        result.outputs.files.keys().collect::<Vec<_>>()
    );
    assert!(
        !result
            .outputs
            .files
            .contains_key(&fixture.0.join("dist/bundle.js")),
        "no bundle is produced"
    );
}

#[test]
pub(super) fn removed_out_file_via_extends_is_unpositioned_and_emits_per_file() {
    let fixture = Fixture::new();
    fixture.write("src/a.ts", "export const a = 1;\n");
    fixture.write("base.json", r#"{"compilerOptions":{"outFile":"out.js"}}"#);
    fixture.write(
        "tsconfig.json",
        r#"{"extends":"./base.json","files":["src/a.ts"]}"#,
    );
    let filesystem = fixture.filesystem();
    let project = EffectiveProject::load(&fixture.request("tsconfig.json"), &filesystem).unwrap();
    let result = compile_project(&project, &ProjectCompileOptions::default(), &filesystem).unwrap();
    assert!(
        result
            .diagnostics
            .iter()
            .any(|diagnostic| diagnostic.code().as_str() == "5102"),
        "TS5102 is reported"
    );
    assert!(
        result.tsconfig_source.is_none(),
        "extends-supplied outFile leaves the diagnostic unanchored"
    );
    assert!(
        result
            .outputs
            .files
            .contains_key(&fixture.0.join("src/a.js"))
    );
}

#[test]
pub(super) fn removed_out_file_from_cli_override_is_unpositioned_on_direct_roots() {
    let fixture = Fixture::new();
    fixture.write("a.ts", "export const x = 1;\n");
    let filesystem = fixture.filesystem();
    let mut request = fixture.direct_request(&["a.ts"]);
    request.overrides.out_file = Some(fixture.0.join("x.js"));
    let project = EffectiveProject::load(&request, &filesystem).unwrap();
    let result = compile_project(&project, &ProjectCompileOptions::default(), &filesystem).unwrap();
    assert!(
        result
            .diagnostics
            .iter()
            .any(|diagnostic| diagnostic.code().as_str() == "5102"),
        "TS5102 is reported on the direct route"
    );
    assert!(
        result.tsconfig_source.is_none(),
        "direct route has no tsconfig anchor"
    );
    assert!(result.outputs.files.contains_key(&fixture.0.join("a.js")));
}

#[test]
pub(super) fn compile_project_reuses_graph_emits_maps_and_tracks_incremental_hashes() {
    let fixture = Fixture::new();
    fixture.write("src/shared.ts", "export const shared = 1;\n");
    fixture.write(
        "src/a.ts",
        "import { shared } from \"./shared\";\nexport const a = shared;\n",
    );
    fixture.write(
        "src/b.ts",
        "import { shared } from \"./shared\";\nexport const b = shared;\n",
    );
    fixture.write(
        "tsconfig.json",
        r#"{
            "files":["src/a.ts","src/b.ts"],
            "compilerOptions":{
                "rootDir":"src",
                "outDir":"dist",
                "declaration":true,
                "sourceMap":true,
                "inlineSources":true,
                "declarationMap":true,
                "incremental":true
            }
        }"#,
    );
    let filesystem = fixture.filesystem();
    let project = EffectiveProject::load(&fixture.request("tsconfig.json"), &filesystem).unwrap();
    let first = compile_project(&project, &ProjectCompileOptions::default(), &filesystem).unwrap();
    assert_eq!(
        first
            .sources
            .iter()
            .map(|source| source.path.clone())
            .collect::<BTreeSet<_>>(),
        BTreeSet::from([
            fixture.0.join("src/a.ts"),
            fixture.0.join("src/b.ts"),
            fixture.0.join("src/shared.ts"),
        ])
    );
    for relative in [
        "dist/a.js",
        "dist/a.js.map",
        "dist/a.d.ts",
        "dist/a.d.ts.map",
        "dist/b.js",
        "dist/b.js.map",
        "dist/b.d.ts",
        "dist/b.d.ts.map",
        "dist/shared.js",
        "dist/shared.js.map",
        "dist/shared.d.ts",
        "dist/shared.d.ts.map",
    ] {
        assert!(
            first.outputs.files.contains_key(&fixture.0.join(relative)),
            "{relative}"
        );
    }
    for (path, bytes) in &first.outputs.files {
        let text = std::str::from_utf8(bytes).expect("text artifact");
        if path.to_string_lossy().ends_with(".d.ts.map") {
            assert!(!text.contains("\"sourcesContent\""), "{}", path.display());
        } else if path.to_string_lossy().ends_with(".js.map") {
            assert!(text.contains("\"sourcesContent\""), "{}", path.display());
        }
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, bytes).unwrap();
    }
    let (info_path, first_info) = first.build_info.clone().expect("incremental build info");
    fs::write(&info_path, first_info.encode().unwrap()).unwrap();

    let unchanged =
        compile_project(&project, &ProjectCompileOptions::default(), &filesystem).unwrap();
    assert!(unchanged.up_to_date);
    assert!(unchanged.outputs.files.is_empty());

    fixture.write(
        "src/b.ts",
        "import { shared } from \"./shared\";\nexport const b = shared + 1;\n",
    );
    let changed_project =
        EffectiveProject::load(&fixture.request("tsconfig.json"), &filesystem).unwrap();
    let changed = compile_project(
        &changed_project,
        &ProjectCompileOptions::default(),
        &filesystem,
    )
    .unwrap();
    assert!(!changed.up_to_date);
    assert_ne!(
        changed.build_info.as_ref().unwrap().1.signature,
        first_info.signature
    );
}

#[test]
pub(super) fn compile_project_enforces_no_emit_and_no_emit_on_error() {
    let fixture = Fixture::new();
    fixture.write("bad.ts", "const value = ;\n");
    fixture.write(
        "no-emit.json",
        r#"{"files":["bad.ts"],"compilerOptions":{"noEmit":true,"incremental":true}}"#,
    );
    fixture.write(
        "no-emit-on-error.json",
        r#"{"files":["bad.ts"],"compilerOptions":{"outDir":"dist","noEmitOnError":true}}"#,
    );
    let filesystem = fixture.filesystem();
    let no_emit = EffectiveProject::load(&fixture.request("no-emit.json"), &filesystem).unwrap();
    let report = compile_project(&no_emit, &ProjectCompileOptions::default(), &filesystem).unwrap();
    assert!(!report.diagnostics.is_empty());
    assert!(!report.emitted);
    assert!(report.outputs.files.is_empty());
    assert!(report.build_info.is_none());

    let gated =
        EffectiveProject::load(&fixture.request("no-emit-on-error.json"), &filesystem).unwrap();
    let report = compile_project(&gated, &ProjectCompileOptions::default(), &filesystem).unwrap();
    assert!(!report.diagnostics.is_empty());
    assert!(!report.emitted);
    assert!(report.outputs.files.is_empty());
}

mod incremental;
