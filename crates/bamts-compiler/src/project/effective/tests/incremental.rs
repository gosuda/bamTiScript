use super::*;

#[test]
fn compile_project_routes_effective_jsx_options_to_javascript_emit() {
    let fixture = Fixture::new();
    fixture.write("main.tsx", "export const view = <div />;\n");
    fixture.write(
        "runtime/jsx-runtime.ts",
        "export function jsx() {} export function jsxs() {} export const Fragment = 0;\n",
    );
    fixture.write(
        "tsconfig.json",
        r#"{"files":["main.tsx"],"compilerOptions":{"jsx":"react-jsx","jsxImportSource":"./runtime","outDir":"dist"}}"#,
    );
    let filesystem = fixture.filesystem();
    let project = EffectiveProject::load(&fixture.request("tsconfig.json"), &filesystem).unwrap();
    let report = compile_project(&project, &ProjectCompileOptions::default(), &filesystem).unwrap();
    let javascript = std::str::from_utf8(
        report
            .outputs
            .files
            .get(&fixture.0.join("dist/main.js"))
            .expect("project JavaScript output"),
    )
    .unwrap();
    assert!(javascript.contains("./runtime/jsx-runtime"));
    assert!(!javascript.contains("<div"));
}

#[test]
fn a_name_another_file_erases_leaves_no_trace_in_javascript() {
    let fixture = Fixture::new();
    fixture.write(
        "t.ts",
        "export interface I {}\nexport const v = 1;\nexport const enum K { A = 1 }\n",
    );
    fixture.write("only.d.ts", "export interface D {}\n");
    fixture.write(
        "main.ts",
        "import { I, v, K } from './t.js';\n\
         console.log(K.A);\n\
         export { I, v, K };\n\
         export { I as J } from './t.js';\n\
         export { D } from './only.js';\n",
    );
    fixture.write(
        "tsconfig.json",
        r#"{"files":["main.ts"],"compilerOptions":{"module":"esnext","target":"es2022","outDir":"dist"}}"#,
    );
    let filesystem = fixture.filesystem();
    let project = EffectiveProject::load(&fixture.request("tsconfig.json"), &filesystem).unwrap();
    let report = compile_project(&project, &ProjectCompileOptions::default(), &filesystem).unwrap();
    let javascript = std::str::from_utf8(
        report
            .outputs
            .files
            .get(&fixture.0.join("dist/main.js"))
            .expect("project JavaScript output"),
    )
    .unwrap();
    assert_eq!(
        javascript,
        "import { v } from './t.js';\nconsole.log(1);\nexport { v };\n"
    );
}

#[test]
fn exports_decide_what_is_erased_through_any_barrel() {
    let fixture = Fixture::new();
    fixture.write(
        "t.ts",
        "export const value = 2;\n\
         interface Foo {}\n\
         export { value as Foo };\n\
         export interface Real {}\n\
         export default interface Dflt {}\n\
         export const enum CE { A = 1 }\n",
    );
    fixture.write(
        "barrel.ts",
        "export * from './t.js';\n\
         export { Real as Renamed } from './t.js';\n\
         export { default as Props } from './t.js';\n",
    );
    fixture.write("impl.ts", "export const Config = 5;\n");
    fixture.write(
        "mid.ts",
        "type Config = 1;\n\
         export { Config } from './impl.js';\n\
         export { Shadow } from './impl2.js';\n\
         export * from './shadowed.js';\n",
    );
    fixture.write("impl2.ts", "export const Shadow = 6;\n");
    fixture.write("shadowed.ts", "export interface Shadow {}\n");
    fixture.write("lib.d.ts", "export declare type Declared = 1;\n");
    fixture.write(
        "main.ts",
        "import { Foo, Real, CE } from './barrel.js';\n\
         import { Renamed, Props } from './barrel.js';\n\
         import { Config, Shadow } from './mid.js';\n\
         console.log(Foo, Config, CE.A, Shadow);\n\
         export { Real, Renamed, Props, Foo };\n\
         export { Real as R2 } from './barrel.js';\n\
         export { Declared } from './lib.js';\n",
    );
    fixture.write(
        "tsconfig.json",
        r#"{"files":["main.ts"],"compilerOptions":{"module":"esnext","target":"es2022","outDir":"dist"}}"#,
    );
    let filesystem = fixture.filesystem();
    let project = EffectiveProject::load(&fixture.request("tsconfig.json"), &filesystem).unwrap();
    let report = compile_project(&project, &ProjectCompileOptions::default(), &filesystem).unwrap();
    let javascript = std::str::from_utf8(
        report
            .outputs
            .files
            .get(&fixture.0.join("dist/main.js"))
            .expect("project JavaScript output"),
    )
    .unwrap();
    assert_eq!(
        javascript,
        "import { Foo } from './barrel.js';\n\
         import { Config, Shadow } from './mid.js';\n\
         console.log(Foo, Config, 1, Shadow);\n\
         export { Foo };\n"
    );
}

#[test]
fn a_node_module_format_reads_the_package_above_the_project() {
    let fixture = Fixture::new();
    fixture.write("package.json", r#"{"type":"module"}"#);
    fixture.write("app/main.ts", "export const a = 1;\n");
    fixture.write(
        "app/tsconfig.json",
        r#"{"files":["main.ts"],"compilerOptions":{"module":"nodenext","outDir":"dist"}}"#,
    );
    let filesystem = fixture.filesystem();
    let project =
        EffectiveProject::load(&fixture.request("app/tsconfig.json"), &filesystem).unwrap();
    let report = compile_project(&project, &ProjectCompileOptions::default(), &filesystem).unwrap();
    let javascript = std::str::from_utf8(
        report
            .outputs
            .files
            .get(&fixture.0.join("app/dist/main.js"))
            .expect("project JavaScript output"),
    )
    .unwrap();
    assert!(javascript.contains("export const a"), "{javascript}");
}

#[test]
fn a_local_value_outranks_an_erased_import_of_its_name() {
    let fixture = Fixture::new();
    fixture.write("t.ts", "export interface T {}\n");
    fixture.write(
        "main.ts",
        "import { T } from './t.js';\nconst T = 1;\nexport default T;\nexport { T };\n",
    );
    fixture.write(
        "tsconfig.json",
        r#"{"files":["main.ts"],"compilerOptions":{"module":"esnext","target":"es2022","outDir":"dist"}}"#,
    );
    let filesystem = fixture.filesystem();
    let project = EffectiveProject::load(&fixture.request("tsconfig.json"), &filesystem).unwrap();
    let report = compile_project(&project, &ProjectCompileOptions::default(), &filesystem).unwrap();
    let javascript = std::str::from_utf8(
        report
            .outputs
            .files
            .get(&fixture.0.join("dist/main.js"))
            .expect("project JavaScript output"),
    )
    .unwrap();
    assert_eq!(
        javascript,
        "const T = 1;\nexport default T;\nexport { T };\n"
    );

    // A module importing that value keeps its import.
    fixture.write(
        "user.ts",
        "import D, { T } from './main.js';\nconsole.log(D, T);\n",
    );
    fixture.write(
        "ambient.d.ts",
        "export declare namespace N { function f(): number; }\n",
    );
    fixture.write(
        "values.ts",
        "import type { V } from './t.js';\nconst V = 1;\n\
         namespace W { export const a = 1; }\nexport { V, W };\n",
    );
    fixture.write(
        "user2.ts",
        "import { N } from './ambient.js';\nimport { V, W } from './values.js';\n\
         console.log(N, V, W);\n",
    );
    fixture.write(
        "tsconfig.json",
        r#"{"files":["user.ts","user2.ts"],"compilerOptions":{"module":"esnext","target":"es2022","outDir":"dist"}}"#,
    );
    let project = EffectiveProject::load(&fixture.request("tsconfig.json"), &filesystem).unwrap();
    let report = compile_project(&project, &ProjectCompileOptions::default(), &filesystem).unwrap();
    let output = |name: &str| {
        String::from_utf8(
            report
                .outputs
                .files
                .get(&fixture.0.join(name))
                .expect("project JavaScript output")
                .clone(),
        )
        .unwrap()
    };
    let first = output("dist/user.js");
    assert!(
        first.contains("import D, { T } from './main.js';"),
        "{first}"
    );
    let second = output("dist/user2.js");
    assert!(
        second.contains("import { N } from './ambient.js';"),
        "{second}"
    );
    assert!(
        second.contains("import { V, W } from './values.js';"),
        "{second}"
    );
    assert!(output("dist/values.js").contains("export { V, W };"));
}

#[test]
fn every_es_and_node_module_kind_emits() {
    for (module, package, source, expected) in [
        ("es2020", None, "main.ts", "export const a"),
        ("es2022", None, "main.ts", "export const a"),
        ("preserve", None, "main.ts", "export const a"),
        ("node16", None, "main.ts", "exports.a"),
        (
            "nodenext",
            Some(r#"{"type":"commonjs"}"#),
            "main.ts",
            "exports.a",
        ),
        (
            "nodenext",
            Some(r#"{"type":"module"}"#),
            "main.ts",
            "export const a",
        ),
        (
            "node20",
            Some(r#"{"type":"module"}"#),
            "main.ts",
            "export const a",
        ),
    ] {
        let fixture = Fixture::new();
        fixture.write(source, "export const a = 1;\n");
        if let Some(package) = package {
            fixture.write("package.json", package);
        }
        fixture.write(
            "tsconfig.json",
            &format!(
                r#"{{"files":["{source}"],"compilerOptions":{{"module":"{module}","outDir":"dist"}}}}"#
            ),
        );
        let filesystem = fixture.filesystem();
        let project =
            EffectiveProject::load(&fixture.request("tsconfig.json"), &filesystem).unwrap();
        let report =
            compile_project(&project, &ProjectCompileOptions::default(), &filesystem).unwrap();
        let javascript = std::str::from_utf8(
            report
                .outputs
                .files
                .get(&fixture.0.join("dist/main.js"))
                .expect("project JavaScript output"),
        )
        .unwrap();
        assert!(
            javascript.contains(expected),
            "{module} {package:?}: {javascript}"
        );
    }
}

#[test]
fn always_strict_emits_use_strict_prologue() {
    let fixture = Fixture::new();
    fixture.write("src/a.ts", "const a = 1;\n");
    fixture.write(
        "tsconfig.json",
        r#"{"files":["src/a.ts"],"compilerOptions":{"alwaysStrict":true,"outDir":"dist"}}"#,
    );
    let filesystem = fixture.filesystem();
    let project = EffectiveProject::load(&fixture.request("tsconfig.json"), &filesystem).unwrap();
    assert!(project.options().always_strict());
    let report = compile_project(&project, &ProjectCompileOptions::default(), &filesystem).unwrap();
    let javascript = std::str::from_utf8(
        report
            .outputs
            .files
            .get(&fixture.0.join("dist/a.js"))
            .expect("project JavaScript output"),
    )
    .unwrap();
    assert!(
        javascript.starts_with("\"use strict\";\n"),
        "alwaysStrict emits the prologue: {javascript}"
    );
}

#[test]
fn strict_implies_always_strict_prologue() {
    let fixture = Fixture::new();
    fixture.write("src/a.ts", "const a = 1;\n");
    fixture.write(
        "tsconfig.json",
        r#"{"files":["src/a.ts"],"compilerOptions":{"strict":true,"outDir":"dist"}}"#,
    );
    let filesystem = fixture.filesystem();
    let project = EffectiveProject::load(&fixture.request("tsconfig.json"), &filesystem).unwrap();
    assert!(project.options().always_strict());
    let report = compile_project(&project, &ProjectCompileOptions::default(), &filesystem).unwrap();
    let javascript = std::str::from_utf8(
        report
            .outputs
            .files
            .get(&fixture.0.join("dist/a.js"))
            .expect("project JavaScript output"),
    )
    .unwrap();
    assert!(
        javascript.starts_with("\"use strict\";\n"),
        "strict implies alwaysStrict: {javascript}"
    );
}

#[test]
fn compile_project_rejects_output_collisions_before_emission() {
    let fixture = Fixture::new();
    fixture.write("src/a.ts", "export const typed = 1;\n");
    fixture.write("src/a.js", "export const javascript = 1;\n");
    fixture.write(
        "tsconfig.json",
        r#"{"files":["src/a.ts","src/a.js"],"compilerOptions":{"allowJs":true,"rootDir":"src","outDir":"dist"}}"#,
    );
    let filesystem = fixture.filesystem();
    let project = EffectiveProject::load(&fixture.request("tsconfig.json"), &filesystem).unwrap();
    let error =
        compile_project(&project, &ProjectCompileOptions::default(), &filesystem).unwrap_err();
    assert!(matches!(
        error,
        ProjectCompileError::Output(OutputMapError::Collision { .. })
    ));
    assert!(!fixture.0.join("dist/a.js").exists());
}

fn map_json(report: &ProjectCompileResult, path: &Path) -> serde_helpers::MapView {
    serde_helpers::MapView::parse(
        report
            .outputs
            .files
            .get(path)
            .unwrap_or_else(|| panic!("missing output {}", path.display())),
    )
}

#[test]
fn contract_examples_match_type_script_7_source_map_naming() {
    let fixture = Fixture::new();
    fixture.write("src/sub/x.ts", "export const x = 1;\n");
    fixture.write(
        "tsconfig.json",
        r#"{
            "files":["src/sub/x.ts"],
            "compilerOptions":{
                "rootDir":"src",
                "outDir":"dist",
                "declaration":true,
                "sourceMap":true,
                "declarationMap":true
            }
        }"#,
    );

    let run = |map_root: Option<&str>, source_root: Option<&str>| {
        let filesystem = fixture.filesystem();
        let mut request = fixture.request("tsconfig.json");
        request.overrides.map_root = map_root.map(Arc::from);
        request.overrides.source_root = source_root.map(Arc::from);
        let project = EffectiveProject::load(&request, &filesystem).unwrap();
        let report =
            compile_project(&project, &ProjectCompileOptions::default(), &filesystem).unwrap();
        assert!(report.emitted);
        // Physical map files stay beside the planned outputs.
        assert!(
            report
                .outputs
                .files
                .contains_key(&fixture.0.join("dist/sub/x.js.map"))
        );
        assert!(
            report
                .outputs
                .files
                .contains_key(&fixture.0.join("dist/sub/x.d.ts.map"))
        );
        report
    };

    // Relative mapRoot, no sourceRoot: URL is relative to the emitting file
    // and `sources` is the path from the map directory to the source.
    let report = run(Some("maps"), None);
    let javascript = std::str::from_utf8(
        report
            .outputs
            .files
            .get(&fixture.0.join("dist/sub/x.js"))
            .unwrap(),
    )
    .unwrap();
    assert!(
        javascript.contains("//# sourceMappingURL=../../src/maps/sub/x.js.map"),
        "{javascript}"
    );
    let map = map_json(&report, &fixture.0.join("dist/sub/x.js.map"));
    // Upstream always writes the key: 256 of the 259 map JSON lines in the
    // TypeScript 7.0.2 authority baselines carry `"sourceRoot":""`, and all
    // 259 carry the key. An unset root serializes as the empty string.
    assert_eq!(map.source_root.as_deref(), Some(""));
    assert_eq!(map.sources, vec!["../../src/sub/x.ts".to_owned()]);

    // Relative mapRoot with sourceRoot: sources collapse to the common base
    // and the raw (normalized) sourceRoot rides in the JSON for both maps.
    let report = run(Some("maps"), Some("../sourceroot"));
    let map = map_json(&report, &fixture.0.join("dist/sub/x.js.map"));
    assert_eq!(map.source_root.as_deref(), Some("../sourceroot/"));
    assert_eq!(map.sources, vec!["sub/x.ts".to_owned()]);
    let declaration_map = map_json(&report, &fixture.0.join("dist/sub/x.d.ts.map"));
    assert_eq!(
        declaration_map.source_root.as_deref(),
        Some("../sourceroot/")
    );
    assert_eq!(declaration_map.sources, vec!["sub/x.ts".to_owned()]);

    // URL mapRoot: verbatim URL joined with the source-relative identity.
    let report = run(Some("https://maps.example.com/cdn"), None);
    let javascript = std::str::from_utf8(
        report
            .outputs
            .files
            .get(&fixture.0.join("dist/sub/x.js"))
            .unwrap(),
    )
    .unwrap();
    assert!(
        javascript.contains("//# sourceMappingURL=https://maps.example.com/cdn/sub/x.js.map",),
        "{javascript}"
    );
    let declaration = std::str::from_utf8(
        report
            .outputs
            .files
            .get(&fixture.0.join("dist/sub/x.d.ts"))
            .unwrap(),
    )
    .unwrap();
    assert!(
        declaration.contains("//# sourceMappingURL=https://maps.example.com/cdn/sub/x.d.ts.map",),
        "{declaration}"
    );
    let map = map_json(&report, &fixture.0.join("dist/sub/x.js.map"));
    assert_eq!(map.sources, vec!["../../src/sub/x.ts".to_owned()]);

    // Absolute mapRoot: absolute URL with the source-relative identity.
    let report = run(Some("/abs/maps"), None);
    let javascript = std::str::from_utf8(
        report
            .outputs
            .files
            .get(&fixture.0.join("dist/sub/x.js"))
            .unwrap(),
    )
    .unwrap();
    assert!(
        javascript.contains("//# sourceMappingURL=/abs/maps/sub/x.js.map"),
        "{javascript}"
    );

    let report = run(Some("../maps"), None);
    let javascript = std::str::from_utf8(
        report
            .outputs
            .files
            .get(&fixture.0.join("dist/sub/x.js"))
            .unwrap(),
    )
    .unwrap();
    assert!(
        javascript.contains("//# sourceMappingURL=../../maps/sub/x.js.map"),
        "{javascript}"
    );

    let report = run(Some(""), None);
    let javascript = std::str::from_utf8(
        report
            .outputs
            .files
            .get(&fixture.0.join("dist/sub/x.js"))
            .unwrap(),
    )
    .unwrap();
    assert!(
        javascript.contains("//# sourceMappingURL=x.js.map"),
        "{javascript}"
    );
}

#[test]
fn inline_maps_and_dotted_basenames_keep_source_relative_identity() {
    let fixture = Fixture::new();
    fixture.write("src/sub/name.part.ts", "export const value = 1;\n");
    fixture.write(
        "tsconfig.json",
        r#"{"files":["src/sub/name.part.ts"],"compilerOptions":{"rootDir":"src","outDir":"dist","inlineSourceMap":true,"sourceRoot":"https://src.example/"}}"#,
    );
    let filesystem = fixture.filesystem();
    let project = EffectiveProject::load(&fixture.request("tsconfig.json"), &filesystem).unwrap();
    let source = fixture.0.join("src/sub/name.part.ts");
    let mut planned = BTreeMap::new();
    planned.insert(
        ArtifactKind::JavaScript,
        fixture.0.join("dist/sub/name.part.js"),
    );
    let plan = super::super::super::output::OutputPlan {
        project_root: fixture.0.clone(),
        common_source_dir: fixture.0.join("src"),
        artifacts: BTreeMap::new(),
    };
    let names = source_map_names(&source, &planned, &plan, project.options());
    assert_eq!(names.js_source_name.as_deref(), Some("sub/name.part.ts"));

    let dotted = surface_map_names(
        &source,
        &fixture.0.join("dist/sub/name.part.js"),
        &fixture.0.join("dist/sub/name.part.js.map"),
        Some("https://maps.example/"),
        None,
        &fixture.0.join("src"),
        false,
    );
    assert_eq!(
        dotted.source_map_url.as_deref(),
        Some("https://maps.example/sub/name.part.js.map")
    );
}

#[test]
fn project_config_parses_and_preserves_raw_map_options() {
    let fixture = Fixture::new();
    fixture.write("src/a.ts", "export {};\n");
    fixture.write(
        "tsconfig.json",
        r#"{"files":["src/a.ts"],"compilerOptions":{"mapRoot":"maps/","sourceRoot":"https://src.example.com/"}}"#,
    );
    let project =
        EffectiveProject::load(&fixture.request("tsconfig.json"), &fixture.filesystem()).unwrap();
    assert_eq!(project.options().map_root(), Some("maps/"));
    assert_eq!(
        project.options().source_root(),
        Some("https://src.example.com/")
    );
}

#[test]
fn cli_string_overrides_reach_project_options_verbatim() {
    let fixture = Fixture::new();
    fixture.write("src/a.ts", "export {};\n");
    fixture.write("tsconfig.json", r#"{"files":["src/a.ts"]}"#);
    let mut request = fixture.request("tsconfig.json");
    request.overrides.map_root = Some(Arc::from("https://maps.example.com/cdn"));
    request.overrides.source_root = Some(Arc::from("/abs/root"));
    let project = EffectiveProject::load(&request, &fixture.filesystem()).unwrap();
    assert_eq!(
        project.options().map_root(),
        Some("https://maps.example.com/cdn")
    );
    assert_eq!(project.options().source_root(), Some("/abs/root"));
}
