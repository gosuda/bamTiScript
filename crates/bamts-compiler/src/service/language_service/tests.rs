use std::fs;

use super::*;
use crate::service::{ServiceError, ServiceState, filesystem::OsFileSystem};
use crate::syntax::{ClassMember, PropertyName, SourceFile, Statement, TypeMember};

fn state(source: &str) -> (PathBuf, ServiceState<OsFileSystem>) {
    let root = crate::service::test_support::fresh_dir("bamts-language-service");
    let mut state = ServiceState::new(OsFileSystem::new(&root).expect("filesystem"));
    state.open("a.ts", source, 1).expect("open");
    (root, state)
}

#[test]
fn completion_navigation_references_and_rename_share_checker_snapshot() {
    let (root, mut state) = state("const answer = 1;\nans\nanswer;\n");
    let completions = state
        .completions("a.ts", Utf16Pos::new(21))
        .expect("completions");
    assert_eq!(
        completions
            .iter()
            .map(|item| item.name.as_str())
            .collect::<Vec<_>>(),
        ["answer"]
    );

    let definition = state
        .definition("a.ts", Utf16Pos::new(28))
        .expect("definition")
        .expect("symbol");
    assert_eq!(definition.range.start(), Utf16Pos::new(6));
    let references = state
        .references("a.ts", Utf16Pos::new(28))
        .expect("references");
    assert_eq!(references.len(), 2);
    let rename = state
        .rename("a.ts", Utf16Pos::new(28), "result")
        .expect("rename");
    assert_eq!(rename.edit.edits.len(), 2);
    assert!(
        rename
            .edit
            .edits
            .iter()
            .all(|edit| edit.replacement == "result")
    );
    fs::remove_dir_all(root).expect("remove root");
}

#[test]
fn unicode_identifiers_support_completion_navigation_and_rename() {
    for name in [
        "e\u{301}",
        "a\u{200c}",
        "a\u{200d}",
        "\u{2118}",
        "\u{10400}",
    ] {
        let source = format!("const {name} = 1;\n{name};");
        let positions = SourceText::new(source.as_str()).expect("source");
        let reference_byte = source.rfind(name).expect("reference");
        let reference = positions.byte_to_utf16(reference_byte).expect("boundary");
        let end = positions
            .byte_to_utf16(reference_byte + name.len())
            .expect("boundary");
        let (root, mut state) = state(&source);

        let definition = state
            .definition("a.ts", reference)
            .expect("definition query")
            .expect("Unicode identifier definition");
        assert_eq!(definition.range.start(), Utf16Pos::new(6), "{name:?}");
        let references = state.references("a.ts", reference).expect("references");
        assert_eq!(references.len(), 2, "{name:?}");
        let info = state
            .quick_info("a.ts", reference)
            .expect("quick info query")
            .expect("Unicode identifier quick info");
        assert_eq!(info.name, name);
        let completions = state.completions("a.ts", end).expect("completions");
        assert_eq!(completions.len(), 1, "{name:?}: {completions:?}");
        assert_eq!(completions[0].name, name);
        assert_eq!(completions[0].replacement.start(), reference);
        assert_eq!(completions[0].replacement.end(), end);
        let rename = state.rename("a.ts", reference, "result").expect("rename");
        assert_eq!(rename.edit.edits.len(), 2, "{name:?}");
        fs::remove_dir_all(root).expect("remove root");
    }
}

#[test]
fn rename_property_rejects_positions_inside_surrogate_pairs() {
    let source = "const a = { \u{10400}: 1 }; a.\u{10400};";
    let positions = SourceText::new(source).expect("source");
    let (root, mut state) = state(source);
    for (byte, _) in source.match_indices('\u{10400}') {
        let start = positions.byte_to_utf16(byte).expect("boundary");
        let position = Utf16Pos::new(start.get() + 1);
        assert!(
            matches!(
                state.rename("a.ts", position, "result"),
                Err(ServiceError::InvalidPosition { offset, .. })
                    if offset == position.get()
            ),
            "rename accepted a position inside a surrogate pair at {position:?}"
        );
    }
    fs::remove_dir_all(root).expect("remove root");
}

#[test]
fn rename_property_to_same_name_keeps_shorthand_unchanged() {
    let source = "const value = 1; const a = { value }; a.value; a[\"value\"];";
    let (root, mut state) = state(source);
    let rename = state
        .rename("a.ts", cursor(source, "a.value", 2), "value")
        .expect("unchanged property name does not conflict with itself");
    assert!(rename.edit.edits.is_empty());
    fs::remove_dir_all(root).expect("remove root");
}

#[test]
fn rename_checks_collisions_using_cooked_identifier_names() {
    for (source, needle, offset) in [
        ("const a = 1; const value = 2; value;", "value;", 0),
        (
            "const object = { a: 1, value: 2 }; object.value;",
            "object.value",
            7,
        ),
    ] {
        let (root, mut state) = state(source);
        let result = state.rename("a.ts", cursor(source, needle, offset), r"\u0061");
        assert!(
            matches!(result, Err(ServiceError::InvalidRename(_))),
            "{result:?}"
        );
        fs::remove_dir_all(root).expect("remove root");
    }
}

#[test]
fn rename_rejects_escaped_backslashes_in_identifier_names() {
    for (source, needle, offset) in [
        ("const a = 1; const value = 2; value;", "value;", 0),
        (
            "const object = { a: 1, value: 2 }; object.value;",
            "object.value",
            7,
        ),
    ] {
        let (root, mut state) = state(source);
        let position = cursor(source, needle, offset);
        for name in [r"\u005cu0061", r"\u{5c}u0061", r"a\u005cu0062"] {
            let result = state.rename("a.ts", position, name);
            assert!(
                matches!(result, Err(ServiceError::InvalidRename(_))),
                "{name:?}: {result:?}"
            );
        }
        fs::remove_dir_all(root).expect("remove root");
    }
}

#[test]
fn rename_validates_the_cooked_identifier_before_building_edits() {
    let source = "const value = 1; value;";
    let (root, mut state) = state(source);
    let position = cursor(source, "value;", 0);
    let rename = state
        .rename("a.ts", position, r"\u0061")
        .expect("escaped identifier rename");
    assert_eq!(rename.edit.edits.len(), 2);
    assert!(rename.edit.edits.iter().all(|edit| edit.replacement == "a"));
    for name in [r"\u006cet", r"\u0061wait", r"\u0069f", r"\u0020", r"\u{}"] {
        assert!(
            matches!(
                state.rename("a.ts", position, name),
                Err(ServiceError::InvalidRename(_))
            ),
            "rename accepted invalid cooked identifier {name:?}"
        );
    }
    fs::remove_dir_all(root).expect("remove root");
}

#[test]
fn rename_property_accepts_keyword_identifier_names() {
    let source = "const value = 1; const object = { value }; object.value; object[\"value\"];";
    let (root, mut state) = state(source);
    let shorthand = cursor(source, "value };", 0);
    for (name, canonical) in [
        ("type", "type"),
        (r"\u0074ype", "type"),
        ("class", "class"),
        (r"\u0063lass", "class"),
        ("default", "default"),
        (r"\u0064efault", "default"),
        ("await", "await"),
        (r"\u0061wait", "await"),
        ("new", "new"),
        (r"\u006eew", "new"),
        ("readonly", "readonly"),
        (r"\u0072eadonly", "readonly"),
        ("constructor", "constructor"),
        (r"\u0063onstructor", "constructor"),
    ] {
        let rename = state
            .rename("a.ts", cursor(source, "object.value", 7), name)
            .expect("keywords are valid property names");
        assert_eq!(rename.edit.edits.len(), 3, "{name:?}");
        for edit in &rename.edit.edits {
            assert_eq!(edited_text(source, edit), "value");
            let expected = if edit.range.start() == shorthand {
                format!("{canonical}: value")
            } else {
                canonical.to_owned()
            };
            assert_eq!(edit.replacement, expected, "{name:?}");
        }
    }
    fs::remove_dir_all(root).expect("remove root");
}

#[test]
fn rename_class_members_rejects_constructor_targets() {
    for source in [
        "class C { value() {} } const c = new C(); c.value();",
        "class C { \"value\"() {} } const c = new C(); c.value();",
        "class C { value = 1; } const c = new C(); c.value;",
        "class C { \"value\" = 1; } const c = new C(); c.value;",
    ] {
        let (root, mut state) = state(source);
        for name in ["constructor", r"\u0063onstructor"] {
            assert!(
                matches!(
                    state.rename("a.ts", cursor(source, "c.value", 2), name),
                    Err(ServiceError::InvalidRename(_))
                ),
                "{source}: {name:?}"
            );
        }
        fs::remove_dir_all(root).expect("remove root");
    }
}

#[test]
fn rename_type_method_keywords_preserves_method_signatures() {
    for source in [
        "interface I { value(): void; } declare const object: I; object.value();",
        "interface I { \"value\"(): void; } declare const object: I; object.value();",
    ] {
        let (root, mut state) = state(source);
        for name in ["new", "readonly"] {
            let rename = state
                .rename("a.ts", cursor(source, "object.value", 7), name)
                .expect("type method rename");
            assert_eq!(rename.edit.edits.len(), 2);
            let renamed = parse_renamed_source(source, rename);
            let Statement::Interface(interface) = renamed.statements()[0].data() else {
                panic!("interface declaration changed kind");
            };
            assert_eq!(interface.members.len(), 1);
            let TypeMember::Method(method) = interface.members[0].data() else {
                panic!("property rename changed the method signature kind");
            };
            assert_quoted_property_name(&renamed, &method.name, name);
        }
        fs::remove_dir_all(root).expect("remove root");
    }
}

#[test]
fn rename_type_property_to_readonly_preserves_the_property() {
    let source = "interface I { value: number; } const object: I = { value: 1 }; object.value;";
    let (root, mut state) = state(source);
    let rename = state
        .rename("a.ts", cursor(source, "object.value", 7), "readonly")
        .expect("type property rename");
    assert_eq!(rename.edit.edits.len(), 3);
    let renamed = parse_renamed_source(source, rename);
    let Statement::Interface(interface) = renamed.statements()[0].data() else {
        panic!("interface declaration changed kind");
    };
    assert_eq!(interface.members.len(), 1);
    let TypeMember::Property(property) = interface.members[0].data() else {
        panic!("property rename changed the property signature kind");
    };
    assert!(!property.readonly);
    assert_quoted_property_name(&renamed, &property.name, "readonly");
    assert!(renamed.source_text().as_str().contains("{ readonly: 1 }"));
    fs::remove_dir_all(root).expect("remove root");
}

#[test]
fn rename_class_field_keywords_preserves_following_members() {
    let source = "class C { value\nnext: number; }";
    let (root, mut state) = state(source);
    for name in ["readonly", "static", "public", "get", "set"] {
        let rename = state
            .rename("a.ts", cursor(source, "value", 0), name)
            .expect("class field rename");
        assert_eq!(rename.edit.edits.len(), 1);
        let renamed = parse_renamed_source(source, rename);
        let Statement::Class(class) = renamed.statements()[0].data() else {
            panic!("class declaration changed kind");
        };
        assert_eq!(class.members.len(), 2, "{name:?}");
        for member in &class.members {
            let ClassMember::Property(property) = member.data() else {
                panic!("property rename changed the class field kind");
            };
            assert!(!property.modifiers.is_readonly);
            assert!(!property.modifiers.is_static);
            assert!(property.modifiers.accessibility.is_none());
        }
        let ClassMember::Property(property) = class.members[0].data() else {
            unreachable!("class property checked above");
        };
        assert_quoted_property_name(&renamed, &property.name, name);
    }
    fs::remove_dir_all(root).expect("remove root");
}

#[test]
fn rename_ignores_unrelated_nested_shadowing_declarations() {
    let (root, mut state) =
        state("const outer = 1; { const replacement = 2; replacement; } outer;");
    let rename = state
        .rename("a.ts", Utf16Pos::new(58), "replacement")
        .expect("nested declaration is outside the target scope");
    assert_eq!(rename.edit.edits.len(), 2);
    assert!(
        rename
            .edit
            .edits
            .iter()
            .all(|edit| edit.replacement == "replacement")
    );
    fs::remove_dir_all(root).expect("remove root");
}

#[test]
fn diagnostics_include_the_syntax_errors_of_the_scanner_and_parser() {
    let (root, mut state) = state("let text = \"unterminated;\r\n");
    let diagnostics = state.diagnostics("a.ts").expect("diagnostics");
    assert!(
        diagnostics.iter().any(|item| {
            item.severity == DiagnosticSeverity::Error && item.range.start() == Utf16Pos::new(25)
        }),
        "{diagnostics:?}"
    );
    fs::remove_dir_all(root).expect("remove root");
}

#[test]
fn diagnostics_and_failure_paths_are_public_data() {
    let (root, mut state) = state("const value: number = 'wrong';");
    assert!(
        state
            .diagnostics("a.ts")
            .expect("diagnostics")
            .iter()
            .any(|item| item.code == "BAMTS-C004")
    );
    assert!(matches!(
        state.definition("a.ts", Utf16Pos::new(10_000)),
        Err(ServiceError::InvalidPosition { .. })
    ));
    assert!(matches!(
        state.rename("a.ts", Utf16Pos::new(6), "not-valid!"),
        Err(ServiceError::InvalidRename(_))
    ));
    fs::remove_dir_all(root).expect("remove root");
}
#[test]
fn quick_info_renders_primitives_functions_and_unions() {
    let (root, mut state) = state(
        "const value: number = 1;\nfunction greet(name: string): string { return name; }\nconst choice: number | string = value;\n",
    );
    let value = state
        .quick_info("a.ts", Utf16Pos::new(6))
        .expect("quick info")
        .expect("value");
    assert_eq!(value.type_display, "number");
    assert_eq!(value.display(), "const value: number");
    let function = state
        .quick_info("a.ts", Utf16Pos::new(34))
        .expect("quick info")
        .expect("function");
    assert_eq!(function.type_display, "(name: string) => string");
    assert_eq!(
        function.display(),
        "function greet: (name: string) => string"
    );
    let union = state
        .quick_info("a.ts", Utf16Pos::new(85))
        .expect("quick info")
        .expect("union");
    assert_eq!(union.type_display, "number | string");
    std::fs::remove_dir_all(root).expect("remove root");
}

#[test]
fn quick_info_uses_reference_token_range_and_returns_none_for_whitespace() {
    let (root, mut state) = state("const answer: number = 1;\nanswer;\n");
    let info = state
        .quick_info("a.ts", Utf16Pos::new(30))
        .expect("quick info")
        .expect("reference");
    assert_eq!(info.range.start(), Utf16Pos::new(26));
    assert_eq!(info.range.end(), Utf16Pos::new(32));
    assert!(
        state
            .quick_info("a.ts", Utf16Pos::new(25))
            .expect("whitespace")
            .is_none()
    );
    std::fs::remove_dir_all(root).expect("remove root");
}

#[test]
fn semantic_ranges_distinguish_shadowed_symbols() {
    let (root, mut state) =
        state("const value: number = 1;\n{ const value: string = \"x\"; value; }\nvalue;\n");
    let inner = state
        .quick_info("a.ts", Utf16Pos::new(54))
        .expect("quick info")
        .expect("inner reference");
    let outer = state
        .quick_info("a.ts", Utf16Pos::new(63))
        .expect("quick info")
        .expect("outer reference");
    assert_eq!(inner.type_display, "string");
    assert_eq!(outer.type_display, "number");
    assert_eq!(
        state
            .references("a.ts", Utf16Pos::new(54))
            .expect("inner references")
            .into_iter()
            .map(|location| location.range.start())
            .collect::<Vec<_>>(),
        [Utf16Pos::new(33), Utf16Pos::new(54)]
    );
    assert_eq!(
        state
            .references("a.ts", Utf16Pos::new(63))
            .expect("outer references")
            .into_iter()
            .map(|location| location.range.start())
            .collect::<Vec<_>>(),
        [Utf16Pos::new(6), Utf16Pos::new(63)]
    );
    std::fs::remove_dir_all(root).expect("remove root");
}

#[test]
fn quick_info_reports_member_property_type() {
    let (root, mut state) =
        state("const value: number = 1;\nconst object = { value: \"x\" };\nobject.value;\n");
    let property = state
        .quick_info("a.ts", Utf16Pos::new(63))
        .expect("quick info")
        .expect("property reference");
    assert_eq!(property.kind, QuickInfoKind::Property);
    assert_eq!(property.type_display, "string");
    assert_eq!(property.display(), "property value: string");
    std::fs::remove_dir_all(root).expect("remove root");
}

#[test]
fn quick_info_honors_utf16_positions_and_cancellation() {
    let (root, mut state) = state("const value: number = 1;\n😀; value;\n");
    let info = state
        .quick_info("a.ts", Utf16Pos::new(29))
        .expect("quick info")
        .expect("reference");
    assert_eq!(info.name, "value");
    let cancellation = bamts_cancel::CancellationToken::new();
    cancellation.cancel();
    assert!(matches!(
        state.quick_info_with_cancel("a.ts", Utf16Pos::new(29), &cancellation),
        Err(ServiceError::Cancelled)
    ));
    std::fs::remove_dir_all(root).expect("remove root");
}

fn cursor(source: &str, needle: &str, offset: usize) -> Utf16Pos {
    let position = source.find(needle).expect("fixture contains cursor needle") + offset;
    Utf16Pos::new(position)
}

fn edited_text<'a>(source: &'a str, edit: &DocumentEdit) -> &'a str {
    let start = edit.range.start().get();
    let end = edit.range.end().get();
    source.get(start..end).expect("ASCII fixture edit range")
}

fn parse_renamed_source(source: &str, rename: RenameResult) -> SourceFile {
    let positions = SourceText::new(source).expect("source");
    let mut edits = rename.edit.edits;
    edits.sort_unstable_by_key(|edit| std::cmp::Reverse(edit.range.start()));
    let mut renamed = source.to_owned();
    for edit in edits {
        let start = positions.utf16_to_byte(edit.range.start()).expect("start");
        let end = positions.utf16_to_byte(edit.range.end()).expect("end");
        renamed.replace_range(start..end, &edit.replacement);
    }
    let parsed = crate::parser::parse(scanner::scan(
        SourceId::new(0),
        ScriptKind::TypeScript,
        Arc::new(SourceText::new(renamed).expect("renamed source")),
    ));
    assert!(
        parsed.diagnostics().is_empty(),
        "{:?}",
        parsed.diagnostics()
    );
    parsed.into_parts().0
}

fn assert_quoted_property_name(source: &SourceFile, name: &PropertyName, expected: &str) {
    let PropertyName::String(literal) = name else {
        panic!("keyword declaration name must be quoted");
    };
    let lexeme = source.token_text(literal.data().token()).expect("literal");
    let value = crate::literal::string_value(lexeme).expect("string literal");
    assert!(value.eq_ascii(expected), "{lexeme}: {expected}");
}

#[test]
fn rename_property_covers_anchor_forms_and_preserves_shorthand_binding() {
    let source =
        "const value = 1; const a = { \"other\": 2, value }; a.other; a[\"other\"]; a?.other;";
    let (root, mut state) = state(source);
    let rename = state
        .rename("a.ts", cursor(source, "a.other", 2), "result")
        .expect("static property rename");
    assert_eq!(rename.edit.edits.len(), 4);
    assert!(
        rename
            .edit
            .edits
            .iter()
            .all(|edit| edited_text(source, edit) == "other")
    );

    let shorthand = state
        .rename("a.ts", cursor(source, "value };", 0), "result")
        .expect("shorthand property rename");
    assert_eq!(shorthand.edit.edits.len(), 1);
    assert_eq!(shorthand.edit.edits[0].replacement, "result: value");
    assert_eq!(edited_text(source, &shorthand.edit.edits[0]), "value");
    fs::remove_dir_all(root).expect("remove root");
}

#[test]
fn rename_property_keeps_unrelated_structurally_equal_owners_separate() {
    let source = "const a = { value: 1 }; const b = { value: 2 }; a.value; b.value;";
    let (root, mut state) = state(source);
    let rename = state
        .rename("a.ts", cursor(source, "a.value", 2), "result")
        .expect("owner-local property rename");
    assert_eq!(rename.edit.edits.len(), 2);
    let mut starts: Vec<usize> = rename
        .edit
        .edits
        .iter()
        .map(|edit| edit.range.start().get())
        .collect();
    starts.sort_unstable();
    assert_eq!(
        starts,
        [
            source.find("value: 1").expect("a declaration"),
            source.find("a.value").expect("a access") + 2,
        ]
    );
    fs::remove_dir_all(root).expect("remove root");
}

#[test]
fn rename_property_includes_bracket_access_on_annotated_receiver() {
    let source = "interface I { value: string } const a: I = { value: \"x\" }; a[\"value\"];";
    let (root, mut state) = state(source);
    let rename = state
        .rename("a.ts", cursor(source, "a[\"value\"]", 4), "result")
        .expect("bracket property rename");
    assert_eq!(rename.edit.edits.len(), 3, "{rename:?}");
    fs::remove_dir_all(root).expect("remove root");
}

#[test]
fn rename_property_includes_bracket_access_in_function_body() {
    let source = "interface I { value: string } function f(o: I) { o[\"value\"]; }";
    let (root, mut state) = state(source);
    let from_interface = state
        .rename("a.ts", cursor(source, "{ value", 2), "result")
        .expect("interface trigger");
    assert_eq!(from_interface.edit.edits.len(), 2, "{from_interface:?}");
    let from_bracket = state.rename("a.ts", cursor(source, "o[\"value\"]", 4), "result");
    assert!(
        matches!(&from_bracket, Ok(result) if result.edit.edits.len() == 2),
        "{from_bracket:?}"
    );
    fs::remove_dir_all(root).expect("remove root");
}

#[test]
fn rename_property_anchors_module_receiver_bracket_inside_function_body() {
    let source = "interface I { value: string } const a: I = { value: \"x\" }; function g() { a[\"value\"]; }";
    let (root, mut state) = state(source);
    let rename = state
        .rename("a.ts", cursor(source, "a[\"value\"]", 3), "result")
        .expect("module receiver bracket rename");
    assert_eq!(rename.edit.edits.len(), 3);
    fs::remove_dir_all(root).expect("remove root");
}

#[test]
fn rename_property_tracks_named_contextual_parameter_and_alias_owners() {
    let source = "interface I { value: string } const a: I = { value: \"x\" }; const b = a; function f(o: I) { o[\"value\"]; } b.value;";
    let (root, mut state) = state(source);
    let rename = state
        .rename("a.ts", cursor(source, "b.value", 2), "result")
        .expect("named contextual property rename");
    assert_eq!(rename.edit.edits.len(), 4);
    fs::remove_dir_all(root).expect("remove root");
}

#[test]
fn rename_property_fails_closed_for_dynamic_and_escaped_keys() {
    let dynamic = "declare const k: string; const a = { value: 1 }; a[k];";
    let (dynamic_root, mut dynamic_state) = state(dynamic);
    let rename = dynamic_state
        .rename("a.ts", cursor(dynamic, "value", 0), "result")
        .expect("declared static key remains renameable");
    assert_eq!(rename.edit.edits.len(), 1);
    fs::remove_dir_all(dynamic_root).expect("remove dynamic root");

    let escaped = r"const a = { 'va\u006cue': 1 };";
    let (escaped_root, mut escaped_state) = state(escaped);
    assert!(matches!(
        escaped_state.rename("a.ts", cursor(escaped, r"va\u006cue", 1), "result"),
        Err(ServiceError::RenameUnavailable)
    ));
    fs::remove_dir_all(escaped_root).expect("remove escaped root");
}

#[test]
fn rename_property_rejects_owner_collision_but_not_foreign_owner_name() {
    let collision = "const a = { value: 1, result: 2 }; a.value;";
    let (collision_root, mut collision_state) = state(collision);
    assert!(matches!(
        collision_state.rename("a.ts", cursor(collision, "a.value", 2), "result"),
        Err(ServiceError::InvalidRename(_))
    ));
    fs::remove_dir_all(collision_root).expect("remove collision root");

    let separate = "const a = { value: 1 }; const b = { result: 2 }; a.value;";
    let (separate_root, mut separate_state) = state(separate);
    assert!(
        separate_state
            .rename("a.ts", cursor(separate, "a.value", 2), "result")
            .is_ok()
    );
    fs::remove_dir_all(separate_root).expect("remove separate root");
}

#[test]
fn rename_filters_composite_symbol_ranges_and_refuses_incomplete_properties() {
    let class = "class C { n = 1; m() { return this.n; } } const c = new C(); c.n;";
    let (class_root, mut class_state) = state(class);
    let rename = class_state
        .rename("a.ts", cursor(class, "n = 1", 0), "result")
        .expect("class property rename");
    assert!(rename.edit.edits.len() >= 3);
    assert!(
        rename
            .edit
            .edits
            .iter()
            .all(|edit| edited_text(class, edit) == "n")
    );
    fs::remove_dir_all(class_root).expect("remove class root");

    let spread = "const a = { value: 1 }; const c = { ...a }; c.value;";
    let (spread_root, mut spread_state) = state(spread);
    assert!(matches!(
        spread_state.rename("a.ts", cursor(spread, "c.value", 2), "result"),
        Err(ServiceError::RenameUnavailable)
    ));
    fs::remove_dir_all(spread_root).expect("remove spread root");
}

#[test]
fn property_navigation_resolves_definition_and_exact_reference_ranges() {
    let source = "const a = { value: \"x\" };\na.value;\n";
    let (root, mut state) = state(source);
    let declaration = source.find("value: \"x\"").expect("declaration key");
    let use_position = cursor(source, "a.value", 2);
    let from_use = state
        .definition("a.ts", use_position)
        .expect("property definition from use")
        .expect("declaration location");
    assert_eq!(from_use.range.start(), Utf16Pos::new(declaration));
    assert_eq!(
        from_use.range.end(),
        Utf16Pos::new(declaration + "value".len())
    );
    assert!(from_use.is_declaration);
    let from_declaration = state
        .definition("a.ts", cursor(source, "value: \"x\"", 0))
        .expect("property definition from declaration")
        .expect("declaration location");
    assert_eq!(from_declaration.range, from_use.range);
    let references = state
        .references("a.ts", use_position)
        .expect("property references");
    assert_eq!(
        references
            .iter()
            .map(|location| (
                location.range.start(),
                location.range.end(),
                location.is_declaration
            ))
            .collect::<Vec<_>>(),
        [
            (
                Utf16Pos::new(declaration),
                Utf16Pos::new(declaration + "value".len()),
                true
            ),
            (
                Utf16Pos::new(use_position.get()),
                Utf16Pos::new(use_position.get() + "value".len()),
                false
            ),
        ]
    );
    assert!(matches!(
        state.references("a.ts", Utf16Pos::new(10_000)),
        Err(ServiceError::InvalidPosition { .. })
    ));
    fs::remove_dir_all(root).expect("remove root");
}

#[test]
fn property_navigation_keeps_same_spelled_properties_distinct() {
    let source = "const a = { value: 1 };\nconst b = { value: 2 };\na.value;\nb.value;\n";
    let (root, mut state) = state(source);
    let a_declaration = source.find("value: 1").expect("a declaration key");
    let b_declaration = source.find("value: 2").expect("b declaration key");
    let a_access = source.find("a.value").expect("a access");
    let definition = state
        .definition("a.ts", cursor(source, "b.value", 2))
        .expect("property definition")
        .expect("declaration location");
    assert_eq!(definition.range.start(), Utf16Pos::new(b_declaration));
    assert_eq!(
        definition.range.end(),
        Utf16Pos::new(b_declaration + "value".len())
    );
    let references = state
        .references("a.ts", cursor(source, "a.value", 2))
        .expect("property references");
    assert_eq!(
        references
            .iter()
            .map(|location| (
                location.range.start(),
                location.range.end(),
                location.is_declaration
            ))
            .collect::<Vec<_>>(),
        [
            (
                Utf16Pos::new(a_declaration),
                Utf16Pos::new(a_declaration + "value".len()),
                true
            ),
            (
                Utf16Pos::new(a_access + 2),
                Utf16Pos::new(a_access + "a.value".len()),
                false
            ),
        ]
    );
    fs::remove_dir_all(root).expect("remove root");
}

#[test]
fn property_navigation_covers_string_key_bracket_access() {
    let source = "const a = { \"value\": \"x\" };\na[\"value\"];\n";
    let (root, mut state) = state(source);
    let declaration = source.find("\"value\"").expect("string key") + 1;
    let access = source.find("a[\"value\"]").expect("bracket access");
    let definition = state
        .definition("a.ts", cursor(source, "a[\"value\"]", 4))
        .expect("bracket property definition")
        .expect("declaration location");
    assert_eq!(definition.range.start(), Utf16Pos::new(declaration));
    assert_eq!(
        definition.range.end(),
        Utf16Pos::new(declaration + "value".len())
    );
    assert!(definition.is_declaration);
    let references = state
        .references("a.ts", cursor(source, "a[\"value\"]", 4))
        .expect("bracket property references");
    assert_eq!(
        references
            .iter()
            .map(|location| (
                location.range.start(),
                location.range.end(),
                location.is_declaration
            ))
            .collect::<Vec<_>>(),
        [
            (
                Utf16Pos::new(declaration),
                Utf16Pos::new(declaration + "value".len()),
                true
            ),
            (
                Utf16Pos::new(access + 3),
                Utf16Pos::new(access + 3 + "value".len()),
                false
            ),
        ]
    );
    fs::remove_dir_all(root).expect("remove root");
}

#[test]
fn property_navigation_exposes_declaration_filter_flag() {
    let source = "const a = { value: \"x\" };\na.value;\na?.value;\n";
    let (root, mut state) = state(source);
    let references = state
        .references("a.ts", cursor(source, "a.value", 2))
        .expect("property references");
    let uses = references
        .iter()
        .filter(|location| !location.is_declaration)
        .map(|location| location.range.start())
        .collect::<Vec<_>>();
    assert_eq!(
        uses,
        [
            Utf16Pos::new(source.find("a.value").expect("dot access") + 2),
            Utf16Pos::new(source.find("a?.value").expect("optional access") + 3),
        ]
    );
    let declarations = references
        .iter()
        .filter(|location| location.is_declaration)
        .map(|location| location.range.start())
        .collect::<Vec<_>>();
    assert_eq!(
        declarations,
        [Utf16Pos::new(
            source.find("value: \"x\"").expect("declaration key")
        )]
    );
    fs::remove_dir_all(root).expect("remove root");
}

#[test]
fn completions_after_dot_offer_receiver_members_not_globals() {
    // Mirrors the fourslash `publicCompletions.ts` oracle:
    // `const value = { field: 1 }; value./*1*/` with
    // `verify.completions({ marker: "1", includes: "field" })`.
    // Today the slot returns the in-scope globals; the member path
    // returns the receiver's own members instead.
    let (root, mut state) = state("const value = { field: 1 };\nvalue.");
    let completions = state
        .completions("a.ts", Utf16Pos::new(34))
        .expect("completions");
    assert_eq!(
        completions
            .iter()
            .map(|item| (item.name.as_str(), item.kind))
            .collect::<Vec<_>>(),
        [("field", SymbolKind::Variable(VariableKind::Let))]
    );
    // The receiver name before its dot is not a member slot: it keeps
    // the global symbol list.
    let globals = state
        .completions("a.ts", Utf16Pos::new(30))
        .expect("receiver completions");
    assert_eq!(
        globals
            .iter()
            .map(|item| item.name.as_str())
            .collect::<Vec<_>>(),
        ["value"]
    );
    fs::remove_dir_all(root).expect("remove root");
}

#[test]
fn completions_after_dot_include_later_namespace_keys_of_retained_records() {
    let source = r#"class C { static initial = 1; }
declare const row: Record<keyof typeof C, number>;
namespace C { export const extra = 1; }
const selected = row.extra;
row."#;
    let (root, mut state) = state(source);
    let positions = SourceText::new(source).expect("source");
    let completions = state
        .completions(
            "a.ts",
            positions.byte_to_utf16(source.len()).expect("end position"),
        )
        .expect("completions");
    assert_eq!(
        completions
            .iter()
            .map(|item| (item.name.as_str(), item.kind))
            .collect::<Vec<_>>(),
        [
            ("extra", SymbolKind::Variable(VariableKind::Let)),
            ("initial", SymbolKind::Variable(VariableKind::Let)),
            ("prototype", SymbolKind::Variable(VariableKind::Let)),
        ]
    );
    let position = positions
        .byte_to_utf16(source.find("selected").expect("selected binding"))
        .expect("binding position");
    let selected = state
        .quick_info("a.ts", position)
        .expect("quick info")
        .expect("selected binding info");
    assert_eq!(selected.type_display, "number");
    fs::remove_dir_all(root).expect("remove root");
}

#[test]
fn completions_after_dot_filter_by_typed_prefix_and_report_method_kind() {
    let source = "interface I { one: number; two(): void; }\ndeclare const x: I;\nx.t";
    let (root, mut state) = state(source);
    let completions = state
        .completions("a.ts", Utf16Pos::new(65))
        .expect("completions");
    assert_eq!(
        completions
            .iter()
            .map(|item| (item.name.as_str(), item.kind))
            .collect::<Vec<_>>(),
        [("two", SymbolKind::Function)]
    );
    assert_eq!(completions[0].replacement.start(), Utf16Pos::new(64));
    assert_eq!(completions[0].replacement.end(), Utf16Pos::new(65));
    fs::remove_dir_all(root).expect("remove root");
}

#[test]
fn completions_after_dot_keep_only_members_shared_by_every_union_part() {
    // Mirrors `completionEntryForUnionMethod.ts`: a union receiver
    // offers the members every part shares (`isMemberCompletion`).
    let source = "declare const u: { a: number } | { a: number; b: string };\nu.";
    let (root, mut state) = state(source);
    let completions = state
        .completions("a.ts", Utf16Pos::new(61))
        .expect("completions");
    assert_eq!(
        completions
            .iter()
            .map(|item| item.name.as_str())
            .collect::<Vec<_>>(),
        ["a"]
    );
    fs::remove_dir_all(root).expect("remove root");
}

#[test]
fn completions_after_dot_hide_private_class_members() {
    let source = "class C { pub = 1; private priv = 2; }\nconst c = new C();\nc.";
    let (root, mut state) = state(source);
    let completions = state
        .completions("a.ts", Utf16Pos::new(60))
        .expect("completions");
    assert_eq!(
        completions
            .iter()
            .map(|item| item.name.as_str())
            .collect::<Vec<_>>(),
        ["pub"]
    );
    fs::remove_dir_all(root).expect("remove root");
}

#[test]
fn rename_rejects_bidirectional_lexical_capture_and_expands_shorthand() {
    // #287 direction 1: renaming outer `x` to `y` is captured by inner `const y`
    let (root1, mut state1) = state("const x = 1;\nfunction f() { const y = 2; return x + y; }\n");
    let err1 = state1
        .rename("a.ts", Utf16Pos::new(6), "y")
        .expect_err("inner declaration must reject outer rename");
    assert!(matches!(err1, ServiceError::InvalidRename(_)), "{err1:?}");
    fs::remove_dir_all(root1).expect("remove root1");

    // #287 direction 2: renaming inner `x` to `y` captures reference to outer `const y`
    let (root2, mut state2) = state("const y = 1;\nfunction f() { const x = 2; return x + y; }\n");
    let inner_x = Utf16Pos::new(34);
    let err2 = state2
        .rename("a.ts", inner_x, "y")
        .expect_err("renaming inner binding must not capture outer reference");
    assert!(matches!(err2, ServiceError::InvalidRename(_)), "{err2:?}");
    fs::remove_dir_all(root2).expect("remove root2");

    // #288: renaming value `value` referenced in `{ value }` expands shorthand key
    let (root3, mut state3) = state("const value = 1;\nconst box_ = { value };\n");
    let renamed = state3
        .rename("a.ts", Utf16Pos::new(6), "result")
        .expect("shorthand rename succeeds");
    assert_eq!(renamed.edit.edits.len(), 2);
    assert_eq!(renamed.edit.edits[0].replacement, "result");
    assert_eq!(renamed.edit.edits[1].replacement, "value: result");
    fs::remove_dir_all(root3).expect("remove root3");
}

#[test]
fn empty_object_member_completion_does_not_fall_back_to_globals_and_rejects_surrogate_split() {
    // #292: modeled empty object `{}` returns empty member completions, not global symbols
    let (root, mut empty_state) = state("const globalVal = 1;\nconst empty: {} = {};\nempty.");
    let end_pos = Utf16Pos::new("const globalVal = 1;\nconst empty: {} = {};\nempty.".len());
    let items = empty_state
        .completions("a.ts", end_pos)
        .expect("member completions");
    assert!(
        items.is_empty(),
        "expected empty member completions, got {items:?}"
    );
    fs::remove_dir_all(root).expect("remove root");

    // #291: UTF-16 offset splitting a surrogate pair returns InvalidPosition
    let (root_u16, mut state_u16) = state("const s = \"😀\";\n");
    // `"😀"` starts at UTF-16 offset 10 ('"'), high surrogate at 11, interior split at 12
    let split_err = state_u16
        .quick_info("a.ts", Utf16Pos::new(12))
        .expect_err("surrogate interior must fail validation");
    assert!(
        matches!(split_err, ServiceError::InvalidPosition { offset: 12, .. }),
        "{split_err:?}"
    );
    fs::remove_dir_all(root_u16).expect("remove root_u16");
}
