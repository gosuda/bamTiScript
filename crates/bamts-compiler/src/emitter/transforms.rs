//! Target-directed downlevel transforms over the existing emit AST.
//!
//! Feature detection walks the immutable [`SourceFile`]. When the requested
//! [`ScriptTarget`] does not natively include a feature, the tree is rewritten
//! in place — synthetic identifiers are interned into an extended [`SourceText`]
//! so the core printer can resolve them. Helper demand is recorded by the
//! rewrite itself and emitted through that same printer.
//!
//! # Guarantees
//! * **Deterministic.** Temps are allocated with a monotonic counter and helper
//!   names are interned in a fixed catalog order.
//! * **Byte-stable.** Identical input and derived [`TransformOptions`] produce
//!   identical JavaScript and diagnostic vectors.
//! * **Negative paths.** Private fields, `using`, `for await`, classes below
//!   ES2015, and generators below ES2015 produce typed diagnostics instead of
//!   silently emitting later syntax.

use smallvec::SmallVec;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::sync::Arc;

use crate::checker::{SemanticModel, SymbolId, SymbolKind};
use crate::diagnostic::{Diagnostic, DiagnosticCode};
use crate::jsx_desugar::{
    JsxEmitOptions, JsxRuntimeBinding, JsxRuntimeImportStyle, JsxSourceDesugarPlan,
    desugar_source_jsx,
};
use crate::source::{
    JsxEmit, NodeIdSource, ScriptKind, SourceId, SourcePositionError, SourceText, TextRange,
    Utf16Pos,
};
use crate::syntax::*;

use super::helpers::{self, HelperKind, HelperOptions};
use super::{
    EmitFileNames, EmitOutput, EmittedFile, ModuleKind, ModuleWrapper, Newline, PrintOptions,
    PrintSource, Surface, authored_identifiers, print_json_value, print_with_jsx_plan,
};

mod amd_module;
mod decorator_metadata;
mod es5_async;
mod es5_class;
mod legacy_decorators;
mod namespaces;
mod object_rest;
mod private_names;
mod system_module;
mod using_declarations;

use amd_module::{AmdDependency, AmdPlan};
use es5_class::{MemberScope, SuperContext};
use namespaces::{
    ContainerBinding, ExportSink, NamespaceFrame, alias_target_bears_value, is_qualified_alias,
};
use system_module::SystemPlan;

/// Stable diagnostic identifiers produced by target transforms.
pub mod codes {
    use crate::diagnostic::DiagnosticCode;

    /// `class` syntax below ES2015 cannot be downleveled by this layer.
    pub const CLASS_REQUIRES_ES2015: DiagnosticCode = DiagnosticCode::new("TS-EMIT-1101");
    /// Generator syntax below ES2015 cannot be downleveled by this layer.
    pub const GENERATOR_REQUIRES_ES2015: DiagnosticCode = DiagnosticCode::new("TS-EMIT-1102");
    /// Private fields below ES2022 require helpers this layer does not apply.
    pub const PRIVATE_FIELD_REQUIRES_ES2022: DiagnosticCode = DiagnosticCode::new("TS-EMIT-1103");
    /// `for await` below ES2018 is not downleveled.
    pub const ASYNC_ITERATION_REQUIRES_ES2018: DiagnosticCode = DiagnosticCode::new("TS-EMIT-1105");
    /// A static field on an unnamed class expression cannot be lowered.
    pub const STATIC_FIELD_REQUIRES_CLASS_NAME: DiagnosticCode =
        DiagnosticCode::new("TS-EMIT-1106");
    /// Destructuring assignment (not a declaration) below ES2015 is not lowered.
    pub const DESTRUCTURING_ASSIGNMENT_REQUIRES_ES2015: DiagnosticCode =
        DiagnosticCode::new("TS-EMIT-1107");
    /// Target rewriting exceeded the compiler's bounded per-file text budget.
    pub const SOURCE_TOO_LARGE: DiagnosticCode = DiagnosticCode::new("TS-EMIT-1108");
    /// Auto-accessors below ES2022 require a dedicated transform.
    pub const AUTO_ACCESSOR_REQUIRES_ES2022: DiagnosticCode = DiagnosticCode::new("TS-EMIT-1109");
}

/// ECMAScript language target. Later variants include every earlier feature.
#[derive(Clone, Copy, Debug, Default, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum ScriptTarget {
    Es3,
    Es5,
    Es2015,
    Es2016,
    Es2017,
    Es2018,
    Es2019,
    Es2020,
    Es2021,
    Es2022,
    Es2023,
    Es2024,
    Es2025,
    #[default]
    EsNext,
}

/// A language feature with a first-supporting [`ScriptTarget`].
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum LanguageFeature {
    ArrowFunctions,
    Classes,
    Generators,
    Destructuring,
    AsyncFunctions,
    Exponentiation,
    ObjectRestSpread,
    AsyncIteration,
    OptionalChaining,
    NullishCoalescing,
    LogicalAssignment,
    ClassFields,
    Using,
    ForOf,
    ObjectLiteralMembers,
}

impl LanguageFeature {
    /// Returns the earliest target that natively includes this feature.
    #[must_use]
    pub const fn since(self) -> ScriptTarget {
        match self {
            Self::ArrowFunctions | Self::Classes | Self::Generators | Self::Destructuring => {
                ScriptTarget::Es2015
            }
            Self::AsyncFunctions => ScriptTarget::Es2017,
            Self::Exponentiation => ScriptTarget::Es2016,
            Self::ObjectRestSpread | Self::AsyncIteration => ScriptTarget::Es2018,
            Self::OptionalChaining | Self::NullishCoalescing => ScriptTarget::Es2020,
            Self::LogicalAssignment => ScriptTarget::Es2021,
            Self::ClassFields => ScriptTarget::Es2022,
            Self::Using => ScriptTarget::EsNext,
            Self::ForOf | Self::ObjectLiteralMembers => ScriptTarget::Es2015,
        }
    }
}

impl ScriptTarget {
    /// Returns whether this target natively includes `feature`.
    #[must_use]
    pub const fn supports(self, feature: LanguageFeature) -> bool {
        (self as u8) >= (feature.since() as u8)
    }
}

/// Stage-internal transform view derived from the canonical emit options.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TransformOptions {
    /// Language target that drives downlevel decisions.
    pub target: ScriptTarget,
    /// Keeps every import as written instead of eliding by use.
    pub verbatim_module_syntax: bool,
    /// `(specifier, name)` pairs the program knows have no runtime form.
    pub erased_imports: std::sync::Arc<BTreeSet<(String, String)>>,
    /// Something outside the source reads imports, so none can be proven unused.
    pub keeps_imports: bool,
    /// Lower legacy decorators to `__decorate` calls.
    pub experimental_decorators: bool,
    /// Add `design:*` metadata to lowered decorators.
    pub emit_decorator_metadata: bool,
    /// `strictNullChecks` decides whether unions keep `null` and `undefined`.
    pub strict_null_checks: bool,
    /// Node module modes keep dynamic `import()` as written.
    pub node_module_mode: bool,
    /// Whether the emitted file begins with a `"use strict"` prologue.
    pub always_strict: bool,
    /// When true, class fields that survive downlevel use `define` semantics.
    /// Defaults to true for targets that natively include class fields.
    pub use_define_for_class_fields: bool,
    /// Helper import policy applied after rewrite.
    pub helpers: HelperOptions,
    /// Module kind used to decide strict prologue and JSX import style.
    pub module_kind: Option<ModuleKind>,
    /// The `define("name", ...)` name an `outFile` bundle gives this AMD or
    /// UMD module; single-file emit leaves it unset.
    pub bundle_module_name: Option<Arc<str>>,
    /// Default and namespace imports under CommonJS go through the interop
    /// helpers.
    pub es_module_interop: bool,
    /// Printer newline.
    pub newline: Newline,
    /// Printer indent width.
    pub indent_width: u8,
    /// JSX mode and factories used to build one source-level desugar plan.
    pub jsx: Option<JsxEmit>,
    pub jsx_factory: Option<Arc<str>>,
    pub jsx_fragment_factory: Option<Arc<str>>,
    pub jsx_import_source: Option<Arc<str>>,
    pub(crate) jsx_import_style: JsxRuntimeImportStyle,
    /// Whether to produce an external JavaScript source map.
    pub source_map: bool,
    /// Whether to produce and inline a JavaScript source map.
    pub inline_source_map: bool,
    /// Whether JavaScript source maps include the original source text.
    pub inline_sources: bool,
    /// Leave authored comments out of the output.
    pub remove_comments: bool,
}

/// Features found in a file, helpers they require, and diagnostics they produce.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TransformPlan {
    /// Features present in the source, in catalog order.
    pub features: Vec<LanguageFeature>,
    /// Features that the target does not natively include.
    pub required: Vec<LanguageFeature>,
    /// Helpers the rewrite will call, in catalog order.
    pub helpers: Vec<HelperKind>,
    /// Diagnostics produced by analysis, in canonical order.
    pub diagnostics: Vec<Diagnostic>,
}

/// Analyzes `file` without rewriting it.
#[must_use]
pub fn analyze(file: &SourceFile, options: &TransformOptions) -> TransformPlan {
    let mut features = BTreeSet::new();
    let mut diagnostics = Vec::new();
    scan_statements(
        file,
        file.statements(),
        options,
        &mut features,
        &mut diagnostics,
        false,
    );
    let required: Vec<LanguageFeature> = features
        .iter()
        .copied()
        .filter(|feature| !options.target.supports(*feature))
        .collect();
    let mut helpers = BTreeSet::new();
    if required.contains(&LanguageFeature::AsyncFunctions) {
        helpers.insert(HelperKind::Awaiter);
    }
    // __generator only when the target lacks native generators: at es2015+
    // the awaiter body is a native function* and tsc emits no __generator.
    if required.contains(&LanguageFeature::Generators) {
        helpers.insert(HelperKind::Generator);
    }
    if required.contains(&LanguageFeature::ObjectRestSpread)
        || required.contains(&LanguageFeature::Destructuring)
    {
        helpers.insert(HelperKind::Rest);
    }
    diagnostics.sort();
    TransformPlan {
        features: features.into_iter().collect(),
        required,
        helpers: helpers.into_iter().collect(),
        diagnostics,
    }
}

fn emit_json_file(
    file: &SourceFile,
    model: &SemanticModel,
    options: &TransformOptions,
    names: &EmitFileNames,
) -> EmitOutput {
    let print_options = PrintOptions {
        newline: options.newline,
        indent_width: options.indent_width,
        target: options.target,
        source_map: options.source_map,
        inline_source_map: options.inline_source_map,
        inline_sources: options.inline_sources,
        remove_comments: options.remove_comments,
        module_marker: false,
        verbatim_module_syntax: options.verbatim_module_syntax,
    };
    let statements = file.statements();
    if statements.is_empty() {
        return EmitOutput {
            javascript: Some(EmittedFile {
                code: String::new(),
                source_map: None,
            }),
            ..EmitOutput::default()
        };
    }
    let print_original = |expression: &Expr| {
        print_json_value(
            PrintSource {
                file,
                original_content: file.source_text().as_str(),
                synthesized: None,
                synthesized_floor: u32::MAX,
                inline_lines: None,
                prelude_tail: None,
                expanded_sequences: None,
                class_iifes: None,
                alternate_layout: None,
                module_wrapper: None,
            },
            model,
            print_options,
            names,
            expression,
        )
    };
    if let [statement] = statements {
        match statement.data() {
            Statement::Expression(expression) => {
                return print_original(&expression.expression);
            }
            Statement::Block(block) if block.data().statements.is_empty() => {
                let mut ids = NodeIdSource::after(file.id());
                let empty = Node::new(
                    ids.fresh(),
                    file.range(),
                    Expression::Object(ObjectLiteral {
                        members: Vec::new(),
                    }),
                );
                return print_original(&empty);
            }
            Statement::Block(_) => {
                return emit_json_object(file, model, &print_options, names);
            }
            _ => {}
        }
    }
    let identifiers: Option<Vec<&IdentifierNode>> = statements
        .iter()
        .map(|statement| match statement.data() {
            Statement::Expression(expression) => match expression.expression.data() {
                Expression::Identifier(identifier) => Some(identifier),
                _ => None,
            },
            _ => None,
        })
        .collect();
    let Some(identifiers) = identifiers else {
        return EmitOutput::default();
    };
    let mut ids = NodeIdSource::after(file.id());
    let mut members = Vec::with_capacity(identifiers.len());
    for identifier in identifiers {
        let value = Node::new(
            ids.fresh(),
            identifier.range(),
            Expression::Identifier(identifier.clone()),
        );
        members.push(Node::new(
            ids.fresh(),
            identifier.range(),
            ObjectMember::Property(ObjectProperty {
                name: PropertyName::Identifier(identifier.clone()),
                value: Box::new(value),
                modifier: PropertyModifier::None,
                shorthand: true,
            }),
        ));
    }
    let object = Node::new(
        ids.fresh(),
        file.range(),
        Expression::Object(ObjectLiteral { members }),
    );
    print_original(&object)
}

fn emit_json_object(
    file: &SourceFile,
    model: &SemanticModel,
    options: &PrintOptions,
    names: &EmitFileNames,
) -> EmitOutput {
    let wrapped = format!("({})", file.source_text().as_str());
    let text = match SourceText::new(wrapped.as_str()) {
        Ok(text) => Arc::new(text),
        Err(_) => {
            return EmitOutput {
                diagnostics: vec![Diagnostic::error(
                    codes::SOURCE_TOO_LARGE,
                    file.source_id(),
                    file.range(),
                    "transformed source text exceeds the per-file budget",
                )],
                ..EmitOutput::default()
            };
        }
    };
    let reparsed = crate::parser::parse(crate::scanner::scan(
        file.source_id(),
        ScriptKind::TypeScript,
        text,
    ))
    .into_product();
    if let [statement] = reparsed.statements()
        && let Statement::Expression(expression) = statement.data()
        && let Expression::Parenthesized(inner) = expression.expression.data()
    {
        return print_json_value(
            PrintSource {
                file: &reparsed,
                original_content: reparsed.source_text().as_str(),
                synthesized: None,
                synthesized_floor: u32::MAX,
                inline_lines: None,
                prelude_tail: None,
                expanded_sequences: None,
                class_iifes: None,
                alternate_layout: None,
                module_wrapper: None,
            },
            model,
            *options,
            names,
            inner,
        );
    }
    EmitOutput::default()
}

/// Rewrites `file` for `options.target` and prints it through the core printer.
#[must_use]
pub fn emit_transformed(
    file: &SourceFile,
    model: &SemanticModel,
    options: &TransformOptions,
    names: &EmitFileNames,
) -> EmitOutput {
    if file.script_kind() == ScriptKind::Json {
        return emit_json_file(file, model, options, names);
    }
    let plan = analyze(file, options);
    let mut ids = NodeIdSource::after(file.id());
    let jsx_plan = executable_jsx_plan(file, options, names, &mut ids);
    let mut jsx_diagnostics = Vec::new();
    if let Err(diagnostic) = &jsx_plan {
        jsx_diagnostics.push((**diagnostic).clone());
    }
    let mut jsx_plan = jsx_plan.ok().flatten();
    let runtime_prelude = jsx_plan
        .as_mut()
        .map(|plan| bind_and_render_jsx_runtime(file, plan))
        .unwrap_or_default();

    let mut rewriter = Rewriter::new(file, options, Some(model), &mut ids);
    if jsx_plan
        .as_ref()
        .is_some_and(|plan| plan.demand.needs_assign)
    {
        rewriter.use_helper(HelperKind::Assign);
    }
    let statements = rewriter.rewrite_root_statements(file.statements(), file.range());
    let used_helpers = rewriter.used_helpers.clone();
    let (source, eof, range) = match rewriter.finish_source() {
        Ok(parts) => parts,
        Err(_error) => {
            let mut diagnostics = plan.diagnostics;
            diagnostics.extend(jsx_diagnostics);
            diagnostics.extend(rewriter.diagnostics);
            diagnostics.push(Diagnostic::error(
                codes::SOURCE_TOO_LARGE,
                file.source_id(),
                file.range(),
                "transformed source text exceeds the per-file budget",
            ));
            diagnostics.sort();
            diagnostics.dedup();
            return EmitOutput {
                diagnostics,
                ..EmitOutput::default()
            };
        }
    };
    let rewritten = SourceFile::new(
        file.id(),
        file.source_id(),
        file.script_kind(),
        range,
        source,
        file.tokens().to_vec(),
        statements,
        eof,
        file.diagnostics().to_vec(),
    );
    // Under `moduleDetection: auto` a file whose JSX draws the automatic
    // runtime import is a module (commentsOnJSXExpressionsArePreserved),
    // so the synthesized import counts like a source-level one.
    let is_module = !runtime_prelude.is_empty() || crate::checker::source_is_module(file);
    let helper_emit =
        helpers::emit_helpers_for_source(&used_helpers, &options.helpers, &rewritten, is_module);
    let cjs_marker = rewriter.cjs_marker_prelude(!runtime_prelude.is_empty());
    let strict = strict_prelude(file, options, is_module);
    let system_hoisted = std::mem::take(&mut rewriter.system_hoisted);
    let wrapper = if is_module {
        rewriter.module_wrapper(file, options, strict.clone(), &system_hoisted)
    } else {
        None
    };
    let head = if wrapper.is_some() {
        helper_emit.prelude.clone()
    } else {
        join_preludes(&strict, &helper_emit.prelude)
    };
    let tslib_binding = if helper_emit.tslib_binding {
        let declare = if options.target < ScriptTarget::Es2015 {
            "var"
        } else {
            "const"
        };
        let alias = rewriter.tslib_binding.as_deref().unwrap_or("tslib_1");
        format!(
            "{declare} {alias} = require({});\n",
            quote_string(&options.helpers.module_specifier)
        )
    } else {
        String::new()
    };
    let node_require_prelude = rewriter.node_require_prelude();
    let (head, tail) = if rewriter.cjs.is_some() {
        let tail = join_preludes(
            &join_preludes(&cjs_marker, &tslib_binding),
            &runtime_prelude,
        );
        (head, tail)
    } else {
        (
            join_preludes(&head, &runtime_prelude),
            join_preludes(
                &join_preludes(&cjs_marker, &tslib_binding),
                &node_require_prelude,
            ),
        )
    };
    let mut output = print_with_jsx_plan(
        PrintSource {
            file: &rewritten,
            original_content: file.source_text().as_str(),
            synthesized: Some(&rewriter.synthesized_ids),
            synthesized_floor: rewriter.synthesized_floor,
            inline_lines: Some(&rewriter.inline_lines),
            prelude_tail: Some(&tail),
            expanded_sequences: Some(&rewriter.expanded_sequences),
            class_iifes: Some(&rewriter.class_iifes),
            alternate_layout: Some(&rewriter.alternate_layout),
            module_wrapper: wrapper.as_ref(),
        },
        model,
        PrintOptions {
            newline: options.newline,
            indent_width: options.indent_width,
            target: options.target,
            source_map: options.source_map,
            inline_source_map: options.inline_source_map,
            inline_sources: options.inline_sources,
            remove_comments: options.remove_comments,
            verbatim_module_syntax: options.verbatim_module_syntax,
            module_marker: runtime_prelude.is_empty()
                && node_require_prelude.is_empty()
                && is_module
                && matches!(
                    effective_module_kind(options),
                    ModuleKind::Es2015 | ModuleKind::EsNext
                ),
        },
        names,
        Surface::JavaScript,
        Some(head),
        jsx_plan.as_ref(),
    );
    output.diagnostics.extend(plan.diagnostics);
    output.diagnostics.extend(jsx_diagnostics);
    output.diagnostics.extend(rewriter.diagnostics);
    output.diagnostics.extend(helper_emit.diagnostics);
    output.diagnostics.sort();
    output.diagnostics.dedup();
    output
}

fn executable_jsx_plan(
    file: &SourceFile,
    options: &TransformOptions,
    names: &EmitFileNames,
    ids: &mut NodeIdSource,
) -> Result<Option<JsxSourceDesugarPlan>, Box<Diagnostic>> {
    let Some(emit @ (JsxEmit::React | JsxEmit::ReactJsx | JsxEmit::ReactJsxDev)) = options.jsx
    else {
        return Ok(None);
    };
    let emit_options = JsxEmitOptions {
        emit,
        factory: options.jsx_factory.clone(),
        fragment_factory: options.jsx_fragment_factory.clone(),
        import_source: options.jsx_import_source.clone(),
        import_style: options.jsx_import_style,
        file_name: Some(Arc::clone(&names.source_name)),
    };
    desugar_source_jsx(file, file.source_text(), &emit_options, ids)
        .map(Some)
        .map_err(|_| {
            Box::new(Diagnostic::error(
                super::codes::JSX_DESUGAR_FAILED,
                file.source_id(),
                file.range(),
                "JSX source desugaring failed",
            ))
        })
}

fn bind_and_render_jsx_runtime(file: &SourceFile, plan: &mut JsxSourceDesugarPlan) -> String {
    let Some(module) = plan.demand.module_specifier.clone() else {
        return String::new();
    };
    let demanded = plan
        .demand
        .bindings
        .values()
        .copied()
        .collect::<BTreeSet<_>>();
    if demanded.is_empty() {
        return String::new();
    }
    let mut occupied = file
        .tokens()
        .iter()
        .filter(|token| token.kind() == TokenKind::Identifier)
        .filter_map(|token| {
            let start = file
                .source_text()
                .utf16_to_byte(token.range().start())
                .ok()?;
            let end = file.source_text().utf16_to_byte(token.range().end()).ok()?;
            file.source_text()
                .as_str()
                .get(start..end)
                .map(str::to_owned)
        })
        .collect::<BTreeSet<_>>();
    let mut locals = BTreeMap::new();
    for binding in demanded {
        let preferred = match binding {
            JsxRuntimeBinding::Jsx => "_jsx",
            JsxRuntimeBinding::Jsxs => "_jsxs",
            JsxRuntimeBinding::JsxDev => "_jsxDEV",
            JsxRuntimeBinding::Fragment => "_Fragment",
        };
        let local = collision_free_name(preferred, &mut occupied);
        locals.insert(binding, Arc::<str>::from(local));
    }
    plan.rebind_runtime_names(&locals);

    let module = quote_module_specifier(&module);
    match plan.demand.import_style {
        JsxRuntimeImportStyle::EsModule => {
            let bindings = locals
                .iter()
                .map(|(binding, local)| format!("{} as {}", binding.export_name(), local))
                .collect::<Vec<_>>()
                .join(", ");
            format!("import {{ {bindings} }} from {module};\n")
        }
        JsxRuntimeImportStyle::CommonJs => {
            let namespace = collision_free_name("_jsxRuntime", &mut occupied);
            let mut prelude = format!("var {namespace} = require({module});\n");
            for (binding, local) in locals {
                prelude.push_str(&format!(
                    "var {local} = {namespace}.{};\n",
                    binding.export_name()
                ));
            }
            prelude
        }
    }
}

fn collision_free_name(preferred: &str, occupied: &mut BTreeSet<String>) -> String {
    if occupied.insert(preferred.to_owned()) {
        return preferred.to_owned();
    }
    let mut suffix = 1_u32;
    loop {
        let candidate = format!("{preferred}_{suffix}");
        if occupied.insert(candidate.clone()) {
            return candidate;
        }
        suffix += 1;
    }
}

fn quote_module_specifier(module: &str) -> String {
    quote_string(module)
}

/// Whether imported helpers are called through `<tslib_alias>.<helper>`: a CommonJS
/// module under `importHelpers`.
fn binds_helpers_to_tslib(options: &TransformOptions, file: &SourceFile) -> bool {
    options.helpers.import_helpers
        && options.helpers.style == helpers::HelperStyle::CommonJs
        && options.module_kind == Some(ModuleKind::CommonJs)
        && crate::checker::source_is_module(file)
}

/// An unset `module` resolves the way upstream resolves it, from the target:
/// CommonJS below ES2015 and ES modules at or above it.
fn effective_module_kind(options: &TransformOptions) -> ModuleKind {
    options
        .module_kind
        .unwrap_or(if options.target < ScriptTarget::Es2015 {
            ModuleKind::CommonJs
        } else {
            ModuleKind::Es2015
        })
}

/// Builds the `"use strict";` prologue for one file.
///
/// Measured over 10781 single-file TypeScript 7.0.2 baselines carrying a real
/// `.js` section: a top-level external module takes the prologue exactly when
/// it is transpiled to CommonJS, and a script takes it exactly when
/// `alwaysStrict` is on. Agreement is 10694 of 10781.
///
/// Two edges that measurement settled against the obvious guess. An external
/// module emitted as ES modules takes no prologue even under `alwaysStrict`,
/// because the module format is already strict; emitting one there diverges on
/// 673 baselines. And AMD, UMD, and System take no head prologue either,
/// unlike CommonJS, which costs 238 baselines if they are lumped together.
/// No baseline sets `alwaysStrict` off on a CommonJS module, so that cell
/// follows the module rule rather than the option.
///
/// A source-level directive at the head suppresses the synthetic one.
#[must_use]
fn strict_prelude(file: &SourceFile, options: &TransformOptions, is_module: bool) -> String {
    let module_kind = effective_module_kind(options);
    let strict = if is_module {
        matches!(
            module_kind,
            ModuleKind::CommonJs | ModuleKind::Amd | ModuleKind::Umd
        )
    } else {
        options.always_strict
    };
    if !strict {
        return String::new();
    }
    let starts_with_strict = file.statements().first().is_some_and(|statement| {
        let Statement::Expression(statement) = statement.data() else {
            return false;
        };
        let Expression::Literal(Literal::String(literal)) = statement.expression.data() else {
            return false;
        };
        file.token_text(literal.data().token())
            .is_some_and(|text| text.trim_matches(['\'', '"']) == "use strict")
    });
    if starts_with_strict {
        String::new()
    } else {
        String::from("\"use strict\";\n")
    }
}

fn join_preludes(runtime: &str, helpers: &str) -> String {
    match (runtime.is_empty(), helpers.is_empty()) {
        (true, _) => helpers.to_owned(),
        (_, true) => runtime.to_owned(),
        (false, false) => format!("{runtime}{helpers}"),
    }
}

struct NameBank {
    text: String,
    utf16: usize,
    names: std::collections::BTreeMap<String, TextRange>,
}

impl NameBank {
    fn new(source: &SourceText) -> Self {
        Self {
            text: source.as_str().to_owned(),
            utf16: source.len_utf16().get(),
            names: std::collections::BTreeMap::new(),
        }
    }

    fn intern(&mut self, lexeme: &str) -> TextRange {
        if let Some(range) = self.names.get(lexeme) {
            return *range;
        }
        if !self.text.is_empty() && !self.text.ends_with('\n') {
            self.text.push('\n');
            self.utf16 += 1;
        }
        let start = self.utf16;
        self.text.push_str(lexeme);
        self.utf16 += lexeme.encode_utf16().count();
        let range = TextRange::new(Utf16Pos::new(start), Utf16Pos::new(self.utf16))
            .expect("interned range is ordered");
        self.text.push('\n');
        self.utf16 += 1;
        self.names.insert(lexeme.to_owned(), range);
        range
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum FieldMode {
    Native,
    Assign,
    Define,
}

impl FieldMode {
    const fn for_options(options: &TransformOptions) -> Self {
        if options.target.supports(LanguageFeature::ClassFields)
            && options.use_define_for_class_fields
        {
            Self::Native
        } else if options.use_define_for_class_fields {
            Self::Define
        } else {
            Self::Assign
        }
    }
}

#[derive(Clone)]
struct FieldInit {
    name: PropertyName,
    init: Expr,
    range: TextRange,
}

/// One statement the constructor runs for an instance member, in member
/// order: a public field, or a private field already lowered to its
/// `WeakMap` write.
enum InstanceInit {
    Field(FieldInit),
    Lowered(Stmt),
}

#[derive(Clone)]
enum StaticStep {
    Field(Box<FieldInit>),
    Block(BlockNode),
}

struct ClassLowering {
    class: ClassDeclaration,
    prelude: Vec<Stmt>,
    postlude: Vec<Stmt>,
    /// An arrow in a static initializer captured `this`, which is the class.
    static_this: bool,
}

#[derive(Clone, Copy, PartialEq)]
enum ExportWrapper {
    None,
    Named,
    Default,
}

struct Rewriter<'a> {
    options: &'a TransformOptions,
    model: Option<&'a SemanticModel>,
    source_id: SourceId,
    source: SourceText,
    source_text: String,
    bank: NameBank,
    ids: &'a mut NodeIdSource,
    synthesized_floor: u32,
    next_temp: u32,
    diagnostics: Vec<Diagnostic>,
    replace_await: bool,
    /// The helpers the output calls, in the order it first uses them.
    used_helpers: Vec<HelperKind>,
    key_prelude: Vec<Stmt>,
    expression_temp_scopes: Vec<Vec<IdentifierNode>>,
    /// Comma sequences that print one element per line, as tsc lays out the
    /// lowering of a class or a multi-line object literal.
    expanded_sequences: BTreeSet<NodeId>,
    /// One entry per enclosing function: what lowered arrows capture from it.
    capture_scopes: Vec<CaptureScope>,
    /// Parenthesized ES5 class IIFEs, which print a `/** @class */` marker.
    class_iifes: BTreeSet<NodeId>,
    /// Synthesized nodes that print in the layout their kind does not
    /// default to.
    alternate_layout: BTreeSet<NodeId>,
    /// The class member being rewritten, one entry per ES5 class member.
    super_contexts: Vec<SuperContext>,
    parameter_initializer_depths: Vec<usize>,
    /// Object-rest declarators collected while rewriting a function's
    /// parameters, prepended to its body as one `var` statement.
    pending_body_decls: Vec<Vec<VariableDeclaratorNode>>,
    cjs: Option<CjsPlan>,
    /// Exported function declarations a System factory prints above `return`,
    /// each followed by its export call.
    system_hoisted: Vec<Stmt>,
    tslib_helpers: bool,
    tslib_binding: Option<String>,
    /// Names `import type` binds, which an `export { name }` cannot publish.
    type_imports: BTreeSet<String>,
    /// Names the file reads as values, or `None` when imports stay as written.
    import_reads: Option<BTreeSet<String>>,
    /// Raw lines for marker statements, keyed by the marker's node.
    inline_lines: HashMap<NodeId, String>,
    /// The expression of the expression statement being rewritten, whose value
    /// nothing reads.
    statement_expression: Option<NodeId>,
    /// `module.exports = value;`, which closes the module.
    export_assignment: Option<Stmt>,
    synthesized_ids: BTreeSet<NodeId>,
    file: &'a SourceFile,
    /// Namespace bodies being lowered, innermost last.
    namespace_frames: Vec<NamespaceFrame>,
    /// Names each enclosing statement list has declared so far.
    declared_names: Vec<BTreeSet<String>>,
    /// The disposal environment of each enclosing statement list that
    /// declares a resource, innermost last.
    disposal_environments: Vec<IdentifierNode>,
    /// Identifiers a generated name must avoid, once one is needed.
    occupied_names: Option<BTreeSet<String>>,
    /// The `e_N` exception temps the machine catch segments hoisted.
    catch_temp_count: usize,
    /// Where each value name is declared, once a namespace needs to know.
    value_symbol_ranges: Option<std::collections::HashMap<String, Vec<TextRange>>>,
    /// Where each alias read as a value is declared, once one needs to know.
    read_aliases: Option<BTreeSet<Utf16Pos>>,
    /// The parameter holding each alias a namespace body publishes.
    published_aliases: BTreeMap<crate::checker::SymbolId, String>,
    /// The `createRequire` and require names a Node ES-format file's kept
    /// import assignments lower through, allocated on the first one.
    node_require_names: Option<(String, String)>,
    /// Private-name storage of each enclosing class being lowered.
    private_class_scopes: Vec<private_names::PrivateClassScope>,
}

/// What the arrows lowered below ES2015 capture from their enclosing
/// function: `this` and `arguments` become locals declared at its top.
#[derive(Default)]
struct CaptureScope {
    /// Lowered arrows being rewritten inside this function right now.
    arrow_depth: usize,
    /// Every `this` reads the capture, as in a derived ES5 constructor.
    this_always: bool,
    this: Option<IdentifierNode>,
    arguments: Option<IdentifierNode>,
    /// A `this` was rewritten in this function since the flag was last
    /// cleared; an async arrow reads it to learn whether its body uses the
    /// enclosing `this`.
    reads_this: bool,
}

/// Exported names one `exports.a = exports.b = void 0;` statement may chain.
const VOID_0_EXPORTS_PER_STATEMENT: usize = 50;

/// Per-file CommonJS lowering plan built before the rewrite walk.
#[derive(Default)]
struct CjsPlan {
    /// The file has module syntax, so it receives the `__esModule` marker.
    is_module: bool,
    /// Default and namespace imports and `export * as` go through the interop
    /// helpers (`esModuleInterop`).
    es_module_interop: bool,
    /// Exported names needing `exports.<name> = void 0;` in the prelude.
    void_0: Vec<String>,
    /// The CommonJS lines of the statement being planned.
    requires: Vec<String>,
    /// Each import or re-export's lines, printed where the statement stood:
    /// upstream keeps them in source order among the other statements.
    statement_lines: HashMap<NodeId, String>,
    /// Import binding replacement by resolved module-scope symbol.
    imports: BTreeMap<crate::checker::SymbolId, CjsImportRef>,
    /// Exported `var`/`let` bindings, which live only on `exports`.
    exported_variables: BTreeSet<crate::checker::SymbolId>,
    /// Helpers the prelude's re-exports call.
    helpers: BTreeSet<HelperKind>,
    /// Collision-free `tslib` require alias when `importHelpers` is active.
    tslib_binding: Option<String>,
    /// `(exported, local)` for functions. They hoist, so their assignments run
    /// before any require, which also keeps a star export off those names.
    hoisted_exports: Vec<(String, String)>,
    /// Exported names an import's own lines publish.
    import_exports: BTreeSet<String>,
    /// `(exported, local)` to publish right after a statement declares them.
    declared_exports: HashMap<NodeId, Vec<(String, String)>>,
    /// Exported names a declaration publishes.
    published_locals: BTreeSet<String>,
    /// Exported names of a local, which every write to it must update.
    live_locals: BTreeMap<crate::checker::SymbolId, Vec<String>>,
    /// `export =` replaces `exports`, so the file is no ES module interop.
    export_assignment: bool,
    /// Require-local names whose member calls become `(0, m.p)()`.
    require_roots: BTreeSet<String>,
    /// The AMD or UMD wrapper's dependencies, for those module kinds.
    amd: Option<AmdPlan>,
    /// The System.register wrapper's dependencies and hoisted names.
    system: Option<SystemPlan>,
}

#[derive(Clone)]
struct CjsImportRef {
    /// The `require` binding local (`_10_lib_1`).
    root: String,
    /// Property read off the module object; `None` keeps the root bare.
    property: Option<String>,
}

/// Allocates tsc-shaped require locals (`<slug>_N`, sanitized with a leading
/// underscore only when the slug cannot start an identifier) that avoid
/// source identifiers.
struct RequireNames {
    occupied: BTreeSet<String>,
    counters: BTreeMap<String, u32>,
}

impl RequireNames {
    fn new(occupied: BTreeSet<String>) -> Self {
        Self {
            occupied,
            counters: BTreeMap::new(),
        }
    }

    fn allocate(&mut self, module: &str) -> String {
        // tsc binds require locals as `<slug>_<n>`, where the path's last segment
        // becomes an identifier: other characters turn into `_` (`m_js_1`) and a
        // leading digit gets a `_` (`_10_lib_1`).
        let segment = module.rsplit('/').next().unwrap_or(module);
        let slug: String = segment
            .chars()
            .map(|c| {
                if c.is_ascii_alphanumeric() || c == '_' {
                    c
                } else {
                    '_'
                }
            })
            .collect();
        let counter = self.counters.entry(slug.clone()).or_insert(0);
        let leading_digit = slug.starts_with(|c: char| c.is_ascii_digit());
        loop {
            *counter += 1;
            let candidate = if leading_digit {
                format!("_{slug}_{}", *counter)
            } else {
                format!("{slug}_{}", *counter)
            };
            if self.occupied.insert(candidate.clone()) {
                return candidate;
            }
        }
    }
}

mod rewrite_part1;
mod rewrite_part10;
mod rewrite_part2;
mod rewrite_part3;
mod rewrite_part4;
mod rewrite_part5;
mod rewrite_part6;
mod rewrite_part7;
mod rewrite_part8;
mod rewrite_part9;
mod support_part1;
#[allow(unused_imports)]
pub(crate) use self::support_part1::*;
mod support_part2;
#[allow(unused_imports)]
pub(crate) use self::support_part2::*;
mod support_part3;
#[allow(unused_imports)]
pub(crate) use self::support_part3::*;

#[cfg(test)]
mod tests;
