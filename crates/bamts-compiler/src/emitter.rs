//! Deterministic AST-to-JavaScript and declaration emit.
//!
//! [`emit_checked`] is the production boundary: it consumes an existing
//! [`SemanticModel`], applies the selected transform and declaration stages, and
//! returns JavaScript and declaration products in separate canonical slots.
//! The low-level printer is private to the emitter module and never checks a
//! source file.
//!
//! # Guarantees
//! * **Deterministic.** The same tree, model, options, and file names produce
//!   byte-identical output and ordered diagnostics.
//! * **Type erasure.** JavaScript output removes type-only syntax while
//!   declaration output preserves the public type surface.
//! * **Correct precedence.** Parentheses are derived from AST precedence and
//!   associativity; explicit parenthesized nodes round-trip their parens,
//!   matching the upstream printer.
//! * **Mapped printing.** Generated and original columns use zero-based UTF-16
//!   code units, including text written by structural helper preludes.

pub mod declarations;
pub mod helpers;
pub mod sourcemap;
mod temp_names;
pub mod transforms;
pub mod transpile;

use std::{
    collections::{BTreeMap, BTreeSet, HashMap, HashSet},
    fmt::Write as _,
    sync::Arc,
};

use smallvec::SmallVec;

use crate::checker::{SemanticModel, Type, TypeId, render_type_declaration};
use crate::diagnostic::{Diagnostic, DiagnosticCode};
use crate::enum_plan::{EnumFacts, EnumScalar};
use crate::jsx_desugar::JsxSourceDesugarPlan;
use crate::source::{JsxEmit, SourceId, SourceText, TextRange, Utf16Pos};
use crate::syntax::*;

use declarations::DeclarationOptions;
use helpers::{HelperOptions, HelperStyle};
use sourcemap::{LineColumn, SourceMap, SourceMapBuilder};
use temp_names::TempNames;
pub use transforms::ScriptTarget;
use transforms::{LanguageFeature, TransformOptions};

/// Stable diagnostic identifiers produced by the emitter.
pub mod codes {
    use crate::diagnostic::DiagnosticCode;

    /// A recovered expression node has no printable form.
    pub const MISSING_EXPRESSION: DiagnosticCode = DiagnosticCode::new("TS-EMIT-1001");
    /// A recovered statement node has no printable form.
    pub const MISSING_STATEMENT: DiagnosticCode = DiagnosticCode::new("TS-EMIT-1002");
    /// A recovered type node has no printable form.
    pub const MISSING_TYPE: DiagnosticCode = DiagnosticCode::new("TS-EMIT-1003");
    /// A recovered binding pattern has no printable form.
    pub const MISSING_BINDING: DiagnosticCode = DiagnosticCode::new("TS-EMIT-1004");
    /// A recovered assignment target has no printable form.
    pub const MISSING_TARGET: DiagnosticCode = DiagnosticCode::new("TS-EMIT-1005");
    /// A recovered property name has no printable form.
    pub const MISSING_PROPERTY_NAME: DiagnosticCode = DiagnosticCode::new("TS-EMIT-1006");
    /// A recovered module or entity name has no printable form.
    pub const MISSING_NAME: DiagnosticCode = DiagnosticCode::new("TS-EMIT-1007");
    /// A recovered class or type member has no printable form.
    pub const MISSING_MEMBER: DiagnosticCode = DiagnosticCode::new("TS-EMIT-1008");
    /// A recovered element (array/argument) node has no printable form.
    pub const MISSING_ELEMENT: DiagnosticCode = DiagnosticCode::new("TS-EMIT-1009");
    /// A token range is not a valid slice of the source text.
    pub const UNRESOLVED_TOKEN: DiagnosticCode = DiagnosticCode::new("TS-EMIT-1010");
    /// `namespace` runtime lowering needs semantic analysis unavailable here.
    pub const NAMESPACE_UNLOWERED: DiagnosticCode = DiagnosticCode::new("TS-EMIT-1011");
    /// A runtime enum declaration has no matching checked enum plan.
    pub const ENUM_FACTS_UNAVAILABLE: DiagnosticCode = DiagnosticCode::new("TS-EMIT-1013");
    /// JSX desugaring failed before JavaScript printing.
    pub const JSX_DESUGAR_FAILED: DiagnosticCode = DiagnosticCode::new("TS-EMIT-1014");
    /// A compiler directive has a value outside its closed option domain.
    pub const INVALID_OPTION_VALUE: DiagnosticCode = DiagnosticCode::new("TS-EMIT-1501");
    /// A compiler directive is not owned by single-file emit.
    pub const UNRECOGNIZED_OPTION: DiagnosticCode = DiagnosticCode::new("TS-EMIT-1502");
}

/// JavaScript module form used to select imported-helper syntax.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum ModuleKind {
    CommonJs,
    Amd,
    Umd,
    System,
    Es2015,
    EsNext,
    /// A Node mode, where each file is CommonJS or an ES module. The project
    /// resolves it per file before emit.
    Node,
}

/// The structural line terminator the emitter inserts between lines.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum Newline {
    /// Unix line feed (`\n`).
    Lf,
    /// Windows carriage return + line feed (`\r\n`).
    CrLf,
}

impl Newline {
    const fn as_str(self) -> &'static str {
        match self {
            Self::Lf => "\n",
            Self::CrLf => "\r\n",
        }
    }
}

/// Canonical immutable options for JavaScript and declaration emit.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct EmitOptions {
    pub target: ScriptTarget,
    pub module: Option<ModuleKind>,
    /// Whether every source file receives a strict-mode prologue.
    pub always_strict: bool,
    pub import_helpers: bool,
    /// `esModuleInterop`: a CommonJS import of a default or namespace binding
    /// goes through `__importDefault` or `__importStar`. TypeScript 7 defaults
    /// it on.
    pub es_module_interop: bool,
    /// Assume downleveling helpers exist globally; emit no helper prelude
    /// (`noEmitHelpers`, tsc's noEmitHelpers).
    pub no_emit_helpers: bool,
    /// Leave authored comments out of the output (`removeComments`).
    pub remove_comments: bool,
    /// Keeps every import and export as written instead of eliding by use.
    pub verbatim_module_syntax: bool,
    /// `(specifier, name)` pairs the program knows have no runtime form.
    pub erased_imports: Arc<BTreeSet<(String, String)>>,
    /// Something outside the source reads imports, so none can be proven unused.
    pub keeps_imports: bool,
    /// Lower legacy decorators to `__decorate` calls (`experimentalDecorators`).
    pub experimental_decorators: bool,
    /// Add `design:*` metadata to lowered decorators (`emitDecoratorMetadata`).
    pub emit_decorator_metadata: bool,
    /// `strictNullChecks` decides whether unions keep `null` and `undefined`.
    pub strict_null_checks: bool,
    /// `module` is a Node mode (node16, node18, node20, nodenext), where
    /// dynamic `import()` stays as written even in CommonJS-format files.
    pub node_module_mode: bool,
    pub use_define_for_class_fields: Option<bool>,
    pub declaration: bool,
    pub emit_declaration_only: bool,
    pub isolated_declarations: bool,
    pub strip_internal: bool,
    pub source_map: bool,
    pub inline_source_map: bool,
    pub inline_sources: bool,
    pub declaration_map: bool,
    /// JSX output mode. `None` behaves like [`JsxEmit::Preserve`].
    pub jsx: Option<JsxEmit>,
    /// `jsxFactory` callee for classic JSX lowering. Preserve printing
    /// ignores it; the JSX lowering stage is its consumer.
    pub jsx_factory: Option<Arc<str>>,
    /// `jsxFragmentFactory` callee for classic JSX lowering.
    pub jsx_fragment_factory: Option<Arc<str>>,
    /// `jsxImportSource` module specifier for automatic-runtime JSX lowering.
    pub jsx_import_source: Option<Arc<str>>,
    pub newline: Newline,
    pub indent_width: u8,
    /// The explicit `define("name", ...)` name an `outFile` bundle gives one
    /// AMD or UMD module: the source path relative to the common source
    /// directory without its extension. Single-file emit leaves it unset, so
    /// the wrapper stays nameless.
    pub bundle_module_name: Option<Arc<str>>,
}

impl Default for EmitOptions {
    fn default() -> Self {
        Self {
            target: ScriptTarget::EsNext,
            module: None,
            always_strict: false,
            import_helpers: false,
            es_module_interop: true,
            no_emit_helpers: false,
            remove_comments: false,
            verbatim_module_syntax: false,
            erased_imports: Arc::default(),
            keeps_imports: false,
            node_module_mode: false,
            experimental_decorators: false,
            emit_decorator_metadata: false,
            strict_null_checks: false,
            use_define_for_class_fields: None,
            declaration: false,
            emit_declaration_only: false,
            isolated_declarations: false,
            strip_internal: false,
            source_map: false,
            inline_source_map: false,
            inline_sources: false,
            declaration_map: false,
            jsx: None,
            jsx_factory: None,
            jsx_fragment_factory: None,
            jsx_import_source: None,
            newline: Newline::Lf,
            indent_width: 4,
            bundle_module_name: None,
        }
    }
}

impl EmitOptions {
    /// Returns a copy using `newline` for structural line breaks.
    #[must_use]
    pub const fn with_newline(mut self, newline: Newline) -> Self {
        self.newline = newline;
        self
    }

    /// Returns a copy using `indent_width` spaces per indentation level.
    #[must_use]
    pub const fn with_indent_width(mut self, indent_width: u8) -> Self {
        self.indent_width = indent_width;
        self
    }

    /// Builds canonical emit options from normalized compiler directives.
    #[must_use]
    pub fn from_directives(
        directives: &BTreeMap<String, String>,
        source_id: SourceId,
    ) -> (Self, Vec<Diagnostic>) {
        let mut options = Self::default();
        let mut diagnostics = directives
            .iter()
            .filter_map(|(name, value)| options.apply_directive(name, value, source_id))
            .collect::<Vec<_>>();
        diagnostics.sort();
        diagnostics.dedup();
        (options, diagnostics)
    }

    /// Applies the emit-relevant fields that the project (CLI) and program
    /// (lane) paths must agree on: `target`, `always_strict`, `module`, and
    /// the `useDefineForClassFields` pin. This is the single mapping point so
    /// the two paths cannot diverge on downleveling or the strict-mode
    /// prologue. The pin is `Option` so an unset key keeps the
    /// target-derived default instead of forcing false.
    pub fn apply_emit_fields(
        &mut self,
        target: ScriptTarget,
        always_strict: bool,
        module: Option<ModuleKind>,
        use_define_for_class_fields: Option<bool>,
        import_helpers: Option<bool>,
    ) {
        self.target = target;
        self.always_strict = always_strict;
        if let Some(module) = module {
            self.module = Some(module);
        }
        if let Some(use_define) = use_define_for_class_fields {
            self.use_define_for_class_fields = Some(use_define);
        }
        if let Some(import_helpers) = import_helpers {
            self.import_helpers = import_helpers;
        }
    }

    /// Applies one compiler directive, returning a typed diagnostic on failure.
    pub fn apply_directive(
        &mut self,
        name: &str,
        value: &str,
        source_id: SourceId,
    ) -> Option<Diagnostic> {
        let name = name.to_ascii_lowercase();
        let value = value.trim();
        let invalid = || invalid_option_value(source_id);
        match name.as_str() {
            "target" => {
                let Some(target) = parse_target(value) else {
                    return Some(invalid());
                };
                self.target = target;
            }
            "alwaysstrict" => {
                let Some(always_strict) = parse_bool(value) else {
                    return Some(invalid());
                };
                self.always_strict = always_strict;
            }
            "noemithelpers" => {
                let Some(no_emit_helpers) = parse_bool(value) else {
                    return Some(invalid());
                };
                self.no_emit_helpers = no_emit_helpers;
            }
            "removecomments" => {
                let Some(remove_comments) = parse_bool(value) else {
                    return Some(invalid());
                };
                self.remove_comments = remove_comments;
            }
            "module" => {
                let Some(module) = parse_module(value) else {
                    return Some(invalid());
                };
                self.module = Some(module);
            }
            "importhelpers" => {
                let Some(import_helpers) = parse_bool(value) else {
                    return Some(invalid());
                };
                self.import_helpers = import_helpers;
            }
            "esmoduleinterop" => {
                let Some(es_module_interop) = parse_bool(value) else {
                    return Some(invalid());
                };
                self.es_module_interop = es_module_interop;
            }
            "usedefineforclassfields" => {
                let Some(use_define) = parse_bool(value) else {
                    return Some(invalid());
                };
                self.use_define_for_class_fields = Some(use_define);
            }
            "declaration" => {
                let Some(declaration) = parse_bool(value) else {
                    return Some(invalid());
                };
                self.declaration = declaration;
            }
            "emitdeclarationonly" => {
                let Some(emit_declaration_only) = parse_bool(value) else {
                    return Some(invalid());
                };
                self.emit_declaration_only = emit_declaration_only;
            }
            "isolateddeclarations" => {
                let Some(isolated_declarations) = parse_bool(value) else {
                    return Some(invalid());
                };
                self.isolated_declarations = isolated_declarations;
            }
            "stripinternal" => {
                let Some(strip_internal) = parse_bool(value) else {
                    return Some(invalid());
                };
                self.strip_internal = strip_internal;
            }
            "sourcemap" => {
                let Some(source_map) = parse_bool(value) else {
                    return Some(invalid());
                };
                self.source_map = source_map;
            }
            "inlinesourcemap" => {
                let Some(inline_source_map) = parse_bool(value) else {
                    return Some(invalid());
                };
                self.inline_source_map = inline_source_map;
            }
            "inlinesources" => {
                let Some(inline_sources) = parse_bool(value) else {
                    return Some(invalid());
                };
                self.inline_sources = inline_sources;
            }
            "declarationmap" => {
                let Some(declaration_map) = parse_bool(value) else {
                    return Some(invalid());
                };
                self.declaration_map = declaration_map;
            }
            "jsx" => {
                let Some(jsx) = parse_jsx(value) else {
                    return Some(invalid());
                };
                self.jsx = Some(jsx);
            }
            "jsxfactory" => self.jsx_factory = Some(Arc::from(value)),
            "jsxfragmentfactory" => self.jsx_fragment_factory = Some(Arc::from(value)),
            "jsximportsource" => self.jsx_import_source = Some(Arc::from(value)),
            "newline" => {
                let Some(newline) = parse_newline(value) else {
                    return Some(invalid());
                };
                self.newline = newline;
            }
            "indentwidth" => {
                let Ok(indent_width) = value.parse() else {
                    return Some(invalid());
                };
                self.indent_width = indent_width;
            }
            _ => return Some(unrecognized_option(source_id)),
        }
        None
    }

    fn normalized(&self) -> Self {
        let mut normalized = self.clone();
        if !normalized.declaration && !normalized.emit_declaration_only {
            normalized.declaration_map = false;
        }
        if normalized.inline_source_map {
            normalized.source_map = false;
        }
        normalized
    }

    pub(crate) fn transform_view(&self) -> TransformOptions {
        let style = if !self.import_helpers {
            HelperStyle::Inline
        } else if self.module == Some(ModuleKind::CommonJs) {
            HelperStyle::CommonJs
        } else {
            HelperStyle::EsModule
        };
        TransformOptions {
            target: self.target,
            always_strict: self.always_strict,
            use_define_for_class_fields: self
                .use_define_for_class_fields
                .unwrap_or_else(|| self.target.supports(LanguageFeature::ClassFields)),
            helpers: HelperOptions {
                import_helpers: self.import_helpers,
                no_emit_helpers: self.no_emit_helpers,
                style,
                module_specifier: String::from("tslib"),
            },
            module_kind: self.module,
            es_module_interop: self.es_module_interop,
            newline: self.newline,
            indent_width: self.indent_width,
            bundle_module_name: self.bundle_module_name.clone(),
            jsx: self.jsx,
            jsx_factory: self.jsx_factory.clone(),
            jsx_fragment_factory: self.jsx_fragment_factory.clone(),
            jsx_import_source: self.jsx_import_source.clone(),
            jsx_import_style: if self.module == Some(ModuleKind::CommonJs) {
                crate::jsx_desugar::JsxRuntimeImportStyle::CommonJs
            } else {
                crate::jsx_desugar::JsxRuntimeImportStyle::EsModule
            },
            source_map: self.source_map,
            inline_source_map: self.inline_source_map,
            inline_sources: self.inline_sources,
            remove_comments: self.remove_comments,
            verbatim_module_syntax: self.verbatim_module_syntax,
            erased_imports: Arc::clone(&self.erased_imports),
            keeps_imports: self.keeps_imports,
            node_module_mode: self.node_module_mode,
            experimental_decorators: self.experimental_decorators,
            emit_decorator_metadata: self.emit_decorator_metadata,
            strict_null_checks: self.strict_null_checks,
        }
    }

    pub(crate) const fn declaration_view(&self) -> DeclarationOptions {
        DeclarationOptions {
            newline: self.newline,
            indent_width: self.indent_width,
            target: self.target,
            isolated_declarations: self.isolated_declarations,
            declaration_map: self.declaration_map,
        }
    }
}

/// File names recorded in emitted products and source maps.
///
/// Source-map names are explicit per surface: the emitter never re-derives
/// paths from project layout, so the boundary carries the exact
/// `sourceMappingURL` and map `sources` entry for each generated product.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EmitFileNames {
    pub source_name: Arc<str>,
    pub js_file_name: Option<Arc<str>>,
    pub declaration_file_name: Option<Arc<str>>,
    pub source_root: Option<Arc<str>>,
    pub js_source_name: Option<Arc<str>>,
    pub js_source_map_url: Option<Arc<str>>,
    pub declaration_source_name: Option<Arc<str>>,
    pub declaration_source_map_url: Option<Arc<str>>,
}

impl Default for EmitFileNames {
    fn default() -> Self {
        Self {
            source_name: Arc::from("<anonymous>"),
            js_file_name: None,
            declaration_file_name: None,
            source_root: None,
            js_source_name: None,
            js_source_map_url: None,
            declaration_source_name: None,
            declaration_source_map_url: None,
        }
    }
}

impl EmitFileNames {
    /// Returns the map `sources` entry and `sourceMappingURL` for `surface`.
    #[must_use]
    pub(crate) fn map_naming(&self, surface: Surface) -> (Option<&str>, Option<&str>) {
        match surface {
            Surface::JavaScript => (
                self.js_source_name.as_deref(),
                self.js_source_map_url.as_deref(),
            ),
            Surface::Declaration => (
                self.declaration_source_name.as_deref(),
                self.declaration_source_map_url.as_deref(),
            ),
        }
    }
}

/// One emitted file and its optional real printer source map.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EmittedFile {
    pub code: String,
    pub source_map: Option<SourceMap>,
}

/// Canonical recovered products from checked emit.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct EmitOutput {
    pub javascript: Option<EmittedFile>,
    pub declaration: Option<EmittedFile>,
    pub diagnostics: Vec<Diagnostic>,
}

impl EmitOutput {
    /// Returns whether any diagnostic is an error.
    #[must_use]
    pub fn has_errors(&self) -> bool {
        self.diagnostics
            .iter()
            .any(|diagnostic| !diagnostic.is_warning())
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct PrintOptions {
    pub(crate) newline: Newline,
    pub(crate) indent_width: u8,
    pub(crate) target: ScriptTarget,
    pub(crate) source_map: bool,
    pub(crate) inline_source_map: bool,
    pub(crate) inline_sources: bool,
    pub(crate) remove_comments: bool,
    /// An ES module whose output has no module syntax left ends in `export {};`.
    pub(crate) module_marker: bool,
    /// An import or re-export of only types still loads its module.
    pub(crate) verbatim_module_syntax: bool,
}

pub(crate) struct PrintSource<'a> {
    pub(crate) file: &'a SourceFile,
    pub(crate) original_content: &'a str,
    pub(crate) synthesized: Option<&'a BTreeSet<NodeId>>,
    /// First id the rewriter may mint for this file (its seed past the
    /// parser tree and any JSX-desugar consumption). Ids below it are
    /// parser-assigned and must carry ranges within the authored text.
    pub(crate) synthesized_floor: u32,
    /// Raw lines that print in place of a marker statement.
    pub(crate) inline_lines: Option<&'a HashMap<NodeId, String>>,
    /// Prelude text that prints after a leading hoisted temporary declaration:
    /// tsc declares `var _a;` before the CommonJS `__esModule` marker.
    pub(crate) prelude_tail: Option<&'a str>,
    /// Comma sequences that print one element per line.
    pub(crate) expanded_sequences: Option<&'a BTreeSet<NodeId>>,
    /// Parenthesized class IIFEs, which print `/** @class */ ` first.
    pub(crate) class_iifes: Option<&'a BTreeSet<NodeId>>,
    /// Synthesized nodes that take the layout their kind does not default
    /// to: an object literal on one line, an `if` with its statement on the
    /// next line.
    pub(crate) alternate_layout: Option<&'a BTreeSet<NodeId>>,
    /// The factory an AMD or UMD module's body prints inside.
    pub(crate) module_wrapper: Option<&'a ModuleWrapper<'a>>,
}

/// The text around the body of an AMD, UMD, or System module.
pub(crate) struct ModuleWrapper<'a> {
    /// Printed first, at the left margin.
    pub(crate) head: String,
    /// Printed after the head inside the factory, one level in.
    pub(crate) inner: String,
    /// Function declarations that print inside the factory, above `mid`, at
    /// the factory's one level.
    pub(crate) hoisted: Option<&'a [Stmt]>,
    /// Printed after the hoisted declarations, one level in, right before the
    /// module body.
    pub(crate) mid: String,
    /// Printed last, at the left margin.
    pub(crate) tail: String,
    /// Extra levels the module body prints under, below the factory's one
    /// level. AMD keeps the body at the factory level; a System module's
    /// body sits inside `execute: function () {`.
    pub(crate) body_indent: usize,
}

/// Print context for a braced block. Carries two tsc behaviors that split on
/// different axes: which braces get source-map segments, and whether an
/// authored single-line body may stay single-line.
#[derive(Clone, Copy, PartialEq)]
pub(crate) enum BlockLayout {
    /// Function, arrow, and method bodies: braces unmapped, layout preserved.
    FunctionBody,
    /// Static initialization blocks: braces map like statement blocks, layout
    /// still preserved (classThisReference keeps `static { this; }` on its
    /// authored line).
    StaticInitBody,
    /// Statement-position blocks (standalone, try/catch/finally, control
    /// bodies): braces mapped, always expanded (parser768531 expands an
    /// authored single-line standalone block).
    Statement,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Surface {
    JavaScript,
    Declaration,
}

/// Emits `file` using an existing semantic model without checking it again.
#[must_use]
pub fn emit_checked(
    file: &SourceFile,
    model: &SemanticModel,
    options: &EmitOptions,
    names: &EmitFileNames,
) -> EmitOutput {
    let source_map_conflict = options.source_map && options.inline_source_map;
    let inline_sources_without_source_map =
        options.inline_sources && !options.source_map && !options.inline_source_map;
    let options = options.normalized();
    let mut output = if options.emit_declaration_only {
        EmitOutput::default()
    } else {
        transforms::emit_transformed(file, model, &options.transform_view(), names)
    };
    if options.declaration || options.emit_declaration_only {
        let declaration =
            declarations::emit_declarations(file, model, options.declaration_view(), names);
        output.declaration = declaration.declaration;
        output.diagnostics.extend(declaration.diagnostics);
    }
    if source_map_conflict {
        output.diagnostics.push(option_diagnostic(
            codes::INVALID_OPTION_VALUE,
            file.source_id(),
            "sourceMap and inlineSourceMap cannot be specified together",
        ));
    }
    if inline_sources_without_source_map {
        output.diagnostics.push(option_diagnostic(
            codes::INVALID_OPTION_VALUE,
            file.source_id(),
            "inlineSources can only be used when sourceMap or inlineSourceMap is provided",
        ));
    }
    output.diagnostics.sort();
    output.diagnostics.dedup();
    output
}

#[must_use]
pub(crate) fn print(
    file: &SourceFile,
    model: &SemanticModel,
    options: PrintOptions,
    names: &EmitFileNames,
    surface: Surface,
    prelude: Option<String>,
) -> EmitOutput {
    print_with_jsx_plan(
        PrintSource {
            file,
            original_content: file.source_text().as_str(),
            synthesized: None,
            // No rewriter ran: every id is parser-assigned, so the mint
            // gate's range check applies universally.
            synthesized_floor: u32::MAX,
            inline_lines: None,
            prelude_tail: None,
            expanded_sequences: None,
            class_iifes: None,
            alternate_layout: None,
            module_wrapper: None,
        },
        model,
        options,
        names,
        surface,
        prelude,
        None,
    )
}

#[must_use]
pub(crate) fn print_with_jsx_plan(
    source: PrintSource<'_>,
    model: &SemanticModel,
    options: PrintOptions,
    names: &EmitFileNames,
    surface: Surface,
    prelude: Option<String>,
    jsx_plan: Option<&JsxSourceDesugarPlan>,
) -> EmitOutput {
    let PrintSource {
        file,
        original_content,
        synthesized,
        synthesized_floor,
        inline_lines,
        prelude_tail,
        expanded_sequences,
        class_iifes,
        alternate_layout,
        module_wrapper,
    } = source;
    let mut source_map = (options.source_map || options.inline_source_map).then(|| {
        let mut builder = SourceMapBuilder::new()
            .with_sources_content(options.inline_sources && surface == Surface::JavaScript);
        let file_name = match surface {
            Surface::JavaScript => names.js_file_name.as_deref(),
            Surface::Declaration => names.declaration_file_name.as_deref(),
        };
        if let Some(file_name) = file_name {
            builder = builder.with_file(file_name);
        }
        if let Some(source_root) = names.source_root.as_deref() {
            builder = builder.with_source_root(source_root);
        }
        builder
    });
    if let Some(builder) = &mut source_map {
        let (source_name, _) = names.map_naming(surface);
        builder.intern_source_with_content(
            source_name.unwrap_or_else(|| names.source_name.as_ref()),
            original_content,
        );
    }

    let (map_source, _) = names.map_naming(surface);
    let mapped_source_name: &str = map_source.unwrap_or_else(|| names.source_name.as_ref());
    let mut emitter = Emitter {
        line_comments: file
            .tokens()
            .iter()
            .filter(|token| token.kind() == TokenKind::LineComment)
            .map(|token| token.range())
            .collect(),
        tokens: file.tokens(),
        pending_comments: Vec::new(),
        comment_cursor: Utf16Pos::ZERO,
        source: file.source_text(),
        source_name: mapped_source_name,
        source_id: file.source_id(),
        model,
        enum_facts: model.enum_facts(),
        options,
        map: source_map.take(),
        generated_line: 0,
        generated_column: 0,
        pending_cr: false,
        out: String::new(),
        indent: 0,
        pending_indent: false,
        anchor: file.range(),
        last_mapped_end: None,
        jsx_plan,
        diagnostics: Vec::new(),
        decl_ambient: false,
        current_scope: model.module_scope(),
        decl_drop_member_export: false,
        decl_first_start: None,
        decl_source_is_js: matches!(
            file.script_kind(),
            crate::source::ScriptKind::JavaScript | crate::source::ScriptKind::JavaScriptReact
        ),
        authored_len: Utf16Pos::new(utf16_len(original_content)),
        synthesized,
        synthesized_floor,
        emitted_module_syntax: false,
        inline_lines,
        prelude_tail,
        expanded_sequences,
        class_iifes,
        alternate_layout,
        module_wrapper,
        temp_names: TempNames::new(authored_identifiers(file, original_content)),
        param_scope_marks: Vec::new(),
    };
    if let Some(prelude) = prelude.filter(|prelude| !prelude.is_empty()) {
        let has_trailing_newline = prelude.ends_with('\n');
        emitter.raw(&prelude);
        if !has_trailing_newline {
            emitter.newline();
        }
    }
    match surface {
        Surface::JavaScript => emitter.emit_module_js(file.statements()),
        Surface::Declaration => emitter.emit_module_decl(file),
    }
    let mut code = emitter.out;
    emitter.diagnostics.sort();

    let source_map = emitter.map.take().map(SourceMapBuilder::finish);
    if let Some(source_map) = &source_map {
        if !code.is_empty() && !code.ends_with(options.newline.as_str()) {
            code.push_str(options.newline.as_str());
        }
        let (_, map_url) = names.map_naming(surface);
        if options.inline_source_map {
            code.push_str(&source_map.inline_comment());
        } else if let Some(url) = map_url {
            code.push_str(&SourceMap::url_comment(url));
        } else if let Some(file) = source_map.file() {
            code.push_str(&SourceMap::url_comment(&format!("{file}.map")));
        }
    }
    let emitted = EmittedFile { code, source_map };
    match surface {
        Surface::JavaScript => EmitOutput {
            javascript: Some(emitted),
            declaration: None,
            diagnostics: emitter.diagnostics,
        },
        Surface::Declaration => EmitOutput {
            javascript: None,
            declaration: Some(emitted),
            diagnostics: emitter.diagnostics,
        },
    }
}

#[must_use]
pub(crate) fn print_json_value(
    source: PrintSource<'_>,
    model: &SemanticModel,
    options: PrintOptions,
    names: &EmitFileNames,
    expression: &Expr,
) -> EmitOutput {
    let PrintSource {
        file,
        original_content,
        synthesized,
        synthesized_floor,
        inline_lines,
        prelude_tail: _,
        expanded_sequences,
        class_iifes,
        alternate_layout,
        module_wrapper: _,
    } = source;
    let mut source_map = (options.source_map || options.inline_source_map).then(|| {
        let mut builder = SourceMapBuilder::new().with_sources_content(options.inline_sources);
        if let Some(file_name) = names.js_file_name.as_deref() {
            builder = builder.with_file(file_name);
        }
        if let Some(source_root) = names.source_root.as_deref() {
            builder = builder.with_source_root(source_root);
        }
        builder
    });
    if let Some(builder) = &mut source_map {
        builder.intern_source_with_content(
            names
                .js_file_name
                .as_deref()
                .unwrap_or(names.source_name.as_ref()),
            original_content,
        );
    }
    let mapped_source_name: &str = names
        .js_file_name
        .as_deref()
        .unwrap_or(names.source_name.as_ref());
    let mut emitter = Emitter {
        line_comments: file
            .tokens()
            .iter()
            .filter(|token| token.kind() == TokenKind::LineComment)
            .map(|token| token.range())
            .collect(),
        tokens: file.tokens(),
        pending_comments: Vec::new(),
        comment_cursor: Utf16Pos::ZERO,
        source: file.source_text(),
        source_name: mapped_source_name,
        source_id: file.source_id(),
        model,
        enum_facts: model.enum_facts(),
        options,
        map: source_map.take(),
        generated_line: 0,
        generated_column: 0,
        pending_cr: false,
        out: String::new(),
        indent: 0,
        pending_indent: false,
        anchor: file.range(),
        last_mapped_end: None,
        jsx_plan: None,
        diagnostics: Vec::new(),
        decl_ambient: false,
        current_scope: model.module_scope(),
        decl_drop_member_export: false,
        decl_first_start: None,
        decl_source_is_js: false,
        authored_len: Utf16Pos::new(utf16_len(original_content)),
        synthesized,
        synthesized_floor,
        emitted_module_syntax: false,
        inline_lines,
        prelude_tail: None,
        expanded_sequences,
        class_iifes,
        alternate_layout,
        module_wrapper: None,
        temp_names: TempNames::new(HashSet::new()),
        param_scope_marks: Vec::new(),
    };
    emitter.emit_expression_prec(expression, 0);
    emitter.newline();
    let code = emitter.out;
    emitter.diagnostics.sort();
    let source_map = emitter.map.take().map(SourceMapBuilder::finish);
    EmitOutput {
        javascript: Some(EmittedFile { code, source_map }),
        declaration: None,
        diagnostics: emitter.diagnostics,
    }
}

pub(crate) fn parse_target(value: &str) -> Option<ScriptTarget> {
    match value.trim().to_ascii_lowercase().as_str() {
        "es3" => Some(ScriptTarget::Es3),
        "es5" => Some(ScriptTarget::Es5),
        "es6" | "es2015" => Some(ScriptTarget::Es2015),
        "es2016" => Some(ScriptTarget::Es2016),
        "es2017" => Some(ScriptTarget::Es2017),
        "es2018" => Some(ScriptTarget::Es2018),
        "es2019" => Some(ScriptTarget::Es2019),
        "es2020" => Some(ScriptTarget::Es2020),
        "es2021" => Some(ScriptTarget::Es2021),
        "es2022" => Some(ScriptTarget::Es2022),
        "es2023" => Some(ScriptTarget::Es2023),
        "es2024" => Some(ScriptTarget::Es2024),
        "es2025" => Some(ScriptTarget::Es2025),
        "esnext" | "latest" => Some(ScriptTarget::EsNext),
        _ => None,
    }
}

pub(crate) fn parse_module(value: &str) -> Option<ModuleKind> {
    match value.trim().to_ascii_lowercase().as_str() {
        "commonjs" => Some(ModuleKind::CommonJs),
        "amd" => Some(ModuleKind::Amd),
        "umd" => Some(ModuleKind::Umd),
        "system" => Some(ModuleKind::System),
        "es6" | "es2015" => Some(ModuleKind::Es2015),
        "es2020" | "es2022" | "esnext" | "preserve" => Some(ModuleKind::EsNext),
        "node16" | "node18" | "node20" | "nodenext" => Some(ModuleKind::Node),
        _ => None,
    }
}

fn parse_jsx(value: &str) -> Option<JsxEmit> {
    value.trim().to_ascii_lowercase().parse().ok()
}

fn parse_newline(value: &str) -> Option<Newline> {
    match value.trim().to_ascii_lowercase().as_str() {
        "lf" => Some(Newline::Lf),
        "crlf" => Some(Newline::CrLf),
        _ => None,
    }
}

fn parse_bool(value: &str) -> Option<bool> {
    match value.trim().to_ascii_lowercase().as_str() {
        "true" => Some(true),
        "false" => Some(false),
        _ => None,
    }
}

fn option_diagnostic(
    code: DiagnosticCode,
    source_id: SourceId,
    message: &'static str,
) -> Diagnostic {
    Diagnostic::error(
        code,
        source_id,
        TextRange::new(Utf16Pos::new(0), Utf16Pos::new(0)).expect("zero range is ordered"),
        message,
    )
}

fn invalid_option_value(source_id: SourceId) -> Diagnostic {
    option_diagnostic(
        codes::INVALID_OPTION_VALUE,
        source_id,
        "emit option has an invalid value",
    )
}

fn unrecognized_option(source_id: SourceId) -> Diagnostic {
    option_diagnostic(
        codes::UNRECOGNIZED_OPTION,
        source_id,
        "emit option is not recognized",
    )
}

// Operator precedence levels: larger binds tighter.
const P_SEQUENCE: u8 = 1;
const P_ASSIGN: u8 = 2;
const P_CONDITIONAL: u8 = 3;
const P_NULLISH: u8 = 4;
const P_LOGICAL_OR: u8 = 4;
const P_LOGICAL_AND: u8 = 5;
const P_BIT_OR: u8 = 6;
const P_BIT_XOR: u8 = 7;
const P_BIT_AND: u8 = 8;
const P_EQUALITY: u8 = 9;
const P_RELATIONAL: u8 = 10;
const P_SHIFT: u8 = 11;
const P_ADDITIVE: u8 = 12;
const P_MULTIPLICATIVE: u8 = 13;
const P_EXPONENT: u8 = 14;
const P_UNARY: u8 = 15;
const P_POSTFIX: u8 = 16;
const P_CALL_MEMBER: u8 = 17;
const P_PRIMARY: u8 = 18;

struct Emitter<'a> {
    source: &'a SourceText,
    /// Authored single-line comment ranges, sorted by start. Backs trailing
    /// comment preservation (`var y; // note`) in statement lists; the token
    /// stream carries them with original coordinates, which stay valid in
    /// the rewritten text because synthesis appends past authored content.
    line_comments: Vec<TextRange>,
    /// The full authored token stream, sorted by start. Backs authored-form
    /// lookups (arrow parameter parens) that the AST does not retain.
    tokens: &'a [Token],
    /// Comments waiting for the next write. A statement that erases never
    /// writes, so its comments go with it, as they do in `tsc`.
    pending_comments: Vec<TextRange>,
    /// Comments before this position are already spoken for, so rewritten
    /// statements cannot print one twice.
    comment_cursor: Utf16Pos,
    source_id: SourceId,
    model: &'a SemanticModel,
    enum_facts: &'a EnumFacts,
    options: PrintOptions,
    map: Option<SourceMapBuilder>,
    source_name: &'a str,
    generated_line: usize,
    generated_column: usize,
    pending_cr: bool,
    /// The source range of the most recent `raw_mapped` write, used to
    /// compute the EOL mapping's source position at line boundaries.
    last_mapped_end: Option<TextRange>,
    out: String,
    jsx_plan: Option<&'a JsxSourceDesugarPlan>,
    indent: usize,
    pending_indent: bool,
    anchor: TextRange,
    diagnostics: Vec<Diagnostic>,
    decl_ambient: bool,
    /// Innermost namespace body scope currently being emitted, for resolving
    /// unqualified declaration names (inferred return types). Starts at the
    /// module scope; `emit_namespace_decl` narrows it to the namespace's
    /// local scope while emitting the body.
    current_scope: crate::checker::ScopeId,
    /// True inside an identifier-named namespace body, where tsc drops the
    /// `export` modifier from member declarations (the namespace itself is
    /// the only public surface). String-named `module "..."` bodies keep it.
    decl_drop_member_export: bool,
    /// Source start an outer declaration wrapper recorded for its first
    /// keyword when the wrapper itself writes no keyword. A dropped `export`
    /// leaves the generated column at the line start, so the inner kind
    /// keyword consumes this start instead of its own range.
    decl_first_start: Option<Utf16Pos>,
    /// True when the declaration is generated from a JavaScript source
    /// (`allowJs`). tsc does not add `declare` to exported declarations of a
    /// JS file, while it does for a TypeScript source.
    decl_source_is_js: bool,
    /// UTF-16 length of `PrintSource::original_content` — the authored text
    /// only, never the extended source range. Used by `preserves_single_line`
    /// to reject ranges that spill into synthesized appendix text.
    authored_len: Utf16Pos,
    /// Synthesized node ids recorded by the rewriter, or `None` when printing
    /// without a transform (declarations, untransformed JS).
    synthesized: Option<&'a BTreeSet<NodeId>>,
    /// First rewriter-minted id for this file; ids below it are
    /// parser-assigned and must carry ranges within the authored text.
    synthesized_floor: u32,
    /// An import or export reached the output.
    emitted_module_syntax: bool,
    inline_lines: Option<&'a HashMap<NodeId, String>>,
    prelude_tail: Option<&'a str>,
    expanded_sequences: Option<&'a BTreeSet<NodeId>>,
    class_iifes: Option<&'a BTreeSet<NodeId>>,
    alternate_layout: Option<&'a BTreeSet<NodeId>>,
    module_wrapper: Option<&'a ModuleWrapper<'a>>,
    /// Final names for the rewriter's temporary placeholders.
    temp_names: TempNames,
    /// Depths of parameter-list temp scopes awaiting their function-body
    /// block; a `FunctionBody` block at the marked depth reuses the scope
    /// instead of opening a nested one.
    param_scope_marks: Vec<usize>,
}

/// The identifiers the program itself writes, which temporaries never reuse.
pub(super) fn authored_identifiers(file: &SourceFile, original_content: &str) -> HashSet<String> {
    let authored_end = Utf16Pos::new(utf16_len(original_content));
    let source = file.source_text();
    file.tokens()
        .iter()
        .filter(|token| {
            token.kind() == TokenKind::Identifier && token.range().end() <= authored_end
        })
        .filter_map(|token| {
            let start = source.utf16_to_byte(token.range().start()).ok()?;
            let end = source.utf16_to_byte(token.range().end()).ok()?;
            source.as_str().get(start..end).map(str::to_owned)
        })
        .collect()
}

/// The source text of an enum's numeric value.
pub(crate) fn enum_number_lexeme(value: f64) -> String {
    if value.is_nan() {
        "NaN".to_owned()
    } else if value == f64::INFINITY {
        "Infinity".to_owned()
    } else if value == f64::NEG_INFINITY {
        "-Infinity".to_owned()
    } else {
        value.to_string()
    }
}

/// The contents of a double-quoted literal holding `value`.
pub(crate) fn enum_string_lexeme(value: &bamts_bytecode::EcmaString) -> String {
    let mut text = String::with_capacity(value.as_units().len());
    for &unit in value.as_units() {
        match unit {
            0x08 => text.push_str("\\b"),
            0x09 => text.push_str("\\t"),
            0x0A => text.push_str("\\n"),
            0x0C => text.push_str("\\f"),
            0x0D => text.push_str("\\r"),
            0x22 => text.push_str("\\\""),
            0x5C => text.push_str("\\\\"),
            0x20..=0x7E => text.push(char::from_u32(u32::from(unit)).expect("ASCII unit")),
            _ => write!(text, "\\u{unit:04X}").expect("writing to a String cannot fail"),
        }
    }
    text
}

mod core_helpers;
#[allow(unused_imports)]
pub(crate) use self::core_helpers::*;
mod emit_part1;
mod emit_part2;
mod emit_part3;
mod emit_part4;
mod emit_part5;

#[cfg(test)]
mod tests;
