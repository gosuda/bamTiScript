//! Strict Test262 frontmatter, harness, phase, and async `$DONE` oracle.
//!
//! Three execution backends run in-process through the public `bamts` facade:
//! the register **interpreter** (`bamts_runtime::run`), the **JIT** backend
//! (`bamts_codegen::compile_jit` + `run_linked_program`), and the **AOT**
//! backend (`bamts_codegen::compile_aot` + `link_aot_in_process` +
//! `run_linked_program`, which executes real compiled native code in-process).
//! Process-spawning backends stay outside.
//! Callers may also supply typed runner outcomes of their own.

use bamts_bytecode::EcmaString;
use bamts_compiler::diagnostic::Diagnostic;
use bamts_compiler::lint::{LintLevel, LintOverride, LintProfile, LintTable};
use bamts_compiler::lower::LowerOptions;
use bamts_compiler::pipeline::{FrontendMode, compile_program_frontend_with_cancel};
use bamts_compiler::program::{
    ModuleEdgeKind, ProgramLoadError, ProgramLowerError, ProgramLowerErrorKind,
    lower_program_with_cancel,
};
use bamts_runtime::{
    CancellationToken, RuntimeErrorKind, ThrowOrigin, WarmupPolicy, run_linked_program,
    run_linked_program_tiered,
};
use serde::Deserialize;
use std::fs;
use std::path::{Component, Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, Instant};

pub const FRONTMATTER_OPEN: &str = "/*---";
pub const FRONTMATTER_CLOSE: &str = "---*/";
pub const MAX_FRONTMATTER_BYTES: usize = 16_384;
pub const DEFAULT_ASYNC_DEADLINE: Duration = Duration::from_millis(500);

const HARNESS_ASSERT: &str = "assert.js";
const HARNESS_STA: &str = "sta.js";
const HARNESS_DONE: &str = "doneprintHandle.js";
/// What names a file a test may import from its own directory.
const FIXTURE_MARKER: &str = "_FIXTURE";
const STRICT_PREFIX: &str = "\"use strict\";\n";
/// The host's `$262`, for every test that gets a harness. A member exists only
/// where the engine truly does the work, so a test of a missing facility fails.
/// `INTERPRETING.md` makes it a writable, configurable, non-enumerable global,
/// and the methods capture what they use because tests replace builtins.
const HOST_PRELUDE: &str = "(function (global) {\n\
    var apply = Reflect.apply;\n\
    var transfer = ArrayBuffer.prototype.transfer;\n\
    var evaluate = global.eval;\n\
    Object.defineProperty(global, '$262', {\n\
    value: {\n\
    global: global,\n\
    detachArrayBuffer: function (buffer) { apply(transfer, buffer, []); return null; },\n\
    evalScript: function (source) { return evaluate(source); },\n\
    },\n\
    writable: true,\n\
    enumerable: false,\n\
    configurable: true,\n\
    });\n\
    })(globalThis);\n";
/// Ends a module case. The compiler reads the goal from the tree, as `tsc` does,
/// so this is what makes a test with no `import` or `export` of its own a module.
/// It exports no name, so it cannot collide with one the test declares.
const MODULE_MARKER: &str = "\nexport {};\n";

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum OracleError {
    MissingDelimiter,
    UnterminatedFrontmatter,
    OversizeFrontmatter {
        bytes: usize,
    },
    Yaml(String),
    UnknownFlag(String),
    ConflictingFlags,
    UnknownNegativePhase(String),
    UnknownNegativeType(String),
    IncludeNotConfined {
        include: String,
    },
    MissingHarness {
        name: String,
    },
    ModeFailure(ModeFailure),
    Done(DoneFailure),
    ExpectationMismatch {
        expected: String,
        actual: String,
        /// What the throw said, when it said anything.
        message: String,
    },
    /// The runner could not observe the script at all. Always blocking.
    BlockedRun {
        detail: String,
    },
    /// Execution exhausted its fuel budget or exceeded the wall-clock deadline.
    TimedOut {
        detail: String,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FailureCause {
    Assertion,
    Blocked,
    Timeout,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ModeFailure {
    pub mode: ExecutionMode,
    pub cause: FailureCause,
    pub detail: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DoneFailure {
    Error(String),
    Duplicate,
    Missing,
    Late,
    EarlyExit,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ExecutionMode {
    Interpreter,
    Jit,
    Aot,
}

impl ExecutionMode {
    pub const ALL: [Self; 3] = [Self::Interpreter, Self::Jit, Self::Aot];

    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Interpreter => "interpreter",
            Self::Jit => "jit",
            Self::Aot => "aot",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Flag {
    OnlyStrict,
    NoStrict,
    Module,
    Raw,
    Async,
    Generated,
    CanBlockIsFalse,
    CanBlockIsTrue,
    NonDeterministic,
}

impl Flag {
    pub fn parse(name: &str) -> Result<Self, OracleError> {
        match name {
            "onlyStrict" => Ok(Self::OnlyStrict),
            "noStrict" => Ok(Self::NoStrict),
            "module" => Ok(Self::Module),
            "raw" => Ok(Self::Raw),
            "async" => Ok(Self::Async),
            "generated" => Ok(Self::Generated),
            "CanBlockIsFalse" => Ok(Self::CanBlockIsFalse),
            "CanBlockIsTrue" => Ok(Self::CanBlockIsTrue),
            "non-deterministic" => Ok(Self::NonDeterministic),
            other => Err(OracleError::UnknownFlag(other.to_owned())),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum NegativePhase {
    Parse,
    Resolution,
    Runtime,
}

impl NegativePhase {
    pub fn parse(name: &str) -> Result<Self, OracleError> {
        match name {
            "parse" => Ok(Self::Parse),
            "resolution" => Ok(Self::Resolution),
            "runtime" => Ok(Self::Runtime),
            other => Err(OracleError::UnknownNegativePhase(other.to_owned())),
        }
    }

    pub const fn is_early(self) -> bool {
        matches!(self, Self::Parse | Self::Resolution)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum NegativeType {
    SyntaxError,
    TypeError,
    ReferenceError,
    RangeError,
    UriError,
    EvalError,
    Test262Error,
}

impl NegativeType {
    pub fn parse(name: &str) -> Result<Self, OracleError> {
        match name {
            "SyntaxError" => Ok(Self::SyntaxError),
            "TypeError" => Ok(Self::TypeError),
            "ReferenceError" => Ok(Self::ReferenceError),
            "RangeError" => Ok(Self::RangeError),
            "URIError" => Ok(Self::UriError),
            "EvalError" => Ok(Self::EvalError),
            "Test262Error" => Ok(Self::Test262Error),
            other => Err(OracleError::UnknownNegativeType(other.to_owned())),
        }
    }

    pub const fn as_str(self) -> &'static str {
        match self {
            Self::SyntaxError => "SyntaxError",
            Self::TypeError => "TypeError",
            Self::ReferenceError => "ReferenceError",
            Self::RangeError => "RangeError",
            Self::UriError => "URIError",
            Self::EvalError => "EvalError",
            Self::Test262Error => "Test262Error",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Negative {
    pub phase: NegativePhase,
    pub error_type: NegativeType,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Frontmatter {
    pub description: Option<String>,
    pub info: Option<String>,
    pub esid: Option<String>,
    pub es5id: Option<String>,
    pub es6id: Option<String>,
    pub features: Vec<String>,
    pub flags: Vec<Flag>,
    pub includes: Vec<String>,
    pub locale: Vec<String>,
    pub author: Option<String>,
    pub negative: Option<Negative>,
}

impl Frontmatter {
    pub fn has(&self, flag: Flag) -> bool {
        self.flags.contains(&flag)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExtractedFrontmatter<'a> {
    pub yaml: &'a str,
    pub body: &'a str,
    pub close_end: usize,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParsedTest {
    pub source_bytes: Vec<u8>,
    pub yaml: String,
    pub frontmatter: Frontmatter,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SourceKind {
    ScriptNonStrict,
    ScriptStrict,
    Module,
    Raw,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExecutionVariant {
    pub kind: SourceKind,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum HarnessPlan {
    None,
    Canonical {
        files: Vec<ConfinedInclude>,
        async_done: bool,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ConfinedInclude {
    pub requested: String,
    pub confined: PathBuf,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExecutionPlan {
    pub variants: Vec<ExecutionVariant>,
    pub harness: HarnessPlan,
    pub negative: Option<Negative>,
    pub async_done: bool,
    /// The `[[CanBlock]]` of the agent that must run the test.
    pub can_block: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ComposedScript {
    pub bytes: Vec<u8>,
    pub test_offset: usize,
    pub kind: SourceKind,
    pub untouched: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HarnessSource {
    pub name: String,
    pub bytes: Vec<u8>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RunRequest {
    pub mode: ExecutionMode,
    pub variant: ExecutionVariant,
    pub script: ComposedScript,
    pub negative: Option<Negative>,
    pub async_done: bool,
    pub can_block: bool,
    pub deadline: Duration,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ThrownError {
    pub phase: NegativePhase,
    pub error_type: NegativeType,
    /// What the throw said. Never part of a verdict.
    pub message: String,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DoneEventKind {
    Success,
    Error,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DoneEvent {
    pub kind: DoneEventKind,
    pub at: Duration,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AsyncTrace {
    pub events: Vec<DoneEvent>,
    /// The stringified `$DONE` argument of the first Error event, when one
    /// was observed. [`judge_run`] matches its leading constructor name
    /// against a negative expectation's `type`, mirroring the completed-run
    /// comparison.
    pub failure_value: Option<String>,
    pub exited_at: Option<Duration>,
    pub deadline: Duration,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RunOutcome {
    Completed {
        thrown: Option<ThrownError>,
    },
    Async(AsyncTrace),
    /// No verdict-shaped observation was produced. This blocks the
    /// obligation; it can never judge as a pass.
    Blocked {
        detail: String,
    },
    /// Execution exhausted its fuel budget or exceeded the wall-clock deadline.
    TimedOut {
        detail: String,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AllModesReport {
    pub modes: Vec<ExecutionMode>,
}

pub trait Test262Runner {
    fn run(&self, request: &RunRequest) -> RunOutcome;
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct FrontmatterYaml {
    #[serde(default)]
    description: Option<String>,
    #[serde(default)]
    info: Option<String>,
    #[serde(default)]
    esid: Option<String>,
    #[serde(default)]
    es5id: Option<String>,
    #[serde(default)]
    es6id: Option<String>,
    #[serde(default)]
    features: Vec<String>,
    #[serde(default)]
    flags: Vec<String>,
    #[serde(default)]
    includes: Vec<String>,
    #[serde(default)]
    locale: Vec<String>,
    #[serde(default)]
    author: Option<String>,
    #[serde(default)]
    negative: Option<NegativeYaml>,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct NegativeYaml {
    phase: String,
    #[serde(rename = "type")]
    error_type: String,
}

fn yaml_options() -> serde_saphyr::Options {
    serde_saphyr::options! {
        duplicate_keys: serde_saphyr::DuplicateKeyPolicy::Error,
        merge_keys: serde_saphyr::MergeKeyPolicy::Error,
        budget: serde_saphyr::budget! {
            max_reader_input_bytes: Some(MAX_FRONTMATTER_BYTES),
            max_events: 8_192,
            max_aliases: 0,
            max_anchors: 0,
            max_depth: 16,
            max_inclusion_depth: 0,
            max_documents: 1,
            max_nodes: 1_024,
            max_total_scalar_bytes: MAX_FRONTMATTER_BYTES,
            max_merge_keys: 0,
        },
    }
}

pub fn extract_frontmatter(source: &str) -> Result<ExtractedFrontmatter<'_>, OracleError> {
    let open = source
        .find(FRONTMATTER_OPEN)
        .ok_or(OracleError::MissingDelimiter)?;
    let yaml_start = open + FRONTMATTER_OPEN.len();
    let relative_close = source[yaml_start..]
        .find(FRONTMATTER_CLOSE)
        .ok_or(OracleError::UnterminatedFrontmatter)?;
    let yaml_end = yaml_start + relative_close;
    let close_end = yaml_end + FRONTMATTER_CLOSE.len();
    let yaml = source[yaml_start..yaml_end].trim();
    if yaml.len() > MAX_FRONTMATTER_BYTES {
        return Err(OracleError::OversizeFrontmatter { bytes: yaml.len() });
    }
    Ok(ExtractedFrontmatter {
        yaml,
        body: &source[close_end..],
        close_end,
    })
}

pub fn parse_frontmatter_yaml(yaml: &str) -> Result<Frontmatter, OracleError> {
    if yaml.len() > MAX_FRONTMATTER_BYTES {
        return Err(OracleError::OversizeFrontmatter { bytes: yaml.len() });
    }
    let raw: FrontmatterYaml = serde_saphyr::from_str_with_options(yaml, yaml_options())
        .map_err(|error| OracleError::Yaml(error.to_string()))?;
    let mut flags = Vec::with_capacity(raw.flags.len());
    for flag in &raw.flags {
        flags.push(Flag::parse(flag)?);
    }
    let negative = match raw.negative {
        Some(value) => Some(Negative {
            phase: NegativePhase::parse(&value.phase)?,
            error_type: NegativeType::parse(&value.error_type)?,
        }),
        None => None,
    };
    Ok(Frontmatter {
        description: raw.description,
        info: raw.info,
        esid: raw.esid,
        es5id: raw.es5id,
        es6id: raw.es6id,
        features: raw.features,
        flags,
        includes: raw.includes,
        locale: raw.locale,
        author: raw.author,
        negative,
    })
}

pub fn parse_test(source: &str) -> Result<ParsedTest, OracleError> {
    let extracted = extract_frontmatter(source)?;
    let frontmatter = parse_frontmatter_yaml(extracted.yaml)?;
    Ok(ParsedTest {
        source_bytes: source.as_bytes().to_vec(),
        yaml: extracted.yaml.to_owned(),
        frontmatter,
    })
}

pub fn confine_include(harness_root: &Path, include: &str) -> Result<ConfinedInclude, OracleError> {
    if include.is_empty()
        || include.contains("..")
        || include.contains('\\')
        || include.contains('\0')
    {
        return Err(OracleError::IncludeNotConfined {
            include: include.to_owned(),
        });
    }
    let relative = Path::new(include);
    if relative.is_absolute() {
        return Err(OracleError::IncludeNotConfined {
            include: include.to_owned(),
        });
    }
    for component in relative.components() {
        match component {
            Component::Normal(_) | Component::CurDir => {}
            Component::Prefix(_) | Component::RootDir | Component::ParentDir => {
                return Err(OracleError::IncludeNotConfined {
                    include: include.to_owned(),
                });
            }
        }
    }
    Ok(ConfinedInclude {
        requested: include.to_owned(),
        confined: harness_root.join(relative),
    })
}

fn flags_conflict(flags: &[Flag]) -> bool {
    flags.contains(&Flag::OnlyStrict) && flags.contains(&Flag::NoStrict)
}

pub fn plan_execution(
    frontmatter: &Frontmatter,
    harness_root: &Path,
) -> Result<ExecutionPlan, OracleError> {
    if flags_conflict(&frontmatter.flags) {
        return Err(OracleError::ConflictingFlags);
    }
    let raw = frontmatter.has(Flag::Raw);
    let module = frontmatter.has(Flag::Module);
    let only_strict = frontmatter.has(Flag::OnlyStrict);
    let no_strict = frontmatter.has(Flag::NoStrict);
    let async_done = frontmatter.has(Flag::Async);
    if raw && (module || only_strict) {
        return Err(OracleError::ConflictingFlags);
    }

    let variants = if raw {
        vec![ExecutionVariant {
            kind: SourceKind::Raw,
        }]
    } else if module {
        vec![ExecutionVariant {
            kind: SourceKind::Module,
        }]
    } else if only_strict {
        vec![ExecutionVariant {
            kind: SourceKind::ScriptStrict,
        }]
    } else if no_strict {
        vec![ExecutionVariant {
            kind: SourceKind::ScriptNonStrict,
        }]
    } else {
        vec![
            ExecutionVariant {
                kind: SourceKind::ScriptNonStrict,
            },
            ExecutionVariant {
                kind: SourceKind::ScriptStrict,
            },
        ]
    };

    let harness = if raw {
        HarnessPlan::None
    } else {
        let mut files = Vec::new();
        files.push(confine_include(harness_root, HARNESS_ASSERT)?);
        files.push(confine_include(harness_root, HARNESS_STA)?);
        if async_done {
            files.push(confine_include(harness_root, HARNESS_DONE)?);
        }
        for include in &frontmatter.includes {
            if include == HARNESS_ASSERT || include == HARNESS_STA || include == HARNESS_DONE {
                continue;
            }
            files.push(confine_include(harness_root, include)?);
        }
        HarnessPlan::Canonical { files, async_done }
    };

    Ok(ExecutionPlan {
        variants,
        harness,
        negative: frontmatter.negative.clone(),
        async_done,
        can_block: !frontmatter.has(Flag::CanBlockIsFalse),
    })
}

pub fn compose_script(
    parsed: &ParsedTest,
    plan: &ExecutionPlan,
    variant: &ExecutionVariant,
    harness_sources: &[HarnessSource],
) -> Result<ComposedScript, OracleError> {
    if variant.kind == SourceKind::Raw {
        return Ok(ComposedScript {
            bytes: parsed.source_bytes.clone(),
            test_offset: 0,
            kind: variant.kind,
            untouched: true,
        });
    }

    // `INTERPRETING.md`: the directive is the initial character sequence of the
    // file and precedes every other text modification, so it leads the harness.
    let mut bytes = Vec::new();
    if variant.kind == SourceKind::ScriptStrict {
        bytes.extend_from_slice(STRICT_PREFIX.as_bytes());
    }
    let early = plan
        .negative
        .as_ref()
        .is_some_and(|negative| negative.phase.is_early());
    if !early && let HarnessPlan::Canonical { files, .. } = &plan.harness {
        bytes.extend_from_slice(HOST_PRELUDE.as_bytes());
        for file in files {
            let source = harness_sources
                .iter()
                .find(|source| source.name == file.requested)
                .map(|source| source.bytes.as_slice())
                .ok_or_else(|| OracleError::MissingHarness {
                    name: file.requested.clone(),
                })?;
            bytes.extend_from_slice(source);
            if !source.ends_with(b"\n") {
                bytes.push(b'\n');
            }
        }
    }
    let test_offset = bytes.len();
    bytes.extend_from_slice(&parsed.source_bytes);
    if variant.kind == SourceKind::Module {
        bytes.extend_from_slice(MODULE_MARKER.as_bytes());
    }
    let untouched = bytes.len() == parsed.source_bytes.len();
    Ok(ComposedScript {
        bytes,
        test_offset,
        kind: variant.kind,
        untouched,
    })
}

pub fn judge_done(trace: &AsyncTrace) -> Result<(), DoneFailure> {
    if let Some(exited_at) = trace.exited_at
        && trace.events.is_empty()
        && exited_at <= trace.deadline
    {
        return Err(DoneFailure::EarlyExit);
    }
    match trace.events.as_slice() {
        [] => Err(DoneFailure::Missing),
        [first, rest @ ..] => {
            if first.at > trace.deadline {
                return Err(DoneFailure::Late);
            }
            if !rest.is_empty() {
                return Err(DoneFailure::Duplicate);
            }
            match first.kind {
                DoneEventKind::Error => Err(DoneFailure::Error(
                    trace.failure_value.clone().unwrap_or_default(),
                )),
                DoneEventKind::Success => Ok(()),
            }
        }
    }
}

#[must_use]
pub const fn failure_cause(error: &OracleError) -> FailureCause {
    match error {
        OracleError::TimedOut { .. } | OracleError::Done(DoneFailure::Late) => {
            FailureCause::Timeout
        }
        OracleError::BlockedRun { .. } => FailureCause::Blocked,
        _ => FailureCause::Assertion,
    }
}

fn failure_detail(error: &OracleError) -> String {
    match error {
        OracleError::ExpectationMismatch {
            expected,
            actual,
            message,
        } if message.is_empty() => format!("expected {expected}, got {actual}"),
        OracleError::ExpectationMismatch {
            expected,
            actual,
            message,
        } => format!("expected {expected}, got {actual}: {message}"),
        OracleError::Done(DoneFailure::Error(value)) if value.is_empty() => {
            "Done(Error)".to_owned()
        }
        OracleError::Done(DoneFailure::Error(value)) => format!("Done(Error): {value}"),
        OracleError::TimedOut { detail } | OracleError::BlockedRun { detail } => detail.clone(),
        other => format!("{other:?}"),
    }
}

/// The first diagnostic of a rejected parse, which is what the parser objected to.
fn parse_message(diagnostics: &[Diagnostic]) -> String {
    diagnostics
        .first()
        .map(|diagnostic| format!("{} {}", diagnostic.code().as_str(), diagnostic.message()))
        .unwrap_or_default()
}

pub fn judge_run(request: &RunRequest, outcome: &RunOutcome) -> Result<(), OracleError> {
    match outcome {
        RunOutcome::Async(trace) => {
            if !request.async_done {
                return Err(OracleError::ExpectationMismatch {
                    expected: "non-async".to_owned(),
                    actual: "async".to_owned(),
                    message: String::new(),
                });
            }
            match judge_done(trace) {
                Ok(()) => match &request.negative {
                    None => Ok(()),
                    Some(expected) => Err(OracleError::ExpectationMismatch {
                        expected: format!("{:?}/{}", expected.phase, expected.error_type.as_str()),
                        actual: "async completion".to_owned(),
                        message: String::new(),
                    }),
                },
                Err(error @ DoneFailure::Error(_)) => match &request.negative {
                    None => Err(OracleError::Done(error)),
                    Some(expected) => {
                        // The failure surfaced through the async completion
                        // callback after the body ran, so it is a runtime
                        // throw by construction. Per the Test262
                        // INTERPRETING rule the negative `type` must match
                        // the constructor named by the stringified argument
                        // exactly.
                        let actual_type = async_failure_type(trace);
                        if expected.phase == NegativePhase::Runtime
                            && actual_type == Some(expected.error_type)
                        {
                            Ok(())
                        } else {
                            Err(OracleError::ExpectationMismatch {
                                expected: format!(
                                    "{:?}/{}",
                                    expected.phase,
                                    expected.error_type.as_str()
                                ),
                                actual: match actual_type {
                                    Some(actual_type) => {
                                        format!("Runtime/{}", actual_type.as_str())
                                    }
                                    None => format!(
                                        "Runtime/{}",
                                        trace.failure_value.as_deref().unwrap_or_default()
                                    ),
                                },
                                message: trace.failure_value.clone().unwrap_or_default(),
                            })
                        }
                    }
                },
                Err(other) => Err(OracleError::Done(other)),
            }
        }
        RunOutcome::Completed { thrown } => match (&request.negative, thrown) {
            (None, None) => {
                if request.async_done {
                    Err(OracleError::Done(DoneFailure::Missing))
                } else {
                    Ok(())
                }
            }
            (Some(expected), Some(actual)) => {
                if expected.phase == actual.phase && expected.error_type == actual.error_type {
                    Ok(())
                } else {
                    Err(OracleError::ExpectationMismatch {
                        expected: format!("{:?}/{}", expected.phase, expected.error_type.as_str()),
                        actual: format!("{:?}/{}", actual.phase, actual.error_type.as_str()),
                        message: actual.message.clone(),
                    })
                }
            }
            (Some(expected), None) => Err(OracleError::ExpectationMismatch {
                expected: format!("{:?}/{}", expected.phase, expected.error_type.as_str()),
                actual: "completed".to_owned(),
                message: if expected.phase == NegativePhase::Parse {
                    "expected parse-phase error was not reported; body was not run".to_owned()
                } else {
                    String::new()
                },
            }),
            (None, Some(actual)) => Err(OracleError::ExpectationMismatch {
                expected: "success".to_owned(),
                actual: format!("{:?}/{}", actual.phase, actual.error_type.as_str()),
                message: actual.message.clone(),
            }),
        },
        RunOutcome::Blocked { detail } => Err(OracleError::BlockedRun {
            detail: detail.clone(),
        }),
        RunOutcome::TimedOut { detail } => Err(OracleError::TimedOut {
            detail: detail.clone(),
        }),
    }
}

/// Resolves the negative type named by the first async-failure value.
///
/// The harnesses stringify a `$DONE` argument as `<Constructor>: <message>`;
/// per the Test262 INTERPRETING rule the negative `type` names the throw's
/// constructor exactly. A value with no leading known constructor names no
/// negative type and can never satisfy an expectation.
#[must_use]
fn async_failure_type(trace: &AsyncTrace) -> Option<NegativeType> {
    let value = trace.failure_value.as_deref()?;
    NegativeType::parse(value.split(':').next()?.trim()).ok()
}

pub fn evaluate_in_all_modes<R: Test262Runner>(
    runner: &R,
    parsed: &ParsedTest,
    plan: &ExecutionPlan,
    harness_sources: &[HarnessSource],
    deadline: Duration,
) -> Result<AllModesReport, OracleError> {
    for mode in ExecutionMode::ALL {
        for variant in &plan.variants {
            let script = compose_script(parsed, plan, variant, harness_sources)?;
            let request = RunRequest {
                mode,
                variant: variant.clone(),
                script,
                negative: plan.negative.clone(),
                async_done: plan.async_done,
                can_block: plan.can_block,
                deadline,
            };
            let outcome = runner.run(&request);
            if let Err(error) = judge_run(&request, &outcome) {
                return Err(OracleError::ModeFailure(ModeFailure {
                    mode,
                    cause: failure_cause(&error),
                    detail: failure_detail(&error),
                }));
            }
        }
    }
    Ok(AllModesReport {
        modes: ExecutionMode::ALL.to_vec(),
    })
}

/// Returns the production runner for `mode`.
/// All three execution modes run in-process: the interpreter through
/// `bamts_runtime::run`, JIT through `compile_jit` + `run_linked_program`,
/// and AOT through `compile_aot` + `link_aot_in_process` +
/// `run_linked_program`. The runner dispatches internally on `request.mode`,
/// so one runner serves every mode.
pub fn backend_runner(
    _mode: ExecutionMode,
    scratch: impl Into<PathBuf>,
) -> Result<InterpreterRunner, &'static str> {
    Ok(InterpreterRunner::new(scratch))
}

/// Evaluates one test262 obligation in a single mode (the mode named by the
/// obligation key), running every declared variant and judging each against
/// the frontmatter expectation. Returns `Ok(())` when every variant passes,
/// or the first `OracleError` failure.
pub fn evaluate_in_mode<R: Test262Runner>(
    runner: &R,
    mode: ExecutionMode,
    parsed: &ParsedTest,
    plan: &ExecutionPlan,
    harness_sources: &[HarnessSource],
    deadline: Duration,
) -> Result<AllModesReport, OracleError> {
    for variant in &plan.variants {
        let script = compose_script(parsed, plan, variant, harness_sources)?;
        let request = RunRequest {
            mode,
            variant: variant.clone(),
            script,
            negative: plan.negative.clone(),
            async_done: plan.async_done,
            can_block: plan.can_block,
            deadline,
        };
        let outcome = runner.run(&request);
        if let Err(error) = judge_run(&request, &outcome) {
            return Err(OracleError::ModeFailure(ModeFailure {
                mode,
                cause: failure_cause(&error),
                detail: failure_detail(&error),
            }));
        }
    }
    Ok(AllModesReport { modes: vec![mode] })
}

mod runner;
pub use runner::*;

#[cfg(test)]
pub mod tests;
