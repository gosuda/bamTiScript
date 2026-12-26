use super::*;

/// The production Test262 runner: in-process execution for all three modes.
///
/// One [`RunRequest`] becomes one engine run. The composed script is
/// materialized verbatim under `scratch`, compiled through the public `bamts`
/// facade, and executed by the backend selected by `request.mode`:
///
/// - **Interpreter** — `bamts_runtime::run` (the register interpreter).
/// - **JIT** — `bamts_codegen::compile_jit` finalizes native entries, then
///   `bamts_runtime::run_linked_program` executes them through the shared
///   `NativeOps` dispatch.
/// - **AOT** — `bamts_codegen::compile_aot` emits a relocatable object,
///   `link_aot_in_process` maps it into W^X memory and resolves helper
///   relocations against live `bamts_*` exports, then
///   `run_linked_program` executes the real compiled native entries.
///
/// Fuel is derived from the request deadline for all modes.
///
/// Classification is exactly what this boundary can observe:
///
/// - compile diagnostics in the lexical (`BAMTS-L`) or parser (`BAMTS-P`)
///   code families are a parse-phase `SyntaxError`;
/// - a runtime [`ThrowOrigin`] that names a native error class reports that
///   class;
/// - a guest-thrown value (`ThrowOrigin::Bytecode`) has no observable
///   constructor through the public runtime boundary, so the outcome is
///   [`RunOutcome::Blocked`] rather than a guessed type. The block can never
///   judge as a pass;
/// - exhausted fuel or a failed engine pipeline is likewise
///   [`RunOutcome::Blocked`]: no observation was made, so none is reported.
#[derive(Debug)]
pub struct InterpreterRunner {
    scratch: PathBuf,
    composed: AtomicU64,
    origin: Option<PathBuf>,
}

/// Removes a materialized case on every exit path, including early `?`-less
/// classification returns and panics.
struct MaterializedCase(PathBuf);

impl Drop for MaterializedCase {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// Copies the `_FIXTURE` files beside a test, which it imports by relative path.
fn copy_fixtures(from: &Path, to: &Path) -> std::io::Result<()> {
    for entry in fs::read_dir(from)? {
        let entry = entry?;
        let name = entry.file_name();
        if name.to_string_lossy().contains(FIXTURE_MARKER) && entry.file_type()?.is_file() {
            fs::copy(entry.path(), to.join(name))?;
        }
    }
    Ok(())
}

impl InterpreterRunner {
    /// Creates a runner that materializes composed scripts under `scratch`.
    ///
    /// The directory is created on demand; the caller owns its lifetime.
    #[must_use]
    pub fn new(scratch: impl Into<PathBuf>) -> Self {
        Self {
            scratch: scratch.into(),
            composed: AtomicU64::new(0),
            origin: None,
        }
    }

    /// Materializes each composed script as `test_file` would be found: under
    /// its name, beside copies of its fixtures. Relative imports then resolve,
    /// including a module test that imports itself.
    #[must_use]
    pub fn for_test_file(mut self, test_file: impl Into<PathBuf>) -> Self {
        self.origin = Some(test_file.into());
        self
    }

    fn materialize(&self, request: &RunRequest, directory: &Path) -> std::io::Result<PathBuf> {
        fs::create_dir_all(directory)?;
        let origin = self.origin.as_deref();
        if let Some(parent) = origin.and_then(Path::parent)
            && request
                .script
                .bytes
                .windows(FIXTURE_MARKER.len())
                .any(|window| window == FIXTURE_MARKER.as_bytes())
        {
            copy_fixtures(parent, directory)?;
        }
        let name = origin
            .and_then(Path::file_name)
            .map_or_else(|| "composed.js".into(), std::ffi::OsStr::to_os_string);
        let script = directory.join(name);
        fs::write(&script, &request.script.bytes)?;
        Ok(script)
    }
}

impl Test262Runner for InterpreterRunner {
    fn run(&self, request: &RunRequest) -> RunOutcome {
        if let Err(error) = fs::create_dir_all(&self.scratch) {
            return RunOutcome::Blocked {
                detail: format!(
                    "could not create scratch directory `{}`: {error}",
                    self.scratch.display()
                ),
            };
        }
        let unique = self.composed.fetch_add(1, Ordering::Relaxed);
        let case = MaterializedCase(
            self.scratch
                .join(format!("case-{}-{unique}", std::process::id())),
        );
        let script = match self.materialize(request, &case.0) {
            Ok(script) => script,
            Err(error) => {
                return RunOutcome::Blocked {
                    detail: format!(
                        "could not materialize composed script in `{}`: {error}",
                        case.0.display()
                    ),
                };
            }
        };

        let lints = conformance_lints();
        let cancel = CancellationToken::new();
        let script_entry = request.script.kind != SourceKind::Module;
        let fallback_root = script
            .parent()
            .map(Path::to_path_buf)
            .unwrap_or_else(|| PathBuf::from("/"));
        let resolved = match bamts::resolve_project_with_cancel(&script, fallback_root, &cancel) {
            Ok(resolved) => resolved,
            Err(bamts::Error::ProgramLoad(error)) => {
                if let Some(outcome) = resolution_load_outcome(&error) {
                    return outcome;
                }
                return RunOutcome::Blocked {
                    detail: format!("compile pipeline failed: {error}"),
                };
            }
            Err(error) => {
                return RunOutcome::Blocked {
                    detail: format!("compile pipeline failed: {error}"),
                };
            }
        };
        let frontend = match compile_program_frontend_with_cancel(
            &resolved.program,
            FrontendMode::Check,
            &lints,
            &cancel,
        ) {
            Ok(frontend) => frontend,
            Err(error) => {
                return RunOutcome::Blocked {
                    detail: format!("compile pipeline failed: {error}"),
                };
            }
        };
        let blocking = bamts::run_blocking_diagnostics(&resolved.program, &frontend, script_entry);
        if !blocking.is_empty() {
            return parse_phase_outcome(&blocking);
        }
        let executable = match lower_program_with_cancel(
            &resolved.program,
            &frontend,
            LowerOptions {
                javascript_compatibility: true,
                script_entry,
            },
            &cancel,
        ) {
            Ok(executable) => executable,
            Err(error) => {
                if let Some(outcome) = resolution_lower_outcome(&error) {
                    return outcome;
                }
                return RunOutcome::Blocked {
                    detail: format!("compile pipeline failed: {error}"),
                };
            }
        };
        if request
            .negative
            .as_ref()
            .is_some_and(|negative| negative.phase == NegativePhase::Parse)
        {
            return RunOutcome::Completed { thrown: None };
        }

        let limits = bamts_runtime::Limits {
            agent_can_suspend: request.can_block,
            ..interpreter_fuel(request.deadline)
        };
        let started = Instant::now();
        let mut host = bamts_node::NodeHost::new();
        // Local time needs a zone, and test262 accepts any of them.
        host.set_env("TZ", "UTC");
        // Dynamic `Function(...)` synthesis needs a compile provider; the
        // facade's ScriptCompiler is the same one `bamts::run_program` uses.
        host.set_script_compiler(Box::new(bamts::ScriptCompiler));
        let result: Result<(), bamts_runtime::RuntimeError> = match request.mode {
            ExecutionMode::Interpreter => {
                bamts_runtime::run(executable.wire(), &mut host, &limits).map(|_| ())
            }
            ExecutionMode::Jit => {
                let jit_program = match bamts_codegen::compile_jit(executable.wire()) {
                    Ok(program) => program,
                    Err(error) => {
                        return RunOutcome::Blocked {
                            detail: format!("JIT compilation failed: {error}"),
                        };
                    }
                };
                run_linked_program_tiered(
                    executable.wire(),
                    &jit_program,
                    &mut host,
                    &limits,
                    WarmupPolicy::STRESS,
                    CancellationToken::new(),
                )
                .map(|(outcome, _)| outcome.map(|_| ()))
                .unwrap_or_else(Err)
                .map_err(|native_error| match native_error {
                    bamts_runtime::NativeError::Runtime(runtime_error) => runtime_error,
                    other => synthetic_runtime_error(other),
                })
            }
            ExecutionMode::Aot => {
                // Compile to a relocatable object for the host target.
                let target = match bamts_codegen::host_target() {
                    Ok(t) => t,
                    Err(error) => {
                        return RunOutcome::Blocked {
                            detail: format!("aot: unsupported host target: {error}"),
                        };
                    }
                };
                let aot_object = match bamts_codegen::compile_aot(executable.wire(), target) {
                    Ok(obj) => obj,
                    Err(error) => {
                        return RunOutcome::Blocked {
                            detail: format!("aot: unsupported {error}"),
                        };
                    }
                };
                // Link the object in-process: parse ELF, map W^X memory,
                // resolve helper relocations, produce a real NativeEntryTable.
                let linked =
                    match bamts_codegen::link_aot_in_process(&aot_object, executable.wire()) {
                        Ok(prog) => prog,
                        Err(error) => {
                            return RunOutcome::Blocked {
                                detail: format!("aot: load failed: {error}"),
                            };
                        }
                    };
                run_linked_program(executable.wire(), &linked, &mut host, &limits)
                    .map(|_| ())
                    .map_err(|native_error| match native_error {
                        bamts_runtime::NativeError::Runtime(runtime_error) => runtime_error,
                        other => synthetic_runtime_error(other),
                    })
            }
        };
        let elapsed = started.elapsed();
        match result {
            Ok(_) if request.async_done => RunOutcome::Async(observed_done_trace(
                host.stdout(),
                host.stderr(),
                elapsed,
                request.deadline,
            )),
            Ok(_) => RunOutcome::Completed { thrown: None },
            Err(error) => observed_failure(&error, request.deadline),
        }
    }
}

/// Constructs a `RuntimeError` that wraps a non-runtime `NativeError` so the
/// JIT path can route every failure through the shared `observed_failure`
/// classifier. The error kind is `FuelExhausted` when the native backend
/// reported cancellation, otherwise `InvalidVerifiedProgram` — both are
/// shapes `observed_failure` maps to `RunOutcome::Blocked`.
fn synthetic_runtime_error(error: bamts_runtime::NativeError) -> bamts_runtime::RuntimeError {
    let kind = match &error {
        bamts_runtime::NativeError::Cancelled => RuntimeErrorKind::FuelExhausted { limit: 0 },
        _ => RuntimeErrorKind::InvalidVerifiedProgram {
            module: bamts_bytecode::ModuleId::new(0),
            instruction: bamts_bytecode::Instruction::Halt,
        },
    };
    bamts_runtime::RuntimeError {
        kind,
        function: bamts_bytecode::FunctionId::new(0),
        pc: bamts_bytecode::Pc::new(0),
        source: bamts_runtime::RuntimeSource {
            function_name: None,
            instruction: bamts_bytecode::Instruction::Halt,
        },
    }
}

/// Classifies compile diagnostics into a thrown parse error, or blocks when
/// the diagnostics are not parse-shaped.
///
/// Only the lexical (`BAMTS-L`) and parser (`BAMTS-P`) code families are
/// JavaScript parse errors. Any other diagnostic means the oracle pipeline
/// rejected source that Test262 considers valid, which is an observation
/// failure and never a Test262 verdict.
/// The lints a conformance run compiles under. A lint is project policy, so
/// one must not refuse a program the language allows.
fn conformance_lints() -> LintTable {
    let mut lints = LintTable::new(LintProfile::Default);
    lints
        .apply_cli([LintOverride::new("no-with", LintLevel::Allow, "test262")])
        .expect("the default profile forbids no rule");
    lints
}

fn parse_phase_outcome(diagnostics: &[Diagnostic]) -> RunOutcome {
    let parse_shaped = diagnostics.iter().any(|diagnostic| {
        let code = diagnostic.code().as_str();
        code.starts_with("BAMTS-L") || code.starts_with("BAMTS-P")
    });
    if parse_shaped {
        return RunOutcome::Completed {
            thrown: Some(ThrownError {
                phase: NegativePhase::Parse,
                error_type: NegativeType::SyntaxError,
                message: parse_message(diagnostics),
            }),
        };
    }
    let codes = diagnostics
        .iter()
        .map(|diagnostic| diagnostic.code().as_str())
        .collect::<Vec<_>>()
        .join(", ");
    RunOutcome::Blocked {
        detail: format!(
            "compile produced {} non-parse diagnostic(s): {codes}",
            diagnostics.len()
        ),
    }
}
fn resolution_load_outcome(error: &ProgramLoadError) -> Option<RunOutcome> {
    let static_edge = match error {
        ProgramLoadError::InvalidSpecifier { diagnostic, .. }
        | ProgramLoadError::InvalidPackage { diagnostic, .. }
        | ProgramLoadError::UnresolvedModule(diagnostic) => {
            diagnostic.kind() == ModuleEdgeKind::StaticRuntime
        }
        ProgramLoadError::IllFormedModuleSpecifier { .. } => false,
        _ => false,
    };
    static_edge.then(|| RunOutcome::Completed {
        thrown: Some(ThrownError {
            phase: NegativePhase::Resolution,
            error_type: NegativeType::SyntaxError,
            message: format!("{error}"),
        }),
    })
}
pub(crate) fn resolution_lower_outcome(error: &ProgramLowerError) -> Option<RunOutcome> {
    let link = matches!(
        error.kind,
        ProgramLowerErrorKind::InvalidModuleName
            | ProgramLowerErrorKind::MissingRuntimeEdge { .. }
            | ProgramLowerErrorKind::ConflictingRuntimeEdge { .. }
    ) || matches!(
        &error.kind,
        ProgramLowerErrorKind::Link(inner)
            if matches!(
                inner.kind,
                bamts_bytecode::ProgramVerifyErrorKind::DuplicateExport { .. }
                    | bamts_bytecode::ProgramVerifyErrorKind::MissingImportedExport { .. }
                    | bamts_bytecode::ProgramVerifyErrorKind::MissingIndirectExport { .. }
                    | bamts_bytecode::ProgramVerifyErrorKind::IndirectExportCycle { .. }
            )
    );
    link.then(|| RunOutcome::Completed {
        thrown: Some(ThrownError {
            phase: NegativePhase::Resolution,
            error_type: NegativeType::SyntaxError,
            message: format!("{error}"),
        }),
    })
}

/// Maps an engine throw origin (and, for guest-thrown values, the resolved
/// constructor name) onto the Test262 negative type it names.
///
/// Engine-originated throws (`TypeError`, `RangeError`, `ReferenceError`,
/// `UriError`) name their constructor in the [`ThrowOrigin`] variant.
/// Guest-thrown values ([`ThrowOrigin::Bytecode`]) carry a resolved
/// `constructor_name` that the runtime boundary extracts by walking the
/// thrown value's prototype chain to a builtin error constructor or a
/// user-defined class name. Per the test262 INTERPRETING.md rule, the
/// negative `type` must match the constructor's name exactly.
#[must_use]
fn classify_thrown(
    origin: ThrowOrigin,
    constructor_name: Option<&EcmaString>,
) -> Option<NegativeType> {
    match origin {
        ThrowOrigin::TypeError { .. } => Some(NegativeType::TypeError),
        ThrowOrigin::RangeError { .. } => Some(NegativeType::RangeError),
        ThrowOrigin::ReferenceError { .. } => Some(NegativeType::ReferenceError),
        ThrowOrigin::UriError { .. } => Some(NegativeType::UriError),
        ThrowOrigin::Bytecode => {
            let name = constructor_name?.to_utf8_lossy();
            NegativeType::parse(&name).ok()
        }
    }
}

/// Classifies an engine failure into a thrown runtime error or a block.
fn observed_failure(error: &bamts_runtime::RuntimeError, deadline: Duration) -> RunOutcome {
    match &error.kind {
        RuntimeErrorKind::UncaughtThrow {
            origin,
            constructor_name,
            message,
            ..
        } => match classify_thrown(*origin, constructor_name.as_ref()) {
            Some(error_type) => RunOutcome::Completed {
                thrown: Some(ThrownError {
                    phase: NegativePhase::Runtime,
                    error_type,
                    message: message
                        .as_ref()
                        .map_or_else(|| format!("{origin:?}"), EcmaString::to_utf8_lossy),
                }),
            },
            None => {
                let site = error
                    .source
                    .function_name
                    .as_ref()
                    .map_or_else(|| "<anonymous>".to_owned(), |name| name.to_utf8_lossy());
                let constructor = constructor_name
                    .as_ref()
                    .map(|name| format!(" (constructor: {})", name.to_utf8_lossy()))
                    .unwrap_or_default();
                RunOutcome::Blocked {
                    detail: format!(
                        "guest threw a value whose constructor does not \
                             map to a Test262 negative type{constructor} (throw site: {site})"
                    ),
                }
            }
        },
        RuntimeErrorKind::FuelExhausted { .. } => RunOutcome::TimedOut {
            detail: format!("fuel exhausted within the {deadline:?} deadline"),
        },
        _ => RunOutcome::Blocked {
            detail: format!("runtime failed without a throw: {error}"),
        },
    }
}

/// Converts a wall-clock deadline into deterministic interpreter fuel.
///
/// The interpreter has no preemption, so fuel checked at instruction
/// boundaries is the deadline's deterministic proxy, matching the corpus
/// runner's budget.
#[must_use]
fn interpreter_fuel(deadline: Duration) -> bamts_runtime::Limits {
    const FUEL_PER_MILLISECOND: u64 = 10_000;
    let milliseconds = u64::try_from(deadline.as_millis())
        .unwrap_or(u64::MAX)
        .max(1);
    bamts_runtime::Limits {
        fuel: milliseconds.saturating_mul(FUEL_PER_MILLISECOND),
        ..bamts_runtime::Limits::default()
    }
}

/// Observes completion markers in the captured host output.
///
/// The canonical Test262 `doneprintHandle.js` prints
/// `Test262:AsyncTestComplete` (success) or `Test262:AsyncTestFailure:…`
/// (error) via the global `print` function.  The internal test harness
/// additionally emits `$DONE()` / `$DONE(…)` through `console.log`.
/// Both marker families are recognised so production and fixture flows
/// share the same judge path.
/// The stringified argument of the first failure marker is captured on the
/// trace so `judge_run` can match it against a negative expectation.
#[must_use]
pub(crate) fn observed_done_trace(
    stdout: &[u8],
    stderr: &[u8],
    elapsed: Duration,
    deadline: Duration,
) -> AsyncTrace {
    let mut events = Vec::new();
    let mut failure_value = None;
    for stream in [stdout, stderr] {
        let mut cursor = 0;
        loop {
            let (at, kind, value) =
                if let Some(found) = find_marker(&stream[cursor..], COMPLETE_MARKER) {
                    (cursor + found, DoneEventKind::Success, None)
                } else if let Some(found) = find_marker(&stream[cursor..], FAILURE_MARKER) {
                    let at = cursor + found;
                    let rest = failure_marker_value(&stream[at + FAILURE_MARKER.len()..]);
                    (at, DoneEventKind::Error, Some(rest))
                } else if let Some(found) = find_marker(&stream[cursor..], MARKER_OPEN) {
                    let at = cursor + found;
                    let after = at + MARKER_OPEN.len();
                    if stream.get(after) == Some(&b')') {
                        (at, DoneEventKind::Success, None)
                    } else {
                        let rest = failure_marker_value(&stream[after..]);
                        (at, DoneEventKind::Error, Some(rest))
                    }
                } else {
                    break;
                };
            if kind == DoneEventKind::Error && failure_value.is_none() {
                failure_value = value;
            }
            events.push(DoneEvent { kind, at: elapsed });
            cursor = at + 1;
        }
    }
    AsyncTrace {
        events,
        failure_value,
        exited_at: Some(elapsed),
        deadline,
    }
}

/// The `$DONE(` invocation prefix used by the internal test harness.
const MARKER_OPEN: &[u8] = b"$DONE(";

/// Canonical Test262 async-completion marker (success).
const COMPLETE_MARKER: &[u8] = b"Test262:AsyncTestComplete";

/// Canonical Test262 async-completion marker (failure).
const FAILURE_MARKER: &[u8] = b"Test262:AsyncTestFailure";

fn find_marker(haystack: &[u8], needle: &[u8]) -> Option<usize> {
    haystack
        .windows(needle.len())
        .position(|window| window == needle)
}

/// The stringified `$DONE` argument captured after a failure marker.
///
/// The canonical harness prints `Test262:AsyncTestFailure:` immediately
/// followed by the stringified argument, and the internal harness prints
/// `$DONE(` + argument + `)`; both occupy one line. The optional leading
/// `:`, the trailing `)`, and surrounding whitespace belong to the harness
/// shapes, not the argument, so they are stripped. Type resolution reads
/// only the leading constructor name, so an argument whose message itself
/// contains those characters is still classified correctly.
fn failure_marker_value(rest: &[u8]) -> String {
    let mut end = rest
        .iter()
        .position(|byte| *byte == b'\n')
        .unwrap_or(rest.len());
    let start = usize::from(rest.first() == Some(&b':'));
    if end > start && rest[end - 1] == b')' {
        end -= 1;
    }
    String::from_utf8_lossy(&rest[start..end]).trim().to_owned()
}
