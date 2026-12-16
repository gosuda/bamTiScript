use std::{
    cell::OnceCell,
    collections::BTreeMap,
    fs::File,
    path::{Path, PathBuf},
    time::{Duration, Instant},
};

use crate::{
    ErrorCode, Result, VerificationError,
    catalog::ObservableKind,
    check_cells::CheckContext,
    corpus::ProcessGroup,
    lane::{LaneOutcome, LaneRequest},
    oracles::tsc::{CaseProject, ObservableKind as Facet, ObservationKind, TypeScriptOracle},
    shard::{ExecutionMode, ObligationKey},
    suite::{self, COMPILER_CATALOG, SnapshotAssets, observe_compiler_lane},
};

mod candidate;
mod inputs;
mod options;
mod semantics;
#[cfg(test)]
mod tests;

pub const HISTORICAL_CATALOGS: [&str; 2] = ["typescript-6.0.2", "typescript-5.9.3"];

#[must_use]
pub fn is_historical(catalog: &str) -> bool {
    HISTORICAL_CATALOGS.contains(&catalog)
}

pub struct HistoricalLane {
    root: PathBuf,
    compiler: OnceCell<Result<TypeScriptOracle>>,
    group: ProcessGroup,
}

impl HistoricalLane {
    #[must_use]
    pub fn new(workspace: &Path) -> Self {
        Self {
            root: workspace.to_owned(),
            compiler: OnceCell::new(),
            group: ProcessGroup::Isolated,
        }
    }

    #[must_use]
    pub fn for_worker(workspace: &Path) -> Self {
        Self {
            group: ProcessGroup::for_worker(),
            ..Self::new(workspace)
        }
    }
}

fn mismatch(message: impl Into<String>) -> VerificationError {
    VerificationError::new(ErrorCode::SetMismatch, message)
}

fn timed_out() -> LaneOutcome {
    LaneOutcome::Timeout {
        detail: "TypeScript 7.0.2 observation timed out".to_owned(),
    }
}

pub fn observe_historical_lane(
    lane: &HistoricalLane,
    snapshot: &(impl SnapshotAssets + ?Sized),
    ctx: &CheckContext,
    request: &LaneRequest,
) -> Result<LaneOutcome> {
    let deadline = Instant::now()
        .checked_add(Duration::from_millis(request.timeout_ms()))
        .ok_or_else(|| mismatch("historical request deadline is out of range"))?;
    let observable = requested_observable(snapshot, request)?;
    let input = match inputs::select(&lane.root, snapshot, request)? {
        inputs::Selection::Reuse => return reuse(snapshot, ctx, request, deadline),
        inputs::Selection::Live(input) => input,
    };
    let facet = live_facet(observable)?;
    if Instant::now() >= deadline {
        return Ok(timed_out());
    }
    let oracle = lane
        .compiler
        .get_or_init(|| TypeScriptOracle::installed_in(&lane.root, lane.group))
        .as_ref()
        .map_err(Clone::clone)?;
    let result = oracle.observe_project(&input, facet, deadline)?;
    let expected = match result.kind {
        ObservationKind::Complete(response) => response,
        ObservationKind::TimedOut => return Ok(timed_out()),
        other => {
            return Err(mismatch(format!(
                "TypeScript 7.0.2 {observable}: {other:?}"
            )));
        }
    };
    if Instant::now() >= deadline {
        return Ok(timed_out());
    }
    let project = oracle.materialize(&input.files)?;
    write_config(project.root(), &input)?;
    if Instant::now() >= deadline {
        return Ok(timed_out());
    }
    let digest = candidate::compare(project.root(), facet, &expected, &ctx.code_map)?;
    if Instant::now() >= deadline {
        return Ok(timed_out());
    }
    Ok(LaneOutcome::Completed {
        artifacts: BTreeMap::from([(observable.to_owned(), digest)]),
    })
}

fn requested_observable<'a>(
    snapshot: &(impl SnapshotAssets + ?Sized),
    request: &'a LaneRequest,
) -> Result<&'a str> {
    request.validate()?;
    let key = request.key();
    let binding = request.binding();
    if !is_historical(key.catalog())
        || key.mode() != ExecutionMode::Aot
        || binding.snapshot_catalog() != Some(COMPILER_CATALOG)
        || binding.snapshot_root().map(Path::new) != Some(snapshot.root())
    {
        return Err(mismatch(
            "historical case requires an AOT key and its bound stable snapshot",
        ));
    }
    let (_, observable) = suite::split_configuration(key.configuration())
        .ok_or_else(|| mismatch("historical case has no configuration and facet"))?;
    if request.observables().len() != 1 || !request.observables().contains(observable) {
        return Err(mismatch(
            "historical observable differs from its request key",
        ));
    }
    Ok(observable)
}

fn reuse(
    snapshot: &(impl SnapshotAssets + ?Sized),
    ctx: &CheckContext,
    request: &LaneRequest,
    deadline: Instant,
) -> Result<LaneOutcome> {
    if Instant::now() >= deadline {
        return Ok(timed_out());
    }
    let key = request.key();
    let stable = ObligationKey::new(
        COMPILER_CATALOG,
        key.case(),
        key.configuration(),
        key.mode(),
        key.platform(),
    )?;
    let observation = observe_compiler_lane(snapshot, ctx, &request.with_key(stable)?);
    Ok(match observation.lane_outcome() {
        LaneOutcome::Completed { .. } if Instant::now() >= deadline => timed_out(),
        LaneOutcome::Completed { artifacts } => LaneOutcome::Reused {
            artifacts,
            source: "typescript-7.0.2 cell with byte-identical input and support".to_owned(),
        },
        other => other,
    })
}

fn live_facet(observable: &str) -> Result<Facet> {
    match suite::observable_kind(observable) {
        Some(ObservableKind::Diagnostics) => Ok(Facet::Diagnostics),
        Some(ObservableKind::JavaScript) => Ok(Facet::JavaScript),
        Some(ObservableKind::Declaration) => Ok(Facet::Declaration),
        Some(ObservableKind::SourceMap) => Ok(Facet::SourceMap),
        Some(ObservableKind::Trace) => Ok(Facet::Trace),
        Some(ObservableKind::BuildInfo) => Ok(Facet::BuildInfo),
        Some(ObservableKind::Types) => Ok(Facet::Types),
        Some(ObservableKind::Symbols) => Ok(Facet::Symbols),
        _ => Err(mismatch(format!(
            "unsupported historical compiler facet {observable}"
        ))),
    }
}

fn write_config(root: &Path, input: &CaseProject) -> Result<()> {
    #[derive(serde::Serialize)]
    #[serde(rename_all = "camelCase")]
    struct Config<'a> {
        compiler_options: &'a serde_json::Map<String, serde_json::Value>,
        files: &'a [String],
    }
    let file = File::create_new(root.join("tsconfig.json")).map_err(|error| {
        VerificationError::new(ErrorCode::Io, format!("historical tsconfig.json: {error}"))
    })?;
    let config = Config {
        compiler_options: &input.options,
        files: &input.root_files,
    };
    serde_json::to_writer(file, &config).map_err(|error| {
        VerificationError::new(
            ErrorCode::Json,
            format!("historical project options: {error}"),
        )
    })
}
