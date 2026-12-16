mod fixture;
mod transport;

use std::borrow::Cow;
use std::collections::HashSet;

use bamts_compiler::{
    source::{TextRange, Utf16Pos},
    syntax::{CallArgument, Expr, Expression, Literal, MemberProperty, SourceFile, Statement},
};
use serde_json::{Value, json};

use crate::{
    ErrorCode, Result, VerificationError,
    catalog::{ObservableKind, parse_fourslash, public_operation, runtime_expression},
    check_cells::CompilerCheckObservation,
    suite::FailureClass,
};
use fixture::{Fixture, Position};
use transport::Query;

fn invalid(detail: impl std::fmt::Display) -> VerificationError {
    VerificationError::new(ErrorCode::Schema, format!("fourslash: {detail}"))
}

pub(super) fn observe(
    input: &str,
    source: String,
    facet: ObservableKind,
) -> CompilerCheckObservation {
    match compare(input, source, facet) {
        Ok(observation) => observation,
        Err(error) => CompilerCheckObservation {
            class: FailureClass::HarnessError,
            artifact: None,
            detail: error.to_string(),
        },
    }
}

fn compare(input: &str, source: String, facet: ObservableKind) -> Result<CompilerCheckObservation> {
    let file = parse_fourslash(source)?;
    let fixture = Fixture::parse(&file, input.rsplit('/').next().unwrap_or(input))?;
    let mut script = Script {
        file: &file,
        fixture: &fixture,
        current: Position {
            file: 0,
            offset: Utf16Pos::ZERO,
        },
        queries: Vec::new(),
        expectations: Vec::new(),
    };
    for statement in file.statements() {
        match statement.data() {
            Statement::Empty => continue,
            Statement::Expression(expr) => script.plan(&expr.expression, facet)?,
            _ => {
                return Err(invalid(format!(
                    "unsupported statement at {:?}",
                    statement.range()
                )));
            }
        }
    }
    if script.queries.is_empty() {
        return Err(invalid(format!("no assertion for `{facet}`")));
    }
    let results = transport::query(&fixture.files, &script.queries)?;
    let mut replies = results.iter();
    for expected in &script.expectations {
        if let Some(detail) = expected.check(&fixture, &mut replies)? {
            return Ok(CompilerCheckObservation {
                class: FailureClass::FailBehavior,
                artifact: None,
                detail,
            });
        }
    }
    if replies.next().is_some() {
        return Err(invalid("unexpected API result"));
    }
    Ok(CompilerCheckObservation {
        class: FailureClass::Pass,
        artifact: Some(serde_json::to_vec(&(&script.queries, results)).map_err(invalid)?),
        detail: String::new(),
    })
}

struct Script<'a> {
    file: &'a SourceFile,
    fixture: &'a Fixture,
    current: Position,
    queries: Vec<Query>,
    expectations: Vec<Expectation>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Polarity {
    Positive,
    Negative,
}

struct Expectation {
    at: Position,
    check: Check,
    polarity: Polarity,
}

#[derive(Debug)]
enum Check {
    ErrorCount(usize),
    ErrorSpan(Utf16Pos, Utf16Pos),
    QuickInfo,
    Display(String),
    Rename(String),
}

impl Expectation {
    fn check(
        &self,
        fixture: &Fixture,
        replies: &mut std::slice::Iter<'_, Value>,
    ) -> Result<Option<String>> {
        let actual = replies
            .next()
            .ok_or_else(|| invalid("missing API result"))?;
        let path = &fixture.files[self.at.file].path;
        let matched = match &self.check {
            Check::ErrorCount(number) => errors(actual, path)?.count() == *number,
            Check::ErrorSpan(start, end) => errors(actual, path)?.any(|row| {
                row["range"]["start"] == start.get() && row["range"]["end"] == end.get()
            }),
            Check::QuickInfo => quick_info(actual)?.is_some(),
            Check::Display(display) => quick_info(actual)? == Some(display.as_str()),
            Check::Rename(name) => {
                let symbol = actual["symbol"]
                    .as_str()
                    .ok_or_else(|| invalid("invalid rename symbol"))?;
                let references = replies
                    .next()
                    .ok_or_else(|| invalid("missing references"))?;
                symbol == name.as_str() && fixture.verify_rename(self.at, actual, references)?
            }
        };
        let negated = self.polarity == Polarity::Negative;
        if matched == negated {
            let polarity = if negated { "not " } else { "" };
            return Ok(Some(format!(
                "expected {polarity}{:?}, observed {actual}",
                self.check
            )));
        }
        Ok(None)
    }
}

fn quick_info(result: &Value) -> Result<Option<&str>> {
    if result.is_null() {
        return Ok(None);
    }
    result["display"]
        .as_str()
        .map(Some)
        .ok_or_else(|| invalid("invalid quick info"))
}

fn errors<'a>(result: &'a Value, path: &str) -> Result<impl Iterator<Item = &'a Value>> {
    let rows = result
        .as_array()
        .ok_or_else(|| invalid("invalid diagnostics"))?;
    if rows.iter().any(|row| row["path"] != path) {
        return Err(invalid("diagnostic belongs to a different file"));
    }
    if rows
        .iter()
        .any(|row| !matches!(row["severity"].as_str(), Some("error" | "warning")))
    {
        return Err(invalid("invalid diagnostic severity"));
    }
    Ok(rows.iter().filter(|row| row["severity"] == "error"))
}

impl Fixture {
    fn location(&self, item: &Value, name: &str) -> Result<(usize, TextRange)> {
        let file = self
            .files
            .iter()
            .position(|doc| item["path"] == doc.path)
            .ok_or_else(|| invalid("unknown rename document"))?;
        let text = &self.files[file].text;
        let offset = |field: &str| {
            item["range"][field]
                .as_u64()
                .and_then(|n| usize::try_from(n).ok())
                .map(Utf16Pos::new)
                .ok_or_else(|| invalid("invalid rename offset"))
        };
        let span = text
            .range(offset("start")?, offset("end")?)
            .map_err(invalid)?;
        let start = text.utf16_to_byte(span.start()).map_err(invalid)?;
        let end = text.utf16_to_byte(span.end()).map_err(invalid)?;
        if name.is_empty() || text.as_str().get(start..end) != Some(name) {
            return Err(invalid(
                "rename range does not identify the requested symbol",
            ));
        }
        Ok((file, span))
    }

    fn verify_rename(&self, at: Position, rename: &Value, references: &Value) -> Result<bool> {
        let name = rename["symbol"]
            .as_str()
            .ok_or_else(|| invalid("invalid rename symbol"))?;
        let edits = rename["edits"]
            .as_array()
            .ok_or_else(|| invalid("invalid rename edits"))?;
        let references = references
            .as_array()
            .ok_or_else(|| invalid("invalid references"))?;
        let mut changed = HashSet::new();
        for edit in edits {
            let Some(replacement) = edit["replacement"].as_str() else {
                return Err(invalid("invalid rename replacement"));
            };
            if replacement != "renamed" {
                return Ok(false);
            }
            if !changed.insert(self.location(edit, name)?) {
                return Ok(false);
            }
        }
        if !changed.iter().any(|&(file, span)| {
            file == at.file && span.start() <= at.offset && at.offset <= span.end()
        }) {
            return Ok(false);
        }
        if !self.ranges.is_empty()
            && (self.ranges.len() != changed.len()
                || self.ranges.iter().copied().collect::<HashSet<_>>() != changed)
        {
            return Ok(false);
        }
        for item in references {
            if !changed.remove(&self.location(item, name)?) {
                return Ok(false);
            }
        }
        Ok(changed.is_empty())
    }
}

impl Script<'_> {
    fn plan(&mut self, expression: &Expr, facet: ObservableKind) -> Result<()> {
        let Expression::Call(call) = runtime_expression(expression) else {
            return Err(invalid("expected a direct call"));
        };
        let (receiver, method) = member(self.file, &call.callee)?;
        let (root, polarity) = match runtime_expression(receiver) {
            Expression::Member(_) => {
                let (base, qualifier) = member(self.file, receiver)?;
                if qualifier != "not" {
                    return Err(invalid("unknown call qualifier"));
                }
                (runtime_expression(base), Polarity::Negative)
            }
            root => (root, Polarity::Positive),
        };
        let Expression::Identifier(id) = root else {
            return Err(invalid("unsupported call receiver"));
        };
        let name = self.file.identifier_text(id.data().token());
        let args = call.arguments.as_slice();
        match name.as_deref() {
            Some("goTo") if polarity == Polarity::Positive => self.navigate(&method, args),
            Some("verify")
                if method == "noErrors"
                    && args.is_empty()
                    && polarity == Polarity::Positive
                    && facet == ObservableKind::Diagnostics =>
            {
                for (file, _) in self.fixture.files.iter().enumerate() {
                    self.push(
                        Position {
                            file,
                            offset: Utf16Pos::ZERO,
                        },
                        Check::ErrorCount(0),
                        polarity,
                    );
                }
                Ok(())
            }
            Some("verify") if public_operation(&method).is_some_and(|(op, _)| op == facet) => {
                self.verify(&method, args, polarity)
            }
            _ => Err(invalid(format!(
                "unverified operation `{method}` for `{facet}`"
            ))),
        }
    }

    fn navigate(&mut self, method: &str, args: &[CallArgument]) -> Result<()> {
        self.current = match (method, args) {
            ("marker", []) => self.fixture.marker("")?,
            ("marker", [label]) => self.fixture.marker(&string(self.file, label)?)?,
            ("file", [name]) => {
                let name = string(self.file, name)?;
                let path = name.strip_prefix('/').unwrap_or(&name);
                let file = self
                    .fixture
                    .files
                    .iter()
                    .position(|f| f.path == path)
                    .ok_or_else(|| invalid(format!("missing document `{name}`")))?;
                Position {
                    file,
                    offset: Utf16Pos::ZERO,
                }
            }
            _ => return Err(invalid(format!("unsupported navigation `{method}`"))),
        };
        Ok(())
    }

    fn verify(&mut self, method: &str, args: &[CallArgument], polarity: Polarity) -> Result<()> {
        let (at, check) = match (method, args) {
            ("numberOfErrorsInCurrentFile", [count]) => {
                (self.current, Check::ErrorCount(number(self.file, count)?))
            }
            ("errorExistsBetweenMarkers", [from, to]) => {
                let start = self.fixture.marker(&string(self.file, from)?)?;
                let end = self.fixture.marker(&string(self.file, to)?)?;
                if start.file != end.file || start.offset > end.offset {
                    return Err(invalid("invalid error span"));
                }
                (start, Check::ErrorSpan(start.offset, end.offset))
            }
            ("quickInfoExists", []) => (self.current, Check::QuickInfo),
            ("quickInfoIs", [display]) => {
                (self.current, Check::Display(string(self.file, display)?))
            }
            ("quickInfoAt", [marker, display]) => {
                let position = self.fixture.marker(&string(self.file, marker)?)?;
                (position, Check::Display(string(self.file, display)?))
            }
            ("renameInfoSucceeded", [name]) if polarity == Polarity::Positive => {
                (self.current, Check::Rename(string(self.file, name)?))
            }
            _ => {
                return Err(invalid(format!(
                    "no exact comparator for `{method}` or its arguments"
                )));
            }
        };
        self.push(at, check, polarity);
        Ok(())
    }

    fn push(&mut self, at: Position, check: Check, polarity: Polarity) {
        let path = &self.fixture.files[at.file].path;
        let position = at.offset.get();
        let (method, params) = match check {
            Check::ErrorCount(_) | Check::ErrorSpan(..) => {
                ("service/diagnostics", json!({"path":path}))
            }
            Check::QuickInfo | Check::Display(_) => (
                "service/quickInfo",
                json!({"path":path,"position":position}),
            ),
            Check::Rename(_) => (
                "service/rename",
                json!({"path":path,"position":position,"newName":"renamed"}),
            ),
        };
        self.queries.push(Query { method, params });
        if matches!(check, Check::Rename(_)) {
            self.queries.push(Query {
                method: "service/references",
                params: json!({"path":path,"position":position}),
            });
        }
        self.expectations.push(Expectation {
            at,
            check,
            polarity,
        });
    }
}

fn member<'a>(file: &'a SourceFile, expr: &'a Expr) -> Result<(&'a Expr, Cow<'a, str>)> {
    if let Expression::Member(member) = runtime_expression(expr)
        && let MemberProperty::Named(id) = &member.property
        && let Some(name) = file.identifier_text(id.data().token())
    {
        return Ok((&member.object, name));
    }
    Err(invalid("unresolved member access"))
}

fn string(file: &SourceFile, arg: &CallArgument) -> Result<String> {
    if let CallArgument::Expression(expr) = arg
        && let Expression::Literal(Literal::String(literal)) = runtime_expression(expr)
        && let Some(text) = file.token_text(literal.data().token())
    {
        if let Some(body) = text.strip_prefix('\'').and_then(|t| t.strip_suffix('\''))
            && !body.contains('\\')
        {
            return Ok(body.to_owned());
        }
        return serde_json::from_str(text).map_err(invalid);
    }
    Err(invalid("expected a literal string"))
}

fn number(file: &SourceFile, arg: &CallArgument) -> Result<usize> {
    if let CallArgument::Expression(expr) = arg
        && let Expression::Literal(Literal::Number(literal)) = runtime_expression(expr)
        && let Some(text) = file.token_text(literal.data().token())
        && (!text.starts_with('0') || text == "0")
    {
        return text.parse().map_err(invalid);
    }
    Err(invalid("expected a decimal count"))
}
