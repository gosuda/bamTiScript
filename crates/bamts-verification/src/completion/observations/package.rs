use std::{
    collections::{BTreeMap, BTreeSet},
    iter::Peekable,
    str::Lines,
};

use serde::{Deserialize, de::IgnoredAny};

use super::{
    commands::{Commands, HOSTS},
    invalid,
};
use crate::{
    Result,
    schema::{TYPESCRIPT_VERSION, is_lower_hex, parse_json, read_bytes, sha256_hex},
};

const CONSUMER: &str = "npm/test/bamti-api.test.mjs";
const IMPORTS: &str = "clean consumer imports all thirteen exports and runs the real API and CLI";

const API: &[(&str, &[&str])] = &[
    (
        "sync",
        &[
            "exports",
            "diagnostics",
            "quick-info",
            "request-order",
            "concurrent-answers",
        ],
    ),
    (
        "async",
        &[
            "exports",
            "bindings",
            "diagnostics",
            "open",
            "dispatch",
            "session-diagnostics",
            "dispose",
        ],
    ),
    (
        "fs",
        &["exports", "explicit-root", "default-root", "pinned-exports"],
    ),
    (
        "proto",
        &[
            "exports",
            "errors",
            "limits",
            "frame",
            "malformed",
            "transport",
        ],
    ),
];

const AST: &[(&str, &[&str])] = &[
    (
        "ast",
        &["exports", "range", "syntax-kind", "node-kind", "node-id"],
    ),
    (
        "ast/is",
        &["exports", "declarations", "class", "literal-type"],
    ),
    ("ast/factory", &["exports", "same-children"]),
    (
        "ast/utils",
        &[
            "exports",
            "text-of-range",
            "node-text",
            "contains-position",
            "narrowest-containing",
            "contains-range",
        ],
    ),
    ("ast/scanner", &["exports", "variable", "unterminated"]),
    (
        "ast/visitor",
        &[
            "exports",
            "source-nested",
            "subtree-nested",
            "source-class",
            "subtree-class",
        ],
    ),
    ("ast/clone", &["exports", "clone", "clone-with-id"]),
];

pub(super) fn verify(commands: &mut Commands<'_>, name: &str) -> Result<()> {
    let cases = match name {
        "package-exports" => return exports(commands),
        "package-install" => return installed(commands),
        "package-api" => API,
        "package-ast" => AST,
        _ => return Err(invalid(format!("unsupported package check {name}"))),
    };
    let host = commands.capture.host.as_str();
    let empty = sha256_hex(&[]);
    for &(subpath, required) in cases {
        let file = format!(
            "npm/test/oracle-unstable-{}.test.mjs",
            subpath.replace('/', "-")
        );
        let bytes = commands.output(
            host,
            &format!("./unstable/{subpath}"),
            &[
                "node",
                "--test",
                "--test-isolation=none",
                "--test-reporter=tap",
                &file,
            ],
        )?;
        let mut pending: BTreeSet<_> = required.iter().copied().collect();
        tap(&bytes, |_, lines| {
            let key = comparison(&file, lines.next(), &empty)?;
            if !pending.remove(key) {
                return Err(invalid(format!(
                    "{file}: unexpected or duplicate comparison {key}"
                )));
            }
            Ok(())
        })?;
        if let Some(key) = pending.first() {
            return Err(invalid(format!("{file}: missing comparison {key}")));
        }
    }
    Ok(())
}

fn comparison<'a>(source: &str, line: Option<&'a str>, empty: &str) -> Result<&'a str> {
    let mut fields = line.unwrap_or_default().split(' ');
    let [
        Some("#"),
        Some("comparison"),
        Some(key),
        Some(count),
        Some(actual),
        Some(expected),
        None,
    ] = std::array::from_fn::<_, 7, _>(|_| fields.next())
    else {
        return Err(invalid(format!(
            "{source}: missing or malformed TAP comparison"
        )));
    };
    if !matches!(count.as_bytes(), [b'1'..=b'9', ..])
        || count.parse::<u64>().is_err()
        || !is_lower_hex(actual, 64)
        || actual != expected
        || actual == empty
        || actual.bytes().all(|byte| byte == b'0')
    {
        return Err(invalid(format!("{source}: invalid comparison for {key}")));
    }
    Ok(key)
}

fn exports(commands: &mut Commands<'_>) -> Result<()> {
    #[derive(Deserialize)]
    struct Manifest {
        name: String,
        exports: BTreeMap<String, IgnoredAny>,
    }
    let path = commands.root.join("npm/bamti/package.json");
    let Manifest { name, exports } = parse_json(&path, &read_bytes(&path)?)?;
    let subpaths = [".".to_owned(), "./package.json".to_owned()]
        .into_iter()
        .chain(
            API.iter()
                .chain(AST)
                .map(|(name, _)| format!("./unstable/{name}")),
        );
    let host = commands.capture.host.as_str();
    let bytes = commands.output(
        host,
        "exports",
        &[
            "node",
            "--test",
            "--test-reporter=tap",
            "npm/test/oracle-package-json.test.mjs",
        ],
    )?;
    let mut tests = titles(&bytes, host)?;
    if name != "bamti"
        || exports.len() != 13
        || !tests
            .remove("package shape: the manifest declares exactly the thirteen export subpaths")
        || !tests
            .remove("the ./package.json export target is the manifest file itself, byte for byte")
    {
        return Err(invalid("bamti export manifest or observed shape differs"));
    }
    for subpath in subpaths {
        if !exports.contains_key(&subpath)
            || !tests.remove(
                format!("export {subpath} points at files that exist in npm/bamti").as_str(),
            )
        {
            return Err(invalid(format!("missing public export {subpath}")));
        }
    }
    if !tests.is_empty() {
        return Err(invalid("unexpected export observation"));
    }
    clean_imports(commands, host)
}

fn clean_imports(commands: &mut Commands<'_>, host: &str) -> Result<()> {
    let bytes = commands.output(
        host,
        "imports",
        &[
            "node",
            "--test",
            "--test-reporter=tap",
            &format!("--test-name-pattern=^{IMPORTS}$"),
            CONSUMER,
        ],
    )?;
    if titles(&bytes, host)? != BTreeSet::from([IMPORTS]) {
        return Err(invalid("missing clean consumer export imports"));
    }
    Ok(())
}

fn installed(commands: &mut Commands<'_>) -> Result<()> {
    for (host, package) in HOSTS {
        let bytes = commands.output(
            host,
            "clean-install",
            &["node", "--test", "--test-reporter=tap", CONSUMER],
        )?;
        let mut tests = titles(&bytes, host)?;
        staged_artifacts(&mut tests, host, package.trim_start_matches("cli-"))?;
        for title in [
            IMPORTS,
            "clean consumer rejects absent and wrong-platform artifacts",
            "bamti publishes exactly the thirteen entry points with truthful names",
            "root exposes the typed in-process native operation and loader surface",
            "runNative forwards request bytes to the addon and returns the outcome unchanged",
            "runNative surfaces addon queue and closing failures explicitly",
            "selectNativeTarget maps exactly the five published native targets",
            "in-process loading fails closed without a staged release table",
        ] {
            if !tests.remove(title) {
                return Err(invalid(format!("{host}: missing {title}")));
            }
        }
        if let Some(title) = tests.first() {
            return Err(invalid(format!("{host}: unexpected TAP case {title}")));
        }
    }
    Ok(())
}

fn staged_artifacts(tests: &mut BTreeSet<&str>, host: &str, platform: &str) -> Result<()> {
    for (target, directory) in HOSTS {
        let title = if target == host {
            format!("staged {directory} installs on {host}")
        } else {
            format!("staged {directory} rejects {platform}")
        };
        if !tests.remove(title.as_str()) {
            return Err(invalid(format!("{host}: missing {title}")));
        }
    }
    Ok(())
}

fn titles<'a>(bytes: &'a [u8], host: &str) -> Result<BTreeSet<&'a str>> {
    tap(bytes, |name, lines| {
        if name == IMPORTS
            && lines.next()
                != Some(format!("# installed tsc {host} Version {TYPESCRIPT_VERSION}").as_str())
        {
            return Err(invalid(format!("installed tsc version mismatch on {host}")));
        }
        Ok(())
    })
}

fn tap<'a>(
    bytes: &'a [u8],
    mut observe: impl FnMut(&str, &mut Peekable<Lines<'a>>) -> Result<()>,
) -> Result<BTreeSet<&'a str>> {
    let mut lines = std::str::from_utf8(bytes)
        .map_err(|error| invalid(error.to_string()))?
        .lines()
        .peekable();
    let mut tests = BTreeSet::new();
    if lines.next() != Some("TAP version 13") {
        return Err(invalid("missing Node TAP header"));
    }
    while let Some(name) = lines
        .peek()
        .copied()
        .and_then(|line| line.strip_prefix("# Subtest: "))
    {
        lines.next();
        if name.is_empty()
            || name.contains('#')
            || !tests.insert(name)
            || lines.next() != Some(format!("ok {} - {name}", tests.len()).as_str())
        {
            return Err(invalid(format!("non-passing or duplicate TAP case {name}")));
        }
        diagnostics(&mut lines, name)?;
        observe(name, &mut lines)?;
    }
    summary(lines, tests.len())?;
    Ok(tests)
}

fn diagnostics(lines: &mut Peekable<Lines<'_>>, name: &str) -> Result<()> {
    if lines.next_if_eq(&"  ---").is_none() {
        return Ok(());
    }
    if !valid_duration(
        lines
            .next()
            .and_then(|line| line.strip_prefix("  duration_ms: ")),
    ) {
        return Err(invalid(format!("missing TAP duration for {name}")));
    }
    let _ = lines.next_if_eq(&"  type: 'test'");
    if lines.next() != Some("  ...") {
        return Err(invalid(format!("invalid TAP diagnostics for {name}")));
    }
    Ok(())
}

fn summary(mut lines: Peekable<Lines<'_>>, count: usize) -> Result<()> {
    let summary = format!(
        "1..{count}\n# tests {count}\n# suites 0\n# pass {count}\n# fail 0\n# cancelled 0\n# skipped 0\n# todo 0"
    );
    if count == 0
        || !summary.lines().all(|line| lines.next() == Some(line))
        || !valid_duration(
            lines
                .next()
                .and_then(|line| line.strip_prefix("# duration_ms ")),
        )
        || lines.next().is_some()
    {
        return Err(invalid("incomplete or non-passing Node TAP output"));
    }
    Ok(())
}

fn valid_duration(value: Option<&str>) -> bool {
    value
        .and_then(|raw| raw.parse::<f64>().ok())
        .is_some_and(|ms| ms.is_finite() && ms >= 0.0)
}
