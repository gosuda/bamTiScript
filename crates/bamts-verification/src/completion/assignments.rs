use std::{collections::BTreeMap, fmt::Write};

use super::{CompletionFailure, Leaf, Program};
use Binding::{Catalogs, Check};

const AUTHORITY: &str = "authority";
const NATIVE_EXECUTION: &str = "native-execution";
const PACKAGE_API: &str = "package-api";
const PACKAGE_AST: &str = "package-ast";
const PACKAGE_EXPORTS: &str = "package-exports";
const PACKAGE_INSTALL: &str = "package-install";
const PERFORMANCE: &str = "performance";
const RELEASE_EVIDENCE: &str = "release-evidence";
const RELEASE_RUNBOOK: &str = "release-runbook";
const TARGET_OBJECTS: &str = "target-objects";

pub(super) const OBSERVED_CHECKS: [&str; 9] = [
    NATIVE_EXECUTION,
    PACKAGE_API,
    PACKAGE_AST,
    PACKAGE_EXPORTS,
    PACKAGE_INSTALL,
    PERFORMANCE,
    RELEASE_EVIDENCE,
    RELEASE_RUNBOOK,
    TARGET_OBJECTS,
];

#[derive(Clone, Copy, Debug)]
enum Binding {
    Check(&'static str),
    Catalogs(&'static [&'static str]),
}

impl Binding {
    fn matches(self, leaf: &Leaf) -> bool {
        match self {
            Check(name) => leaf.catalogs.is_empty() && leaf.checks == [name],
            Catalogs(names) => {
                leaf.checks.is_empty()
                    && leaf.catalogs.len() == names.len()
                    && names
                        .iter()
                        .all(|&name| leaf.catalogs.iter().any(|c| c == name))
            }
        }
    }
}

struct Root {
    id: &'static str,
    clusters: &'static [(&'static str, &'static [Binding])],
}

const PRIMARY: Binding = Catalogs(&["typescript-7.0.2"]);
const HISTORICAL: Binding = Catalogs(&["typescript-6.0.2", "typescript-5.9.3"]);
const TEST262: Binding = Catalogs(&["test262"]);
const FORMAL: Binding = Catalogs(&["formal-lean", "formal-quint", "formal-redex"]);

const ROOTS: &[Root] = &[
    Root {
        id: AUTHORITY,
        clusters: &[
            ("A1", &[Check(AUTHORITY); 5]),
            ("A2", &[Check(AUTHORITY); 5]),
        ],
    },
    Root {
        id: "compiler",
        clusters: &[
            ("B1", &[PRIMARY; 4]),
            ("B2", &[PRIMARY; 2]),
            ("B3", &[PRIMARY; 9]),
            ("B4", &[PRIMARY; 5]),
            ("B5", &[PRIMARY; 4]),
            ("B6", &[PRIMARY; 2]),
            ("B7", &[PRIMARY, HISTORICAL]),
        ],
    },
    Root {
        id: "runtime",
        clusters: &[
            ("C0", &[TEST262; 1]),
            ("C1", &[TEST262; 3]),
            ("C2", &[TEST262; 4]),
            ("C3", &[TEST262; 7]),
            ("C4", &[TEST262; 3]),
            ("C5", &[TEST262; 4]),
            ("C6", &[TEST262; 3]),
            ("C7", &[TEST262; 2]),
            ("C8", &[TEST262; 3]),
            ("C9", &[TEST262; 1]),
            ("C10", &[TEST262; 6]),
            ("C11", &[TEST262; 4]),
        ],
    },
    Root {
        id: "native",
        clusters: &[
            ("E1", &[Check(NATIVE_EXECUTION); 2]),
            ("E2", &[Check(NATIVE_EXECUTION); 4]),
            (
                "E3",
                &[
                    Check(TARGET_OBJECTS),
                    Check(TARGET_OBJECTS),
                    Check(TARGET_OBJECTS),
                    Check(NATIVE_EXECUTION),
                    Check(NATIVE_EXECUTION),
                    Check(PERFORMANCE),
                    Check(NATIVE_EXECUTION),
                ],
            ),
            ("F1", &[FORMAL; 2]),
        ],
    },
    Root {
        id: "package",
        clusters: &[(
            "F2",
            &[
                Check(PACKAGE_EXPORTS),
                Check(PACKAGE_API),
                Check(PACKAGE_AST),
                Check(PACKAGE_INSTALL),
            ],
        )],
    },
];

const PRODUCT: Root = Root {
    id: "product",
    clusters: &[("F3", &[Check(RELEASE_RUNBOOK), Check(RELEASE_EVIDENCE)])],
};

fn root_members_match(root: &Root, children: &[String]) -> bool {
    let subroots = if root.id == PRODUCT.id { ROOTS } else { &[] };
    let clusters = root.clusters.iter().map(|&(id, _)| ("cluster", id));
    let roots = subroots.iter().map(|r| ("root", r.id));
    children.len() == root.clusters.len() + subroots.len()
        && clusters.chain(roots).all(|edge| {
            children
                .iter()
                .any(|child| child.split_once(':') == Some(edge))
        })
}

fn invalid(id: impl Into<String>, reason: impl Into<String>) -> CompletionFailure {
    CompletionFailure::InvalidAssignment {
        id: id.into(),
        reason: reason.into(),
    }
}

fn validate_cluster(
    cluster: &str,
    bindings: &[Binding],
    leaves: &mut BTreeMap<&str, &Leaf>,
    failures: &mut Vec<CompletionFailure>,
) {
    let numbers = (1..).filter(|&n| cluster != "A2" || !matches!(n, 4 | 5));
    let mut id = cluster.to_owned();
    for (number, &binding) in numbers.zip(bindings) {
        if cluster != "C9" {
            id.truncate(cluster.len());
            write!(id, ".{number}").expect("writing to a string cannot fail");
        }
        let Some(leaf) = leaves.remove(id.as_str()) else {
            failures.push(invalid(id.as_str(), "missing required leaf"));
            continue;
        };
        if leaf.cluster != cluster || !binding.matches(leaf) {
            failures.push(invalid(id.as_str(), format!(
                "expected cluster {cluster} with {binding:?}, got {} with checks {:?} and catalogs {:?}",
                leaf.cluster, leaf.checks, leaf.catalogs
            )));
        }
    }
}
pub(super) fn validate(program: &Program, failures: &mut Vec<CompletionFailure>) {
    let mut leaves = program
        .leaf
        .iter()
        .map(|leaf| (leaf.id.as_str(), leaf))
        .collect();
    for root in ROOTS.iter().chain([&PRODUCT]) {
        let node = program
            .node
            .iter()
            .find(|n| n.kind == "root" && n.id == root.id);
        if node.is_none_or(|node| !root_members_match(root, &node.children)) {
            failures.push(invalid(
                format!("root:{}", root.id),
                "missing root or incorrect root membership",
            ));
        }
        for &(cluster, bindings) in root.clusters {
            validate_cluster(cluster, bindings, &mut leaves, failures);
        }
    }
    for id in leaves.into_keys() {
        failures.push(invalid(id, "unexpected leaf"));
    }
}
