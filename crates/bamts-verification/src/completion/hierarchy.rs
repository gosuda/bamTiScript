use std::collections::{BTreeMap, BTreeSet};

use super::{CompletionFailure, CompletionScope, Leaf, Program};

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Key<'a> {
    Root(&'a str),
    Cluster(&'a str),
    Leaf(&'a str),
}

impl<'a> Key<'a> {
    fn parts(self) -> (&'static str, &'a str) {
        match self {
            Self::Root(id) => ("root", id),
            Self::Cluster(id) => ("cluster", id),
            Self::Leaf(id) => ("leaf", id),
        }
    }

    fn label(self) -> String {
        let (kind, id) = self.parts();
        format!("{kind}:{id}")
    }

    fn node(kind: &str, id: &'a str) -> Option<Self> {
        match kind {
            "root" => Some(Self::Root(id)),
            "cluster" => Some(Self::Cluster(id)),
            _ => None,
        }
    }

    fn child(self, raw: &'a str) -> Option<Self> {
        match (self, raw.split_once(':')) {
            (Self::Root(_), Some((kind, id))) => Self::node(kind, id),
            (Self::Cluster(_), Some(("leaf", id))) => Some(Self::Leaf(id)),
            (Self::Cluster(_), None) => Some(Self::Leaf(raw)),
            _ => None,
        }
    }
}

fn register<'a>(
    program: &'a Program,
    failures: &mut Vec<CompletionFailure>,
) -> BTreeMap<Key<'a>, BTreeSet<Key<'a>>> {
    let mut parents = BTreeMap::new();
    for leaf in &program.leaf {
        let key = Key::Leaf(&leaf.id);
        if leaf.id.trim().is_empty() {
            failures.push(CompletionFailure::HierarchyGap {
                parent: "program".into(),
                child: key.label(),
            });
        }
        if parents.insert(key, BTreeSet::new()).is_some() {
            failures.push(CompletionFailure::DuplicateLeaf(leaf.id.clone()));
        }
    }
    for node in &program.node {
        let Some(key) = Key::node(&node.kind, &node.id) else {
            failures.push(CompletionFailure::HierarchyGap {
                parent: "program".into(),
                child: format!("{}:{}", node.kind, node.id),
            });
            continue;
        };
        if node.id.trim().is_empty() || node.children.is_empty() {
            failures.push(CompletionFailure::HierarchyGap {
                parent: key.label(),
                child: String::new(),
            });
        }
        if parents.insert(key, BTreeSet::new()).is_some() {
            failures.push(CompletionFailure::DuplicateNode {
                kind: node.kind.clone(),
                id: node.id.clone(),
            });
        }
    }
    parents
}

fn connect<'a>(
    program: &'a Program,
    parents: &mut BTreeMap<Key<'a>, BTreeSet<Key<'a>>>,
    failures: &mut Vec<CompletionFailure>,
) {
    for node in &program.node {
        let Some(key) = Key::node(&node.kind, &node.id) else {
            continue;
        };
        for raw in &node.children {
            let Some(child) = key.child(raw) else {
                failures.push(CompletionFailure::HierarchyGap {
                    parent: key.label(),
                    child: raw.clone(),
                });
                continue;
            };
            let Some(incoming) = parents.get_mut(&child) else {
                failures.push(CompletionFailure::HierarchyGap {
                    parent: key.label(),
                    child: child.label(),
                });
                continue;
            };
            if !incoming.insert(key) {
                failures.push(CompletionFailure::DuplicateEdge {
                    parent: key.label(),
                    child: child.label(),
                });
            }
        }
    }
}

fn parents<'a>(
    program: &'a Program,
    root: Key<'a>,
) -> Result<BTreeMap<Key<'a>, BTreeSet<Key<'a>>>, Vec<CompletionFailure>> {
    let mut failures = Vec::new();
    let mut parents = register(program, &mut failures);
    connect(program, &mut parents, &mut failures);
    if !parents.contains_key(&root) {
        failures.push(CompletionFailure::HierarchyGap {
            parent: "program".into(),
            child: root.label(),
        });
    }
    for leaf in &program.leaf {
        let key = Key::Leaf(&leaf.id);
        let cluster = Key::Cluster(&leaf.cluster);
        if !parents.contains_key(&cluster) || parents[&key].iter().any(|&parent| parent != cluster)
        {
            failures.push(CompletionFailure::HierarchyGap {
                parent: key.label(),
                child: cluster.label(),
            });
        }
    }
    if !failures.is_empty() {
        return Err(failures);
    }
    let product = Key::Root("product");
    let authority = Key::Root("authority");
    if parents.contains_key(&product)
        && !parents
            .get(&authority)
            .is_some_and(|incoming| incoming.contains(&product))
    {
        return Err(vec![CompletionFailure::HierarchyGap {
            parent: product.label(),
            child: authority.label(),
        }]);
    }
    Ok(parents)
}

struct Reach {
    rooted: bool,
    selected: bool,
}

fn traverse<'a>(
    parents: &BTreeMap<Key<'a>, BTreeSet<Key<'a>>>,
    root: Key<'_>,
    selected: Key<'_>,
) -> Result<BTreeMap<Key<'a>, Reach>, Vec<CompletionFailure>> {
    let mut reach = BTreeMap::<Key<'_>, Reach>::new();
    let mut active = BTreeSet::new();
    let mut stack = Vec::new();
    let mut failures = Vec::new();
    for &start in parents.keys() {
        stack.push((start, false));
        while let Some((key, leaving)) = stack.pop() {
            if reach.contains_key(&key) {
                continue;
            }
            if !leaving && !active.insert(key) {
                return Err(vec![CompletionFailure::Cycle(key.label())]);
            }
            if !leaving {
                stack.push((key, true));
                stack.extend(parents[&key].iter().map(|&parent| (parent, false)));
                continue;
            }
            active.remove(&key);
            let mut paths = Reach {
                rooted: key == root,
                selected: key == selected,
            };
            for parent in &parents[&key] {
                paths.rooted |= reach[parent].rooted;
                paths.selected |= reach[parent].selected;
            }
            if !paths.rooted {
                failures.push(CompletionFailure::Unreachable(key.label()));
            }
            reach.insert(key, paths);
        }
    }
    if !failures.is_empty() {
        return Err(failures);
    }
    Ok(reach)
}

pub(super) fn select<'a>(
    program: &'a Program,
    scope: &CompletionScope,
) -> Result<Vec<&'a Leaf>, Vec<CompletionFailure>> {
    let root = Key::Root(&program.root);
    let parents = parents(program, root)?;
    let selected = match scope {
        CompletionScope::Root(id) => Key::Root(id),
        CompletionScope::Cluster(id) => Key::Cluster(id),
        CompletionScope::Leaf(id) => Key::Leaf(id),
    };
    if !parents.contains_key(&selected) {
        let (kind, id) = selected.parts();
        return Err(vec![CompletionFailure::UnknownScope {
            kind,
            id: id.into(),
        }]);
    }

    let reach = traverse(&parents, root, selected)?;
    Ok(program
        .leaf
        .iter()
        .filter(|leaf| reach[&Key::Leaf(&leaf.id)].selected)
        .collect())
}
