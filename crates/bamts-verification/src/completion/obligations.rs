use std::{
    collections::{BTreeMap, BTreeSet},
    fmt, fs,
    io::{self, BufReader, Read},
    path::Path,
};

use serde::{
    Deserialize, Deserializer,
    de::{self, DeserializeSeed, MapAccess, SeqAccess, Visitor, value::MapAccessDeserializer},
};

use super::{CompletionFailure, CompletionScope, DigestReader, Leaf, ownership::open_artifact};
use crate::{
    ErrorCode, Result, VerificationError,
    ledger_wiring::{FORMAL_CATALOGS, assert_locked_p07_inventory, p07_universe},
    rebuild::{LEDGER_PATH, LEDGER_SCHEMA, LedgerProse, ObligationIndex},
    schema::{self, MANIFEST_PATH, VerificationManifest},
};

pub(super) struct Selection {
    pub catalogs: BTreeMap<String, Vec<String>>,
    pub index: ObligationIndex,
    pub manifest_sha256: String,
    pub source_ledger_sha256: String,
    pub ledger_sha256: String,
}

#[derive(Default)]
struct Claims {
    ids: BTreeSet<String>,
    exclusions: BTreeMap<String, (String, LedgerProse)>,
    malformed: Option<String>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Row {
    id: String,
    state: String,
    #[serde(default)]
    catalog: String,
    #[serde(default, deserialize_with = "present")]
    citation: Option<String>,
    #[serde(default, deserialize_with = "present")]
    owner: Option<String>,
    #[serde(default, deserialize_with = "present")]
    reason: Option<String>,
    #[serde(default, deserialize_with = "present")]
    matcher: Option<String>,
    #[serde(default, deserialize_with = "present")]
    public_surface: Option<String>,
}

fn present<'de, D: Deserializer<'de>>(d: D) -> std::result::Result<Option<String>, D::Error> {
    String::deserialize(d).map(Some)
}

struct RowMap;

impl<'de> DeserializeSeed<'de> for RowMap {
    type Value = Row;

    fn deserialize<D: Deserializer<'de>>(
        self,
        deserializer: D,
    ) -> std::result::Result<Row, D::Error> {
        deserializer.deserialize_map(self)
    }
}

impl<'de> Visitor<'de> for RowMap {
    type Value = Row;

    fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("a named ledger row")
    }

    fn visit_map<A: MapAccess<'de>>(self, map: A) -> std::result::Result<Row, A::Error> {
        Row::deserialize(MapAccessDeserializer::new(map))
    }
}

struct Scan<'a> {
    selected: &'a BTreeSet<&'a str>,
    failures: &'a mut Vec<CompletionFailure>,
}

impl Scan<'_> {
    fn record(&mut self, claims: &mut Claims, row: Row) {
        match row.state.as_str() {
            "PASS" => {
                if row.public_surface.is_some()
                    || row.citation.is_some()
                    || row.reason.is_some()
                    || row.owner.is_some()
                    || row.matcher.is_some()
                {
                    claims
                        .malformed
                        .get_or_insert_with(|| format!("unexpected PASS fields for {}", row.id));
                }
            }
            "INAPPLICABLE_LANGUAGE_SERVICE"
            | "INAPPLICABLE_OUT_OF_SCOPE_HOST_FEATURE"
            | "INAPPLICABLE_V8_INTERNAL" => {
                if row.public_surface.is_some() {
                    self.failures
                        .push(CompletionFailure::PublicReachabilityExclusion {
                            obligation: row.id,
                            state: row.state,
                        });
                } else {
                    let (Some(citation), Some(matcher), Some(reason), Some(owner)) =
                        (row.citation, row.matcher, row.reason, row.owner)
                    else {
                        claims
                            .malformed
                            .get_or_insert_with(|| format!("incomplete exclusion for {}", row.id));
                        return;
                    };
                    let prose = LedgerProse {
                        citation,
                        matcher,
                        reason,
                        owner,
                    };
                    claims.exclusions.insert(row.id, (row.state, prose));
                }
            }
            _ => self.failures.push(CompletionFailure::NonPassTerminal {
                obligation: row.id,
                state: row.state,
            }),
        }
    }
}

impl<'de> DeserializeSeed<'de> for &mut Scan<'_> {
    type Value = Claims;

    fn deserialize<D: Deserializer<'de>>(
        self,
        deserializer: D,
    ) -> std::result::Result<Claims, D::Error> {
        deserializer.deserialize_seq(self)
    }
}

impl<'de> Visitor<'de> for &mut Scan<'_> {
    type Value = Claims;

    fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("ledger rows")
    }

    fn visit_seq<A: SeqAccess<'de>>(self, mut seq: A) -> std::result::Result<Claims, A::Error> {
        let mut claims = Claims::default();
        while let Some(row) = seq.next_element_seed(RowMap)? {
            let Some((catalog, _)) = row.id.split_once(':') else {
                return Err(de::Error::custom("missing ledger catalog"));
            };
            if !self.selected.contains(catalog) {
                if self.selected.contains(row.catalog.as_str())
                    || !schema::CATALOG_NAMES.contains(&catalog)
                {
                    return Err(de::Error::custom(format!(
                        "unknown or inconsistent ledger catalog {}",
                        row.id
                    )));
                }
                continue;
            }
            if !claims.ids.insert(row.id.clone()) {
                return Err(de::Error::custom(format!(
                    "duplicate ledger row id {}",
                    row.id
                )));
            }
            if row.catalog != catalog {
                claims
                    .malformed
                    .get_or_insert_with(|| format!("incorrect catalog for {}", row.id));
            }
            self.record(&mut claims, row);
        }
        Ok(claims)
    }
}

impl<'de> Visitor<'de> for Scan<'_> {
    type Value = (String, Claims);

    fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("the completeness ledger")
    }

    fn visit_map<A: MapAccess<'de>>(
        mut self,
        mut map: A,
    ) -> std::result::Result<Self::Value, A::Error> {
        let mut schema = None;
        let mut digest = None;
        let mut claims = None;
        let mut states = None;
        while let Some(key) = map.next_key::<String>()? {
            match key.as_str() {
                "schema" if schema.is_none() => schema = Some(map.next_value::<String>()?),
                "manifest_sha256" if digest.is_none() => digest = Some(map.next_value::<String>()?),
                "rows" if claims.is_none() => claims = Some(map.next_value_seed(&mut self)?),
                "states" if states.is_none() => states = Some(map.next_value::<Vec<String>>()?),
                _ => {
                    return Err(de::Error::custom(format!(
                        "unknown or duplicate ledger field `{key}`"
                    )));
                }
            }
        }
        if schema.as_deref() != Some(LEDGER_SCHEMA) {
            return Err(de::Error::custom("wrong ledger schema"));
        }
        let mut claims = claims.ok_or_else(|| de::Error::missing_field("rows"))?;
        if states.as_deref().is_none_or(|s| {
            s.iter()
                .map(String::as_str)
                .ne(crate::rebuild::LEDGER_STATES)
        }) {
            claims
                .malformed
                .get_or_insert_with(|| "incorrect ledger state inventory".to_owned());
        }
        Ok((
            digest.ok_or_else(|| de::Error::missing_field("manifest_sha256"))?,
            claims,
        ))
    }
}

fn invalid(reason: impl Into<String>) -> VerificationError {
    VerificationError::new(ErrorCode::SetMismatch, reason)
}

fn bind(
    root: &Path,
    catalogs: &BTreeSet<&str>,
    claims: Claims,
    manifest_bytes: (String, &[u8]),
    ledger_sha256: String,
) -> Result<Selection> {
    let (manifest_sha256, bytes) = manifest_bytes;
    if let Some(reason) = claims.malformed {
        return Err(invalid(reason));
    }
    let path = root.join(MANIFEST_PATH);
    let manifest: VerificationManifest = schema::parse_json(&path, bytes)?;
    let (pins, digest) = schema::load_sources(root)?;
    let mut expected = schema::validate_manifest(&manifest, &path, &digest, &pins)?;
    expected.retain(|id| {
        id.split_once(':')
            .is_some_and(|(catalog, _)| catalogs.contains(catalog))
    });
    if expected != claims.ids || expected.is_empty() {
        return Err(schema::set_mismatch(
            "selected ledger obligations",
            &expected,
            &claims.ids,
        ));
    }
    drop(expected);
    if catalogs.iter().any(|name| FORMAL_CATALOGS.contains(name)) {
        assert_locked_p07_inventory(&p07_universe(&manifest)?)?;
    }
    let selected = manifest
        .catalogs
        .into_iter()
        .filter(|catalog| catalogs.contains(catalog.id.as_str()))
        .map(|catalog| (catalog.id, catalog.identifiers))
        .collect();
    let index = ObligationIndex::for_selection(root, &claims.ids, &selected)?;
    index.verify_exclusions(&claims.exclusions)?;
    Ok(Selection {
        catalogs: selected,
        index,
        manifest_sha256,
        source_ledger_sha256: digest,
        ledger_sha256,
    })
}

fn missing(root: &Path) -> bool {
    let mut path = root.to_owned();
    for part in Path::new(LEDGER_PATH) {
        path.push(part);
        match fs::symlink_metadata(&path) {
            Ok(metadata) if metadata.is_dir() => continue,
            Ok(_) => return false,
            Err(error) => return error.kind() == io::ErrorKind::NotFound,
        }
    }
    false
}

pub(super) fn select(
    root: &Path,
    scope: &CompletionScope,
    leaves: &[&Leaf],
    failures: &mut Vec<CompletionFailure>,
) -> Option<Selection> {
    let mut catalogs = leaves
        .iter()
        .flat_map(|leaf| leaf.catalogs.iter().map(String::as_str))
        .collect::<BTreeSet<_>>();
    if leaves
        .iter()
        .any(|leaf| leaf.checks.iter().any(|name| name == "release-evidence"))
    {
        catalogs.extend(schema::CATALOG_NAMES);
    }
    if catalogs.is_empty() {
        return None;
    }
    let id = "completeness-ledger";
    if missing(root) {
        failures.push(CompletionFailure::MissingReceipt { id: id.into() });
        return None;
    }
    let before = failures.len();
    let checked = (|| -> Result<Option<Selection>> {
        let mut ledger = DigestReader::open(root, LEDGER_PATH)?;
        let mut reader = serde_json::Deserializer::from_reader(BufReader::new(&mut ledger));
        let (digest, claims) = reader
            .deserialize_map(Scan {
                selected: &catalogs,
                failures,
            })
            .map_err(|e| invalid(e.to_string()))?;
        reader.end().map_err(|e| invalid(e.to_string()))?;
        let mut bytes = Vec::new();
        open_artifact(root, MANIFEST_PATH)?
            .read_to_end(&mut bytes)
            .map_err(|e| schema::io_error(&root.join(MANIFEST_PATH), e))?;
        if schema::sha256_hex(&bytes) != digest {
            failures.push(CompletionFailure::StaleEvidence { id: id.into() });
        } else if claims.ids.is_empty() {
            let (CompletionScope::Leaf(name)
            | CompletionScope::Cluster(name)
            | CompletionScope::Root(name)) = scope;
            failures.push(CompletionFailure::MissingReceipt { id: name.clone() });
        } else if before == failures.len() {
            return bind(root, &catalogs, claims, (digest, &bytes), ledger.sha256()).map(Some);
        }
        Ok(None)
    })();
    match checked {
        Ok(selection) => selection,
        Err(error) => {
            failures.truncate(before);
            failures.push(CompletionFailure::CheckFailed {
                id: id.into(),
                reason: error.to_string(),
            });
            None
        }
    }
}
