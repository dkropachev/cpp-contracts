//! For every admissible pairing, the selected implementation must implement
//! the operation requested by the source and retain its cleanup role. The
//! drop place type and the type passed to glue come from different records.
use super::Mapping;
use contracts_antt::AnTTProjectInput;
use contracts_schema::canonical_json_sha256;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

pub(super) fn project(sites: &[Mapping], digest: &str) -> Option<AnTTProjectInput> {
    let name = format!("poll_dispatch_{digest}");
    let mut operations = BTreeSet::new();
    let mut implementations = BTreeMap::new();
    let mut cases = String::new();
    let mut expected = String::from("abbrev pub required : Pairing → Obligation\n");
    let mut actual = String::from("abbrev pub dispatched : Pairing → Obligation\n");
    let mut proof = format!("pub {name} : (p : Pairing) → dispatched p ≡ required p\n");
    let phase = |cleanup| if cleanup { "cleanup" } else { "normal" };
    for source in sites {
        if source.candidates.is_empty() || source.diagnostic.is_some() {
            return None;
        }
        for candidate in &source.candidates {
            let edge = &candidate.edge;
            let (kind, requested, selected) = match &candidate.drop_type {
                Some(place) => ("drop", place.as_str(), edge["drop_type"].as_str()?),
                None => (
                    "method",
                    source.origin["method"].as_str()?,
                    edge["trait_item"].as_str()?,
                ),
            };
            let op = |id: &str| format!("{kind}_{}", contracts_schema::sha256_bytes(id.as_bytes()));
            let required = op(requested);
            let implemented = op(selected);
            operations.insert(required.clone());
            operations.insert(implemented.clone());
            let body = canonical_json_sha256(&(
                &edge["kind"],
                &edge["callee"],
                &edge["provider"],
                &edge["substitution"],
                &edge["symbol"],
                &edge["shim"],
                &edge["drop_type"],
            ))
            .ok()?;
            if implementations
                .insert(body.clone(), implemented.clone())
                .is_some_and(|old| old != implemented)
            {
                return None;
            }
            let case = format!("source{}_bb{}", source.source_block, candidate.block);
            writeln!(cases, "  {case} : Pairing").ok()?;
            writeln!(
                expected,
                "required {case} = {} {required}",
                phase(source.cleanup)
            )
            .ok()?;
            writeln!(
                actual,
                "dispatched {case} = {} (implements body_{body})",
                phase(edge["cleanup"].as_bool()?)
            )
            .ok()?;
            writeln!(proof, "{name} {case} = refl").ok()?;
        }
    }
    if cases.is_empty() {
        return None;
    }
    let mut text =
        String::from("from std.Path use ◌≡◌, refl\n\npub data Operation : Type 0 where\n");
    for op in operations {
        writeln!(text, "  {op} : Operation").ok()?;
    }
    text.push_str("\npub data Implementation : Type 0 where\n");
    for body in implementations.keys() {
        writeln!(text, "  body_{body} : Implementation").ok()?;
    }
    text.push_str("\nabbrev pub implements : Implementation → Operation\n");
    for (body, op) in implementations {
        writeln!(text, "implements body_{body} = {op}").ok()?;
    }
    writeln!(
        text,
        "
pub data Obligation : Type 0 where
  normal : Operation → Obligation
  cleanup : Operation → Obligation

pub data Pairing : Type 0 where
{cases}
{expected}
{actual}
{proof}"
    )
    .ok()?;
    let mut project = AnTTProjectInput::new("obligations");
    project.add_file("src/Lib.antt", text);
    project.show_theorem(format!("obligations.{name}"));
    Some(project)
}
