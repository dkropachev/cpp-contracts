//! Attribute decoded object bodies to rustc's full codegen inventory. The
//! archive inspected for candidate counts must match the bytes read here.
use super::{
    lowering::Claim,
    paths::{Instance, Row},
    RustM2ProfileEvidence,
};
use contracts_exec::{
    rust_m2::{
        parse_rlib_members,
        paths::{
            object::{check, Abi, Code, Correspondence, Extra},
            Input,
        },
    },
    target_x86_64::parse_elf64_object_bytes,
};
use contracts_schema::{
    canonical_json_sha256, is_valid_sha256_hex, read_regular_bytes, sha256_bytes, ProofStatus,
};
use serde::{Deserialize, Serialize};
use std::{collections::BTreeMap, fmt::Write, path::Path};

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Record {
    pub(super) definition: String,
    pub(super) unit: String,
    pub(super) symbol: String,
    pub(super) status: ProofStatus,
    pub(super) outcome: Outcome,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields, tag = "kind", rename_all = "kebab-case")]
pub(super) enum Outcome {
    Unsupported {
        reason: String,
    },
    Pointwise,
    Paths {
        code: Box<Code>,
        extra: Option<Box<Extra>>,
        relation: Box<Correspondence>,
    },
}

// Downstream composition may consume only checked transfers with no open
// call targets. A pointwise proof has its own object in lowering::Claim.
pub(super) fn proved_code(r: &Record) -> Option<&Code> {
    match &r.outcome {
        Outcome::Paths { code, relation, .. }
            if r.status == ProofStatus::Proved
                && relation.vtable_byte_offset.is_none()
                && relation.abi != Abi::Dispatch =>
        {
            Some(code)
        }
        _ => None,
    }
}

impl Outcome {
    fn status(&self) -> ProofStatus {
        match self {
            Self::Unsupported { .. } => ProofStatus::Unproved,
            Self::Paths { relation, .. } if relation.abi == Abi::Dispatch => {
                ProofStatus::Conditional
            }
            _ => ProofStatus::Proved,
        }
    }
}

fn pointwise(i: &Instance, claims: &[Claim]) -> bool {
    claims.iter().any(|c| {
        c.has_machine_proof()
            && c.llvm_identity(&i.definition) == Some((i.unit.as_str(), i.symbol.as_str()))
    })
}
fn words<'a>(i: &Instance, rows: &'a BTreeMap<String, Row>) -> Option<&'a Input> {
    match rows.get(&i.definition) {
        Some(Row::WordPaths { input, .. }) if input.unit == i.unit && input.symbol == i.symbol => {
            Some(input)
        }
        _ => None,
    }
}

pub(super) fn observe(
    archive: &Path,
    digest: &str,
    ids: &[Instance],
    rows: &BTreeMap<String, Row>,
    extras: &BTreeMap<String, Extra>,
    claims: &[Claim],
) -> Result<Vec<Record>, String> {
    if ids.is_empty() {
        return Ok(Vec::new());
    }
    let bytes = read_regular_bytes(archive).map_err(|e| e.to_string())?;
    if sha256_bytes(&bytes) != digest {
        return Err("Rust archive changed between reads".into());
    }
    let members = parse_rlib_members(&bytes).map_err(|e| e.to_string())?;
    let mut objects = BTreeMap::new();
    let mut records = Vec::with_capacity(ids.len());
    for i in ids {
        let mut lower = || -> Result<Outcome, String> {
            if pointwise(i, claims) {
                return Ok(Outcome::Pointwise);
            }
            let word = words(i, rows);
            let extra = extras
                .get(&i.definition)
                .filter(|e| e.emitted.symbol == i.symbol && e.emitted.unit == i.unit);
            if word.is_none() && extra.is_none() {
                return Err("no applicable LLVM body for this exact compiler instance".into());
            }
            let suffix = format!(".{}.rcgu.o", i.unit);
            let mut matching = members.values().filter(|m| m.name.ends_with(&suffix));
            let member = matching.next().ok_or("no matching object member")?;
            if matching.next().is_some() {
                return Err("ambiguous object member".into());
            }
            let parsed = objects.entry(&member.name).or_insert_with(|| {
                parse_elf64_object_bytes(&bytes[member.offset..member.end], &member.name)
                    .map_err(|e| e.to_string())
            });
            let obj = parsed.as_ref().map_err(Clone::clone)?;
            let code = Code::capture(obj, member, &i.symbol)?;
            let relation = check(&code, word, extra)?;
            Ok(Outcome::Paths {
                code: Box::new(code),
                extra: extra.cloned().map(Box::new),
                relation: Box::new(relation),
            })
        };
        let outcome = lower().unwrap_or_else(|reason| Outcome::Unsupported { reason });
        records.push(Record {
            unit: i.unit.clone(),
            symbol: i.symbol.clone(),
            definition: i.definition.clone(),
            status: outcome.status(),
            outcome,
        });
    }
    Ok(records)
}

pub(super) fn append(
    source: &mut String,
    profiles: &[RustM2ProfileEvidence],
) -> Result<Vec<String>, String> {
    let mut names = Vec::new();
    for p in profiles {
        if p.llvm_to_machine.len() != p.llvm_instances.len() {
            return Err(format!("incomplete object inventory for {}", p.profile));
        }
        // Removing the same unsupported row from both parallel lists
        // must also fail. Recompute the exact list rustc originally sent.
        let inventory = p
            .llvm_to_machine
            .iter()
            .map(|r| (&r.unit, &r.symbol, &r.definition))
            .collect::<Vec<_>>();
        let expected = canonical_json_sha256(&inventory).map_err(|e| e.to_string())?;
        if p.codegen_instances_sha256.as_ref() != Some(&expected) {
            return Err(format!("changed codegen inventory for {}", p.profile));
        }
        let digest = canonical_json_sha256(p).map_err(|e| e.to_string())?;
        for (r, i) in p.llvm_to_machine.iter().zip(&p.llvm_instances) {
            let bad =
                |reason: &str| format!("{} {} {}: {reason}", p.profile, r.definition, r.symbol);
            if i.unit != r.unit
                || i.symbol != r.symbol
                || i.definition != r.definition
                || r.status != r.outcome.status()
                || pointwise(i, &p.source_to_optimized) != matches!(r.outcome, Outcome::Pointwise)
            {
                return Err(bad("invalid object identity or promoted proof"));
            }
            let Outcome::Paths {
                code,
                extra,
                relation,
            } = &r.outcome
            else {
                continue;
            };
            if !p.rlib_sha256.as_deref().is_some_and(is_valid_sha256_hex)
                || (proved_code(r).is_none() && r.status != ProofStatus::Conditional)
                || extra.as_ref().is_some_and(|e| {
                    e.origin.definition != r.definition
                        || e.emitted.unit != r.unit
                        || e.emitted.symbol != r.symbol
                        || p.llvm_partitions.get(&e.partition) != Some(&e.partition_sha256)
                })
            {
                return Err(bad("unbound LLVM or object instance"));
            }
            let current =
                check(code, words(i, &p.mir_to_llvm), extra.as_deref()).map_err(|e| bad(&e))?;
            if current != **relation {
                return Err(bad("stale decoded graph or machine transfer"));
            }
            let hash = canonical_json_sha256(&(&digest, r)).map_err(|e| e.to_string())?;
            let mut emit = |label: &str, llvm: &str, x86: &str| {
                let name = format!("{label}_{hash}");
                writeln!(source,"\npub {name} : (x y arg n i acc elem : ℕ) → {llvm} ≡ {x86}\n{name} x y arg n i acc elem = refl").unwrap();
                names.push(format!("rust_m2_cert.{name}"));
            };
            emit("machine", &current.llvm.entry, &current.machine.entry);
            match (&current.llvm.step, &current.machine.step) {
                (Some(a), Some(b)) => {
                    emit("iteration", a, b);
                    // Both induction checks require a step of exactly one
                    // word. The LLVM length range bounds the byte offset.
                    writeln!(
                        source,
                        "
pub cursor_{hash} : (i n : ℕ) → i < n → i + 1 ≤ n
cursor_{hash} i n valid = omega

pub rank_{hash} : (i n : ℕ) → i < n → n - (i + 1) < n - i
rank_{hash} i n valid = omega

pub extent_{hash} : (n : ℕ) → n < 1152921504606846976 → n * 8 < 9223372036854775808
extent_{hash} n valid = omega"
                    )
                    .unwrap();
                    for label in ["cursor", "rank", "extent"] {
                        names.push(format!("rust_m2_cert.{label}_{hash}"));
                    }
                }
                (None, None) => (),
                _ => return Err(bad("missing loop induction step")),
            }
        }
    }
    Ok(names)
}

#[cfg(test)]
mod tests;
