//! Join the replayed results to the original scan. A pair of bundles that
//! both omit the same binding must still fail reconciliation.
use crate::{SeastarError, SEASTAR_DECLARED_PROFILES};
use contracts_incremental::{
    obligations::{Evidence, EvidenceCoverage, Kind},
    BundledTargetVerdict,
};
use contracts_schema::AnnotationStatus;
use contracts_sidecar::{subsystem_for_relpath, SidecarFile};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

#[derive(Debug, Default, PartialEq, Eq, Serialize, Deserialize, Clone)]
pub struct SubsystemCoverage {
    pub targets: usize,
    pub verdict_counts: BTreeMap<String, usize>,
    pub targets_with_boundaries: usize,
    pub gate_method_checks: usize,
    pub deleted_call_checks: usize,
    pub evidence_coverage: EvidenceCoverage,
    pub scoped_checks: BTreeMap<Kind, usize>,
}

/// Profile ID, then subsystem. The additional counters can overlap verdicts.
pub type CoverageBySubsystem = BTreeMap<String, BTreeMap<String, SubsystemCoverage>>;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Binding<'a> {
    source: &'a str,
    sidecar: &'a str,
    digest: &'a str,
    name: &'a str,
    status: AnnotationStatus,
}

type Inventory<'a> = BTreeMap<(&'a str, &'a str), Binding<'a>>;

fn consume<'a>(
    expected: &mut Inventory<'a>,
    profile: &'a str,
    id: &'a str,
    row: Binding<'_>,
) -> Result<(), SeastarError> {
    match expected.remove(&(profile, id)) {
        Some(binding) if binding == row => Ok(()),
        Some(_) => Err(SeastarError::FullVerify(format!(
            "replay binding mismatch for {profile}/{id}"
        ))),
        None => Err(SeastarError::FullVerify(format!(
            "duplicate or unexpected replay target {profile}/{id}"
        ))),
    }
}

fn complete(expected: &Inventory<'_>) -> Result<(), SeastarError> {
    if let Some(((profile, id), _)) = expected.first_key_value() {
        return Err(SeastarError::FullVerify(format!(
            "missing replay target {profile}/{id}"
        )));
    }
    Ok(())
}

pub(crate) fn reconcile(
    sidecars: &[SidecarFile],
    targets: &[BundledTargetVerdict],
) -> Result<CoverageBySubsystem, SeastarError> {
    let mut expected = Inventory::new();
    for sc in sidecars {
        for block in &sc.target_blocks {
            let binding = Binding {
                source: &sc.source_relpath,
                sidecar: &sc.relpath,
                digest: &sc.sha256,
                name: &block.qualified_name,
                status: block.status,
            };
            let profiles: Vec<&str> = if block.effective_profiles.is_empty() {
                SEASTAR_DECLARED_PROFILES.to_vec()
            } else {
                block
                    .effective_profiles
                    .iter()
                    .map(String::as_str)
                    .collect()
            };
            for profile in profiles {
                let id = block.bind.id.as_str();
                if !SEASTAR_DECLARED_PROFILES.contains(&profile)
                    || expected.insert((profile, id), binding).is_some()
                {
                    return Err(SeastarError::FullVerify(format!(
                        "invalid or duplicate live binding {profile}/{id}"
                    )));
                }
            }
        }
    }
    let mut result = CoverageBySubsystem::new();
    for t in targets {
        consume(
            &mut expected,
            &t.profile_id,
            &t.target_id,
            Binding {
                source: &t.source_file,
                sidecar: &t.sidecar_file,
                digest: &t.sidecar_sha256,
                name: &t.qualified_name,
                status: t.annotation_status,
            },
        )?;
        let counts = result
            .entry(t.profile_id.clone())
            .or_default()
            .entry(subsystem_for_relpath(&t.source_file))
            .or_default();
        counts.targets += 1;
        *counts
            .verdict_counts
            .entry(t.outcome.to_string())
            .or_default() += 1;
        counts.targets_with_boundaries += usize::from(!t.matched_boundaries.is_empty());
        let evidence = Evidence::from_row(t)?;
        counts.evidence_coverage.record(evidence.as_ref());
        if let Some(e) = evidence {
            counts.gate_method_checks += usize::from(
                t.source_file == "include/seastar/core/gate.hh"
                    && e.facts.contains_key(&Kind::SourceSafety),
            );
            counts.deleted_call_checks += usize::from(e.facts.contains_key(&Kind::Declaration));
            for kind in e.facts.keys() {
                *counts.scoped_checks.entry(*kind).or_default() += 1;
            }
        }
    }
    complete(&expected)?;
    Ok(result)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn missing_duplicate_and_swapped_bindings_fail() {
        let row = Binding {
            source: "src/core/a.cc",
            sidecar: "src/core/a.cc.contracts.hpp",
            digest: "first",
            name: "seastar::a",
            status: AnnotationStatus::Ready,
        };
        let expected = Inventory::from([
            (("dev", "a"), row),
            (
                ("debug", "a"),
                Binding {
                    digest: "other",
                    ..row
                },
            ),
        ]);
        assert!(consume(&mut expected.clone(), "debug", "a", row).is_err());
        assert!(consume(
            &mut expected.clone(),
            "dev",
            "a",
            Binding {
                source: "src/net/a.cc",
                ..row
            }
        )
        .is_err());
        assert!(consume(&mut expected.clone(), "dev", "b", row).is_err());
        let mut pending = expected;
        consume(&mut pending, "dev", "a", row).unwrap();
        assert!(consume(&mut pending, "dev", "a", row).is_err());
        assert!(complete(&pending).is_err());
        consume(
            &mut pending,
            "debug",
            "a",
            Binding {
                digest: "other",
                ..row
            },
        )
        .unwrap();
        complete(&pending).unwrap();
    }
}
