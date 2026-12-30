//! Fail-closed canonical registry diffing to detect dropped boundaries,
//! hollowed sources/patterns/assumptions, loosened verdicts, or weakened
//! progress policies.

use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

use crate::error::PolicyViolation;
use crate::model::{
    BoundaryClass, BoundaryEntry, BoundaryRegistry, RequiredAssumption, SourceDescriptor,
};

/// Structured output of diffing a `base` registry against a `head` registry.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DiffReport {
    pub status: String,
    pub base_entry_count: usize,
    pub head_entry_count: usize,
    pub added_boundaries: Vec<String>,
    pub dropped_boundaries: Vec<String>,
    pub regression_count: usize,
    pub regressions: Vec<PolicyViolation>,
}

impl DiffReport {
    pub fn passed(&self) -> bool {
        self.status == "passed" && self.regressions.is_empty()
    }
}

/// Compare `base` and `head` boundary registries and fail closed on any
/// regression:
/// - Dropped category or boundary entry ID
/// - Changed `boundary_kind`
/// - Downgraded `boundary_class` (`unverified-tcb` -> `specification-premise`)
/// - Hollowed `sources` (dropped source path, or `whole-file` narrowed to `symbol-scoped`)
/// - Hollowed `target_patterns` (dropped pattern)
/// - Hollowed `required_assumptions` (dropped assumption ID or changed category)
/// - Loosened `allowed_verdicts` (adding any new allowed verdict, e.g. `conditional` or `proved`)
/// - Loosened `forbidden_verdicts` (removing any forbidden verdict)
/// - Weakened `progress_policy` (`discharged_by_safety != false`, or
///   `requires_separate_progress_premises` relaxed from `true` to `false`)
///
/// Adding new boundary entries or tightening existing entries is allowed.
pub fn diff_registries(base: &BoundaryRegistry, head: &BoundaryRegistry) -> DiffReport {
    let mut regressions: Vec<PolicyViolation> = Vec::new();

    if base.kind != head.kind {
        regressions.push(PolicyViolation::new(
            "changed_registry_kind",
            format!(
                "registry kind changed from `{}` to `{}`",
                base.kind, head.kind
            ),
        ));
    }

    let head_cats: BTreeSet<&str> = head.categories.iter().map(|c| c.id.as_str()).collect();
    for cat in &base.categories {
        if !head_cats.contains(cat.id.as_str()) {
            regressions.push(PolicyViolation::new(
                "dropped_category",
                format!("boundary category `{}` was dropped from head registry", cat.id),
            ));
        }
    }

    let base_map: BTreeMap<&str, &BoundaryEntry> = base
        .entries
        .iter()
        .map(|e| (e.id.as_str(), e))
        .collect();
    let head_map: BTreeMap<&str, &BoundaryEntry> = head
        .entries
        .iter()
        .map(|e| (e.id.as_str(), e))
        .collect();

    let added_boundaries: Vec<String> = head_map
        .keys()
        .filter(|id| !base_map.contains_key(*id))
        .map(|id| (*id).to_string())
        .collect();

    let mut dropped_boundaries: Vec<String> = Vec::new();
    for (id, base_entry) in &base_map {
        let Some(head_entry) = head_map.get(id) else {
            dropped_boundaries.push((*id).to_string());
            regressions.push(
                PolicyViolation::new(
                    "dropped_boundary",
                    format!("boundary entry `{id}` present in base was dropped in head"),
                )
                .with_boundary(*id),
            );
            continue;
        };

        if base_entry.boundary_kind != head_entry.boundary_kind {
            regressions.push(
                PolicyViolation::new(
                    "changed_boundary_kind",
                    format!(
                        "boundary_kind changed from `{}` to `{}`",
                        base_entry.boundary_kind, head_entry.boundary_kind
                    ),
                )
                .with_boundary(*id),
            );
        }

        let base_class = base_entry.effective_boundary_class();
        let head_class = head_entry.effective_boundary_class();
        if base_class == BoundaryClass::UnverifiedTcb
            && head_class == BoundaryClass::SpecificationPremise
        {
            regressions.push(
                PolicyViolation::new(
                    "downgraded_boundary_class",
                    format!("boundary_class downgraded from `{base_class}` to `{head_class}`"),
                )
                .with_boundary(*id),
            );
        }

        // Check sources for hollowing or scope narrowing
        let head_sources: BTreeMap<&str, &SourceDescriptor> = head_entry
            .sources
            .iter()
            .map(|s| (s.path.as_str(), s))
            .collect();
        for base_src in &base_entry.sources {
            match head_sources.get(base_src.path.as_str()) {
                None => {
                    regressions.push(
                        PolicyViolation::new(
                            "hollowed_sources",
                            format!("source path `{}` was removed from boundary", base_src.path),
                        )
                        .with_boundary(*id),
                    );
                }
                Some(head_src) => {
                    if !base_src.generated && head_src.generated {
                        regressions.push(
                            PolicyViolation::new(
                                "weakened_source_generated_flag",
                                format!(
                                    "source `{}` changed from generated=false to generated=true",
                                    base_src.path
                                ),
                            )
                            .with_boundary(*id),
                        );
                    }
                    if base_src.scope == "whole-file" && head_src.scope != "whole-file" {
                        regressions.push(
                            PolicyViolation::new(
                                "narrowed_source_scope",
                                format!(
                                    "source `{}` scope narrowed from `whole-file` to `{}`",
                                    base_src.path, head_src.scope
                                ),
                            )
                            .with_boundary(*id),
                        );
                    }
                }
            }
        }

        // Check target_patterns for hollowing
        let head_patterns: BTreeSet<&str> = head_entry
            .target_patterns
            .iter()
            .map(String::as_str)
            .collect();
        for pat in &base_entry.target_patterns {
            if !head_patterns.contains(pat.as_str()) {
                regressions.push(
                    PolicyViolation::new(
                        "hollowed_target_patterns",
                        format!("target_pattern `{pat}` was removed from boundary"),
                    )
                    .with_boundary(*id),
                );
            }
        }

        // Check required_assumptions for hollowing or category drift
        let head_assumptions: BTreeMap<&str, &RequiredAssumption> = head_entry
            .required_assumptions
            .iter()
            .map(|a| (a.id.as_str(), a))
            .collect();
        for base_a in &base_entry.required_assumptions {
            match head_assumptions.get(base_a.id.as_str()) {
                None => {
                    regressions.push(
                        PolicyViolation::new(
                            "hollowed_required_assumptions",
                            format!("required assumption `{}` was removed", base_a.id),
                        )
                        .with_boundary(*id),
                    );
                }
                Some(head_a) => {
                    if base_a.category != head_a.category {
                        regressions.push(
                            PolicyViolation::new(
                                "weakened_required_assumption",
                                format!(
                                    "required assumption `{}` category changed from `{}` to `{}`",
                                    base_a.id, base_a.category, head_a.category
                                ),
                            )
                            .with_boundary(*id),
                        );
                    }
                }
            }
        }

        // Check allowed_verdicts for loosening
        let base_allowed: BTreeSet<&str> = base_entry
            .allowed_verdicts
            .iter()
            .map(String::as_str)
            .collect();
        for v in &head_entry.allowed_verdicts {
            if !base_allowed.contains(v.as_str()) {
                regressions.push(
                    PolicyViolation::new(
                        "loosened_allowed_verdicts",
                        format!("allowed_verdicts was loosened by adding `{v}`"),
                    )
                    .with_boundary(*id),
                );
            }
        }

        // Check forbidden_verdicts for loosening
        let head_forbidden: BTreeSet<&str> = head_entry
            .forbidden_verdicts
            .iter()
            .map(String::as_str)
            .collect();
        for v in &base_entry.forbidden_verdicts {
            if !head_forbidden.contains(v.as_str()) {
                regressions.push(
                    PolicyViolation::new(
                        "loosened_forbidden_verdicts",
                        format!("forbidden_verdicts was loosened by removing `{v}`"),
                    )
                    .with_boundary(*id),
                );
            }
        }

        // Check progress_policy for weakening
        if head_entry.progress_policy.discharged_by_safety {
            regressions.push(
                PolicyViolation::new(
                    "weakened_progress_policy",
                    "head sets progress_policy.discharged_by_safety = true",
                )
                .with_boundary(*id),
            );
        }
        if base_entry
            .progress_policy
            .requires_separate_progress_premises
            && !head_entry
                .progress_policy
                .requires_separate_progress_premises
        {
            regressions.push(
                PolicyViolation::new(
                    "weakened_progress_policy",
                    "progress_policy.requires_separate_progress_premises relaxed from true to false",
                )
                .with_boundary(*id),
            );
        }
    }

    let status = if regressions.is_empty() {
        "passed"
    } else {
        "failed"
    };

    DiffReport {
        status: status.to_string(),
        base_entry_count: base.entries.len(),
        head_entry_count: head.entries.len(),
        added_boundaries,
        dropped_boundaries,
        regression_count: regressions.len(),
        regressions,
    }
}
