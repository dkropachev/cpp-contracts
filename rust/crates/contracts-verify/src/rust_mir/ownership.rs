//! Rust MIR ownership verification passes:
//! - Loans: unique/shared reborrows, projected writes, aliasing conflicts (`Loans.antt`)
//! - Origins: lifetime outlives graph & local-escape detection
//! - Cleanup / drop-glue ordering: reverse-declaration & unwind descent (`Cleanup.antt`)
//! - Exit paths: normal / early-return / cancel / panic resource release (`Exits.antt`)
//! - Unsafe / FFI / external-call boundary obligations (`#219` boundary cap).

use contracts_schema::{AnnotationStatus, ProofStatus};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

use crate::model::{ActiveBoundary, ObligationSpec, VerificationDomain, VerificationTarget};

/// Borrow exclusivity kind.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum LoanKind {
    Shared,
    Unique,
}

/// Active loan / reborrow interval over an owned place.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LoanInterval {
    pub loan_id: String,
    pub place: String,
    pub start: u64,
    pub len: u64,
    pub kind: LoanKind,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub parent_loan: Option<String>,
    #[serde(default)]
    pub writes_through: bool,
}

/// Loan aliasing & reborrow audit report.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct LoanAuditReport {
    pub passed: bool,
    pub status: ProofStatus,
    pub conflicts: Vec<String>,
    pub targets: Vec<VerificationTarget>,
}

fn intervals_overlap(a_start: u64, a_len: u64, b_start: u64, b_len: u64) -> bool {
    if a_len == 0 || b_len == 0 {
        return false;
    }
    let a_end = a_start.saturating_add(a_len);
    let b_end = b_start.saturating_add(b_len);
    a_start < b_end && b_start < a_end
}

/// Check unique/shared loan intervals, reborrows, and projected writes for aliasing violations.
pub fn check_loans(
    target_id: &str,
    qualified_name: &str,
    source_file: &str,
    loans: &[LoanInterval],
) -> LoanAuditReport {
    let mut conflicts = Vec::new();
    let by_id: BTreeMap<&str, &LoanInterval> =
        loans.iter().map(|l| (l.loan_id.as_str(), l)).collect();

    for loan in loans {
        if loan.writes_through && loan.kind == LoanKind::Shared {
            conflicts.push(format!(
                "projected write through shared loan `{}` on place `{}`",
                loan.loan_id, loan.place
            ));
        }
        if let Some(ref parent_id) = loan.parent_loan {
            match by_id.get(parent_id.as_str()) {
                None => conflicts.push(format!(
                    "reborrow `{}` references unknown parent loan `{parent_id}`",
                    loan.loan_id
                )),
                Some(parent) => {
                    if parent.place != loan.place {
                        conflicts.push(format!(
                            "reborrow `{}` place `{}` differs from parent `{}` place `{}`",
                            loan.loan_id, loan.place, parent_id, parent.place
                        ));
                    }
                    if loan.kind == LoanKind::Unique && parent.kind == LoanKind::Shared {
                        conflicts.push(format!(
                            "unique reborrow `{}` cannot derive from shared loan `{parent_id}`",
                            loan.loan_id
                        ));
                    }
                    let l_end = loan.start.saturating_add(loan.len);
                    let p_end = parent.start.saturating_add(parent.len);
                    if loan.start < parent.start || l_end > p_end {
                        conflicts.push(format!(
                            "reborrow `{}` [{}..{}) escapes parent `{parent_id}` [{}..{})",
                            loan.loan_id, loan.start, l_end, parent.start, p_end
                        ));
                    }
                }
            }
        }
    }

    let mut targets = Vec::new();
    for (i, a) in loans.iter().enumerate() {
        for b in &loans[i + 1..] {
            if a.place != b.place {
                continue;
            }
            let is_reborrow_pair = a.parent_loan.as_deref() == Some(b.loan_id.as_str())
                || b.parent_loan.as_deref() == Some(a.loan_id.as_str());
            if is_reborrow_pair {
                continue;
            }
            if a.kind == LoanKind::Unique || b.kind == LoanKind::Unique {
                let overlap = intervals_overlap(a.start, a.len, b.start, b.len);
                if overlap {
                    conflicts.push(format!(
                        "aliasing conflict on `{}`: {:?} loan `{}` [{}..{}) overlaps {:?} loan `{}` [{}..{})",
                        a.place,
                        a.kind,
                        a.loan_id,
                        a.start,
                        a.start + a.len,
                        b.kind,
                        b.loan_id,
                        b.start,
                        b.start + b.len
                    ));
                }
                targets.push(VerificationTarget {
                    id: format!("{target_id}::loans::{}::{}", a.loan_id, b.loan_id),
                    qualified_name: qualified_name.to_string(),
                    source_file: source_file.to_string(),
                    domain: VerificationDomain::Loans,
                    annotation_status: AnnotationStatus::Ready,
                    obligation: ObligationSpec::LoansDisjoint {
                        start_a: a.start,
                        len_a: a.len,
                        start_b: b.start,
                        len_b: b.len,
                        expect_apart: true,
                    },
                    active_boundaries: Vec::new(),
                    internal_dependencies: Vec::new(),
                    async_progress: None,
                });
            }
        }
    }

    let passed = conflicts.is_empty();
    LoanAuditReport {
        passed,
        status: if passed {
            ProofStatus::Proved
        } else {
            ProofStatus::Violated
        },
        conflicts,
        targets,
    }
}

/// Lifetime / origin outlives constraint (`longer: shorter`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct OriginConstraint {
    pub longer: String,
    pub shorter: String,
    pub is_local_origin: bool,
    pub escapes_function: bool,
}

/// Origin / lifetime soundness audit report.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct OriginAuditReport {
    pub passed: bool,
    pub status: ProofStatus,
    pub violations: Vec<String>,
}

/// Check Rust MIR origin outlives constraints and reject local-origin escapes.
pub fn check_origins(
    constraints: &[OriginConstraint],
    return_origins: &[String],
) -> OriginAuditReport {
    let mut violations = Vec::new();
    let local_origins: BTreeSet<&str> = constraints
        .iter()
        .filter(|c| c.is_local_origin)
        .map(|c| c.longer.as_str())
        .collect();

    for c in constraints {
        if c.is_local_origin && c.escapes_function {
            violations.push(format!(
                "local origin `{}` escapes function scope via `{}`",
                c.longer, c.shorter
            ));
        }
        if c.longer == "'static" && c.is_local_origin {
            violations.push("local stack origin cannot satisfy `'static`".to_string());
        }
    }

    for ret in return_origins {
        if local_origins.contains(ret.as_str()) {
            violations.push(format!(
                "returned reference carries dangling local origin `{ret}`"
            ));
        }
    }

    let passed = violations.is_empty();
    OriginAuditReport {
        passed,
        status: if passed {
            ProofStatus::Proved
        } else {
            ProofStatus::Violated
        },
        violations,
    }
}

/// Drop-glue rank specification for recursive cleanup termination (`Cleanup.antt`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DropGlueSpec {
    pub target_id: String,
    pub qualified_name: String,
    pub source_file: String,
    pub owner_rank: u64,
    pub field_ranks: Vec<u64>,
    pub declared_locals: Vec<String>,
    pub observed_drop_order: Vec<String>,
}

/// Cleanup / drop-glue audit result.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct CleanupAuditReport {
    pub passed: bool,
    pub status: ProofStatus,
    pub violations: Vec<String>,
    pub target: VerificationTarget,
}

/// Check drop-glue strict rank descent and reverse-declaration drop ordering.
pub fn check_cleanup_drop_glue(spec: &DropGlueSpec) -> CleanupAuditReport {
    let mut violations = Vec::new();
    for &fr in &spec.field_ranks {
        if fr >= spec.owner_rank {
            violations.push(format!(
                "drop-glue field rank {fr} is not strictly less than owner rank {}",
                spec.owner_rank
            ));
        }
    }
    let expected_order: Vec<String> = spec.declared_locals.iter().rev().cloned().collect();
    if !spec.declared_locals.is_empty() && spec.observed_drop_order != expected_order {
        violations.push(format!(
            "drop order {:?} violates reverse declaration order {:?}",
            spec.observed_drop_order, expected_order
        ));
    }

    let target = VerificationTarget {
        id: spec.target_id.clone(),
        qualified_name: spec.qualified_name.clone(),
        source_file: spec.source_file.clone(),
        domain: VerificationDomain::Cleanup,
        annotation_status: AnnotationStatus::Ready,
        obligation: ObligationSpec::CleanupDescent {
            rank: spec.owner_rank,
            field_ranks: spec.field_ranks.clone(),
            expect_valid: true,
        },
        active_boundaries: Vec::new(),
        internal_dependencies: Vec::new(),
        async_progress: None,
    };

    let passed = violations.is_empty();
    CleanupAuditReport {
        passed,
        status: if passed {
            ProofStatus::Proved
        } else {
            ProofStatus::Violated
        },
        violations,
        target,
    }
}

/// Coroutine / function exit path kind.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum ExitPathKind {
    Normal,
    EarlyReturn,
    Cancel,
    Panic,
}

/// Resource acquisition & release accounting along one exit path.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ExitPathRecord {
    pub path_id: String,
    pub kind: ExitPathKind,
    pub acquired_sites: Vec<u64>,
    pub released_sites: Vec<u64>,
    pub capacity: u64,
}

/// Exit-path ownership release audit report.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct ExitPathAuditReport {
    pub passed: bool,
    pub status: ProofStatus,
    pub violations: Vec<String>,
    pub target: VerificationTarget,
}

/// Audit all normal, early-return, cancellation, and panic exit paths to ensure
/// zero leaked resources and zero double-releases.
pub fn check_exit_paths(
    target_id: &str,
    qualified_name: &str,
    source_file: &str,
    paths: &[ExitPathRecord],
) -> ExitPathAuditReport {
    let mut violations = Vec::new();
    if paths.is_empty() {
        violations.push("exit-path audit requires at least one modeled exit path".to_string());
    }
    let mut primary_site = 1u64;
    let mut primary_cap = 4u64;

    for p in paths {
        if let Some(&s) = p.acquired_sites.first() {
            primary_site = s;
            primary_cap = p.capacity.max(1);
        }
        let mut live: BTreeMap<u64, usize> = BTreeMap::new();
        for &site in &p.acquired_sites {
            *live.entry(site).or_insert(0) += 1;
        }
        for &site in &p.released_sites {
            match live.get_mut(&site) {
                Some(cnt) if *cnt > 0 => *cnt -= 1,
                _ => violations.push(format!(
                    "exit path `{}` ({:?}) double-released or released unacquired site {site}",
                    p.path_id, p.kind
                )),
            }
        }
        for (site, remaining) in live {
            if remaining > 0 {
                violations.push(format!(
                    "exit path `{}` ({:?}) leaked {remaining} live resource(s) at site {site}",
                    p.path_id, p.kind
                ));
            }
        }
    }

    let passed = violations.is_empty();
    let target = VerificationTarget {
        id: target_id.to_string(),
        qualified_name: qualified_name.to_string(),
        source_file: source_file.to_string(),
        domain: VerificationDomain::Exits,
        annotation_status: AnnotationStatus::Ready,
        obligation: ObligationSpec::ExitsOwnership {
            site: primary_site,
            initial_bytes: 0,
            capacity: primary_cap,
            expected_result: if passed { 1 } else { 0 },
        },
        active_boundaries: Vec::new(),
        internal_dependencies: Vec::new(),
        async_progress: None,
    };

    ExitPathAuditReport {
        passed,
        status: if passed {
            ProofStatus::Proved
        } else {
            ProofStatus::Violated
        },
        violations,
        target,
    }
}

/// Unsafe / FFI / external-call boundary item discovered in Rust MIR.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct UnsafeBoundarySite {
    pub site_id: String,
    pub category: String,
    pub symbol: String,
    pub safety_invariant: String,
}

/// Convert Rust MIR unsafe/FFI/external sites into `#219` `ActiveBoundary` records
/// so downstream verification verdicts are capped at `ProofStatus::Conditional`.
pub fn audit_unsafe_boundaries(sites: &[UnsafeBoundarySite]) -> Vec<ActiveBoundary> {
    sites
        .iter()
        .map(|s| ActiveBoundary {
            boundary_id: s.site_id.clone(),
            category: s.category.clone(),
            reason: format!("unsafe/FFI boundary `{}` outside pure safe MIR", s.symbol),
            assumption_text: s.safety_invariant.clone(),
        })
        .collect()
}
