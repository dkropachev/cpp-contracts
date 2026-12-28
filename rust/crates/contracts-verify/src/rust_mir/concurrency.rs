//! Rust MIR concurrency, synchronization, interference, dispatch, specialization,
//! and external-call discharge passes:
//! - Synchronization primitives & ranked lock-order deadlock checking (`Interference.antt`)
//! - Atomic memory ordering strength validation
//! - Stream/slot bit non-interference checks (`Memory.antt`)
//! - Callback/closure target admission dispatch (`Callback.antt`)
//! - Trait-object / generic specialization binding (`Specialization.antt`)
//! - External call discharge with mandatory `#219` boundary cap (`External.antt`).

use contracts_schema::{AnnotationStatus, ProofStatus};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

use crate::model::{ActiveBoundary, ObligationSpec, VerificationDomain, VerificationTarget};

/// Rust atomic memory ordering lattice (`Relaxed < Acquire/Release < AcqRel < SeqCst`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum AtomicOrdering {
    Relaxed,
    Acquire,
    Release,
    AcqRel,
    SeqCst,
}

impl AtomicOrdering {
    /// Returns `true` iff `self` is at least as strong as `required`.
    pub const fn satisfies(self, required: Self) -> bool {
        match required {
            Self::Relaxed => true,
            Self::Acquire => matches!(self, Self::Acquire | Self::AcqRel | Self::SeqCst),
            Self::Release => matches!(self, Self::Release | Self::AcqRel | Self::SeqCst),
            Self::AcqRel => matches!(self, Self::AcqRel | Self::SeqCst),
            Self::SeqCst => matches!(self, Self::SeqCst),
        }
    }
}

/// Atomic operation audited against its required contract ordering.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct AtomicOpSpec {
    pub site_id: String,
    pub operation: String,
    pub actual: AtomicOrdering,
    pub required: AtomicOrdering,
}

/// Atomic ordering audit report.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct AtomicOrderingReport {
    pub passed: bool,
    pub status: ProofStatus,
    pub violations: Vec<String>,
}

/// Check that every atomic operation meets or exceeds its required memory ordering.
pub fn check_atomic_orderings(ops: &[AtomicOpSpec]) -> AtomicOrderingReport {
    let mut violations = Vec::new();
    for op in ops {
        if !op.actual.satisfies(op.required) {
            violations.push(format!(
                "atomic `{}` at `{}` uses {:?}, weaker than required {:?}",
                op.operation, op.site_id, op.actual, op.required
            ));
        }
    }
    let passed = violations.is_empty();
    AtomicOrderingReport {
        passed,
        status: if passed {
            ProofStatus::Proved
        } else {
            ProofStatus::Violated
        },
        violations,
    }
}

/// Lock acquisition order edge (`holder_rank -> acquired_rank`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LockOrderSpec {
    pub target_id: String,
    pub qualified_name: String,
    pub source_file: String,
    pub locks: BTreeMap<String, u64>,
    pub acquisitions: Vec<(String, String)>,
    pub ordered_atomic: bool,
}

/// Lock ordering & interference check result.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct InterferenceCheckResult {
    pub passed: bool,
    pub status: ProofStatus,
    pub violations: Vec<String>,
    pub target: VerificationTarget,
}

/// Verify strict lock-rank ordering across concurrent acquisitions (deadlock freedom)
/// and emit a constructive `VerificationDomain::Interference` target.
pub fn check_lock_ordering(spec: &LockOrderSpec) -> InterferenceCheckResult {
    let mut violations = Vec::new();
    let mut actor_rank = 0u64;

    for (from, to) in &spec.acquisitions {
        match (spec.locks.get(from), spec.locks.get(to)) {
            (Some(&r_from), Some(&r_to)) => {
                actor_rank = r_from;
                if r_from >= r_to {
                    violations.push(format!(
                        "lock-order inversion: acquiring `{to}` (rank {r_to}) while holding `{from}` (rank {r_from})"
                    ));
                }
            }
            _ => violations.push(format!(
                "lock acquisition (`{from}` -> `{to}`) references unranked lock"
            )),
        }
    }

    if !spec.ordered_atomic {
        violations.push("shared synchronization slot lacks ordered atomic acquire/release".to_string());
    }

    let passed = violations.is_empty();
    let target = VerificationTarget {
        id: spec.target_id.clone(),
        qualified_name: spec.qualified_name.clone(),
        source_file: spec.source_file.clone(),
        domain: VerificationDomain::Interference,
        annotation_status: AnnotationStatus::Ready,
        obligation: ObligationSpec::InterferenceOrder {
            actor_rank: if passed { actor_rank.min(3) } else { 1 },
            lock_rank: if passed {
                (actor_rank.min(3)) + 1
            } else {
                0
            },
            ordered_atomic: spec.ordered_atomic,
        },
        active_boundaries: Vec::new(),
        internal_dependencies: Vec::new(),
        async_progress: None,
    };

    InterferenceCheckResult {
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

/// Stream/slot bit interference specification (`Memory.antt`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct StreamSlotSpec {
    pub target_id: String,
    pub qualified_name: String,
    pub source_file: String,
    pub actor_a_bits: BTreeSet<u32>,
    pub actor_b_bits: BTreeSet<u32>,
}

/// Stream/slot non-interference check result.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct StreamSlotResult {
    pub passed: bool,
    pub status: ProofStatus,
    pub overlapping_bits: Vec<u32>,
    pub target: VerificationTarget,
}

/// Verify disjointness of one-hot stream/slot ownership bits between concurrent actors.
pub fn check_stream_slot_interference(spec: &StreamSlotSpec) -> StreamSlotResult {
    let overlapping_bits: Vec<u32> = spec
        .actor_a_bits
        .intersection(&spec.actor_b_bits)
        .copied()
        .collect();
    let passed = overlapping_bits.is_empty();
    let target = VerificationTarget {
        id: spec.target_id.clone(),
        qualified_name: spec.qualified_name.clone(),
        source_file: spec.source_file.clone(),
        domain: VerificationDomain::Memory,
        annotation_status: AnnotationStatus::Ready,
        obligation: ObligationSpec::MemoryBitProjection {
            same_bit: false,
            new_value: true,
            old_value: false,
            expected: !passed,
        },
        active_boundaries: Vec::new(),
        internal_dependencies: Vec::new(),
        async_progress: None,
    };
    StreamSlotResult {
        passed,
        status: if passed {
            ProofStatus::Proved
        } else {
            ProofStatus::Violated
        },
        overlapping_bits,
        target,
    }
}

/// Callback / closure dispatch table specification (`Callback.antt`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CallbackDispatchSpec {
    pub target_id: String,
    pub qualified_name: String,
    pub source_file: String,
    pub invoked_target: u64,
    pub admitted_targets: Vec<u64>,
}

/// Callback dispatch check result.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct CallbackDispatchResult {
    pub passed: bool,
    pub status: ProofStatus,
    pub diagnostic: Option<String>,
    pub target: VerificationTarget,
}

/// Check that every indirect callback/closure invocation hits an admitted target.
pub fn check_callback_dispatch(spec: &CallbackDispatchSpec) -> CallbackDispatchResult {
    let admitted = spec.admitted_targets.contains(&spec.invoked_target);
    let target = VerificationTarget {
        id: spec.target_id.clone(),
        qualified_name: spec.qualified_name.clone(),
        source_file: spec.source_file.clone(),
        domain: VerificationDomain::Callback,
        annotation_status: AnnotationStatus::Ready,
        obligation: ObligationSpec::CallbackAdmit {
            target: spec.invoked_target,
            known_targets: spec.admitted_targets.clone(),
        },
        active_boundaries: Vec::new(),
        internal_dependencies: Vec::new(),
        async_progress: None,
    };
    CallbackDispatchResult {
        passed: admitted,
        status: if admitted {
            ProofStatus::Proved
        } else {
            ProofStatus::Violated
        },
        diagnostic: if admitted {
            None
        } else {
            Some(format!(
                "callback target {} not in admitted set {:?}",
                spec.invoked_target, spec.admitted_targets
            ))
        },
        target,
    }
}

/// Trait-object / generic specialization binding check (`Specialization.antt`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SpecializationBindingSpec {
    pub target_id: String,
    pub qualified_name: String,
    pub source_file: String,
    pub generic_def: String,
    pub concrete_type_args: Vec<String>,
    pub releases_resources: bool,
    pub destructor_no_unwind: bool,
}

/// Specialization binding check result.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct SpecializationResult {
    pub passed: bool,
    pub status: ProofStatus,
    pub violations: Vec<String>,
    pub target: VerificationTarget,
}

/// Check generic/trait-object specialization binding and cleanup trace soundness.
pub fn check_specialization_binding(spec: &SpecializationBindingSpec) -> SpecializationResult {
    let mut violations = Vec::new();
    if spec.concrete_type_args.is_empty() {
        violations.push(format!(
            "specialization of `{}` lacks concrete monomorphized type arguments",
            spec.generic_def
        ));
    }
    if !spec.releases_resources {
        violations.push(format!(
            "specialized cleanup for `{}` fails to release owned resources",
            spec.generic_def
        ));
    }
    if !spec.destructor_no_unwind {
        violations.push(format!(
            "specialized destructor for `{}` may unwind during cleanup",
            spec.generic_def
        ));
    }
    let passed = violations.is_empty();
    let target = VerificationTarget {
        id: spec.target_id.clone(),
        qualified_name: spec.qualified_name.clone(),
        source_file: spec.source_file.clone(),
        domain: VerificationDomain::Specialization,
        annotation_status: AnnotationStatus::Ready,
        obligation: ObligationSpec::SpecializationFinish {
            release: spec.releases_resources,
            dtor_ok: spec.destructor_no_unwind,
            expect_dropped_normal: true,
        },
        active_boundaries: Vec::new(),
        internal_dependencies: Vec::new(),
        async_progress: None,
    };
    SpecializationResult {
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

/// External / opaque callee discharge specification (`External.antt` + `#219` boundary).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ExternalCallSpec {
    pub target_id: String,
    pub qualified_name: String,
    pub source_file: String,
    pub callee_symbol: String,
    pub abi_assumption: String,
    pub pc: u64,
    pub dst: u64,
    pub state: u64,
    pub work: u64,
    pub payload: u64,
    pub expected_work: u64,
}

/// External call discharge check result (strictly capped at `ProofStatus::Conditional`).
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct ExternalCallResult {
    pub passed: bool,
    pub status: ProofStatus,
    pub target: VerificationTarget,
}

/// Check external callee resume contract and attach a mandatory `#219` `ActiveBoundary`.
pub fn check_external_call_discharge(spec: &ExternalCallSpec) -> ExternalCallResult {
    let matches_work = spec.work == spec.expected_work;
    let boundary = ActiveBoundary {
        boundary_id: format!("external-call::{}", spec.callee_symbol),
        category: "external-abi".to_string(),
        reason: format!("opaque external callee `{}` outside verified MIR", spec.callee_symbol),
        assumption_text: spec.abi_assumption.clone(),
    };
    let target = VerificationTarget {
        id: spec.target_id.clone(),
        qualified_name: spec.qualified_name.clone(),
        source_file: spec.source_file.clone(),
        domain: VerificationDomain::External,
        annotation_status: AnnotationStatus::Ready,
        obligation: ObligationSpec::ExternalResume {
            pc: spec.pc,
            dst: spec.dst,
            state: spec.state,
            work: spec.work,
            payload: spec.payload,
            expected_work: spec.expected_work,
        },
        active_boundaries: vec![boundary],
        internal_dependencies: Vec::new(),
        async_progress: None,
    };
    ExternalCallResult {
        passed: matches_work,
        status: if matches_work {
            ProofStatus::Conditional
        } else {
            ProofStatus::Violated
        },
        target,
    }
}
