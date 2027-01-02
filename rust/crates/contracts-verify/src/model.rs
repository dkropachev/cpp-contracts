//! Unified verification domain model covering all four source verification
//! families:
//! - `verification/*` (scalar, structured, collections, transfer, cleanup, exits,
//!   callback, boundary, interference, loans, memory, events, specialization, external)
//! - `lifetime/*` (lifetime state/cleanup, loops/invariants)
//! - `asynchronous/*` (frame lifetime, temporal safety, conditional progress)
//! - `preservation/*` (source-to-IR scalar, state, and loop preservation)

use contracts_antt::AnTTReceipt;
use contracts_frontend_rust::SharedVerificationUnit;
use contracts_schema::{AnnotationStatus, ProgressRecord, ProofStatus, TheoremStrength};
use serde::{Deserialize, Serialize};
use std::fmt;

use crate::vc::ConcreteCounterexample;

/// The four top-level verification domain families.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum DomainFamily {
    Verification,
    Lifetime,
    Asynchronous,
    Preservation,
}

impl fmt::Display for DomainFamily {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Verification => f.write_str("verification"),
            Self::Lifetime => f.write_str("lifetime"),
            Self::Asynchronous => f.write_str("asynchronous"),
            Self::Preservation => f.write_str("preservation"),
        }
    }
}

/// Specific verification domain backed by one or more SHA-256 pinned `.antt` libraries.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum VerificationDomain {
    // verification/*
    Scalar,
    Structured,
    Collections,
    Transfer,
    Cleanup,
    Exits,
    Callback,
    Boundary,
    Interference,
    Loans,
    Memory,
    Events,
    Specialization,
    External,
    // lifetime/*
    Lifetime,
    Loops,
    // asynchronous/*
    AsyncFrameLifetime,
    AsyncTemporalSafety,
    AsyncConditionalProgress,
    // preservation/*
    PreservationScalar,
    PreservationState,
    PreservationLoops,
}

impl VerificationDomain {
    /// All 22 verification domains in canonical order.
    pub const ALL: &'static [VerificationDomain] = &[
        Self::Scalar,
        Self::Structured,
        Self::Collections,
        Self::Transfer,
        Self::Cleanup,
        Self::Exits,
        Self::Callback,
        Self::Boundary,
        Self::Interference,
        Self::Loans,
        Self::Memory,
        Self::Events,
        Self::Specialization,
        Self::External,
        Self::Lifetime,
        Self::Loops,
        Self::AsyncFrameLifetime,
        Self::AsyncTemporalSafety,
        Self::AsyncConditionalProgress,
        Self::PreservationScalar,
        Self::PreservationState,
        Self::PreservationLoops,
    ];

    /// Top-level domain family.
    pub const fn family(self) -> DomainFamily {
        match self {
            Self::Scalar
            | Self::Structured
            | Self::Collections
            | Self::Transfer
            | Self::Cleanup
            | Self::Exits
            | Self::Callback
            | Self::Boundary
            | Self::Interference
            | Self::Loans
            | Self::Memory
            | Self::Events
            | Self::Specialization
            | Self::External => DomainFamily::Verification,
            Self::Lifetime | Self::Loops => DomainFamily::Lifetime,
            Self::AsyncFrameLifetime
            | Self::AsyncTemporalSafety
            | Self::AsyncConditionalProgress => DomainFamily::Asynchronous,
            Self::PreservationScalar | Self::PreservationState | Self::PreservationLoops => {
                DomainFamily::Preservation
            }
        }
    }

    /// Canonical kebab-case identifier.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Scalar => "scalar",
            Self::Structured => "structured",
            Self::Collections => "collections",
            Self::Transfer => "transfer",
            Self::Cleanup => "cleanup",
            Self::Exits => "exits",
            Self::Callback => "callback",
            Self::Boundary => "boundary",
            Self::Interference => "interference",
            Self::Loans => "loans",
            Self::Memory => "memory",
            Self::Events => "events",
            Self::Specialization => "specialization",
            Self::External => "external",
            Self::Lifetime => "lifetime",
            Self::Loops => "loops",
            Self::AsyncFrameLifetime => "async-frame-lifetime",
            Self::AsyncTemporalSafety => "async-temporal-safety",
            Self::AsyncConditionalProgress => "async-conditional-progress",
            Self::PreservationScalar => "preservation-scalar",
            Self::PreservationState => "preservation-state",
            Self::PreservationLoops => "preservation-loops",
        }
    }

    /// Exact packaged `.antt` library IDs required by this domain.
    pub const fn required_libraries(self) -> &'static [&'static str] {
        match self {
            Self::Scalar => &["verification/Scalar"],
            Self::Structured => &["verification/Structured"],
            Self::Collections => &["verification/Collections"],
            Self::Transfer => &["verification/Transfer", "asynchronous/Temporal"],
            Self::Cleanup => &["verification/Cleanup"],
            Self::Exits => &[
                "verification/Exits",
                "verification/Scalar",
                "verification/Collections",
                "verification/Boundary",
            ],
            Self::Callback => &["verification/Callback"],
            Self::Boundary => &["verification/Boundary"],
            Self::Interference => &["verification/Interference", "verification/Memory"],
            Self::Loans => &["verification/Loans"],
            Self::Memory => &["verification/Memory"],
            Self::Events => &["verification/Events"],
            Self::Specialization => &["verification/Specialization"],
            Self::External => &["verification/External"],
            Self::Lifetime => &["lifetime/Lifetime", "lifetime/ProofLemmas"],
            Self::Loops => &["lifetime/Loops", "lifetime/Lifetime", "lifetime/ProofLemmas"],
            Self::AsyncFrameLifetime => &[
                "asynchronous/FrameLifetime",
                "asynchronous/FrameRules",
                "lifetime/Lifetime",
            ],
            Self::AsyncTemporalSafety => &[
                "asynchronous/StateRules",
                "asynchronous/Temporal",
                "lifetime/Lifetime",
            ],
            Self::AsyncConditionalProgress => {
                &["asynchronous/Temporal", "verification/Transfer"]
            }
            Self::PreservationScalar => &["preservation/AstScalar", "verification/Scalar"],
            Self::PreservationState => &[
                "preservation/AstState",
                "verification/Preservation",
                "verification/Scalar",
                "verification/Collections",
            ],
            Self::PreservationLoops => &[
                "preservation/AstLoops",
                "preservation/AstState",
                "lifetime/Loops",
                "lifetime/Lifetime",
            ],
        }
    }
}

impl fmt::Display for VerificationDomain {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Required scheduling premise categories for conditional async progress proofs.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum PremiseCategory {
    Fairness,
    MessageDelivery,
    ProducerCompletion,
    CancellationPolicy,
}

impl PremiseCategory {
    pub const ALL: &'static [PremiseCategory] = &[
        Self::Fairness,
        Self::MessageDelivery,
        Self::ProducerCompletion,
        Self::CancellationPolicy,
    ];

    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Fairness => "fairness",
            Self::MessageDelivery => "message_delivery",
            Self::ProducerCompletion => "producer_completion",
            Self::CancellationPolicy => "cancellation_policy",
        }
    }
}

/// One explicit scheduling/progress premise bound to a known category.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SchedulingPremise {
    pub category: PremiseCategory,
    pub statement: String,
    pub scope: String,
}

/// Progress obligation kind (strictly separated from safety).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum ProgressObligationKind {
    EventualCompletion,
    CancellationTermination,
    ContinuationDispatch,
}

/// Explicit async progress specification attached to an asynchronous target.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AsyncProgressSpec {
    pub obligation: ProgressObligationKind,
    pub premises: Vec<SchedulingPremise>,
}

/// Detailed async progress report strictly enforcing safety/progress separation.
///
/// Custom `Deserialize` fails closed if any separation or premise invariant is violated.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct AsyncProgressReport {
    pub status: ProofStatus,
    pub obligation: ProgressObligationKind,
    pub premises: Vec<SchedulingPremise>,
    pub covered_categories: Vec<PremiseCategory>,
    pub missing_categories: Vec<PremiseCategory>,
    pub checked: bool,
    /// MUST ALWAYS be `false` — safety proofs NEVER discharge progress.
    pub discharged_by_safety: bool,
    /// MUST ALWAYS be `false` — progress is NEVER inferred from safety.
    pub inferred_from_safety: bool,
    /// MUST ALWAYS be `false` — progress assumptions NEVER upgrade safety.
    pub safety_upgraded_by_progress_assumptions: bool,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct AsyncProgressReportWire {
    status: ProofStatus,
    obligation: ProgressObligationKind,
    premises: Vec<SchedulingPremise>,
    covered_categories: Vec<PremiseCategory>,
    missing_categories: Vec<PremiseCategory>,
    checked: bool,
    discharged_by_safety: bool,
    inferred_from_safety: bool,
    safety_upgraded_by_progress_assumptions: bool,
}

impl<'de> Deserialize<'de> for AsyncProgressReport {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        let raw = AsyncProgressReportWire::deserialize(deserializer)?;
        let report = Self {
            status: raw.status,
            obligation: raw.obligation,
            premises: raw.premises,
            covered_categories: raw.covered_categories,
            missing_categories: raw.missing_categories,
            checked: raw.checked,
            discharged_by_safety: raw.discharged_by_safety,
            inferred_from_safety: raw.inferred_from_safety,
            safety_upgraded_by_progress_assumptions: raw.safety_upgraded_by_progress_assumptions,
        };
        crate::classify::validate_async_progress_report(&report)
            .map_err(serde::de::Error::custom)?;
        Ok(report)
    }
}

/// Active `#219` external or impossible trust boundary affecting a verification target.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ActiveBoundary {
    pub boundary_id: String,
    pub category: String,
    pub reason: String,
    pub assumption_text: String,
}

/// Internal callee dependency of a verification target.
///
/// `used_as_axiom` MUST ALWAYS be `false` (fail closed on deserialization and preflight).
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct InternalDependency {
    pub target_id: String,
    pub verified: bool,
    pub used_as_axiom: bool,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct InternalDependencyWire {
    target_id: String,
    verified: bool,
    #[serde(default)]
    used_as_axiom: bool,
}

impl<'de> Deserialize<'de> for InternalDependency {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        let raw = InternalDependencyWire::deserialize(deserializer)?;
        if raw.used_as_axiom {
            return Err(serde::de::Error::custom(format!(
                "internal dependency `{}` cannot set `used_as_axiom = true`",
                raw.target_id
            )));
        }
        Ok(Self {
            target_id: raw.target_id,
            verified: raw.verified,
            used_as_axiom: false,
        })
    }
}

/// Structured scalar expression for `Scalar` / `PreservationScalar` obligations.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "op", rename_all = "kebab-case")]
pub enum ScalarExpr {
    Literal {
        value: u64,
    },
    Parameter {
        index: u64,
    },
    Add {
        modulus: u64,
        left: Box<ScalarExpr>,
        right: Box<ScalarExpr>,
    },
    Subtract {
        modulus: u64,
        left: Box<ScalarExpr>,
        right: Box<ScalarExpr>,
    },
    Multiply {
        modulus: u64,
        left: Box<ScalarExpr>,
        right: Box<ScalarExpr>,
    },
    Less {
        left: Box<ScalarExpr>,
        right: Box<ScalarExpr>,
    },
    LessEqual {
        left: Box<ScalarExpr>,
        right: Box<ScalarExpr>,
    },
    Equal {
        left: Box<ScalarExpr>,
        right: Box<ScalarExpr>,
    },
    Select {
        condition: Box<ScalarExpr>,
        then_expr: Box<ScalarExpr>,
        else_expr: Box<ScalarExpr>,
    },
}

/// Structured obligation payload dispatched to the domain-specific AnTT emitter.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "kebab-case")]
pub enum ObligationSpec {
    /// Real extracted cross-language C++/Rust `SharedVerificationUnit` lowered directly
    /// into `Scalar.antt` + Rattle `.rt` obligations (no hardcoded `refl` stubs).
    SharedScalarUnit {
        unit: Box<SharedVerificationUnit>,
    },
    /// Concrete or guarded scalar expression evaluation equality in `Scalar.antt`.
    ScalarEval {
        expr: ScalarExpr,
        env_default: u64,
        expected: u64,
        #[serde(default)]
        guard_expr: Option<ScalarExpr>,
    },
    /// Structured record packing/downcast check in `Structured.antt`.
    StructuredDowncast {
        active_tag: u64,
        required_tag: u64,
        payload: u64,
        expect_valid: bool,
    },
    /// Collection handle liveness / erase check in `Collections.antt`.
    CollectionHandle {
        handle: u64,
        payload: u64,
        expect_alive_before: bool,
        expect_alive_after_erase: bool,
    },
    /// Cleanup exceptional-graph descent check in `Cleanup.antt`.
    CleanupDescent {
        rank: u64,
        field_ranks: Vec<u64>,
        expect_valid: bool,
    },
    /// Buffer loan / prefix publish check in `Boundary.antt`.
    BoundaryPublish {
        base: u64,
        written: u64,
        expected_prefix: u64,
    },
    /// Callback target admission check in `Callback.antt`.
    CallbackAdmit {
        target: u64,
        known_targets: Vec<u64>,
    },
    /// Exits ownership acquire/store/release check in `Exits.antt`.
    ExitsOwnership {
        site: u64,
        initial_bytes: u64,
        capacity: u64,
        expected_result: u64,
    },
    /// External opaque call resume check in `External.antt`.
    ExternalResume {
        pc: u64,
        dst: u64,
        state: u64,
        work: u64,
        payload: u64,
        expected_work: u64,
    },
    /// Interference lock ordering & non-interference check in `Interference.antt` + `Memory.antt`.
    InterferenceOrder {
        actor_rank: u64,
        lock_rank: u64,
        ordered_atomic: bool,
    },
    /// Loans disjoint interval & frame preservation check in `Loans.antt`.
    LoansDisjoint {
        start_a: u64,
        len_a: u64,
        start_b: u64,
        len_b: u64,
        expect_apart: bool,
    },
    /// One-hot atomic RMW bit projection check in `Memory.antt`.
    MemoryBitProjection {
        same_bit: bool,
        new_value: bool,
        old_value: bool,
        expected: bool,
    },
    /// Event reservation terminal path check in `Events.antt`.
    EventsTerminalPath {
        expect_success_release: bool,
    },
    /// Specialization cleanup trace check in `Specialization.antt`.
    SpecializationFinish {
        release: bool,
        dtor_ok: bool,
        expect_dropped_normal: bool,
    },
    /// Transfer temporal composition check in `Transfer.antt` + `Temporal.antt`.
    TransferProgress {
        steps: u64,
        expect_eventual: bool,
    },
    /// Lifetime state cell write/control check in `Lifetime.antt` + `ProofLemmas.antt`.
    LifetimeStateWrite {
        cell_addr: u64,
        written_value: u64,
        expected_value: u64,
        expected_status: u64,
    },
    /// Loop invariant & bounded unrolling check in `Loops.antt` + `Lifetime.antt`.
    LoopInvariant {
        fuel: u64,
        init_counter: u64,
        limit: u64,
        expected_final: u64,
    },
    /// Async coroutine frame lifecycle transition check in `FrameLifetime.antt` + `FrameRules.antt`.
    AsyncFrameTransition {
        initial_state: u64,
        initial_pc: u64,
        next_pc: u64,
        expected_pc: u64,
    },
    /// Async state-rule temporal safety check in `StateRules.antt` + `Temporal.antt`.
    AsyncTemporalSafety {
        cell_addr: u64,
        value: u64,
        expected_value: u64,
    },
    /// Async conditional progress check in `Temporal.antt` + `Transfer.antt`.
    AsyncConditionalProgress {
        delay_ticks: u64,
        expect_eventual: bool,
    },
    /// Source-to-IR scalar preservation equivalence in `AstScalar.antt` vs `Scalar.antt`.
    PreservationScalarEq {
        modulus: u64,
        lhs: u64,
        rhs: u64,
        expected_equal: bool,
    },
    /// Source-to-IR state preservation check in `AstState.antt` + `Preservation.antt`.
    PreservationStateEq {
        slot: u64,
        value: u64,
        expected_value: u64,
    },
    /// Source-to-IR loop preservation check in `AstLoops.antt` + `Loops.antt`.
    PreservationLoopEq {
        fuel: u64,
        expected_status: u64,
    },
    /// Raw custom AnTT snippet (used strictly by adversarial negative-control tests/mutator).
    RawAdversarial {
        source_override: String,
        theorem_name: String,
    },
}

/// Complete verification target submitted to `VerificationEngine`.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct VerificationTarget {
    pub id: String,
    pub qualified_name: String,
    pub source_file: String,
    pub domain: VerificationDomain,
    pub annotation_status: AnnotationStatus,
    pub obligation: ObligationSpec,
    #[serde(default)]
    pub active_boundaries: Vec<ActiveBoundary>,
    #[serde(default)]
    pub internal_dependencies: Vec<InternalDependency>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub async_progress: Option<AsyncProgressSpec>,
}

/// Why panic freedom is unproved at the end of a compiler-resolved path.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum UnwindReason {
    CleanupOnly,
    ExternalMayPanic,
    UnresolvedTransitive,
}

/// A definition selected by the call graph, with its compiler provider.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct UnwindHop {
    pub name: String,
    pub target_id: String,
    pub definition: String,
    pub provider: String,
    pub source_file: String,
    pub line: u32,
}

/// Diagnostic path from a violated obligation to a possible unwind.
/// The path does not establish reachability or a concrete panic.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct UnwindPath {
    pub reason: UnwindReason,
    pub path: Vec<UnwindHop>,
}

/// Verified outcome for a single `VerificationTarget`.
///
/// Strictly separates `annotation_status` (`AnnotationStatus`) from `proof_status`
/// (`ProofStatus`) and safety from progress (`progress.discharged_by_safety == false`).
/// Custom `Deserialize` runs `validate_target_verdict` fail-closed.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct TargetVerdict {
    pub target_id: String,
    pub qualified_name: String,
    pub source_file: String,
    pub domain: VerificationDomain,
    pub family: DomainFamily,
    pub annotation_status: AnnotationStatus,
    pub proof_status: ProofStatus,
    pub theorem_names: Vec<String>,
    pub active_boundaries: Vec<ActiveBoundary>,
    pub progress: ProgressRecord,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub async_progress: Option<AsyncProgressReport>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub antt_receipt: Option<AnTTReceipt>,
    /// Independent kernel checks required alongside the primary proof.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub conjunct_receipts: Vec<AnTTReceipt>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub theorem_strength: Option<TheoremStrength>,
    #[serde(default)]
    pub unlowered_clause_count: usize,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub counterexamples: Vec<ConcreteCounterexample>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub unwind_path: Option<UnwindPath>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub diagnostic: Option<String>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct TargetVerdictWire {
    target_id: String,
    qualified_name: String,
    source_file: String,
    domain: VerificationDomain,
    family: DomainFamily,
    annotation_status: AnnotationStatus,
    proof_status: ProofStatus,
    theorem_names: Vec<String>,
    active_boundaries: Vec<ActiveBoundary>,
    progress: ProgressRecord,
    #[serde(default)]
    async_progress: Option<AsyncProgressReport>,
    #[serde(default)]
    antt_receipt: Option<AnTTReceipt>,
    #[serde(default)]
    conjunct_receipts: Vec<AnTTReceipt>,
    #[serde(default)]
    theorem_strength: Option<TheoremStrength>,
    #[serde(default)]
    unlowered_clause_count: usize,
    #[serde(default)]
    counterexamples: Vec<ConcreteCounterexample>,
    unwind_path: Option<UnwindPath>,
    #[serde(default)]
    diagnostic: Option<String>,
}

impl<'de> Deserialize<'de> for TargetVerdict {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        let raw = TargetVerdictWire::deserialize(deserializer)?;
        let verdict = Self {
            target_id: raw.target_id,
            qualified_name: raw.qualified_name,
            source_file: raw.source_file,
            domain: raw.domain,
            family: raw.family,
            annotation_status: raw.annotation_status,
            proof_status: raw.proof_status,
            theorem_names: raw.theorem_names,
            active_boundaries: raw.active_boundaries,
            progress: raw.progress,
            async_progress: raw.async_progress,
            antt_receipt: raw.antt_receipt,
            conjunct_receipts: raw.conjunct_receipts,
            theorem_strength: raw.theorem_strength,
            unlowered_clause_count: raw.unlowered_clause_count,
            counterexamples: raw.counterexamples,
            unwind_path: raw.unwind_path,
            diagnostic: raw.diagnostic,
        };
        crate::classify::validate_target_verdict(&verdict).map_err(serde::de::Error::custom)?;
        Ok(verdict)
    }
}
