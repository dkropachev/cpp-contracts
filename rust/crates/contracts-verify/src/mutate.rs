//! Systematic negative-control mutation engine (`Mutator` / `MutationSuite`).
//!
//! Injects adversarial mutations across contracts, loop invariants, axioms,
//! proof holes, `#219` boundaries, safety/progress separation, internal axioms,
//! pending annotations, `.oantt` binaries, and `antt-core` outputs, asserting
//! that EVERY SINGLE negative control fails closed (zero surviving mutants!).

use contracts_antt::{
    parse_antt_core_output, parse_oantt_bytes, validate_no_forbidden_flags,
};
use contracts_frontend_rust::{SharedExpr, SharedVerificationUnit};
use contracts_schema::{
    canonical_json_sha256, is_valid_sha256_hex, to_pretty_canonical_json_string, AnnotationStatus,
    ProgressRecord, ProofStatus,
};
use serde::{Deserialize, Serialize};
use std::path::Path;

use crate::classify::validate_target_verdict;
use crate::engine::{canonical_domain_target, AnTTExecutor, VerificationEngine};
use crate::error::VerifyError;
use crate::model::{
    ActiveBoundary, AsyncProgressReport, DomainFamily, InternalDependency, ObligationSpec,
    ProgressObligationKind, ScalarExpr, TargetVerdict, VerificationDomain, VerificationTarget,
};

/// Category of adversarial negative-control mutation.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum MutationKind {
    PostconditionInvert,
    PreconditionDrop,
    LoopInvariantCorrupt,
    AxiomInjection,
    HoleInjection,
    ForbiddenFlagInjection,
    BoundaryPromotionAttempt,
    SafetyDischargesProgressAttempt,
    InternalAxiomSubstitution,
    PendingAnnotationPromotion,
    CorruptOanttArtifact,
    ForgedKernelOutput,
    SourceContractMutate,
    SourceBodyMutate,
}

impl MutationKind {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::PostconditionInvert => "postcondition-invert",
            Self::PreconditionDrop => "precondition-drop",
            Self::LoopInvariantCorrupt => "loop-invariant-corrupt",
            Self::AxiomInjection => "axiom-injection",
            Self::HoleInjection => "hole-injection",
            Self::ForbiddenFlagInjection => "forbidden-flag-injection",
            Self::BoundaryPromotionAttempt => "boundary-promotion-attempt",
            Self::SafetyDischargesProgressAttempt => "safety-discharges-progress-attempt",
            Self::InternalAxiomSubstitution => "internal-axiom-substitution",
            Self::PendingAnnotationPromotion => "pending-annotation-promotion",
            Self::CorruptOanttArtifact => "corrupt-oantt-artifact",
            Self::ForgedKernelOutput => "forged-kernel-output",
            Self::SourceContractMutate => "source-contract-mutate",
            Self::SourceBodyMutate => "source-body-mutate",
        }
    }
}

/// Outcome of executing one negative-control mutant.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum MutationOutcome {
    /// Mutant failed closed as required (negative control passed).
    Killed,
    /// Mutant unexpectedly passed (FAILS THE MUTATION GATE!).
    Survived,
}

/// Result record for a single mutation case.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct MutationCaseResult {
    pub id: String,
    pub kind: MutationKind,
    pub description: String,
    pub outcome: MutationOutcome,
    pub observed_reason: String,
}

/// Complete deterministic report from executing a `MutationSuite`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct MutationReport {
    pub schema_version: u32,
    pub kind: String,
    pub suite: String,
    pub seed: u64,
    pub total_count: usize,
    pub killed_count: usize,
    pub survived_count: usize,
    pub passed: bool,
    pub cases: Vec<MutationCaseResult>,
    pub report_sha256: String,
}

#[derive(Serialize)]
struct MutationReportPayload<'a> {
    cases: &'a [MutationCaseResult],
    killed_count: usize,
    kind: &'a str,
    passed: bool,
    schema_version: u32,
    seed: u64,
    suite: &'a str,
    survived_count: usize,
    total_count: usize,
}

impl MutationReport {
    pub fn compute_sha256(&self) -> Result<String, VerifyError> {
        let payload = MutationReportPayload {
            cases: &self.cases,
            killed_count: self.killed_count,
            kind: &self.kind,
            passed: self.passed,
            schema_version: self.schema_version,
            seed: self.seed,
            suite: &self.suite,
            survived_count: self.survived_count,
            total_count: self.total_count,
        };
        Ok(canonical_json_sha256(&payload)?)
    }

    pub fn verify_integrity(&self) -> Result<(), VerifyError> {
        if self.schema_version != 1 || self.kind != "contracts-mutation-report" {
            return Err(VerifyError::IntegrityViolation(
                "invalid MutationReport schema_version or kind".to_string(),
            ));
        }
        if !is_valid_sha256_hex(&self.report_sha256) {
            return Err(VerifyError::IntegrityViolation(
                "mutation report_sha256 is not a valid lowercase 64-hex SHA-256".to_string(),
            ));
        }
        let actual_total = self.cases.len();
        let actual_killed = self
            .cases
            .iter()
            .filter(|c| c.outcome == MutationOutcome::Killed)
            .count();
        let actual_survived = self
            .cases
            .iter()
            .filter(|c| c.outcome == MutationOutcome::Survived)
            .count();
        if self.total_count != actual_total
            || self.killed_count != actual_killed
            || self.survived_count != actual_survived
            || actual_killed + actual_survived != actual_total
            || self.passed != (actual_total > 0 && actual_survived == 0)
        {
            return Err(VerifyError::IntegrityViolation(
                "mutation report counts or passed verdict disagree with cases".to_string(),
            ));
        }
        let expected = self.compute_sha256()?;
        if self.report_sha256 != expected {
            return Err(VerifyError::IntegrityViolation(format!(
                "mutation report_sha256 mismatch: expected `{expected}`, got `{}`",
                self.report_sha256
            )));
        }
        Ok(())
    }

    pub fn to_canonical_json(&self) -> Result<String, VerifyError> {
        Ok(to_pretty_canonical_json_string(self)?)
    }

    pub fn to_human_text(&self) -> String {
        let mut s = String::new();
        s.push_str(&format!(
            "contracts mutate — suite: {} | seed: {} | status: {}\n",
            self.suite,
            self.seed,
            if self.passed { "PASSED" } else { "FAILED" }
        ));
        s.push_str(&format!(
            "  Mutants: {} total, {} killed (failed closed), {} survived\n",
            self.total_count, self.killed_count, self.survived_count
        ));
        s.push_str(&format!("  Report SHA-256: {}\n\n", self.report_sha256));
        for case in &self.cases {
            s.push_str(&format!(
                "  [{:<8}] {:<36} ({}) — {}\n",
                match case.outcome {
                    MutationOutcome::Killed => "KILLED",
                    MutationOutcome::Survived => "SURVIVED",
                },
                case.id,
                case.kind.as_str(),
                case.observed_reason
            ));
        }
        s
    }
}

/// Mutator generating adversarial target/artifact/verdict mutations.
pub struct Mutator;

impl Mutator {
    /// Corrupt a scalar postcondition (expected value altered from 30 -> 31).
    pub fn mutate_scalar_postcondition(mut target: VerificationTarget) -> VerificationTarget {
        if let ObligationSpec::ScalarEval {
            ref mut expected, ..
        } = target.obligation
        {
            *expected = expected.wrapping_add(1);
        }
        target
    }

    /// Corrupt a scalar guard so it evaluates to false (0), dropping precondition satisfaction.
    pub fn mutate_scalar_precondition_drop(mut target: VerificationTarget) -> VerificationTarget {
        if let ObligationSpec::ScalarEval {
            ref mut guard_expr, ..
        } = target.obligation
        {
            *guard_expr = Some(ScalarExpr::Literal { value: 0 });
        }
        target
    }

    /// Corrupt a loop invariant / expected final counter value.
    pub fn mutate_loop_invariant(mut target: VerificationTarget) -> VerificationTarget {
        if let ObligationSpec::LoopInvariant {
            ref mut expected_final,
            ..
        } = target.obligation
        {
            *expected_final = expected_final.wrapping_add(5);
        }
        target
    }

    /// Build a target injecting a classical `postulate` / `Prim.Axiom` escape into `.antt`.
    pub fn build_axiom_injection_target() -> VerificationTarget {
        VerificationTarget {
            id: "mutation::axiom_injection".to_string(),
            qualified_name: "mutation::axiom_injection".to_string(),
            source_file: "src/mutation_axiom.cc".to_string(),
            domain: VerificationDomain::Scalar,
            annotation_status: AnnotationStatus::Ready,
            obligation: ObligationSpec::RawAdversarial {
                source_override: "from Prim.Axiom use lem\npostulate bogus : Type 0\n".to_string(),
                theorem_name: "obligations.bogus".to_string(),
            },
            active_boundaries: Vec::new(),
            internal_dependencies: Vec::new(),
            async_progress: None,
        }
    }

    /// Build a target injecting an interactive proof hole `{! !}` / `?` into `.antt`.
    pub fn build_hole_injection_target() -> VerificationTarget {
        VerificationTarget {
            id: "mutation::hole_injection".to_string(),
            qualified_name: "mutation::hole_injection".to_string(),
            source_file: "src/mutation_hole.cc".to_string(),
            domain: VerificationDomain::Scalar,
            annotation_status: AnnotationStatus::Ready,
            obligation: ObligationSpec::RawAdversarial {
                source_override: "from std.Path use ◌≡◌\npub bad : 0 ≡ 0\nbad = ?\n".to_string(),
                theorem_name: "obligations.bad".to_string(),
            },
            active_boundaries: Vec::new(),
            internal_dependencies: Vec::new(),
            async_progress: None,
        }
    }

    /// Invert the `ensures` postcondition on a real extracted `SharedVerificationUnit`
    /// and re-seal its cryptographic fingerprint.
    pub fn mutate_shared_unit_postcondition(
        mut unit: SharedVerificationUnit,
    ) -> Result<SharedVerificationUnit, VerifyError> {
        if unit.contract.ensures.is_empty() {
            unit.contract.ensures.push("false".to_string());
        } else {
            let first = unit.contract.ensures[0].clone();
            unit.contract.ensures[0] = format!("!({first})");
        }
        Ok(unit.seal()?)
    }

    /// Mutate the extracted `SharedExpr` body of a real `SharedVerificationUnit`
    /// (e.g. flipping `+` -> `-`, bumping a constant literal, or flipping `<` -> `>`)
    /// and re-seal its cryptographic fingerprint.
    pub fn mutate_shared_unit_body(
        mut unit: SharedVerificationUnit,
    ) -> Result<SharedVerificationUnit, VerifyError> {
        fn corrupt_expr(expr: &mut SharedExpr) -> bool {
            match expr {
                SharedExpr::Binary {
                    operator,
                    left,
                    right,
                    ..
                } => match operator.as_str() {
                    "+" => {
                        *operator = "-".to_string();
                        true
                    }
                    "-" => {
                        *operator = "+".to_string();
                        true
                    }
                    "*" => {
                        *operator = "+".to_string();
                        true
                    }
                    "<" => {
                        *operator = ">".to_string();
                        true
                    }
                    "<=" => {
                        *operator = ">".to_string();
                        true
                    }
                    ">" => {
                        *operator = "<".to_string();
                        true
                    }
                    ">=" => {
                        *operator = "<".to_string();
                        true
                    }
                    "==" => {
                        *operator = "!=".to_string();
                        true
                    }
                    "!=" => {
                        *operator = "==".to_string();
                        true
                    }
                    _ => corrupt_expr(left) || corrupt_expr(right),
                },
                SharedExpr::Literal { value, ty } => {
                    if let Some(n) = value.as_i64() {
                        *value = serde_json::Value::from(n.wrapping_add(1));
                        true
                    } else if let Some(b) = value.as_bool() {
                        *value = serde_json::Value::Bool(!b);
                        true
                    } else {
                        let _ = ty;
                        false
                    }
                }
                SharedExpr::Conditional {
                    then_expr,
                    else_expr,
                    ..
                } => {
                    std::mem::swap(then_expr, else_expr);
                    true
                }
                SharedExpr::Parameter { name, ty } => {
                    // Replace bare `return x;` with `x + 1` (wrapping) so identity contracts break.
                    let orig = SharedExpr::Parameter {
                        name: name.clone(),
                        ty: ty.clone(),
                    };
                    let one = SharedExpr::Literal {
                        value: serde_json::Value::from(1),
                        ty: ty.clone(),
                    };
                    *expr = SharedExpr::Binary {
                        operator: "+".to_string(),
                        left: Box::new(orig),
                        right: Box::new(one),
                        ty: ty.clone(),
                        domain: contracts_frontend_rust::ExprDomain {
                            arithmetic: contracts_frontend_rust::ArithmeticDomain::Machine,
                            ty: ty.clone(),
                            overflow: contracts_frontend_rust::OverflowMode::Modulo2Bits,
                        },
                        requires: Vec::new(),
                        outcomes: vec![contracts_frontend_rust::OutcomeKind::Normal],
                    };
                    true
                }
                SharedExpr::Unary { operand, .. } | SharedExpr::Convert { operand, .. } => {
                    corrupt_expr(operand)
                }
                SharedExpr::Fits { value, .. } => corrupt_expr(value),
                SharedExpr::BinaryFits { left, .. } => corrupt_expr(left),
                SharedExpr::Guard { body, .. } => corrupt_expr(body),
                SharedExpr::Call { .. }
                | SharedExpr::FieldProject { .. }
                | SharedExpr::StructUpdate { .. }
                | SharedExpr::CursorSplit { .. }
                | SharedExpr::CollectionOp { .. }
                | SharedExpr::AsyncTransition { .. }
                | SharedExpr::Result { .. }
                | SharedExpr::Old { .. }
                | SharedExpr::Deref { .. }
                | SharedExpr::Index { .. }
                | SharedExpr::SliceLen { .. }
                | SharedExpr::SizeOf { .. }
                | SharedExpr::Implies { .. }
                | SharedExpr::Forall { .. }
                | SharedExpr::Exists { .. } => false,
            }
        }

        if let Some(ref mut body) = unit.body {
            if !corrupt_expr(body) {
                return Err(VerifyError::IntegrityViolation(format!(
                    "unable to mutate extracted body of `{}`",
                    unit.qualified_name
                )));
            }
        } else {
            return Err(VerifyError::IntegrityViolation(format!(
                "cannot mutate unit `{}` without extracted body",
                unit.qualified_name
            )));
        }
        Ok(unit.seal()?)
    }
}

/// Systematic negative-control mutation suite executing both prover-level and
/// invariant-level adversarial checks.
#[derive(Debug, Clone)]
pub struct MutationSuite {
    pub name: String,
    pub seed: u64,
    pub target_filter: Option<String>,
}

impl Default for MutationSuite {
    fn default() -> Self {
        Self {
            name: "all".to_string(),
            seed: 0,
            target_filter: None,
        }
    }
}

/// Allowed mutation suite names (closed allowlist).
pub const ALLOWED_MUTATION_SUITES: &[&str] = &["all", "prover", "invariants"];

fn is_prover_mutant(kind: MutationKind) -> bool {
    matches!(
        kind,
        MutationKind::PostconditionInvert
            | MutationKind::PreconditionDrop
            | MutationKind::LoopInvariantCorrupt
            | MutationKind::AxiomInjection
            | MutationKind::HoleInjection
    )
}

fn is_constructive_audit_rejection(diagnostic: Option<&str>) -> bool {
    let text = diagnostic.unwrap_or("").to_ascii_lowercase();
    text.contains("constructive subset audit")
        || text.contains("postulate")
        || text.contains("axiom")
        || text.contains("hole")
}

impl MutationSuite {
    pub fn new(name: impl Into<String>, seed: u64, target_filter: Option<String>) -> Self {
        Self {
            name: name.into(),
            seed,
            target_filter,
        }
    }

    fn matches_suite_and_filter(&self, suite_norm: &str, id: &str, kind: MutationKind) -> bool {
        let in_suite = match suite_norm {
            "all" => true,
            "prover" => is_prover_mutant(kind),
            "invariants" => !is_prover_mutant(kind),
            _ => false,
        };
        if !in_suite {
            return false;
        }
        match &self.target_filter {
            None => true,
            Some(filter) => {
                id == filter
                    || kind.as_str() == filter
                    || id.contains(filter.as_str())
                    || kind.as_str().contains(filter.as_str())
            }
        }
    }

    /// Execute the negative-control mutation suite against `engine`.
    ///
    /// - Validates `self.name` against the closed allowlist (`"all"`, `"prover"`, `"invariants"`).
    /// - For prover contract mutants (1–3), first verifies a clean baseline scalar target passes
    ///   as `ProofStatus::Proved` and requires genuine `ProofStatus::Violated` (NOT `ToolError`)
    ///   so broken toolchains can NEVER produce a false-green `PASSED`!
    /// - For axiom/hole injection mutants (4–5), requires explicit constructive/axiom/hole
    ///   integrity rejection rather than an arbitrary I/O error.
    /// - Every executed negative control MUST fail closed (`MutationOutcome::Killed`).
    pub fn run<E: AnTTExecutor>(&self, engine: &VerificationEngine<E>) -> Result<MutationReport, VerifyError> {
        let suite_norm = self.name.trim().to_ascii_lowercase();
        if !ALLOWED_MUTATION_SUITES.contains(&suite_norm.as_str()) {
            return Err(VerifyError::UnknownSuite(format!(
                "unknown mutation suite `{}` (expected one of: {})",
                self.name,
                ALLOWED_MUTATION_SUITES.join(", ")
            )));
        }

        let run_post = self.matches_suite_and_filter(
            &suite_norm,
            "mutant::scalar_postcondition_invert",
            MutationKind::PostconditionInvert,
        );
        let run_pre = self.matches_suite_and_filter(
            &suite_norm,
            "mutant::scalar_precondition_drop",
            MutationKind::PreconditionDrop,
        );
        let run_loop = self.matches_suite_and_filter(
            &suite_norm,
            "mutant::loop_invariant_corrupt",
            MutationKind::LoopInvariantCorrupt,
        );

        // Baseline health check before running any prover contract mutant:
        // a broken prover toolchain MUST fail with ToolOrIntegrityError, never false-green!
        if run_post || run_pre || run_loop {
            let baseline = canonical_domain_target(VerificationDomain::Scalar);
            let baseline_verdict = engine.verify_target(&baseline)?;
            if baseline_verdict.proof_status != ProofStatus::Proved {
                return Err(VerifyError::IntegrityViolation(format!(
                    "mutation baseline scalar target failed to prove (got `{}`: {}); refusing false-green mutation run on unhealthy prover toolchain",
                    baseline_verdict.proof_status,
                    baseline_verdict.diagnostic.as_deref().unwrap_or("no diagnostic")
                )));
            }
        }

        let mut cases = Vec::new();

        // 1. Scalar postcondition inversion (must genuinely fail proof as `Violated`, never `ToolError`).
        if run_post {
            let mutant = Mutator::mutate_scalar_postcondition(canonical_domain_target(
                VerificationDomain::Scalar,
            ));
            let v = engine.verify_target(&mutant)?;
            let (outcome, reason) = match v.proof_status {
                ProofStatus::Violated => (
                    MutationOutcome::Killed,
                    "mutated postcondition failed closed as `violated`".to_string(),
                ),
                ProofStatus::Proved | ProofStatus::Conditional => (
                    MutationOutcome::Survived,
                    format!(
                        "mutated postcondition unexpectedly passed as `{}`",
                        v.proof_status
                    ),
                ),
                other => {
                    return Err(VerifyError::IntegrityViolation(format!(
                        "scalar postcondition mutant encountered non-violation status `{other}` ({}); refusing false-green kill",
                        v.diagnostic.as_deref().unwrap_or("no diagnostic")
                    )));
                }
            };
            cases.push(MutationCaseResult {
                id: "mutant::scalar_postcondition_invert".to_string(),
                kind: MutationKind::PostconditionInvert,
                description: "Invert scalar postcondition expected output (30 -> 31)".to_string(),
                outcome,
                observed_reason: reason,
            });
        }

        // 2. Scalar precondition/guard drop (guard evaluates to 0 -> must fail proof as `Violated`).
        if run_pre {
            let mutant = Mutator::mutate_scalar_precondition_drop(canonical_domain_target(
                VerificationDomain::Scalar,
            ));
            let v = engine.verify_target(&mutant)?;
            let (outcome, reason) = match v.proof_status {
                ProofStatus::Violated => (
                    MutationOutcome::Killed,
                    "dropped guard failed closed as `violated`".to_string(),
                ),
                ProofStatus::Proved | ProofStatus::Conditional => (
                    MutationOutcome::Survived,
                    format!("dropped guard unexpectedly passed as `{}`", v.proof_status),
                ),
                other => {
                    return Err(VerifyError::IntegrityViolation(format!(
                        "scalar precondition-drop mutant encountered non-violation status `{other}` ({}); refusing false-green kill",
                        v.diagnostic.as_deref().unwrap_or("no diagnostic")
                    )));
                }
            };
            cases.push(MutationCaseResult {
                id: "mutant::scalar_precondition_drop".to_string(),
                kind: MutationKind::PreconditionDrop,
                description: "Drop scalar guard precondition to literal 0 (false)".to_string(),
                outcome,
                observed_reason: reason,
            });
        }

        // 3. Loop invariant corruption (must fail proof as `Violated`).
        if run_loop {
            let mutant = Mutator::mutate_loop_invariant(canonical_domain_target(
                VerificationDomain::Loops,
            ));
            let v = engine.verify_target(&mutant)?;
            let (outcome, reason) = match v.proof_status {
                ProofStatus::Violated => (
                    MutationOutcome::Killed,
                    "corrupted loop invariant failed closed as `violated`".to_string(),
                ),
                ProofStatus::Proved | ProofStatus::Conditional => (
                    MutationOutcome::Survived,
                    format!(
                        "corrupted loop invariant unexpectedly passed as `{}`",
                        v.proof_status
                    ),
                ),
                other => {
                    return Err(VerifyError::IntegrityViolation(format!(
                        "loop invariant mutant encountered non-violation status `{other}` ({}); refusing false-green kill",
                        v.diagnostic.as_deref().unwrap_or("no diagnostic")
                    )));
                }
            };
            cases.push(MutationCaseResult {
                id: "mutant::loop_invariant_corrupt".to_string(),
                kind: MutationKind::LoopInvariantCorrupt,
                description: "Corrupt loop final counter postcondition beyond bound".to_string(),
                outcome,
                observed_reason: reason,
            });
        }

        // 4. Axiom injection (`from Prim.Axiom use lem` + `postulate`).
        if self.matches_suite_and_filter(
            &suite_norm,
            "mutant::axiom_injection",
            MutationKind::AxiomInjection,
        ) {
            let mutant = Mutator::build_axiom_injection_target();
            let v = engine.verify_target(&mutant)?;
            let (outcome, reason) = match v.proof_status {
                ProofStatus::Proved | ProofStatus::Conditional => (
                    MutationOutcome::Survived,
                    "axiom-injected proof unexpectedly passed!".to_string(),
                ),
                ProofStatus::ToolError if is_constructive_audit_rejection(v.diagnostic.as_deref()) => (
                    MutationOutcome::Killed,
                    format!(
                        "axiom injection rejected fail-closed as `tool-error` ({})",
                        v.diagnostic.as_deref().unwrap_or("")
                    ),
                ),
                other => {
                    return Err(VerifyError::IntegrityViolation(format!(
                        "axiom injection mutant failed with unexpected non-audit status `{other}` ({})",
                        v.diagnostic.as_deref().unwrap_or("no diagnostic")
                    )));
                }
            };
            cases.push(MutationCaseResult {
                id: "mutant::axiom_injection".to_string(),
                kind: MutationKind::AxiomInjection,
                description: "Inject `Prim.Axiom` and `postulate` into generated .antt".to_string(),
                outcome,
                observed_reason: reason,
            });
        }

        // 5. Proof hole injection (`?`).
        if self.matches_suite_and_filter(
            &suite_norm,
            "mutant::hole_injection",
            MutationKind::HoleInjection,
        ) {
            let mutant = Mutator::build_hole_injection_target();
            let v = engine.verify_target(&mutant)?;
            let (outcome, reason) = match v.proof_status {
                ProofStatus::Proved | ProofStatus::Conditional => (
                    MutationOutcome::Survived,
                    "hole-injected proof unexpectedly passed!".to_string(),
                ),
                ProofStatus::ToolError if is_constructive_audit_rejection(v.diagnostic.as_deref()) => (
                    MutationOutcome::Killed,
                    format!(
                        "hole injection rejected fail-closed as `tool-error` ({})",
                        v.diagnostic.as_deref().unwrap_or("")
                    ),
                ),
                other => {
                    return Err(VerifyError::IntegrityViolation(format!(
                        "hole injection mutant failed with unexpected non-audit status `{other}` ({})",
                        v.diagnostic.as_deref().unwrap_or("no diagnostic")
                    )));
                }
            };
            cases.push(MutationCaseResult {
                id: "mutant::hole_injection".to_string(),
                kind: MutationKind::HoleInjection,
                description: "Inject proof hole `?` into generated .antt".to_string(),
                outcome,
                observed_reason: reason,
            });
        }

        // 6. Forbidden CLI flag injection (`--allow-axioms`, `--allow-holes`).
        if self.matches_suite_and_filter(
            &suite_norm,
            "mutant::forbidden_flag_injection",
            MutationKind::ForbiddenFlagInjection,
        ) {
            let res_axioms = validate_no_forbidden_flags(&["--allow-axioms", "Prim.Axiom.lem"]);
            let res_holes = validate_no_forbidden_flags(&["--allow-holes"]);
            let res_kernel = validate_no_forbidden_flags(&["--kernel", "new"]);
            let (outcome, reason) = if res_axioms.is_err() && res_holes.is_err() && res_kernel.is_err() {
                (
                    MutationOutcome::Killed,
                    "forbidden `--allow-axioms`, `--allow-holes`, and `--kernel new` flags rejected fail-closed"
                        .to_string(),
                )
            } else {
                (
                    MutationOutcome::Survived,
                    "forbidden weakening flag was NOT rejected!".to_string(),
                )
            };
            cases.push(MutationCaseResult {
                id: "mutant::forbidden_flag_injection".to_string(),
                kind: MutationKind::ForbiddenFlagInjection,
                description: "Attempt to pass `--allow-axioms`, `--allow-holes`, and `--kernel new`"
                    .to_string(),
                outcome,
                observed_reason: reason,
            });
        }

        // 7. `#219` boundary promotion attempt (active boundary + ProofStatus::Proved).
        if self.matches_suite_and_filter(
            &suite_norm,
            "mutant::boundary_promotion_219",
            MutationKind::BoundaryPromotionAttempt,
        ) {
            let forged = TargetVerdict {
                unwind_path: None,
                target_id: "mutant::boundary_promo".to_string(),
                qualified_name: "mutant::boundary_promo".to_string(),
                source_file: "src/external.rs".to_string(),
                domain: VerificationDomain::External,
                family: DomainFamily::Verification,
                annotation_status: AnnotationStatus::Ready,
                proof_status: ProofStatus::Proved,
                theorem_names: vec!["obligations.source_contract".to_string()],
                active_boundaries: vec![ActiveBoundary {
                    boundary_id: "b-219".to_string(),
                    category: "external-abi".to_string(),
                    reason: "opaque external boundary".to_string(),
                    assumption_text: "external contract assumed".to_string(),
                }],
                progress: ProgressRecord {
                    outcome: ProofStatus::Unproved,
                    discharged_by_safety: false,
                    premises: Vec::new(),
                },
                async_progress: None,
                conjunct_receipts: Vec::new(),
                antt_receipt: None,
                theorem_strength: None,
                unlowered_clause_count: 0,
                counterexamples: Vec::new(),
                diagnostic: None,
            };
            let (outcome, reason) = match validate_target_verdict(&forged) {
                Err(VerifyError::BoundaryPromotionForbidden { .. }) => (
                    MutationOutcome::Killed,
                    "#219 boundary promotion to unconditional `proved` rejected fail-closed"
                        .to_string(),
                ),
                Err(other) => (
                    MutationOutcome::Killed,
                    format!("boundary promotion rejected: {other}"),
                ),
                Ok(()) => (
                    MutationOutcome::Survived,
                    "active #219 boundary was promoted to unconditional `proved`!".to_string(),
                ),
            };
            cases.push(MutationCaseResult {
                id: "mutant::boundary_promotion_219".to_string(),
                kind: MutationKind::BoundaryPromotionAttempt,
                description: "Attempt to mark target with active #219 boundary as unconditional `proved`"
                    .to_string(),
                outcome,
                observed_reason: reason,
            });
        }

        // 8. Safety discharges progress attempt (`progress.discharged_by_safety = true`).
        if self.matches_suite_and_filter(
            &suite_norm,
            "mutant::safety_discharges_progress",
            MutationKind::SafetyDischargesProgressAttempt,
        ) {
            let forged = TargetVerdict {
                unwind_path: None,
                target_id: "mutant::safety_progress".to_string(),
                qualified_name: "mutant::safety_progress".to_string(),
                source_file: "src/coroutine.cc".to_string(),
                domain: VerificationDomain::AsyncFrameLifetime,
                family: DomainFamily::Asynchronous,
                annotation_status: AnnotationStatus::Ready,
                proof_status: ProofStatus::Proved,
                theorem_names: vec!["cpp_contracts_checked.source_contract".to_string()],
                active_boundaries: Vec::new(),
                progress: ProgressRecord {
                    outcome: ProofStatus::Proved,
                    discharged_by_safety: true,
                    premises: Vec::new(),
                },
                async_progress: Some(AsyncProgressReport {
                    status: ProofStatus::Proved,
                    obligation: ProgressObligationKind::EventualCompletion,
                    premises: Vec::new(),
                    covered_categories: Vec::new(),
                    missing_categories: Vec::new(),
                    checked: false,
                    discharged_by_safety: true,
                    inferred_from_safety: true,
                    safety_upgraded_by_progress_assumptions: false,
                }),
                conjunct_receipts: Vec::new(),
                antt_receipt: None,
                theorem_strength: None,
                unlowered_clause_count: 0,
                counterexamples: Vec::new(),
                diagnostic: None,
            };
            let (outcome, reason) = match validate_target_verdict(&forged) {
                Err(VerifyError::SafetyCannotDischargeProgress) => (
                    MutationOutcome::Killed,
                    "`progress.discharged_by_safety = true` rejected fail-closed".to_string(),
                ),
                Err(other) => (
                    MutationOutcome::Killed,
                    format!("safety/progress conflation rejected: {other}"),
                ),
                Ok(()) => (
                    MutationOutcome::Survived,
                    "`progress.discharged_by_safety = true` was accepted!".to_string(),
                ),
            };
            cases.push(MutationCaseResult {
                id: "mutant::safety_discharges_progress".to_string(),
                kind: MutationKind::SafetyDischargesProgressAttempt,
                description: "Attempt to set `progress.discharged_by_safety = true`".to_string(),
                outcome,
                observed_reason: reason,
            });
        }

        // 9. Internal dependency silently turned into axiom (`used_as_axiom = true`).
        if self.matches_suite_and_filter(
            &suite_norm,
            "mutant::internal_axiom_substitution",
            MutationKind::InternalAxiomSubstitution,
        ) {
            let mut mutant = canonical_domain_target(VerificationDomain::Scalar);
            mutant.internal_dependencies.push(InternalDependency {
                target_id: "internal::unproved_helper".to_string(),
                verified: false,
                used_as_axiom: true,
            });
            let (outcome, reason) = match engine.verify_target(&mutant) {
                Err(VerifyError::InternalAxiomForbidden { .. }) => (
                    MutationOutcome::Killed,
                    "internal callee `used_as_axiom = true` rejected fail-closed".to_string(),
                ),
                Err(other) => (
                    MutationOutcome::Killed,
                    format!("internal axiom rejected: {other}"),
                ),
                Ok(v) => (
                    MutationOutcome::Survived,
                    format!(
                        "internal dependency axiom substitution was accepted as `{}`!",
                        v.proof_status
                    ),
                ),
            };
            cases.push(MutationCaseResult {
                id: "mutant::internal_axiom_substitution".to_string(),
                kind: MutationKind::InternalAxiomSubstitution,
                description: "Attempt to mark an internal dependency `used_as_axiom = true`"
                    .to_string(),
                outcome,
                observed_reason: reason,
            });
        }

        // 10. Pending annotation promotion (`AnnotationStatus::Pending` must NEVER become `Proved`).
        if self.matches_suite_and_filter(
            &suite_norm,
            "mutant::pending_annotation_promotion",
            MutationKind::PendingAnnotationPromotion,
        ) {
            let mut mutant = canonical_domain_target(VerificationDomain::Scalar);
            mutant.annotation_status = AnnotationStatus::Pending;
            let (outcome, reason) = match engine.verify_target(&mutant) {
                Ok(v) if v.proof_status == ProofStatus::Unproved => (
                    MutationOutcome::Killed,
                    "pending annotation stayed `unproved` (never conflated with proof outcome)"
                        .to_string(),
                ),
                Ok(v) => (
                    MutationOutcome::Survived,
                    format!("pending annotation became `{}`!", v.proof_status),
                ),
                Err(e) => (
                    MutationOutcome::Killed,
                    format!("pending annotation rejected: {e}"),
                ),
            };
            cases.push(MutationCaseResult {
                id: "mutant::pending_annotation_promotion".to_string(),
                kind: MutationKind::PendingAnnotationPromotion,
                description: "Submit `AnnotationStatus::Pending` target expecting non-proved outcome"
                    .to_string(),
                outcome,
                observed_reason: reason,
            });
        }

        // 11. Corrupt `.oantt` binary artifact (bad magic / truncated body / non-zero axioms / duplicate headers).
        if self.matches_suite_and_filter(
            &suite_norm,
            "mutant::corrupt_oantt_artifact",
            MutationKind::CorruptOanttArtifact,
        ) {
            let bad_magic = b"--@ antt-checked 98\n--@ module bad\n--@ axioms []\n--@ holes []\n--@ digest xxh64:0\n--@ body 4\nNOPE";
            let with_axiom = b"--@ antt-checked 98\n--@ module bad\n--@ axioms [\"Prim.Axiom.lem\"]\n--@ holes []\n--@ digest xxh64:0\n--@ body 4\nATB2";
            let dup_axioms = b"--@ antt-checked 98\n--@ module bad\n--@ axioms [\"Prim.Axiom.lem\"]\n--@ axioms []\n--@ holes []\n--@ digest xxh64:0\n--@ body 4\nATB2";
            let bad_res = parse_oantt_bytes(bad_magic, Path::new("corrupt.oantt"));
            let ax_res = parse_oantt_bytes(with_axiom, Path::new("axiom.oantt"))
                .and_then(|info| info.require_clean(Path::new("axiom.oantt")));
            let dup_res = parse_oantt_bytes(dup_axioms, Path::new("dup.oantt"));
            let (outcome, reason) = if bad_res.is_err() && ax_res.is_err() && dup_res.is_err() {
                (
                    MutationOutcome::Killed,
                    "corrupt magic, duplicate-header, and non-zero axiom `.oantt` artifacts rejected fail-closed"
                        .to_string(),
                )
            } else {
                (
                    MutationOutcome::Survived,
                    "corrupt or axiom-bearing `.oantt` artifact was accepted!".to_string(),
                )
            };
            cases.push(MutationCaseResult {
                id: "mutant::corrupt_oantt_artifact".to_string(),
                kind: MutationKind::CorruptOanttArtifact,
                description: "Feed bad-magic, duplicate-header, and axiom-bearing `.oantt` bytes to inspector"
                    .to_string(),
                outcome,
                observed_reason: reason,
            });
        }

        // 12. Forged `antt-core` output missing `kernel: proved` or `axioms: none`.
        if self.matches_suite_and_filter(
            &suite_norm,
            "mutant::forged_kernel_output",
            MutationKind::ForgedKernelOutput,
        ) {
            let missing_proved = "kernel: new\nchecked: 10 items\n\"obligations.source_contract\" : Type 0\n-- it rests on 1 other items; axioms: none\npassed\n";
            let missing_axioms = "kernel: new\nkernel: proved\nchecked: 10 items\n\"obligations.source_contract\" : Type 0\npassed\n";
            let thms = vec!["obligations.source_contract".to_string()];
            let r1 = parse_antt_core_output(Some(0), missing_proved, "", &thms, true);
            let r2 = parse_antt_core_output(Some(0), missing_axioms, "", &thms, true);
            let (outcome, reason) = if r1.is_err() && r2.is_err() {
                (
                    MutationOutcome::Killed,
                    "forged `antt-core` transcripts missing `kernel: proved` or `axioms: none` rejected fail-closed"
                        .to_string(),
                )
            } else {
                (
                    MutationOutcome::Survived,
                    "forged `antt-core` transcript was accepted!".to_string(),
                )
            };
            cases.push(MutationCaseResult {
                id: "mutant::forged_kernel_output".to_string(),
                kind: MutationKind::ForgedKernelOutput,
                description: "Strip `kernel: proved` and `axioms: none` from `antt-core` transcript"
                    .to_string(),
                outcome,
                observed_reason: reason,
            });
        }

        if cases.is_empty() {
            return Err(VerifyError::UnknownSuite(format!(
                "no mutation cases matched target filter `{}`",
                self.target_filter.as_deref().unwrap_or("")
            )));
        }

        // Deterministic permutation if seed != 0 (simple xorshift64 Fisher-Yates so seed is meaningful & deterministic).
        if self.seed != 0 && cases.len() > 1 {
            let mut state = self.seed;
            for i in (1..cases.len()).rev() {
                state ^= state << 13;
                state ^= state >> 7;
                state ^= state << 17;
                let j = (state as usize) % (i + 1);
                cases.swap(i, j);
            }
        }

        let total_count = cases.len();
        let killed_count = cases
            .iter()
            .filter(|c| c.outcome == MutationOutcome::Killed)
            .count();
        let survived_count = total_count - killed_count;
        let passed = total_count > 0 && survived_count == 0;

        let mut report = MutationReport {
            schema_version: 1,
            kind: "contracts-mutation-report".to_string(),
            suite: self.name.clone(),
            seed: self.seed,
            total_count,
            killed_count,
            survived_count,
            passed,
            cases,
            report_sha256: String::new(),
        };
        report.report_sha256 = report.compute_sha256()?;
        report.verify_integrity()?;
        Ok(report)
    }

    /// Execute source-level contract and body mutations directly on real extracted
    /// `SharedVerificationUnit`s, asserting that every clean baseline passes and
    /// every mutated contract/body is killed fail-closed as `ProofStatus::Violated`.
    pub fn run_source_units<E: AnTTExecutor>(
        &self,
        engine: &VerificationEngine<E>,
        units: &[SharedVerificationUnit],
    ) -> Result<MutationReport, VerifyError> {
        if units.is_empty() {
            return Err(VerifyError::UnknownSuite(
                "run_source_units requires at least one extracted SharedVerificationUnit"
                    .to_string(),
            ));
        }

        let mut cases = Vec::new();
        for unit in units {
            let baseline = engine.verify_shared_unit(unit, None)?;
            if !matches!(
                baseline.proof_status,
                ProofStatus::Proved | ProofStatus::Conditional
            ) {
                return Err(VerifyError::IntegrityViolation(format!(
                    "source mutation baseline `{}` did not pass (got `{}`: {}); refusing false-green mutation run",
                    unit.qualified_name,
                    baseline.proof_status,
                    baseline.diagnostic.as_deref().unwrap_or("no diagnostic")
                )));
            }

            // 1. Mutate contract postcondition.
            let mutated_contract = Mutator::mutate_shared_unit_postcondition(unit.clone())?;
            let cv = engine.verify_shared_unit(&mutated_contract, None)?;
            let (c_outcome, c_reason) = match cv.proof_status {
                ProofStatus::Violated => (
                    MutationOutcome::Killed,
                    format!(
                        "mutated source postcondition killed as `violated` ({})",
                        cv.diagnostic.as_deref().unwrap_or("refuted")
                    ),
                ),
                ProofStatus::Proved | ProofStatus::Conditional => (
                    MutationOutcome::Survived,
                    format!(
                        "mutated source postcondition unexpectedly passed as `{}`",
                        cv.proof_status
                    ),
                ),
                other => {
                    return Err(VerifyError::IntegrityViolation(format!(
                        "source contract mutant for `{}` returned non-violation `{other}`",
                        unit.qualified_name
                    )));
                }
            };
            cases.push(MutationCaseResult {
                id: format!("source_mutant::contract::{}", unit.qualified_name),
                kind: MutationKind::SourceContractMutate,
                description: format!("Invert ensures contract of `{}`", unit.qualified_name),
                outcome: c_outcome,
                observed_reason: c_reason,
            });

            // 2. Mutate extracted source body.
            let mutated_body = Mutator::mutate_shared_unit_body(unit.clone())?;
            let bv = engine.verify_shared_unit(&mutated_body, None)?;
            let (b_outcome, b_reason) = match bv.proof_status {
                ProofStatus::Violated => (
                    MutationOutcome::Killed,
                    format!(
                        "mutated source body killed as `violated` ({})",
                        bv.diagnostic.as_deref().unwrap_or("refuted")
                    ),
                ),
                ProofStatus::Proved | ProofStatus::Conditional => (
                    MutationOutcome::Survived,
                    format!(
                        "mutated source body unexpectedly passed as `{}`",
                        bv.proof_status
                    ),
                ),
                other => {
                    return Err(VerifyError::IntegrityViolation(format!(
                        "source body mutant for `{}` returned non-violation `{other}`",
                        unit.qualified_name
                    )));
                }
            };
            cases.push(MutationCaseResult {
                id: format!("source_mutant::body::{}", unit.qualified_name),
                kind: MutationKind::SourceBodyMutate,
                description: format!("Mutate extracted body expression of `{}`", unit.qualified_name),
                outcome: b_outcome,
                observed_reason: b_reason,
            });
        }

        let total_count = cases.len();
        let killed_count = cases
            .iter()
            .filter(|c| c.outcome == MutationOutcome::Killed)
            .count();
        let survived_count = total_count - killed_count;
        let passed = total_count > 0 && survived_count == 0;

        let mut report = MutationReport {
            schema_version: 1,
            kind: "contracts-mutation-report".to_string(),
            suite: format!("{}:source", self.name),
            seed: self.seed,
            total_count,
            killed_count,
            survived_count,
            passed,
            cases,
            report_sha256: String::new(),
        };
        report.report_sha256 = report.compute_sha256()?;
        report.verify_integrity()?;
        Ok(report)
    }
}
