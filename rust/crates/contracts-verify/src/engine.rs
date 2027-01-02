//! Unified source verification strategy dispatcher and built-in suites
//! across all 4 domain families (`verification`, `lifetime`, `asynchronous`,
//! `preservation`).

use contracts_antt::{AnTTError, AnTTProjectInput, AnTTReceipt, AnTTRunner, DualKernelVerdict};
use contracts_boundaries::{BoundaryMatcher, BoundaryRegistry};
use contracts_frontend_cpp::ir::IrFunction;
use contracts_frontend_rust::SharedVerificationUnit;
use contracts_schema::{AnnotationStatus, ProofStatus};
use std::path::PathBuf;

use crate::classify::{
    attach_target_boundaries, build_async_progress_report, build_progress_record,
    classify_with_boundaries, match_active_boundaries, validate_target_preflight,
    validate_target_verdict, validate_verdict_structure,
};
use crate::emitter::emit_antt_project;
use crate::error::VerifyError;
use crate::evidence::VerificationReceipt;
use crate::model::{
    ActiveBoundary, AsyncProgressSpec, DomainFamily, ObligationSpec, PremiseCategory,
    ProgressObligationKind, ScalarExpr, SchedulingPremise, TargetVerdict, VerificationDomain,
    VerificationTarget,
};

/// Abstraction over AnTT dual-kernel execution so both the real `AnTTRunner`
/// and deterministic unit-test executors can drive `VerificationEngine`.
pub trait AnTTExecutor {
    fn execute(&self, project: &AnTTProjectInput) -> Result<AnTTReceipt, AnTTError>;
}

impl AnTTExecutor for AnTTRunner {
    fn execute(&self, project: &AnTTProjectInput) -> Result<AnTTReceipt, AnTTError> {
        self.verify_project(project)
    }
}

/// Core source verification engine dispatching targets across all 4 domain
/// families, enforcing `#219` boundary caps and safety/progress separation.
pub struct VerificationEngine<E: AnTTExecutor> {
    executor: E,
    boundaries: Option<(BoundaryRegistry, PathBuf)>,
    check_error_sources: bool,
    deny_anti_masking: bool,
}

impl<E: AnTTExecutor> VerificationEngine<E> {
    pub fn new(executor: E) -> Self {
        Self {
            executor,
            boundaries: None,
            check_error_sources: false,
            deny_anti_masking: false,
        }
    }

    /// Reuse the active policy while changing only how a proof is checked.
    pub(crate) fn with_executor<T: AnTTExecutor>(&self, executor: T) -> VerificationEngine<T> {
        VerificationEngine {
            executor,
            boundaries: self.boundaries.clone(),
            check_error_sources: self.check_error_sources,
            deny_anti_masking: self.deny_anti_masking,
        }
    }

    pub fn with_boundaries(mut self, registry: BoundaryRegistry, repo_root: PathBuf) -> Self {
        self.boundaries = Some((registry, repo_root));
        self
    }

    pub fn with_check_error_sources(mut self, enabled: bool) -> Self {
        self.check_error_sources = enabled;
        self
    }

    pub fn with_deny_anti_masking(mut self, enabled: bool) -> Self {
        self.deny_anti_masking = enabled;
        self
    }

    pub fn check_error_sources(&self) -> bool {
        self.check_error_sources
    }

    pub fn deny_anti_masking(&self) -> bool {
        self.deny_anti_masking
    }

    pub fn executor(&self) -> &E {
        &self.executor
    }

    pub(crate) fn boundaries(&self) -> Option<&(BoundaryRegistry, PathBuf)> {
        self.boundaries.as_ref()
    }

    /// Canonical SHA-256 of the loaded `#219` boundary registry (or deterministic digest of `"none"`).
    pub fn boundary_registry_sha256(&self) -> Result<String, VerifyError> {
        match &self.boundaries {
            Some((reg, _)) => Ok(contracts_schema::canonical_json_sha256(reg)?),
            None => Ok(contracts_schema::sha256_bytes(b"none")),
        }
    }

    /// Verify a single `VerificationTarget` fail-closed.
    pub fn verify_target(&self, target: &VerificationTarget) -> Result<TargetVerdict, VerifyError> {
        self.verify_target_with_matcher(target, &mut None)
    }

    fn verify_target_with_matcher<'a>(
        &'a self,
        target: &VerificationTarget,
        matcher: &mut Option<BoundaryMatcher<'a>>,
    ) -> Result<TargetVerdict, VerifyError> {
        // 1. Pre-flight integrity check (rejects internal axioms immediately).
        validate_target_preflight(target)?;

        // 2. Merge matching `#219` boundary registry entries.
        let active_boundaries = match &self.boundaries {
            Some((reg, repo_root)) => {
                let matcher = matcher.get_or_insert_with(|| BoundaryMatcher::new(reg));
                attach_target_boundaries(target, matcher, repo_root)
            }
            None => target.active_boundaries.clone(),
        };

        // 3. Annotation readiness separation: pending annotations NEVER reach `proved`/`conditional`.
        if target.annotation_status == AnnotationStatus::Pending {
            let progress = build_progress_record(ProofStatus::Unproved, Vec::new())?;
            let async_progress = target
                .async_progress
                .as_ref()
                .map(|spec| build_async_progress_report(ProofStatus::Unproved, spec, false))
                .transpose()?;
            let verdict = TargetVerdict {
                unwind_path: None,
                target_id: target.id.clone(),
                qualified_name: target.qualified_name.clone(),
                source_file: target.source_file.clone(),
                domain: target.domain,
                family: target.domain.family(),
                annotation_status: target.annotation_status,
                proof_status: ProofStatus::Unproved,
                theorem_names: Vec::new(),
                active_boundaries,
                progress,
                async_progress,
                conjunct_receipts: Vec::new(),
                antt_receipt: None,
                theorem_strength: None,
                unlowered_clause_count: 0,
                counterexamples: Vec::new(),
                diagnostic: Some(
                    "annotation_status is pending; readiness is strictly distinct from proof outcomes"
                        .to_string(),
                ),
            };
            validate_target_verdict(&verdict)?;
            return Ok(verdict);
        }

        // 4. Unverified internal dependencies cannot silently become axioms.
        if let Some(unverified) = target.internal_dependencies.iter().find(|d| !d.verified) {
            let progress = build_progress_record(ProofStatus::Unproved, Vec::new())?;
            let async_progress = target
                .async_progress
                .as_ref()
                .map(|spec| build_async_progress_report(ProofStatus::Unproved, spec, false))
                .transpose()?;
            let verdict = TargetVerdict {
                unwind_path: None,
                target_id: target.id.clone(),
                qualified_name: target.qualified_name.clone(),
                source_file: target.source_file.clone(),
                domain: target.domain,
                family: target.domain.family(),
                annotation_status: target.annotation_status,
                proof_status: ProofStatus::Unproved,
                theorem_names: Vec::new(),
                active_boundaries,
                progress,
                async_progress,
                conjunct_receipts: Vec::new(),
                antt_receipt: None,
                theorem_strength: None,
                unlowered_clause_count: 0,
                counterexamples: Vec::new(),
                diagnostic: Some(format!(
                    "internal dependency `{}` is not verified (cannot treat as axiom)",
                    unverified.target_id
                )),
            };
            validate_target_verdict(&verdict)?;
            return Ok(verdict);
        }

        // 5. Emit AnTT project targeting packaged libraries & discharge via dual-kernel AnTT.
        let project = emit_antt_project(target)?;
        let theorem_names = project.shown_theorems.clone();

        // If this target carries a real extracted SharedVerificationUnit, also check for
        // concrete counterexamples before/alongside dual-kernel AnTT execution so broken
        // source contracts are always refuted with concrete witness diagnostics.
        let shared_counterexample = match &target.obligation {
            ObligationSpec::SharedScalarUnit { unit } => {
                crate::shared_scalar::find_scalar_counterexample(unit, None)?
            }
            _ => None,
        };

        let (raw_status, receipt_opt, diagnostic) = if let Some(ce) = shared_counterexample {
            (
                ProofStatus::Violated,
                None,
                Some(format!(
                    "concrete counterexample refuted `{}` at args {:?} (observed={:?})",
                    ce.failed_clause, ce.arguments, ce.observed_result
                )),
            )
        } else {
            match self.executor.execute(&project) {
                Ok(receipt) => {
                    if matches!(target.obligation, ObligationSpec::SharedScalarUnit { .. }) {
                        crate::shared_scalar::check_scalar_receipt(&receipt, &project)?;
                    } else {
                        receipt.verify_integrity()?;
                    }
                    match receipt.verdict {
                        DualKernelVerdict::Passed => (ProofStatus::Proved, Some(receipt), None),
                        DualKernelVerdict::Rejected => (
                            ProofStatus::Violated,
                            Some(receipt),
                            Some(
                                "AnTT dual-kernel receipt reported `rejected` verdict".to_string(),
                            ),
                        ),
                        DualKernelVerdict::ToolError => (
                            ProofStatus::ToolError,
                            Some(receipt),
                            Some(
                                "AnTT dual-kernel receipt reported `tool-error` verdict"
                                    .to_string(),
                            ),
                        ),
                    }
                }
                Err(AnTTError::ElaborationFailed {
                    exit_code: Some(1),
                    reason,
                    ..
                }) => (
                    ProofStatus::Violated,
                    None,
                    Some(format!("contract obligation rejected by AnTT: {reason}")),
                ),
                Err(AnTTError::DualKernelFailed {
                    exit_code: Some(1),
                    reason,
                    ..
                }) => (
                    ProofStatus::Violated,
                    None,
                    Some(format!("obligation rejected by AnTT dual kernel: {reason}")),
                ),
                Err(err @ AnTTError::ConstructiveAuditFailed { .. })
                | Err(err @ AnTTError::ForbiddenFlag { .. })
                | Err(err @ AnTTError::OanttHasAxioms { .. })
                | Err(err @ AnTTError::OanttHasHoles { .. })
                | Err(err @ AnTTError::OanttHasRefused { .. })
                | Err(err @ AnTTError::InvalidOantt { .. })
                | Err(err @ AnTTError::ReceiptIntegrity(_)) => (
                    ProofStatus::ToolError,
                    None,
                    Some(format!("fail-closed integrity rejection: {err}")),
                ),
                Err(err) => (
                    ProofStatus::ToolError,
                    None,
                    Some(format!("AnTT tool error: {err}")),
                ),
            }
        };

        // 6. Enforce `#219` boundary cap (max `Conditional` if any active boundary exists).
        let is_conditional_progress_domain =
            target.domain == VerificationDomain::AsyncConditionalProgress;
        let mut proof_status = classify_with_boundaries(raw_status, &active_boundaries);

        // 7. Enforce strict safety vs progress separation (`discharged_by_safety == false` ALWAYS).
        let (progress, async_progress) = match &target.async_progress {
            Some(spec) => {
                // Only dedicated conditional-progress domain proofs can check progress;
                // safety proofs (`AsyncFrameLifetime`, `AsyncTemporalSafety`, etc.) NEVER discharge progress!
                let can_check_progress = is_conditional_progress_domain
                    && matches!(proof_status, ProofStatus::Proved | ProofStatus::Conditional);
                let ap = if can_check_progress {
                    match build_async_progress_report(proof_status, spec, true) {
                        Ok(report) => report,
                        Err(_) => {
                            // Missing premise categories -> progress cannot be checked (stays unproved).
                            proof_status = ProofStatus::Unproved;
                            build_async_progress_report(ProofStatus::Unproved, spec, false)?
                        }
                    }
                } else {
                    build_async_progress_report(proof_status, spec, false)?
                };
                if is_conditional_progress_domain
                    && matches!(proof_status, ProofStatus::Proved | ProofStatus::Conditional)
                {
                    // Explicit scheduling premises always yield `Conditional`, never unconditional `Proved`.
                    proof_status = ProofStatus::Conditional;
                }
                let premise_strings: Vec<String> =
                    spec.premises.iter().map(|p| p.statement.clone()).collect();
                let progress = build_progress_record(ap.status, premise_strings)?;
                (progress, Some(ap))
            }
            None => {
                if is_conditional_progress_domain {
                    // Conditional progress without explicit scheduling premises cannot be Proved/Conditional,
                    // while preserving Violated/Unsupported/ToolError failures!
                    if matches!(proof_status, ProofStatus::Proved | ProofStatus::Conditional) {
                        proof_status = ProofStatus::Unproved;
                    }
                    let progress = build_progress_record(ProofStatus::Unproved, Vec::new())?;
                    (progress, None)
                } else {
                    // Safety proof: progress is ALWAYS Unproved and `discharged_by_safety == false`.
                    let progress = build_progress_record(ProofStatus::Unproved, Vec::new())?;
                    (progress, None)
                }
            }
        };

        let verdict = TargetVerdict {
            unwind_path: None,
            target_id: target.id.clone(),
            qualified_name: target.qualified_name.clone(),
            source_file: target.source_file.clone(),
            domain: target.domain,
            family: target.domain.family(),
            annotation_status: target.annotation_status,
            proof_status,
            theorem_names,
            active_boundaries,
            progress,
            async_progress,
            conjunct_receipts: Vec::new(),
            antt_receipt: receipt_opt,
            theorem_strength: None,
            unlowered_clause_count: 0,
            counterexamples: Vec::new(),
            diagnostic,
        };

        // Every executor receipt was checked above and moved unchanged into the verdict.
        validate_verdict_structure(&verdict)?;
        Ok(verdict)
    }

    /// Verify a batch of targets and produce a sealed `VerificationReceipt`.
    pub fn verify_targets(
        &self,
        suite_name: impl Into<String>,
        profile: impl Into<String>,
        targets: &[VerificationTarget],
    ) -> Result<VerificationReceipt, VerifyError> {
        let mut verdicts = Vec::with_capacity(targets.len());
        let mut matcher = None;
        for target in targets {
            verdicts.push(self.verify_target_with_matcher(target, &mut matcher)?);
        }
        VerificationReceipt::build(suite_name, profile, verdicts)
    }

    /// Verify a named built-in suite (optionally filtered to a single target ID or substring).
    pub fn verify_suite(
        &self,
        suite: &str,
        profile: impl Into<String>,
        target_filter: Option<&str>,
    ) -> Result<VerificationReceipt, VerifyError> {
        let mut targets = builtin_suite_targets(suite)?;
        if let Some(filter) = target_filter {
            targets.retain(|t| {
                t.id == filter
                    || t.qualified_name == filter
                    || t.id.contains(filter)
                    || t.qualified_name.contains(filter)
            });
            if targets.is_empty() {
                return Err(VerifyError::UnknownSuite(format!(
                    "no targets matched filter `{filter}` in suite `{suite}`"
                )));
            }
        }
        self.verify_targets(suite, profile, &targets)
    }

    /// Verify a real extracted C++ or Rust `SharedVerificationUnit` end-to-end
    /// with fresh before/after extraction integrity checks, optional C++ IR
    /// counterexample execution, and `#219` boundary enforcement. The initial
    /// preview must agree with the validated pre-proof snapshot.
    pub fn verify_shared_unit_fresh<F>(
        &self,
        mut extract_fn: F,
        ir_functions: Option<&[IrFunction]>,
    ) -> Result<crate::shared_scalar::SharedVerificationVerdict, VerifyError>
    where
        F: FnMut() -> Result<SharedVerificationUnit, VerifyError>,
    {
        let preview = extract_fn()?;
        crate::shared_scalar::verify_shared_snapshots(
            extract_fn,
            &self.executor,
            move |unit| {
                if preview != *unit {
                    return Err(VerifyError::IntegrityViolation(format!(
                        "freshness violation for `{}`: unit changed after boundary preview",
                        unit.id
                    )));
                }
                Ok(self.shared_unit_boundaries(unit))
            },
            ir_functions,
        )
    }

    /// Verify a single already-extracted `SharedVerificationUnit` end-to-end.
    pub fn verify_shared_unit(
        &self,
        unit: &SharedVerificationUnit,
        ir_functions: Option<&[IrFunction]>,
    ) -> Result<crate::shared_scalar::SharedVerificationVerdict, VerifyError> {
        crate::shared_scalar::verify_shared_snapshots(
            || Ok(unit),
            &self.executor,
            |snapshot| Ok(self.shared_unit_boundaries(snapshot)),
            ir_functions,
        )
    }

    fn shared_unit_boundaries(&self, unit: &SharedVerificationUnit) -> Vec<ActiveBoundary> {
        match &self.boundaries {
            Some((reg, repo_root)) => match_active_boundaries(
                &BoundaryMatcher::new(reg),
                repo_root,
                &[unit.qualified_name.clone(), unit.id.clone()],
                std::slice::from_ref(&unit.source.begin.file),
                &[],
            ),
            None => Vec::new(),
        }
    }
}

/// Complete canonical scheduling premises covering all 4 required categories.
pub fn canonical_async_premises() -> Vec<SchedulingPremise> {
    vec![
        SchedulingPremise {
            category: PremiseCategory::Fairness,
            statement: "shard reactor polls every runnable coroutine task fairly without starvation"
                .to_string(),
            scope: "scheduler".to_string(),
        },
        SchedulingPremise {
            category: PremiseCategory::MessageDelivery,
            statement: "cross-shard wakeup messages are delivered reliably without permanent loss"
                .to_string(),
            scope: "smp".to_string(),
        },
        SchedulingPremise {
            category: PremiseCategory::ProducerCompletion,
            statement: "awaited producer completes in finite reactor ticks under bounded load"
                .to_string(),
            scope: "producer".to_string(),
        },
        SchedulingPremise {
            category: PremiseCategory::CancellationPolicy,
            statement: "cancellation requests propagate cleanly without stalling continuation cleanup"
                .to_string(),
            scope: "cancellation".to_string(),
        },
    ]
}

/// Construct the canonical verification target covering each of the 22 domains
/// across `verification/*`, `lifetime/*`, `asynchronous/*`, and `preservation/*`.
pub fn canonical_domain_target(domain: VerificationDomain) -> VerificationTarget {
    match domain {
        VerificationDomain::Scalar => VerificationTarget {
            id: "verification::scalar::wrapping_add_u32".to_string(),
            qualified_name: "verification::scalar::wrapping_add_u32".to_string(),
            source_file: "src/scalar.cc".to_string(),
            domain,
            annotation_status: AnnotationStatus::Ready,
            obligation: ObligationSpec::ScalarEval {
                expr: ScalarExpr::Add {
                    modulus: 256,
                    left: Box::new(ScalarExpr::Literal { value: 10 }),
                    right: Box::new(ScalarExpr::Literal { value: 20 }),
                },
                env_default: 0,
                expected: 30,
                guard_expr: Some(ScalarExpr::Less {
                    left: Box::new(ScalarExpr::Literal { value: 10 }),
                    right: Box::new(ScalarExpr::Literal { value: 200 }),
                }),
            },
            active_boundaries: Vec::new(),
            internal_dependencies: Vec::new(),
            async_progress: None,
        },
        VerificationDomain::Structured => VerificationTarget {
            id: "verification::structured::downcast_active".to_string(),
            qualified_name: "verification::structured::downcast_active".to_string(),
            source_file: "src/structured.rs".to_string(),
            domain,
            annotation_status: AnnotationStatus::Ready,
            obligation: ObligationSpec::StructuredDowncast {
                active_tag: 2,
                required_tag: 2,
                payload: 42,
                expect_valid: true,
            },
            active_boundaries: Vec::new(),
            internal_dependencies: Vec::new(),
            async_progress: None,
        },
        VerificationDomain::Collections => VerificationTarget {
            id: "verification::collections::handle_erase".to_string(),
            qualified_name: "verification::collections::handle_erase".to_string(),
            source_file: "src/collections.rs".to_string(),
            domain,
            annotation_status: AnnotationStatus::Ready,
            obligation: ObligationSpec::CollectionHandle {
                handle: 1,
                payload: 7,
                expect_alive_before: true,
                expect_alive_after_erase: false,
            },
            active_boundaries: Vec::new(),
            internal_dependencies: Vec::new(),
            async_progress: None,
        },
        VerificationDomain::Transfer => VerificationTarget {
            id: "verification::transfer::eventual_step".to_string(),
            qualified_name: "verification::transfer::eventual_step".to_string(),
            source_file: "src/transfer.rs".to_string(),
            domain,
            annotation_status: AnnotationStatus::Ready,
            obligation: ObligationSpec::TransferProgress {
                steps: 2,
                expect_eventual: true,
            },
            active_boundaries: Vec::new(),
            internal_dependencies: Vec::new(),
            async_progress: None,
        },
        VerificationDomain::Cleanup => VerificationTarget {
            id: "verification::cleanup::unwind_descent".to_string(),
            qualified_name: "verification::cleanup::unwind_descent".to_string(),
            source_file: "src/cleanup.rs".to_string(),
            domain,
            annotation_status: AnnotationStatus::Ready,
            obligation: ObligationSpec::CleanupDescent {
                rank: 5,
                field_ranks: vec![3, 1],
                expect_valid: true,
            },
            active_boundaries: Vec::new(),
            internal_dependencies: Vec::new(),
            async_progress: None,
        },
        VerificationDomain::Exits => VerificationTarget {
            id: "verification::exits::ownership_release".to_string(),
            qualified_name: "verification::exits::ownership_release".to_string(),
            source_file: "src/exits.rs".to_string(),
            domain,
            annotation_status: AnnotationStatus::Ready,
            obligation: ObligationSpec::ExitsOwnership {
                site: 1,
                initial_bytes: 0,
                capacity: 4,
                expected_result: 1,
            },
            active_boundaries: Vec::new(),
            internal_dependencies: Vec::new(),
            async_progress: None,
        },
        VerificationDomain::Callback => VerificationTarget {
            id: "verification::callback::admit_override".to_string(),
            qualified_name: "verification::callback::admit_override".to_string(),
            source_file: "src/callback.rs".to_string(),
            domain,
            annotation_status: AnnotationStatus::Ready,
            obligation: ObligationSpec::CallbackAdmit {
                target: 2,
                known_targets: vec![1, 2, 3],
            },
            active_boundaries: Vec::new(),
            internal_dependencies: Vec::new(),
            async_progress: None,
        },
        VerificationDomain::Boundary => VerificationTarget {
            id: "verification::boundary::publish_prefix".to_string(),
            qualified_name: "verification::boundary::publish_prefix".to_string(),
            source_file: "src/boundary.rs".to_string(),
            domain,
            annotation_status: AnnotationStatus::Ready,
            obligation: ObligationSpec::BoundaryPublish {
                base: 8,
                written: 4,
                expected_prefix: 12,
            },
            active_boundaries: Vec::new(),
            internal_dependencies: Vec::new(),
            async_progress: None,
        },
        VerificationDomain::Interference => VerificationTarget {
            id: "verification::interference::ranked_lock_order".to_string(),
            qualified_name: "verification::interference::ranked_lock_order".to_string(),
            source_file: "src/interference.rs".to_string(),
            domain,
            annotation_status: AnnotationStatus::Ready,
            obligation: ObligationSpec::InterferenceOrder {
                actor_rank: 0,
                lock_rank: 1,
                ordered_atomic: true,
            },
            active_boundaries: Vec::new(),
            internal_dependencies: Vec::new(),
            async_progress: None,
        },
        VerificationDomain::Loans => VerificationTarget {
            id: "verification::loans::disjoint_intervals".to_string(),
            qualified_name: "verification::loans::disjoint_intervals".to_string(),
            source_file: "src/loans.rs".to_string(),
            domain,
            annotation_status: AnnotationStatus::Ready,
            obligation: ObligationSpec::LoansDisjoint {
                start_a: 0,
                len_a: 4,
                start_b: 4,
                len_b: 8,
                expect_apart: true,
            },
            active_boundaries: Vec::new(),
            internal_dependencies: Vec::new(),
            async_progress: None,
        },
        VerificationDomain::Memory => VerificationTarget {
            id: "verification::memory::rmw_bit_projection".to_string(),
            qualified_name: "verification::memory::rmw_bit_projection".to_string(),
            source_file: "src/memory.rs".to_string(),
            domain,
            annotation_status: AnnotationStatus::Ready,
            obligation: ObligationSpec::MemoryBitProjection {
                same_bit: true,
                new_value: true,
                old_value: false,
                expected: true,
            },
            active_boundaries: Vec::new(),
            internal_dependencies: Vec::new(),
            async_progress: None,
        },
        VerificationDomain::Events => VerificationTarget {
            id: "verification::events::reservation_release".to_string(),
            qualified_name: "verification::events::reservation_release".to_string(),
            source_file: "src/events.rs".to_string(),
            domain,
            annotation_status: AnnotationStatus::Ready,
            obligation: ObligationSpec::EventsTerminalPath {
                expect_success_release: true,
            },
            active_boundaries: Vec::new(),
            internal_dependencies: Vec::new(),
            async_progress: None,
        },
        VerificationDomain::Specialization => VerificationTarget {
            id: "verification::specialization::cleanup_trace".to_string(),
            qualified_name: "verification::specialization::cleanup_trace".to_string(),
            source_file: "src/specialization.rs".to_string(),
            domain,
            annotation_status: AnnotationStatus::Ready,
            obligation: ObligationSpec::SpecializationFinish {
                release: true,
                dtor_ok: true,
                expect_dropped_normal: true,
            },
            active_boundaries: Vec::new(),
            internal_dependencies: Vec::new(),
            async_progress: None,
        },
        VerificationDomain::External => VerificationTarget {
            id: "verification::external::opaque_resume".to_string(),
            qualified_name: "verification::external::opaque_resume".to_string(),
            source_file: "src/external.rs".to_string(),
            domain,
            annotation_status: AnnotationStatus::Ready,
            obligation: ObligationSpec::ExternalResume {
                pc: 1,
                dst: 2,
                state: 3,
                work: 5,
                payload: 9,
                expected_work: 5,
            },
            // External opaque provider is a `#219` boundary -> caps verdict at `Conditional`.
            active_boundaries: vec![ActiveBoundary {
                boundary_id: "external-opaque-provider".to_string(),
                category: "external-abi".to_string(),
                reason: "opaque external callee body is outside verified translation unit"
                    .to_string(),
                assumption_text: "external provider respects resume contract without unwinding"
                    .to_string(),
            }],
            internal_dependencies: Vec::new(),
            async_progress: None,
        },
        VerificationDomain::Lifetime => VerificationTarget {
            id: "lifetime::state::write_cell".to_string(),
            qualified_name: "lifetime::state::write_cell".to_string(),
            source_file: "src/lifetime.cc".to_string(),
            domain,
            annotation_status: AnnotationStatus::Ready,
            obligation: ObligationSpec::LifetimeStateWrite {
                cell_addr: 4,
                written_value: 77,
                expected_value: 77,
                expected_status: 0,
            },
            active_boundaries: Vec::new(),
            internal_dependencies: Vec::new(),
            async_progress: None,
        },
        VerificationDomain::Loops => VerificationTarget {
            id: "lifetime::loops::bounded_counter".to_string(),
            qualified_name: "lifetime::loops::bounded_counter".to_string(),
            source_file: "src/loops.cc".to_string(),
            domain,
            annotation_status: AnnotationStatus::Ready,
            obligation: ObligationSpec::LoopInvariant {
                fuel: 4,
                init_counter: 0,
                limit: 3,
                expected_final: 3,
            },
            active_boundaries: Vec::new(),
            internal_dependencies: Vec::new(),
            async_progress: None,
        },
        VerificationDomain::AsyncFrameLifetime => VerificationTarget {
            id: "asynchronous::frame::step_transition".to_string(),
            qualified_name: "asynchronous::frame::step_transition".to_string(),
            source_file: "src/coroutine.cc".to_string(),
            domain,
            annotation_status: AnnotationStatus::Ready,
            obligation: ObligationSpec::AsyncFrameTransition {
                initial_state: 3,
                initial_pc: 1,
                next_pc: 2,
                expected_pc: 2,
            },
            active_boundaries: Vec::new(),
            internal_dependencies: Vec::new(),
            async_progress: Some(AsyncProgressSpec {
                obligation: ProgressObligationKind::EventualCompletion,
                premises: canonical_async_premises(),
            }),
        },
        VerificationDomain::AsyncTemporalSafety => VerificationTarget {
            id: "asynchronous::temporal::state_sequence".to_string(),
            qualified_name: "asynchronous::temporal::state_sequence".to_string(),
            source_file: "src/async_state.cc".to_string(),
            domain,
            annotation_status: AnnotationStatus::Ready,
            obligation: ObligationSpec::AsyncTemporalSafety {
                cell_addr: 4,
                value: 19,
                expected_value: 19,
            },
            active_boundaries: Vec::new(),
            internal_dependencies: Vec::new(),
            async_progress: Some(AsyncProgressSpec {
                obligation: ProgressObligationKind::ContinuationDispatch,
                premises: canonical_async_premises(),
            }),
        },
        VerificationDomain::AsyncConditionalProgress => VerificationTarget {
            id: "asynchronous::progress::conditional_eventual".to_string(),
            qualified_name: "asynchronous::progress::conditional_eventual".to_string(),
            source_file: "src/async_progress.cc".to_string(),
            domain,
            annotation_status: AnnotationStatus::Ready,
            obligation: ObligationSpec::AsyncConditionalProgress {
                delay_ticks: 2,
                expect_eventual: true,
            },
            active_boundaries: Vec::new(),
            internal_dependencies: Vec::new(),
            async_progress: Some(AsyncProgressSpec {
                obligation: ProgressObligationKind::EventualCompletion,
                premises: canonical_async_premises(),
            }),
        },
        VerificationDomain::PreservationScalar => VerificationTarget {
            id: "preservation::scalar::ast_ir_sum".to_string(),
            qualified_name: "preservation::scalar::ast_ir_sum".to_string(),
            source_file: "src/preservation_scalar.cc".to_string(),
            domain,
            annotation_status: AnnotationStatus::Ready,
            obligation: ObligationSpec::PreservationScalarEq {
                modulus: 256,
                lhs: 13,
                rhs: 29,
                expected_equal: true,
            },
            active_boundaries: Vec::new(),
            internal_dependencies: Vec::new(),
            async_progress: None,
        },
        VerificationDomain::PreservationState => VerificationTarget {
            id: "preservation::state::ast_save_value".to_string(),
            qualified_name: "preservation::state::ast_save_value".to_string(),
            source_file: "src/preservation_state.cc".to_string(),
            domain,
            annotation_status: AnnotationStatus::Ready,
            obligation: ObligationSpec::PreservationStateEq {
                slot: 4,
                value: 99,
                expected_value: 99,
            },
            active_boundaries: Vec::new(),
            internal_dependencies: Vec::new(),
            async_progress: None,
        },
        VerificationDomain::PreservationLoops => VerificationTarget {
            id: "preservation::loops::source_unroll".to_string(),
            qualified_name: "preservation::loops::source_unroll".to_string(),
            source_file: "src/preservation_loops.cc".to_string(),
            domain,
            annotation_status: AnnotationStatus::Ready,
            obligation: ObligationSpec::PreservationLoopEq {
                fuel: 2,
                expected_status: 0,
            },
            active_boundaries: Vec::new(),
            internal_dependencies: Vec::new(),
            async_progress: None,
        },
    }
}

/// Resolve a suite name (`all`, family name, or specific domain name) to its canonical targets.
pub fn builtin_suite_targets(suite: &str) -> Result<Vec<VerificationTarget>, VerifyError> {
    let normalized = suite.trim().to_ascii_lowercase();
    let domains: Vec<VerificationDomain> = match normalized.as_str() {
        "all" => VerificationDomain::ALL.to_vec(),
        "verification" => VerificationDomain::ALL
            .iter()
            .copied()
            .filter(|d| d.family() == DomainFamily::Verification)
            .collect(),
        "lifetime" => VerificationDomain::ALL
            .iter()
            .copied()
            .filter(|d| d.family() == DomainFamily::Lifetime)
            .collect(),
        "asynchronous" | "async" => VerificationDomain::ALL
            .iter()
            .copied()
            .filter(|d| d.family() == DomainFamily::Asynchronous)
            .collect(),
        "preservation" => VerificationDomain::ALL
            .iter()
            .copied()
            .filter(|d| d.family() == DomainFamily::Preservation)
            .collect(),
        other => {
            if let Some(&dom) = VerificationDomain::ALL
                .iter()
                .find(|d| d.as_str() == other)
            {
                vec![dom]
            } else {
                return Err(VerifyError::UnknownSuite(suite.to_string()));
            }
        }
    };
    Ok(domains.into_iter().map(canonical_domain_target).collect())
}
