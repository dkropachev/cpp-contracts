//! Generic source-linked Rust MIR verification over compiler-extracted
//! `RustExtractionReport`s (zero target-specific models or hardcoded bindings).
//!
//! Discharges every compiler-extracted Rust definition honestly:
//! - Unannotated definitions remain `AnnotationStatus::Pending` and `ProofStatus::Unproved`.
//! - Annotated definitions with unsupported MIR bodies become `ProofStatus::Unsupported`.
//! - Annotated scalar definitions lowered to `SharedVerificationUnit` are discharged
//!   through `VerificationEngine::verify_shared_unit` (concrete counterexample search,
//!   constructive `Scalar.antt` + Rattle `.rt` dual-traversal, real dual-kernel AnTT,
//!   `#219` boundary enforcement, and `progress.discharged_by_safety == false`).

pub(super) mod nested;
mod replay;
pub use nested::NestedBody;

use contracts_boundaries::BoundaryMatcher;
use contracts_frontend_rust::{
    CompilerItem, ContractMetadata, RawRustFunction, RustDefinition, RustExtractionReport,
    Translation,
};
use contracts_schema::{AnnotationStatus, ProofStatus};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Mutex, OnceLock};

use super::cache::{CacheInputs, RustMirProofCache};
use crate::classify::{
    build_progress_record, match_active_boundaries, validate_target_verdict,
    validate_verdict_structure,
};
use crate::engine::{AnTTExecutor, VerificationEngine};
use crate::error::VerifyError;
use crate::evidence::VerificationReceipt;
use crate::model::{ActiveBoundary, DomainFamily, TargetVerdict, VerificationDomain};

type PreparedBoundaries<'a> =
    dyn Fn(&RawRustFunction, &str, Vec<ActiveBoundary>) -> Vec<ActiveBoundary> + Sync + 'a;

/// Share registry preparation across the workers of one extraction. Cache hits
/// reuse that matcher when reconstructing boundary classifications.
pub(super) struct MirBatch<'a, E: AnTTExecutor> {
    pub(super) engine: &'a VerificationEngine<E>,
    matcher: OnceLock<BoundaryMatcher<'a>>,
    prepared: Option<&'a PreparedBoundaries<'a>>,
    pub(super) nested: Option<&'a Mutex<nested::NestedProofs>>,
}

impl<'a, E: AnTTExecutor> MirBatch<'a, E> {
    pub(super) fn new(engine: &'a VerificationEngine<E>) -> Self {
        Self {
            engine,
            matcher: OnceLock::new(),
            prepared: None,
            nested: None,
        }
    }

    pub(super) fn active_boundaries(
        &self,
        raw: &RawRustFunction,
        target_id: &str,
        existing: Vec<ActiveBoundary>,
    ) -> Vec<ActiveBoundary> {
        if let Some(resolve) = self.prepared {
            return resolve(raw, target_id, existing);
        }
        let Some((registry, root)) = self.engine.boundaries() else {
            return existing;
        };
        let matcher = self.matcher.get_or_init(|| BoundaryMatcher::new(registry));
        match_active_boundaries(
            matcher,
            root,
            &[raw.qualified_name.clone(), target_id.to_string()],
            std::slice::from_ref(&raw.source.begin.file),
            &existing,
        )
    }
}

/// Eligibility checks for independent synchronous leaf termination.
/// A finite acyclic graph has no infinite path when every block consists
/// only of primitive operations. Reject missing evidence and delegated
/// operations, including calls discharged separately for panic freedom.
pub(super) fn primitive_body(raw: &RawRustFunction) -> bool {
    let mir = &raw.mir_safety;
    !raw.is_async
        && !raw.is_unsafe
        && raw.coroutines.is_empty()
        && raw.cleanups.is_empty()
        && raw.unrolled_backedges == 0
        && mir["is_acyclic"] == true
        && mir["has_normal_return"] == true
        && mir["has_unsafe_block"] == false
        && mir["block_count"].as_u64().is_some_and(|count| count > 0)
        && [
            "verified_sysroot_callees",
            "verified_uninhabited_unwraps",
            "normal_drops",
            "closures",
            "coroutine_bodies",
            "inline_asm_blocks",
            "other_terminators",
        ]
        .iter()
        .all(|&key| mir[key].as_array().is_some_and(Vec::is_empty))
}

pub(super) fn primitive_leaf(raw: &RawRustFunction) -> bool {
    primitive_body(raw)
        && raw.dependencies.is_empty()
        && ["callees", "call_sites", "delegated_def_hashes", "callee_qualified_names"]
            .iter()
            .all(|&key| raw.mir_safety[key].as_array().is_some_and(Vec::is_empty))
}

fn verify_one_definition<E: AnTTExecutor>(
    def: &RustDefinition,
    report: &RustExtractionReport,
    batch: &MirBatch<'_, E>,
) -> Result<TargetVerdict, VerifyError> {
    let raw = &report.extraction.functions[def.function_index];
    let source_file = raw.source.begin.file.clone();

    // 1. Unannotated definitions can never be proved or promoted.
    if def.annotation.is_none() {
        let progress = build_progress_record(ProofStatus::Unproved, Vec::new())?;
        let verdict = TargetVerdict {
            unwind_path: None,
            target_id: def.id.clone(),
            qualified_name: raw.qualified_name.clone(),
            source_file,
            domain: VerificationDomain::Scalar,
            family: DomainFamily::Verification,
            annotation_status: AnnotationStatus::Pending,
            proof_status: ProofStatus::Unproved,
            theorem_names: Vec::new(),
            active_boundaries: Vec::new(),
            progress,
            async_progress: None,
            conjunct_receipts: Vec::new(),
            antt_receipt: None,
            theorem_strength: None,
            unlowered_clause_count: 0,
            counterexamples: Vec::new(),
            diagnostic: Some(
                "function lacks inline `#[contract(...)]` annotation; readiness is distinct from proof outcomes"
                    .to_string(),
            ),
        };
        validate_target_verdict(&verdict)?;
        return Ok(verdict);
    }

    // 2. Annotated definitions either lower to a pure SharedVerificationUnit,
    //    discharge via the generic stateful/cursor-split/atomic/tagged verifier,
    //    discharge via the generic structural MIR verifier, or stay honestly `Unsupported`.
    match &def.translation {
        Translation::Unsupported { reason } => {
            if let Some(meta) = def.annotation.as_ref() {
                // A scalar payload exposes result.tag and result.<variant>
                // to the stateful parser. Handle pure discriminant predicates
                // with the constructor analysis before that parser sees them.
                let functional = || super::functional::try_verify_in_batch(raw, &def.id, meta, batch);
                let stateful = || crate::stateful::try_verify_stateful_rust_function(
                    raw,
                    &def.id,
                    meta,
                    report.extraction.pointer_width,
                    batch.engine,
                );
                let specialized = if raw.result_variants.is_array()
                    && raw.mutable_parameters.is_empty()
                    && meta.modifies.is_empty()
                    && meta.ordering.is_none()
                {
                    match functional()? {
                        Some(v) => Some(v),
                        None => stateful()?,
                    }
                } else {
                    match stateful()? {
                        Some(v) => Some(v),
                        None => functional()?,
                    }
                };
                if let Some(verdict) = specialized {
                    validate_target_verdict(&verdict)?;
                    return Ok(verdict);
                }
                if let Some(verdict) =
                    super::structural::try_verify_in_batch(raw, &def.id, meta, batch)?
                {
                    validate_target_verdict(&verdict)?;
                    return Ok(verdict);
                }
            }
            let progress = build_progress_record(ProofStatus::Unproved, Vec::new())?;
            let verdict = TargetVerdict {
                unwind_path: None,
                target_id: def.id.clone(),
                qualified_name: raw.qualified_name.clone(),
                source_file,
                domain: VerificationDomain::Scalar,
                family: DomainFamily::Verification,
                annotation_status: AnnotationStatus::Ready,
                proof_status: ProofStatus::Unsupported,
                theorem_names: Vec::new(),
                active_boundaries: Vec::new(),
                progress,
                async_progress: None,
                conjunct_receipts: Vec::new(),
                antt_receipt: None,
                theorem_strength: None,
                unlowered_clause_count: 0,
                counterexamples: Vec::new(),
                diagnostic: Some(reason.clone()),
            };
            validate_target_verdict(&verdict)?;
            Ok(verdict)
        }
        Translation::Shared { unit } => {
            let shared = batch.engine.verify_shared_unit(unit, None)?;
            let theorem_names = shared.theorem_name.into_iter().collect();
            let verdict = TargetVerdict {
                unwind_path: None,
                target_id: shared.target_id,
                qualified_name: shared.qualified_name,
                source_file,
                domain: VerificationDomain::Scalar,
                family: DomainFamily::Verification,
                annotation_status: shared.annotation_status,
                proof_status: shared.proof_status,
                theorem_names,
                active_boundaries: shared.active_boundaries,
                progress: shared.progress,
                async_progress: None,
                conjunct_receipts: Vec::new(),
                antt_receipt: shared.antt_receipt,
                theorem_strength: None,
                unlowered_clause_count: 0,
                counterexamples: Vec::new(),
                diagnostic: shared.diagnostic,
            };
            validate_target_verdict(&verdict)?;
            Ok(verdict)
        }
    }
}

// A passing specialized verdict alone is insufficient when an owner has
// closures or coroutines. Complete the exit proof before caching the result.
fn verify_one_fresh<E: AnTTExecutor>(
    def: &RustDefinition,
    report: &RustExtractionReport,
    batch: &MirBatch<'_, E>,
    calls: Option<String>,
) -> Result<TargetVerdict, VerifyError> {
    let mut verdict = verify_one_definition(def, report, batch)?;
    if verdict.proof_status.is_discharged() {
        let raw = &report.extraction.functions[def.function_index];
        let unwind = def.annotation.as_ref().and_then(|a| a.exits.as_deref()) == Some("unwind");
        if let Some(proofs) = batch.nested {
            // Specialized functional proofs need a separate structural
            // check if their lowering did not already check the children.
            if !unwind
                && nested::has_children(raw)
                && !proofs.lock().unwrap().certificates.contains_key(&def.id)
            {
                let meta = def
                    .annotation
                    .as_ref()
                    .ok_or_else(|| VerifyError::RustMir("missing owner annotation".into()))?;
                let exits =
                    super::structural::verify_effects_exits(raw, &def.id, meta, false, batch)?
                        .ok_or_else(|| VerifyError::RustMir("missing owner exits".into()))?;
                if !matches!(
                    exits.proof_status,
                    ProofStatus::Proved | ProofStatus::Conditional
                ) {
                    return Ok(exits);
                }
                verdict =
                    super::structural::merge_conjunctive_verdicts(vec![verdict, exits]).unwrap();
            }
        }
        // Scalar and stateful lowering can bypass structural verification.
        // Complete their independent progress check before caching.
        if verdict.progress.outcome == ProofStatus::Unproved
            && verdict.progress.premises.is_empty()
            && !unwind
            && def.annotation.as_ref().is_some_and(|m| {
                m.progress.is_none() && m.decreases.as_deref()
                    .is_none_or(|r| super::progress::ranked::matches_rank(raw, r))
            })
        {
            let (progress, proof) = super::progress::termination::check(raw, calls, batch.engine)?;
            if let Some(receipt) = proof {
                verdict.progress = progress;
                verdict.theorem_names.extend(receipt.dual_kernel.shown_theorems.iter().cloned());
                verdict.conjunct_receipts.push(receipt);
            }
        }
        super::progress::registration::attach(raw, &mut verdict, batch.engine)?;
    }
    Ok(verdict)
}

fn verify_one_with_cache<E: AnTTExecutor + Sync>(
    def: &RustDefinition,
    report: &RustExtractionReport,
    batch: &MirBatch<'_, E>,
    cache: Option<(&RustMirProofCache, &CacheInputs<'_>)>,
) -> Result<TargetVerdict, VerifyError> {
    let calls = report.extraction.functions.get(def.function_index)
        .and_then(|raw| super::progress::termination::calls(raw, report));
    if let Some((store, inputs)) = cache {
        // Pending definitions always produce a fresh Unproved verdict. Invalid
        // indices still go through compute_key's checked error path.
        if def.annotation.is_none() && def.function_index < report.extraction.functions.len() {
            let verdict = verify_one_fresh(def, report, batch, calls)?;
            store.record(&verdict, None, false);
            return Ok(verdict);
        }
        let key = store.compute_key_with_inputs(def, report, inputs, calls.as_deref())?;
        let raw = &report.extraction.functions[def.function_index];
        if let Some(cached) = store.lookup(&key).map_err(|err| {
            VerifyError::IntegrityViolation(format!("{} ({}): {err}", def.id, raw.qualified_name))
        })? {
            if cached.target_id != def.id
                || cached.qualified_name != raw.qualified_name
                || cached.source_file != raw.source.begin.file
            {
                return Err(VerifyError::IntegrityViolation(format!(
                    "cached verdict does not identify {} ({})",
                    def.id, raw.qualified_name
                )));
            }
            let meta = def.annotation.as_ref().ok_or_else(|| {
                VerifyError::IntegrityViolation("cached target has no annotation".into())
            })?;
            replay::check(def, report, batch, calls.clone(), &cached, store)?;
            super::progress::replay(raw, meta, calls, &cached).map_err(|err| {
                VerifyError::IntegrityViolation(format!("stale progress for {}: {err}", def.id))
            })?;
            store.record(&cached, Some(&key), true);
            return Ok(cached);
        }
        let verdict = verify_one_fresh(def, report, batch, calls)?;
        store.record(&verdict, Some(&key), false);
        store.store(&key, &verdict)?;
        return Ok(verdict);
    }
    verify_one_fresh(def, report, batch, calls)
}

/// Verify all compiler-extracted definitions in a `RustExtractionReport` through
/// `engine`, returning a sealed `VerificationReceipt`.
///
/// Every passing (`Proved` or `Conditional`) verdict retains its real dual-kernel
/// `AnTTReceipt` (carrying non-fixture `input_digests["src/Lib.antt"]` and
/// `receipt_sha256`). Unannotated definitions remain `Unproved`, unsupported MIR
/// bodies remain `Unsupported`, and refuted contracts become `Violated` with
/// concrete counterexample diagnostics.
pub fn verify_rust_extraction_report<E: AnTTExecutor + Sync>(
    report: &RustExtractionReport,
    engine: &VerificationEngine<E>,
    profile_label: &str,
    target_filter: Option<&str>,
) -> Result<VerificationReceipt, VerifyError> {
    verify_rust_extraction_report_with_cache(report, engine, profile_label, target_filter, None)
}

/// Verify all compiler-extracted definitions in a `RustExtractionReport` through
/// `engine` with optional fail-closed content-addressed proof caching (#527 G-1).
///
/// Cached entries store pre-closure `TargetVerdict`s keyed by fresh MIR, contract,
/// profile, boundary-registry, and toolchain digests; workspace call-graph closure
/// (`B-2`) always runs freshly over the full cell after lookup/verification.
pub fn verify_rust_extraction_report_with_cache<E: AnTTExecutor + Sync>(
    report: &RustExtractionReport,
    engine: &VerificationEngine<E>,
    profile_label: &str,
    target_filter: Option<&str>,
    cache: Option<&RustMirProofCache>,
) -> Result<VerificationReceipt, VerifyError> {
    let verdicts = verify_definitions(report, engine, target_filter, cache, false, None)?;
    VerificationReceipt::build(
        format!("rust-source:{}", report.extraction.crate_name),
        profile_label,
        verdicts,
    )
}

/// Verify a fresh report for aggregation into a workspace receipt. The returned
/// verdicts are validated after local closure but unsealed. Callers must build
/// the final `VerificationReceipt` after any workspace closure before publication.
pub fn verify_rust_extraction_verdicts<E: AnTTExecutor + Sync>(
    report: &RustExtractionReport,
    engine: &VerificationEngine<E>,
    target_filter: Option<&str>,
    cache: Option<&RustMirProofCache>,
) -> Result<Vec<TargetVerdict>, VerifyError> {
    let verdicts = verify_definitions(report, engine, target_filter, cache, false, None)?;
    // Fresh verdicts and cache hits have checked receipts. Local closure
    // changes classification and boundaries, leaving those receipts intact.
    for verdict in &verdicts {
        validate_verdict_structure(verdict)?;
    }
    Ok(verdicts)
}

/// Verify an extracted external pure-Rust dependency crate requested via `--verify-dep`
/// (#503 C-2). Unlike primary workspace crates (which fail closed on missing inline
/// `#[contract(...)]` annotations), upstream dependency crates cannot carry inline
/// annotations; safe-Rust functions are discharged via real dual-kernel AnTT structural
/// MIR verification (`ensures(true)` if panic-free, `exits(unwind)` if safe unwind-only),
/// while `unsafe` dependency functions remain honestly `Unsupported`.
pub fn verify_dep_extraction_verdicts<E: AnTTExecutor + Sync>(
    report: &RustExtractionReport,
    engine: &VerificationEngine<E>,
    target_filter: Option<&str>,
    cache: Option<&RustMirProofCache>,
) -> Result<Vec<TargetVerdict>, VerifyError> {
    let verdicts = verify_definitions(report, engine, target_filter, cache, true, None)?;
    // Each dependency verdict has already passed full validation. Closure
    // leaves its receipt intact, so recheck the post-closure fields only.
    for verdict in &verdicts {
        validate_verdict_structure(verdict)?;
    }
    Ok(verdicts)
}

fn synthetic_dep_meta(unwind: bool) -> ContractMetadata {
    ContractMetadata {
        schema_version: 1,
        macro_version: "0.1.0".to_string(),
        requires: Vec::new(),
        ensures: if unwind {
            Vec::new()
        } else {
            vec!["true".to_string()]
        },
        modifies: Vec::new(),
        ordering: None,
        exits: if unwind {
            Some("unwind".to_string())
        } else {
            None
        },
        decreases: None,
        progress: None,
        unsafe_boundary: None,
        excluded_derives: Vec::new(),
    }
}

fn verify_one_dep_definition<E: AnTTExecutor>(
    def: &RustDefinition,
    report: &RustExtractionReport,
    batch: &MirBatch<'_, E>,
) -> Result<TargetVerdict, VerifyError> {
    if def.annotation.is_some() {
        return verify_one_definition(def, report, batch);
    }
    let raw = &report.extraction.functions[def.function_index];
    let source_file = raw.source.begin.file.clone();
    let has_unsafe = raw.is_unsafe
        || raw
            .mir_safety
            .get("has_unsafe_block")
            .and_then(serde_json::Value::as_bool)
            .unwrap_or(false);
    let u2_covariant_verified = has_unsafe
        && raw
            .mir_safety
            .get("covariant_lifetime_erasure")
            .and_then(|v| v.get("verified"))
            .and_then(serde_json::Value::as_bool)
            .unwrap_or(false);
    if (has_unsafe && !u2_covariant_verified) || !raw.mir_safety.is_object() {
        let progress = build_progress_record(ProofStatus::Unproved, Vec::new())?;
        let verdict = TargetVerdict {
            unwind_path: None,
            target_id: def.id.clone(),
            qualified_name: raw.qualified_name.clone(),
            source_file,
            domain: VerificationDomain::Exits,
            family: DomainFamily::Verification,
            annotation_status: AnnotationStatus::Ready,
            proof_status: ProofStatus::Unsupported,
            theorem_names: Vec::new(),
            active_boundaries: Vec::new(),
            progress,
            async_progress: None,
            conjunct_receipts: Vec::new(),
            antt_receipt: None,
            theorem_strength: None,
            unlowered_clause_count: 0,
            counterexamples: Vec::new(),
            diagnostic: Some(
                "--verify-dep: unsafe or non-MIR dependency function remains an unverified #340 boundary"
                    .to_string(),
            ),
        };
        validate_target_verdict(&verdict)?;
        return Ok(verdict);
    }

    // Attempt strict panic-free structural MIR verification first; if the safe-Rust
    // dependency body contains runtime panics/asserts, fall back to safe unwind-only
    // UB-freedom verification (`exits(unwind)`). Both emit real dual-kernel AnTT receipts.
    let panic_free_meta = synthetic_dep_meta(false);
    if let Some(verdict) =
        super::structural::try_verify_in_batch(raw, &def.id, &panic_free_meta, batch)?
    {
        if matches!(
            verdict.proof_status,
            ProofStatus::Proved | ProofStatus::Conditional
        ) {
            validate_target_verdict(&verdict)?;
            return Ok(verdict);
        }
    }
    let unwind_meta = synthetic_dep_meta(true);
    if let Some(mut verdict) =
        super::structural::try_verify_in_batch(raw, &def.id, &unwind_meta, batch)?
    {
        if matches!(
            verdict.proof_status,
            ProofStatus::Proved | ProofStatus::Conditional
        ) {
            super::poll_state::attach(raw, &mut verdict, batch.engine)?;
            validate_target_verdict(&verdict)?;
            return Ok(verdict);
        }
    }

    let progress = build_progress_record(ProofStatus::Unproved, Vec::new())?;
    let verdict = TargetVerdict {
        unwind_path: None,
        target_id: def.id.clone(),
        qualified_name: raw.qualified_name.clone(),
        source_file,
        domain: VerificationDomain::Exits,
        family: DomainFamily::Verification,
        annotation_status: AnnotationStatus::Ready,
        proof_status: ProofStatus::Unsupported,
        theorem_names: Vec::new(),
        active_boundaries: Vec::new(),
        progress,
        async_progress: None,
        conjunct_receipts: Vec::new(),
        antt_receipt: None,
        theorem_strength: None,
        unlowered_clause_count: 0,
        counterexamples: Vec::new(),
        diagnostic: Some(
            "--verify-dep: dependency function outside safe-Rust structural MIR subset".to_string(),
        ),
    };
    validate_target_verdict(&verdict)?;
    Ok(verdict)
}

fn matches_filter(def: &RustDefinition, raw: &RawRustFunction, filter: &str) -> bool {
    def.id.contains(filter) || raw.qualified_name.contains(filter)
}

/// A workspace selector can match the library without matching any of the
/// package's example or benchmark crates. Always use the complete extraction
/// for selection and retain every build in the receipt.
pub fn matches_build(
    report: &RustExtractionReport,
    filter: Option<&str>,
) -> Result<bool, VerifyError> {
    let Some(filter) = filter else {
        return Ok(true);
    };
    if filter.trim().is_empty() {
        return Err(VerifyError::RustMir("empty Rust target filter".into()));
    }
    if report.units.len() != report.extraction.functions.len() {
        return Err(VerifyError::RustMir("incomplete compiler inventory".into()));
    }
    let mut matched = false;
    for (i, def) in report.units.iter().enumerate() {
        if def.function_index != i {
            return Err(VerifyError::RustMir(
                "invalid compiler inventory order".into(),
            ));
        }
        matched |= matches_filter(def, &report.extraction.functions[i], filter);
    }
    Ok(matched)
}

fn verify_definitions<E: AnTTExecutor + Sync>(
    report: &RustExtractionReport,
    engine: &VerificationEngine<E>,
    target_filter: Option<&str>,
    cache: Option<&RustMirProofCache>,
    is_dep_crate: bool,
    nested: Option<&Mutex<nested::NestedProofs>>,
) -> Result<Vec<TargetVerdict>, VerifyError> {
    if report.units.len() != report.extraction.functions.len() {
        return Err(VerifyError::RustMir(format!(
            "extraction report unit count ({}) disagrees with compiler function count ({})",
            report.units.len(),
            report.extraction.functions.len()
        )));
    }

    let selected: Vec<&RustDefinition> = report
        .units
        .iter()
        .filter(|def| match target_filter {
            None => true,
            Some(filter) => {
                let raw = &report.extraction.functions[def.function_index];
                matches_filter(def, raw, filter)
            }
        })
        .collect();

    if selected.is_empty() {
        return Err(VerifyError::RustMir(match target_filter {
            Some(filter) => format!(
                "no extracted Rust definitions in crate `{}` matched target filter `{filter}`",
                report.extraction.crate_name
            ),
            None => format!(
                "Rust extraction report for crate `{}` contained zero definitions",
                report.extraction.crate_name
            ),
        }));
    }

    let annotated_count = if is_dep_crate {
        selected.len()
    } else {
        selected.iter().filter(|d| d.annotation.is_some()).count()
    };
    let max_workers = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(1)
        .min(32);
    let workers = if annotated_count <= 1 {
        1
    } else {
        max_workers.min(selected.len())
    };

    let inputs = if let Some(store) = cache.filter(|_| !is_dep_crate) {
        store.check_policy(engine)?;
        Some(CacheInputs::new(report))
    } else {
        None
    };
    let checked = engine.with_executor(super::cache::projects::Executor {
        backend: engine.executor(),
        store: cache.filter(|_| !is_dep_crate),
    });
    let mut batch = MirBatch::new(&checked);
    // A standalone verify has the same obligations as a library replay.
    // Only the latter publishes its nested certificates in the gate report.
    let scratch = Mutex::new(nested::NestedProofs::default());
    if !is_dep_crate {
        batch.nested = Some(nested.unwrap_or(&scratch));
    }
    let run_one = |def: &RustDefinition| -> Result<TargetVerdict, VerifyError> {
        if is_dep_crate {
            let verdict = verify_one_dep_definition(def, report, &batch)?;
            if let Some(store) = cache {
                store.record(&verdict, None, false);
            }
            Ok(verdict)
        } else {
            let mut verdict = verify_one_with_cache(def, report, &batch, cache.zip(inputs.as_ref()))?;
            if verdict.proof_status.is_discharged() {
                let raw = &report.extraction.functions[def.function_index];
                let unwind =
                    def.annotation.as_ref().and_then(|a| a.exits.as_deref()) == Some("unwind");
                let failures =
                    super::structural::explicit_mir_failures(&batch, raw, unwind, &mut verdict);
                if !failures.is_empty() {
                    return super::structural::violated_verdict(
                        &batch,
                        raw,
                        &def.id,
                        VerificationDomain::Exits,
                        &failures,
                    );
                }
                if let Some(meta) = def.annotation.as_ref() {
                    super::structural::apply_caller_precondition(raw, meta, &mut verdict);
                }
                // Scalar lowering can succeed even for ensures(true).
                // That theorem supplies exit safety only. Apply this rule
                // after cache lookup using the current parsed annotation.
                if verdict.domain == VerificationDomain::Scalar
                    && def.annotation.as_ref().is_some_and(|meta| {
                        meta.ensures.iter().all(|post| {
                            contracts_sidecar::parser::is_trivial_tautology(post)
                        })
                    })
                {
                    verdict.domain = VerificationDomain::Exits;
                }
            }
            super::progress::explain(
                &report.extraction.functions[def.function_index],
                def.annotation.as_ref(),
                &mut verdict,
            );
            Ok(verdict)
        }
    };

    let mut verdicts = if workers <= 1 {
        let mut out = Vec::with_capacity(selected.len());
        for def in &selected {
            out.push(run_one(def)?);
        }
        out
    } else {
        let next_idx = AtomicUsize::new(0);
        let slots: Vec<Mutex<Option<Result<TargetVerdict, VerifyError>>>> =
            (0..selected.len()).map(|_| Mutex::new(None)).collect();
        std::thread::scope(|s| {
            for _ in 0..workers {
                s.spawn(|| loop {
                    let idx = next_idx.fetch_add(1, Ordering::Relaxed);
                    if idx >= selected.len() {
                        break;
                    }
                    let res = run_one(selected[idx]);
                    *slots[idx].lock().unwrap() = Some(res);
                });
            }
        });
        // Consuming the slots through map/collect lets Vec reuse their allocation.
        // The ordered iterator still returns the first error after all workers join.
        slots
            .into_iter()
            .map(|slot| {
                slot.into_inner()
                    .unwrap()
                    .expect("every selected definition is processed exactly once")
            })
            .collect::<Result<Vec<_>, _>>()?
    };

    // A target filter limits verdicts, but the complete crate's callee
    // preconditions are still present in this compiler extraction.
    super::closure::verify_call_site_preconditions(&mut verdicts, &[report], engine)?;

    let dep_ids: std::collections::BTreeSet<String> = if is_dep_crate {
        report.units.iter().map(|unit| unit.id.clone()).collect()
    } else {
        std::collections::BTreeSet::new()
    };
    if target_filter.is_none() {
        super::closure::verify_iterator_error_progress(&mut verdicts, &[report]);
    }
    super::closure::apply_workspace_call_graph_closure(&mut verdicts, &[report], &dep_ids)?;

    if is_dep_crate {
        super::poll_state::compose(report, &mut verdicts, engine)?;
    }

    // WS-6: When `check_error_sources` is enabled, fail closed on defaulted local
    // `impl std::error::Error for T {}` items that omit `fn source` despite holding Error fields.
    if engine.check_error_sources() && !is_dep_crate && target_filter.is_none() {
        for item in &report.extraction.missing_error_sources {
            let type_path = item
                .get("type_path")
                .and_then(serde_json::Value::as_str)
                .unwrap_or("<unknown>");
            let source_file = item
                .get("source_file")
                .and_then(serde_json::Value::as_str)
                .unwrap_or("src/lib.rs");
            let fields: Vec<&str> = item
                .get("fields")
                .and_then(serde_json::Value::as_array)
                .map(|a| a.iter().filter_map(serde_json::Value::as_str).collect())
                .unwrap_or_default();
            let progress = build_progress_record(ProofStatus::Unproved, Vec::new())?;
            let verdict = TargetVerdict {
                unwind_path: None,
                target_id: format!("rustc-error-source::{type_path}"),
                qualified_name: format!("{type_path}::source"),
                source_file: source_file.to_string(),
                domain: VerificationDomain::Exits,
                family: DomainFamily::Verification,
                annotation_status: AnnotationStatus::Ready,
                proof_status: ProofStatus::Violated,
                theorem_names: Vec::new(),
                active_boundaries: Vec::new(),
                progress,
                async_progress: None,
                conjunct_receipts: Vec::new(),
                antt_receipt: None,
                theorem_strength: None,
                unlowered_clause_count: 0,
                counterexamples: Vec::new(),
                diagnostic: Some(format!(
                    "[missing-error-source: `{type_path}` implements std::error::Error without overriding `source()`, hiding Error field(s): {}]",
                    fields.join(", ")
                )),
            };
            validate_target_verdict(&verdict)?;
            if let Some(store) = cache {
                store.record(&verdict, None, false);
            }
            verdicts.push(verdict);
        }
    }

    // Check both fresh and cached MIR verdicts before sealing. A theorem
    // label by itself carries no evidence of execution.
    for v in &verdicts {
        if matches!(
            v.proof_status,
            ProofStatus::Proved | ProofStatus::Conditional
        ) {
            for theorem in &v.theorem_names {
                if !v
                    .antt_receipt
                    .iter()
                    .chain(&v.conjunct_receipts)
                    .any(|r| r.dual_kernel.shown_theorems.contains(theorem))
                {
                    return Err(VerifyError::IntegrityViolation(format!(
                        "missing kernel evidence for {theorem} in {}",
                        v.target_id
                    )));
                }
            }
        }
    }
    Ok(verdicts)
}

/// Only a live verification can construct this value. It cannot be imported
/// from a serialized report, even one with a valid content digest.
#[derive(Debug, Clone)]
pub struct LibraryReplay {
    observations: std::collections::BTreeMap<String, CompilerItem>,
    scalars: std::collections::BTreeMap<String, contracts_frontend_rust::SharedVerificationUnit>,
    transactions: std::collections::BTreeMap<String, super::functional::Rollback>,
    nested: nested::NestedProofs,
    receipt: VerificationReceipt,
    registry_sha256: String,
}

impl LibraryReplay {
    pub fn run(
        units: &[RustExtractionReport],
        engine: &VerificationEngine<contracts_antt::AnTTRunner>,
        profile: &str,
    ) -> Result<Self, VerifyError> {
        let mut verdicts = Vec::new();
        let mut scalars = std::collections::BTreeMap::new();
        let mut transactions = std::collections::BTreeMap::new();
        let mut observations = std::collections::BTreeMap::new();
        let nested = Mutex::new(nested::NestedProofs::default());
        for unit in units {
            let inputs = CacheInputs::new(unit);
            for item in &unit.extraction.compiler_items {
                if !item.observed() {
                    continue;
                }
                let id = contracts_frontend_rust::rust_definition_id(
                    &unit.extraction.crate_name,
                    &item.def_hash,
                    &item.qualified_name,
                )
                .map_err(|e| VerifyError::RustMir(e.to_string()))?;
                if observations.insert(id, item.clone()).is_some() {
                    return Err(VerifyError::RustMir(format!(
                        "duplicate compiler item {}",
                        item.def_hash
                    )));
                }
            }
            for def in &unit.units {
                let raw = unit.extraction.functions.get(def.function_index).ok_or_else(|| {
                    VerifyError::RustMir(format!("missing function {}", def.id))
                })?;
                if let Translation::Shared { unit: scalar } = &def.translation {
                    // A lowered projection or erased parameter does not describe
                    // the actual set of machine arguments at a call boundary.
                    if !raw.projections.is_empty() || raw.parameters.len() != scalar.parameters.len()
                        || !matches!(scalar.return_type,
                            contracts_frontend_rust::SharedType::Bool { .. }
                            | contracts_frontend_rust::SharedType::Integer {
                                bits: 8 | 16 | 32 | 64, signed: false, ..
                            })
                    {
                        continue;
                    }
                    // Keep the original, nonce-bound extraction for verification.
                    // A scratch build path can change the entire crate hash.
                    // Use the same definition and dependency digest as fresh
                    // cache lookups, including exact external providers.
                    let mut observed = scalar.as_ref().clone();
                    super::cache::normalize_scalar(&mut observed, def, unit, raw)?;
                    observed.lifetime_extensions.insert(
                        "rustc_function_sha256".into(),
                        serde_json::Value::String(inputs.digest(def.function_index)?),
                    );
                    if raw.parameters.len() == 2
                        && matches!(scalar.return_type, contracts_frontend_rust::SharedType::Bool { .. })
                    {
                        if let Some(program) = super::progress::termination::project(raw, None)
                            .and_then(|mut p| p.files.remove("src/Lib.antt"))
                        {
                            observed.lifetime_extensions.insert(
                                "rustc_returns_sha256".into(),
                                serde_json::Value::String(contracts_schema::sha256_bytes(program.as_bytes())),
                            );
                        }
                    }
                    if scalars.insert(def.id.clone(), observed.seal()?).is_some() {
                        return Err(VerifyError::RustMir(format!(
                            "duplicate scalar target {}",
                            def.id
                        )));
                    }
                } else if let Some(tx) = super::functional::Rollback::capture(raw, def)? {
                    if transactions.insert(def.id.clone(), tx).is_some() {
                        return Err(VerifyError::RustMir(format!(
                            "duplicate transaction {}",
                            def.id
                        )));
                    }
                }
            }
            let results = verify_definitions(unit, engine, None, None, false, Some(&nested))?;
            for result in &results {
                validate_verdict_structure(result)?;
            }
            verdicts.extend(results);
        }
        check_workspace_edges(units, &mut verdicts, &Default::default(), engine)?;
        let receipt = VerificationReceipt::build(
            format!("rust-source:library-inventory:{}units", units.len()),
            profile.to_owned(),
            verdicts,
        )?;
        Ok(Self {
            observations,
            scalars,
            transactions,
            nested: nested.into_inner().unwrap(),
            receipt,
            registry_sha256: engine.boundary_registry_sha256()?,
        })
    }

    pub fn observations(&self) -> &std::collections::BTreeMap<String, CompilerItem> {
        &self.observations
    }

    pub fn scalar_units(
        &self,
    ) -> &std::collections::BTreeMap<String, contracts_frontend_rust::SharedVerificationUnit> {
        &self.scalars
    }

    pub fn transaction(&self, target: &str) -> Option<&super::functional::Rollback> {
        self.transactions.get(target)
    }

    pub fn nested_bodies(&self) -> &std::collections::BTreeMap<String, NestedBody> {
        &self.nested.bodies
    }

    pub fn nested_certificates(
        &self,
    ) -> &std::collections::BTreeMap<String, contracts_antt::AnTTReceipt> {
        &self.nested.certificates
    }

    pub fn receipt(&self) -> &VerificationReceipt {
        &self.receipt
    }

    pub fn into_receipt(self) -> VerificationReceipt {
        self.receipt
    }

    pub fn registry_sha256(&self) -> &str {
        &self.registry_sha256
    }
}

pub fn check_workspace_edges<E: AnTTExecutor>(
    extractions: &[RustExtractionReport],
    verdicts: &mut [TargetVerdict],
    dependencies: &std::collections::BTreeSet<String>,
    engine: &VerificationEngine<E>,
) -> Result<Vec<super::poll_dispatch::Report>, VerifyError> {
    let refs: Vec<&_> = extractions.iter().collect();
    super::closure::verify_call_site_preconditions(verdicts, &refs, engine)?;
    super::closure::verify_iterator_error_progress(verdicts, &refs);
    super::closure::apply_workspace_call_graph_closure(verdicts, &refs, dependencies)?;
    super::poll_state::check_awaits(extractions, verdicts, dependencies, engine)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::rust_mir::{functional, structural};
    use contracts_antt::{
        audit_antt_source, AnTTCheckSummary, AnTTCoreSummary, AnTTError, AnTTProjectInput,
        AnTTReceipt, AnTTToolIdentity, DualKernelVerdict, ModuleCheckLine, OanttReceiptEntry,
        ANTT_RECEIPT_KIND, ANTT_RECEIPT_SCHEMA_VERSION,
    };
    use contracts_frontend_rust::{
        parse_driver_output, RawDriverExtraction, RawRustFunction, SourceLocation, SourceSpan,
    };
    use contracts_schema::sha256_bytes;
    use serde_json::{json, Value};
    use std::collections::BTreeMap;

    struct StubPassingExecutor;
    impl AnTTExecutor for StubPassingExecutor {
        fn execute(&self, project: &AnTTProjectInput) -> Result<AnTTReceipt, AnTTError> {
            let mut input_digests = BTreeMap::from([(
                "antt-project.json".into(),
                sha256_bytes(project.project_name.as_bytes()),
            )]);
            for (k, v) in &project.files {
                audit_antt_source(v).map_err(|diagnostics| AnTTError::ConstructiveAuditFailed {
                    summary: "audit failed".to_string(),
                    diagnostics,
                })?;
                input_digests.insert(k.clone(), sha256_bytes(v.as_bytes()));
            }
            let mut oantt_digests = BTreeMap::new();
            oantt_digests.insert(
                format!("{}.oantt", project.project_name),
                OanttReceiptEntry {
                    module: project.project_name.clone(),
                    format_version: 98,
                    sha256: sha256_bytes(b"ATB2MOCK"),
                    body_len: 8,
                    axioms_count: 0,
                    holes_count: 0,
                    refused_count: 0,
                },
            );
            let mut receipt = AnTTReceipt {
                schema_version: ANTT_RECEIPT_SCHEMA_VERSION,
                kind: ANTT_RECEIPT_KIND.to_string(),
                project_name: project.project_name.clone(),
                allow_axioms_used: false,
                allow_holes_used: false,
                native_extensions: project.native_extensions.clone(),
                input_digests,
                library_digests: BTreeMap::new(),
                oantt_digests,
                tools: AnTTToolIdentity {
                    antt_version: "antt 0.0.0 (stub)".to_string(),
                    antt_sha256: sha256_bytes(b"antt"),
                    antt_core_sha256: sha256_bytes(b"antt-core"),
                },
                elaboration: AnTTCheckSummary {
                    exit_code: 0,
                    modules_checked: 1,
                    declarations_admitted: 1,
                    declarations_rejected: 0,
                    declarations_with_holes: 0,
                    modules: vec![ModuleCheckLine {
                        path: "src/Lib.antt".to_string(),
                        admitted: 1,
                        rejected: 0,
                        with_holes: 0,
                    }],
                },
                dual_kernel: AnTTCoreSummary {
                    exit_code: 0,
                    saw_kernel_new: true,
                    saw_kernel_proved: true,
                    items_checked: 10,
                    shown_theorems: project.shown_theorems.clone(),
                    axioms_none_count: project.shown_theorems.len().max(1),
                    terminal_passed: true,
                },
                verdict: DualKernelVerdict::Passed,
                receipt_sha256: String::new(),
            };
            receipt.receipt_sha256 = receipt.compute_sha256()?;
            Ok(receipt)
        }
    }

    fn b64_encode(input: &[u8]) -> String {
        const TABLE: &[u8; 64] =
            b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
        let mut out = String::new();
        for chunk in input.chunks(3) {
            let b0 = chunk[0] as u32;
            let b1 = if chunk.len() > 1 { chunk[1] as u32 } else { 0 };
            let b2 = if chunk.len() > 2 { chunk[2] as u32 } else { 0 };
            let triple = (b0 << 16) | (b1 << 8) | b2;
            out.push(TABLE[((triple >> 18) & 0x3f) as usize] as char);
            out.push(TABLE[((triple >> 12) & 0x3f) as usize] as char);
            out.push(if chunk.len() > 1 {
                TABLE[((triple >> 6) & 0x3f) as usize] as char
            } else {
                '='
            });
            out.push(if chunk.len() > 2 {
                TABLE[(triple & 0x3f) as usize] as char
            } else {
                '='
            });
        }
        out
    }

    fn span_for_text(file: &str, line: u32, text: &str) -> SourceSpan {
        let len = text.len() as u32;
        let cols = text.chars().count() as u32;
        let start = line * 100;
        SourceSpan {
            begin: SourceLocation {
                file: file.to_string(),
                line,
                column: 1,
                offset: start,
            },
            end: SourceLocation {
                file: file.to_string(),
                line,
                column: 1 + cols,
                offset: start + len,
            },
        }
    }

    fn encode_doc(requires: &[&str], ensures: &[&str]) -> String {
        let payload = json!({
            "schema_version": 1,
            "macro_version": "0.1.0",
            "requires": requires,
            "ensures": ensures,
            "modifies": [],
        });
        format!(
            "cpp-contracts:v1:{}",
            b64_encode(payload.to_string().as_bytes())
        )
    }

    fn make_raw_fn(
        name: &str,
        def_hash: &str,
        line: u32,
        docs: Vec<String>,
        with_body: bool,
        status: &str,
        unsupported_reason: Option<&str>,
    ) -> RawRustFunction {
        let u32_ty = json!({"kind": "integer", "bits": 32, "signed": false, "source_type": "u32"});
        let src_text = format!("pub fn {name}(x: u32) -> u32 {{ x.wrapping_add(1) }}");
        let sp = span_for_text("src/lib.rs", line, &src_text);
        let sp_json = serde_json::to_value(&sp).unwrap();
        let body = if with_body {
            // Lexicographic field order numbering:
            // scope(m0) -> statements[0]=return(m1) -> value:binary(m2) -> left(m3) -> right(m4)
            json!({
                "op": "scope",
                "id": "m0",
                "source": sp_json,
                "type": u32_ty,
                "cleanup": {
                    "order": "reverse-completed-declarations",
                    "transition": "end-scalar-lifetime",
                },
                "statements": [{
                    "op": "return",
                    "id": "m1",
                    "source": sp_json,
                    "type": u32_ty,
                    "value": {
                        "op": "binary",
                        "id": "m2",
                        "source": sp_json,
                        "type": u32_ty,
                        "operator": "+",
                        "left": {
                            "op": "parameter",
                            "id": "m3",
                            "source": sp_json,
                            "type": u32_ty,
                            "parameter": "p0",
                            "requires": ["object-alive", "initialized"],
                        },
                        "right": {
                            "op": "literal",
                            "id": "m4",
                            "source": sp_json,
                            "type": u32_ty,
                            "value": 1,
                        },
                        "domain": {
                            "arithmetic": "machine",
                            "type": u32_ty,
                            "overflow": "modulo-2^bits",
                        },
                        "outcomes": ["normal"],
                        "requires": [],
                    }
                }]
            })
        } else {
            Value::Null
        };
        RawRustFunction {
            crate_name: "demo".to_string(),
            def_path: name.to_string(),
            qualified_name: format!("demo::{name}"),
            def_hash: def_hash.to_string(),
            source: sp.clone(),
            source_text: Some(src_text),
            contract_docs: docs,
            parameters: vec![contracts_frontend_rust::Parameter {
                id: "p0".to_string(),
                name: "x".to_string(),
                ty: u32_ty.clone(),
                source: sp,
            }],
            projections: Vec::new(),
            mutable_parameters: Vec::new(),
            atomic_event: Value::Null,
            cursor_split: Value::Null,
            cleanups: Vec::new(),
            induction: Value::Null,
            unrolled_backedges: 0,
            result_type: u32_ty,
            result_variants: Value::Null,
            synchronization: Value::Null,
            constructor: Value::Null,
            guarded_take: Value::Null,
            reader_paths: Value::Null,
            effects: Value::Null,
            preservation: Value::Null,
            exits: Value::Null,
            coroutines: Vec::new(),
            extraction_status: status.to_string(),
            unsupported_reason: unsupported_reason.map(str::to_string),
            body,
            dependencies: Vec::new(),
            is_unsafe: false,
            mir_safety: Value::Null,
            is_async: false,
            is_generic: false,
        }
    }

    fn mixed_report(nonce: &str) -> RustExtractionReport {
        let raw = RawDriverExtraction {
            schema_version: 1,
            kind: "rust-mir-extraction".to_string(),
            driver_version: "0.1.0".to_string(),
            mir_stage: "mir_drops_elaborated_and_const_checked".to_string(),
            nonce: nonce.to_string(),
            crate_name: "demo".to_string(),
            target_triple: "x86_64-unknown-linux-gnu".to_string(),
            opt_level: "No".to_string(),
            panic: "unwind".to_string(),
            cfg: vec![
                ("debug_assertions".into(), None),
                ("overflow_checks".into(), None),
                ("panic".into(), Some("unwind".into())),
                ("target_pointer_width".into(), Some("64".into())),
            ],
            overflow_checks: true,
            debug_assertions: true,
            features: Vec::new(),
            source_files: vec!["src/lib.rs".to_string()],
            pointer_width: 64,
            rustc_args: vec!["--crate-name".into(), "demo".into()],
            functions: vec![
                // 1. Valid annotated scalar function
                make_raw_fn(
                    "good_inc",
                    "1111-0001",
                    1,
                    vec![encode_doc(&["true"], &["result == x.wrapping_add(1)"])],
                    true,
                    "extracted",
                    None,
                ),
                // 2. Broken / mutated scalar contract -> must be refuted as Violated!
                make_raw_fn(
                    "bad_inc",
                    "1111-0002",
                    2,
                    vec![encode_doc(&["true"], &["result == x"])],
                    true,
                    "extracted",
                    None,
                ),
                // 3. Annotated function with unsupported MIR body -> Unsupported
                make_raw_fn(
                    "unsupported_fn",
                    "1111-0003",
                    3,
                    vec![encode_doc(&["true"], &["result == x"])],
                    false,
                    "unsupported",
                    Some("unsupported loop body"),
                ),
                // 4. Unannotated function -> Pending + Unproved
                make_raw_fn(
                    "unannotated_fn",
                    "1111-0004",
                    4,
                    Vec::new(),
                    true,
                    "extracted",
                    None,
                ),
            ],
            events: Value::Null,
            proc_macros: Vec::new(),
            mir_inventory: serde_json::Value::Null,
            resolved_providers: Vec::new(),
            codegen_outputs: Vec::new(),
            codegen_instances: None,
            definition_ids: None,
            instance_ids: None,
            specializations: None,
            compiler_items: Vec::new(),
            missing_error_sources: Vec::new(),
        };

        let raw_json = serde_json::to_string(&raw).unwrap();
        parse_driver_output(&raw_json, nonce, "dev").unwrap()
    }

    #[test]
    fn scalar_proof_cannot_override_independent_mir_failures() {
        let mut report = mixed_report("a1b2c3d4e5f60708");
        let engine = VerificationEngine::new(StubPassingExecutor);
        for (summary, reason) in [
            (
                json!({"invariant_exit_violations": ["unbounded field"]}),
                "unbounded field",
            ),
            (
                json!({"closures": [{"mir_safety": {"extern_boundaries": {
                    "may_panic_calls": ["runtime::start"]
                }}}]}),
                "runtime::start",
            ),
            (
                json!({"coroutine_bodies": [{"mir_safety": {"extern_boundaries": {
                    "enforced": true, "undeclared": ["codec::compress"]
                }}}]}),
                "undeclared external crate call(s): codec::compress",
            ),
        ] {
            report.extraction.functions[0].mir_safety = summary;
            let result =
                verify_rust_extraction_report(&report, &engine, "rust-dev", Some("good_inc"))
                    .unwrap();
            let verdict = &result.verdicts[0];
            assert_eq!(verdict.proof_status, ProofStatus::Violated);
            assert!(verdict.diagnostic.as_deref().unwrap().contains(reason));
            assert!(verdict.antt_receipt.is_none());
            assert!(verdict.theorem_names.is_empty());
        }
    }

    #[test]
    fn scalar_proof_keeps_external_assumptions() {
        let mut report = mixed_report("a1b2c3d4e5f60708");
        let engine = VerificationEngine::new(StubPassingExecutor);
        report.extraction.functions[0].mir_safety = json!({"extern_boundaries": {
            "enforced": true, "matched": [{"id": "ffi/codec", "safety": "valid output"}]
        }});
        let result =
            verify_rust_extraction_report(&report, &engine, "rust-dev", Some("good_inc")).unwrap();
        let verdict = &result.verdicts[0];
        assert_eq!(verdict.proof_status, ProofStatus::Conditional);
        assert_eq!(verdict.active_boundaries.len(), 1);
        assert_eq!(verdict.active_boundaries[0].boundary_id, "ffi/codec");
    }

    #[test]
    fn verifies_valid_refutes_broken_and_leaves_unannotated_unproved() {
        let report = mixed_report("a1b2c3d4e5f60708");
        let engine = VerificationEngine::new(StubPassingExecutor);

        // Single valid target passes with real non-fixture AnTT receipt.
        let good = verify_rust_extraction_report(&report, &engine, "rust-dev", Some("good_inc"))
            .unwrap();
        assert_eq!(good.overall_status, ProofStatus::Proved);
        assert_eq!(good.verdicts.len(), 1);
        assert!(good.verdicts[0].antt_receipt.is_some());
        assert!(!good.verdicts[0].progress.discharged_by_safety);

        // Full crate run reports every function honestly.
        let all = verify_rust_extraction_report(&report, &engine, "rust-dev", None).unwrap();
        assert_eq!(all.verdicts.len(), 4);
        let by_name: BTreeMap<&str, &TargetVerdict> = all
            .verdicts
            .iter()
            .map(|v| (v.qualified_name.as_str(), v))
            .collect();
        assert_eq!(by_name["demo::good_inc"].proof_status, ProofStatus::Proved);
        assert_eq!(by_name["demo::bad_inc"].proof_status, ProofStatus::Violated);
        assert!(by_name["demo::bad_inc"]
            .diagnostic
            .as_deref()
            .unwrap_or("")
            .contains("counterexample"));
        assert_eq!(
            by_name["demo::unsupported_fn"].proof_status,
            ProofStatus::Unsupported
        );
        assert_eq!(
            by_name["demo::unannotated_fn"].annotation_status,
            AnnotationStatus::Pending
        );
        assert_eq!(
            by_name["demo::unannotated_fn"].proof_status,
            ProofStatus::Unproved
        );
        assert_eq!(all.overall_status, ProofStatus::Violated);
    }

    #[test]
    fn parallel_mir_dispatch_shares_rules_but_matches_each_target_separately() {
        let mut registry = contracts_boundaries::parse_registry_toml(include_str!(
            "../../../contracts-boundaries/tests/fixtures/native-boundaries.toml"
        ))
        .unwrap();
        let report = mixed_report("a1b2c3d4e5f60708");
        let mut raw = report.extraction.functions[2].clone();
        // Both paths must attach boundaries even when verification fails
        // before invoking the executor.
        raw.mir_safety = json!({"has_unsafe_block": true, "functional_facts": {}});
        let mut by_name = registry.entries[0].clone();
        by_name.id = "ffi/name".into();
        by_name.target_patterns = vec![raw.qualified_name.clone()];
        registry.entries.push(by_name);
        let engine =
            VerificationEngine::new(StubPassingExecutor).with_boundaries(registry, ".".into());
        let batch = MirBatch::new(&engine);
        let strict = synthetic_dep_meta(false);
        let mut functional = strict.clone();
        functional.ensures = vec!["result.is_ok()".into()];
        assert!(batch.matcher.get().is_none());

        let (structural_verdict, functional_verdict) = std::thread::scope(|scope| {
            let structural = scope.spawn(|| {
                structural::try_verify_in_batch(&raw, "demo::tls::send", &strict, &batch)
                    .unwrap()
                    .unwrap()
            });
            let functional =
                functional::try_verify_in_batch(&raw, "unrelated", &functional, &batch)
                    .unwrap()
                    .unwrap();
            (structural.join().unwrap(), functional)
        });
        assert!(batch.matcher.get().is_some());
        assert_eq!(structural_verdict.proof_status, ProofStatus::Violated);
        assert_eq!(functional_verdict.proof_status, ProofStatus::Violated);
        assert_eq!(structural_verdict.active_boundaries.len(), 2);
        assert_eq!(
            structural_verdict.active_boundaries[0].boundary_id,
            "ffi/openssl-tls"
        );
        assert_eq!(
            structural_verdict.active_boundaries[1].boundary_id,
            "ffi/name"
        );
        assert_eq!(
            functional_verdict.active_boundaries,
            structural_verdict.active_boundaries[1..]
        );

        // Existing assumptions win duplicate IDs, then whole-file matches
        // append in registry order. A later miss must not inherit either.
        let mut existing = functional_verdict.active_boundaries;
        existing[0].reason = "explicit".into();
        raw.qualified_name = "other".into();
        raw.source.begin.file = "src/tls.cc".into();
        let merged = batch.active_boundaries(&raw, "other", existing.clone());
        assert_eq!(
            merged,
            [
                existing[0].clone(),
                structural_verdict.active_boundaries[0].clone()
            ]
        );
        raw.source.begin.file = "src/other.rs".into();
        assert!(batch.active_boundaries(&raw, "other", vec![]).is_empty());
    }

    #[test]
    fn aggregate_verdicts_reject_corrupt_receipts_before_and_after_closure() {
        struct CorruptExecutor;
        impl AnTTExecutor for CorruptExecutor {
            fn execute(&self, project: &AnTTProjectInput) -> Result<AnTTReceipt, AnTTError> {
                let mut receipt = StubPassingExecutor.execute(project)?;
                receipt.tools.antt_version.push_str("-tampered");
                Ok(receipt)
            }
        }
        let report = mixed_report("a1b2c3d4e5f60708");
        let engine = VerificationEngine::new(CorruptExecutor);
        for result in [
            verify_rust_extraction_verdicts(&report, &engine, None, None),
            verify_dep_extraction_verdicts(&report, &engine, None, None),
        ] {
            assert!(matches!(
                result,
                Err(VerifyError::AnTT(AnTTError::ReceiptIntegrity(_)))
            ));
        }

        let engine = VerificationEngine::new(StubPassingExecutor);
        let mut verdicts =
            verify_rust_extraction_verdicts(&report, &engine, Some("good_inc"), None).unwrap();
        verdicts[0]
            .antt_receipt
            .as_mut()
            .unwrap()
            .tools
            .antt_version
            .push_str("-tampered");
        assert!(matches!(
            VerificationReceipt::build("workspace", "dev", verdicts),
            Err(VerifyError::AnTT(AnTTError::ReceiptIntegrity(_)))
        ));
    }

    #[test]
    fn collection_returns_the_first_selected_error() {
        let mut report = mixed_report("a1b2c3d4e5f60708");
        let engine = VerificationEngine::new(StubPassingExecutor);
        let tmp = tempfile::tempdir().unwrap();
        let cache = RustMirProofCache::open(
            tmp.path(),
            sha256_bytes(b"driver+antt+antt-core"),
            &engine,
        )
        .unwrap();
        report.units[0].function_index = 11;
        report.units[1].function_index = 22;
        let err =
            verify_rust_extraction_verdicts(&report, &engine, None, Some(&cache)).unwrap_err();
        assert!(matches!(err, VerifyError::RustMir(msg) if msg.contains("function index 11")));
    }

    #[test]
    fn aggregate_verdicts_match_sealed_reports_and_only_cache_annotated_targets() {
        let report = mixed_report("a1b2c3d4e5f60708");
        let engine = VerificationEngine::new(StubPassingExecutor);
        let tmp = tempfile::tempdir().unwrap();
        let cache = RustMirProofCache::open(
            tmp.path(),
            sha256_bytes(b"driver+antt+antt-core"),
            &engine,
        )
        .unwrap();

        let pending = Some("unannotated_fn");
        let verdicts =
            verify_rust_extraction_verdicts(&report, &engine, pending, Some(&cache)).unwrap();
        assert_eq!(verdicts.len(), 1);
        assert_eq!(verdicts[0].annotation_status, AnnotationStatus::Pending);
        assert_eq!(verdicts[0].proof_status, ProofStatus::Unproved);
        assert!(verdicts[0].antt_receipt.is_none());
        assert_eq!(cache.stats(0).cache_misses, 1);
        assert_eq!(std::fs::read_dir(cache.store_dir()).unwrap().count(), 0);

        // The nonce changes the envelope, but all three annotated definitions
        // have unchanged proof inputs. The unannotated one still misses.
        let fresh = mixed_report("1234567890abcdef");
        assert_ne!(report.receipt_sha256, fresh.receipt_sha256);
        for (extraction, expected_hits) in [(&report, 0), (&report, 3), (&fresh, 3)] {
            let sealed = verify_rust_extraction_report(extraction, &engine, "dev", None).unwrap();
            cache.reset_stats();
            let verdicts =
                verify_rust_extraction_verdicts(extraction, &engine, None, Some(&cache)).unwrap();
            assert_eq!(verdicts, sealed.verdicts);
            let stats = cache.stats(0);
            assert_eq!(stats.total_targets, 4);
            assert_eq!(stats.cache_hits, expected_hits);
            assert_eq!(stats.cache_misses, 4 - expected_hits);
        }

        cache.reset_stats();
        let mut def = report
            .units
            .iter()
            .find(|d| d.annotation.is_none())
            .unwrap()
            .clone();
        def.function_index = report.extraction.functions.len();
        let err = verify_one_with_cache(&def, &report, &MirBatch::new(&engine), Some((&cache, &CacheInputs::new(&report))))
            .unwrap_err();
        assert!(matches!(err, VerifyError::RustMir(msg) if msg.contains("out-of-bounds")));
        assert_eq!(cache.stats(0).total_targets, 0);
    }

    #[test]
    fn batch_cache_keys_track_features_and_cfgs_per_report() {
        let mut report = mixed_report("a1b2c3d4e5f60708");
        let engine = VerificationEngine::new(StubPassingExecutor);
        let tmp = tempfile::tempdir().unwrap();
        let cache = RustMirProofCache::open(
            tmp.path(),
            sha256_bytes(b"driver+antt+antt-core"),
            &engine,
        )
        .unwrap();

        let check_batch = |report: &RustExtractionReport, hits| {
            cache.reset_stats();
            verify_rust_extraction_verdicts(report, &engine, None, Some(&cache)).unwrap();
            assert_eq!(cache.stats(0).cache_hits, hits);
            for def in report.units.iter().filter(|def| def.annotation.is_some()) {
                let key = cache.compute_key(def, report).unwrap();
                assert!(cache.lookup(&key).unwrap().is_some());
            }
        };

        check_batch(&report, 0);
        report
            .extraction
            .cfg
            .push(("feature".into(), Some("extra".into())));
        check_batch(&report, 0);
        report.extraction.features.push("extra".into());
        check_batch(&report, 0);
        check_batch(&report, 3);
        report.extraction.cfg.push(("custom".into(), None));
        check_batch(&report, 0);
        report
            .extraction
            .cfg
            .push(("custom".into(), Some("value".into())));
        check_batch(&report, 0);
    }

    #[test]
    fn cache_rejects_invalid_receipts_on_store_and_inside_resealed_records() {
        let report = mixed_report("a1b2c3d4e5f60708");
        let engine = VerificationEngine::new(StubPassingExecutor);
        let tmp = tempfile::tempdir().unwrap();
        let cache = RustMirProofCache::open(
            tmp.path(),
            sha256_bytes(b"driver+antt+antt-core"),
            &engine,
        )
        .unwrap();
        let key = cache.compute_key(&report.units[0], &report).unwrap();
        verify_rust_extraction_verdicts(&report, &engine, Some("good_inc"), Some(&cache)).unwrap();
        let mut verdict = cache.lookup(&key).unwrap().unwrap();
        verdict.antt_receipt.as_mut().unwrap().receipt_sha256 = sha256_bytes(b"corrupted");
        assert!(matches!(
            cache.store(&key, &verdict),
            Err(VerifyError::AnTT(_))
        ));
        assert!(cache.lookup(&key).unwrap().is_some());

        let hex = key.strip_prefix("rmc:v1:").unwrap();
        let path = cache
            .store_dir()
            .join(&hex[..2])
            .join(format!("{hex}.json"));
        let mut record = json!({"cache_key": key, "schema_version": 1, "verdict": verdict});
        let digest = contracts_schema::canonical_json_sha256(&record).unwrap();
        record["record_sha256"] = json!(digest);
        std::fs::write(path, serde_json::to_vec(&record).unwrap()).unwrap();
        assert!(matches!(
            cache.lookup(&key),
            Err(VerifyError::IntegrityViolation(msg)) if msg.contains("receipt_sha256 mismatch")
        ));
    }

    #[test]
    fn rust_mir_proof_cache_reuses_unchanged_and_fails_closed_on_tamper_or_change() {
        let nonce = "a1b2c3d4e5f60718293a4b5c6d7e8f90";
        let make_report = |profile: &str, opt_level: &str, overflow_checks: bool, ensures: &str| {
            let mut cfg = vec![
                ("panic".into(), Some("unwind".into())),
                ("target_pointer_width".into(), Some("64".into())),
            ];
            if overflow_checks {
                cfg.push(("debug_assertions".into(), None));
                cfg.push(("overflow_checks".into(), None));
            }
            cfg.sort();
            let raw = RawDriverExtraction {
                schema_version: 1,
                kind: "rust-mir-extraction".to_string(),
                driver_version: "0.1.0".to_string(),
                mir_stage: "mir_drops_elaborated_and_const_checked".to_string(),
                nonce: nonce.to_string(),
                crate_name: "demo".to_string(),
                target_triple: "x86_64-unknown-linux-gnu".to_string(),
                opt_level: opt_level.to_string(),
                panic: "unwind".to_string(),
                cfg,
                overflow_checks,
                debug_assertions: overflow_checks,
                features: Vec::new(),
                source_files: vec!["src/lib.rs".to_string()],
                pointer_width: 64,
                rustc_args: vec!["--crate-name".into(), "demo".into()],
                functions: vec![make_raw_fn(
                    "good_inc",
                    "1111-0001",
                    1,
                    vec![encode_doc(&["true"], &[ensures])],
                    true,
                    "extracted",
                    None,
                )],
                events: Value::Null,
                proc_macros: Vec::new(),
                mir_inventory: serde_json::Value::Null,
                resolved_providers: Vec::new(),
                codegen_outputs: Vec::new(),
                codegen_instances: None,
                definition_ids: None,
                instance_ids: None,
                specializations: None,
                compiler_items: Vec::new(),
                missing_error_sources: Vec::new(),
            };
            let raw_json = serde_json::to_string(&raw).unwrap();
            parse_driver_output(&raw_json, nonce, profile).unwrap()
        };

        let tmp = tempfile::tempdir().unwrap();
        let engine = VerificationEngine::new(StubPassingExecutor);
        let cache = RustMirProofCache::open(
            tmp.path(),
            sha256_bytes(b"driver+antt+antt-core"),
            &engine,
        )
        .unwrap();

        let rep_dev = make_report("dev", "No", true, "result == x.wrapping_add(1)");
        let r1 = verify_rust_extraction_report_with_cache(
            &rep_dev,
            &engine,
            "rust-dev",
            None,
            Some(&cache),
        )
        .unwrap();
        assert_eq!(r1.overall_status, ProofStatus::Proved);
        assert_eq!(cache.stats(10).cache_hits, 0);
        assert_eq!(cache.stats(10).cache_misses, 1);

        // Warm hit on identical MIR + profile + contract.
        cache.reset_stats();
        let r2 = verify_rust_extraction_report_with_cache(
            &rep_dev,
            &engine,
            "rust-dev",
            None,
            Some(&cache),
        )
        .unwrap();
        assert_eq!(r1.receipt_sha256, r2.receipt_sha256);
        assert_eq!(cache.stats(5).cache_hits, 1);
        assert_eq!(cache.stats(5).cache_misses, 0);

        // Profile change (`opt_level` / `overflow_checks`) invalidates key -> cache miss.
        cache.reset_stats();
        let rep_rel = make_report("release", "Aggressive", false, "result == x.wrapping_add(1)");
        let _ = verify_rust_extraction_report_with_cache(
            &rep_rel,
            &engine,
            "rust-release",
            None,
            Some(&cache),
        )
        .unwrap();
        assert_eq!(cache.stats(5).cache_hits, 0);
        assert_eq!(cache.stats(5).cache_misses, 1);

        // Contract change invalidates key -> cache miss + Violated.
        cache.reset_stats();
        let rep_bad = make_report("dev", "No", true, "result == x");
        let r_bad = verify_rust_extraction_report_with_cache(
            &rep_bad,
            &engine,
            "rust-dev",
            None,
            Some(&cache),
        )
        .unwrap();
        assert_eq!(r_bad.overall_status, ProofStatus::Violated);
        assert_eq!(cache.stats(5).cache_hits, 0);
        assert_eq!(cache.stats(5).cache_misses, 1);

        // Tampering with an on-disk cache entry must fail closed!
        let key = cache.compute_key(&rep_dev.units[0], &rep_dev).unwrap();
        let hex = key.strip_prefix("rmc:v1:").unwrap();
        let entry_file = cache
            .store_dir()
            .join(&hex[..2])
            .join(format!("{hex}.json"));
        let mut text = std::fs::read_to_string(&entry_file).unwrap();
        // A valid outer record digest cannot authorize a corrupt inner receipt
        // when aggregating unsealed verdicts from the cache.
        let mut entry: Value = serde_json::from_str(&text).unwrap();
        entry["verdict"]["antt_receipt"]["tools"]["antt_version"] = json!("tampered");
        entry.as_object_mut().unwrap().remove("record_sha256");
        entry["record_sha256"] = json!(contracts_schema::canonical_json_sha256(&entry).unwrap());
        std::fs::write(&entry_file, serde_json::to_vec(&entry).unwrap()).unwrap();
        assert!(matches!(
            verify_rust_extraction_verdicts(&rep_dev, &engine, None, Some(&cache)),
            Err(VerifyError::IntegrityViolation(msg)) if msg.contains("receipt_sha256 mismatch")
        ));
        text = text.replace("demo::good_inc", "demo::tampered_inc");
        std::fs::write(&entry_file, text).unwrap();
        let err = verify_rust_extraction_report_with_cache(
            &rep_dev,
            &engine,
            "rust-dev",
            None,
            Some(&cache),
        )
        .expect_err("tampered cache entry must fail closed");
        assert!(
            matches!(err, VerifyError::IntegrityViolation(_)),
            "expected IntegrityViolation, got {err:?}"
        );
    }

    #[test]
    fn verify_dep_discharges_safe_rust_and_keeps_unsafe_unsupported() {
        let mut safe_raw = make_raw_fn(
            "safe_fn",
            "1111-0001",
            1,
            Vec::new(),
            false,
            "unsupported",
            Some("unit"),
        );
        safe_raw.source = span_for_text("deps/dep_demo-0.1.0/src/lib.rs", 1, "fn safe_fn() {}");
        safe_raw.source_text = Some("fn safe_fn() {}".into());
        safe_raw.parameters.clear();
        safe_raw.body = Value::Null;
        safe_raw.crate_name = "dep_demo".into();
        safe_raw.qualified_name = "dep_demo::safe_fn".into();
        safe_raw.mir_safety = json!({
            "block_count": 1,
            "is_acyclic": true,
            "has_normal_return": true,
            "has_unsafe_block": false,
            "asserts": [],
            "non_exhaustive_unreachables": [],
            "callees": [],
            "callee_qualified_names": [],
            "verified_sysroot_callees": [],
            "normal_drops": [],
            "inline_asm_blocks": [],
            "other_terminators": [],
            "closures": []
        });
        let mut unsafe_raw = safe_raw.clone();
        unsafe_raw.def_path = "unsafe_fn".into();
        unsafe_raw.qualified_name = "dep_demo::unsafe_fn".into();
        unsafe_raw.def_hash = "1111-0002".into();
        unsafe_raw.is_unsafe = true;

        let nonce = "a1b2c3d4e5f60718293a4b5c6d7e8f91";
        let mut cfg = vec![
            ("panic".into(), Some("unwind".into())),
            ("target_pointer_width".into(), Some("64".into())),
            ("debug_assertions".into(), None),
            ("overflow_checks".into(), None),
        ];
        cfg.sort();
        let raw = RawDriverExtraction {
            schema_version: 1,
            kind: "rust-mir-extraction".into(),
            driver_version: "0.1.0".into(),
            mir_stage: "mir_drops_elaborated_and_const_checked".into(),
            nonce: nonce.into(),
            crate_name: "dep_demo".into(),
            target_triple: "x86_64-unknown-linux-gnu".into(),
            opt_level: "No".into(),
            panic: "unwind".into(),
            cfg,
            overflow_checks: true,
            debug_assertions: true,
            features: Vec::new(),
            source_files: vec!["deps/dep_demo-0.1.0/src/lib.rs".into()],
            pointer_width: 64,
            rustc_args: vec!["--crate-name".into(), "dep_demo".into()],
            functions: vec![safe_raw, unsafe_raw],
            events: Value::Null,
            proc_macros: Vec::new(),
            mir_inventory: serde_json::Value::Null,
            resolved_providers: Vec::new(),
            codegen_outputs: Vec::new(),
            codegen_instances: None,
            definition_ids: None,
            instance_ids: None,
            specializations: None,
            compiler_items: Vec::new(),
            missing_error_sources: Vec::new(),
        };
        let raw_json = serde_json::to_string(&raw).unwrap();
        let report = parse_driver_output(&raw_json, nonce, "dev").unwrap();

        let engine = VerificationEngine::new(StubPassingExecutor);
        // Primary crate mode stays fail-closed (both Pending/Unproved).
        let primary = verify_rust_extraction_verdicts(&report, &engine, None, None).unwrap();
        assert_eq!(primary[0].proof_status, ProofStatus::Unproved);
        assert_eq!(primary[1].proof_status, ProofStatus::Unproved);

        // --verify-dep mode discharges safe-Rust MIR and keeps unsafe Unsupported.
        let dep = verify_dep_extraction_verdicts(&report, &engine, None, None).unwrap();
        assert_eq!(dep[0].proof_status, ProofStatus::Proved);
        assert!(dep[0].antt_receipt.is_some());
        assert_eq!(dep[1].proof_status, ProofStatus::Unsupported);
    }

    #[test]
    fn defaulted_missing_error_sources_fail_closed_only_when_enabled() {
        let nonce = "ws6-err-source-nonce";
        let mut safe_raw = make_raw_fn(
            "ok_fn",
            "1111-0009",
            1,
            Vec::new(),
            false,
            "unsupported",
            Some("unit"),
        );
        safe_raw.source = span_for_text("src/errors.rs", 10, "pub fn ok_fn() {}");
        safe_raw.source_text = Some("pub fn ok_fn() {}".into());
        safe_raw.parameters.clear();
        safe_raw.body = Value::Null;
        safe_raw.crate_name = "err_demo".into();
        safe_raw.qualified_name = "err_demo::ok_fn".into();
        safe_raw.mir_safety = json!({
            "has_unsafe_block": false,
            "block_count": 1,
            "has_normal_return": true
        });
        let mut cfg = vec![
            ("panic".into(), Some("unwind".into())),
            ("target_pointer_width".into(), Some("64".into())),
            ("debug_assertions".into(), None),
            ("overflow_checks".into(), None),
        ];
        cfg.sort();
        let raw = RawDriverExtraction {
            schema_version: 1,
            kind: "rust-mir-extraction".into(),
            driver_version: "0.1.0".into(),
            mir_stage: "mir_drops_elaborated_and_const_checked".into(),
            nonce: nonce.into(),
            crate_name: "err_demo".into(),
            target_triple: "x86_64-unknown-linux-gnu".into(),
            opt_level: "No".into(),
            panic: "unwind".into(),
            cfg,
            overflow_checks: true,
            debug_assertions: true,
            features: Vec::new(),
            source_files: vec!["src/errors.rs".into()],
            pointer_width: 64,
            rustc_args: vec!["--crate-name".into(), "err_demo".into()],
            functions: vec![safe_raw],
            events: Value::Null,
            proc_macros: Vec::new(),
            mir_inventory: serde_json::Value::Null,
            resolved_providers: Vec::new(),
            codegen_outputs: Vec::new(),
            codegen_instances: None,
            definition_ids: None,
            instance_ids: None,
            specializations: None,
            compiler_items: Vec::new(),
            missing_error_sources: vec![json!({
                "type_path": "err_demo::WrapperError",
                "source_file": "src/errors.rs",
                "line": 25,
                "fields": ["WrapperError::Inner::0 (std::io::Error)"]
            })],
        };
        let report =
            parse_driver_output(&serde_json::to_string(&raw).unwrap(), nonce, "dev").unwrap();

        let default_engine = VerificationEngine::new(StubPassingExecutor);
        let default_verdicts =
            verify_rust_extraction_verdicts(&report, &default_engine, None, None).unwrap();
        assert_eq!(default_verdicts.len(), 1);

        let strict_engine =
            VerificationEngine::new(StubPassingExecutor).with_check_error_sources(true);
        let strict_verdicts =
            verify_rust_extraction_verdicts(&report, &strict_engine, None, None).unwrap();
        assert_eq!(strict_verdicts.len(), 2);
        assert_eq!(strict_verdicts[1].proof_status, ProofStatus::Violated);
        assert_eq!(
            strict_verdicts[1].target_id,
            "rustc-error-source::err_demo::WrapperError"
        );
    }

    #[test]
    fn scalar_termination_requires_complete_leaf_evidence() {
        let mut report = mixed_report("a1b2c3d4e5f60708");
        let raw = &mut report.extraction.functions[0];
        raw.mir_safety = json!({
            "block_count": 2, "has_normal_return": true, "has_unsafe_block": false,
            "is_acyclic": true, "normal_drops": [], "inline_asm_blocks": [],
            "callees": [], "call_sites": [], "delegated_def_hashes": [],
            "callee_qualified_names": [], "verified_sysroot_callees": [],
            "verified_uninhabited_unwraps": [], "other_terminators": [],
            "closures": [], "coroutine_bodies": []
        });
        assert!(primitive_leaf(raw));
        for key in [
            "callees",
            "call_sites",
            "delegated_def_hashes",
            "verified_sysroot_callees",
            "normal_drops",
            "closures",
            "other_terminators",
        ] {
            raw.mir_safety[key] = json!(["opaque"]);
            assert!(!primitive_leaf(raw));
            raw.mir_safety[key] = json!([]);
        }
        raw.mir_safety["is_acyclic"] = json!(false);
        assert!(!primitive_leaf(raw));
        raw.mir_safety["is_acyclic"] = json!(true);
        raw.is_async = true;
        assert!(!primitive_leaf(raw));
        raw.is_async = false;
        raw.mir_safety.as_object_mut().unwrap().remove("closures");
        assert!(!primitive_leaf(raw));
    }
}
