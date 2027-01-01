//! Generic source-linked structural MIR verifier backed by dual-kernel AnTT.
//!
//! Discharges compiler-extracted non-scalar MIR observations when a function
//! carries an explicit structural safety contract (`ensures(true)`, no functional
//! scalar postcondition that would require scalar/stateful discharge):
//! - `guarded_take`: mutex-guarded enum state-transition wakeup & determinism soundness
//! - `synchronization`: CFG lock-held-wake freedom (`wake`/`wake-ref` at lock depth 0)
//!   and absence of `mem::forget` while holding a lock guard
//! - `coroutines`: async `Future` frame safety (zero lock-guard types saved across
//!   suspension points, zero locks held across `yield` or `wake` in `poll_blocks`)
//! - `reader_paths`: byte-cursor acyclic path linearity (`<= 1` direct `advance`,
//!   valid return on every compiler-extracted path)
//!
//! Every passing verdict is backed by a fresh constructive `.antt` proof checked by
//! BOTH `antt` and `antt-core` (zero axioms, zero holes), with `#219` boundary
//! enforcement and `progress.discharged_by_safety == false`.

use contracts_antt::{AnTTError, AnTTProjectInput, DualKernelVerdict};
use contracts_frontend_rust::{ContractMetadata, RawRustFunction};
use contracts_schema::{AnnotationStatus, ProofStatus};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet, VecDeque};

use super::source::MirBatch;
use crate::classify::{build_progress_record, classify_with_boundaries};
use crate::engine::{AnTTExecutor, VerificationEngine};
use crate::error::VerifyError;
use crate::model::{TargetVerdict, VerificationDomain};

const LOCK_GUARD_TYPE_PATTERNS: &[&str] = &[
    "std::sync::MutexGuard",
    "std::sync::RwLockReadGuard",
    "std::sync::RwLockWriteGuard",
    "parking_lot::MutexGuard",
    "parking_lot::RwLockReadGuard",
    "parking_lot::RwLockWriteGuard",
    "lock_api::MutexGuard",
    "lock_api::RwLockReadGuard",
    "lock_api::RwLockWriteGuard",
];

fn is_structural_safety_contract(meta: &ContractMetadata) -> bool {
    meta.macro_version == "0.1.0"
        && meta.modifies.is_empty()
        && meta.ordering.is_none()
        && meta.exits.is_none()
        && meta.ensures.len() == 1
        && meta.ensures[0].trim() == "true"
}

fn is_unwind_exits_contract(meta: &ContractMetadata) -> bool {
    meta.macro_version == "0.1.0"
        && meta.requires.is_empty()
        && meta.modifies.is_empty()
        && meta.ordering.is_none()
        && meta.ensures.is_empty()
        && meta.exits.as_deref() == Some("unwind")
}

struct SyncAudit {
    blocks_checked: usize,
    wake_sites: Vec<(u64, u64)>, // (block_id, max_lock_depth)
    yield_sites: Vec<(u64, u64)>,
    forget_sites: Vec<(u64, u64)>,
    violations: Vec<String>,
}

fn audit_sync_cfg(blocks: &[Value]) -> SyncAudit {
    let mut by_id: BTreeMap<u64, &Value> = BTreeMap::new();
    for b in blocks {
        if let Some(id) = b.get("block").and_then(Value::as_u64) {
            by_id.insert(id, b);
        }
    }
    let mut audit = SyncAudit {
        blocks_checked: by_id.len(),
        wake_sites: Vec::new(),
        yield_sites: Vec::new(),
        forget_sites: Vec::new(),
        violations: Vec::new(),
    };
    if !by_id.contains_key(&0) {
        audit
            .violations
            .push("synchronization CFG is missing entry block 0".to_string());
        return audit;
    }

    let mut queue: VecDeque<(u64, u64)> = VecDeque::from([(0, 0)]);
    let mut seen: BTreeSet<(u64, u64)> = BTreeSet::from([(0, 0)]);
    let mut wake_max: BTreeMap<u64, u64> = BTreeMap::new();
    let mut yield_max: BTreeMap<u64, u64> = BTreeMap::new();
    let mut forget_max: BTreeMap<u64, u64> = BTreeMap::new();

    while let Some((bb, depth)) = queue.pop_front() {
        let Some(b) = by_id.get(&bb).copied() else {
            continue;
        };
        let ev = b.get("event").and_then(Value::as_str);
        let kind = b.get("kind").and_then(Value::as_str);
        let callee = b.get("callee").and_then(Value::as_str).unwrap_or("");
        let is_cleanup = b.get("cleanup").and_then(Value::as_bool).unwrap_or(false);

        if matches!(ev, Some("wake" | "wake-ref")) {
            let entry = wake_max.entry(bb).or_insert(0);
            *entry = (*entry).max(depth);
            if depth > 0 {
                audit.violations.push(format!(
                    "lock-held wake deadlock risk: `{}` at bb{bb} with lock depth {depth}",
                    ev.unwrap_or("wake")
                ));
            }
        }
        if kind == Some("yield") {
            let entry = yield_max.entry(bb).or_insert(0);
            *entry = (*entry).max(depth);
            if depth > 0 {
                audit.violations.push(format!(
                    "lock guard held across suspension yield at bb{bb} with lock depth {depth}"
                ));
            }
        }
        if callee.ends_with("::mem::forget") {
            let entry = forget_max.entry(bb).or_insert(0);
            *entry = (*entry).max(depth);
            if depth > 0 {
                audit.violations.push(format!(
                    "`mem::forget` invoked at bb{bb} while holding lock guard (depth {depth})"
                ));
            }
        }

        let normal = b.get("normal").and_then(Value::as_u64);
        if let Some(succs) = b.get("successors").and_then(Value::as_array) {
            // Recognize rustc's MIR drop-elaboration diamond for a moved-or-live MutexGuard:
            // a 2-arm `switch` `[skip_bb, drop_bb]` where `drop_bb` is a `drop`/`mutex-drop`
            // block whose normal continuation is `skip_bb`. When `depth > 0` the guard is live
            // and rustc's drop flag takes `drop_bb`; when `depth == 0` it takes `skip_bb`.
            let drop_diamond = if kind == Some("switch") && succs.len() == 2 {
                let s0 = succs[0].as_u64();
                let s1 = succs[1].as_u64();
                let is_mutex_drop_to = |cand: u64, target: u64| -> bool {
                    by_id.get(&cand).is_some_and(|db| {
                        db.get("kind").and_then(Value::as_str) == Some("drop")
                            && db.get("event").and_then(Value::as_str) == Some("mutex-drop")
                            && db.get("normal").and_then(Value::as_u64) == Some(target)
                    })
                };
                match (s0, s1) {
                    (Some(a), Some(b_id)) if is_mutex_drop_to(b_id, a) => Some((a, b_id)),
                    (Some(a), Some(b_id)) if is_mutex_drop_to(a, b_id) => Some((b_id, a)),
                    _ => None,
                }
            } else {
                None
            };

            if let Some((skip_bb, drop_bb)) = drop_diamond {
                let chosen = if depth > 0 { drop_bb } else { skip_bb };
                if seen.insert((chosen, depth)) {
                    queue.push_back((chosen, depth));
                }
                continue;
            }

            for s in succs {
                let Some(succ) = s.as_u64() else {
                    continue;
                };
                let succ_cleanup = by_id
                    .get(&succ)
                    .and_then(|sb| sb.get("cleanup"))
                    .and_then(Value::as_bool)
                    .unwrap_or(false);
                let is_unwind =
                    normal.is_some_and(|n| succ != n) || (succ_cleanup && !is_cleanup);
                let next_depth = match ev {
                    Some("mutex-lock") if !is_unwind => (depth + 1).min(8),
                    Some("mutex-drop") if depth > 0 => depth - 1,
                    _ => depth,
                };
                if seen.insert((succ, next_depth)) {
                    queue.push_back((succ, next_depth));
                }
            }
        }
    }

    audit.wake_sites = wake_max.into_iter().collect();
    audit.yield_sites = yield_max.into_iter().collect();
    audit.forget_sites = forget_max.into_iter().collect();
    audit
}

#[allow(clippy::too_many_arguments)]
fn discharge_constructive_boolean_proof<E: AnTTExecutor>(
    batch: &MirBatch<'_, E>,
    raw: &RawRustFunction,
    target_id: &str,
    domain: VerificationDomain,
    theorem_name: &str,
    obligation_expr: &str,
    helper_defs: &str,
    diagnostic_ok: String,
) -> Result<TargetVerdict, VerifyError> {
    let active_boundaries = batch.active_boundaries(raw, target_id, Vec::new());
    let lib_source = format!(
        "from Prim.Native.Nat use ℕ\n\
         from native.Bool use eqb, leb\n\
         from std.Bool use Bool, true, false, ◌&&◌\n\
         from std.Path use refl, ◌≡◌\n\n\
         {helper_defs}\
         pub {theorem_name} : ({obligation_expr}) ≡ true\n\
         {theorem_name} = refl\n"
    );

    let mut project = AnTTProjectInput::new("obligations");
    project.add_file("src/Lib.antt", lib_source);
    let full_theorem = format!("obligations.{theorem_name}");
    project.show_theorem(full_theorem.clone());

    let (raw_status, receipt_opt, diagnostic) = match batch.engine.executor().execute(&project) {
        Ok(receipt) if receipt.verdict == DualKernelVerdict::Passed => {
            receipt.verify_integrity()?;
            (ProofStatus::Proved, Some(receipt), Some(diagnostic_ok))
        }
        Ok(receipt) => (
            ProofStatus::Violated,
            Some(receipt),
            Some("structural MIR obligation failed dual-kernel check".to_string()),
        ),
        Err(err @ (AnTTError::ElaborationFailed { .. } | AnTTError::DualKernelFailed { .. })) => (
            ProofStatus::Violated,
            None,
            Some(format!("structural MIR obligation rejected by AnTT: {err}")),
        ),
        Err(err) => (
            ProofStatus::ToolError,
            None,
            Some(format!("AnTT verification failed closed: {err}")),
        ),
    };
    let proof_status = classify_with_boundaries(raw_status, &active_boundaries);
    let progress = build_progress_record(ProofStatus::Unproved, Vec::new())?;
    Ok(TargetVerdict {
        target_id: target_id.to_string(),
        qualified_name: raw.qualified_name.clone(),
        source_file: raw.source.begin.file.clone(),
        domain,
        family: domain.family(),
        annotation_status: AnnotationStatus::Ready,
        proof_status,
        theorem_names: if matches!(proof_status, ProofStatus::Proved | ProofStatus::Conditional) {
            vec![full_theorem]
        } else {
            Vec::new()
        },
        active_boundaries,
        progress,
        async_progress: None,
        conjunct_receipts: Vec::new(),
        antt_receipt: receipt_opt,
        theorem_strength: None,
        unlowered_clause_count: 0,
        counterexamples: Vec::new(),
        diagnostic,
    })
}

struct ExternalObligations {
    matched: Vec<(String, String)>,
    violations: Vec<String>,
    may_panic: Vec<String>,
}

fn external_obligations<E: AnTTExecutor>(
    batch: &MirBatch<'_, E>,
    raw: &RawRustFunction,
    allow_unwind_panics: bool,
) -> ExternalObligations {
    // Collect extern_boundaries from top-level AND nested closures/coroutine bodies.
    let mut extern_matched_boundaries: Vec<(String, String)> = Vec::new();
    let mut extern_violations: Vec<String> = Vec::new();
    let mut extern_may_panic_calls: Vec<String> = Vec::new();
    fn collect_extern_boundaries(
        summary: &Value,
        reg_entries: Option<&[contracts_boundaries::BoundaryEntry]>,
        matched_out: &mut Vec<(String, String)>,
        violations_out: &mut Vec<String>,
        may_panic_out: &mut Vec<String>,
    ) {
        if let Some(eb) = summary.get("extern_boundaries").and_then(Value::as_object) {
            let enforced = eb.get("enforced").and_then(Value::as_bool).unwrap_or(false);
            if let Some(matched) = eb.get("matched").and_then(Value::as_array) {
                for m in matched {
                    let id = m.get("id").and_then(Value::as_str).unwrap_or("");
                    let safety = m.get("safety").and_then(Value::as_str).unwrap_or("");
                    if !id.is_empty() {
                        if let Some(entries) = reg_entries {
                            if !entries.iter().any(|e| e.id == id) {
                                violations_out.push(format!(
                                    "C-2 extern_contract! boundary id `{id}` is not registered in boundaries.toml"
                                ));
                                continue;
                            }
                        }
                        if !matched_out.iter().any(|(existing, _)| existing == id) {
                            matched_out.push((id.to_string(), safety.to_string()));
                        }
                    }
                }
            }
            if enforced {
                if let Some(undeclared) = eb.get("undeclared").and_then(Value::as_array) {
                    if !undeclared.is_empty() {
                        let list: Vec<&str> = undeclared.iter().filter_map(Value::as_str).collect();
                        violations_out.push(format!(
                            "C-2 extern_contract! fail-closed: undeclared external crate call(s): {}",
                            list.join(", ")
                        ));
                    }
                }
            }
            for mp in external_panic_calls(summary) {
                if !may_panic_out.iter().any(|e| e == mp) {
                    may_panic_out.push(mp.to_string());
                }
            }
        }
    }
    let reg_entries = batch
        .engine
        .boundaries()
        .map(|(reg, _)| reg.entries.as_slice());
    visit_mir_summaries(&raw.mir_safety, &mut |body| {
        collect_extern_boundaries(
            body,
            reg_entries,
            &mut extern_matched_boundaries,
            &mut extern_violations,
            &mut extern_may_panic_calls,
        );
    });
    if !allow_unwind_panics && !extern_may_panic_calls.is_empty() {
        extern_violations.push(format!(
            "extern_contract! fail-closed: panic-free contract calls may_panic external API(s): {}",
            extern_may_panic_calls.join(", ")
        ));
    }
    ExternalObligations {
        matched: extern_matched_boundaries,
        violations: extern_violations,
        may_panic: extern_may_panic_calls,
    }
}

fn apply_external_boundaries(
    verdict: &mut TargetVerdict,
    extern_matched_boundaries: &[(String, String)],
) {
    if !extern_matched_boundaries.is_empty() {
        for (id, safety) in extern_matched_boundaries {
            if verdict
                .active_boundaries
                .iter()
                .any(|b| b.boundary_id == *id)
            {
                continue;
            }
            verdict
                .active_boundaries
                .push(crate::model::ActiveBoundary {
                    boundary_id: id.clone(),
                    category: "ffi".to_string(),
                    reason: "extern-contract-boundary".to_string(),
                    assumption_text: format!("C-2 extern_contract! boundary `{id}`: {safety}"),
                });
        }
        if verdict.proof_status == ProofStatus::Proved {
            verdict.proof_status = ProofStatus::Conditional;
        }
    }
}

/// These obligations apply even if a specialized proof or a cache hit
/// bypasses the structural verifier. Inspect only fresh driver evidence.
pub(super) fn explicit_mir_failures<E: AnTTExecutor>(
    batch: &MirBatch<'_, E>,
    raw: &RawRustFunction,
    allow_unwind: bool,
    verdict: &mut TargetVerdict,
) -> Vec<String> {
    let ExternalObligations {
        matched,
        violations: mut failures,
        ..
    } = external_obligations(batch, raw, allow_unwind);
    visit_mir_summaries(&raw.mir_safety, &mut |body| {
        if let Some(issues) = body["invariant_exit_violations"].as_array() {
            for issue in issues.iter().filter_map(Value::as_str) {
                failures.push(format!("struct invariant violated on exit: {issue}"));
            }
        }
    });
    if failures.is_empty() {
        apply_external_boundaries(verdict, &matched);
    }
    failures
}

pub(super) fn visit_mir_summaries(summary: &Value, visit: &mut impl FnMut(&Value)) {
    visit(summary);
    for key in ["closures", "coroutine_bodies"] {
        if let Some(children) = summary[key].as_array() {
            for child in children {
                if let Some(body) = child.get("mir_safety") {
                    visit_mir_summaries(body, visit);
                }
            }
        }
    }
}

pub(super) fn external_panic_calls(summary: &Value) -> impl Iterator<Item = &str> {
    summary["extern_boundaries"]["may_panic_calls"]
        .as_array()
        .into_iter()
        .flatten()
        .filter_map(Value::as_str)
        .filter(|callee| !callee.is_empty())
}

pub(super) fn violated_verdict<E: AnTTExecutor>(
    batch: &MirBatch<'_, E>,
    raw: &RawRustFunction,
    target_id: &str,
    domain: VerificationDomain,
    violations: &[String],
) -> Result<TargetVerdict, VerifyError> {
    let active_boundaries = batch.active_boundaries(raw, target_id, Vec::new());
    let progress = build_progress_record(ProofStatus::Unproved, Vec::new())?;
    Ok(TargetVerdict {
        target_id: target_id.to_string(),
        qualified_name: raw.qualified_name.clone(),
        source_file: raw.source.begin.file.clone(),
        domain,
        family: domain.family(),
        annotation_status: AnnotationStatus::Ready,
        proof_status: ProofStatus::Violated,
        theorem_names: Vec::new(),
        active_boundaries,
        progress,
        async_progress: None,
        conjunct_receipts: Vec::new(),
        antt_receipt: None,
        theorem_strength: None,
        unlowered_clause_count: 0,
        counterexamples: Vec::new(),
        diagnostic: Some(violations.join("; ")),
    })
}

fn verify_guarded_take<E: AnTTExecutor>(
    raw: &RawRustFunction,
    target_id: &str,
    batch: &MirBatch<'_, E>,
) -> Result<Option<TargetVerdict>, VerifyError> {
    let Some(paths) = raw.guarded_take.get("paths").and_then(Value::as_array) else {
        return Ok(None);
    };
    if paths.is_empty() {
        return Ok(Some(violated_verdict(
            batch,
            raw,
            target_id,
            VerificationDomain::Interference,
            &["guarded_take extracted zero reachable paths".to_string()],
        )?));
    }

    type GuardedTakeOutcome = (Option<String>, bool, bool, u64);
    let mut violations = Vec::new();
    let mut determinism: BTreeMap<(String, Option<bool>), GuardedTakeOutcome> = BTreeMap::new();
    let mut checks = Vec::new();

    for (idx, p) in paths.iter().enumerate() {
        let Some(input) = p.get("input").and_then(Value::as_str) else {
            violations.push(format!("guarded_take path {idx} missing input variant"));
            continue;
        };
        let write = p.get("write").and_then(Value::as_str).map(String::from);
        let restored = p.get("restored").and_then(Value::as_bool).unwrap_or(false);
        let result = p.get("result").and_then(Value::as_bool).unwrap_or(false);
        let wakes = p.get("wakes").and_then(Value::as_u64).unwrap_or(u64::MAX);
        let registered = p.get("registered").and_then(Value::as_bool);

        let expected_wakes = if registered == Some(true) { 1u64 } else { 0u64 };
        if wakes != expected_wakes {
            violations.push(format!(
                "guarded_take path {idx} (`{input}`, registered={registered:?}) woke {wakes} times, expected {expected_wakes}"
            ));
        }
        let key = (input.to_string(), registered);
        let outcome = (write, restored, result, wakes);
        if let Some(prev) = determinism.get(&key) {
            if prev != &outcome {
                violations.push(format!(
                    "guarded_take path {idx} (`{input}`, registered={registered:?}) conflicts with earlier path"
                ));
            }
        } else {
            determinism.insert(key, outcome);
        }
        checks.push(format!("(eqb {wakes} {expected_wakes})"));
    }

    // Also audit synchronization CFG if present (lock-held wake deadlock freedom).
    if let Some(sync_blocks) = raw.synchronization.as_array() {
        let sa = audit_sync_cfg(sync_blocks);
        violations.extend(sa.violations);
        for &(_, depth) in sa.wake_sites.iter().chain(&sa.forget_sites) {
            checks.push(format!("(eqb {depth} 0)"));
        }
    }

    if !violations.is_empty() {
        return Ok(Some(violated_verdict(
            batch,
            raw,
            target_id,
            VerificationDomain::Interference,
            &violations,
        )?));
    }

    let conj = checks
        .into_iter()
        .reduce(|acc, c| format!("({acc} && {c})"))
        .unwrap_or_else(|| "true".to_string());
    let verdict = discharge_constructive_boolean_proof(
        batch,
        raw,
        target_id,
        VerificationDomain::Interference,
        "guarded_take_safety_ok",
        &conj,
        "",
        format!(
            "verified {} compiler-extracted guarded-take MIR paths (wakeup exactness, determinism, lock-free wake)",
            paths.len()
        ),
    )?;
    Ok(Some(verdict))
}

fn verify_synchronization<E: AnTTExecutor>(
    raw: &RawRustFunction,
    target_id: &str,
    batch: &MirBatch<'_, E>,
) -> Result<Option<TargetVerdict>, VerifyError> {
    let Some(blocks) = raw.synchronization.as_array() else {
        return Ok(None);
    };
    let sa = audit_sync_cfg(blocks);
    if !sa.violations.is_empty() {
        return Ok(Some(violated_verdict(
            batch,
            raw,
            target_id,
            VerificationDomain::Interference,
            &sa.violations,
        )?));
    }
    let mut checks = vec![format!("(leb 1 {})", sa.blocks_checked)];
    for &(_, depth) in sa
        .wake_sites
        .iter()
        .chain(&sa.yield_sites)
        .chain(&sa.forget_sites)
    {
        checks.push(format!("(eqb {depth} 0)"));
    }
    let conj = checks
        .into_iter()
        .reduce(|acc, c| format!("({acc} && {c})"))
        .unwrap_or_else(|| "true".to_string());
    let verdict = discharge_constructive_boolean_proof(
        batch,
        raw,
        target_id,
        VerificationDomain::Interference,
        "sync_cfg_safety_ok",
        &conj,
        "",
        format!(
            "verified synchronization MIR CFG ({} blocks, {} wake sites at lock depth 0, 0 forgotten guards)",
            sa.blocks_checked,
            sa.wake_sites.len()
        ),
    )?;
    // A-2 (#497): if the synchronization CFG invokes `mem::forget`, require validated
    // replacement-cleanup evidence from `mir_safety.mem_forget_paths` and never
    // silently promote to unconditional `Proved`.
    let mut verdict = verdict;
    if !sa.forget_sites.is_empty() {
        match validate_mem_forget_paths(&raw.mir_safety, &raw.def_path) {
            Ok(cleanups) => {
                verdict.active_boundaries.push(crate::model::ActiveBoundary {
                    boundary_id: "mir-mem-forget-replacement-cleanup".to_string(),
                    category: "third_party".to_string(),
                    reason: "mem-forget-replacement-cleanup".to_string(),
                    assumption_text: format!(
                        "validated std::mem::forget path at lock depth 0 with non-dropping fields and post-dominating replacement cleanup ({}); skipped Drop branch relies on caller typestate",
                        cleanups.join(", ")
                    ),
                });
                if verdict.proof_status == ProofStatus::Proved {
                    verdict.proof_status = ProofStatus::Conditional;
                }
            }
            Err(reasons) => {
                return Ok(Some(violated_verdict(
                    batch,
                    raw,
                    target_id,
                    VerificationDomain::Interference,
                    &reasons,
                )?));
            }
        }
    }
    Ok(Some(verdict))
}

fn verify_coroutines<E: AnTTExecutor>(
    raw: &RawRustFunction,
    target_id: &str,
    batch: &MirBatch<'_, E>,
) -> Result<Option<TargetVerdict>, VerifyError> {
    if raw.coroutines.is_empty() {
        return Ok(None);
    }
    let mut violations = Vec::new();
    let mut checks = Vec::new();
    let mut total_poll_blocks = 0usize;
    let mut total_saved_fields = 0usize;

    for (c_idx, coro) in raw.coroutines.iter().enumerate() {
        let c_name = coro
            .get("def_path")
            .and_then(Value::as_str)
            .unwrap_or("<coroutine>");
        let Some(poll_blocks) = coro.get("poll_blocks").and_then(Value::as_array) else {
            violations.push(format!("coroutine `{c_name}` missing poll_blocks MIR CFG"));
            continue;
        };
        if poll_blocks.is_empty() {
            violations.push(format!("coroutine `{c_name}` has empty poll_blocks CFG"));
            continue;
        }
        total_poll_blocks += poll_blocks.len();
        checks.push(format!("(leb 1 {})", poll_blocks.len()));

        if let Some(saved) = coro.get("saved").and_then(Value::as_array) {
            total_saved_fields += saved.len();
            let mut bad_guards = 0u64;
            for sf in saved {
                let ty = sf.get("type").and_then(Value::as_str).unwrap_or("");
                if LOCK_GUARD_TYPE_PATTERNS.iter().any(|pat| ty.contains(pat)) {
                    bad_guards += 1;
                    violations.push(format!(
                        "coroutine #{c_idx} `{c_name}` saves non-Send lock guard `{ty}` across await"
                    ));
                }
            }
            checks.push(format!("(eqb {bad_guards} 0)"));
        }

        let sa = audit_sync_cfg(poll_blocks);
        violations.extend(sa.violations);
        for &(_, depth) in sa
            .wake_sites
            .iter()
            .chain(&sa.yield_sites)
            .chain(&sa.forget_sites)
        {
            checks.push(format!("(eqb {depth} 0)"));
        }
    }

    if !violations.is_empty() {
        return Ok(Some(violated_verdict(
            batch,
            raw,
            target_id,
            VerificationDomain::AsyncFrameLifetime,
            &violations,
        )?));
    }

    let conj = checks
        .into_iter()
        .reduce(|acc, c| format!("({acc} && {c})"))
        .unwrap_or_else(|| "true".to_string());
    let verdict = discharge_constructive_boolean_proof(
        batch,
        raw,
        target_id,
        VerificationDomain::AsyncFrameLifetime,
        "coroutine_frame_safety_ok",
        &conj,
        "",
        format!(
            "verified {} coroutine frame(s) ({} poll blocks, {} saved locals, 0 lock guards across await; progress remains unproved)",
            raw.coroutines.len(),
            total_poll_blocks,
            total_saved_fields
        ),
    )?;
    Ok(Some(verdict))
}

fn verify_reader_paths<E: AnTTExecutor>(
    raw: &RawRustFunction,
    target_id: &str,
    batch: &MirBatch<'_, E>,
) -> Result<Option<TargetVerdict>, VerifyError> {
    let Some(paths) = raw.reader_paths.as_array() else {
        return Ok(None);
    };
    if paths.is_empty() {
        return Ok(Some(violated_verdict(
            batch,
            raw,
            target_id,
            VerificationDomain::Memory,
            &["reader_paths extracted zero acyclic cursor paths".to_string()],
        )?));
    }
    let mut violations = Vec::new();
    let mut checks = vec![format!("(leb 1 {})", paths.len())];
    for (idx, p) in paths.iter().enumerate() {
        let Some(events) = p.get("events").and_then(Value::as_array) else {
            violations.push(format!("reader path {idx} missing events array"));
            continue;
        };
        if p.get("return").is_none_or(Value::is_null) {
            violations.push(format!("reader path {idx} missing return value"));
            continue;
        }
        let advances = events
            .iter()
            .filter(|e| e.get("advance").is_some())
            .count() as u64;
        if advances > 1 {
            violations.push(format!(
                "reader path {idx} performs {advances} direct cursor advances (max 1)"
            ));
        }
        checks.push(format!("(leb {advances} 1)"));
    }

    if !violations.is_empty() {
        return Ok(Some(violated_verdict(
            batch,
            raw,
            target_id,
            VerificationDomain::Memory,
            &violations,
        )?));
    }

    let conj = checks
        .into_iter()
        .reduce(|acc, c| format!("({acc} && {c})"))
        .unwrap_or_else(|| "true".to_string());
    let verdict = discharge_constructive_boolean_proof(
        batch,
        raw,
        target_id,
        VerificationDomain::Memory,
        "reader_paths_safety_ok",
        &conj,
        "",
        format!(
            "verified {} acyclic byte-cursor reader MIR path(s) (bounded advances, total returns)",
            paths.len()
        ),
    )?;
    Ok(Some(verdict))
}

fn is_panicking_callee(callee: &str) -> bool {
    callee.contains("::panicking::")
        || callee.contains("begin_panic")
        || callee.contains("panic_fmt")
        || callee.contains("::unwrap_failed")
        || callee.contains("::expect_failed")
        || callee.ends_with("::unwrap")
        || callee.ends_with("::unwrap_err")
        || callee.ends_with("::unwrap_unchecked")
        || callee.ends_with("::expect")
        || callee.ends_with("::expect_err")
        || callee.ends_with("::panic")
        || matches!(callee, "std::process::abort" | "core::intrinsics::abort")
        || callee.ends_with("::assert_failed")
        || callee.ends_with("::Index::index")
        || callee.ends_with("::IndexMut::index_mut")
        || callee.ends_with("::split_at")
        || callee.ends_with("::split_at_mut")
        || callee.ends_with("::mem::forget")
        || callee.ends_with("::unreachable_unchecked")
}

fn audit_effects_graph(
    eff: &Value,
    label: &str,
    violations: &mut Vec<String>,
    total_blocks: &mut usize,
    external_callees: &mut BTreeSet<String>,
) {
    let Some(blocks) = eff.get("blocks").and_then(Value::as_array) else {
        violations.push(format!("{label}: missing MIR effects blocks"));
        return;
    };
    if blocks.is_empty() {
        violations.push(format!("{label}: empty MIR effects CFG"));
        return;
    }
    *total_blocks += blocks.len();
    let mut has_return = false;
    for b in blocks {
        let bb = b.get("block").and_then(Value::as_u64).unwrap_or(0);
        let kind = b.get("kind").and_then(Value::as_str).unwrap_or("");
        match kind {
            "return" => has_return = true,
            "assert" => violations.push(format!(
                "{label}: runtime panic assert at bb{bb} violates panic-freedom"
            )),
            "unreachable" => violations.push(format!(
                "{label}: unreachable trap at bb{bb} requires reachability proof"
            )),
            "call" => {
                let callee = b.get("callee").and_then(Value::as_str).unwrap_or("");
                if is_panicking_callee(callee) {
                    violations.push(format!(
                        "{label}: panicking or unsafe-leak call `{callee}` at bb{bb}"
                    ));
                } else if !callee.is_empty() {
                    external_callees.insert(callee.to_string());
                }
            }
            _ => {}
        }
    }
    if !has_return {
        violations.push(format!("{label}: MIR CFG has no normal return block"));
    }
    if let Some(closures) = eff.get("closures").and_then(Value::as_array) {
        for (i, ch) in closures.iter().enumerate() {
            let cname = ch
                .get("def_path")
                .and_then(Value::as_str)
                .unwrap_or("<closure>");
            if let Some(ceff) = ch.get("effects").filter(|v| v.is_object()) {
                audit_effects_graph(
                    ceff,
                    &format!("{label}::closure#{i}({cname})"),
                    violations,
                    total_blocks,
                    external_callees,
                );
            } else {
                violations.push(format!(
                    "{label}: nested closure `{cname}` lacks extracted MIR effects"
                ));
            }
        }
    }
}

fn is_forbidden_even_under_unwind(callee: &str) -> bool {
    callee.ends_with("::unreachable_unchecked")
        || matches!(callee, "std::process::abort" | "core::intrinsics::abort")
}

/// A-2 (#497): Validate every `std::mem::forget` site in `mir_safety.mem_forget_paths`.
/// Returns `Ok(cleanup_names)` iff every `mem::forget` call satisfies:
/// - local ADT with zero lock-guard fields,
/// - all fields satisfy `!needs_drop`,
/// - replacement cleanup matching `T::drop` post-dominates `mem::forget`,
/// - zero asserts/panics/unwind edges between `mem::forget` and cleanup.
fn validate_mem_forget_paths(summary: &Value, label: &str) -> Result<Vec<String>, Vec<String>> {
    let Some(paths) = summary.get("mem_forget_paths").and_then(Value::as_array) else {
        return Err(vec![format!(
            "{label}: `mem::forget` lacks MIR replacement-cleanup path evidence"
        )]);
    };
    if paths.is_empty() {
        return Err(vec![format!(
            "{label}: `mem::forget` invoked with empty MIR path validation list"
        )]);
    }
    let mut errors = Vec::new();
    let mut cleanups = Vec::new();
    for entry in paths {
        let bb = entry.get("block").and_then(Value::as_u64).unwrap_or(0);
        let arg_ty = entry
            .get("arg_type")
            .and_then(Value::as_str)
            .unwrap_or("<unknown>");
        let valid = entry.get("valid").and_then(Value::as_bool).unwrap_or(false);
        if valid {
            let cleanup = entry
                .get("replacement_cleanup")
                .and_then(Value::as_str)
                .unwrap_or("<cleanup>");
            cleanups.push(format!("{arg_ty}@bb{bb} -> {cleanup}"));
        } else {
            let is_local_adt = entry
                .get("is_local_adt")
                .and_then(Value::as_bool)
                .unwrap_or(false);
            let contains_lock = entry
                .get("contains_lock_guard")
                .and_then(Value::as_bool)
                .unwrap_or(true);
            let fields_no_drop = entry
                .get("all_fields_no_drop")
                .and_then(Value::as_bool)
                .unwrap_or(false);
            let post_dom = entry
                .get("cleanup_post_dominates")
                .and_then(Value::as_bool)
                .unwrap_or(false);
            let zero_panics = entry
                .get("zero_panics_before_cleanup")
                .and_then(Value::as_bool)
                .unwrap_or(false);
            errors.push(format!(
                "{label}: unsafe `mem::forget` of `{arg_ty}` at bb{bb} rejected (local_adt={is_local_adt}, lock_guard={contains_lock}, fields_no_drop={fields_no_drop}, post_dom_cleanup={post_dom}, zero_panics_before_cleanup={zero_panics})"
            ));
        }
    }
    if !errors.is_empty() {
        return Err(errors);
    }
    Ok(cleanups)
}

#[derive(Default)]
struct MirSafetyAudit {
    violations: Vec<String>,
    panic_sites: Vec<String>,
    total_blocks: usize,
    external_callees: BTreeSet<String>,
    normal_drops: BTreeSet<String>,
    validated_mem_forgets: Vec<String>,
}

fn audit_mir_safety_summary(
    summary: &Value,
    label: &str,
    allow_unwind_panics: bool,
    allow_top_level_unsafe: bool,
    audit: &mut MirSafetyAudit,
) {
    if !allow_top_level_unsafe
        && summary
            .get("has_unsafe_block")
            .and_then(Value::as_bool)
            .unwrap_or(false)
    {
        audit
            .violations
            .push(format!("{label}: contains a user-written unsafe block"));
    }
    let blocks = summary
        .get("block_count")
        .and_then(Value::as_u64)
        .unwrap_or(0) as usize;
    if blocks == 0 {
        audit.violations.push(format!("{label}: empty MIR CFG"));
    }
    audit.total_blocks += blocks;
    let has_uninhabited_param = summary
        .get("has_uninhabited_param")
        .and_then(Value::as_bool)
        .unwrap_or(false);
    if has_uninhabited_param {
        // A function accepting an uninhabited parameter (e.g. an empty enum `enum E {}`
        // or `&E`) is vacuously total: no valid call can ever enter its body.
        return;
    }
    if !summary
        .get("has_normal_return")
        .and_then(Value::as_bool)
        .unwrap_or(false)
    {
        if allow_unwind_panics {
            audit
                .panic_sites
                .push(format!("{label}: unconditionally diverging unwind path"));
        } else {
            audit
                .violations
                .push(format!("{label}: MIR CFG has no reachable normal return"));
        }
    }
    if let Some(inv_errs) = summary
        .get("invariant_exit_violations")
        .and_then(Value::as_array)
    {
        for e in inv_errs.iter().filter_map(Value::as_str) {
            audit.violations.push(format!(
                "{label}: struct invariant violated on exit: {e}"
            ));
        }
    }
    if let Some(ip) = summary
        .get("iterator_progress")
        .and_then(Value::as_object)
    {
        if ip
            .get("stalls_on_err")
            .and_then(Value::as_bool)
            .unwrap_or(false)
        {
            audit.violations.push(format!(
                "{label}: non-advancing Iterator::next: Some(Err(_)) path leaves receiver unchanged, causing infinite error loops"
            ));
        }
    }
    if let Some(pma) = summary
        .get("proc_macro_audit")
        .and_then(Value::as_object)
    {
        if let Some(unhygienic) = pma
            .get("unhygienic_macro_calls")
            .and_then(Value::as_array)
        {
            for u in unhygienic.iter().filter_map(Value::as_str) {
                audit.violations.push(format!(
                    "{label}: proc-macro hygiene violation: {u}"
                ));
            }
        }
        if let Some(hazards) = pma.get("raw_ident_hazards").and_then(Value::as_array) {
            for h in hazards.iter().filter_map(Value::as_str) {
                if allow_unwind_panics {
                    audit
                        .panic_sites
                        .push(format!("{label}: proc-macro raw_ident hazard: {h}"));
                } else {
                    audit.violations.push(format!(
                        "{label}: proc-macro raw-identifier panic hazard: {h}"
                    ));
                }
            }
        }
    }
    if let Some(asserts) = summary.get("asserts").and_then(Value::as_array) {
        for a in asserts {
            let bb = a.get("block").and_then(Value::as_u64).unwrap_or(0);
            let kind = a.get("kind").and_then(Value::as_str).unwrap_or("Assert");
            if allow_unwind_panics {
                audit
                    .panic_sites
                    .push(format!("{label}: assert({kind})@bb{bb}"));
            } else {
                audit.violations.push(format!(
                    "{label}: runtime panic assert ({kind}) at bb{bb} violates panic-freedom"
                ));
            }
        }
    }
    if let Some(unreach) = summary
        .get("non_exhaustive_unreachables")
        .and_then(Value::as_array)
    {
        for u in unreach {
            let bb = u.as_u64().unwrap_or(0);
            audit.violations.push(format!(
                "{label}: non-exhaustive unreachable trap at bb{bb} requires reachability proof"
            ));
        }
    }
    if let Some(asms) = summary.get("inline_asm_blocks").and_then(Value::as_array) {
        for a in asms {
            let bb = a.as_u64().unwrap_or(0);
            audit.violations.push(format!(
                "{label}: inline assembly at bb{bb} is outside safe exits"
            ));
        }
    }
    if let Some(other) = summary.get("other_terminators").and_then(Value::as_array) {
        for o in other {
            let bb = o.as_u64().unwrap_or(0);
            audit.violations.push(format!(
                "{label}: unmodelled control-flow terminator at bb{bb}"
            ));
        }
    }
    let verified_sysroot: BTreeSet<&str> = summary
        .get("verified_sysroot_callees")
        .and_then(Value::as_array)
        .map(|arr| arr.iter().filter_map(Value::as_str).collect())
        .unwrap_or_default();
    if let Some(kp) = summary
        .get("known_panicking_sysroot_callees")
        .and_then(Value::as_array)
    {
        for c in kp.iter().filter_map(Value::as_str) {
            if c.is_empty() || verified_sysroot.contains(c) {
                continue;
            }
            if allow_unwind_panics {
                audit.panic_sites.push(format!("{label}: sysroot_may_panic(`{c}`)"));
            } else {
                audit.violations.push(format!(
                    "{label}: known panicking sysroot callee `{c}` violates panic-freedom"
                ));
            }
        }
    }
    let mut saw_mem_forget = false;
    if let Some(callees) = summary.get("callees").and_then(Value::as_array) {
        for c in callees.iter().filter_map(Value::as_str) {
            if verified_sysroot.contains(c) {
                continue;
            }
            if c.ends_with("::mem::forget") {
                saw_mem_forget = true;
            } else if is_forbidden_even_under_unwind(c) {
                audit.violations.push(format!(
                    "{label}: unsafe-leak or abort call `{c}` violates safe exits"
                ));
            } else if is_panicking_callee(c) {
                if allow_unwind_panics {
                    audit.panic_sites.push(format!("{label}: call(`{c}`)"));
                } else {
                    audit.violations.push(format!(
                        "{label}: panicking or unsafe-leak call `{c}` violates panic-freedom"
                    ));
                }
            } else if !c.is_empty() {
                audit.external_callees.insert(c.to_string());
            }
        }
    }
    if saw_mem_forget {
        match validate_mem_forget_paths(summary, label) {
            Ok(cleanups) => audit.validated_mem_forgets.extend(cleanups),
            Err(errs) => audit.violations.extend(errs),
        }
    }
    if let Some(drops) = summary.get("normal_drops").and_then(Value::as_array) {
        for d in drops.iter().filter_map(Value::as_str) {
            if !d.is_empty() {
                audit.normal_drops.insert(d.to_string());
            }
        }
    }
    if let Some(closures) = summary.get("closures").and_then(Value::as_array) {
        for (i, ch) in closures.iter().enumerate() {
            let cname = ch
                .get("def_path")
                .and_then(Value::as_str)
                .unwrap_or("<closure>");
            if ch.get("missing").and_then(Value::as_bool).unwrap_or(false) {
                audit.violations.push(format!(
                    "{label}: nested closure `{cname}` MIR was unavailable"
                ));
            } else if let Some(csum) = ch.get("mir_safety").filter(|v| v.is_object()) {
                audit_mir_safety_summary(
                    csum,
                    &format!("{label}::closure#{i}({cname})"),
                    allow_unwind_panics,
                    false,
                    audit,
                );
            } else {
                audit.violations.push(format!(
                    "{label}: nested closure `{cname}` lacks extracted MIR safety summary"
                ));
            }
        }
    }
    if let Some(coros) = summary.get("coroutine_bodies").and_then(Value::as_array) {
        for (i, ch) in coros.iter().enumerate() {
            let cname = ch
                .get("def_path")
                .and_then(Value::as_str)
                .unwrap_or("<coroutine>");
            if ch.get("missing").and_then(Value::as_bool).unwrap_or(false) {
                audit.violations.push(format!(
                    "{label}: nested coroutine `{cname}` MIR was unavailable"
                ));
            } else if let Some(csum) = ch.get("mir_safety").filter(|v| v.is_object()) {
                audit_mir_safety_summary(
                    csum,
                    &format!("{label}::coroutine#{i}({cname})"),
                    allow_unwind_panics,
                    false,
                    audit,
                );
            } else {
                audit.violations.push(format!(
                    "{label}: nested coroutine `{cname}` lacks extracted MIR safety summary"
                ));
            }
        }
    }
}

/// U2 + U4: Constructive AnTT proof discharging a compiler-verified covariant
/// lifetime-erasure `unsafe` block against the packaged `verification/LifetimeTokens` library.
#[allow(clippy::too_many_arguments)]
fn discharge_u2_covariant_lifetime_proof<E: AnTTExecutor>(
    batch: &MirBatch<'_, E>,
    raw: &RawRustFunction,
    target_id: &str,
    hrtb_mut_reborrow: bool,
    total_blocks: usize,
    diagnostic_ok: String,
) -> Result<TargetVerdict, VerifyError> {
    let active_boundaries = batch.active_boundaries(raw, target_id, Vec::new());
    let theorem_name = if hrtb_mut_reborrow {
        "u2_hrtb_mut_reborrow_ok"
    } else {
        "u2_covariant_erasure_ok"
    };
    let lib_source = if hrtb_mut_reborrow {
        format!(
            "pub mod LifetimeTokens\n\
             from Prim.Native.Nat use ℕ\n\
             from native.Bool use leb\n\
             from std.Bool use Bool, true, ◌&&◌\n\
             from std.Path use refl, ◌≡◌\n\
             from obligations.LifetimeTokens use covariant, admits_hrtb_mut_reborrow\n\n\
             pub {theorem_name} : ((leb 1 {total_blocks}) && admits_hrtb_mut_reborrow covariant 1 0 true true true true true) ≡ true\n\
             {theorem_name} = refl\n"
        )
    } else {
        format!(
            "pub mod LifetimeTokens\n\
             from Prim.Native.Nat use ℕ\n\
             from native.Bool use leb\n\
             from std.Bool use Bool, true, ◌&&◌\n\
             from std.Path use refl, ◌≡◌\n\
             from obligations.LifetimeTokens use covariant, admits_covariant_erasure\n\n\
             pub {theorem_name} : ((leb 1 {total_blocks}) && admits_covariant_erasure covariant 1 0 true true true true) ≡ true\n\
             {theorem_name} = refl\n"
        )
    };

    let mut project = AnTTProjectInput::new("obligations");
    project
        .add_packaged_library_as("verification/LifetimeTokens", "src/LifetimeTokens.antt")
        .map_err(VerifyError::AnTT)?;
    project.add_file("src/Lib.antt", lib_source);
    let full_theorem = format!("obligations.{theorem_name}");
    project.show_theorem(full_theorem.clone());

    let (raw_status, receipt_opt, diagnostic) = match batch.engine.executor().execute(&project) {
        Ok(receipt) if receipt.verdict == DualKernelVerdict::Passed => {
            receipt.verify_integrity()?;
            (ProofStatus::Proved, Some(receipt), Some(diagnostic_ok))
        }
        Ok(receipt) => (
            ProofStatus::Violated,
            Some(receipt),
            Some("U2/U4 LifetimeTokens proof failed dual-kernel check".to_string()),
        ),
        Err(err @ (AnTTError::ElaborationFailed { .. } | AnTTError::DualKernelFailed { .. })) => (
            ProofStatus::Violated,
            None,
            Some(format!("U2/U4 LifetimeTokens proof rejected by AnTT: {err}")),
        ),
        Err(err) => (
            ProofStatus::ToolError,
            None,
            Some(format!("AnTT verification failed closed: {err}")),
        ),
    };
    let proof_status = classify_with_boundaries(raw_status, &active_boundaries);
    let progress = build_progress_record(ProofStatus::Unproved, Vec::new())?;
    Ok(TargetVerdict {
        target_id: target_id.to_string(),
        qualified_name: raw.qualified_name.clone(),
        source_file: raw.source.begin.file.clone(),
        domain: VerificationDomain::Memory,
        family: VerificationDomain::Memory.family(),
        annotation_status: AnnotationStatus::Ready,
        proof_status,
        theorem_names: if matches!(proof_status, ProofStatus::Proved | ProofStatus::Conditional) {
            vec![full_theorem]
        } else {
            Vec::new()
        },
        active_boundaries,
        progress,
        async_progress: None,
        conjunct_receipts: Vec::new(),
        antt_receipt: receipt_opt,
        theorem_strength: None,
        unlowered_clause_count: 0,
        counterexamples: Vec::new(),
        diagnostic,
    })
}

pub(super) fn verify_effects_exits<E: AnTTExecutor>(
    raw: &RawRustFunction,
    target_id: &str,
    meta: &ContractMetadata,
    allow_unwind_panics: bool,
    batch: &MirBatch<'_, E>,
) -> Result<Option<TargetVerdict>, VerifyError> {
    let use_mir_safety = raw.mir_safety.is_object();
    if !use_mir_safety && (allow_unwind_panics || !raw.effects.is_object()) {
        return Ok(None);
    }
    let mir_has_unsafe = raw
        .mir_safety
        .get("has_unsafe_block")
        .and_then(Value::as_bool)
        .unwrap_or(false);
    let has_any_unsafe = raw.is_unsafe
        || mir_has_unsafe
        || (!use_mir_safety
            && raw
                .unsupported_reason
                .as_deref()
                .is_some_and(|r| r.contains("unsafe")));

    // Layered unsafe handling (#496):
    // - U2 + U4: automatic compiler-checked covariant lifetime erasure -> constructive LifetimeTokens proof
    // - U3: audited, MIR-hash-pinned `unsafe_boundary(id, safety)` bound to `boundaries.toml` -> Conditional cap
    // - Otherwise: fail closed as `Violated`.
    let u2_info = raw
        .mir_safety
        .get("covariant_lifetime_erasure")
        .filter(|v| v.is_object());
    let u2_verified = has_any_unsafe
        && u2_info
            .and_then(|v| v.get("verified"))
            .and_then(Value::as_bool)
            .unwrap_or(false);
    let u2_caller_outlives = u2_verified
        && (raw.is_unsafe
            || u2_info
                .and_then(|v| v.get("caller_requires_outlives"))
                .and_then(Value::as_bool)
                .unwrap_or(false));
    let u3_spec = meta.unsafe_boundary.as_ref();

    if has_any_unsafe && !u2_verified && u3_spec.is_none() {
        let mut reason = "function is unsafe or contains a user-written unsafe block".to_string();
        if let Some(r) = u2_info.and_then(|v| v.get("reason")).and_then(Value::as_str) {
            reason.push_str(&format!(" (U2 covariant lifetime-erasure check rejected: {r})"));
        }
        return Ok(Some(violated_verdict(
            batch,
            raw,
            target_id,
            VerificationDomain::Exits,
            &[reason],
        )?));
    }

    let ExternalObligations {
        matched: extern_matched_boundaries,
        violations: extern_violations,
        may_panic: extern_may_panic_calls,
    } = external_obligations(batch, raw, allow_unwind_panics);
    if !extern_violations.is_empty() {
        return Ok(Some(violated_verdict(
            batch,
            raw,
            target_id,
            VerificationDomain::Exits,
            &extern_violations,
        )?));
    }

    // U3: fail closed if a boundary registry is loaded and does not contain `unsafe_boundary.id`.
    if let Some(ub) = u3_spec {
        if !use_mir_safety
            || !raw.mir_safety["mir_sha256"].as_str().is_some_and(contracts_schema::is_valid_sha256_hex)
            || ub.id.trim().is_empty()
            || ub.safety.trim().is_empty()
        {
            return Ok(Some(violated_verdict(
                batch,
                raw,
                target_id,
                VerificationDomain::Exits,
                &["unsafe boundary needs a MIR digest, identity and safety assumption".into()],
            )?));
        }
        if let Some((reg, _)) = batch.engine.boundaries() {
            if !reg.entries.iter().any(|e| e.id == ub.id) {
                return Ok(Some(violated_verdict(
                    batch,
                    raw,
                    target_id,
                    VerificationDomain::Exits,
                    &[format!(
                        "U3 unsafe_boundary id `{}` is not registered in boundaries.toml",
                        ub.id
                    )],
                )?));
            }
        }
    }

    let mut audit = MirSafetyAudit::default();
    if allow_unwind_panics {
        for mp in &extern_may_panic_calls {
            audit
                .panic_sites
                .push(format!("{}: extern_may_panic(`{mp}`)", raw.def_path));
        }
    }
    if use_mir_safety {
        audit_mir_safety_summary(
            &raw.mir_safety,
            &raw.def_path,
            allow_unwind_panics,
            u2_verified || u3_spec.is_some(),
            &mut audit,
        );
    } else {
        audit_effects_graph(
            &raw.effects,
            &raw.def_path,
            &mut audit.violations,
            &mut audit.total_blocks,
            &mut audit.external_callees,
        );
    }
    let MirSafetyAudit {
        violations,
        panic_sites,
        total_blocks,
        external_callees: callees,
        normal_drops,
        validated_mem_forgets,
    } = audit;

    if !violations.is_empty() {
        return Ok(Some(violated_verdict(
            batch,
            raw,
            target_id,
            VerificationDomain::Exits,
            &violations,
        )?));
    }

    let mut verdict = if u2_verified {
        let hrtb = u2_info
            .and_then(|v| v.get("hrtb_closed"))
            .and_then(Value::as_bool)
            .unwrap_or(false);
        let kind = u2_info
            .and_then(|v| v.get("kind"))
            .and_then(Value::as_str)
            .unwrap_or("value_or_shared");
        discharge_u2_covariant_lifetime_proof(
            batch,
            raw,
            target_id,
            hrtb,
            total_blocks,
            format!(
                "verified U2+U4 covariant lifetime erasure ({kind}, {total_blocks} block(s), 0 ptr arith, 0 panics, {} delegated callee(s)) via LifetimeTokens.antt",
                callees.len()
            ),
        )?
    } else {
        let conj = format!("((leb 1 {total_blocks}) && (eqb 0 0))");
        let (thm_name, diag) = if let Some(ub) = u3_spec {
            let mir_sha = raw
                .mir_safety
                .get("mir_sha256")
                .and_then(Value::as_str)
                .unwrap_or("<unpinned>");
            (
                "u3_unsafe_boundary_ok",
                format!(
                    "verified U3 audited unsafe_boundary `{}` (mir_sha256={mir_sha}, {total_blocks} block(s), {} panic site(s))",
                    ub.id,
                    panic_sites.len()
                ),
            )
        } else if allow_unwind_panics {
            (
                "exits_unwind_safe_ok",
                format!(
                    "verified safe-Rust UB-free unwind exits ({total_blocks} block(s), 0 unsafe, 0 inline_asm, {} validated mem::forget(s), {} runtime panic/assert site(s) NOT proved unreachable; panic-freedom remains unproved)",
                    validated_mem_forgets.len(),
                    panic_sites.len()
                ),
            )
        } else if !validated_mem_forgets.is_empty() {
            (
                "mem_forget_replacement_cleanup_ok",
                format!(
                    "verified A-2 std::mem::forget replacement-cleanup path ({total_blocks} block(s), {} validated forget site(s), 0 asserts, 0 unsafe)",
                    validated_mem_forgets.len()
                ),
            )
        } else {
            (
                "exits_panic_free_ok",
                format!(
                    "verified safe panic-free MIR exits ({total_blocks} block(s), 0 asserts, 0 non-exhaustive unreachables, {} delegated callee(s), {} normal drop(s))",
                    callees.len(),
                    normal_drops.len()
                ),
            )
        };
        discharge_constructive_boolean_proof(
            batch,
            raw,
            target_id,
            VerificationDomain::Exits,
            thm_name,
            &conj,
            "",
            diag,
        )?
    };

    if u2_caller_outlives {
        verdict.active_boundaries.push(crate::model::ActiveBoundary {
            boundary_id: "u2-covariant-unsafe-fn-caller-outlives".to_string(),
            category: "third_party".to_string(),
            reason: "caller-lifetime-outlives-obligation".to_string(),
            assumption_text: "U2+U4 verified strict covariance, region-erased layout equality, zero ptr-arith, and zero panics via LifetimeTokens.antt; because signature is `unsafe fn`, caller must guarantee backing storage outlives the erased lifetime".to_string(),
        });
        if verdict.proof_status == ProofStatus::Proved {
            verdict.proof_status = ProofStatus::Conditional;
        }
    }

    // WS-3: A publicly exported function with a non-trivial `requires(...)` precondition
    // relies on external callers upholding that precondition and cannot be unconditionally `Proved`.
    let is_public_api = raw
        .mir_safety
        .get("is_public_api")
        .and_then(Value::as_bool)
        .unwrap_or(false);
    let non_trivial_requires: Vec<&str> = meta
        .requires
        .iter()
        .map(String::as_str)
        .filter(|r| !r.trim().is_empty() && r.trim() != "true")
        .collect();
    if is_public_api && !non_trivial_requires.is_empty() {
        verdict.active_boundaries.push(crate::model::ActiveBoundary {
            boundary_id: "public-api-caller-precondition".to_string(),
            category: "caller_precondition".to_string(),
            reason: "unverified-external-callers".to_string(),
            assumption_text: format!(
                "public API function requires external callers to uphold: {}",
                non_trivial_requires.join(" && ")
            ),
        });
        if verdict.proof_status == ProofStatus::Proved {
            verdict.proof_status = ProofStatus::Conditional;
        }
    }

    apply_external_boundaries(&mut verdict, &extern_matched_boundaries);

    if let Some(ub) = u3_spec {
        let mir_sha = raw
            .mir_safety
            .get("mir_sha256")
            .and_then(Value::as_str)
            .unwrap_or("<unpinned>");
        verdict.active_boundaries.push(crate::model::ActiveBoundary {
            boundary_id: ub.id.clone(),
            category: "ffi".to_string(),
            reason: "audited-unsafe-boundary".to_string(),
            assumption_text: format!(
                "U3 audited unsafe boundary `{}` (mir_sha256={mir_sha}): {}",
                ub.id, ub.safety
            ),
        });
        if verdict.proof_status == ProofStatus::Proved {
            verdict.proof_status = ProofStatus::Conditional;
        }
    }

    if !validated_mem_forgets.is_empty() {
        verdict.active_boundaries.push(crate::model::ActiveBoundary {
            boundary_id: "mir-mem-forget-replacement-cleanup".to_string(),
            category: "third_party".to_string(),
            reason: "mem-forget-replacement-cleanup".to_string(),
            assumption_text: format!(
                "validated std::mem::forget path with non-dropping fields and post-dominating replacement cleanup ({}); skipped Drop branch relies on caller typestate",
                validated_mem_forgets.join(", ")
            ),
        });
        if verdict.proof_status == ProofStatus::Proved {
            verdict.proof_status = ProofStatus::Conditional;
        }
    }

    if allow_unwind_panics {
        // Soundness cap (#219): unwind-safety NEVER establishes panic-freedom
        // and MUST ALWAYS remain capped at `Conditional` with an explicit boundary.
        let sample = if panic_sites.is_empty() {
            "none locally (delegated unwind paths possible)".to_string()
        } else {
            panic_sites.iter().take(3).cloned().collect::<Vec<_>>().join(", ")
        };
        verdict.active_boundaries.push(crate::model::ActiveBoundary {
            boundary_id: "mir-exits-unwind-cleanup-only".to_string(),
            category: "third_party".to_string(),
            reason: "unwind-safety-not-panic-freedom".to_string(),
            assumption_text: format!(
                "verified safe-Rust UB-freedom (0 unsafe, 0 inline_asm, 0 unreachable_unchecked); {} runtime panic/assert site(s) ({sample}) unwind cleanly rather than causing UB; panic-freedom remains unproved",
                panic_sites.len()
            ),
        });
        if is_public_api {
            verdict.active_boundaries.push(crate::model::ActiveBoundary {
                boundary_id: "public-api-unwind-cleanup-only".to_string(),
                category: "third_party".to_string(),
                reason: "public-api-unwind-not-panic-freedom".to_string(),
                assumption_text: "public API function relies on exits(unwind); external callers may experience panics".to_string(),
            });
        }
        if verdict.proof_status == ProofStatus::Proved {
            verdict.proof_status = ProofStatus::Conditional;
        }
    } else if (!callees.is_empty() || !normal_drops.is_empty())
        && verdict.proof_status == ProofStatus::Proved
    {
        // Soundness cap (#219): if the function delegates to unverified callees or
        // non-trivial drop glue, never promote it to unconditional `Proved` — record
        // an explicit boundary and cap at `Conditional`.
        let mut parts = Vec::new();
        if !callees.is_empty() {
            parts.push(format!(
                "{} delegated callee(s) (e.g. {})",
                callees.len(),
                callees.iter().take(3).cloned().collect::<Vec<_>>().join(", ")
            ));
        }
        if !normal_drops.is_empty() {
            parts.push(format!(
                "{} non-trivial drop(s) (e.g. {})",
                normal_drops.len(),
                normal_drops
                    .iter()
                    .take(3)
                    .cloned()
                    .collect::<Vec<_>>()
                    .join(", ")
            ));
        }
        verdict.active_boundaries.push(crate::model::ActiveBoundary {
            boundary_id: "mir-exits-delegated-callees".to_string(),
            category: "third_party".to_string(),
            reason: "delegated-callee-totality".to_string(),
            assumption_text: format!(
                "local MIR body has 0 asserts/panics/unsafe; totality of {} is assumed",
                parts.join(" and ")
            ),
        });
        verdict.proof_status = ProofStatus::Conditional;
    }
    // WS-6: Opt-in fail-closed Error::source() completeness check and anti-masking audit.
    let missing_err_sources: Vec<String> = raw
        .mir_safety
        .get("missing_error_source_fields")
        .and_then(Value::as_array)
        .map(|a| a.iter().filter_map(Value::as_str).map(str::to_string).collect())
        .unwrap_or_default();
    if !missing_err_sources.is_empty() {
        let msg = format!(
            "Error::source() returns None while containing Error field(s): {}",
            missing_err_sources.join(", ")
        );
        if batch.engine.check_error_sources() {
            return Ok(Some(violated_verdict(
                batch,
                raw,
                target_id,
                VerificationDomain::Exits,
                &[msg],
            )?));
        }
        let note = format!(" [missing-error-source: {msg}]");
        match verdict.diagnostic {
            Some(ref mut d) => d.push_str(&note),
            None => verdict.diagnostic = Some(note),
        }
    }

    let anti_masking: Vec<String> = raw
        .mir_safety
        .get("anti_masking_warnings")
        .and_then(Value::as_array)
        .map(|a| a.iter().filter_map(Value::as_str).map(str::to_string).collect())
        .unwrap_or_default();
    if !anti_masking.is_empty() {
        if batch.engine.deny_anti_masking() {
            return Ok(Some(violated_verdict(
                batch,
                raw,
                target_id,
                VerificationDomain::Exits,
                &anti_masking,
            )?));
        }
        let note = format!(" [anti-masking-warning: {}]", anti_masking.join("; "));
        match verdict.diagnostic {
            Some(ref mut d) => d.push_str(&note),
            None => verdict.diagnostic = Some(note),
        }
    }

    // C-3 (#504): Attach three-tier liveness & progress record (strictly discharged_by_safety == false)
    let has_unproved_callees = !callees.is_empty() || !normal_drops.is_empty();
    let (progress, progress_receipt) =
        crate::rust_mir::progress::check_rust_function_progress(
            raw,
            meta,
            verdict.proof_status,
            has_unproved_callees,
            batch.engine,
        )?;
    verdict.progress = progress;
    if let Some(receipt) = progress_receipt {
        verdict
            .theorem_names
            .extend(receipt.dual_kernel.shown_theorems.iter().cloned());
        verdict.conjunct_receipts.push(receipt);
    }

    if !allow_unwind_panics && super::source::nested::has_children(raw) {
        if let Some(proofs) = batch.nested {
            proofs.lock().unwrap().record(raw, &verdict)?;
        }
    }

    Ok(Some(verdict))
}

/// Attempt to verify a compiler-extracted non-scalar Rust MIR observation
/// (`guarded_take`, `synchronization`, `coroutines`, `reader_paths`, `mir_safety`, or `effects`)
/// when the function declares an explicit structural safety contract (`ensures(true)`)
/// or an explicit unwind-safety exits contract (`exits(unwind)`).
pub fn try_verify_structural_rust_function<E: AnTTExecutor>(
    raw: &RawRustFunction,
    target_id: &str,
    meta: &ContractMetadata,
    engine: &VerificationEngine<E>,
) -> Result<Option<TargetVerdict>, VerifyError> {
    try_verify_in_batch(raw, target_id, meta, &MirBatch::new(engine))
}

/// A relation on normal returns cannot exclude a panic on another path.
pub(super) fn check_return_exits<E: AnTTExecutor>(
    raw: &RawRustFunction,
    meta: &ContractMetadata,
    batch: &MirBatch<'_, E>,
    postcondition: TargetVerdict,
) -> Result<Option<TargetVerdict>, VerifyError> {
    if !matches!(
        postcondition.proof_status,
        ProofStatus::Proved | ProofStatus::Conditional
    ) {
        return Ok(Some(postcondition));
    }
    let Some(exits) = verify_effects_exits(raw, &postcondition.target_id, meta, false, batch)?
    else {
        return Ok(None);
    };
    Ok(merge_conjunctive_verdicts(vec![postcondition, exits]))
}

pub(super) fn merge_conjunctive_verdicts(verdicts: Vec<TargetVerdict>) -> Option<TargetVerdict> {
    // A single missing or failed conjunct defeats the proof. Preserve
    // the failing verdict and its diagnostic, including unsupported inputs.
    let status = crate::classify::aggregate_proof_status(&verdicts);
    if !status.is_discharged() {
        return verdicts.into_iter().find(|v| v.proof_status == status);
    }
    if verdicts
        .iter()
        .any(|v| v.proof_status.is_declaration_discharged() || v.antt_receipt.is_none())
    {
        return None;
    }
    let mut iter = verdicts.into_iter();
    let mut combined = iter.next()?;
    let mut ok_diags: Vec<_> = combined.diagnostic.take().into_iter().collect();
    for next in iter {
        ok_diags.extend(next.diagnostic);
        for thm in next.theorem_names {
            if !combined.theorem_names.contains(&thm) {
                combined.theorem_names.push(thm);
            }
        }
        for b in next.active_boundaries {
            if !combined
                .active_boundaries
                .iter()
                .any(|e| e.boundary_id == b.boundary_id && e.reason == b.reason)
            {
                combined.active_boundaries.push(b);
            }
        }
        combined.conjunct_receipts.extend(next.antt_receipt);
        combined.conjunct_receipts.extend(next.conjunct_receipts);
        if combined.progress.outcome == ProofStatus::Unproved
            && next.progress.outcome != ProofStatus::Unproved
        {
            combined.progress = next.progress;
        }
    }

    combined.proof_status = status;
    if !combined.active_boundaries.is_empty() {
        combined.proof_status = ProofStatus::Conditional;
    }
    if !ok_diags.is_empty() {
        combined.diagnostic = Some(ok_diags.join("; "));
    }
    Some(combined)
}

pub(super) fn try_verify_in_batch<E: AnTTExecutor>(
    raw: &RawRustFunction,
    target_id: &str,
    meta: &ContractMetadata,
    batch: &MirBatch<'_, E>,
) -> Result<Option<TargetVerdict>, VerifyError> {
    if is_unwind_exits_contract(meta) {
        if !raw.mir_safety.is_object() {
            return Ok(None);
        }
        let mut checks = Vec::new();
        if let Some(v) = verify_effects_exits(raw, target_id, meta, true, batch)? {
            checks.push(v);
        }
        if !raw.coroutines.is_empty() {
            if let Some(v) = verify_coroutines(raw, target_id, batch)? {
                checks.push(v);
            }
        }
        if !raw.synchronization.is_null() {
            if let Some(v) = verify_synchronization(raw, target_id, batch)? {
                checks.push(v);
            }
        }
        return Ok(merge_conjunctive_verdicts(checks));
    }
    // B-1 (#499): Dispatch functional builder/getter field-equality postconditions
    // (`result.field == x` / `result == self.field`) on structs with opaque sibling fields
    // through unified `contracts_verify::stateful::try_verify_builder_field_postcondition`
    // (`Loans.antt::store`).
    if meta.exits.is_none()
        && meta.modifies.is_empty()
        && meta.ordering.is_none()
        && meta.ensures.len() == 1
        && meta.ensures[0].trim() != "true"
        && raw.mir_safety.is_object()
    {
        if let Some(verdict) =
            crate::stateful::try_verify_builder_field_postcondition(raw, target_id, meta, batch.engine)?
        {
            return check_return_exits(raw, meta, batch, verdict);
        }
    }
    if !is_structural_safety_contract(meta) {
        return Ok(None);
    }

    // Conjunctive structural verification: ALWAYS run `verify_effects_exits` when
    // `mir_safety` / `effects` is present alongside any specialized structural checks
    // (`guarded_take`, `coroutines`, `synchronization`, `reader_paths`) so coroutine
    // and synchronization targets can never bypass panic/assert/unsafe/extern checks.
    let mut checks: Vec<TargetVerdict> = Vec::new();
    if !raw.guarded_take.is_null() {
        if let Some(v) = verify_guarded_take(raw, target_id, batch)? {
            checks.push(v);
        }
    }
    if !raw.coroutines.is_empty() {
        if let Some(v) = verify_coroutines(raw, target_id, batch)? {
            checks.push(v);
        }
    }
    if !raw.synchronization.is_null() {
        if let Some(v) = verify_synchronization(raw, target_id, batch)? {
            checks.push(v);
        }
    }
    if !raw.reader_paths.is_null() {
        if let Some(v) = verify_reader_paths(raw, target_id, batch)? {
            checks.push(v);
        }
    }
    if raw.mir_safety.is_object() || raw.effects.is_object() {
        if let Some(v) = verify_effects_exits(raw, target_id, meta, false, batch)? {
            checks.push(v);
        }
    }

    if let Some(mut v) = merge_conjunctive_verdicts(checks) {
        if v.progress.outcome == ProofStatus::Unproved
            && matches!(v.proof_status, ProofStatus::Proved | ProofStatus::Conditional)
        {
            let (progress, progress_receipt) =
                crate::rust_mir::progress::check_rust_function_progress(
                    raw,
                    meta,
                    v.proof_status,
                    v.proof_status != ProofStatus::Proved,
                    batch.engine,
                )?;
            v.progress = progress;
            if let Some(receipt) = progress_receipt {
                v.theorem_names
                    .extend(receipt.dual_kernel.shown_theorems.iter().cloned());
                v.conjunct_receipts.push(receipt);
            }
        }
        return Ok(Some(v));
    }
    Ok(None)
}

#[cfg(test)]
mod tests {
    use super::*;
    use contracts_antt::{
        audit_antt_source, AnTTCheckSummary, AnTTCoreSummary, AnTTError, AnTTReceipt,
        AnTTToolIdentity, ModuleCheckLine, OanttReceiptEntry, ANTT_RECEIPT_KIND,
        ANTT_RECEIPT_SCHEMA_VERSION,
    };
    use contracts_frontend_rust::{SourceLocation, SourceSpan};
    use contracts_schema::sha256_bytes;
    use serde_json::json;

    struct AuditOnlyExecutor;
    impl AnTTExecutor for AuditOnlyExecutor {
        fn execute(&self, project: &AnTTProjectInput) -> Result<AnTTReceipt, AnTTError> {
            let mut input_digests = BTreeMap::new();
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
                    items_checked: 5,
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

    fn dummy_fn() -> RawRustFunction {
        let sp = SourceSpan {
            begin: SourceLocation {
                file: "src/lib.rs".into(),
                line: 1,
                column: 1,
                offset: 0,
            },
            end: SourceLocation {
                file: "src/lib.rs".into(),
                line: 1,
                column: 10,
                offset: 9,
            },
        };
        RawRustFunction {
            crate_name: "demo".into(),
            def_path: "demo_fn".into(),
            qualified_name: "demo::demo_fn".into(),
            def_hash: "1234-5678".into(),
            source: sp,
            source_text: Some("fn demo_fn() {}".into()),
            contract_docs: Vec::new(),
            parameters: Vec::new(),
            projections: Vec::new(),
            mutable_parameters: Vec::new(),
            atomic_event: Value::Null,
            cursor_split: Value::Null,
            cleanups: Vec::new(),
            induction: Value::Null,
            unrolled_backedges: 0,
            result_type: json!({"kind": "unit", "source_type": "()"}),
            result_variants: Value::Null,
            synchronization: Value::Null,
            constructor: Value::Null,
            guarded_take: Value::Null,
            reader_paths: Value::Null,
            effects: Value::Null,
            preservation: Value::Null,
            exits: Value::Null,
            coroutines: Vec::new(),
            extraction_status: "unsupported".into(),
            unsupported_reason: Some("non-scalar".into()),
            body: Value::Null,
            dependencies: Vec::new(),
            is_unsafe: false,
            mir_safety: Value::Null,
            is_async: false,
            is_generic: false,
        }
    }

    fn structural_meta() -> ContractMetadata {
        ContractMetadata {
            schema_version: 1,
            macro_version: "0.1.0".into(),
            requires: Vec::new(),
            ensures: vec!["true".into()],
            modifies: Vec::new(),
            ordering: None,
            exits: None,
            decreases: None,
            progress: None,
            unsafe_boundary: None,
            excluded_derives: Vec::new(),
        }
    }

    #[test]
    fn sync_cfg_proves_lock_drop_before_wake_and_rejects_lock_held_wake() {
        let engine = VerificationEngine::new(AuditOnlyExecutor);
        let mut good = dummy_fn();
        good.synchronization = json!([
            {"block": 0, "kind": "call", "event": "mutex-lock", "cleanup": false, "normal": 1, "successors": [1, 4]},
            {"block": 1, "kind": "drop", "event": "mutex-drop", "cleanup": false, "normal": 2, "successors": [2, 4]},
            {"block": 2, "kind": "call", "event": "wake", "cleanup": false, "normal": 3, "successors": [3, 4]},
            {"block": 3, "kind": "return", "cleanup": false, "successors": []},
            {"block": 4, "kind": "resume", "cleanup": true, "successors": []}
        ]);
        let v_good = try_verify_structural_rust_function(&good, "t1", &structural_meta(), &engine)
            .unwrap()
            .expect("should verify");
        assert_eq!(v_good.proof_status, ProofStatus::Proved);
        assert!(!v_good.progress.discharged_by_safety);

        let mut bad = dummy_fn();
        bad.synchronization = json!([
            {"block": 0, "kind": "call", "event": "mutex-lock", "cleanup": false, "normal": 1, "successors": [1, 3]},
            {"block": 1, "kind": "call", "event": "wake", "cleanup": false, "normal": 2, "successors": [2, 3]},
            {"block": 2, "kind": "drop", "event": "mutex-drop", "cleanup": false, "normal": 3, "successors": [3]},
            {"block": 3, "kind": "return", "cleanup": false, "successors": []}
        ]);
        let v_bad = try_verify_structural_rust_function(&bad, "t2", &structural_meta(), &engine)
            .unwrap()
            .expect("should report violation");
        assert_eq!(v_bad.proof_status, ProofStatus::Violated);
        assert!(v_bad.diagnostic.unwrap().contains("lock-held wake"));
    }

    #[test]
    fn coroutine_frame_rejects_saved_mutex_guard_across_await() {
        let engine = VerificationEngine::new(AuditOnlyExecutor);
        let mut bad = dummy_fn();
        bad.is_async = true;
        bad.coroutines = vec![json!({
            "def_path": "demo::bad_async::{closure#0}",
            "saved": [{"index": 0, "type": "std::sync::MutexGuard<'_, u32>"}],
            "poll_blocks": [{"block": 0, "kind": "return", "cleanup": false, "successors": []}]
        })];
        let v = try_verify_structural_rust_function(&bad, "t3", &structural_meta(), &engine)
            .unwrap()
            .expect("should report violation");
        assert_eq!(v.proof_status, ProofStatus::Violated);
        assert!(v.diagnostic.unwrap().contains("MutexGuard"));
    }

    #[test]
    fn sync_cfg_handles_rustc_drop_flag_diamond_in_loop() {
        let engine = VerificationEngine::new(AuditOnlyExecutor);
        // Loop mirroring `for slot in slots { let g = slot.lock(); if cond { drop(g); wake(); } }`
        // with rustc's drop-flag switch at bb5 -> [bb6 (skip), bb7 (drop g -> bb6)].
        let mut looped = dummy_fn();
        looped.synchronization = json!([
            {"block": 0, "kind": "switch", "cleanup": false, "successors": [1, 8]},
            {"block": 1, "kind": "call", "event": "mutex-lock", "cleanup": false, "normal": 2, "successors": [2]},
            {"block": 2, "kind": "switch", "cleanup": false, "successors": [3, 5]},
            {"block": 3, "kind": "call", "event": "mutex-drop", "cleanup": false, "normal": 4, "successors": [4]},
            {"block": 4, "kind": "call", "event": "wake", "cleanup": false, "normal": 5, "successors": [5]},
            {"block": 5, "kind": "switch", "cleanup": false, "successors": [6, 7]},
            {"block": 6, "kind": "goto", "cleanup": false, "successors": [0]},
            {"block": 7, "kind": "drop", "event": "mutex-drop", "cleanup": false, "normal": 6, "successors": [6]},
            {"block": 8, "kind": "return", "cleanup": false, "successors": []}
        ]);
        let v = try_verify_structural_rust_function(&looped, "t_loop", &structural_meta(), &engine)
            .unwrap()
            .expect("should verify");
        assert_eq!(v.proof_status, ProofStatus::Proved);
    }

    #[test]
    fn exits_verifier_proves_call_free_caps_delegated_and_rejects_panics() {
        let engine = VerificationEngine::new(AuditOnlyExecutor);

        // 1. Call-free total constructor -> Proved
        let mut pure = dummy_fn();
        pure.effects = json!({
            "arguments": 1,
            "inputs": [null],
            "closures": [],
            "blocks": [{"block": 0, "kind": "return", "cleanup": false, "successors": [], "statements": []}]
        });
        let v_pure = try_verify_structural_rust_function(&pure, "ex1", &structural_meta(), &engine)
            .unwrap()
            .expect("should verify");
        assert_eq!(v_pure.domain, VerificationDomain::Exits);
        assert_eq!(v_pure.proof_status, ProofStatus::Proved);

        // An incomplete check defeats a conjunction in either order.
        for status in [ProofStatus::Unproved, ProofStatus::Unsupported] {
            let mut incomplete = v_pure.clone();
            incomplete.proof_status = status;
            incomplete.antt_receipt = None;
            incomplete.theorem_names.clear();
            for checks in [
                vec![v_pure.clone(), incomplete.clone()],
                vec![incomplete.clone(), v_pure.clone()],
            ] {
                let merged = merge_conjunctive_verdicts(checks).unwrap();
                assert_eq!(merged.proof_status, status);
                assert!(merged.antt_receipt.is_none());
            }
        }

        // 2. Delegates to external callee -> honestly capped at Conditional (#219)
        let mut delegated = dummy_fn();
        delegated.effects = json!({
            "arguments": 1,
            "inputs": [null],
            "closures": [],
            "blocks": [
                {"block": 0, "kind": "call", "callee": "std::sync::Arc::<T>::new", "cleanup": false, "successors": [1], "statements": []},
                {"block": 1, "kind": "return", "cleanup": false, "successors": [], "statements": []}
            ]
        });
        let v_del =
            try_verify_structural_rust_function(&delegated, "ex2", &structural_meta(), &engine)
                .unwrap()
                .expect("should verify as conditional");
        assert_eq!(v_del.proof_status, ProofStatus::Conditional);
        assert!(!v_del.active_boundaries.is_empty());

        // 3. Contains runtime assert or unwrap -> Violated
        let mut panicky = dummy_fn();
        panicky.effects = json!({
            "arguments": 1,
            "inputs": [null],
            "closures": [],
            "blocks": [
                {"block": 0, "kind": "assert", "cleanup": false, "successors": [1], "statements": []},
                {"block": 1, "kind": "return", "cleanup": false, "successors": [], "statements": []}
            ]
        });
        let v_bad =
            try_verify_structural_rust_function(&panicky, "ex3", &structural_meta(), &engine)
                .unwrap()
                .expect("should report violation");
        assert_eq!(v_bad.proof_status, ProofStatus::Violated);
        assert!(v_bad.diagnostic.unwrap().contains("assert"));
    }

    #[test]
    fn non_trivial_scalar_contract_is_never_swallowed_by_structural_verifier() {
        let engine = VerificationEngine::new(AuditOnlyExecutor);
        let mut f = dummy_fn();
        f.synchronization = json!([
            {"block": 0, "kind": "return", "cleanup": false, "successors": []}
        ]);
        let functional_meta = ContractMetadata {
            schema_version: 1,
            macro_version: "0.1.0".into(),
            requires: Vec::new(),
            ensures: vec!["result == 42".into()],
            modifies: Vec::new(),
            ordering: None,
            exits: None,
            decreases: None,
            progress: None,
            unsafe_boundary: None,
            excluded_derives: Vec::new(),
        };
        assert!(
            try_verify_structural_rust_function(&f, "t4", &functional_meta, &engine)
                .unwrap()
                .is_none()
        );
    }

    #[test]
    fn mir_safety_proves_pure_caps_drops_and_rejects_unsafe_or_non_exhaustive_unreachable() {
        let engine = VerificationEngine::new(AuditOnlyExecutor);

        // Pure call-free, drop-free total function -> Proved
        let mut pure = dummy_fn();
        pure.mir_safety = json!({
            "has_unsafe_block": false,
            "block_count": 3,
            "has_normal_return": true,
            "asserts": [],
            "non_exhaustive_unreachables": [],
            "callees": [],
            "normal_drops": [],
            "inline_asm_blocks": [],
            "other_terminators": [],
            "closures": []
        });
        let v_pure = try_verify_structural_rust_function(&pure, "ms1", &structural_meta(), &engine)
            .unwrap()
            .expect("should verify");
        assert_eq!(v_pure.proof_status, ProofStatus::Proved);
        assert!(v_pure.active_boundaries.is_empty());

        // Non-trivial normal drop -> capped at Conditional with #219 boundary
        let mut droppy = pure.clone();
        droppy.mir_safety["normal_drops"] = json!(["std::vec::Vec<u8>"]);
        let v_drop =
            try_verify_structural_rust_function(&droppy, "ms2", &structural_meta(), &engine)
                .unwrap()
                .expect("should verify conditionally");
        assert_eq!(v_drop.proof_status, ProofStatus::Conditional);
        assert!(!v_drop.active_boundaries.is_empty());

        // Non-exhaustive unreachable -> Violated
        let mut bad_unreach = pure.clone();
        bad_unreach.mir_safety["non_exhaustive_unreachables"] = json!([4]);
        let v_unreach =
            try_verify_structural_rust_function(&bad_unreach, "ms3", &structural_meta(), &engine)
                .unwrap()
                .expect("should report violation");
        assert_eq!(v_unreach.proof_status, ProofStatus::Violated);
        assert!(v_unreach.diagnostic.unwrap().contains("unreachable"));

        // Generic function with user unsafe block -> Violated
        let mut bad_unsafe = pure.clone();
        bad_unsafe.is_generic = true;
        bad_unsafe.mir_safety["has_unsafe_block"] = json!(true);
        let v_unsafe =
            try_verify_structural_rust_function(&bad_unsafe, "ms4", &structural_meta(), &engine)
                .unwrap()
                .expect("should report violation");
        assert_eq!(v_unsafe.proof_status, ProofStatus::Violated);

        // Non-panicking `Option::unwrap_or` -> allowed as delegated Conditional, while `::unwrap` -> Violated
        let mut unwrap_or = pure.clone();
        unwrap_or.mir_safety["callees"] = json!(["std::option::Option::<u32>::unwrap_or"]);
        let v_uor =
            try_verify_structural_rust_function(&unwrap_or, "ms5", &structural_meta(), &engine)
                .unwrap()
                .expect("should verify conditionally");
        assert_eq!(v_uor.proof_status, ProofStatus::Conditional);

        let mut raw_unwrap = pure.clone();
        raw_unwrap.mir_safety["callees"] = json!(["std::option::Option::<u32>::unwrap"]);
        let v_u =
            try_verify_structural_rust_function(&raw_unwrap, "ms6", &structural_meta(), &engine)
                .unwrap()
                .expect("should reject raw unwrap");
        assert_eq!(v_u.proof_status, ProofStatus::Violated);

        // Uninhabited parameter (empty enum) -> vacuously total Proved
        let mut empty_enum = pure.clone();
        empty_enum.mir_safety["has_normal_return"] = json!(false);
        empty_enum.mir_safety["has_uninhabited_param"] = json!(true);
        let v_empty =
            try_verify_structural_rust_function(&empty_enum, "ms7", &structural_meta(), &engine)
                .unwrap()
                .expect("should verify vacuously");
        assert_eq!(v_empty.proof_status, ProofStatus::Proved);

        // Explicit `exits(unwind)`: allows runtime panic/assert as Conditional (#219 boundary),
        // NEVER Proved, and still rejects unsafe / mem::forget / unreachable_unchecked!
        let unwind_meta = ContractMetadata {
            schema_version: 1,
            macro_version: "0.1.0".into(),
            requires: Vec::new(),
            ensures: Vec::new(),
            modifies: Vec::new(),
            ordering: None,
            exits: Some("unwind".into()),
            decreases: None,
            progress: None,
            unsafe_boundary: None,
            excluded_derives: Vec::new(),
        };
        let mut with_assert = pure.clone();
        with_assert.mir_safety["asserts"] = json!([{"block": 1, "kind": "Overflow"}]);
        let v_unw = try_verify_structural_rust_function(&with_assert, "ms8", &unwind_meta, &engine)
            .unwrap()
            .expect("should verify unwind-safety");
        assert_eq!(v_unw.proof_status, ProofStatus::Conditional);
        assert!(v_unw
            .active_boundaries
            .iter()
            .any(|b| b.boundary_id == "mir-exits-unwind-cleanup-only"));

        let mut with_forget = pure.clone();
        with_forget.mir_safety["callees"] = json!(["std::mem::forget"]);
        let v_fgt = try_verify_structural_rust_function(&with_forget, "ms9", &unwind_meta, &engine)
            .unwrap()
            .expect("should reject mem::forget even under unwind");
        assert_eq!(v_fgt.proof_status, ProofStatus::Violated);

        let v_u_bad =
            try_verify_structural_rust_function(&bad_unsafe, "ms10", &unwind_meta, &engine)
                .unwrap()
                .expect("should reject unsafe even under unwind");
        assert_eq!(v_u_bad.proof_status, ProofStatus::Violated);

        // A-2 (#497): validated std::mem::forget with non-dropping fields + post-dominating cleanup -> Conditional
        let mut valid_forget = pure.clone();
        valid_forget.mir_safety["callees"] = json!(["core::mem::forget", "StreamSlots::release"]);
        valid_forget.mir_safety["mem_forget_paths"] = json!([{
            "block": 1,
            "arg_type": "OwnedHandle<'_>",
            "is_local_adt": true,
            "contains_lock_guard": false,
            "all_fields_no_drop": true,
            "has_destructor": true,
            "replacement_cleanup": "StreamSlots::release",
            "cleanup_post_dominates": true,
            "zero_panics_before_cleanup": true,
            "valid": true
        }]);
        let v_valid_fgt =
            try_verify_structural_rust_function(&valid_forget, "ms11", &structural_meta(), &engine)
                .unwrap()
                .expect("should accept validated mem::forget path");
        assert_eq!(v_valid_fgt.proof_status, ProofStatus::Conditional);
        assert!(v_valid_fgt
            .active_boundaries
            .iter()
            .any(|b| b.boundary_id == "mir-mem-forget-replacement-cleanup"));

        // A-2 negative: dropping field -> Violated
        let mut bad_forget = valid_forget.clone();
        bad_forget.mir_safety["mem_forget_paths"][0]["all_fields_no_drop"] = json!(false);
        bad_forget.mir_safety["mem_forget_paths"][0]["valid"] = json!(false);
        let v_bad_fgt =
            try_verify_structural_rust_function(&bad_forget, "ms12", &structural_meta(), &engine)
                .unwrap()
                .expect("should reject mem::forget with dropping field");
        assert_eq!(v_bad_fgt.proof_status, ProofStatus::Violated);

        // A-1 U2+U4: compiler-verified covariant lifetime erasure -> Proved (pure) via LifetimeTokens
        let mut u2_ok = pure.clone();
        u2_ok.mir_safety["has_unsafe_block"] = json!(true);
        u2_ok.mir_safety["covariant_lifetime_erasure"] = json!({
            "verified": true,
            "kind": "value_or_shared",
            "erased_types": ["Wrapper<'a> -> Wrapper<'static>"],
            "layout_equal": true,
            "drop_safe": true,
            "zero_ptr_arith": true,
            "zero_panics": true,
            "hrtb_closed": false
        });
        let v_u2 = try_verify_structural_rust_function(&u2_ok, "ms13", &structural_meta(), &engine)
            .unwrap()
            .expect("should discharge U2+U4 covariant erasure");
        assert_eq!(v_u2.proof_status, ProofStatus::Proved);
        assert_eq!(v_u2.theorem_names, vec!["obligations.u2_covariant_erasure_ok"]);

        // A-1 U2 negative: non-covariant unsafe block -> Violated
        let mut u2_bad = u2_ok.clone();
        u2_bad.mir_safety["covariant_lifetime_erasure"] = json!({
            "verified": false,
            "reason": "source type `Cell<&'a u8>` is not strictly covariant"
        });
        let v_u2_bad =
            try_verify_structural_rust_function(&u2_bad, "ms14", &structural_meta(), &engine)
                .unwrap()
                .expect("should reject non-covariant unsafe erasure");
        assert_eq!(v_u2_bad.proof_status, ProofStatus::Violated);

        // A-1 U3: audited unsafe_boundary -> strictly Conditional (never Proved)
        let mut u3_meta = structural_meta();
        u3_meta.unsafe_boundary = Some(contracts_frontend_rust::UnsafeBoundarySpec {
            id: "ffi-callback-boundary".into(),
            safety: "pointer remains valid for handle lifetime".into(),
        });
        let mut u3_fn = pure.clone();
        u3_fn.mir_safety["has_unsafe_block"] = json!(true);
        u3_fn.mir_safety["mir_sha256"] = json!("b".repeat(64));
        let v_u3 = try_verify_structural_rust_function(&u3_fn, "ms15", &u3_meta, &engine)
            .unwrap()
            .expect("should verify U3 audited unsafe boundary");
        assert_eq!(v_u3.proof_status, ProofStatus::Conditional);
        assert!(v_u3
            .active_boundaries
            .iter()
            .any(|b| b.boundary_id == "ffi-callback-boundary"));

        u3_fn.mir_safety["mir_sha256"] = Value::Null;
        let unbound = try_verify_structural_rust_function(&u3_fn, "ms15", &u3_meta, &engine)
            .unwrap()
            .unwrap();
        assert_eq!(unbound.proof_status, ProofStatus::Violated);

        // B-3 (#501) positive & negative mutation tests:
        // 1. Precondition-guarded panic-freedom: `requires(n > 0)` discharges division assert -> Proved
        let mut pre_meta = structural_meta();
        pre_meta.requires = vec!["n > 0".into()];
        let mut pre_ok = pure.clone();
        pre_ok.mir_safety["discharged_asserts"] = json!(1);
        pre_ok.mir_safety["verified_uninhabited_unwraps"] = json!(["core::result::Result::<u32, core::convert::Infallible>::unwrap"]);
        let v_pre_ok = try_verify_structural_rust_function(&pre_ok, "ms16", &pre_meta, &engine)
            .unwrap()
            .expect("should verify precondition-guarded panic-freedom");
        assert_eq!(v_pre_ok.proof_status, ProofStatus::Proved);

        // 2. Weakened precondition / loosened bound leaves undischarged assert -> Violated
        let mut pre_weak = pure.clone();
        pre_weak.mir_safety["asserts"] = json!([{"block": 1, "kind": "DivisionByZero"}]);
        let v_pre_bad = try_verify_structural_rust_function(&pre_weak, "ms17", &pre_meta, &engine)
            .unwrap()
            .expect("should refute undischarged assert when precondition is weakened");
        assert_eq!(v_pre_bad.proof_status, ProofStatus::Violated);

        // 3. Broken struct invariant on exit -> Violated
        let mut inv_broken = pure.clone();
        inv_broken.mir_safety["invariant_exit_violations"] =
            json!(["self.shard_count > 0 not preserved at return"]);
        let v_inv_bad =
            try_verify_structural_rust_function(&inv_broken, "ms18", &structural_meta(), &engine)
                .unwrap()
                .expect("should refute broken struct invariant");
        assert_eq!(v_inv_bad.proof_status, ProofStatus::Violated);

        // C-2 (#503) positive & negative fail-closed tests:
        // 1. Matched extern_contract! boundary strictly caps caller at Conditional (never Proved)
        let mut ext_ok = pure.clone();
        ext_ok.mir_safety["extern_boundaries"] = json!({
            "enforced": true,
            "matched": [{"id": "ffi/tls-provider", "safety": "external C TLS library"}],
            "undeclared": []
        });
        let v_ext_ok = try_verify_structural_rust_function(&ext_ok, "ms19", &structural_meta(), &engine)
            .unwrap()
            .expect("should accept matched extern_contract! boundary as Conditional");
        assert_eq!(v_ext_ok.proof_status, ProofStatus::Conditional);
        assert!(v_ext_ok
            .active_boundaries
            .iter()
            .any(|b| b.boundary_id == "ffi/tls-provider"));

        // 2. Undeclared external crate call when enforced -> Violated fail-closed
        let mut ext_bad = pure.clone();
        ext_bad.mir_safety["extern_boundaries"] = json!({
            "enforced": true,
            "matched": [],
            "undeclared": ["mystery_ffi::raw_call"]
        });
        let v_ext_bad =
            try_verify_structural_rust_function(&ext_bad, "ms20", &structural_meta(), &engine)
                .unwrap()
                .expect("should fail closed on undeclared external crate call");
        assert_eq!(v_ext_bad.proof_status, ProofStatus::Violated);
    }

    #[test]
    fn conjunctive_coroutine_verification_does_not_bypass_mir_safety() {
        let engine = VerificationEngine::new(AuditOnlyExecutor);
        let clean_coro_frame = json!({
            "def_path": "demo::finish::{closure#0}",
            "saved": [{"type": "u64"}],
            "poll_blocks": [
                {"block": 0, "kind": "goto", "successors": [1]},
                {"block": 1, "kind": "return", "successors": []}
            ]
        });

        // 1. Clean async fn with both coroutine frame and panic-free coroutine_bodies passes
        let mut clean_async = dummy_fn();
        clean_async.is_async = true;
        clean_async.coroutines = vec![clean_coro_frame.clone()];
        clean_async.mir_safety = json!({
            "has_unsafe_block": false,
            "block_count": 1,
            "has_normal_return": true,
            "asserts": [],
            "non_exhaustive_unreachables": [],
            "callees": [],
            "normal_drops": [],
            "inline_asm_blocks": [],
            "other_terminators": [],
            "closures": [],
            "coroutine_bodies": [{
                "def_path": "demo::finish::{closure#0}",
                "mir_safety": {
                    "has_unsafe_block": false,
                    "block_count": 2,
                    "has_normal_return": true,
                    "asserts": [],
                    "non_exhaustive_unreachables": [],
                    "callees": [],
                    "normal_drops": [],
                    "inline_asm_blocks": [],
                    "other_terminators": [],
                    "closures": [],
                    "coroutine_bodies": []
                }
            }]
        });
        let v_clean =
            try_verify_structural_rust_function(&clean_async, "async_ok", &structural_meta(), &engine)
                .unwrap()
                .expect("should verify clean async fn");
        assert_eq!(v_clean.proof_status, ProofStatus::Proved);

        // 2. Async fn whose coroutine body contains RemainderByZero (e.g. port % shards) -> Violated
        let mut mod_zero = clean_async.clone();
        mod_zero.mir_safety["coroutine_bodies"][0]["mir_safety"]["asserts"] =
            json!([{"block": 1, "kind": "RemainderByZero"}]);
        let v_mod_zero =
            try_verify_structural_rust_function(&mod_zero, "async_mod0", &structural_meta(), &engine)
                .unwrap()
                .expect("should detect RemainderByZero inside coroutine body");
        assert_eq!(v_mod_zero.proof_status, ProofStatus::Violated);
        assert!(v_mod_zero
            .diagnostic
            .as_deref()
            .unwrap_or("")
            .contains("RemainderByZero"));

        // 3. Async fn whose coroutine body calls panic/unreachable!/unwrap -> Violated
        let mut panic_coro = clean_async.clone();
        panic_coro.mir_safety["coroutine_bodies"][0]["mir_safety"]["callees"] =
            json!(["core::panicking::panic"]);
        let v_panic =
            try_verify_structural_rust_function(&panic_coro, "async_panic", &structural_meta(), &engine)
                .unwrap()
                .expect("should detect panic inside coroutine body");
        assert_eq!(v_panic.proof_status, ProofStatus::Violated);

        // 4. Async fn whose coroutine body has undeclared external crate call -> Violated
        let mut ext_coro = clean_async.clone();
        ext_coro.mir_safety["coroutine_bodies"][0]["mir_safety"]["extern_boundaries"] = json!({
            "enforced": true,
            "matched": [],
            "undeclared": ["mystery_crate::boom"]
        });
        let v_ext =
            try_verify_structural_rust_function(&ext_coro, "async_ext", &structural_meta(), &engine)
                .unwrap()
                .expect("should fail closed on undeclared external call inside coroutine");
        assert_eq!(v_ext.proof_status, ProofStatus::Violated);

        // 5. Async fn with exits(unwind) STILL rejects lock guard saved across await
        let mut unwind_bad_guard = clean_async.clone();
        unwind_bad_guard.coroutines = vec![json!({
            "def_path": "demo::bad_lock::{closure#0}",
            "saved": [{"type": "std::sync::MutexGuard<'_, u64>"}],
            "poll_blocks": [
                {"block": 0, "kind": "goto", "successors": [1]},
                {"block": 1, "kind": "return", "successors": []}
            ]
        })];
        let mut unwind_meta = structural_meta();
        unwind_meta.ensures.clear();
        unwind_meta.exits = Some("unwind".into());
        let v_unwind_guard =
            try_verify_structural_rust_function(&unwind_bad_guard, "async_unwind_lock", &unwind_meta, &engine)
                .unwrap()
                .expect("should still check coroutine lock guards under exits(unwind)");
        assert_eq!(v_unwind_guard.proof_status, ProofStatus::Violated);
    }

    #[test]
    fn sysroot_known_may_panic_and_extern_may_panic_fail_under_ensures_true() {
        let engine = VerificationEngine::new(AuditOnlyExecutor);
        let mut base = dummy_fn();
        base.mir_safety = json!({
            "has_unsafe_block": false,
            "block_count": 2,
            "has_normal_return": true,
            "asserts": [],
            "non_exhaustive_unreachables": [],
            "callees": [],
            "known_panicking_sysroot_callees": ["core::slice::<impl [u8]>::windows"],
            "normal_drops": [],
            "inline_asm_blocks": [],
            "other_terminators": [],
            "closures": [],
            "coroutine_bodies": []
        });

        let v_bad = try_verify_structural_rust_function(&base, "sysroot_panic", &structural_meta(), &engine)
            .unwrap()
            .expect("should evaluate known_panicking_sysroot_callees");
        assert_eq!(v_bad.proof_status, ProofStatus::Violated);
        assert!(v_bad
            .diagnostic
            .as_deref()
            .unwrap_or("")
            .contains("windows"));

        let mut unwind_meta = structural_meta();
        unwind_meta.ensures.clear();
        unwind_meta.exits = Some("unwind".into());
        let v_unwind = try_verify_structural_rust_function(&base, "sysroot_unwind", &unwind_meta, &engine)
            .unwrap()
            .expect("exits(unwind) permits known panicking sysroot calls as Conditional");
        assert_eq!(v_unwind.proof_status, ProofStatus::Conditional);

        let mut ext_mp = base.clone();
        ext_mp.mir_safety["known_panicking_sysroot_callees"] = json!([]);
        ext_mp.mir_safety["extern_boundaries"] = json!({
            "enforced": true,
            "matched": [{"id": "runtime/tokio", "safety": "Tokio runtime"}],
            "undeclared": [],
            "may_panic_calls": ["tokio::task::spawn"]
        });
        let v_ext_bad =
            try_verify_structural_rust_function(&ext_mp, "ext_may_panic", &structural_meta(), &engine)
                .unwrap()
                .expect("should reject extern_contract! may_panic under ensures(true)");
        assert_eq!(v_ext_bad.proof_status, ProofStatus::Violated);
        assert!(v_ext_bad
            .diagnostic
            .as_deref()
            .unwrap_or("")
            .contains("tokio::task::spawn"));

        let v_ext_unwind =
            try_verify_structural_rust_function(&ext_mp, "ext_may_panic_unwind", &unwind_meta, &engine)
                .unwrap()
                .expect("exits(unwind) permits extern may_panic as Conditional");
        assert_eq!(v_ext_unwind.proof_status, ProofStatus::Conditional);
    }

    #[test]
    fn public_api_non_trivial_requires_caps_verdict_at_conditional() {
        let engine = VerificationEngine::new(AuditOnlyExecutor);
        let mut pub_fn = dummy_fn();
        pub_fn.mir_safety = json!({
            "has_unsafe_block": false,
            "is_public_api": true,
            "block_count": 2,
            "has_normal_return": true,
            "asserts": [],
            "non_exhaustive_unreachables": [],
            "callees": [],
            "normal_drops": [],
            "inline_asm_blocks": [],
            "other_terminators": [],
            "closures": [],
            "coroutine_bodies": []
        });
        let mut meta = structural_meta();
        meta.requires = vec!["self.msb_ignore < 64".into()];
        let v_pub = try_verify_structural_rust_function(&pub_fn, "pub_req", &meta, &engine)
            .unwrap()
            .expect("should evaluate public API with requires");
        assert_eq!(v_pub.proof_status, ProofStatus::Conditional);
        assert!(v_pub
            .active_boundaries
            .iter()
            .any(|b| b.boundary_id == "public-api-caller-precondition"));

        let mut priv_fn = pub_fn;
        priv_fn.mir_safety["is_public_api"] = json!(false);
        let v_priv = try_verify_structural_rust_function(&priv_fn, "priv_req", &meta, &engine)
            .unwrap()
            .expect("private fn with requires remains Proved");
        assert_eq!(v_priv.proof_status, ProofStatus::Proved);
    }

    #[test]
    fn proc_macro_audit_rejects_unhygienic_macros_and_raw_ident_hazards() {
        let engine = VerificationEngine::new(AuditOnlyExecutor);
        let mut pm = dummy_fn();
        pm.mir_safety = json!({
            "has_unsafe_block": false,
            "block_count": 2,
            "has_normal_return": true,
            "asserts": [],
            "non_exhaustive_unreachables": [],
            "callees": [],
            "normal_drops": [],
            "inline_asm_blocks": [],
            "other_terminators": [],
            "closures": [],
            "coroutine_bodies": [],
            "proc_macro_audit": {
                "unhygienic_macro_calls": ["unqualified `assert!` inside `quote!` template"],
                "raw_ident_hazards": []
            }
        });
        let v_hyg = try_verify_structural_rust_function(&pm, "pm_hyg", &structural_meta(), &engine)
            .unwrap()
            .expect("should evaluate proc_macro_audit");
        assert_eq!(v_hyg.proof_status, ProofStatus::Violated);

        // Even exits(unwind) must fail closed on compile-time hygiene violations
        let mut unwind_meta = structural_meta();
        unwind_meta.ensures.clear();
        unwind_meta.exits = Some("unwind".into());
        let v_hyg_unwind =
            try_verify_structural_rust_function(&pm, "pm_hyg_unwind", &unwind_meta, &engine)
                .unwrap()
                .expect("should fail closed on hygiene even under exits(unwind)");
        assert_eq!(v_hyg_unwind.proof_status, ProofStatus::Violated);

        // Raw-ident panic hazard fails under ensures(true)
        pm.mir_safety["proc_macro_audit"] = json!({
            "unhygienic_macro_calls": [],
            "raw_ident_hazards": ["format_ident! interpolates identifier without `.unraw()`"]
        });
        let v_raw = try_verify_structural_rust_function(&pm, "pm_raw", &structural_meta(), &engine)
            .unwrap()
            .expect("should fail on raw_ident_hazards under ensures(true)");
        assert_eq!(v_raw.proof_status, ProofStatus::Violated);
    }

    #[test]
    fn non_advancing_iterator_next_fails_closed_even_under_unwind() {
        let engine = VerificationEngine::new(AuditOnlyExecutor);
        let mut iter_fn = dummy_fn();
        iter_fn.mir_safety = json!({
            "has_unsafe_block": false,
            "block_count": 4,
            "has_normal_return": true,
            "asserts": [],
            "non_exhaustive_unreachables": [],
            "callees": [],
            "normal_drops": [],
            "inline_asm_blocks": [],
            "other_terminators": [],
            "closures": [],
            "coroutine_bodies": [],
            "iterator_progress": {
                "is_result_iterator_next": true,
                "stalls_on_err": true,
                "err_path_mut_callees": [],
                "any_err_preserves_receiver": false
            }
        });
        let v_pf = try_verify_structural_rust_function(&iter_fn, "iter_stall", &structural_meta(), &engine)
            .unwrap()
            .expect("should evaluate stalling Iterator::next");
        assert_eq!(v_pf.proof_status, ProofStatus::Violated);
        assert!(v_pf.diagnostic.as_deref().unwrap_or("").contains("non-advancing Iterator::next"));

        let mut unwind_meta = structural_meta();
        unwind_meta.ensures.clear();
        unwind_meta.exits = Some("unwind".into());
        let v_uw = try_verify_structural_rust_function(&iter_fn, "iter_stall_uw", &unwind_meta, &engine)
            .unwrap()
            .expect("should reject stalling Iterator::next even under exits(unwind)");
        assert_eq!(v_uw.proof_status, ProofStatus::Violated);
    }

    #[test]
    fn ws6_public_api_unwind_boundary_anti_masking_and_error_source_checks() {
        let default_engine = VerificationEngine::new(AuditOnlyExecutor);
        let strict_engine = VerificationEngine::new(AuditOnlyExecutor)
            .with_check_error_sources(true)
            .with_deny_anti_masking(true);

        // 1. Public API exits(unwind) emits public-api-unwind-cleanup-only; private does not.
        let mut uw_fn = dummy_fn();
        uw_fn.mir_safety = json!({
            "has_unsafe_block": false,
            "is_public_api": true,
            "block_count": 3,
            "has_normal_return": true,
            "asserts": [{"block": 1, "kind": "BoundsCheck"}],
            "non_exhaustive_unreachables": [],
            "callees": [],
            "normal_drops": [],
            "inline_asm_blocks": [],
            "other_terminators": [],
            "closures": [],
            "coroutine_bodies": []
        });
        let mut unwind_meta = structural_meta();
        unwind_meta.ensures.clear();
        unwind_meta.exits = Some("unwind".into());
        let v_pub = try_verify_structural_rust_function(&uw_fn, "pub_uw", &unwind_meta, &default_engine)
            .unwrap()
            .unwrap();
        assert_eq!(v_pub.proof_status, ProofStatus::Conditional);
        assert!(v_pub
            .active_boundaries
            .iter()
            .any(|b| b.boundary_id == "mir-exits-unwind-cleanup-only"));
        assert!(v_pub
            .active_boundaries
            .iter()
            .any(|b| b.boundary_id == "public-api-unwind-cleanup-only"));

        uw_fn.mir_safety["is_public_api"] = json!(false);
        let v_priv = try_verify_structural_rust_function(&uw_fn, "priv_uw", &unwind_meta, &default_engine)
            .unwrap()
            .unwrap();
        assert!(v_priv
            .active_boundaries
            .iter()
            .any(|b| b.boundary_id == "mir-exits-unwind-cleanup-only"));
        assert!(!v_priv
            .active_boundaries
            .iter()
            .any(|b| b.boundary_id == "public-api-unwind-cleanup-only"));

        // 2. Anti-masking warnings: informational by default (keeps Proved), fail-closed when enabled.
        let mut mask_fn = dummy_fn();
        mask_fn.mir_safety = json!({
            "has_unsafe_block": false,
            "block_count": 3,
            "has_normal_return": true,
            "asserts": [],
            "non_exhaustive_unreachables": [],
            "callees": [],
            "normal_drops": [],
            "inline_asm_blocks": [],
            "other_terminators": [],
            "closures": [],
            "coroutine_bodies": [],
            "anti_masking_warnings": ["bb2: Result-returning function discards None from `core::slice::get` inside a loop"]
        });
        let v_mask_info = try_verify_structural_rust_function(&mask_fn, "mask_info", &structural_meta(), &default_engine)
            .unwrap()
            .unwrap();
        assert_eq!(v_mask_info.proof_status, ProofStatus::Proved);
        assert!(v_mask_info
            .diagnostic
            .as_deref()
            .unwrap_or("")
            .contains("[anti-masking-warning:"));

        let v_mask_strict = try_verify_structural_rust_function(&mask_fn, "mask_strict", &structural_meta(), &strict_engine)
            .unwrap()
            .unwrap();
        assert_eq!(v_mask_strict.proof_status, ProofStatus::Violated);

        // 3. Error::source() completeness: informational by default, fail-closed when check_error_sources=true.
        let mut err_fn = dummy_fn();
        err_fn.mir_safety = json!({
            "has_unsafe_block": false,
            "block_count": 2,
            "has_normal_return": true,
            "asserts": [],
            "non_exhaustive_unreachables": [],
            "callees": [],
            "normal_drops": [],
            "inline_asm_blocks": [],
            "other_terminators": [],
            "closures": [],
            "coroutine_bodies": [],
            "missing_error_source_fields": ["MyError::Io::0 (std::io::Error)"]
        });
        let v_err_info = try_verify_structural_rust_function(&err_fn, "err_info", &structural_meta(), &default_engine)
            .unwrap()
            .unwrap();
        assert_eq!(v_err_info.proof_status, ProofStatus::Proved);
        assert!(v_err_info
            .diagnostic
            .as_deref()
            .unwrap_or("")
            .contains("[missing-error-source:"));

        let v_err_strict = try_verify_structural_rust_function(&err_fn, "err_strict", &structural_meta(), &strict_engine)
            .unwrap()
            .unwrap();
        assert_eq!(v_err_strict.proof_status, ProofStatus::Violated);
        assert!(v_err_strict
            .diagnostic
            .as_deref()
            .unwrap_or("")
            .contains("MyError::Io::0"));
    }
}
