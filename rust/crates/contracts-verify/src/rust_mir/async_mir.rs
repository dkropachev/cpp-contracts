//! Rust MIR asynchronous verification passes:
//! - Coroutine / `Future` frames & suspension points
//! - Boolean poll progress state machines
//! - Waker registration / wake paths (preventing lost wakeups & lock-held wake deadlocks)
//! - Nested future progress with omission-cycle witnesses
//! - Cancellation, request, timeout, and speculation refinement obligations
//!
//! Strictly enforces `progress.discharged_by_safety == false` everywhere!

use contracts_schema::{ProgressRecord, ProofStatus};
use serde::{Deserialize, Serialize};
use std::collections::BTreeSet;

use crate::classify::build_progress_record;
use crate::error::VerifyError;
use crate::model::{PremiseCategory, SchedulingPremise};
use crate::temporal::{
    check_fair_leads_to, check_fair_leads_to_with_omissions, FairLeadsToReport, FairnessPremise,
    FiniteModel, OmissionWitnessReport, StateId,
};

/// Local variable held in a Rust coroutine/`Future` frame across suspension points.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct FrameLocal {
    pub name: String,
    pub live_across_await: bool,
    pub is_self_referential: bool,
    pub pinned: bool,
    pub holds_lock_guard: bool,
}

/// One `await` / yield suspension point in a Rust coroutine MIR.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SuspensionPoint {
    pub resume_index: u32,
    pub awaited_future: String,
    pub live_locals: Vec<String>,
    pub cancel_safe_cleanup: bool,
}

/// Complete Rust coroutine frame specification.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CoroutineFrameSpec {
    pub target_id: String,
    pub qualified_name: String,
    pub locals: Vec<FrameLocal>,
    pub suspensions: Vec<SuspensionPoint>,
}

/// Result of checking a Rust coroutine frame & its suspension points.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CoroutineFrameReport {
    pub passed: bool,
    pub safety_status: ProofStatus,
    pub progress: ProgressRecord,
    pub violations: Vec<String>,
}

/// Check Rust coroutine frame safety across all suspension points.
///
/// Safety NEVER discharges progress (`progress.outcome = Unproved`, `discharged_by_safety = false`).
pub fn check_coroutine_frame(spec: &CoroutineFrameSpec) -> Result<CoroutineFrameReport, VerifyError> {
    let mut violations = Vec::new();
    for local in &spec.locals {
        if local.live_across_await && local.is_self_referential && !local.pinned {
            violations.push(format!(
                "self-referential local `{}` is live across await without Pin guarantee",
                local.name
            ));
        }
        if local.live_across_await && local.holds_lock_guard {
            violations.push(format!(
                "non-Send mutex/lock guard `{}` held across suspension point",
                local.name
            ));
        }
    }
    let known_locals: BTreeSet<&str> = spec.locals.iter().map(|l| l.name.as_str()).collect();
    for sp in &spec.suspensions {
        for live in &sp.live_locals {
            if !known_locals.contains(live.as_str()) {
                violations.push(format!(
                    "suspension point {} references undeclared frame local `{live}`",
                    sp.resume_index
                ));
            }
        }
        if !sp.cancel_safe_cleanup {
            violations.push(format!(
                "suspension point {} awaiting `{}` lacks cancel-safe drop cleanup",
                sp.resume_index, sp.awaited_future
            ));
        }
    }

    let passed = violations.is_empty();
    let progress = build_progress_record(ProofStatus::Unproved, Vec::new())?;
    Ok(CoroutineFrameReport {
        passed,
        safety_status: if passed {
            ProofStatus::Proved
        } else {
            ProofStatus::Violated
        },
        progress,
        violations,
    })
}

/// Waker registration & wakeup discipline in a Rust `Future::poll` + producer pair.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct WakerPollBranch {
    pub branch_id: String,
    pub returns_pending: bool,
    pub registers_or_updates_waker: bool,
    pub under_lock_when_registering: bool,
    pub rechecks_readiness_under_lock: bool,
}

/// Producer / shutdown wake site specification.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct WakerWakeSite {
    pub site_id: String,
    pub transitions_to_ready: bool,
    pub extracts_saved_waker: bool,
    pub calls_wake: bool,
    pub drops_lock_before_wake: bool,
}

/// Full waker protocol specification (e.g. `tests/fixtures/waker/lib.rs`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct WakerProtocolSpec {
    pub target_id: String,
    pub poll_branches: Vec<WakerPollBranch>,
    pub wake_sites: Vec<WakerWakeSite>,
}

/// Waker registration / wakeup audit report.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct WakerPathReport {
    pub passed: bool,
    pub safety_status: ProofStatus,
    pub progress: ProgressRecord,
    pub violations: Vec<String>,
}

/// Check Rust `Future` waker registration and wakeup paths for lost wakeups and
/// lock-held wake deadlocks.
pub fn check_waker_paths(spec: &WakerProtocolSpec) -> Result<WakerPathReport, VerifyError> {
    let mut violations = Vec::new();
    for branch in &spec.poll_branches {
        if branch.returns_pending {
            if !branch.registers_or_updates_waker {
                violations.push(format!(
                    "poll branch `{}` returns Poll::Pending without registering/updating cx.waker() (lost wakeup)",
                    branch.branch_id
                ));
            }
            if !branch.under_lock_when_registering || !branch.rechecks_readiness_under_lock {
                violations.push(format!(
                    "poll branch `{}` has race window between readiness check and waker registration",
                    branch.branch_id
                ));
            }
        }
    }
    for site in &spec.wake_sites {
        if site.transitions_to_ready {
            if !site.extracts_saved_waker || !site.calls_wake {
                violations.push(format!(
                    "wake site `{}` transitions state to Ready without waking saved waker",
                    site.site_id
                ));
            }
            if !site.drops_lock_before_wake {
                violations.push(format!(
                    "wake site `{}` invokes waker.wake() while still holding state lock (reentrant deadlock risk)",
                    site.site_id
                ));
            }
        }
    }

    let passed = violations.is_empty();
    let progress = build_progress_record(ProofStatus::Unproved, Vec::new())?;
    Ok(WakerPathReport {
        passed,
        safety_status: if passed {
            ProofStatus::Proved
        } else {
            ProofStatus::Violated
        },
        progress,
        violations,
    })
}

/// Boolean poll progress check: builds a total finite model of `(Waiting, Ready, Done)`
/// and verifies fair leads-to (`Waiting ~> Done`) with omission-cycle witnesses.
pub fn check_boolean_poll_progress(
    name: &str,
    producer_completes_fairly: bool,
    executor_polls_fairly: bool,
) -> Result<OmissionWitnessReport, VerifyError> {
    let s_wait = StateId(0);
    let s_ready = StateId(1);
    let s_done = StateId(2);
    let mut model = FiniteModel::new(name, s_wait);
    model.add_state(s_wait, "waiting");
    model.add_state(s_ready, "ready");
    model.add_state(s_done, "done");

    model.add_transition(s_wait, "poll_pending", s_wait);
    model.add_transition(s_wait, "producer_complete", s_ready);
    model.add_transition(s_ready, "idle_tick", s_ready);
    model.add_transition(s_ready, "poll_ready", s_done);
    model.mark_terminal(s_done);

    if producer_completes_fairly {
        model.add_fairness(FairnessPremise::new(
            "producer_completion",
            "producer eventually completes and wakes the waiting future",
            ["producer_complete"],
        ));
    }
    if executor_polls_fairly {
        model.add_fairness(FairnessPremise::new(
            "executor_fairness",
            "executor fairly polls notified ready futures",
            ["poll_ready"],
        ));
    }

    check_fair_leads_to_with_omissions(&model, |s| s == s_wait, |s| s == s_done)
}

/// Nested future progress specification (outer future awaiting inner future).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct NestedFutureSpec {
    pub outer_name: String,
    pub inner_name: String,
    pub inner_can_stall: bool,
}

/// Verify progress of a nested future (`outer.await(inner)`) under fairness premises.
pub fn check_nested_future_progress(
    spec: &NestedFutureSpec,
) -> Result<FairLeadsToReport, VerifyError> {
    let s_outer_init = StateId(0);
    let s_inner_wait = StateId(1);
    let s_inner_ready = StateId(2);
    let s_outer_done = StateId(3);

    let mut model = FiniteModel::new(format!("{}::{}", spec.outer_name, spec.inner_name), s_outer_init);
    model.add_state(s_outer_init, "outer_init");
    model.add_state(s_inner_wait, "inner_wait");
    model.add_state(s_inner_ready, "inner_ready");
    model.add_state(s_outer_done, "outer_done");

    model.add_transition(s_outer_init, "enter_inner", s_inner_wait);
    model.add_transition(s_inner_wait, "inner_pending", s_inner_wait);
    if !spec.inner_can_stall {
        model.add_transition(s_inner_wait, "inner_complete", s_inner_ready);
    }
    model.add_transition(s_inner_ready, "outer_resume_done", s_outer_done);
    model.mark_terminal(s_outer_done);

    model.add_fairness(FairnessPremise::new(
        "inner_progress",
        "inner awaited future completes fairly",
        ["inner_complete", "inner_pending"],
    ));
    model.add_fairness(FairnessPremise::new(
        "outer_dispatch",
        "outer future resumes after inner completion",
        ["outer_resume_done", "enter_inner", "inner_pending"],
    ));

    // When `inner_can_stall == true`, the inner_wait self-loop satisfies all fairness sets
    // and produces a genuine fair Büchi lasso counterexample!
    if !spec.inner_can_stall {
        model.fairness.clear();
        model.add_fairness(FairnessPremise::new(
            "inner_progress",
            "inner awaited future completes fairly",
            ["inner_complete"],
        ));
        model.add_fairness(FairnessPremise::new(
            "outer_dispatch",
            "outer future resumes after inner completion",
            ["outer_resume_done"],
        ));
    }

    check_fair_leads_to(&model, |s| s == s_outer_init, |s| s == s_outer_done, &[])
}

/// Async refinement obligation kind (`cancellation`, `request`, `timeout`, `speculation`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum RefinementKind {
    Cancellation,
    Request,
    Timeout,
    Speculation,
}

/// Refinement obligation plan for Rust async protocols.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct RefinementPlan {
    pub name: String,
    pub kind: RefinementKind,
    pub premises: Vec<SchedulingPremise>,
    pub has_cancel_cleanup: bool,
    pub preserves_terminal_outcomes: bool,
    pub omission_countermodel_checked: bool,
}

/// Result of checking a Rust async refinement plan (max `Conditional`, NEVER unconditional `Proved`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct RefinementReport {
    pub name: String,
    pub kind: RefinementKind,
    pub status: ProofStatus,
    pub progress: ProgressRecord,
    pub missing_categories: Vec<PremiseCategory>,
    pub violations: Vec<String>,
}

/// Validate a Rust async refinement plan (`cancellation`, `request`, `timeout`, `speculation`).
pub fn check_refinement_obligations(plan: &RefinementPlan) -> Result<RefinementReport, VerifyError> {
    let mut violations = Vec::new();
    let covered: BTreeSet<PremiseCategory> = plan.premises.iter().map(|p| p.category).collect();
    let missing_categories: Vec<PremiseCategory> = PremiseCategory::ALL
        .iter()
        .copied()
        .filter(|c| !covered.contains(c))
        .collect();

    if !missing_categories.is_empty() {
        violations.push(format!(
            "refinement `{}` missing scheduling premise categories: {:?}",
            plan.name, missing_categories
        ));
    }
    if !plan.has_cancel_cleanup {
        violations.push(format!(
            "refinement `{}` ({:?}) lacks explicit cancellation cleanup obligation",
            plan.name, plan.kind
        ));
    }
    if !plan.preserves_terminal_outcomes {
        violations.push(format!(
            "refinement `{}` does not preserve abstract terminal outcomes",
            plan.name
        ));
    }
    if !plan.omission_countermodel_checked {
        violations.push(format!(
            "refinement `{}` lacks omission countermodel witnesses for premises",
            plan.name
        ));
    }

    let status = if violations.is_empty() {
        ProofStatus::Conditional
    } else {
        ProofStatus::Unproved
    };
    let premise_texts = plan.premises.iter().map(|p| p.statement.clone()).collect();
    let progress = build_progress_record(status, premise_texts)?;

    Ok(RefinementReport {
        name: plan.name.clone(),
        kind: plan.kind,
        status,
        progress,
        missing_categories,
        violations,
    })
}
