//! Source-linked Tier 2 protocol fair-progress verification for Seastar's core
//! concurrency and networking protocols (`gate`, `semaphore`, `condition_variable`,
//! `rpc`, `http`), built on `contracts_verify::temporal::verify_protocol_fair_progress`
//! and dual-kernel `asynchronous/Temporal.antt` (`compose` + `propagate`).
//!
//! Strictly enforces:
//! - Every protocol is bound to live SHA-256 digests of its real Seastar header
//!   and adjacent `.contracts.hpp` sidecar (with TOCTOU checks).
//! - `progress.discharged_by_safety == false` everywhere.
//! - Omitting ANY required fairness premise produces a concrete fair Büchi lasso
//!   counterexample (proving non-vacuity and genuine fairness dependence).
//! - Never promotes conditional fair progress to unconditional `Proved`.

use crate::SeastarError;
use contracts_antt::{AnTTRunner, DualKernelVerdict};
use contracts_schema::{canonical_json_sha256, sha256_file, strict_contained_path, ProofStatus};
use contracts_verify::temporal::{
    build_protocol_progress_antt_project, verify_protocol_fair_progress, FairnessPremise,
    FiniteModel, ProtocolProgressSpec, StateId,
};
use serde_json::{json, Value};
use std::collections::BTreeSet;
use std::path::Path;

struct SeastarProtocolBinding {
    header_relpath: &'static str,
    sidecar_relpath: &'static str,
    spec: ProtocolProgressSpec,
}

fn build_seastar_protocol_bindings() -> Vec<SeastarProtocolBinding> {
    // 1. seastar::gate::close
    let gate = {
        let mut m = FiniteModel::new("seastar_gate_close", StateId(0));
        m.add_state(StateId(0), "open");
        m.add_state(StateId(1), "closing");
        m.add_state(StateId(2), "closed");
        m.add_transition(StateId(0), "enter_or_idle", StateId(0));
        m.add_transition(StateId(0), "begin_close", StateId(1));
        m.add_transition(StateId(1), "holder_busy", StateId(1));
        m.add_transition(StateId(1), "last_holder_leaves", StateId(2));
        m.mark_terminal(StateId(2));
        m.add_fairness(FairnessPremise::new(
            "gate_holders_eventually_leave",
            "Every admitted gate holder eventually executes leave() so close() drains to closed.",
            ["last_holder_leaves"],
        ));
        SeastarProtocolBinding {
            header_relpath: "include/seastar/core/gate.hh",
            sidecar_relpath: "include/seastar/core/gate.hh.contracts.hpp",
            spec: ProtocolProgressSpec {
                protocol_id: "seastar::gate::close".into(),
                model: m,
                trigger_states: BTreeSet::from([StateId(1)]),
                target_states: BTreeSet::from([StateId(2)]),
                required_fairness_premises: vec!["gate_holders_eventually_leave".into()],
            },
        }
    };

    // 2. seastar::semaphore::wait
    let semaphore = {
        let mut m = FiniteModel::new("seastar_semaphore_wait", StateId(0));
        m.add_state(StateId(0), "idle");
        m.add_state(StateId(1), "waiting");
        m.add_state(StateId(2), "signaled");
        m.add_state(StateId(3), "acquired");
        m.add_transition(StateId(0), "idle", StateId(0));
        m.add_transition(StateId(0), "enqueue_waiter", StateId(1));
        m.add_transition(StateId(1), "waiter_blocked", StateId(1));
        m.add_transition(StateId(1), "signal_units", StateId(2));
        m.add_transition(StateId(2), "reactor_busy", StateId(2));
        m.add_transition(StateId(2), "poll_runnable", StateId(3));
        m.mark_terminal(StateId(3));
        m.add_fairness(FairnessPremise::new(
            "units_eventually_signaled",
            "Semaphore units are eventually signaled or broken so queued waiters unblock.",
            ["signal_units"],
        ));
        m.add_fairness(FairnessPremise::new(
            "runnable_eventually_polled",
            "Cooperative shard reactor eventually polls runnable continuations.",
            ["poll_runnable"],
        ));
        SeastarProtocolBinding {
            header_relpath: "include/seastar/core/semaphore.hh",
            sidecar_relpath: "include/seastar/core/semaphore.hh.contracts.hpp",
            spec: ProtocolProgressSpec {
                protocol_id: "seastar::semaphore::wait".into(),
                model: m,
                trigger_states: BTreeSet::from([StateId(1)]),
                target_states: BTreeSet::from([StateId(3)]),
                required_fairness_premises: vec![
                    "units_eventually_signaled".into(),
                    "runnable_eventually_polled".into(),
                ],
            },
        }
    };

    // 3. seastar::condition_variable::wait
    let cv = {
        let mut m = FiniteModel::new("seastar_condition_variable_wait", StateId(0));
        m.add_state(StateId(0), "idle");
        m.add_state(StateId(1), "waiting");
        m.add_state(StateId(2), "notified");
        m.add_state(StateId(3), "resumed");
        m.add_transition(StateId(0), "idle", StateId(0));
        m.add_transition(StateId(0), "cv_wait", StateId(1));
        m.add_transition(StateId(1), "cv_blocked", StateId(1));
        m.add_transition(StateId(1), "cv_signal_or_break", StateId(2));
        m.add_transition(StateId(2), "reactor_busy", StateId(2));
        m.add_transition(StateId(2), "poll_runnable", StateId(3));
        m.mark_terminal(StateId(3));
        m.add_fairness(FairnessPremise::new(
            "cv_eventually_signaled_or_broken",
            "Condition variable is eventually signaled, broadcast, or broken.",
            ["cv_signal_or_break"],
        ));
        m.add_fairness(FairnessPremise::new(
            "runnable_eventually_polled",
            "Cooperative shard reactor eventually polls runnable continuations.",
            ["poll_runnable"],
        ));
        SeastarProtocolBinding {
            header_relpath: "include/seastar/core/condition-variable.hh",
            sidecar_relpath: "include/seastar/core/condition-variable.hh.contracts.hpp",
            spec: ProtocolProgressSpec {
                protocol_id: "seastar::condition_variable::wait".into(),
                model: m,
                trigger_states: BTreeSet::from([StateId(1)]),
                target_states: BTreeSet::from([StateId(3)]),
                required_fairness_premises: vec![
                    "cv_eventually_signaled_or_broken".into(),
                    "runnable_eventually_polled".into(),
                ],
            },
        }
    };

    // 4. seastar::rpc::client_call
    let rpc = {
        let mut m = FiniteModel::new("seastar_rpc_client_call", StateId(0));
        m.add_state(StateId(0), "ready");
        m.add_state(StateId(1), "inflight");
        m.add_state(StateId(2), "response_ready");
        m.add_state(StateId(3), "completed");
        m.add_transition(StateId(0), "idle", StateId(0));
        m.add_transition(StateId(0), "send_request", StateId(1));
        m.add_transition(StateId(1), "awaiting_wire", StateId(1));
        m.add_transition(StateId(1), "reply_or_timeout", StateId(2));
        m.add_transition(StateId(2), "reactor_busy", StateId(2));
        m.add_transition(StateId(2), "poll_runnable", StateId(3));
        m.mark_terminal(StateId(3));
        m.add_fairness(FairnessPremise::new(
            "transport_delivers_or_timer_fires",
            "RPC transport eventually delivers a reply/abort or the call timeout timer fires.",
            ["reply_or_timeout"],
        ));
        m.add_fairness(FairnessPremise::new(
            "runnable_eventually_polled",
            "Cooperative shard reactor eventually polls runnable continuations.",
            ["poll_runnable"],
        ));
        SeastarProtocolBinding {
            header_relpath: "include/seastar/rpc/rpc.hh",
            sidecar_relpath: "include/seastar/rpc/rpc.hh.contracts.hpp",
            spec: ProtocolProgressSpec {
                protocol_id: "seastar::rpc::client_call".into(),
                model: m,
                trigger_states: BTreeSet::from([StateId(1)]),
                target_states: BTreeSet::from([StateId(3)]),
                required_fairness_premises: vec![
                    "transport_delivers_or_timer_fires".into(),
                    "runnable_eventually_polled".into(),
                ],
            },
        }
    };

    // 5. seastar::http::reply_flush
    let http = {
        let mut m = FiniteModel::new("seastar_http_reply_flush", StateId(0));
        m.add_state(StateId(0), "parsing");
        m.add_state(StateId(1), "dispatching");
        m.add_state(StateId(2), "flushing");
        m.add_state(StateId(3), "done");
        m.add_transition(StateId(0), "idle", StateId(0));
        m.add_transition(StateId(0), "route_request", StateId(1));
        m.add_transition(StateId(1), "handler_running", StateId(1));
        m.add_transition(StateId(1), "handler_resolves", StateId(2));
        m.add_transition(StateId(2), "socket_backpressure", StateId(2));
        m.add_transition(StateId(2), "socket_drains", StateId(3));
        m.mark_terminal(StateId(3));
        m.add_fairness(FairnessPremise::new(
            "handler_eventually_resolves",
            "Dispatched HTTP handler future eventually resolves or fails.",
            ["handler_resolves"],
        ));
        m.add_fairness(FairnessPremise::new(
            "socket_eventually_drains",
            "Output stream socket eventually drains or closes with I/O error.",
            ["socket_drains"],
        ));
        SeastarProtocolBinding {
            header_relpath: "include/seastar/http/httpd.hh",
            sidecar_relpath: "include/seastar/http/httpd.hh.contracts.hpp",
            spec: ProtocolProgressSpec {
                protocol_id: "seastar::http::reply_flush".into(),
                model: m,
                trigger_states: BTreeSet::from([StateId(1)]),
                target_states: BTreeSet::from([StateId(3)]),
                required_fairness_premises: vec![
                    "handler_eventually_resolves".into(),
                    "socket_eventually_drains".into(),
                ],
            },
        }
    };

    vec![gate, semaphore, cv, rpc, http]
}

/// Verify all 5 source-linked Seastar Tier 2 async/concurrency protocols with
/// fair Büchi lasso omission counterexamples and dual-kernel `asynchronous/Temporal.antt`.
pub(crate) fn verify(seastar_root: &Path, runner: &AnTTRunner) -> Result<Value, SeastarError> {
    let bindings = build_seastar_protocol_bindings();
    let mut verifications = Vec::with_capacity(bindings.len());
    let mut protocol_records = Vec::with_capacity(bindings.len());
    let mut pre_digests = Vec::with_capacity(bindings.len());

    for b in &bindings {
        let header_path = strict_contained_path(seastar_root, b.header_relpath)?;
        let sidecar_path = strict_contained_path(seastar_root, b.sidecar_relpath)?;
        let header_sha = sha256_file(&header_path)?;
        let sidecar_sha = sha256_file(&sidecar_path)?;
        pre_digests.push((header_path, header_sha.clone(), sidecar_path, sidecar_sha.clone()));

        let v = verify_protocol_fair_progress(&b.spec)
            .map_err(|e| SeastarError::FullVerify(format!("Tier 2 protocol progress failed: {e}")))?;
        if v.status != ProofStatus::Conditional || v.progress.discharged_by_safety {
            return Err(SeastarError::FullVerify(format!(
                "Tier 2 protocol `{}` violated conditional/discharged_by_safety invariant",
                v.protocol_id
            )));
        }
        protocol_records.push(json!({
            "protocol_id": v.protocol_id,
            "header_relpath": b.header_relpath,
            "header_sha256": header_sha,
            "sidecar_relpath": b.sidecar_relpath,
            "sidecar_sha256": sidecar_sha,
            "status": v.status,
            "discharged_by_safety": v.progress.discharged_by_safety,
            "active_premises": v.positive_report.active_premises,
            "omission_counterexample_count": v.omission_counterexamples.len(),
            "omission_counterexamples": v.omission_counterexamples,
            "verification_sha256": v.verification_sha256,
        }));
        verifications.push(v);
    }

    let project = build_protocol_progress_antt_project("seastar_protocol_progress", &verifications)
        .map_err(|e| SeastarError::FullVerify(e.to_string()))?;
    let expected_theorems = verifications.len() * 2;
    let receipt = runner.verify_project(&project)?;
    receipt.verify_integrity()?;
    if receipt.verdict != DualKernelVerdict::Passed
        || receipt.tools.antt_sha256 != crate::ANTT_SHA256
        || receipt.tools.antt_core_sha256 != crate::ANTT_CORE_SHA256
        || receipt.dual_kernel.shown_theorems != project.shown_theorems
        || receipt.dual_kernel.axioms_none_count != expected_theorems
        || receipt.allow_axioms_used
        || receipt.allow_holes_used
    {
        return Err(SeastarError::FullVerify(format!(
            "Tier 2 protocol progress dual-kernel AnTT failed (verdict={:?}, axioms_none={}/{expected_theorems}): {:?}",
            receipt.verdict, receipt.dual_kernel.axioms_none_count, receipt.elaboration
        )));
    }

    // TOCTOU check on all 5 real Seastar headers & sidecars.
    for (header_path, header_sha, sidecar_path, sidecar_sha) in &pre_digests {
        if sha256_file(header_path)? != *header_sha || sha256_file(sidecar_path)? != *sidecar_sha {
            return Err(SeastarError::FullVerify(
                "Seastar protocol header or sidecar changed during Tier 2 progress verification"
                    .into(),
            ));
        }
    }

    let total_omissions: usize = verifications
        .iter()
        .map(|v| v.omission_counterexamples.len())
        .sum();
    let mut report = json!({
        "schema_version": 1,
        "kind": "seastar-tier2-protocol-progress-report",
        "status": "conditional",
        "unconditional_proved": false,
        "progress_discharged_by_safety": false,
        "protocol_count": verifications.len(),
        "omission_counterexample_total": total_omissions,
        "protocols": protocol_records,
        "antt_receipt": receipt,
    });
    let fingerprint = canonical_json_sha256(&report)?;
    report["fingerprint"] = json!(fingerprint);
    Ok(report)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn all_five_seastar_protocols_pass_fair_progress_and_omission_checks() {
        let bindings = build_seastar_protocol_bindings();
        assert_eq!(bindings.len(), 5);
        let mut total_omissions = 0usize;
        for b in &bindings {
            let v = verify_protocol_fair_progress(&b.spec).unwrap();
            assert_eq!(v.status, ProofStatus::Conditional);
            assert!(!v.progress.discharged_by_safety);
            assert_eq!(
                v.omission_counterexamples.len(),
                b.spec.required_fairness_premises.len()
            );
            total_omissions += v.omission_counterexamples.len();
        }
        assert_eq!(total_omissions, 9);
    }

    #[test]
    fn real_seastar_protocol_progress_dual_kernel() {
        if std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_none() {
            return;
        }
        let root = std::path::PathBuf::from(std::env::var_os("SEASTAR_ROOT").unwrap())
            .canonicalize()
            .unwrap();
        let runner = AnTTRunner::discover().unwrap();
        let report = verify(&root, &runner).unwrap();
        assert_eq!(report["status"], json!("conditional"));
        assert_eq!(report["unconditional_proved"], json!(false));
        assert_eq!(report["progress_discharged_by_safety"], json!(false));
        assert_eq!(report["protocol_count"], json!(5));
        assert_eq!(report["omission_counterexample_total"], json!(9));
        assert_eq!(
            report["antt_receipt"]["dual_kernel"]["axioms_none_count"],
            json!(10)
        );
    }
}
