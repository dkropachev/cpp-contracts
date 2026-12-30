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

    // 6. seastar::abort_source::request_abort
    let abort_source = {
        let mut m = FiniteModel::new("seastar_abort_source_dispatch", StateId(0));
        m.add_state(StateId(0), "armed");
        m.add_state(StateId(1), "aborted_pending");
        m.add_state(StateId(2), "notified");
        m.add_transition(StateId(0), "idle", StateId(0));
        m.add_transition(StateId(0), "request_abort", StateId(1));
        m.add_transition(StateId(1), "dispatch_blocked", StateId(1));
        m.add_transition(StateId(1), "invoke_subscribers", StateId(2));
        m.mark_terminal(StateId(2));
        m.add_fairness(FairnessPremise::new(
            "subscribers_eventually_dispatched",
            "Abort subscribers run to completion without reentrant deadlock.",
            ["invoke_subscribers"],
        ));
        SeastarProtocolBinding {
            header_relpath: "include/seastar/core/abort_source.hh",
            sidecar_relpath: "include/seastar/core/abort_source.hh.contracts.hpp",
            spec: ProtocolProgressSpec {
                protocol_id: "seastar::abort_source::request_abort".into(),
                model: m,
                trigger_states: BTreeSet::from([StateId(1)]),
                target_states: BTreeSet::from([StateId(2)]),
                required_fairness_premises: vec!["subscribers_eventually_dispatched".into()],
            },
        }
    };

    // 7. seastar::sharded::stop
    let sharded = {
        let mut m = FiniteModel::new("seastar_sharded_stop", StateId(0));
        m.add_state(StateId(0), "running");
        m.add_state(StateId(1), "stopping_shards");
        m.add_state(StateId(2), "joining_remote");
        m.add_state(StateId(3), "stopped");
        m.add_transition(StateId(0), "idle", StateId(0));
        m.add_transition(StateId(0), "begin_stop", StateId(1));
        m.add_transition(StateId(1), "shard_stopping", StateId(1));
        m.add_transition(StateId(1), "all_shards_stopped", StateId(2));
        m.add_transition(StateId(2), "await_smp_reply", StateId(2));
        m.add_transition(StateId(2), "smp_replies_delivered", StateId(3));
        m.mark_terminal(StateId(3));
        m.add_fairness(FairnessPremise::new(
            "shard_stop_eventually_resolves",
            "Each shard service's stop() future eventually resolves.",
            ["all_shards_stopped"],
        ));
        m.add_fairness(FairnessPremise::new(
            "smp_replies_eventually_delivered",
            "Cross-shard SMP reply queues are eventually drained by the owner shard.",
            ["smp_replies_delivered"],
        ));
        SeastarProtocolBinding {
            header_relpath: "include/seastar/core/sharded.hh",
            sidecar_relpath: "include/seastar/core/sharded.hh.contracts.hpp",
            spec: ProtocolProgressSpec {
                protocol_id: "seastar::sharded::stop".into(),
                model: m,
                trigger_states: BTreeSet::from([StateId(1)]),
                target_states: BTreeSet::from([StateId(3)]),
                required_fairness_premises: vec![
                    "shard_stop_eventually_resolves".into(),
                    "smp_replies_eventually_delivered".into(),
                ],
            },
        }
    };

    // 8. seastar::smp::submit_to
    let smp = {
        let mut m = FiniteModel::new("seastar_smp_submit_to", StateId(0));
        m.add_state(StateId(0), "idle");
        m.add_state(StateId(1), "enqueued_tx");
        m.add_state(StateId(2), "executed_rx");
        m.add_state(StateId(3), "completed");
        m.add_transition(StateId(0), "idle", StateId(0));
        m.add_transition(StateId(0), "enqueue_work_item", StateId(1));
        m.add_transition(StateId(1), "rx_queue_busy", StateId(1));
        m.add_transition(StateId(1), "remote_shard_polls", StateId(2));
        m.add_transition(StateId(2), "tx_reply_busy", StateId(2));
        m.add_transition(StateId(2), "caller_shard_polls_reply", StateId(3));
        m.mark_terminal(StateId(3));
        m.add_fairness(FairnessPremise::new(
            "remote_shard_eventually_polls",
            "Target shard reactor eventually polls incoming SMP work items.",
            ["remote_shard_polls"],
        ));
        m.add_fairness(FairnessPremise::new(
            "caller_shard_eventually_polls_reply",
            "Originating shard reactor eventually polls SMP completion replies.",
            ["caller_shard_polls_reply"],
        ));
        SeastarProtocolBinding {
            header_relpath: "include/seastar/core/smp.hh",
            sidecar_relpath: "include/seastar/core/smp.hh.contracts.hpp",
            spec: ProtocolProgressSpec {
                protocol_id: "seastar::smp::submit_to".into(),
                model: m,
                trigger_states: BTreeSet::from([StateId(1)]),
                target_states: BTreeSet::from([StateId(3)]),
                required_fairness_premises: vec![
                    "remote_shard_eventually_polls".into(),
                    "caller_shard_eventually_polls_reply".into(),
                ],
            },
        }
    };

    // 9. seastar::io_queue::queue_request
    let io_queue = {
        let mut m = FiniteModel::new("seastar_io_queue_request", StateId(0));
        m.add_state(StateId(0), "idle");
        m.add_state(StateId(1), "queued");
        m.add_state(StateId(2), "dispatched");
        m.add_state(StateId(3), "completed");
        m.add_transition(StateId(0), "idle", StateId(0));
        m.add_transition(StateId(0), "submit_io", StateId(1));
        m.add_transition(StateId(1), "fair_queue_waiting", StateId(1));
        m.add_transition(StateId(1), "dispatch_to_kernel", StateId(2));
        m.add_transition(StateId(2), "kernel_inflight", StateId(2));
        m.add_transition(StateId(2), "kernel_cqe_completes", StateId(3));
        m.mark_terminal(StateId(3));
        m.add_fairness(FairnessPremise::new(
            "fair_queue_eventually_dispatches",
            "IO fair queue eventually grants capacity to queued requests.",
            ["dispatch_to_kernel"],
        ));
        m.add_fairness(FairnessPremise::new(
            "kernel_io_eventually_completes",
            "Kernel AIO / io_uring eventually posts a completion event or error.",
            ["kernel_cqe_completes"],
        ));
        SeastarProtocolBinding {
            header_relpath: "include/seastar/core/io_queue.hh",
            sidecar_relpath: "include/seastar/core/io_queue.hh.contracts.hpp",
            spec: ProtocolProgressSpec {
                protocol_id: "seastar::io_queue::queue_request".into(),
                model: m,
                trigger_states: BTreeSet::from([StateId(1)]),
                target_states: BTreeSet::from([StateId(3)]),
                required_fairness_premises: vec![
                    "fair_queue_eventually_dispatches".into(),
                    "kernel_io_eventually_completes".into(),
                ],
            },
        }
    };

    // 10. seastar::tls::session_handshake
    let tls = {
        let mut m = FiniteModel::new("seastar_tls_session_handshake", StateId(0));
        m.add_state(StateId(0), "init");
        m.add_state(StateId(1), "handshaking");
        m.add_state(StateId(2), "established_or_closed");
        m.add_transition(StateId(0), "idle", StateId(0));
        m.add_transition(StateId(0), "start_handshake", StateId(1));
        m.add_transition(StateId(1), "awaiting_peer_record", StateId(1));
        m.add_transition(StateId(1), "peer_completes_or_closes", StateId(2));
        m.mark_terminal(StateId(2));
        m.add_fairness(FairnessPremise::new(
            "tls_peer_eventually_progresses_or_closes",
            "Remote TLS peer eventually completes handshake records or closes/times out.",
            ["peer_completes_or_closes"],
        ));
        SeastarProtocolBinding {
            header_relpath: "include/seastar/net/tls.hh",
            sidecar_relpath: "include/seastar/net/tls.hh.contracts.hpp",
            spec: ProtocolProgressSpec {
                protocol_id: "seastar::tls::session_handshake".into(),
                model: m,
                trigger_states: BTreeSet::from([StateId(1)]),
                target_states: BTreeSet::from([StateId(2)]),
                required_fairness_premises: vec![
                    "tls_peer_eventually_progresses_or_closes".into(),
                ],
            },
        }
    };

    // 11. seastar::websocket::connection_frame
    let ws = {
        let mut m = FiniteModel::new("seastar_websocket_connection_frame", StateId(0));
        m.add_state(StateId(0), "open");
        m.add_state(StateId(1), "reading_frame");
        m.add_state(StateId(2), "handling_frame");
        m.add_state(StateId(3), "frame_done");
        m.add_transition(StateId(0), "idle", StateId(0));
        m.add_transition(StateId(0), "begin_read", StateId(1));
        m.add_transition(StateId(1), "socket_waiting", StateId(1));
        m.add_transition(StateId(1), "frame_or_eof_arrives", StateId(2));
        m.add_transition(StateId(2), "handler_busy", StateId(2));
        m.add_transition(StateId(2), "handler_completes", StateId(3));
        m.mark_terminal(StateId(3));
        m.add_fairness(FairnessPremise::new(
            "ws_peer_sends_or_closes",
            "WebSocket peer eventually delivers a frame or closes the stream.",
            ["frame_or_eof_arrives"],
        ));
        m.add_fairness(FairnessPremise::new(
            "ws_handler_eventually_completes",
            "Registered WebSocket frame handler eventually completes or fails.",
            ["handler_completes"],
        ));
        SeastarProtocolBinding {
            header_relpath: "include/seastar/websocket/server.hh",
            sidecar_relpath: "include/seastar/websocket/server.hh.contracts.hpp",
            spec: ProtocolProgressSpec {
                protocol_id: "seastar::websocket::connection_frame".into(),
                model: m,
                trigger_states: BTreeSet::from([StateId(1)]),
                target_states: BTreeSet::from([StateId(3)]),
                required_fairness_premises: vec![
                    "ws_peer_sends_or_closes".into(),
                    "ws_handler_eventually_completes".into(),
                ],
            },
        }
    };

    vec![
        gate,
        semaphore,
        cv,
        rpc,
        http,
        abort_source,
        sharded,
        smp,
        io_queue,
        tls,
        ws,
    ]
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
    fn all_eleven_seastar_protocols_pass_fair_progress_and_omission_checks() {
        let bindings = build_seastar_protocol_bindings();
        assert_eq!(bindings.len(), 11);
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
        assert_eq!(total_omissions, 19);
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
        assert_eq!(report["protocol_count"], json!(11));
        assert_eq!(report["omission_counterexample_total"], json!(19));
        assert_eq!(
            report["antt_receipt"]["dual_kernel"]["axioms_none_count"],
            json!(22)
        );
    }
}
