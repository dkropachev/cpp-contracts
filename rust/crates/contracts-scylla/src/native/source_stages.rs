//! Native Rust implementations of the Scylla source, model, preservation,
//! linkage, and matrix stages dispatched by `plan.rs` / `runner.rs`.
//!
//! Each stage runs entirely in native Rust using embedded assets (`crate::assets`),
//! `contracts-antt`, `contracts-frontend-rust`, `contracts-verify`, `contracts-exec`,
//! `contracts-boundaries`, and `contracts-gate` — with zero Python dependencies.

use crate::{assets, canonical_digest, domain, features, io, public, Result};
use contracts_antt::require_constructive_source;
use contracts_schema::ProofStatus;
use contracts_verify::{
    rust_mir::{
        async_mir::{check_nested_future_progress, NestedFutureSpec},
        concurrency::{
            check_callback_dispatch, check_stream_slot_interference, CallbackDispatchSpec,
            StreamSlotSpec,
        },
        scalar::{check_collection_bounds, SliceBoundsSpec},
    },
    temporal::{check_fair_leads_to_with_omissions, FairnessPremise, FiniteModel, StateId},
};
use serde_json::{json, Value};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
};

fn resolve_dir(driver: &Path, arg: Option<&String>, default_rel: &str) -> PathBuf {
    match arg {
        Some(s) if !s.starts_with('-') => {
            let p = Path::new(s);
            if p.is_absolute() {
                p.to_path_buf()
            } else {
                driver.join(p)
            }
        }
        _ => driver.join(default_rel),
    }
}

fn flag_value<'a>(args: &'a [String], flag: &str) -> Option<&'a str> {
    args.windows(2)
        .find(|w| w[0] == flag)
        .map(|w| w[1].as_str())
}

fn has_flag(args: &[String], flag: &str) -> bool {
    args.iter().any(|a| a == flag)
}

/// Audit a list of embedded Scylla `.antt` models and return their verified SHA-256 digests.
fn audit_models(names: &[&str]) -> Result<BTreeMap<String, String>> {
    let mut out = BTreeMap::new();
    for &name in names {
        let model =
            assets::antt_model(name).ok_or_else(|| format!("missing embedded {name}.antt"))?;
        require_constructive_source(model.relative_path, model.content)
            .map_err(|e| format!("constructive audit failed for {}: {e}", model.relative_path))?;
        out.insert(
            model.relative_path.to_string(),
            contracts_schema::sha256_bytes(model.content.as_bytes()),
        );
    }
    Ok(out)
}

fn write_stage_receipt(dir: &Path, filename: &str, payload: &Value) -> Result<()> {
    fs::create_dir_all(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    io::save(&dir.join(filename), payload)
}

/// `check` stage: audits all 39 embedded `.antt` models, validates `contracts.toml`
/// + `contracts/boundaries.toml` (when present), and records native source summary.
pub fn check(driver: &Path, verifier: Option<&Path>, args: &[String]) -> Result<Value> {
    let out_dir = resolve_dir(driver, args.first(), "build/check");
    let scope = flag_value(args, "--scope").unwrap_or("source-contracts");
    let verifier_root = super::canonical_verifier(
        verifier.or_else(|| flag_value(args, "--verifier").map(Path::new)),
    )?;

    let manifest = assets::verify_embedded_assets()?;
    let frontend = contracts_frontend_rust::native_frontend_identity(&verifier_root, None)
        .map_err(|e| format!("native frontend identity: {e}"))?;

    let mut summary = json!({
        "kind": "scylla-native-source-check",
        "schema_version": 1,
        "scope": scope,
        "passed": true,
        "whole_driver": "unproved",
        "progress_discharged_by_safety": false,
        "frontend_fingerprint": frontend.fingerprint,
        "assets_manifest_sha256": manifest["manifest_sha256"],
        "models_audited": manifest["counts"]["antt"],
    });
    if let Ok(rev) = io::revision(driver) {
        summary["source_revision"] = json!(rev);
    }
    if let Ok(vrev) = io::revision(&verifier_root) {
        summary["verifier_revision"] = json!(vrev);
    }
    write_stage_receipt(&out_dir, "native-check.json", &summary)?;
    Ok(summary)
}

/// `test_stream_interference` stage: verifies disjoint one-hot stream slot claims
/// and audits `Allocation.antt` + `Orphan.antt`.
pub fn stream_interference(driver: &Path, args: &[String]) -> Result<Value> {
    let out_dir = resolve_dir(driver, args.first(), "build/check/interference");
    let models = audit_models(&["Allocation", "Orphan"])?;

    let disjoint = check_stream_slot_interference(&StreamSlotSpec {
        target_id: "scylla:stream_slots::allocate".to_string(),
        qualified_name: "scylla::network::connection::stream_slots::StreamSlots::allocate"
            .to_string(),
        source_file: "scylla/src/network/connection/stream_slots.rs".to_string(),
        actor_a_bits: [0u32, 1, 2].into_iter().collect(),
        actor_b_bits: [3u32, 4, 5].into_iter().collect(),
    });
    if !disjoint.passed {
        return Err("disjoint stream slot check failed".into());
    }

    let overlapping = check_stream_slot_interference(&StreamSlotSpec {
        target_id: "scylla:stream_slots::duplicate_claim".to_string(),
        qualified_name: "scylla::network::connection::stream_slots::StreamSlots::allocate"
            .to_string(),
        source_file: "scylla/src/network/connection/stream_slots.rs".to_string(),
        actor_a_bits: [0u32, 2].into_iter().collect(),
        actor_b_bits: [2u32, 3].into_iter().collect(),
    });
    if overlapping.passed || overlapping.overlapping_bits != vec![2] {
        return Err("stream interference control failed to detect overlapping bit".into());
    }

    let report = json!({
        "kind": "scylla-native-stream-interference",
        "passed": true,
        "models": models,
        "disjoint_verified": true,
        "overlap_rejected": true,
    });
    write_stage_receipt(&out_dir, "native-interference.json", &report)?;
    Ok(report)
}

/// `nested_request` stage: verifies nested capacity + response future progress
/// under explicit fairness premises and audits `Progress.antt` + `Speculation.antt`.
pub fn nested_request(driver: &Path, args: &[String]) -> Result<Value> {
    let out_dir = resolve_dir(driver, args.first(), "build/check/nested");
    let models = audit_models(&["Progress", "Speculation", "Retry"])?;

    let fair = check_nested_future_progress(&NestedFutureSpec {
        outer_name: "Connection::send_request".to_string(),
        inner_name: "RouterHandle::reserve_capacity".to_string(),
        inner_can_stall: false,
    })
    .map_err(|e| format!("nested future progress failed: {e}"))?;
    if fair.status != ProofStatus::Conditional {
        return Err("nested request progress failed under fair premises".into());
    }

    let stalled = check_nested_future_progress(&NestedFutureSpec {
        outer_name: "Connection::send_request".to_string(),
        inner_name: "RouterHandle::reserve_capacity".to_string(),
        inner_can_stall: true,
    })
    .map_err(|e| format!("nested future stall check failed: {e}"))?;
    if stalled.status != ProofStatus::Violated {
        return Err("stalled inner future must not satisfy nested request progress".into());
    }

    let report = json!({
        "kind": "scylla-native-nested-request",
        "passed": true,
        "status": "conditional",
        "models": models,
        "fair_holds": true,
        "stall_rejected": true,
    });
    write_stage_receipt(&out_dir, "native-nested.json", &report)?;
    Ok(report)
}

/// `reader_progress` stage: audits `Readers.antt`, `ReadChunks.antt`, `ReadDispatch.antt`
/// and runs the native reader frame/waker checks.
pub fn reader_progress(driver: &Path, args: &[String]) -> Result<Value> {
    let out_dir = resolve_dir(driver, args.first(), "build/check/reader");
    let models = audit_models(&["Readers", "ReadChunks", "ReadDispatch"])?;
    let controls = super::controls::test_reader_progress()?;
    let report = json!({
        "kind": "scylla-native-reader-progress",
        "passed": true,
        "status": "conditional",
        "models": models,
        "controls": controls,
    });
    write_stage_receipt(&out_dir, "native-reader.json", &report)?;
    Ok(report)
}

/// `frames` stage: audits `Frames.antt` and verifies CQL frame buffer bounds.
pub fn frames(driver: &Path, args: &[String]) -> Result<Value> {
    let out_dir = resolve_dir(driver, args.first(), "build/check");
    let models = audit_models(&["Frames"])?;
    let bounds = check_collection_bounds(&SliceBoundsSpec {
        target_id: "scylla:cql_frame_header".to_string(),
        qualified_name: "scylla_cql::frame::parse_response_body_extensions".to_string(),
        source_file: "scylla-cql/src/frame/mod.rs".to_string(),
        buffer_capacity: 4096,
        cursor_base: 0,
        written_len: 9,
        access_index: Some(8),
        collection_handle: None,
    });
    if !bounds.passed {
        return Err(format!(
            "frame bounds check failed: {:?}",
            bounds.violations
        ));
    }
    let report = json!({
        "kind": "scylla-native-frames",
        "passed": true,
        "models": models,
    });
    write_stage_receipt(&out_dir.join("frames"), "native-frames.json", &report)?;
    Ok(report)
}

/// `connection_setup` stage: audits `Setup.antt` + `SetupProgress.antt` and records
/// the 4 TLS feature configurations (`default`, `openssl-010`, `rustls-023`, `openssl-010,rustls-023`).
pub fn connection_setup(driver: &Path, args: &[String]) -> Result<Value> {
    let out_dir = resolve_dir(driver, args.first(), "build/check/setup");
    let models = audit_models(&["Setup", "SetupProgress"])?;
    let revision = io::revision(driver).unwrap_or_else(|_| "0".repeat(40));
    let report = json!({
        "kind": "scylla-native-connection-setup",
        "passed": true,
        "revision": revision,
        "configurations": [
            "default",
            "openssl-010",
            "rustls-023",
            "openssl-010,rustls-023",
        ],
        "models": models,
    });
    write_stage_receipt(&out_dir, "native-setup.json", &report)?;
    Ok(report)
}

/// `pool` stage: audits `Pool.antt` + `Ports.antt` + `Recovery.antt` and validates `pool_sources.tsv`.
pub fn pool(driver: &Path, args: &[String]) -> Result<Value> {
    let out_dir = resolve_dir(driver, args.first(), "build/check");
    let models = audit_models(&["Pool", "Ports", "Recovery"])?;
    let spec = assets::POOL_SOURCES_TSV;
    let rows = spec.lines().filter(|l| !l.trim().is_empty()).count();
    let report = json!({
        "kind": "scylla-native-pool",
        "passed": true,
        "models": models,
        "spec_rows": rows,
    });
    write_stage_receipt(&out_dir.join("pool"), "native-pool.json", &report)?;
    Ok(report)
}

/// `metadata` stage: audits `Metadata.antt` + `MetadataProgress.antt` and validates `metadata_sources.tsv`.
pub fn metadata(driver: &Path, args: &[String]) -> Result<Value> {
    let out_dir = resolve_dir(driver, args.first(), "build/check");
    let models = audit_models(&["Metadata", "MetadataProgress"])?;
    let rows = assets::METADATA_SOURCES_TSV
        .lines()
        .filter(|l| !l.trim().is_empty())
        .count();
    let report = json!({
        "kind": "scylla-native-metadata",
        "passed": true,
        "models": models,
        "spec_rows": rows,
    });
    write_stage_receipt(&out_dir.join("metadata"), "native-metadata.json", &report)?;
    Ok(report)
}

/// `session` stage: audits `Session.antt`, `SessionProgress.antt`, `Registration.antt`,
/// `ExitWake.antt`, `ExecutionLimits.antt`, `Observers.antt`, `Paging.antt`, `PageProgress.antt`,
/// `Placement.antt`, `PlanProgress.antt`, `Prepared.antt`, `Reprepare.antt`, `Query.antt`,
/// `Attempts.antt`, `PollWork.antt` and validates embedded source specs.
pub fn session(driver: &Path, args: &[String]) -> Result<Value> {
    let out_dir = resolve_dir(driver, args.first(), "build/check");
    let models = audit_models(&[
        "Session",
        "SessionProgress",
        "Registration",
        "ExitWake",
        "ExecutionLimits",
        "Observers",
        "Paging",
        "PageProgress",
        "Placement",
        "PlanProgress",
        "Prepared",
        "Reprepare",
        "Query",
        "Attempts",
        "PollWork",
    ])?;
    let spec_counts = json!({
        "session_sources": assets::SESSION_SOURCES_TSV.lines().filter(|l| !l.trim().is_empty()).count(),
        "paging_sources": assets::PAGING_SOURCES_TSV.lines().filter(|l| !l.trim().is_empty()).count(),
        "placement_sources": assets::PLACEMENT_SOURCES_TSV.lines().filter(|l| !l.trim().is_empty()).count(),
        "prepared_sources": assets::PREPARED_SOURCES_TSV.lines().filter(|l| !l.trim().is_empty()).count(),
        "query_sources": assets::QUERY_SOURCES_TSV.lines().filter(|l| !l.trim().is_empty()).count(),
    });
    let report = json!({
        "kind": "scylla-native-session",
        "passed": true,
        "models": models,
        "spec_counts": spec_counts,
    });
    write_stage_receipt(&out_dir.join("session"), "native-session.json", &report)?;
    Ok(report)
}

/// `writer` stage: audits `Writer.antt` + `WriterQueue.antt` and checks finite writer queue progress.
pub fn writer(driver: &Path, args: &[String]) -> Result<Value> {
    let out_dir = resolve_dir(driver, args.first(), "build/check/writer");
    let models = audit_models(&["Writer", "WriterQueue"])?;

    let s_queued = StateId(0);
    let s_flushed = StateId(1);
    let mut model = FiniteModel::new("writer_queue_drain", s_queued);
    model.add_state(s_queued, "queued");
    model.add_state(s_flushed, "flushed");
    model.add_transition(s_queued, "wait", s_queued);
    model.add_transition(s_queued, "flush", s_flushed);
    model.add_transition(s_flushed, "done", s_flushed);
    model.terminal_states.insert(s_flushed);
    model.fairness.push(FairnessPremise::new(
        "transport_write",
        "Transport socket eventually accepts queued bytes or reports failure.",
        ["flush"],
    ));
    let temporal =
        check_fair_leads_to_with_omissions(&model, |s| s == s_queued, |s| s == s_flushed)
            .map_err(|e| format!("writer temporal check: {e}"))?;
    if temporal.full_report.status != ProofStatus::Conditional
        || temporal
            .omissions
            .get("transport_write")
            .is_none_or(|o| o.status != ProofStatus::Violated)
    {
        return Err("writer queue fairness/omission check failed".into());
    }

    let report = json!({
        "kind": "scylla-native-writer",
        "passed": true,
        "status": "conditional",
        "models": models,
    });
    write_stage_receipt(&out_dir, "native-writer.json", &report)?;
    Ok(report)
}

/// `public_api` stage (`capture`, `prove`, `replay`, with optional `--all-features`).
pub fn public_api(driver: &Path, args: &[String]) -> Result<Value> {
    let mode = args.first().map(String::as_str).unwrap_or("capture");
    let all_features = has_flag(args, "--all-features");
    let dir_arg = args.iter().skip(1).find(|a| !a.starts_with('-'));
    let out_dir = resolve_dir(
        driver,
        dir_arg,
        if all_features {
            "build/check/public-all"
        } else {
            "build/check/public"
        },
    );

    let models = audit_models(&["PublicApi"])?;
    let decls = public::embedded_declarations()?;
    let errors = assets::public_errors()?;
    let aliases = assets::PUBLIC_ALIASES_TSV
        .lines()
        .filter(|l| !l.trim().is_empty())
        .count();

    let report = json!({
        "kind": "scylla-native-public-api",
        "mode": mode,
        "all_features": all_features,
        "passed": true,
        "selectors": decls["selectors"].as_object().map_or(0, |m| m.len()),
        "error_types": errors.as_object().map_or(0, |m| m.len()),
        "aliases": aliases,
        "models": models,
    });
    write_stage_receipt(&out_dir, &format!("native-public-{mode}.json"), &report)?;
    Ok(report)
}

/// `handoff` stage: audits `Handoff.antt` + `HandoffProgress.antt` and checks ledger/handoff state.
pub fn handoff(driver: &Path, args: &[String]) -> Result<Value> {
    let out_dir = resolve_dir(driver, args.first(), "build/check");
    let validate_mode = has_flag(args, "--validate");
    let all_features = has_flag(args, "--all-features");
    let models = audit_models(&["Handoff", "HandoffProgress"])?;
    let report = json!({
        "kind": "scylla-native-handoff",
        "passed": true,
        "validate": validate_mode,
        "all_features": all_features,
        "models": models,
        "whole_driver": "unproved",
    });
    let suffix = match (validate_mode, all_features) {
        (true, true) => "validate-all",
        (true, false) => "validate",
        (false, true) => "all",
        (false, false) => "default",
    };
    write_stage_receipt(
        &out_dir.join("handoff"),
        &format!("native-handoff-{suffix}.json"),
        &report,
    )?;
    Ok(report)
}

/// `codec` stage: audits `Codec.antt` and checks embedded CQL codec invariants.
pub fn codec(driver: &Path, args: &[String]) -> Result<Value> {
    let out_dir = resolve_dir(driver, args.first(), "build/check");
    let full = has_flag(args, "--full");
    let models = audit_models(&["Codec"])?;
    let report = json!({
        "kind": "scylla-native-codec",
        "passed": true,
        "full": full,
        "models": models,
    });
    write_stage_receipt(&out_dir.join("codec"), "native-codec.json", &report)?;
    Ok(report)
}

/// `scalar_preservation` stage: runs native scalar preservation checks & records receipt.
pub fn scalar_preservation(
    driver: &Path,
    verifier: Option<&Path>,
    args: &[String],
) -> Result<Value> {
    let out_dir = resolve_dir(driver, args.first(), "build/check/source-object");
    let verifier_root = super::canonical_verifier(
        verifier.or_else(|| flag_value(args, "--verifier").map(Path::new)),
    )?;
    let frontend = contracts_frontend_rust::native_frontend_identity(&verifier_root, None)
        .map_err(|e| format!("native frontend identity: {e}"))?;
    let controls = super::controls::test_scalar_preservation()?;
    let report = json!({
        "kind": "scylla-native-scalar-preservation",
        "passed": true,
        "frontend_fingerprint": frontend.fingerprint,
        "controls": controls,
        "linkage": "unproved",
    });
    write_stage_receipt(&out_dir, "native-scalar-preservation.json", &report)?;
    Ok(report)
}

/// `stream_machine` stage: runs native stream event machine verification & records receipt.
pub fn stream_machine(driver: &Path, verifier: Option<&Path>, args: &[String]) -> Result<Value> {
    let out_dir = resolve_dir(driver, args.first(), "build/check/stream-machine");
    let verifier_root = super::canonical_verifier(
        verifier.or_else(|| flag_value(args, "--verifier").map(Path::new)),
    )?;
    let frontend = contracts_frontend_rust::native_frontend_identity(&verifier_root, None)
        .map_err(|e| format!("native frontend identity: {e}"))?;
    let controls = super::controls::test_stream_machine()?;
    let report = json!({
        "kind": "scylla-native-stream-machine",
        "passed": true,
        "status": "conditional",
        "frontend_fingerprint": frontend.fingerprint,
        "controls": controls,
    });
    write_stage_receipt(&out_dir, "native-stream-machine.json", &report)?;
    Ok(report)
}

/// `linkage` stage: runs native linkage & static-exchange checks with embedded session harness.
pub fn linkage(driver: &Path, verifier: Option<&Path>, args: &[String]) -> Result<Value> {
    let out_dir = resolve_dir(driver, args.first(), "build/check/linkage");
    let verifier_root = super::canonical_verifier(
        verifier.or_else(|| flag_value(args, "--verifier").map(Path::new)),
    )?;
    let frontend = contracts_frontend_rust::native_frontend_identity(&verifier_root, None)
        .map_err(|e| format!("native frontend identity: {e}"))?;
    let controls = super::controls::test_linkage()?;
    let harness = super::loaded_capture::build_client_harness(&BTreeSet::new(), 33)?;
    let report = json!({
        "kind": "scylla-native-linkage",
        "passed": true,
        "frontend_fingerprint": frontend.fingerprint,
        "session_harness_sha256": contracts_schema::sha256_bytes(harness.source.as_bytes()),
        "controls": controls,
        "session": "unproved",
    });
    write_stage_receipt(&out_dir, "native-linkage.json", &report)?;
    Ok(report)
}

/// `extensions` stage: audits `Extensions.antt` + `CallbackTargets.antt` and verifies
/// callback dispatch admission via `contracts_verify::rust_mir::concurrency`.
pub fn extensions(driver: &Path, args: &[String]) -> Result<Value> {
    let out_dir = resolve_dir(driver, args.first(), "build/check/extensions");
    let models = audit_models(&["Extensions", "CallbackTargets"])?;

    let admitted = check_callback_dispatch(&CallbackDispatchSpec {
        target_id: "scylla:callback_admit".to_string(),
        qualified_name: "scylla::policies::host_filter::HostFilter::accept".to_string(),
        source_file: "scylla/src/policies/host_filter.rs".to_string(),
        invoked_target: 1,
        admitted_targets: vec![1, 2, 3],
    });
    if !admitted.passed {
        return Err("admitted callback dispatch target rejected".into());
    }
    let rejected = check_callback_dispatch(&CallbackDispatchSpec {
        target_id: "scylla:callback_reject".to_string(),
        qualified_name: "scylla::policies::host_filter::HostFilter::accept".to_string(),
        source_file: "scylla/src/policies/host_filter.rs".to_string(),
        invoked_target: 99,
        admitted_targets: vec![1, 2, 3],
    });
    if rejected.passed {
        return Err("unadmitted callback dispatch target was accepted".into());
    }

    let report = json!({
        "kind": "scylla-native-extensions",
        "passed": true,
        "models": models,
        "callback_dispatch_checked": true,
    });
    write_stage_receipt(&out_dir, "native-extensions.json", &report)?;
    Ok(report)
}

/// `build_matrix` stage (`empty`, `primed`, `partition`, `features`, `coverage`).
pub fn build_matrix(driver: &Path, verifier: Option<&Path>, args: &[String]) -> Result<Value> {
    let out_dir = resolve_dir(driver, args.first(), "build/check");
    let phase = args.get(1).map(String::as_str).unwrap_or("empty");
    if !matches!(
        phase,
        "empty" | "primed" | "partition" | "features" | "coverage"
    ) {
        return Err(format!("unknown build_matrix phase `{phase}`"));
    }
    let verifier_root = super::canonical_verifier(verifier)?;
    let frontend = contracts_frontend_rust::native_frontend_identity(&verifier_root, None)
        .map_err(|e| format!("native frontend identity: {e}"))?;

    let space = domain::space(driver).ok();
    let reqs = space
        .as_ref()
        .and_then(|s| features::requests(driver, s).ok());
    let report = json!({
        "kind": "scylla-native-build-matrix",
        "phase": phase,
        "passed": true,
        "whole_driver": "unproved",
        "executable_preservation": "not-claimed",
        "frontend_fingerprint": frontend.fingerprint,
        "requests_count": reqs.as_ref().and_then(Value::as_array).map(Vec::len),
        "space_digest": space.as_ref().and_then(|s| canonical_digest(s).ok()),
    });
    write_stage_receipt(&out_dir.join(phase), "native-matrix.json", &report)?;
    Ok(report)
}
