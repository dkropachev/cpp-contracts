//! Native Rust positive and adversarial negative control stages for `contracts-scylla`.

use crate::{assets, public, replay, Result};
use contracts_antt::require_constructive_source;
use contracts_exec::rust_m2::{
    events::{
        check_memory_coherence_order, decode_event_function, parse_lsda_landing_pads,
        verify_coroutine_frame_mapping, verify_fence_barrier, CoroutineFrameSpec as M2FrameSpec,
        CoroutineVariantLayout, EventObjectTables, LockOrderKind, MemoryOrderObservation,
    },
    linkage::{
        assess_composition_boundaries, decode_loaded_tag_predicate, default_backend_assumptions,
        default_closed_boundaries, inspect_elf64_envelope, parse_rlib_members, AbiProfile,
        LoadedTagProfile,
    },
    machine::{validate_codegen_optimization_flags, CodegenPreset},
};
use contracts_schema::{ProgressRecord, ProofStatus};
use contracts_verify::{
    rust_mir::{
        async_mir::{
            check_boolean_poll_progress, check_coroutine_frame, check_waker_paths,
            CoroutineFrameSpec, FrameLocal, SuspensionPoint, WakerPollBranch, WakerProtocolSpec,
            WakerWakeSite,
        },
        scalar::{
            check_collection_bounds, check_structured_value, SliceBoundsSpec, StructFieldSpec,
            StructuredValueSpec,
        },
    },
    temporal::{
        check_fair_leads_to_with_omissions, enforce_non_promotion_guard, FairnessPremise,
        FiniteModel, StateId,
    },
};
use serde_json::{json, Value};
use std::{collections::BTreeMap, path::Path};

/// Run the native complete-coverage CI gate controls (`contracts_gate::run_complete_coverage_controls`).
pub fn kernel_controls() -> Result<Value> {
    let report = contracts_gate::run_complete_coverage_controls()
        .map_err(|e| format!("kernel controls: {e}"))?;
    if !report.passed || report.failed_controls != 0 {
        let failed: Vec<_> = report
            .controls
            .iter()
            .filter(|c| !c.passed)
            .map(|c| format!("{}: {}", c.id, c.detail))
            .collect();
        return Err(format!(
            "complete-coverage controls failed ({}/{}): {}",
            report.failed_controls,
            report.total_controls,
            failed.join("; ")
        ));
    }
    serde_json::to_value(&report).map_err(|e| e.to_string())
}

/// Native positive and adversarial controls for the public API selector catalog.
pub fn test_public_api() -> Result<Value> {
    let decls = public::embedded_declarations()?;
    let selectors = decls["selectors"]
        .as_object()
        .ok_or("missing embedded public selectors")?;
    if selectors.is_empty() {
        return Err("embedded public_selectors.tsv has zero selectors".into());
    }
    let errors = assets::public_errors()?;
    if !errors.is_object() {
        return Err("embedded public_errors.json must be an object".into());
    }
    let public_antt = assets::antt_model("PublicApi").ok_or("missing embedded PublicApi.antt")?;
    require_constructive_source(public_antt.relative_path, public_antt.content)
        .map_err(|e| format!("PublicApi.antt constructive audit failed: {e}"))?;

    // Adversarial negative controls on malformed/overlapping/unknown selector specs.
    for (bad, expected) in [
        (
            "Session\tS\tshutdown shutdown\t()",
            "overlapping API selector",
        ),
        ("Session\tS\tunknown_op\t()", "missing API law"),
        (
            "constant\tscylla_cql::frame::flag\tBOGUS\t-",
            "unknown frame flag",
        ),
        (
            "Session\tS\tshutdown\t-",
            "missing or unexpected return type",
        ),
        ("constructor\tS\tnew", "malformed public selector"),
    ] {
        let err = public::declarations_from_str(bad)
            .err()
            .ok_or_else(|| format!("public API control accepted invalid selector `{bad}`"))?;
        if !err.contains(expected) {
            return Err(format!(
                "public API control expected `{expected}`, got `{err}`"
            ));
        }
    }

    Ok(json!({
        "kind": "scylla-native-public-api-controls",
        "passed": true,
        "selectors": selectors.len(),
        "negative_controls": 5,
        "constructive_model": public_antt.relative_path,
    }))
}

/// Native trust-boundary controls: repoll progress requires wake delivery and
/// model-only receipts can never be promoted to unconditional source `proved`.
pub fn test_trust() -> Result<Value> {
    let s_wait = StateId(0);
    let s_delivered = StateId(1);
    let s_done = StateId(2);

    let mut model = FiniteModel::new("repoll_trust_boundary", s_wait);
    model.add_state(s_wait, "issued.waiting");
    model.add_state(s_delivered, "issued.delivered");
    model.add_state(s_done, "completed");
    model.add_transition(s_wait, "delay", s_wait);
    model.add_transition(s_wait, "deliver", s_delivered);
    model.add_transition(s_delivered, "delay", s_delivered);
    model.add_transition(s_delivered, "poll", s_done);
    model.add_transition(s_done, "done", s_done);
    model.terminal_states.insert(s_done);
    model.fairness.push(FairnessPremise::new(
        "delivery",
        "Wake delivery eventually transitions the waiting task to runnable.",
        ["deliver"],
    ));
    model.fairness.push(FairnessPremise::new(
        "scheduler",
        "A runnable task is eventually polled to completion.",
        ["poll"],
    ));

    let report = check_fair_leads_to_with_omissions(&model, |s| s == s_wait, |s| s == s_done)
        .map_err(|e| format!("trust repoll temporal check failed: {e}"))?;
    if report.full_report.status != ProofStatus::Conditional {
        return Err("repoll model failed even with full fairness premises".into());
    }
    let omitted_delivery = report
        .omissions
        .get("delivery")
        .ok_or("missing omission witness for `delivery`")?;
    if omitted_delivery.status != ProofStatus::Violated {
        return Err("omitting `delivery` must violate repoll progress".into());
    }
    let lasso = omitted_delivery
        .lasso
        .as_ref()
        .ok_or("omitting `delivery` produced no counterexample lasso")?;
    if lasso.cycle.is_empty()
        || lasso
            .cycle
            .iter()
            .any(|t| t.from != s_wait || t.to != s_wait)
    {
        return Err("omitting `delivery` did not produce an issued.waiting stall cycle".into());
    }

    // Non-promotion guard: model-only evidence can NEVER claim unconditional `proved`.
    let progress = ProgressRecord {
        outcome: ProofStatus::Conditional,
        discharged_by_safety: false,
        premises: vec!["delivery".to_string(), "scheduler".to_string()],
    };
    if enforce_non_promotion_guard("model-only", ProofStatus::Proved, &progress).is_ok() {
        return Err("non-promotion guard allowed model-only promotion to proved".into());
    }
    enforce_non_promotion_guard("model-only", ProofStatus::Conditional, &progress)
        .map_err(|e| format!("non-promotion guard rejected valid conditional status: {e}"))?;

    Ok(json!({
        "kind": "scylla-native-trust-controls",
        "passed": true,
        "repoll_holds_with_fairness": true,
        "delivery_omission_cycle_len": lasso.cycle.len(),
        "non_promotion_checked": true,
    }))
}

/// Native scalar preservation positive and adversarial controls.
pub fn test_scalar_preservation() -> Result<Value> {
    // 1. Positive structured layout & slice bounds checks
    let valid_struct = StructuredValueSpec {
        target_id: "scylla:bias_token_layout".to_string(),
        qualified_name: "scylla::routing::sharding::Sharder".to_string(),
        source_file: "scylla/src/routing/sharding.rs".to_string(),
        type_name: "Sharder".to_string(),
        active_tag: 0,
        required_tag: 0,
        payload_value: 8,
        fields: vec![
            StructFieldSpec {
                name: "nr_shards".to_string(),
                offset_bytes: 0,
                size_bytes: 2,
                align_bytes: 2,
            },
            StructFieldSpec {
                name: "msb_ignore".to_string(),
                offset_bytes: 2,
                size_bytes: 1,
                align_bytes: 1,
            },
        ],
    };
    let s_ok = check_structured_value(&valid_struct);
    if !s_ok.passed {
        return Err(format!(
            "valid structured check failed: {:?}",
            s_ok.violations
        ));
    }

    // Adversarial: overlapping field offset must be rejected.
    let mut bad_struct = valid_struct.clone();
    bad_struct.fields[1].offset_bytes = 1;
    if check_structured_value(&bad_struct).passed {
        return Err("scalar preservation control accepted overlapping struct fields".into());
    }

    let valid_slice = SliceBoundsSpec {
        target_id: "scylla:read_raw_bytes".to_string(),
        qualified_name: "scylla_cql_core::frame::types::read_raw_bytes".to_string(),
        source_file: "scylla-cql-core/src/frame/types.rs".to_string(),
        buffer_capacity: 64,
        cursor_base: 8,
        written_len: 16,
        access_index: Some(15),
        collection_handle: None,
    };
    if !check_collection_bounds(&valid_slice).passed {
        return Err("valid cursor slice bounds check failed".into());
    }

    // Adversarial: out-of-bounds write exceeding capacity must be rejected.
    let mut bad_slice = valid_slice.clone();
    bad_slice.written_len = 60;
    if check_collection_bounds(&bad_slice).passed {
        return Err("scalar preservation control accepted out-of-bounds cursor write".into());
    }

    // 2. Codegen optimization flag validation (positive + adversarial)
    let ok_args = vec![
        "rattle".to_string(),
        "verdict".to_string(),
        "-O3".to_string(),
        "--whole-program".to_string(),
        "--no-fallback".to_string(),
    ];
    validate_codegen_optimization_flags(&ok_args, CodegenPreset::O3)
        .map_err(|e| format!("valid -O3 codegen flags rejected: {e}"))?;

    let bad_args = vec![
        "rattle".to_string(),
        "verdict".to_string(),
        "-O0".to_string(),
        "--whole-program".to_string(),
        "--no-fallback".to_string(),
    ];
    if validate_codegen_optimization_flags(&bad_args, CodegenPreset::O3).is_ok() {
        return Err("codegen optimization check accepted forbidden -O0 flag".into());
    }

    Ok(json!({
        "kind": "scylla-native-scalar-preservation-controls",
        "passed": true,
        "positive_controls": 3,
        "negative_controls": 3,
    }))
}

/// Native stream event machine positive and adversarial controls (`contracts_exec::rust_m2::events`).
pub fn test_stream_machine() -> Result<Value> {
    // 1. Fence barrier decode & verification (`lock orl $0, -0x40(%rsp); ret`)
    let fence_bytes = b"\xf0\x83\x4c\x24\xc0\x00\xc3";
    let tables = EventObjectTables::default();
    let decoded = decode_event_function(fence_bytes, &[], &tables)
        .map_err(|e| format!("fence decode failed: {e}"))?;
    let barrier_off = verify_fence_barrier(decoded, tables.clone(), 4)
        .map_err(|e| format!("fence barrier verification failed: {e}"))?;
    if barrier_off != 0 {
        return Err(format!("unexpected fence barrier offset {barrier_off}"));
    }

    // Adversarial: `ret` alone without a hardware barrier must be rejected.
    let no_barrier = decode_event_function(b"\xc3", &[], &tables)
        .map_err(|e| format!("ret decode failed: {e}"))?;
    if verify_fence_barrier(no_barrier, tables, 4).is_ok() {
        return Err("stream machine control accepted fence without hardware barrier".into());
    }

    // 2. Memory coherence ordering checks (positive + adversarial)
    let valid_order = MemoryOrderObservation {
        first_fence_is_left: true,
        left_observes_closed: false,
        right_observes_lock: true,
        first_lock: LockOrderKind::RegisterFirst,
    };
    check_memory_coherence_order(true, true, &valid_order)
        .map_err(|e| format!("valid memory coherence order rejected: {e}"))?;

    let invalid_order = MemoryOrderObservation {
        first_fence_is_left: true,
        left_observes_closed: false,
        right_observes_lock: false,
        first_lock: LockOrderKind::Skipped,
    };
    if check_memory_coherence_order(true, true, &invalid_order).is_ok() {
        return Err("stream machine control accepted impossible missed-visibility order".into());
    }

    // 3. LSDA parsing negative control
    if parse_lsda_landing_pads(&[0x00, 0x00, 0x00]).is_ok() {
        return Err("stream machine control accepted invalid LSDA header".into());
    }

    // 4. Coroutine frame layout mapping control (positive + adversarial)
    let mut variants = BTreeMap::new();
    variants.insert(
        3,
        CoroutineVariantLayout {
            pinned_offset: 8,
            pinned_owned: true,
            pinned_needs_drop: true,
            saved_flags: vec![(1, true)],
        },
    );
    let frame = M2FrameSpec {
        def_hash: "a".repeat(32),
        poll_instance: "scylla::network::connection::send_request::{closure#0}".to_string(),
        cancel_instance: "std::ptr::drop_glue::<{async fn body of scylla::network::connection::send_request()}> - shim(Some({async fn body of scylla::network::connection::send_request()}))".to_string(),
        tag_offset: 0,
        tag_bytes: 1,
        frame_size: 64,
        variants,
    };
    verify_coroutine_frame_mapping(&frame)
        .map_err(|e| format!("valid coroutine frame mapping rejected: {e}"))?;

    let mut bad_frame = frame.clone();
    bad_frame.cancel_instance = "wrong::shim".to_string();
    if verify_coroutine_frame_mapping(&bad_frame).is_ok() {
        return Err("stream machine control accepted mismatched cancellation shim".into());
    }

    Ok(json!({
        "kind": "scylla-native-stream-machine-controls",
        "passed": true,
        "barrier_offset": barrier_off,
        "positive_controls": 3,
        "negative_controls": 4,
    }))
}

/// Native linkage & loaded-tag predicate controls (`contracts_exec::rust_m2::linkage`).
pub fn test_linkage() -> Result<Value> {
    // 1. Composition boundary & backend assumptions inventory
    let assumptions = default_backend_assumptions();
    if assumptions.trusted_components.is_empty() || assumptions.environment.is_empty() {
        return Err("missing backend assumption inventory".into());
    }
    let abi = AbiProfile::linux_x86_64_sysv();
    let boundaries = default_closed_boundaries();
    let assessment = assess_composition_boundaries(&abi, &boundaries, &[], true)
        .map_err(|e| format!("composition boundary assessment failed: {e}"))?;
    if !assessment.active_unsupported_categories.is_empty() {
        return Err(
            "closed composition boundaries reported unexpected unsupported categories".into(),
        );
    }

    // 2. Loaded enum tag predicate decoder: Consistency::is_serial (tags 8 and 9)
    // Release: movzwl (%rdi), %eax; andl $-2, %eax; cmpw $8, %ax; sete %al; ret
    let release_code = b"\x0f\xb7\x07\x83\xe0\xfe\x66\x83\xf8\x08\x0f\x94\xc0\xc3";
    let rel_dec = decode_loaded_tag_predicate(release_code, LoadedTagProfile::Release)
        .map_err(|e| format!("release Consistency::is_serial decode failed: {e}"))?;
    for tag in 0u16..11 {
        let expected = matches!(tag, 8 | 9);
        if rel_dec.evaluate(tag) != expected {
            return Err(format!(
                "release Consistency::is_serial wrong result for tag {tag}"
            ));
        }
    }

    // Dev: movzwl (%rdi), %eax; addl $-8, %eax; subw $2, %ax; jb +9; jmp +0; movb $0, -1(%rsp); jmp +5; movb $1, -1(%rsp); movb -1(%rsp), %al; andb $1, %al; ret
    let dev_code: &[u8] = &[
        0x0f, 0xb7, 0x07, // movzwl (%rdi), %eax
        0x83, 0xc0, 0xf8, // addl $-8, %eax
        0x66, 0x83, 0xe8, 0x02, // subw $2, %ax
        0x72, 0x09, 0xeb, 0x00, 0xc6, 0x44, 0x24, 0xff, 0x00, // false=0
        0xeb, 0x05, 0xc6, 0x44, 0x24, 0xff, 0x01, // true=1
        0x8a, 0x44, 0x24, 0xff, 0x24, 0x01, 0xc3,
    ];
    let dev_dec = decode_loaded_tag_predicate(dev_code, LoadedTagProfile::Dev)
        .map_err(|e| format!("dev Consistency::is_serial decode failed: {e}"))?;
    for tag in 0u16..11 {
        let expected = matches!(tag, 8 | 9);
        if dev_dec.evaluate(tag) != expected {
            return Err(format!(
                "dev Consistency::is_serial wrong result for tag {tag}"
            ));
        }
    }

    // 3. Adversarial controls: thin archive, non-ELF binary, tampered tag predicate
    if parse_rlib_members(b"!<thin>\n").is_ok() {
        return Err("linkage control accepted thin archive".into());
    }
    if inspect_elf64_envelope(b"NOT_AN_ELF_FILE").is_ok() {
        return Err("linkage control accepted non-ELF envelope".into());
    }
    let mut bad_release = release_code.to_vec();
    bad_release[9] = 0x09; // wrong compare value: matches 8..9 broken
    let bad_dec = decode_loaded_tag_predicate(&bad_release, LoadedTagProfile::Release)
        .map_err(|e| format!("mutated release decode failed: {e}"))?;
    if bad_dec.evaluate(8) || bad_dec.evaluate(9) {
        return Err("mutated Consistency::is_serial unexpectedly matched serial tags".into());
    }

    Ok(json!({
        "kind": "scylla-native-linkage-controls",
        "passed": true,
        "checked_variants": 11,
        "positive_controls": 3,
        "negative_controls": 3,
    }))
}

/// Native reader progress positive and adversarial controls.
pub fn test_reader_progress() -> Result<Value> {
    for name in ["Readers", "ReadChunks", "ReadDispatch"] {
        let model =
            assets::antt_model(name).ok_or_else(|| format!("missing embedded {name}.antt"))?;
        require_constructive_source(model.relative_path, model.content)
            .map_err(|e| format!("{name}.antt constructive audit failed: {e}"))?;
    }

    // Positive coroutine frame check (no lock guard held across await).
    let good_frame = CoroutineFrameSpec {
        target_id: "scylla:reader_loop".to_string(),
        qualified_name: "scylla::network::connection::reader".to_string(),
        locals: vec![FrameLocal {
            name: "buf".to_string(),
            live_across_await: true,
            is_self_referential: false,
            pinned: true,
            holds_lock_guard: false,
        }],
        suspensions: vec![SuspensionPoint {
            resume_index: 1,
            awaited_future: "tokio::io::AsyncReadExt::read".to_string(),
            live_locals: vec!["buf".to_string()],
            cancel_safe_cleanup: true,
        }],
    };
    let f_ok = check_coroutine_frame(&good_frame).map_err(|e| e.to_string())?;
    if !f_ok.passed || f_ok.progress.discharged_by_safety {
        return Err("valid reader coroutine frame check failed".into());
    }

    // Adversarial: holding a lock guard across an await point must fail.
    let mut bad_frame = good_frame.clone();
    bad_frame.locals[0].holds_lock_guard = true;
    if check_coroutine_frame(&bad_frame)
        .map_err(|e| e.to_string())?
        .passed
    {
        return Err("reader progress control accepted lock guard held across await".into());
    }

    // Positive + adversarial waker path check.
    let good_waker = WakerProtocolSpec {
        target_id: "scylla:reader_waker".to_string(),
        poll_branches: vec![WakerPollBranch {
            branch_id: "waiting".to_string(),
            returns_pending: true,
            registers_or_updates_waker: true,
            under_lock_when_registering: true,
            rechecks_readiness_under_lock: true,
        }],
        wake_sites: vec![WakerWakeSite {
            site_id: "complete".to_string(),
            transitions_to_ready: true,
            extracts_saved_waker: true,
            calls_wake: true,
            drops_lock_before_wake: true,
        }],
    };
    if !check_waker_paths(&good_waker)
        .map_err(|e| e.to_string())?
        .passed
    {
        return Err("valid reader waker protocol rejected".into());
    }
    let mut bad_waker = good_waker.clone();
    bad_waker.poll_branches[0].registers_or_updates_waker = false;
    if check_waker_paths(&bad_waker)
        .map_err(|e| e.to_string())?
        .passed
    {
        return Err("reader progress control accepted lost-wakeup poll branch".into());
    }

    // Boolean poll progress + omission witness check.
    let poll_report = check_boolean_poll_progress("reader_progress", true, true)
        .map_err(|e| format!("boolean poll progress failed: {e}"))?;
    if poll_report.full_report.status != ProofStatus::Conditional
        || !poll_report.all_premises_necessary
    {
        return Err("reader progress boolean poll check missing omission counterexample".into());
    }

    Ok(json!({
        "kind": "scylla-native-reader-progress-controls",
        "passed": true,
        "models_audited": 3,
        "omissions_checked": poll_report.omissions.len(),
    }))
}

/// Native executable matrix controls.
pub fn test_executable_matrix(driver: &Path, args: &[String]) -> Result<Value> {
    let loaded_dir = args.first().map(Path::new).map(|p| {
        if p.is_absolute() {
            p.to_path_buf()
        } else {
            driver.join(p)
        }
    });

    if let Some(dir) = loaded_dir.filter(|d| d.join("matrix.json").is_file()) {
        let matrix = crate::io::read(&dir.join("matrix.json"))?;
        if matrix["whole_executable"] != "unproved" || matrix["complete"] != false {
            return Err("executable matrix control detected promoted whole_executable".into());
        }
        if matrix["transferred"] != 0 {
            return Err("executable matrix control detected non-zero proof transfer".into());
        }
        // Verify every retained file matches its recorded digest.
        let files = matrix["files"]
            .as_object()
            .ok_or("missing executable matrix files map")?;
        for (rel, expected) in files {
            let actual = crate::io::sha256(&dir.join(rel))?;
            if expected.as_str() != Some(actual.as_str()) {
                return Err(format!("tampered retained loaded file `{rel}`"));
            }
        }
        // Adversarial check: validate_loaded MUST reject promoted whole_executable.
        let mut promoted = matrix.clone();
        promoted["whole_executable"] = json!("proved");
        let fake_binding = json!({
            "driver": matrix["revision"],
            "verifier": "0".repeat(40),
        });
        if replay::validate_loaded(&promoted, &fake_binding).is_ok() {
            return Err("validate_loaded accepted promoted whole_executable=proved".into());
        }
        return Ok(json!({
            "kind": "scylla-native-executable-matrix-controls",
            "passed": true,
            "checked_files": files.len(),
            "whole_executable": "unproved",
            "complete": false,
        }));
    }

    // Standalone self-control when invoked without a pre-populated loaded directory:
    // exercise `contracts_exec::rust_m2::matrix::evaluate_rust_executable_matrix` directly.
    super::loaded_capture::run_matrix_self_controls()
}
