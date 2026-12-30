//! Real dual-kernel container integration tests for `#499` (all 7 functional
//! specification families + unified C++/Rust `contracts_verify::stateful`
//! opaque-sibling struct/builder engine) against real `antt` and
//! `antt-core --kernel both` (`allow_axioms = false`, `allow_holes = false`).

use contracts_antt::{AnTTRunner, AnTTToolchain};
use contracts_schema::ProofStatus;
use contracts_verify::rust_mir::{
    verify_async_protocol_refinement, verify_codec_roundtrip_spec, verify_collection_buffer_spec,
    verify_generic_specialization_spec, verify_map_semantics_spec,
    verify_precondition_guarded_spec, verify_set_semantics_spec, verify_struct_opaque_fields_spec,
    AsyncProtocolSpec, AsyncTransitionEdge, CodecRoundTripKind, CodecRoundTripSpec,
    CollectionBufferSpec, GenericSpecializationSpec, MapOperationSpec, PreconditionGuardedSpec,
    SetOperationSpec, StructOpaqueFieldSpec, TaggedCtorKind,
};
use contracts_verify::{
    verify_cpp_member_opaque_frame, verify_opaque_sibling_field_frame, OpaqueSiblingFieldSpec,
    VerificationEngine,
};

fn discover_or_skip() -> Option<AnTTToolchain> {
    match AnTTToolchain::discover() {
        Ok(tc) => Some(tc),
        Err(err) => {
            if std::env::var("ANTT_REQUIRE_REAL_TOOLS").as_deref() == Ok("1") {
                panic!("ANTT_REQUIRE_REAL_TOOLS=1 set, but real AnTT tools not found: {err}");
            }
            eprintln!("skipping real-container functional test on host without antt/antt-core: {err}");
            None
        }
    }
}

#[test]
fn real_dual_kernel_verifies_all_7_functional_families_and_unified_stateful_frame() {
    let Some(tc) = discover_or_skip() else {
        return;
    };
    let engine = VerificationEngine::new(AnTTRunner::new(tc));

    // Unified C++/Rust stateful opaque-sibling frame (C++ members::Equation + Rust MIR)
    let cpp_eq: contracts_verify::members::Equation = serde_json::from_value(serde_json::json!({
        "clause": "self.flag == enabled",
        "code": "store",
        "result": "ok",
        "fields": ["flag"]
    }))
    .unwrap();
    let cpp_res = verify_cpp_member_opaque_frame(
        "clang:cpp_builder",
        "demo::Config::set_flag",
        &cpp_eq,
        vec!["opaque_handle".into(), "opaque_ctx".into()],
        &engine,
    )
    .unwrap();
    assert_eq!(cpp_res.proof_status, ProofStatus::Proved, "{:?}", cpp_res.diagnostic);
    assert!(cpp_res.antt_receipt.is_some());

    let rust_frame = verify_opaque_sibling_field_frame(
        &OpaqueSiblingFieldSpec {
            target_id: "rustc:rust_builder".into(),
            qualified_name: "demo::Builder::with_flag".into(),
            expected_equalities: vec![("result.flag".into(), "flag".into())],
            extracted_equalities: vec![("result.flag".into(), "flag".into())],
            opaque_sibling_fields: vec!["ctx".into()],
        },
        &engine,
    )
    .unwrap();
    assert_eq!(rust_frame.proof_status, ProofStatus::Proved, "{:?}", rust_frame.diagnostic);

    // Family 1: Collections & byte buffers
    let f1 = verify_collection_buffer_spec(
        &CollectionBufferSpec {
            target_id: "rustc:f1".into(),
            collection_kind: "bytes".into(),
            window_pos: 2,
            window_len: 8,
            initialized: 16,
            capacity: 32,
            queried_index: Some(7),
            expect_empty: Some(false),
        },
        &engine,
    )
    .unwrap();
    assert_eq!(f1.proof_status, ProofStatus::Proved, "f1: {}", f1.diagnostic);
    assert!(!f1.progress.discharged_by_safety);

    // Family 2: General structs & opaque builders + Option/Result constructors
    let f2_ctor = verify_struct_opaque_fields_spec(
        &StructOpaqueFieldSpec {
            target_id: "rustc:f2_ctor".into(),
            qualified_name: "demo::ok_val".into(),
            expected_equalities: Vec::new(),
            extracted_equalities: Vec::new(),
            opaque_sibling_fields: Vec::new(),
            tagged_ctor: Some((TaggedCtorKind::ResultOk, TaggedCtorKind::ResultOk)),
        },
        &engine,
    )
    .unwrap();
    assert_eq!(f2_ctor.proof_status, ProofStatus::Proved, "f2_ctor: {}", f2_ctor.diagnostic);

    // Family 3: Precondition-guarded functional specs
    let f3 = verify_precondition_guarded_spec(
        &PreconditionGuardedSpec {
            target_id: "rustc:f3".into(),
            precondition_upper_bound: 100,
            guard_upper_bound: 200,
            delta: 1,
            expected_delta: 1,
            modulus: 256,
        },
        &engine,
    )
    .unwrap();
    assert_eq!(f3.proof_status, ProofStatus::Proved, "f3: {}", f3.diagnostic);

    // Family 4: Monomorphic generic specialization
    let f4 = verify_generic_specialization_spec(
        &GenericSpecializationSpec {
            target_id: "rustc:f4".into(),
            definition_id: 1,
            substitution_id: 2,
            signature_type_args: vec![10, 20],
            emitted_type_args: vec![10, 20],
        },
        &engine,
    )
    .unwrap();
    assert_eq!(f4.proof_status, ProofStatus::Proved, "f4: {}", f4.diagnostic);

    // Family 5: Byte-sequence (`Seq u8`) wire-codec round-trips (u8 + tagged frame)
    let f5_u8 = verify_codec_roundtrip_spec(
        &CodecRoundTripSpec {
            target_id: "rustc:f5_u8".into(),
            kind: CodecRoundTripKind::SingleByteU8,
            payload_domain_bound: 256,
            preserves_trailing_bytes: true,
        },
        &engine,
    )
    .unwrap();
    assert_eq!(f5_u8.proof_status, ProofStatus::Proved, "f5_u8: {}", f5_u8.diagnostic);

    let f5_tagged = verify_codec_roundtrip_spec(
        &CodecRoundTripSpec {
            target_id: "rustc:f5_tagged".into(),
            kind: CodecRoundTripKind::TaggedFrame {
                encode_tag: 7,
                decode_tag: 7,
            },
            payload_domain_bound: 256,
            preserves_trailing_bytes: true,
        },
        &engine,
    )
    .unwrap();
    assert_eq!(f5_tagged.proof_status, ProofStatus::Proved, "f5_tagged: {}", f5_tagged.diagnostic);

    // Family 6: Mathematical Map & Set semantics (put/frame/merge + insert/frame/union)
    let f6_map = verify_map_semantics_spec(
        &MapOperationSpec {
            target_id: "rustc:f6_map".into(),
            inserted_key: 3,
            distinct_frame_key: 5,
            inserted_value: 42,
            expected_value: 42,
            is_left_biased_merge: false,
        },
        &engine,
    )
    .unwrap();
    assert_eq!(f6_map.proof_status, ProofStatus::Proved, "f6_map: {}", f6_map.diagnostic);

    let f6_merge = verify_map_semantics_spec(
        &MapOperationSpec {
            target_id: "rustc:f6_merge".into(),
            inserted_key: 3,
            distinct_frame_key: 5,
            inserted_value: 42,
            expected_value: 42,
            is_left_biased_merge: true,
        },
        &engine,
    )
    .unwrap();
    assert_eq!(f6_merge.proof_status, ProofStatus::Proved, "f6_merge: {}", f6_merge.diagnostic);

    let f6_set = verify_set_semantics_spec(
        &SetOperationSpec {
            target_id: "rustc:f6_set".into(),
            inserted_elem: 9,
            distinct_frame_elem: 11,
            expect_member_after_insert: true,
            is_union: false,
        },
        &engine,
    )
    .unwrap();
    assert_eq!(f6_set.proof_status, ProofStatus::Proved, "f6_set: {}", f6_set.diagnostic);

    let f6_union = verify_set_semantics_spec(
        &SetOperationSpec {
            target_id: "rustc:f6_union".into(),
            inserted_elem: 9,
            distinct_frame_elem: 11,
            expect_member_after_insert: true,
            is_union: true,
        },
        &engine,
    )
    .unwrap();
    assert_eq!(f6_union.proof_status, ProofStatus::Proved, "f6_union: {}", f6_union.diagnostic);

    // Family 7: Async protocol state-machine refinement (`Temporal.antt` + `Transfer.antt::grow`)
    let f7 = verify_async_protocol_refinement(
        &AsyncProtocolSpec {
            target_id: "rustc:f7".into(),
            active_region_states: vec![0],
            goal_states: vec![1],
            edges: vec![
                AsyncTransitionEdge {
                    name: "poll_pending".into(),
                    from_state: 0,
                    to_state: 0,
                    is_goal: false,
                    is_justice: false,
                },
                AsyncTransitionEdge {
                    name: "poll_ready".into(),
                    from_state: 0,
                    to_state: 1,
                    is_goal: true,
                    is_justice: true,
                },
            ],
            liveness_premises: vec![
                "runnable_eventually_polled".into(),
                "wake_eventually_delivered".into(),
            ],
        },
        &engine,
    )
    .unwrap();
    assert_eq!(f7.proof_status, ProofStatus::Conditional, "f7: {}", f7.diagnostic);
    assert_eq!(f7.progress.outcome, ProofStatus::Conditional);
    assert!(!f7.progress.discharged_by_safety);
    assert!(f7.antt_receipt.is_some());
}
