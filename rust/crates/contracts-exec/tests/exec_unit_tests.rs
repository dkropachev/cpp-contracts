//! Comprehensive host + container unit & adversarial negative-control tests
//! for `contracts-exec` (#297).

use contracts_exec::concurrency_lowering::{
    analyze_halo_taint_escape, extract_llvm_memory_events, tso_load_ok, tso_rmw_ok,
    tso_store_with_fence_ok, verify_coroutine_raii_model, verify_tso_memory_ordering,
    AtomicLoweringRequirement, CoroutineEdge, CoroutineLoweringModel, CoroutineState,
    ExitPathDropSummary, HaloEscapeKind, LlvmMemEvent, MemOrder, ResourceDropRecord, X86MemEvent,
    X86MemEventKind, MANDATORY_EXIT_KINDS,
};
use contracts_exec::llvm_ir::{
    alignment_divides, check_llvm_correspondence, compute_gep_offset, compute_type_layout,
    parse_llvm_ir, parse_llvm_type, DataLayout, LlvmType, LlvmVerificationEvidence,
    SourceFunctionSpec,
};
use contracts_exec::matrix::{
    build_canonical_matrix_fixture, evaluate_executable_matrix, MatrixEvaluationReport,
    MatrixRepoKind, MatrixStageEvidence, MatrixVerdict,
};
use contracts_exec::pilot::PilotEvidenceReceipt;
use contracts_exec::target_x86_64::{
    check_x86_64_refinement, decode_x86_64_function, execute_x86_64_symbolic,
    parse_elf64_object_bytes, ElfFunctionSymbol, ElfObjectArtifact, ElfRelocation,
    X86VerificationEvidence,
};
use contracts_exec::{
    all_packaged_exec_libraries, verify_embedded_exec_manifest, ExecError,
};
use contracts_schema::{sha256_bytes, AnnotationStatus, BoundaryVerdict, ProofStatus, ProjectLanguage};
use std::collections::BTreeMap;
use std::path::Path;

const X86_64_DL: &str =
    "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128";

// ---------------------------------------------------------------------------
// 0. Packaged .antt Library Manifest & Parity Against Python Reference Tree
// ---------------------------------------------------------------------------

#[test]
fn packaged_exec_antt_manifest_and_python_parity() {
    let digests = verify_embedded_exec_manifest().expect("embedded exec .antt manifest must verify");
    assert_eq!(digests.len(), 9);

    let repo_root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .and_then(Path::parent)
        .expect("workspace root");

    for lib in all_packaged_exec_libraries() {
        let py_path = repo_root.join(lib.python_reference_path);
        assert!(
            py_path.is_file(),
            "missing Python reference .antt file `{}`",
            py_path.display()
        );
        let py_content = std::fs::read_to_string(&py_path).expect("read python .antt");
        assert_eq!(
            lib.content, py_content,
            "byte-for-byte parity mismatch for packaged exec library `{}`",
            lib.id
        );
    }
}

// ---------------------------------------------------------------------------
// 1. LLVM IR DataLayout, Parser, & Path-Complete Symbolic CFG (#201)
// ---------------------------------------------------------------------------

#[test]
fn datalayout_struct_padding_packed_and_gep() {
    let dl = DataLayout::parse(X86_64_DL).expect("parse x86-64 datalayout");
    assert_eq!(dl.pointer_width_bits(), 64);
    assert_eq!(dl.pointer_align_bytes(), 8);
    assert!(alignment_divides(8, 8));
    assert!(alignment_divides(8, 4));
    assert!(!alignment_divides(4, 8));
    assert!(!alignment_divides(8, 3));

    let byte_buf = parse_llvm_type("{ ptr, i64, i64 }").unwrap();
    let named = BTreeMap::new();
    let layout = compute_type_layout(&byte_buf, &dl, &named).unwrap();
    assert_eq!(layout.size_bytes, 24);
    assert_eq!(layout.abi_align_bytes, 8);
    assert_eq!(layout.field_offsets, vec![0, 8, 16]);

    // Padded vs packed struct
    let padded = parse_llvm_type("{ i8, i64 }").unwrap();
    let pl = compute_type_layout(&padded, &dl, &named).unwrap();
    assert_eq!(pl.size_bytes, 16);
    assert_eq!(pl.field_offsets, vec![0, 8]);

    let packed = parse_llvm_type("<{ i8, i64 }>").unwrap();
    let pkl = compute_type_layout(&packed, &dl, &named).unwrap();
    assert_eq!(pkl.size_bytes, 9);
    assert_eq!(pkl.field_offsets, vec![0, 1]);

    // GEP constant + dynamic offset
    let gep = compute_gep_offset(
        &byte_buf,
        &[(LlvmType::Int(64), "0".into()), (LlvmType::Int(32), "2".into())],
        &dl,
        &named,
    )
    .unwrap();
    assert!(gep.is_constant());
    assert_eq!(gep.const_offset_bytes, 16);
}

#[test]
fn datalayout_rejects_malformed_and_cyclic_types() {
    assert!(DataLayout::parse("").is_err());
    assert!(DataLayout::parse("e-z99:16").is_err());
    assert!(DataLayout::parse("e-i0:8").is_err());

    let dl = DataLayout::parse(X86_64_DL).unwrap();
    let mut named = BTreeMap::new();
    named.insert("%Cycle".to_string(), LlvmType::Named("%Cycle".to_string()));
    assert!(compute_type_layout(&LlvmType::Named("%Cycle".into()), &dl, &named).is_err());
}

#[test]
fn llvm_symbolic_positive_and_negative_controls() {
    let valid_ir = format!(
        r#"
target datalayout = "{X86_64_DL}"
target triple = "x86_64-unknown-linux-gnu"

define dso_local i64 @scalar_convert_add(i32 noundef %a, i32 noundef %b) {{
entry:
  %sum = add i32 %a, %b
  %ext = zext i32 %sum to i64
  ret i64 %ext
}}
"#
    );
    let m = parse_llvm_ir(&valid_ir).unwrap();
    let spec = SourceFunctionSpec::scalar_convert_add(ProjectLanguage::Cpp, "release", 2);
    let res = check_llvm_correspondence(&m, &spec, None).unwrap();
    assert_eq!(res.llvm_refinement, ProofStatus::Proved);
    assert!(res.violations.is_empty());

    // Negative 1: unjustified `nuw` / `nsw` signed/unsigned overflow flag
    let nuw_ir = valid_ir.replace("add i32 %a, %b", "add nuw nsw i32 %a, %b");
    let m_nuw = parse_llvm_ir(&nuw_ir).unwrap();
    let r_nuw = check_llvm_correspondence(&m_nuw, &spec, None).unwrap();
    assert_eq!(r_nuw.llvm_refinement, ProofStatus::Violated);

    // Negative 2: poison / undef operand
    let poison_ir = valid_ir.replace("add i32 %a, %b", "add i32 %a, poison");
    let m_p = parse_llvm_ir(&poison_ir).unwrap();
    let r_p = check_llvm_correspondence(&m_p, &spec, None).unwrap();
    assert_eq!(r_p.llvm_refinement, ProofStatus::Violated);

    // Negative 3: division by zero UB
    let div_ir = format!(
        r#"
target datalayout = "{X86_64_DL}"
target triple = "x86_64-unknown-linux-gnu"
define i64 @scalar_convert_add(i32 %a, i32 %b) {{
entry:
  %q = udiv i32 %a, 0
  %ext = zext i32 %q to i64
  ret i64 %ext
}}
"#
    );
    let m_div = parse_llvm_ir(&div_ir).unwrap();
    let r_div = check_llvm_correspondence(&m_div, &spec, None).unwrap();
    assert_eq!(r_div.llvm_refinement, ProofStatus::Violated);

    // Negative 4: `inttoptr` provenance fabrication
    let i2p_ir = format!(
        r#"
target datalayout = "{X86_64_DL}"
target triple = "x86_64-unknown-linux-gnu"
define i64 @scalar_convert_add(i32 %a, i32 %b) {{
entry:
  %e = zext i32 %a to i64
  %p = inttoptr i64 %e to ptr
  ret i64 %e
}}
"#
    );
    let m_i2p = parse_llvm_ir(&i2p_ir).unwrap();
    let r_i2p = check_llvm_correspondence(&m_i2p, &spec, None).unwrap();
    assert_eq!(r_i2p.llvm_refinement, ProofStatus::Violated);

    // Negative 5: use-after-lifetime-end on stack alloca
    let uaf_ir = format!(
        r#"
target datalayout = "{X86_64_DL}"
target triple = "x86_64-unknown-linux-gnu"
define i64 @scalar_convert_add(i32 %a, i32 %b) {{
entry:
  %slot = alloca i32, align 4
  store i32 %a, ptr %slot, align 4
  call void @llvm.lifetime.end.p0(i64 4, ptr %slot)
  %v = load i32, ptr %slot, align 4
  %ext = zext i32 %v to i64
  ret i64 %ext
}}
"#
    );
    let m_uaf = parse_llvm_ir(&uaf_ir).unwrap();
    let r_uaf = check_llvm_correspondence(&m_uaf, &spec, None).unwrap();
    assert_eq!(r_uaf.llvm_refinement, ProofStatus::Violated);

    // Negative 6: out-of-bounds stack store
    let oob_ir = format!(
        r#"
target datalayout = "{X86_64_DL}"
target triple = "x86_64-unknown-linux-gnu"
define i64 @scalar_convert_add(i32 %a, i32 %b) {{
entry:
  %slot = alloca i32, align 4
  %bad = getelementptr i8, ptr %slot, i64 8
  store i32 %a, ptr %bad, align 4
  %ext = zext i32 %a to i64
  ret i64 %ext
}}
"#
    );
    let m_oob = parse_llvm_ir(&oob_ir).unwrap();
    let r_oob = check_llvm_correspondence(&m_oob, &spec, None).unwrap();
    assert_eq!(r_oob.llvm_refinement, ProofStatus::Violated);

    // Negative 7: cyclic CFG (loop) fails closed as Unsupported
    let loop_ir = format!(
        r#"
target datalayout = "{X86_64_DL}"
target triple = "x86_64-unknown-linux-gnu"
define i64 @scalar_convert_add(i32 %a, i32 %b) {{
entry:
  br label %hdr
hdr:
  br label %hdr
}}
"#
    );
    let m_loop = parse_llvm_ir(&loop_ir).unwrap();
    let r_loop = check_llvm_correspondence(&m_loop, &spec, None).unwrap();
    assert_eq!(r_loop.llvm_refinement, ProofStatus::Unsupported);

    // Negative 8: misaligned parameter attribute (`align 16` > guaranteed 8)
    let align_ir = format!(
        r#"
target datalayout = "{X86_64_DL}"
target triple = "x86_64-unknown-linux-gnu"
define i1 @buf_append(ptr align 16 %b, i8 %val) {{
entry:
  ret i1 false
}}
"#
    );
    let m_align = parse_llvm_ir(&align_ir).unwrap();
    let buf_spec = SourceFunctionSpec::buf_append(ProjectLanguage::Cpp, "release", 2);
    let r_align = check_llvm_correspondence(&m_align, &buf_spec, None).unwrap();
    assert_eq!(r_align.llvm_refinement, ProofStatus::Violated);
}

// ---------------------------------------------------------------------------
// 2. x86-64 ELF64 Parser, Byte Decoder, & System V ABI Refinement (#203)
// ---------------------------------------------------------------------------

#[test]
fn elf64_rejects_truncated_and_corrupt_objects() {
    assert!(parse_elf64_object_bytes(&[], "<empty>").is_err());
    assert!(parse_elf64_object_bytes(&[0u8; 64], "<zeros>").is_err());

    // Valid magic but non-x86_64 (e_machine = 183 aarch64)
    let mut bad_arch = vec![0u8; 64];
    bad_arch[0..4].copy_from_slice(b"\x7fELF");
    bad_arch[4] = 2; // ELFCLASS64
    bad_arch[5] = 1; // ELFDATA2LSB
    bad_arch[6] = 1; // EV_CURRENT
    bad_arch[16..18].copy_from_slice(&1u16.to_le_bytes()); // ET_REL
    bad_arch[18..20].copy_from_slice(&183u16.to_le_bytes()); // EM_AARCH64
    assert!(parse_elf64_object_bytes(&bad_arch, "<aarch64>").is_err());
}

#[test]
fn x86_decoder_handles_xorb_cmov_and_rejects_avx_and_unknown_opcodes() {
    let baseline = vec!["x86-64".to_string()];
    let with_cmov = vec!["x86-64".to_string(), "cmov".to_string()];

    // `80 F0 FF` = `xorb $-1, %al`, `C3` = `ret`
    let xorb_bytes = [0x80u8, 0xF0, 0xFF, 0xC3];
    let dec = decode_x86_64_function(&xorb_bytes, &[], &baseline, false).unwrap();
    assert_eq!(dec.instructions.len(), 2);
    assert_eq!(dec.instructions[0].mnemonic, "xor");
    assert_eq!(dec.instructions[0].op_bits, 8);

    // `0F 42 C1` = `cmovb eax, ecx`, `C3` = `ret` -> flagged unadvertised if `cmov` not declared!
    let cmov_bytes = [0x0Fu8, 0x42, 0xC1, 0xC3];
    let dec_base = decode_x86_64_function(&cmov_bytes, &[], &baseline, false).unwrap();
    assert_eq!(dec_base.unadvertised_features, vec!["cmov"]);
    let dec_cmov = decode_x86_64_function(&cmov_bytes, &[], &with_cmov, false).unwrap();
    assert!(dec_cmov.unadvertised_features.is_empty());

    // VEX AVX prefix `0xC5 ...` fails closed with required_feature="avx"
    let avx_bytes = [0xC5u8, 0xF8, 0x77, 0xC3];
    let err = decode_x86_64_function(&avx_bytes, &[], &baseline, false).unwrap_err();
    match err {
        ExecError::Decode {
            required_feature, ..
        } => assert_eq!(required_feature.as_deref(), Some("avx")),
        other => panic!("expected Decode error with avx feature, got {other:?}"),
    }

    // Unknown opcode `0x06` fails closed
    assert!(decode_x86_64_function(&[0x06u8, 0xC3], &[], &baseline, false).is_err());

    // Stray relocation out of instruction bounds fails closed
    let stray = ElfRelocation {
        offset_in_function: 100,
        section_offset: 100,
        r_type: 4,
        r_type_name: "R_X86_64_PLT32".into(),
        patch_width: 4,
        symbol_index: 1,
        symbol_name: "foo".into(),
        symbol_bind: "GLOBAL".into(),
        symbol_type: "FUNC".into(),
        symbol_section: None,
        is_undefined: true,
        addend: -4,
    };
    assert!(decode_x86_64_function(&xorb_bytes, &[stray], &baseline, false).is_err());
}

fn synthetic_obj(fn_name: &str, bytes: Vec<u8>) -> ElfObjectArtifact {
    let mut functions = BTreeMap::new();
    let sha = sha256_bytes(&bytes);
    functions.insert(
        fn_name.to_string(),
        ElfFunctionSymbol {
            name: fn_name.to_string(),
            section_name: ".text".to_string(),
            section_index: 1,
            offset_in_section: 0,
            file_offset: 64,
            size: bytes.len(),
            binding: "GLOBAL".to_string(),
            visibility: "DEFAULT".to_string(),
            raw_bytes: bytes,
            bytes_sha256: sha.clone(),
            relocations: Vec::new(),
        },
    );
    ElfObjectArtifact {
        file_path: "<synthetic>".to_string(),
        object_sha256: sha,
        file_size: 128,
        elf_type: 1,
        machine: 62,
        executable_stack: false,
        has_gnu_stack_note: true,
        gnu_property_features: Vec::new(),
        gnu_isa_needed: Vec::new(),
        sections: Vec::new(),
        functions,
        all_undefined_symbols: Vec::new(),
    }
}

#[test]
fn x86_abi_refinement_positive_and_negative_controls() {
    let spec = SourceFunctionSpec::scalar_convert_add(ProjectLanguage::Cpp, "release", 2);
    let declared = vec!["x86-64".to_string()];

    // Positive: `8D 04 37` = `lea eax, [rdi + rsi]`, `C3` = `ret`
    let good_obj = synthetic_obj("scalar_convert_add", vec![0x8D, 0x04, 0x37, 0xC3]);
    let (res, _, _) = check_x86_64_refinement(&good_obj, &spec, &declared, None).unwrap();
    assert_eq!(res.refinement_status, ProofStatus::Proved);
    assert_eq!(res.callee_saved_mask, 63);
    assert_eq!(res.max_abs_rsp_delta_at_ret, 0);

    // Negative 1: clobber callee-saved `rbx` (`31 DB` = `xor ebx, ebx`)
    let bad_cs = synthetic_obj("scalar_convert_add", vec![0x31, 0xDB, 0x8D, 0x04, 0x37, 0xC3]);
    let (res_cs, _, _) = check_x86_64_refinement(&bad_cs, &spec, &declared, None).unwrap();
    assert_eq!(res_cs.refinement_status, ProofStatus::Violated);
    assert_ne!(res_cs.callee_saved_mask, 63);

    // Negative 2: unbalanced stack (`48 83 EC 08` = `sub rsp, 8`; `C3` = `ret`)
    let bad_rsp = synthetic_obj("scalar_convert_add", vec![0x48, 0x83, 0xEC, 0x08, 0xC3]);
    let (res_rsp, _, _) = check_x86_64_refinement(&bad_rsp, &spec, &declared, None).unwrap();
    assert_eq!(res_rsp.refinement_status, ProofStatus::Violated);
    assert_eq!(res_rsp.max_abs_rsp_delta_at_ret, 8);

    // Negative 3: reachable `ud2` trap (`0F 0B`)
    let bad_ud2 = synthetic_obj("scalar_convert_add", vec![0x0F, 0x0B]);
    let (res_ud2, _, _) = check_x86_64_refinement(&bad_ud2, &spec, &declared, None).unwrap();
    assert_eq!(res_ud2.refinement_status, ProofStatus::Violated);

    // Negative 4: infinite loop (`EB FE` = `jmp -2`) -> Unsupported
    let dec_loop = decode_x86_64_function(&[0xEB, 0xFE], &[], &declared, false).unwrap();
    assert!(matches!(
        execute_x86_64_symbolic(&dec_loop, &spec, 64),
        Err(ExecError::X86Unsupported(_))
    ));
}

// ---------------------------------------------------------------------------
// 3. Concurrency Lowering: TSO, Coroutine 5-Exit Drop, & HALO Escape (#205)
// ---------------------------------------------------------------------------

#[test]
fn tso_partial_order_and_seqcst_downgrade_rejection() {
    // Acquire and Release are strictly incomparable!
    assert!(!MemOrder::Acquire.ge(MemOrder::Release));
    assert!(!MemOrder::Release.ge(MemOrder::Acquire));
    assert!(MemOrder::AcqRel.ge(MemOrder::Acquire));
    assert!(MemOrder::AcqRel.ge(MemOrder::Release));
    assert!(MemOrder::SeqCst.ge(MemOrder::AcqRel));

    // SeqCst store requires xchg/lock-rmw OR mov + mfence/lock-or-fence
    assert!(tso_store_with_fence_ok(
        MemOrder::SeqCst,
        X86MemEventKind::X86Xchg,
        X86MemEventKind::X86None
    ));
    assert!(tso_store_with_fence_ok(
        MemOrder::SeqCst,
        X86MemEventKind::X86MovStore,
        X86MemEventKind::X86Mfence
    ));
    assert!(tso_store_with_fence_ok(
        MemOrder::SeqCst,
        X86MemEventKind::X86MovStore,
        X86MemEventKind::X86LockOrFence
    ));
    // Bare `mov` for SeqCst store MUST fail!
    assert!(!tso_store_with_fence_ok(
        MemOrder::SeqCst,
        X86MemEventKind::X86MovStore,
        X86MemEventKind::X86None
    ));
    assert!(!tso_rmw_ok(MemOrder::AcqRel, X86MemEventKind::X86MovStore));
    assert!(!tso_load_ok(MemOrder::Release, X86MemEventKind::X86MovLoad));

    // Full verify_tso_memory_ordering negative control: SeqCst downgraded to bare mov
    let ir_sc = vec![LlvmMemEvent {
        index: 0,
        kind: "atomic_store".into(),
        ordering: MemOrder::SeqCst,
        failure_ordering: None,
        syncscope: None,
        symbol: None,
    }];
    let x86_bare_mov = vec![X86MemEvent {
        index: 0,
        offset: 0,
        event: X86MemEventKind::X86MovStore,
        mnemonic: "mov".into(),
        symbol: None,
    }];
    let req = AtomicLoweringRequirement {
        operation: "store".into(),
        required_ordering: MemOrder::SeqCst,
    };
    let res = verify_tso_memory_ordering(&ir_sc, &x86_bare_mov, "bad_sc", &req);
    assert!(!res.passed);

    // Non-system syncscope("singlethread") rejected by LLVM memory event extractor
    let singlethread_ir = format!(
        r#"
target datalayout = "{X86_64_DL}"
target triple = "x86_64-unknown-linux-gnu"
define void @bad_scope(ptr %p) {{
entry:
  store atomic i64 1, ptr %p syncscope("singlethread") seq_cst, align 8
  ret void
}}
"#
    );
    let m = parse_llvm_ir(&singlethread_ir).unwrap();
    let (_, viols) = extract_llvm_memory_events(&m, "bad_scope").unwrap();
    assert!(!viols.is_empty());
}

#[test]
fn halo_taint_escape_rejects_global_ptrtoint_indirect_and_return_escapes() {
    let mk_ir = |body: &str| {
        format!(
            r#"
target datalayout = "{X86_64_DL}"
target triple = "x86_64-unknown-linux-gnu"
@g_leak = global ptr null, align 8
define ptr @coro_driver(ptr %out, ptr %fnptr) {{
entry:
  %frame = alloca [32 x i8], align 8
{body}
}}
"#
        )
    };

    // 1. @global store escape
    let m1 = parse_llvm_ir(&mk_ir("  store ptr %frame, ptr @g_leak, align 8\n  ret ptr null")).unwrap();
    let h1 = analyze_halo_taint_escape(&m1, &m1.functions["coro_driver"], &[]);
    assert!(!h1.halo_safe);
    assert!(h1.escapes.iter().any(|e| e.kind == HaloEscapeKind::GlobalStore));

    // 2. ptrtoint escape
    let m2 = parse_llvm_ir(&mk_ir("  %i = ptrtoint ptr %frame to i64\n  ret ptr null")).unwrap();
    let h2 = analyze_halo_taint_escape(&m2, &m2.functions["coro_driver"], &[]);
    assert!(!h2.halo_safe);
    assert!(h2.escapes.iter().any(|e| e.kind == HaloEscapeKind::PtrToInt));

    // 3. indirect call escape
    let m3 = parse_llvm_ir(&mk_ir("  call void %fnptr(ptr %frame)\n  ret ptr null")).unwrap();
    let h3 = analyze_halo_taint_escape(&m3, &m3.functions["coro_driver"], &[]);
    assert!(!h3.halo_safe);
    assert!(h3.escapes.iter().any(|e| e.kind == HaloEscapeKind::IndirectCall));

    // 4. return escape (frame lifetime escape)
    let m4 = parse_llvm_ir(&mk_ir("  ret ptr %frame")).unwrap();
    let h4 = analyze_halo_taint_escape(&m4, &m4.functions["coro_driver"], &[]);
    assert!(!h4.halo_safe);
    assert!(h4.escapes.iter().any(|e| e.kind == HaloEscapeKind::ReturnEscape));

    // 5. out-parameter store escape
    let m5 = parse_llvm_ir(&mk_ir("  store ptr %frame, ptr %out, align 8\n  ret ptr null")).unwrap();
    let h5 = analyze_halo_taint_escape(&m5, &m5.functions["coro_driver"], &[]);
    assert!(!h5.halo_safe);
    assert!(h5.escapes.iter().any(|e| e.kind == HaloEscapeKind::OutParamStore));
}

#[test]
fn coroutine_raii_rejects_double_drop_uaf_and_resume_after_complete() {
    let base_ir = format!(
        r#"
target datalayout = "{X86_64_DL}"
target triple = "x86_64-unknown-linux-gnu"
define void @safe_local() {{
entry:
  %f = alloca i64, align 8
  store i64 1, ptr %f, align 8
  ret void
}}
"#
    );
    let m = parse_llvm_ir(&base_ir).unwrap();
    let safe_halo = analyze_halo_taint_escape(&m, &m.functions["safe_local"], &[]);
    assert!(safe_halo.halo_safe);

    let mut model = CoroutineLoweringModel {
        coro_id: "test_coro".into(),
        states: vec![
            CoroutineState { state_id: 0, name: "init".into(), kind: "initial".into() },
            CoroutineState { state_id: 1, name: "done".into(), kind: "completed".into() },
        ],
        edges: vec![CoroutineEdge {
            from_state: 0,
            to_state: 1,
            kind: "complete".into(),
            requires_wake: false,
            wake_registered_ir: false,
            wake_registered_x86: false,
            is_internal_step: true,
            source_permitted: true,
        }],
        exit_paths: MANDATORY_EXIT_KINDS
            .iter()
            .map(|ek| ExitPathDropSummary {
                exit_kind: (*ek).to_string(),
                resources: vec![ResourceDropRecord {
                    resource_name: "holder".into(),
                    acquired: true,
                    ir_drops: 1,
                    x86_drops: 1,
                    expected_drops: 1,
                    use_after_drop_detected: false,
                    noexcept_preserved: true,
                }],
            })
            .collect(),
        saved_loans_valid: true,
        pin_addr_stable: true,
        halo_analysis: safe_halo,
        ir_cfg_acyclic: true,
        x86_cfg_acyclic: true,
        internal_step_bound: 4,
        fairness_premises: vec!["reactor fairness (#212)".into()],
    };

    let ok = verify_coroutine_raii_model(&model).unwrap();
    assert!(ok.violations.is_empty());
    assert!(!ok.progress.discharged_by_safety);

    // Negative 1: double-drop on unwind exit
    let mut dbl = model.clone();
    dbl.exit_paths[2].resources[0].x86_drops = 2;
    let r_dbl = verify_coroutine_raii_model(&dbl).unwrap();
    assert!(!r_dbl.single_drop_all_exits_ok);
    assert!(r_dbl.violations.iter().any(|v| v.contains("double-drop")));

    // Negative 2: use-after-drop + noexcept failure
    let mut uaf = model.clone();
    uaf.exit_paths[0].resources[0].use_after_drop_detected = true;
    uaf.exit_paths[0].resources[0].noexcept_preserved = false;
    let r_uaf = verify_coroutine_raii_model(&uaf).unwrap();
    assert!(!r_uaf.single_drop_all_exits_ok);
    assert!(!r_uaf.noexcept_ok);

    // Negative 3: resume-after-complete transition out of terminal state
    model.edges.push(CoroutineEdge {
        from_state: 1,
        to_state: 0,
        kind: "bad_resume".into(),
        requires_wake: false,
        wake_registered_ir: false,
        wake_registered_x86: false,
        is_internal_step: true,
        source_permitted: true,
    });
    let r_term = verify_coroutine_raii_model(&model).unwrap();
    assert!(!r_term.transitions_ok);
}

// ---------------------------------------------------------------------------
// 4. 5-Stage Executable Coverage Matrix & Fail-Closed Serde (#210)
// ---------------------------------------------------------------------------

#[test]
fn matrix_evaluator_positive_and_adversarial_negative_controls() {
    // Positive 1: Seastar 6-profile matrix with #219 boundary -> CompleteConditional (NEVER CompleteProved!)
    let seastar = build_canonical_matrix_fixture(MatrixRepoKind::Seastar, true);
    let rep = evaluate_executable_matrix(&seastar, Some(&seastar)).unwrap();
    assert_eq!(rep.overall_verdict, MatrixVerdict::CompleteConditional);
    assert!(rep.unobserved_profiles.is_empty());
    assert!(rep.clean_equals_incremental);
    assert!(!rep.progress.discharged_by_safety);

    // Positive 2: Rust 2-profile matrix without external boundaries -> CompleteProved
    let rust_m = build_canonical_matrix_fixture(MatrixRepoKind::RustDriver, false);
    let rep_r = evaluate_executable_matrix(&rust_m, Some(&rust_m)).unwrap();
    assert_eq!(rep_r.overall_verdict, MatrixVerdict::CompleteProved);

    // Negative 1: Partial profile coverage -> Incomplete (tracks unobserved profiles explicitly)
    let mut partial = seastar.clone();
    partial.cells.pop();
    let rep_p = evaluate_executable_matrix(&partial, None).unwrap();
    assert_eq!(rep_p.overall_verdict, MatrixVerdict::Incomplete);
    assert_eq!(rep_p.unobserved_profiles, vec!["c++26-release"]);

    // Negative 2: #219 boundary promotion to unconditional proved -> Violated
    let mut promoted = seastar.clone();
    promoted.cells[0].claimed_outcome = ProofStatus::Proved;
    let rep_prom = evaluate_executable_matrix(&promoted, None).unwrap();
    assert_eq!(rep_prom.overall_verdict, MatrixVerdict::Violated);

    // Negative 3: AnnotationStatus::Pending conflated with proved/conditional -> Violated
    let mut pending = seastar.clone();
    pending.cells[0].annotation_status = AnnotationStatus::Pending;
    let rep_pend = evaluate_executable_matrix(&pending, None).unwrap();
    assert_eq!(rep_pend.overall_verdict, MatrixVerdict::Violated);

    // Negative 4: Broken 5-stage handoff digest -> Violated
    let mut broken = seastar.clone();
    broken.cells[0].stages[2].out_digest = "f".repeat(64);
    let rep_brk = evaluate_executable_matrix(&broken, None).unwrap();
    assert_eq!(rep_brk.overall_verdict, MatrixVerdict::Violated);

    // Negative 5: Forbidden non-proof evidence kind (`hash-only`) -> Violated
    let mut hash_only = seastar.clone();
    hash_only.cells[0].stages[3].evidence_kind = "hash-only".into();
    let rep_ho = evaluate_executable_matrix(&hash_only, None).unwrap();
    assert_eq!(rep_ho.overall_verdict, MatrixVerdict::Violated);

    // Negative 6: Clean vs incremental replay divergence -> Violated
    let mut diverged = seastar.clone();
    diverged.cells[0].stages[4].outcome = ProofStatus::Violated;
    let rep_div = evaluate_executable_matrix(&seastar, Some(&diverged)).unwrap();
    assert_eq!(rep_div.overall_verdict, MatrixVerdict::Violated);
    assert!(!rep_div.clean_equals_incremental);

    // Negative 7: Promoted excluded architecture extension -> Violated
    let mut bad_ext = seastar.clone();
    bad_ext.excluded_extensions[0].status = BoundaryVerdict::Proved;
    let rep_ext = evaluate_executable_matrix(&bad_ext, None).unwrap();
    assert_eq!(rep_ext.overall_verdict, MatrixVerdict::Violated);
}

#[test]
fn fail_closed_deserialization_blocks_forbidden_states_and_unknown_fields() {
    // 1. MatrixStageEvidence rejects progress.discharged_by_safety = true
    let bad_stage = serde_json::json!({
        "stage": "llvm_ir",
        "evidence_kind": "checked-llvm-ir-correspondence",
        "outcome": "proved",
        "root_id": "r",
        "config_id": "c",
        "profile_id": "dev",
        "feature_set": [],
        "in_digest": "a".repeat(64),
        "out_digest": "b".repeat(64),
        "receipt_valid": true,
        "axioms_none": true,
        "holes_zero": true,
        "progress": {
            "outcome": "proved",
            "discharged_by_safety": true,
            "premises": []
        }
    });
    assert!(serde_json::from_value::<MatrixStageEvidence>(bad_stage).is_err());

    // 2. MatrixEvaluationReport rejects complete-proved with active boundaries
    let rep = evaluate_executable_matrix(
        &build_canonical_matrix_fixture(MatrixRepoKind::Seastar, true),
        None,
    )
    .unwrap();
    let mut val = serde_json::to_value(&rep).unwrap();
    val["overall_verdict"] = serde_json::json!("complete-proved");
    assert!(serde_json::from_value::<MatrixEvaluationReport>(val).is_err());

    // 3. Unknown field rejected on MatrixEvaluationReport
    let mut val_extra = serde_json::to_value(&rep).unwrap();
    val_extra["injected_bypass"] = serde_json::json!(true);
    assert!(serde_json::from_value::<MatrixEvaluationReport>(val_extra).is_err());

    // 4. Evidence structs reject unknown fields / malformed shapes fail-closed
    assert!(serde_json::from_str::<LlvmVerificationEvidence>("{}").is_err());
    assert!(serde_json::from_str::<X86VerificationEvidence>("{}").is_err());
    assert!(serde_json::from_str::<PilotEvidenceReceipt>("{}").is_err());
}
