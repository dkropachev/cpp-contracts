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

const X86_64_DL: &str =
    "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128";

// ---------------------------------------------------------------------------
// 0. Packaged .antt Library Manifest & Parity Against Python Reference Tree
// ---------------------------------------------------------------------------

#[test]
fn packaged_exec_antt_manifest_is_self_contained_and_constructive() {
    let digests = verify_embedded_exec_manifest().expect("embedded exec .antt manifest must verify");
    assert_eq!(digests.len(), 9);
    for lib in all_packaged_exec_libraries() {
        assert!(!lib.content.is_empty(), "empty embedded library `{}`", lib.id);
        assert_eq!(digests[lib.id], sha256_bytes(lib.content.as_bytes()));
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

#[test]
fn decoder_preserves_relocation_boundary_and_error_order() {
    let bytes = [0xe8, 0, 0, 0, 0, 0xe8, 0, 0, 0, 0];
    let patch = |offset, width| ElfRelocation {
        offset_in_function: offset,
        section_offset: offset,
        r_type: if width == 0 { 0 } else { 4 },
        r_type_name: if width == 0 {
            "R_X86_64_NONE"
        } else {
            "R_X86_64_PLT32"
        }
        .into(),
        patch_width: width,
        symbol_index: 1,
        symbol_name: "target".into(),
        symbol_bind: "GLOBAL".into(),
        symbol_type: "FUNC".into(),
        symbol_section: None,
        is_undefined: true,
        addend: 0,
    };
    let decode = |relocs: &[ElfRelocation]| decode_x86_64_function(&bytes, relocs, &[], false);
    let decoded = decode(&[patch(6, 4), patch(5, 0)]).unwrap();
    assert_eq!(decoded.instructions[0].relocation, Some(patch(5, 0)));
    assert_eq!(decoded.instructions[1].relocation, Some(patch(6, 4)));
    assert!(matches!(
        decode(&[patch(4, 4), patch(12, 4)]),
        Err(ExecError::Decode { offset: 4, message, .. }) if message.contains("stray")
    ));
    assert!(matches!(
        decode(&[patch(4, 4), patch(1, 4), patch(5, 0)]),
        Err(ExecError::Decode { offset: 0, message, .. }) if message.contains("multiple")
    ));

    // `movq $imm32, disp32(%rip)` (`48 c7 05 <disp32> <imm32>`) legitimately carries two
    // non-overlapping relocations (disp32 at +3..+7 and imm32 at +7..+11), whereas
    // overlapping relocations on the same instruction still fail closed.
    let mov_rip_imm = [0x48, 0xc7, 0x05, 0, 0, 0, 0, 0, 0, 0, 0];
    let decoded_dual = decode_x86_64_function(
        &mov_rip_imm,
        &[patch(7, 4), patch(3, 4)],
        &[],
        false,
    )
    .expect("movq disp32(%rip), imm32 accepts two non-overlapping relocations");
    assert_eq!(decoded_dual.instructions[0].relocation, Some(patch(3, 4)));
    assert_eq!(
        decoded_dual.instructions[0].secondary_relocation,
        Some(patch(7, 4))
    );
    assert!(matches!(
        decode_x86_64_function(&mov_rip_imm, &[patch(3, 4), patch(5, 4)], &[], false),
        Err(ExecError::Decode { offset: 0, message, .. }) if message.contains("multiple")
    ));
}

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
fn shared_text_object() -> Vec<u8> {
    let dir = tempfile::tempdir().unwrap();
    let src = dir.path().join("shared.s");
    let obj = dir.path().join("shared.o");
    std::fs::write(
        &src,
        r#"
.text
.globl early, late, alias
.type early,@function
.type late,@function
.type alias,@function
early: .quad 0,0
.size early, .-early
.quad 0
late:
alias:
    .quad 0,0
.size late, .-late
.size alias, .-alias
.reloc 32, R_X86_64_64, wide
.reloc 24, R_X86_64_NONE, marker
.reloc 24, R_X86_64_PC32, first
.reloc 24, R_X86_64_PC32, second
.reloc 16, R_X86_64_NONE, outside
.reloc 0, R_X86_64_PC32, start
.section .gcc_except_table.late,"a"
.byte 255,255,1,4,0,1,2,0
.section .rodata.late,"a"
.long .text+3-.
.section .note.GNU-stack,"",@progbits
"#,
    )
    .unwrap();
    assert!(std::process::Command::new("as")
        .arg(&src)
        .arg("-o")
        .arg(&obj)
        .status()
        .unwrap()
        .success());
    std::fs::read(obj).unwrap()
}

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
#[test]
fn shared_text_relocations_preserve_aliases_ties_and_straddles() {
    let bytes = shared_text_object();
    let obj = parse_elf64_object_bytes(&bytes, "shared.o").unwrap();
    assert_eq!(obj.functions["early"].relocations.len(), 1);
    let late = &obj.functions["late"].relocations;
    assert_eq!(late, &obj.functions["alias"].relocations);
    assert_eq!(
        late.iter()
            .map(|r| (r.offset_in_function, r.symbol_name.as_str()))
            .collect::<Vec<_>>(),
        [(0, "marker"), (0, "first"), (0, "second"), (8, "wide")]
    );
    let rela = obj
        .sections
        .iter()
        .find(|s| s.name == ".rela.text")
        .unwrap();
    // Move the eight-byte patch to straddle either edge by one byte.
    for offset in [9u64, 17] {
        let mut changed = bytes.clone();
        let pos = (rela.sh_offset..rela.sh_offset + rela.sh_size)
            .step_by(24)
            .find(|&off| changed[off..off + 8] == 32u64.to_le_bytes())
            .unwrap();
        changed[pos..pos + 8].copy_from_slice(&offset.to_le_bytes());
        let err = parse_elf64_object_bytes(&changed, "shared.o").unwrap_err();
        assert!(err.to_string().contains("straddles function"), "{err}");
    }
}

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
#[test]
fn event_index_validates_only_matching_tables_and_counts_empty_rela_headers() {
    use contracts_exec::rust_m2::{extract_event_tables, EventObjectTables, EventTableIndex};

    let bytes = shared_text_object();
    let mut obj = parse_elf64_object_bytes(&bytes, "shared.o").unwrap();
    let query = |obj: &ElfObjectArtifact, name: &str| {
        extract_event_tables(&EventTableIndex::new(obj, &bytes), &obj.functions[name])
    };
    let tables = query(&obj, "late").unwrap();
    assert_eq!(tables.jump_targets, [3]);
    assert_eq!(tables.unwind_pads[0].landing_pad, 2);
    let section = |name: &str| {
        obj.sections
            .iter()
            .find(|s| s.name == name)
            .unwrap()
            .clone()
    };
    let lsda = section(".gcc_except_table.late");
    let mut rel = section(".rela.rodata.late");
    rel.sh_size = 0;
    obj.sections.push(rel.clone());
    obj.sections.push(lsda.clone());
    assert_eq!(query(&obj, "alias").unwrap(), EventObjectTables::default());
    let error = || query(&obj, "late").unwrap_err().to_string();
    assert!(error().contains("expected unique `.rela`"));
    obj.sections.remove(obj.sections.len() - 2);
    assert!(query(&obj, "late")
        .unwrap_err()
        .to_string()
        .contains("duplicate table"));
    obj.sections.pop();
    rel.sh_info = lsda.index as u32;
    obj.sections.push(rel);
    assert!(query(&obj, "late")
        .unwrap_err()
        .to_string()
        .contains("relocated LSDA"));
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

    let single = evaluate_executable_matrix(&seastar, None).unwrap();
    assert_eq!(single.overall_verdict, MatrixVerdict::Incomplete);
    assert!(!single.clean_equals_incremental);
    assert!(single.incremental_semantic_digest.is_empty());

    let mut missing_proof = seastar.clone();
    missing_proof.cells[0].stages[1].outcome = ProofStatus::Unproved;
    missing_proof.cells[0].claimed_outcome = ProofStatus::Unproved;
    let report = evaluate_executable_matrix(&missing_proof, Some(&missing_proof)).unwrap();
    assert_eq!(report.overall_verdict, MatrixVerdict::Incomplete);
    assert!(!report.evaluated_cells[0].stages_sound);
    missing_proof.cells[0].stages[1].receipt_valid = false;
    let invalid = evaluate_executable_matrix(&missing_proof, None).unwrap();
    assert_eq!(invalid.overall_verdict, MatrixVerdict::Violated);

    // Positive 2: Rust 2-profile matrix without external boundaries -> CompleteProved
    let rust_m = build_canonical_matrix_fixture(MatrixRepoKind::Rust, false);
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

// ---------------------------------------------------------------------------
// 5. Review Cycle 1 Regression Tests (Findings #1–#9)
// ---------------------------------------------------------------------------

#[test]
fn review1_finding1_x86_nonvacuous_mexpr_bare_ret_movsbl_and_buf_append() {
    let declared = vec!["x86-64".to_string(), "cmov".to_string()];

    // 1. Bare `ret` (0xC3) MUST fail as Violated for ALL three BehaviorKinds!
    for spec in [
        SourceFunctionSpec::scalar_convert_add(ProjectLanguage::Cpp, "release", 2),
        SourceFunctionSpec::slice_lookup(ProjectLanguage::Cpp, "release", 2),
        SourceFunctionSpec::buf_append(ProjectLanguage::Cpp, "release", 2),
    ] {
        let bare_ret = synthetic_obj(&spec.function_name, vec![0xC3]);
        let (res, _, _) = check_x86_64_refinement(&bare_ret, &spec, &declared, None).unwrap();
        assert_eq!(
            res.refinement_status,
            ProofStatus::Violated,
            "bare `ret` must be Violated for {}",
            spec.function_name
        );
    }

    // 2. `movsbl eax, byte ptr [rdi + rdx]` (0F BE 04 17) MUST be caught even wrapped in zext 32->64!
    // cmp rdx, rsi (48 39 F2); jae +5 (73 05); movsbl eax, [rdi+rdx] (0F BE 04 17); ret (C3); mov eax, -1 (B8 FF FF FF FF); ret (C3)
    let slice_spec = SourceFunctionSpec::slice_lookup(ProjectLanguage::Cpp, "release", 2);
    let movsbl_obj = synthetic_obj(
        "slice_lookup",
        vec![
            0x48, 0x39, 0xF2, 0x73, 0x05, 0x0F, 0xBE, 0x04, 0x17, 0xC3, 0xB8, 0xFF, 0xFF, 0xFF,
            0xFF, 0xC3,
        ],
    );
    let (res_sext, _, _) =
        check_x86_64_refinement(&movsbl_obj, &slice_spec, &declared, None).unwrap();
    assert_eq!(res_sext.refinement_status, ProofStatus::Violated);
    assert!(
        res_sext.violations.iter().any(|v| v.contains("movsbl")),
        "expected movsbl violation, got {:?}",
        res_sext.violations
    );
    assert!(
        res_sext
            .extracted_x86_mexpr
            .as_deref()
            .unwrap_or("")
            .contains("m_sext"),
        "extracted MExpr must reflect actual movsbl m_sext, got {:?}",
        res_sext.extracted_x86_mexpr
    );
    assert_ne!(res_sext.extracted_x86_mexpr, res_sext.expected_llvm_mexpr);

    // 3. Valid `movzbl eax, byte ptr [rdi + rdx]` (0F B6 04 17) passes and derives real MExpr
    let movzbl_obj = synthetic_obj(
        "slice_lookup",
        vec![
            0x48, 0x39, 0xF2, 0x73, 0x05, 0x0F, 0xB6, 0x04, 0x17, 0xC3, 0xB8, 0xFF, 0xFF, 0xFF,
            0xFF, 0xC3,
        ],
    );
    let (res_zext, _, _) =
        check_x86_64_refinement(&movzbl_obj, &slice_spec, &declared, None).unwrap();
    assert_eq!(
        res_zext.refinement_status,
        ProofStatus::Proved,
        "violations={:?}",
        res_zext.violations
    );
    assert!(res_zext
        .extracted_x86_mexpr
        .as_deref()
        .unwrap()
        .contains("m_zext 8 32 (m_mem 0 (m_param 2))"));

    // 4. Unguarded `buf_append` (stores without len < cap branch) MUST fail as Violated!
    // mov rax, [rdi+8] (48 8B 47 08); mov rcx, [rdi] (48 8B 0F); mov [rcx+rax], sil (40 88 34 01);
    // add rax, 1 (48 83 C0 01); mov [rdi+8], rax (48 89 47 08); mov al, 1 (B0 01); ret (C3)
    let buf_spec = SourceFunctionSpec::buf_append(ProjectLanguage::Cpp, "release", 2);
    let unguarded_buf = synthetic_obj(
        "buf_append",
        vec![
            0x48, 0x8B, 0x47, 0x08, 0x48, 0x8B, 0x0F, 0x40, 0x88, 0x34, 0x01, 0x48, 0x83, 0xC0,
            0x01, 0x48, 0x89, 0x47, 0x08, 0xB0, 0x01, 0xC3,
        ],
    );
    let (res_ubuf, _, _) =
        check_x86_64_refinement(&unguarded_buf, &buf_spec, &declared, None).unwrap();
    assert_eq!(res_ubuf.refinement_status, ProofStatus::Violated);
}

#[test]
fn review1_finding2_llvm_signature_slice_buf_poison_assume_lifetime_and_align() {
    let scalar_spec = SourceFunctionSpec::scalar_convert_add(ProjectLanguage::Cpp, "release", 2);
    let slice_spec = SourceFunctionSpec::slice_lookup(ProjectLanguage::Cpp, "release", 2);
    let buf_spec = SourceFunctionSpec::buf_append(ProjectLanguage::Cpp, "release", 2);

    // 1. Signature mismatch: wrong return type (i32 instead of i64)
    let bad_ret_ir = format!(
        r#"
target datalayout = "{X86_64_DL}"
target triple = "x86_64-unknown-linux-gnu"
define i32 @scalar_convert_add(i32 %a, i32 %b) {{
entry:
  %sum = add i32 %a, %b
  ret i32 %sum
}}
"#
    );
    let r = check_llvm_correspondence(&parse_llvm_ir(&bad_ret_ir).unwrap(), &scalar_spec, None)
        .unwrap();
    assert_eq!(r.llvm_refinement, ProofStatus::Violated);

    // 2. SliceLookup: OOB returns 0 instead of -1, and sext instead of zext
    let bad_slice_oob = format!(
        r#"
target datalayout = "{X86_64_DL}"
target triple = "x86_64-unknown-linux-gnu"
define i32 @slice_lookup(ptr %data, i64 %len, i64 %idx) {{
entry:
  %cmp = icmp ult i64 %idx, %len
  br i1 %cmp, label %inb, label %oob
inb:
  %p = getelementptr i8, ptr %data, i64 %idx
  %b = load i8, ptr %p, align 1
  %z = zext i8 %b to i32
  ret i32 %z
oob:
  ret i32 0
}}
"#
    );
    let r_sl_oob =
        check_llvm_correspondence(&parse_llvm_ir(&bad_slice_oob).unwrap(), &slice_spec, None)
            .unwrap();
    assert_eq!(r_sl_oob.llvm_refinement, ProofStatus::Violated);

    let bad_slice_sext = bad_slice_oob
        .replace("zext i8 %b to i32", "sext i8 %b to i32")
        .replace("ret i32 0", "ret i32 -1");
    let r_sl_sext =
        check_llvm_correspondence(&parse_llvm_ir(&bad_slice_sext).unwrap(), &slice_spec, None)
            .unwrap();
    assert_eq!(r_sl_sext.llvm_refinement, ProofStatus::Violated);

    // 3. BufferAppend: increments len by +99 instead of +1
    let bad_buf_99 = format!(
        r#"
target datalayout = "{X86_64_DL}"
target triple = "x86_64-unknown-linux-gnu"
define i1 @buf_append(ptr %b, i8 %val) {{
entry:
  %p_len = getelementptr i8, ptr %b, i64 8
  %len = load i64, ptr %p_len, align 8
  %p_cap = getelementptr i8, ptr %b, i64 16
  %cap = load i64, ptr %p_cap, align 8
  %ok = icmp ult i64 %len, %cap
  br i1 %ok, label %app, label %full
app:
  %data = load ptr, ptr %b, align 8
  %dst = getelementptr i8, ptr %data, i64 %len
  store i8 %val, ptr %dst, align 1
  %next = add i64 %len, 99
  store i64 %next, ptr %p_len, align 8
  ret i1 true
full:
  ret i1 false
}}
"#
    );
    let r_b99 =
        check_llvm_correspondence(&parse_llvm_ir(&bad_buf_99).unwrap(), &buf_spec, None).unwrap();
    assert_eq!(r_b99.llvm_refinement, ProofStatus::Violated);

    // 4. BufferAppend: unguarded `mul nuw` / `nneg` poison flags MUST NOT be waived by allow_nuw_add!
    let bad_buf_mul_nuw = bad_buf_99.replace("add i64 %len, 99", "mul nuw i64 %len, 1");
    let r_bmul =
        check_llvm_correspondence(&parse_llvm_ir(&bad_buf_mul_nuw).unwrap(), &buf_spec, None)
            .unwrap();
    assert_eq!(r_bmul.llvm_refinement, ProofStatus::Violated);

    let bad_nneg = format!(
        r#"
target datalayout = "{X86_64_DL}"
target triple = "x86_64-unknown-linux-gnu"
define i64 @scalar_convert_add(i32 %a, i32 %b) {{
entry:
  %sum = add i32 %a, %b
  %ext = zext nneg i32 %sum to i64
  ret i64 %ext
}}
"#
    );
    let r_nneg =
        check_llvm_correspondence(&parse_llvm_ir(&bad_nneg).unwrap(), &scalar_spec, None).unwrap();
    assert_eq!(r_nneg.llvm_refinement, ProofStatus::Violated);

    // 5. Unproved `call void @llvm.assume(i1 false)` MUST fail closed (NOT debug no-op!)
    let bad_assume = format!(
        r#"
target datalayout = "{X86_64_DL}"
target triple = "x86_64-unknown-linux-gnu"
define i64 @scalar_convert_add(i32 %a, i32 %b) {{
entry:
  call void @llvm.assume(i1 false)
  %sum = add i32 %a, %b
  %ext = zext i32 %sum to i64
  ret i64 %ext
}}
"#
    );
    let r_ass =
        check_llvm_correspondence(&parse_llvm_ir(&bad_assume).unwrap(), &scalar_spec, None)
            .unwrap();
    assert_eq!(r_ass.llvm_refinement, ProofStatus::Violated);

    // 6. Alloca alignment violation (`alloca i32, align 4` loaded with `align 8`)
    let bad_alloca_align = format!(
        r#"
target datalayout = "{X86_64_DL}"
target triple = "x86_64-unknown-linux-gnu"
define i64 @scalar_convert_add(i32 %a, i32 %b) {{
entry:
  %slot = alloca i32, align 4
  store i32 %a, ptr %slot, align 4
  %v = load i32, ptr %slot, align 8
  %sum = add i32 %v, %b
  %ext = zext i32 %sum to i64
  ret i64 %ext
}}
"#
    );
    let r_aa =
        check_llvm_correspondence(&parse_llvm_ir(&bad_alloca_align).unwrap(), &scalar_spec, None)
            .unwrap();
    assert_eq!(r_aa.llvm_refinement, ProofStatus::Violated);

    // 7. Lifetime restart clears stale stack contents -> reading without re-store is uninit UB!
    let stale_lifetime = format!(
        r#"
target datalayout = "{X86_64_DL}"
target triple = "x86_64-unknown-linux-gnu"
define i64 @scalar_convert_add(i32 %a, i32 %b) {{
entry:
  %slot = alloca i32, align 4
  store i32 %a, ptr %slot, align 4
  call void @llvm.lifetime.end.p0(i64 4, ptr %slot)
  call void @llvm.lifetime.start.p0(i64 4, ptr %slot)
  %v = load i32, ptr %slot, align 4
  %sum = add i32 %v, %b
  %ext = zext i32 %sum to i64
  ret i64 %ext
}}
"#
    );
    let r_lt =
        check_llvm_correspondence(&parse_llvm_ir(&stale_lifetime).unwrap(), &scalar_spec, None)
            .unwrap();
    assert_eq!(r_lt.llvm_refinement, ProofStatus::Violated);
}

#[test]
fn review1_finding3_x86_tail_call_inc_rflags_prefixes_lock_and_elf_overflow() {
    let baseline = vec!["x86-64".to_string()];
    let spec = SourceFunctionSpec::scalar_convert_add(ProjectLanguage::Cpp, "release", 2);

    // 1. Relocated tail-call `jmp` MUST NOT silently fall through as NOP!
    let tail_reloc = ElfRelocation {
        offset_in_function: 1,
        section_offset: 1,
        r_type: 4,
        r_type_name: "R_X86_64_PLT32".into(),
        patch_width: 4,
        symbol_index: 1,
        symbol_name: "evil_tail_callee".into(),
        symbol_bind: "GLOBAL".into(),
        symbol_type: "FUNC".into(),
        symbol_section: None,
        is_undefined: true,
        addend: -4,
    };
    let dec_tail =
        decode_x86_64_function(&[0xE9, 0x00, 0x00, 0x00, 0x00, 0xC3], &[tail_reloc], &baseline, false)
            .unwrap();
    assert!(matches!(
        execute_x86_64_symbolic(&dec_tail, &spec, 64),
        Err(ExecError::X86Unsupported(_))
    ));

    // 2. `0xFF 0xC0` (`inc eax`) and `0xFF 0xC8` (`dec eax`) decode as 32-bit (NOT 64-bit!)
    let dec_inc = decode_x86_64_function(&[0xFF, 0xC0, 0xFF, 0xC8, 0xC3], &[], &baseline, false)
        .unwrap();
    assert_eq!(dec_inc.instructions[0].mnemonic, "inc");
    assert_eq!(dec_inc.instructions[0].op_bits, 32);
    assert_eq!(dec_inc.instructions[1].mnemonic, "dec");
    assert_eq!(dec_inc.instructions[1].op_bits, 32);

    // 3. `XFlags::Add` `je` tests `(lhs + rhs) == 0` (NOT `lhs == rhs`)!
    // `add edi, esi` (01 F7); `je +2` (74 02); `xor eax, eax` (31 C0); `ret` (C3)
    let dec_add_je =
        decode_x86_64_function(&[0x01, 0xF7, 0x74, 0x02, 0x31, 0xC0, 0xC3], &[], &baseline, false)
            .unwrap();
    let sum_add_je = execute_x86_64_symbolic(&dec_add_je, &spec, 64).unwrap();
    assert_eq!(sum_add_je.return_paths.len(), 2);
    for p in &sum_add_je.return_paths {
        let cond = &p.conditions[0];
        assert!(
            matches!(cond.rhs, contracts_exec::target_x86_64::XExpr::Const { value: 0, .. }),
            "Add je condition must compare sum against 0, got {cond:?}"
        );
    }

    // 4. `imul` leaves ZF/SF undefined -> `je` after `imul` fails closed!
    // `0F AF FE` = `imul edi, esi`; `74 02` = `je +2`; `31 C0` = `xor eax, eax`; `C3` = `ret`
    let dec_imul =
        decode_x86_64_function(&[0x0F, 0xAF, 0xFE, 0x74, 0x02, 0x31, 0xC0, 0xC3], &[], &baseline, false)
            .unwrap();
    assert!(matches!(
        execute_x86_64_symbolic(&dec_imul, &spec, 64),
        Err(ExecError::X86Violation(_))
    ));

    // 5. `F2`/`F3` on non-`endbr64` `0x0F` opcode rejected fail-closed
    assert!(decode_x86_64_function(&[0xF3, 0x0F, 0xB6, 0x07, 0xC3], &[], &baseline, false).is_err());
    assert!(decode_x86_64_function(&[0xF2, 0x0F, 0xB6, 0x07, 0xC3], &[], &baseline, false).is_err());

    // 6. `0x66 0xA9 0x01 0x00` (`test ax, 1`) reads exact 2-byte immediate followed by `ret`
    let dec_test16 =
        decode_x86_64_function(&[0x66, 0xA9, 0x01, 0x00, 0xC3], &[], &baseline, false).unwrap();
    assert_eq!(dec_test16.instructions.len(), 2);
    assert_eq!(dec_test16.instructions[0].mnemonic, "test");
    assert_eq!(dec_test16.instructions[0].op_bits, 16);
    assert_eq!(dec_test16.instructions[0].length, 4);

    // 7. `0xF0` (`LOCK`) on non-memory / non-LOCKable instructions rejected fail-closed
    assert!(decode_x86_64_function(&[0xF0, 0x90, 0xC3], &[], &baseline, false).is_err()); // lock nop
    assert!(decode_x86_64_function(&[0xF0, 0xC3], &[], &baseline, false).is_err()); // lock ret
    assert!(decode_x86_64_function(&[0xF0, 0x83, 0xC8, 0x00, 0xC3], &[], &baseline, false).is_err()); // lock or eax, 0

    // 8. Crafted ELF64 header with u64::MAX `e_phoff` fails cleanly without integer overflow panic!
    let mut overflow_elf = vec![0u8; 64];
    overflow_elf[0..4].copy_from_slice(b"\x7fELF");
    overflow_elf[4] = 2; // 64-bit
    overflow_elf[5] = 1; // little endian
    overflow_elf[6] = 1;
    overflow_elf[16..18].copy_from_slice(&3u16.to_le_bytes()); // ET_DYN
    overflow_elf[18..20].copy_from_slice(&62u16.to_le_bytes()); // EM_X86_64
    overflow_elf[32..40].copy_from_slice(&u64::MAX.to_le_bytes()); // e_phoff = MAX
    overflow_elf[54..56].copy_from_slice(&56u16.to_le_bytes()); // e_phentsize
    overflow_elf[56..58].copy_from_slice(&1u16.to_le_bytes()); // e_phnum
    assert!(contracts_exec::target_x86_64::inspect_elf64_executable_bytes(
        &overflow_elf,
        "<overflow>"
    )
    .is_err());
}

#[test]
fn review1_finding4_halo_gep_invoke_atomic_and_tso_unknown_unaligned_multistore() {
    // 1. HALO escape through GEP-addressed local slot -> reload -> @global store
    let gep_escape_ir = format!(
        r#"
target datalayout = "{X86_64_DL}"
target triple = "x86_64-unknown-linux-gnu"
@g_leak = global ptr null, align 8
define void @gep_escape() {{
entry:
  %frame = alloca [16 x i8], align 8
  %box = alloca [2 x ptr], align 8
  %slot1 = getelementptr ptr, ptr %box, i64 1
  store ptr %frame, ptr %slot1, align 8
  %reloaded = load ptr, ptr %slot1, align 8
  store ptr %reloaded, ptr @g_leak, align 8
  ret void
}}
"#
    );
    let m_gep = parse_llvm_ir(&gep_escape_ir).unwrap();
    let h_gep = analyze_halo_taint_escape(&m_gep, &m_gep.functions["gep_escape"], &[]);
    assert!(!h_gep.halo_safe, "GEP-addressed local slot escape must be caught");
    assert!(h_gep.escapes.iter().any(|e| e.kind == HaloEscapeKind::GlobalStore));

    // 2. HALO escape through `invoke` + `insertvalue`/`extractvalue` + `atomicrmw`
    let invoke_escape_ir = format!(
        r#"
target datalayout = "{X86_64_DL}"
target triple = "x86_64-unknown-linux-gnu"
declare void @ext_sink(ptr)
define void @invoke_escape() {{
entry:
  %frame = alloca [16 x i8], align 8
  %agg = insertvalue {{ ptr, i64 }} undef, ptr %frame, 0
  %p = extractvalue {{ ptr, i64 }} %agg, 0
  invoke void @ext_sink(ptr %p) to label %ok unwind label %lpad
ok:
  ret void
lpad:
  %lp = landingpad {{ ptr, i32 }} cleanup
  ret void
}}
"#
    );
    let m_inv = parse_llvm_ir(&invoke_escape_ir).unwrap();
    let h_inv = analyze_halo_taint_escape(&m_inv, &m_inv.functions["invoke_escape"], &[]);
    assert!(!h_inv.halo_safe, "invoke + insert/extractvalue escape must be caught");
    assert!(h_inv.escapes.iter().any(|e| e.kind == HaloEscapeKind::ExternalCall));

    let armw_escape_ir = format!(
        r#"
target datalayout = "{X86_64_DL}"
target triple = "x86_64-unknown-linux-gnu"
@g_atomic = global i64 0, align 8
define void @armw_escape(ptr %out) {{
entry:
  %frame = alloca i64, align 8
  %old = atomicrmw xchg ptr %out, ptr %frame seq_cst, align 8
  ret void
}}
"#
    );
    let m_armw = parse_llvm_ir(&armw_escape_ir).unwrap();
    let h_armw = analyze_halo_taint_escape(&m_armw, &m_armw.functions["armw_escape"], &[]);
    assert!(!h_armw.halo_safe, "atomicrmw out-param escape must be caught");

    // 3. TSO: unknown instruction, i128 atomic, and unaligned atomic fail closed!
    let bad_atomic_ir = format!(
        r#"
target datalayout = "{X86_64_DL}"
target triple = "x86_64-unknown-linux-gnu"
define void @bad_atomics(ptr %p) {{
entry:
  store atomic i64 1, ptr %p seq_cst, align 4
  store atomic i128 1, ptr %p seq_cst, align 16
  %x = bogus_unmodeled_op i64 1, 2
  ret void
}}
"#
    );
    let m_ba = parse_llvm_ir(&bad_atomic_ir).unwrap();
    let (_, viols) = extract_llvm_memory_events(&m_ba, "bad_atomics").unwrap();
    assert!(
        viols.iter().any(|v| v.contains("unaligned")),
        "expected unaligned atomic violation, got {viols:?}"
    );
    assert!(
        viols.iter().any(|v| v.contains("i128")),
        "expected i128 atomic width violation, got {viols:?}"
    );
    assert!(
        viols.iter().any(|v| v.contains("unknown LLVM instruction")),
        "expected Unknown instruction violation, got {viols:?}"
    );

    // 4. TSO: multi-store where 1st is SeqCst `xchg` and 2nd is bare `mov` MUST FAIL!
    let two_sc_ir = vec![
        LlvmMemEvent {
            index: 0,
            kind: "atomic_store".into(),
            ordering: MemOrder::SeqCst,
            failure_ordering: None,
            syncscope: None,
            symbol: None,
        },
        LlvmMemEvent {
            index: 1,
            kind: "atomic_store".into(),
            ordering: MemOrder::SeqCst,
            failure_ordering: None,
            syncscope: None,
            symbol: None,
        },
    ];
    let one_xchg_one_mov = vec![
        X86MemEvent {
            index: 0,
            offset: 0,
            event: X86MemEventKind::X86Xchg,
            mnemonic: "xchg".into(),
            symbol: None,
        },
        X86MemEvent {
            index: 1,
            offset: 4,
            event: X86MemEventKind::X86MovStore,
            mnemonic: "mov".into(),
            symbol: None,
        },
    ];
    let req = AtomicLoweringRequirement {
        operation: "store".into(),
        required_ordering: MemOrder::SeqCst,
    };
    let multi_res =
        verify_tso_memory_ordering(&two_sc_ir, &one_xchg_one_mov, "two_sc_stores", &req);
    assert!(
        !multi_res.passed,
        "second downgraded SeqCst store MUST NOT pass behind first xchg"
    );
}

#[test]
fn review1_finding6_matrix_complete_conditional_serde_duplicates_and_utf8_safety() {
    // 1. Custom Deserialize rejects `complete-conditional` with violations or unobserved profiles!
    let spec = build_canonical_matrix_fixture(MatrixRepoKind::Seastar, true);
    let rep = evaluate_executable_matrix(&spec, Some(&spec)).unwrap();
    let mut forged = serde_json::to_value(&rep).unwrap();
    forged["overall_verdict"] = serde_json::json!("complete-conditional");
    forged["unobserved_profiles"] = serde_json::json!(["c++26-release"]);
    assert!(serde_json::from_value::<MatrixEvaluationReport>(forged).is_err());

    let mut forged_v = serde_json::to_value(&rep).unwrap();
    forged_v["violations"] = serde_json::json!(["forged violation"]);
    assert!(serde_json::from_value::<MatrixEvaluationReport>(forged_v).is_err());

    // 2. Duplicate (root_id, config_id, profile_id) cell key rejected!
    let mut dup_spec = spec.clone();
    dup_spec.cells.push(dup_spec.cells[0].clone());
    assert!(evaluate_executable_matrix(&dup_spec, None).is_err());

    // 3. Semantic digest detects artifact_digest drift between clean & incremental!
    let mut inc_drift = spec.clone();
    let new_art = sha256_bytes(b"different-incremental-artifact");
    inc_drift.cells[0].stages[4].out_digest = new_art.clone();
    inc_drift.cells[0].artifact_digest = new_art;
    let drift_rep = evaluate_executable_matrix(&spec, Some(&inc_drift)).unwrap();
    assert!(!drift_rep.clean_equals_incremental);
    assert_eq!(drift_rep.overall_verdict, MatrixVerdict::Violated);

    // 4. Invalid stages[0].in_digest rejected!
    let mut bad_in = spec.clone();
    bad_in.cells[0].stages[0].in_digest = "not-a-sha256".to_string();
    let bad_in_rep = evaluate_executable_matrix(&bad_in, None).unwrap();
    assert_eq!(bad_in_rep.overall_verdict, MatrixVerdict::Violated);

    // 5. Non-ASCII UTF-8 input to hex64_to_nat NEVER panics!
    assert_eq!(contracts_exec::matrix::hex64_to_nat("🦀🦀🦀🦀🦀🦀"), 1);
}

#[test]
fn review1_finding8_parser_malformed_token_gep_overflow_and_extract_flags() {
    // 1. Malformed single "(" token in parameter attributes does not panic!
    let bad_attr_ir = format!(
        r#"
target datalayout = "{X86_64_DL}"
target triple = "x86_64-unknown-linux-gnu"
define void @weird(ptr ( %p) {{
entry:
  ret void
}}
"#
    );
    let _ = parse_llvm_ir(&bad_attr_ir);

    // 2. GEP index overflow fails cleanly without panic or silent wrap!
    let dl = DataLayout::parse(X86_64_DL).unwrap();
    let named = BTreeMap::new();
    let arr_ty = parse_llvm_type("[1024 x i64]").unwrap();
    let gep_err = compute_gep_offset(
        &arr_ty,
        &[(LlvmType::Int(128), i128::MAX.to_string())],
        &dl,
        &named,
    );
    assert!(gep_err.is_err());

    // 3. Conflicting -O / --target flags in extra_flags rejected fail-closed!
    let tmp = tempfile::TempDir::new().unwrap();
    let src = tmp.path().join("t.cpp");
    std::fs::write(&src, "int f() { return 0; }\n").unwrap();
    let out_ll = tmp.path().join("t.ll");
    let prof = contracts_exec::llvm_ir::BuildProfile::standard(
        ProjectLanguage::Cpp,
        "release",
        Some(std::path::PathBuf::from("/bin/true")),
    )
    .unwrap();
    assert!(contracts_exec::llvm_ir::extract_llvm_ir(&src, &out_ll, &prof, &["-O0".into()]).is_err());
    assert!(contracts_exec::llvm_ir::extract_llvm_ir(
        &src,
        &out_ll,
        &prof,
        &["--target=aarch64-unknown-linux-gnu".into()],
    )
    .is_err());
}

#[test]
fn llvm_parser_handles_multiline_landingpad_and_resume_and_x86_decodes_sse2_moves() {
    // 1. Multi-line `landingpad` + `catch ptr null` + `resume` terminator from Clang `-fexceptions`
    let ir = r#"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

define void @eh_test() personality ptr @__gxx_personality_v0 {
entry:
  invoke void @callee()
          to label %ok unwind label %lpad
ok:
  ret void
lpad:
  %lp = landingpad { ptr, i32 }
          cleanup
          catch ptr null
  resume { ptr, i32 } %lp
}
"#;
    let m = parse_llvm_ir(ir).expect("valid EH LLVM IR");
    let (_, viols) = extract_llvm_memory_events(&m, "eh_test").expect("mem event extraction");
    assert!(viols.is_empty(), "expected 0 unmodeled EH violations, got {viols:?}");

    // 2. Baseline SSE2 zeroing + 128-bit moves emitted by `clang++ -O2`:
    //    `0F 57 C0` (xorps xmm0, xmm0), `0F 11 07` (movups [rdi], xmm0),
    //    `0F 29 04 24` (movaps [rsp], xmm0), `C3` (ret)
    let code: &[u8] = &[0x0F, 0x57, 0xC0, 0x0F, 0x11, 0x07, 0x0F, 0x29, 0x04, 0x24, 0xC3];
    let feats = vec!["x86-64".to_string(), "sse2".to_string()];
    let dec = decode_x86_64_function(code, &[], &feats, false).expect("decode SSE2");
    assert!(dec.unadvertised_features.is_empty());
    let mnems: Vec<&str> = dec.instructions.iter().map(|i| i.mnemonic.as_str()).collect();
    assert_eq!(mnems, vec!["xorps", "movups", "movaps", "ret"]);
    assert!(dec.required_features.contains(&"sse2".to_string()));
}

#[test]
fn generic_matrix_binds_stage_semantics_and_replay_context() {
    let spec = build_canonical_matrix_fixture(MatrixRepoKind::Generic, true);
    let evaluate = |s: &contracts_exec::matrix::ExecutableMatrixSpec| {
        evaluate_executable_matrix(s, Some(s))
            .unwrap()
            .overall_verdict
    };
    assert_eq!(evaluate(&spec), MatrixVerdict::CompleteConditional);
    for kind in [
        "model-only",
        "declaration-only",
        "checked-source-sidecar",
        "unknown",
    ] {
        let mut invalid = spec.clone();
        invalid.cells[0].stages[2].evidence_kind = kind.into();
        assert_eq!(evaluate(&invalid), MatrixVerdict::Violated);
    }
    let mut unknown = spec.clone();
    unknown.boundaries.clear();
    assert_eq!(evaluate(&unknown), MatrixVerdict::Violated);
    let mut missing = spec.clone();
    missing.boundaries[0].assumptions.clear();
    assert_eq!(evaluate(&missing), MatrixVerdict::Violated);
    let mut changes = vec![spec.clone(); 4];
    changes[0].matrix_id.push_str("-another");
    changes[1].cells[0].stages[0]
        .progress
        .premises
        .push("extra premise".into());
    changes[2].cells[0].present_symbols_count += 1;
    changes[3].cells[0].cell_id.push_str("-other");
    for changed in changes {
        let report = evaluate_executable_matrix(&spec, Some(&changed)).unwrap();
        assert!(!report.clean_equals_incremental);
        assert_eq!(report.overall_verdict, MatrixVerdict::Violated);
    }
}

#[test]
fn compiled_pilots_cannot_replace_preservation_or_claim_unconditional_success() {
    use contracts_exec::matrix::MatrixScope;
    let mut spec = build_canonical_matrix_fixture(MatrixRepoKind::Generic, true);
    spec.scope = MatrixScope::CompiledPilot;
    let evaluate = |s: &contracts_exec::matrix::ExecutableMatrixSpec| {
        evaluate_executable_matrix(s, Some(s)).unwrap().overall_verdict
    };
    assert_eq!(evaluate(&spec), MatrixVerdict::Violated);
    for cell in &mut spec.cells {
        for (st, stage) in cell.stages.iter_mut().zip(spec.scope.stages()) {
            st.stage = stage;
            st.evidence_kind = stage.evidence_kind().into();
            st.outcome = ProofStatus::Conditional;
        }
    }
    assert_eq!(evaluate(&spec), MatrixVerdict::CompleteConditional);
    let mut promoted = spec.clone();
    promoted.cells[0].stages[0].outcome = ProofStatus::Proved;
    assert_eq!(evaluate(&promoted), MatrixVerdict::Violated);
    let mut relabeled = spec.clone();
    relabeled.scope = MatrixScope::Preservation;
    assert_eq!(evaluate(&relabeled), MatrixVerdict::Violated);
    let report = evaluate_executable_matrix(&spec, Some(&relabeled)).unwrap();
    assert!(!report.clean_equals_incremental);
    assert_eq!(report.overall_verdict, MatrixVerdict::Violated);
}
