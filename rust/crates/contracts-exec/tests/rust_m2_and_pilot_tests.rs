//! Comprehensive positive & adversarial negative tests for Phase 4 (#328 Part 1):
//!   - `rust_m2::llvm` (partition observation, standalone lowering, inline regions, receipts)
//!   - `rust_m2::machine` (Rattle checksum, standalone & inline x86-64 refinement, codegen certs)
//!   - `rust_m2::linkage` (GNU `ar` `.rlib`, ELF64 envelope/tables, static/runtime link, loaded tags, ABI/boundaries)
//!   - `rust_m2::events` (LSDA, event machine, fence barrier, coroutine frame mapping, coherence, wake transfer)
//!   - `rust_m2::matrix` (multi-profile/multi-request Rust executable matrix, cold==primed, fail-closed non-promotion)
//!   - Extended C++ M2 `pilot` (`PilotConfig`, `cxx_flags`, multi-TU `extra_sources`, `include_dirs`, `runtime_boundary_hooks`).

use contracts_antt::{AnTTRunner, AnTTToolchain};
use contracts_exec::pilot::{
    compute_cxx_flags_digest, run_configured_pilot, verify_configured_pilot_receipt,
    verify_pilot_receipt, InvalidationAxis, PilotConfig, PilotEvidenceReceipt,
};
use contracts_exec::rust_m2::events::{
    check_memory_coherence_order, decode_event_function, lower_driver_handoff,
    parse_lsda_landing_pads, validate_event_path, verify_coroutine_frame_mapping,
    verify_fence_barrier, verify_rust_event_traces, CoroutineFrameSpec, CoroutineVariantLayout,
    DriverTransitionEdge, EventAddress, EventMachine, EventObjectTables, EventRunOutcome,
    EventTraceRecord, EventValue, LockOrderKind, LsdaCallSite, MemoryOrderObservation,
    RustEventVerificationReceipt, RustEventVerificationSpec,
};
use contracts_exec::rust_m2::linkage::{
    assess_composition_boundaries, decode_loaded_tag_predicate, default_backend_assumptions,
    default_closed_boundaries, inspect_elf64_envelope, inspect_rlib_archive, lower_call_signature,
    parse_rlib_members, validate_static_exchange, verify_loaded_tag_entry,
    verify_runtime_link_inventory, verify_static_startup_code, workspace_archive_digest, AbiClass,
    AbiProfile, AbiType, BoundaryCategory, CallSignature, LoadedTagEntryInput, LoadedTagProfile,
    LoadedTagReceipt, LoweredParamLocation, LoweredReturnLocation, RuntimeLinkInventoryReceipt,
    StaticLinkExchange,
};
use contracts_exec::rust_m2::llvm::{
    check_rust_llvm_preservation, observe_rust_llvm_partitions, parse_llvm_constant,
    PreservationProgram, RustBufferGeometry, RustInlineRegionKind, RustInlineSiteRef,
    RustLayoutObservation, RustLlvmClaimInput, RustLlvmPartitionFile, RustLlvmPreservationReceipt,
    RustLtoMode, RustMemoryKind, RUST_X86_64_LINUX_DATALAYOUT,
};
use contracts_exec::rust_m2::machine::{
    check_rust_machine_refinement, prepare_compilation_certificate, rattle_checksum,
    render_antt_byte_definitions, validate_codegen_optimization_flags,
    verify_compilation_certificate_state, verify_rattle_checksum, verify_rust_inline_machine_site,
    ByteSpan, CodegenPreset, RustInlineMachineSite, RustMachineObjectInput,
    RustMachineRefinementReceipt, RUST_BASELINE_X86_FEATURES,
};
use contracts_exec::rust_m2::matrix::{
    evaluate_rust_executable_matrix, RustExecutableCellInput, RustExecutableMatrixInput,
    RustExecutableMatrixReceipt, RustFeatureRequest, RustRequestSpace, RustRootCellEntry,
};
use contracts_exec::target_x86_64::ElfFunctionSymbol;
use contracts_schema::{
    atomic_write_text, parse_config_str, sha256_bytes, ProofStatus,
};
use std::collections::BTreeMap;
use std::fs;
use std::path::PathBuf;
use tempfile::TempDir;

// ---------------------------------------------------------------------------
// Helpers: Synthetic GNU ar builder & Synthetic ELF64 ET_DYN builder
// ---------------------------------------------------------------------------

fn build_gnu_ar_archive(members: &[(&str, &[u8])]) -> Vec<u8> {
    let mut out = b"!<arch>\n".to_vec();
    let mut long_table = Vec::new();
    let mut long_offsets = BTreeMap::new();

    for &(name, _) in members {
        if name.len() > 15 {
            long_offsets.insert(name, long_table.len());
            long_table.extend_from_slice(name.as_bytes());
            long_table.extend_from_slice(b"/\n");
        }
    }

    let push_member = |buf: &mut Vec<u8>, header_name: &str, payload: &[u8]| {
        let hdr = format!(
            "{:<16}{:<12}{:<6}{:<6}{:<8}{:<10}`\n",
            header_name,
            0,
            0,
            0,
            100644,
            payload.len()
        );
        assert_eq!(hdr.len(), 60);
        buf.extend_from_slice(hdr.as_bytes());
        buf.extend_from_slice(payload);
        if payload.len() % 2 == 1 {
            buf.push(b'\n');
        }
    };

    // Symbol table member `/`
    push_member(&mut out, "/", &[0, 0, 0, 0]);
    if !long_table.is_empty() {
        push_member(&mut out, "//", &long_table);
    }
    for &(name, payload) in members {
        let hname = if let Some(&off) = long_offsets.get(name) {
            format!("/{off}")
        } else {
            format!("{name}/")
        };
        push_member(&mut out, &hname, payload);
    }
    out
}

/// Build a minimal valid ELF64 `ET_DYN` binary with:
///   - `PT_INTERP` = `/lib64/ld-linux-x86-64.so.2`
///   - `PT_LOAD` (RX, flags=5) containing `code_bytes` at `vaddr = 0x1000`, `file_offset = 0x1000`
///   - `PT_GNU_STACK` (RW, flags=6, non-executable)
///   - `PT_GNU_EH_FRAME`
///   - Sections: `""`, `.text`, `.symtab`, `.strtab`, `.shstrtab` with symbol `sym_name` at `0x1000`.
fn build_synthetic_et_dyn(sym_name: &str, code_bytes: &[u8]) -> Vec<u8> {
    let interp = b"/lib64/ld-linux-x86-64.so.2\0";
    let mut data = vec![0u8; 0x2000];

    // Program headers at offset 64 (4 headers * 56 = 224 bytes -> ends at 288)
    let phoff = 64usize;
    let phnum = 4u16;
    let interp_off = 0x200usize;
    data[interp_off..interp_off + interp.len()].copy_from_slice(interp);

    // .text at 0x1000 (vaddr 0x1000)
    let text_off = 0x1000usize;
    let text_vaddr = 0x1000u64;
    data[text_off..text_off + code_bytes.len()].copy_from_slice(code_bytes);

    // String tables
    let mut strtab = vec![0u8];
    let sym_name_off = strtab.len() as u32;
    strtab.extend_from_slice(sym_name.as_bytes());
    strtab.push(0);

    let mut shstrtab = vec![0u8];
    let sh_text_name = shstrtab.len() as u32;
    shstrtab.extend_from_slice(b".text\0");
    let sh_symtab_name = shstrtab.len() as u32;
    shstrtab.extend_from_slice(b".symtab\0");
    let sh_strtab_name = shstrtab.len() as u32;
    shstrtab.extend_from_slice(b".strtab\0");
    let sh_shstrtab_name = shstrtab.len() as u32;
    shstrtab.extend_from_slice(b".shstrtab\0");

    // Symtab (2 entries: null + sym_name in section 1)
    let mut symtab = vec![0u8; 48];
    symtab[24..28].copy_from_slice(&sym_name_off.to_le_bytes());
    symtab[28] = (1 << 4) | 2; // STB_GLOBAL | STT_FUNC
    symtab[29] = 0;
    symtab[30..32].copy_from_slice(&1u16.to_le_bytes()); // shndx = 1 (.text)
    symtab[32..40].copy_from_slice(&text_vaddr.to_le_bytes());
    symtab[40..48].copy_from_slice(&(code_bytes.len() as u64).to_le_bytes());

    let symtab_off = 0x1400usize;
    data[symtab_off..symtab_off + symtab.len()].copy_from_slice(&symtab);
    let strtab_off = 0x1500usize;
    data[strtab_off..strtab_off + strtab.len()].copy_from_slice(&strtab);
    let shstrtab_off = 0x1600usize;
    data[shstrtab_off..shstrtab_off + shstrtab.len()].copy_from_slice(&shstrtab);

    // Section headers at 0x1800 (5 sections * 64 = 320 bytes)
    let shoff = 0x1800usize;
    let write_sh = |buf: &mut [u8],
                    idx: usize,
                    name: u32,
                    sh_type: u32,
                    flags: u64,
                    addr: u64,
                    off: usize,
                    size: usize,
                    link: u32,
                    info: u32,
                    align: u64,
                    entsize: u64| {
        let base = shoff + idx * 64;
        buf[base..base + 4].copy_from_slice(&name.to_le_bytes());
        buf[base + 4..base + 8].copy_from_slice(&sh_type.to_le_bytes());
        buf[base + 8..base + 16].copy_from_slice(&flags.to_le_bytes());
        buf[base + 16..base + 24].copy_from_slice(&addr.to_le_bytes());
        buf[base + 24..base + 32].copy_from_slice(&(off as u64).to_le_bytes());
        buf[base + 32..base + 40].copy_from_slice(&(size as u64).to_le_bytes());
        buf[base + 40..base + 44].copy_from_slice(&link.to_le_bytes());
        buf[base + 44..base + 48].copy_from_slice(&info.to_le_bytes());
        buf[base + 48..base + 56].copy_from_slice(&align.to_le_bytes());
        buf[base + 56..base + 64].copy_from_slice(&entsize.to_le_bytes());
    };
    write_sh(&mut data, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0);
    write_sh(
        &mut data,
        1,
        sh_text_name,
        1,
        6,
        text_vaddr,
        text_off,
        code_bytes.len(),
        0,
        0,
        16,
        0,
    );
    write_sh(
        &mut data,
        2,
        sh_symtab_name,
        2,
        0,
        0,
        symtab_off,
        symtab.len(),
        3,
        1,
        8,
        24,
    );
    write_sh(
        &mut data,
        3,
        sh_strtab_name,
        3,
        0,
        0,
        strtab_off,
        strtab.len(),
        0,
        0,
        1,
        0,
    );
    write_sh(
        &mut data,
        4,
        sh_shstrtab_name,
        3,
        0,
        0,
        shstrtab_off,
        shstrtab.len(),
        0,
        0,
        1,
        0,
    );

    // ELF64 header
    data[0..4].copy_from_slice(b"\x7fELF");
    data[4] = 2; // ELFCLASS64
    data[5] = 1; // ELFDATA2LSB
    data[6] = 1; // EV_CURRENT
    data[16..18].copy_from_slice(&3u16.to_le_bytes()); // ET_DYN
    data[18..20].copy_from_slice(&62u16.to_le_bytes()); // EM_X86_64
    data[20..24].copy_from_slice(&1u32.to_le_bytes()); // EV_CURRENT
    data[24..32].copy_from_slice(&text_vaddr.to_le_bytes()); // e_entry
    data[32..40].copy_from_slice(&(phoff as u64).to_le_bytes());
    data[40..48].copy_from_slice(&(shoff as u64).to_le_bytes());
    data[52..54].copy_from_slice(&64u16.to_le_bytes()); // ehsize
    data[54..56].copy_from_slice(&56u16.to_le_bytes()); // phsize
    data[56..58].copy_from_slice(&phnum.to_le_bytes());
    data[58..60].copy_from_slice(&64u16.to_le_bytes()); // shsize
    data[60..62].copy_from_slice(&5u16.to_le_bytes()); // shnum
    data[62..64].copy_from_slice(&4u16.to_le_bytes()); // shstrndx

    let write_ph = |buf: &mut [u8],
                    idx: usize,
                    p_type: u32,
                    flags: u32,
                    off: u64,
                    vaddr: u64,
                    fsize: u64,
                    msize: u64,
                    align: u64| {
        let base = phoff + idx * 56;
        buf[base..base + 4].copy_from_slice(&p_type.to_le_bytes());
        buf[base + 4..base + 8].copy_from_slice(&flags.to_le_bytes());
        buf[base + 8..base + 16].copy_from_slice(&off.to_le_bytes());
        buf[base + 16..base + 24].copy_from_slice(&vaddr.to_le_bytes());
        buf[base + 24..base + 32].copy_from_slice(&vaddr.to_le_bytes());
        buf[base + 32..base + 40].copy_from_slice(&fsize.to_le_bytes());
        buf[base + 40..base + 48].copy_from_slice(&msize.to_le_bytes());
        buf[base + 48..base + 56].copy_from_slice(&align.to_le_bytes());
    };
    write_ph(
        &mut data,
        0,
        3, // PT_INTERP
        4,
        interp_off as u64,
        interp_off as u64,
        interp.len() as u64,
        interp.len() as u64,
        1,
    );
    write_ph(
        &mut data,
        1,
        1, // PT_LOAD RX
        5,
        text_off as u64,
        text_vaddr,
        code_bytes.len() as u64,
        code_bytes.len() as u64,
        0x1000,
    );
    write_ph(&mut data, 2, 0x6474_e551, 6, 0, 0, 0, 0, 16); // PT_GNU_STACK RW
    write_ph(&mut data, 3, 0x6474_e550, 4, 0, 0, 0, 0, 4); // PT_GNU_EH_FRAME
    data
}

const SAMPLE_LD_BINDINGS: &str = "\
binding file ./session [0] to /lib64/libc.so.6 [0]: normal symbol `malloc' [GLIBC_2.2.5]
binding file ./session [0] to /lib64/libc.so.6 [0]: normal symbol `free' [GLIBC_2.2.5]
binding file ./session [0] to /lib64/libc.so.6 [0]: normal symbol `calloc' [GLIBC_2.2.5]
binding file ./session [0] to /lib64/libc.so.6 [0]: normal symbol `realloc' [GLIBC_2.2.5]
binding file ./session [0] to /lib64/libc.so.6 [0]: normal symbol `__libc_start_main' [GLIBC_2.34]
binding file ./session [0] to /lib64/libgcc_s.so.1 [0]: normal symbol `_Unwind_Resume' [GCC_3.0]
";

// ---------------------------------------------------------------------------
// 1. `rust_m2::llvm` Positive & Adversarial Negative Tests
// ---------------------------------------------------------------------------

#[test]
fn rust_m2_llvm_standalone_buffer_inline_and_negative_controls() {
    let tmp = TempDir::new().unwrap();
    let unit = "crate_cgu.0";
    let ll_path = tmp.path().join("crate_cgu.0.ll");

    // Module with:
    //  1) pure leaf `leaf_xor(i64) -> i64`
    //  2) caller `caller_fn(i64) -> i64` invoking `leaf_xor`
    //  3) buffer function `buf_push(ptr header, i8 byte) -> i1`
    //  4) enclosing function `host_fn` containing BOTH a FallthroughShift inline site
    //     and a NarrowingSelect inline site with LLVM alias-scope domains!
    let ir_text = format!(
        r#"source_filename = "{unit}"
target datalayout = "{RUST_X86_64_LINUX_DATALAYOUT}"
target triple = "x86_64-unknown-linux-gnu"

define i64 @leaf_xor(i64 noundef %x) unnamed_addr #0 !guid !1 {{
start:
  %r = xor i64 %x, 42
  ret i64 %r
}}

define i64 @caller_fn(i64 noundef %a) unnamed_addr #0 !guid !1 {{
start:
  %c = call i64 @leaf_xor(i64 %a)
  %s = add nuw i64 %c, 1
  ret i64 %s
}}

define zeroext i1 @buf_push(ptr noalias noundef nonnull align 8 dereferenceable(24) %hdr, i8 noundef %val) unnamed_addr #1 !guid !1 {{
start:
  %cap_ptr = getelementptr inbounds nuw i8, ptr %hdr, i64 8
  %cap = load i64, ptr %cap_ptr, align 8
  %len_ptr = getelementptr inbounds nuw i8, ptr %hdr, i64 16
  %len = load i64, ptr %len_ptr, align 8
  %ok = icmp ult i64 %len, %cap
  br i1 %ok, label %push, label %full
push:
  %data = load ptr, ptr %hdr, align 8, !nonnull !2
  %slot = getelementptr inbounds nuw i8, ptr %data, i64 %len
  store i8 %val, ptr %slot, align 1
  %next = add nuw i64 %len, 1
  store i64 %next, ptr %len_ptr, align 8
  ret i1 true
full:
  ret i1 false
}}

define void @host_fn(i64 noundef %live_in, {{ i16, i8 }} %agg, i64 %secs, i32 %nanos) unnamed_addr #0 !guid !1 {{
start:
  %slot_alloc = alloca [16 x i8], align 8
  %field_ptr = getelementptr inbounds nuw i8, ptr %slot_alloc, i64 8
  %shift_raw = extractvalue {{ i16, i8 }} %agg, 1
  %_10 = xor i64 %live_in, 7
  %m = and i8 %shift_raw, 63
  %c = zext nneg i8 %m to i64
  %_20 = shl i64 %_10, %c
  %s_wide = zext i64 %secs to i128
  %s_scaled = mul nuw nsw i128 %s_wide, 1000
  %n_div = udiv i32 %nanos, 1000000
  %n_wide = zext nneg i32 %n_div to i128
  %_30.i1 = add nuw nsw i128 %s_scaled, %n_wide
  %guard = icmp samesign ugt i128 %_30.i1, 18446744073709551615
  %tr = trunc nuw i128 %_30.i1 to i64
  %eq0 = icmp eq i128 %_30.i1, 0
  %inner = select i1 %eq0, i64 1, i64 %tr
  %_40.sroa.0.0.i1 = select i1 %guard, i64 18446744073709551615, i64 %inner
  store i64 %_40.sroa.0.0.i1, ptr %field_ptr, align 8, !alias.scope !12
  ret void
}}

attributes #0 = {{ nonlazybind uwtable nounwind "target-cpu"="x86-64" memory(none) }}
attributes #1 = {{ nonlazybind uwtable nounwind "target-cpu"="x86-64" memory(write, argmem: readwrite, inaccessiblemem: none, target_mem: none) }}
!1 = !{{i64 1}}
!2 = !{{}}
!10 = distinct !{{!10, !"inline_shift_owner"}}
!11 = distinct !{{!11, !10, !"scope_a"}}
!12 = !{{!11}}
"#
    );
    atomic_write_text(&ll_path, &ir_text).unwrap();

    let claims = vec![
        RustLlvmClaimInput {
            claim_name: "leaf".to_string(),
            symbol: "leaf_xor".to_string(),
            abi: "Rust".to_string(),
            lto: RustLtoMode::Off,
            units: vec![unit.to_string()],
            inline_sites: vec![],
            signature_types: vec!["u64".to_string(), "u64".to_string()],
            memory: RustMemoryKind::None,
            buffer_geometry: None,
            has_requires: false,
            has_writes: false,
        },
        RustLlvmClaimInput {
            claim_name: "caller".to_string(),
            symbol: "caller_fn".to_string(),
            abi: "Rust".to_string(),
            lto: RustLtoMode::Off,
            units: vec![unit.to_string()],
            inline_sites: vec![],
            signature_types: vec!["u64".to_string(), "u64".to_string()],
            memory: RustMemoryKind::None,
            buffer_geometry: None,
            has_requires: false,
            has_writes: false,
        },
        RustLlvmClaimInput {
            claim_name: "buffer".to_string(),
            symbol: "buf_push".to_string(),
            abi: "Rust".to_string(),
            lto: RustLtoMode::ThinLocal,
            units: vec![unit.to_string()],
            inline_sites: vec![],
            signature_types: vec!["bool".to_string(), "Buffer".to_string(), "u8".to_string()],
            memory: RustMemoryKind::Buffer,
            buffer_geometry: Some(RustBufferGeometry {
                referent: RustLayoutObservation {
                    size: 24,
                    align: 8,
                    offsets: vec![0, 16],
                },
                ptr_len_field: RustLayoutObservation {
                    size: 16,
                    align: 8,
                    offsets: vec![0, 8],
                },
                cap_field: RustLayoutObservation {
                    size: 8,
                    align: 8,
                    offsets: vec![],
                },
            }),
            has_requires: false,
            has_writes: true,
        },
        RustLlvmClaimInput {
            claim_name: "inlined_ops".to_string(),
            symbol: "inlined_helper".to_string(),
            abi: "Rust".to_string(),
            lto: RustLtoMode::Off,
            units: vec![],
            inline_sites: vec![
                RustInlineSiteRef {
                    unit: unit.to_string(),
                    symbol: "inline_shift_owner".to_string(),
                    kind: RustInlineRegionKind::FallthroughShift,
                    output_local: 10,
                    anchor_local: 20,
                    narrowed_local: None,
                },
                RustInlineSiteRef {
                    unit: unit.to_string(),
                    symbol: "inline_shift_owner".to_string(),
                    kind: RustInlineRegionKind::NarrowingSelect,
                    output_local: 40,
                    anchor_local: 30,
                    narrowed_local: Some(40),
                },
            ],
            signature_types: vec!["u64".to_string(), "u64".to_string()],
            memory: RustMemoryKind::None,
            buffer_geometry: None,
            has_requires: false,
            has_writes: false,
        },
    ];

    let partitions = vec![RustLlvmPartitionFile {
        unit: unit.to_string(),
        path: ll_path.clone(),
    }];

    let obs = observe_rust_llvm_partitions(&claims, &partitions, tmp.path(), 0).unwrap();
    let receipt = check_rust_llvm_preservation("release", &claims, &obs).unwrap();
    receipt.verify_integrity().unwrap();
    assert_eq!(receipt.outcome, ProofStatus::Conditional);
    assert_eq!(receipt.executable_outcome, ProofStatus::Unproved);
    assert!(!receipt.progress.discharged_by_safety);
    assert_eq!(receipt.claims["caller"].standalone.as_ref().unwrap().called_leaves, vec!["leaf_xor"]);
    assert_eq!(receipt.claims["inlined_ops"].inline_regions.len(), 2);
    assert!(receipt.claims["inlined_ops"].inline_regions[1].handoff.is_some());

    // Negative 1: Stale file mtime rejected
    assert!(observe_rust_llvm_partitions(&claims, &partitions, tmp.path(), u128::MAX).is_err());

    // Negative 2: module asm rejected
    let bad_asm = tmp.path().join("bad_asm.ll");
    atomic_write_text(&bad_asm, &format!("{ir_text}\nmodule asm \"nop\"\n")).unwrap();
    assert!(observe_rust_llvm_partitions(
        &claims,
        &[RustLlvmPartitionFile {
            unit: unit.to_string(),
            path: bad_asm,
        }],
        tmp.path(),
        0
    )
    .is_err());

    // Negative 3: Split LLVM function rejected
    let bad_split = tmp.path().join("bad_split.ll");
    let split_ir = ir_text.replace("@leaf_xor(", "@leaf_xor.llvm.1(");
    atomic_write_text(&bad_split, &split_ir).unwrap();
    assert!(observe_rust_llvm_partitions(
        &claims,
        &[RustLlvmPartitionFile {
            unit: unit.to_string(),
            path: bad_split,
        }],
        tmp.path(),
        0
    )
    .is_err());

    // Negative 4: Out-of-range / poison constant rejected
    assert!(parse_llvm_constant("poison", 64).is_err());
    assert!(parse_llvm_constant("undef", 64).is_err());
    assert!(parse_llvm_constant("256", 8).is_err());

    // Negative 5: Deserializing receipt with executable_outcome=proved rejected fail-closed
    let mut val = serde_json::to_value(&receipt).unwrap();
    val["executable_outcome"] = serde_json::json!("proved");
    assert!(serde_json::from_value::<RustLlvmPreservationReceipt>(val).is_err());

    // Negative 6: Tampered receipt SHA-256 fails verify_integrity
    let mut tampered = receipt.clone();
    tampered.profile_id = "dev".to_string();
    assert!(tampered.verify_integrity().is_err());
}

// ---------------------------------------------------------------------------
// 2. `rust_m2::machine` Positive & Adversarial Negative Tests
// ---------------------------------------------------------------------------

#[test]
fn rust_m2_machine_checksum_refinement_inline_and_certificates() {
    // 1. Exact bit-for-bit match against Python `cpp_contracts/executable/encoding.py::checksum`
    assert_eq!(hex::encode(rattle_checksum(b"")), "7b2913b9ca6fc228");
    assert_eq!(hex::encode(rattle_checksum(b"hello")), "d39f04cfd3a611f8");
    assert_eq!(hex::encode(rattle_checksum(&[b'A'; 31])), "9f7ef0ffa0f11e3b");
    assert_eq!(hex::encode(rattle_checksum(&[b'A'; 32])), "7a7fc9301faa7294");
    assert_eq!(hex::encode(rattle_checksum(&[b'A'; 33])), "78375dbe7ecbe4ee");
    assert_eq!(
        hex::encode(rattle_checksum(b"rattle-m2-test-payload-0123456789")),
        "2521e81ce164a18e"
    );

    let mut framed = b"hello".to_vec();
    framed.extend_from_slice(&rattle_checksum(b"hello"));
    assert_eq!(verify_rattle_checksum(&framed).unwrap(), b"hello");
    framed[0] ^= 0xff;
    assert!(verify_rattle_checksum(&framed).is_err());

    // 2. Standalone x86-64 Rust function refinement: `mov rax, rdi; xor rax, 42; ret`
    //    48 89 f8 | 48 83 f0 2a | c3
    let fn_bytes = hex::decode("4889f84883f02ac3").unwrap();
    let fn_sha = sha256_bytes(&fn_bytes);
    let obj_input = RustMachineObjectInput {
        claim_name: "leaf".to_string(),
        unit: "crate_cgu.0".to_string(),
        cpu: "x86-64".to_string(),
        features: RUST_BASELINE_X86_FEATURES
            .iter()
            .map(|s| (*s).to_string())
            .collect(),
        object_size: 4096,
        object_sha256: "a".repeat(64),
        function: ElfFunctionSymbol {
            name: "leaf_xor".to_string(),
            section_name: ".text.leaf_xor".to_string(),
            section_index: 1,
            offset_in_section: 0,
            file_offset: 64,
            size: fn_bytes.len(),
            binding: "GLOBAL".to_string(),
            visibility: "DEFAULT".to_string(),
            raw_bytes: fn_bytes.clone(),
            bytes_sha256: fn_sha,
            relocations: vec![],
        },
        text_bytes: fn_bytes,
        signature_types: vec!["u64".to_string(), "u64".to_string()],
        memory: RustMemoryKind::None,
        has_writes: false,
        has_requires: false,
    };

    // 3. Inline x86-64 register-to-register site with hoisted constant + copy + neg/sbb/or + spill
    //    offset 0..5:   mov eax, 1            (b8 01 00 00 00)  [constant]
    //    offset 5..8:   mov rdx, rax          (48 89 c2)        [copy]
    //    offset 8..11:  neg rcx               (48 f7 d9)        [range]
    //    offset 11..14: sbb rcx, rcx          (48 19 c9)        [range]
    //    offset 14..17: or rcx, rdi           (48 09 f9)        [range]
    //    offset 17..21: cmove rcx, rdx        (48 0f 44 ca)     [range]
    //    offset 21..26: mov [rsp+8], rcx      (48 89 4c 24 08)  [range - private spill]
    //    offset 26..31: mov r8, [rsp+8]       (4c 8b 44 24 08)  [range - read spill]
    let inline_bytes = hex::decode("b8010000004889c248f7d94819c94809f9480f44ca48894c24084c8b442408").unwrap();
    let site = RustInlineMachineSite {
        enclosing_symbol: "host_fn".to_string(),
        input_ssa: "%_30.i1".to_string(),
        unit: "crate_cgu.0".to_string(),
        input_limit_bits: 127,
        low_reg: "rdi".to_string(),
        high_reg: Some("rcx".to_string()),
        out_reg: "r8".to_string(),
        clobbers: vec![
            "rax".to_string(),
            "rdx".to_string(),
            "rcx".to_string(),
            "r8".to_string(),
        ],
        private_spills: vec![8],
        frame_stores: BTreeMap::new(),
        constants: vec![ByteSpan { start: 0, end: 5 }],
        copy: Some(ByteSpan { start: 5, end: 8 }),
        ranges: vec![ByteSpan { start: 8, end: inline_bytes.len() }],
    };
    let inline_rep = verify_rust_inline_machine_site(
        &inline_bytes,
        &[],
        &["x86-64".to_string(), "cmov".to_string()],
        &site,
    )
    .unwrap();
    assert_eq!(inline_rep.instruction_count, 8);
    assert!(matches!(inline_rep.program, PreservationProgram::MirExit { .. }));

    // Negative inline: undeclared clobber rejected
    let mut bad_site = site.clone();
    bad_site.clobbers.retain(|r| r != "r8");
    assert!(verify_rust_inline_machine_site(
        &inline_bytes,
        &[],
        &["x86-64".to_string(), "cmov".to_string()],
        &bad_site
    )
    .is_err());

    // Negative inline: out-of-order/overlapping span rejected
    let mut overlap_site = site.clone();
    overlap_site.ranges = vec![ByteSpan { start: 4, end: 11 }];
    assert!(verify_rust_inline_machine_site(
        &inline_bytes,
        &[],
        &["x86-64".to_string(), "cmov".to_string()],
        &overlap_site
    )
    .is_err());

    // 4. Full RustMachineRefinementReceipt + negative deserialization check
    let receipt =
        check_rust_machine_refinement("release", &[obj_input], vec![inline_rep]).unwrap();
    receipt.verify_integrity().unwrap();
    assert_eq!(receipt.packaged_codegen_antt_sha256s.len(), 3);
    assert_eq!(receipt.executable_outcome, ProofStatus::Unproved);
    assert!(!receipt.progress.discharged_by_safety);

    let mut bad_json = serde_json::to_value(&receipt).unwrap();
    bad_json["executable_outcome"] = serde_json::json!("proved");
    assert!(serde_json::from_value::<RustMachineRefinementReceipt>(bad_json).is_err());

    // 5. Codegen optimization policy + literal-artifact compilation certificate
    let dev_args: Vec<String> = ["rattle", "verdict", "--no-fallback", "main.theorem"]
        .iter()
        .map(|s| (*s).to_string())
        .collect();
    let o3_args: Vec<String> = [
        "rattle",
        "verdict",
        "-O3",
        "--whole-program",
        "--no-fallback",
        "main.theorem",
    ]
    .iter()
    .map(|s| (*s).to_string())
    .collect();
    assert!(!validate_codegen_optimization_flags(&dev_args, CodegenPreset::Dev)
        .unwrap()
        .whole_program);
    assert!(validate_codegen_optimization_flags(&o3_args, CodegenPreset::O3)
        .unwrap()
        .whole_program);
    assert!(validate_codegen_optimization_flags(
        &[
            "rattle".into(),
            "verdict".into(),
            "--fallback".into(),
            "a.theorem".into()
        ],
        CodegenPreset::Dev
    )
    .is_err());
    assert!(validate_codegen_optimization_flags(
        &[
            "rattle".into(),
            "verdict".into(),
            "--no-fallback".into(),
            "-O2".into()
        ],
        CodegenPreset::Dev
    )
    .is_err());

    let antt_tree = render_antt_byte_definitions("mir_bytes", &[1, 2, 3, 4, 5], 2);
    assert!(antt_tree.contains("mir_bytes_part_0"));
    assert!(antt_tree.contains("mir_bytes_join_"));

    let tmp = TempDir::new().unwrap();
    let mount_dir = tmp.path().join("RattleModel");
    fs::create_dir_all(&mount_dir).unwrap();
    atomic_write_text(&mount_dir.join("antt-project.json"), "{}\n").unwrap();
    let mir_path = tmp.path().join("prog.mir");
    let elf_path = tmp.path().join("prog.elf");
    fs::write(&mir_path, b"RATTLE_MIR_BYTES").unwrap();
    fs::write(&elf_path, b"\x7fELF\x02\x01\x01\x00dummy_elf_body").unwrap();

    let mut mounts = BTreeMap::new();
    mounts.insert("RattleSpecs".to_string(), mount_dir.clone());
    let cert_dir = tmp.path().join("cert_work");
    let plan = prepare_compilation_certificate(
        &mir_path,
        &elf_path,
        "dummy_candidate_expr",
        &mounts,
        &cert_dir,
    )
    .unwrap();
    assert_eq!(plan.outcome, ProofStatus::Unproved);
    verify_compilation_certificate_state(&plan).unwrap();

    // Negative: tampering with generated candidate invalidates certificate state!
    atomic_write_text(&cert_dir.join("candidate/src/Lib.antt"), "-- tampered\n").unwrap();
    assert!(verify_compilation_certificate_state(&plan).is_err());

    // Negative: mount name attempting to shadow `std` rejected!
    let mut bad_mounts = BTreeMap::new();
    bad_mounts.insert("std".to_string(), mount_dir);
    assert!(prepare_compilation_certificate(
        &mir_path,
        &elf_path,
        "expr",
        &bad_mounts,
        &tmp.path().join("cert_bad_mount"),
    )
    .is_err());
}

// ---------------------------------------------------------------------------
// 3. `rust_m2::linkage` Positive & Adversarial Negative Tests
// ---------------------------------------------------------------------------

#[test]
fn rust_m2_linkage_rlib_loaded_tag_static_and_abi_boundaries() {
    // 1. GNU ar .rlib archive + workspace_archive_digest invariance across 7-char CGU build suffixes
    let name1 = "demo_crate-0123456789abcdef.abcdefghijklmnopqrstuvwxy.abc1234.rcgu.o";
    let name2 = "demo_crate-0123456789abcdef.abcdefghijklmnopqrstuvwxy.zzz9876.rcgu.o";
    let mut rmeta1 = vec![0xaa, name1.len() as u8];
    rmeta1.extend_from_slice(name1.as_bytes());
    let mut rmeta2 = vec![0xaa, name2.len() as u8];
    rmeta2.extend_from_slice(name2.as_bytes());

    let ar1 = build_gnu_ar_archive(&[(name1, b"obj-payload-1"), ("lib.rmeta-link", &rmeta1)]);
    let ar2 = build_gnu_ar_archive(&[(name2, b"obj-payload-1"), ("lib.rmeta-link", &rmeta2)]);
    let idx1 = inspect_rlib_archive(&ar1).unwrap();
    assert_eq!(idx1.object_members, vec![name1.to_string()]);
    assert_ne!(idx1.archive_sha256, sha256_bytes(&ar2));
    assert_eq!(
        workspace_archive_digest(&ar1).unwrap(),
        workspace_archive_digest(&ar2).unwrap(),
        "workspace_archive_digest must normalize paired 7-char CGU suffixes"
    );

    // Negative ar: thin archive & bad padding rejected
    assert!(parse_rlib_members(b"!<thin>\n").is_err());
    let mut bad_pad = ar1.clone();
    let bad_idx = ar1.len() - 1;
    if bad_pad[bad_idx] == b'\n' {
        bad_pad[bad_idx] = b'X';
        assert!(parse_rlib_members(&bad_pad).is_err());
    }

    // 2. Loaded enum tag predicate (Dev + Release) + synthetic ET_DYN runtime inventory
    //    Enum: `enum Mode { A = 0, B = 1, C = 2, D = 3 }`, accepts `B | C` (tags 1 and 2)
    //    Dev: `tag + (-1) < 2 => true (1), else false (0)`:
    //      bias = -1 (0xff), threshold = 2 (0x02), false_byte = 0, true_byte = 1
    let dev_code = hex::decode(
        "0fb70783c0ff6683e8027209eb00c64424ff00eb05c64424ff018a4424ff2401c3",
    )
    .unwrap();
    let dec_dev = decode_loaded_tag_predicate(&dev_code, LoadedTagProfile::Dev).unwrap();
    assert!(!dec_dev.evaluate(0));
    assert!(dec_dev.evaluate(1));
    assert!(dec_dev.evaluate(2));
    assert!(!dec_dev.evaluate(3));

    //    Release: accepts `A | C` (tags 0 and 2) via `(tag & 0xfd) == 0` -> mask = -3 (0xfd), expected = 0
    let rel_code = hex::decode("0fb70783e0fd6683f8000f94c0c3").unwrap();
    let dec_rel = decode_loaded_tag_predicate(&rel_code, LoadedTagProfile::Release).unwrap();
    assert!(dec_rel.evaluate(0));
    assert!(!dec_rel.evaluate(1));
    assert!(dec_rel.evaluate(2));
    assert!(!dec_rel.evaluate(3));

    // Build synthetic ET_DYN image with release predicate
    let sym_name = "_RNvMs_4demoNtB2_4Mode9is_parity";
    let elf_bytes = build_synthetic_et_dyn(sym_name, &rel_code);
    let env = inspect_elf64_envelope(&elf_bytes).unwrap();
    assert!(env.entry_in_executable_segment);
    assert!(!env.executable_stack);
    assert!(env.has_eh_frame);

    let mut providers = BTreeMap::new();
    providers.insert("tag".to_string(), (sym_name.to_string(), rel_code.clone()));
    let runtime = verify_runtime_link_inventory(
        &elf_bytes,
        &providers,
        SAMPLE_LD_BINDINGS,
        BTreeMap::new(),
    )
    .unwrap();
    assert_eq!(runtime.executable_outcome, ProofStatus::Unproved);
    assert_eq!(runtime.open_obligations.len(), 5);

    let src = "pub fn is_parity(&self) -> bool { matches!(self, Mode::A | Mode::C) }";
    let mut variants = BTreeMap::new();
    variants.insert("A".to_string(), 0);
    variants.insert("B".to_string(), 1);
    variants.insert("C".to_string(), 2);
    variants.insert("D".to_string(), 3);
    let tag_input = LoadedTagEntryInput {
        profile: LoadedTagProfile::Release,
        definition_id: "def::is_parity".to_string(),
        instance_id: "cgu0:inst_is_parity".to_string(),
        qualified_name: "demo::Mode::is_parity".to_string(),
        symbol: sym_name.to_string(),
        enum_name: "Mode".to_string(),
        source_snippet: src.to_string(),
        source_sha256: sha256_bytes(src.as_bytes()),
        variants,
        observed_readback: format!("serial {} {}", 0x1000, hex::encode(&rel_code)),
    };
    let tag_rcpt = verify_loaded_tag_entry(&tag_input, &runtime, "tag").unwrap();
    tag_rcpt.verify_integrity().unwrap();
    assert_eq!(tag_rcpt.entry_outcome, ProofStatus::Conditional);
    assert_eq!(tag_rcpt.executable_outcome, ProofStatus::Unproved);

    // Negative: wrong readback rejected
    let mut bad_readback = tag_input.clone();
    bad_readback.observed_readback = "serial 0 00".to_string();
    assert!(verify_loaded_tag_entry(&bad_readback, &runtime, "tag").is_err());

    // Negative: deserializing LoadedTagReceipt or RuntimeLinkInventoryReceipt as proved rejected!
    let mut bad_tag_json = serde_json::to_value(&tag_rcpt).unwrap();
    bad_tag_json["executable_outcome"] = serde_json::json!("proved");
    assert!(serde_json::from_value::<LoadedTagReceipt>(bad_tag_json).is_err());

    let mut bad_rt_json = serde_json::to_value(&runtime).unwrap();
    bad_rt_json["executable_outcome"] = serde_json::json!("conditional");
    assert!(serde_json::from_value::<RuntimeLinkInventoryReceipt>(bad_rt_json).is_err());

    // 3. Static startup code & exchange validation
    let exchange = StaticLinkExchange {
        request: b"REQ1".to_vec(),
        prefix: b"OK:".to_vec(),
        error: b"ERR".to_vec(),
    };
    let width = validate_static_exchange(&exchange).unwrap();
    assert_eq!(width, 11);
    let mut start_code = Vec::new();
    start_code.extend_from_slice(&hex::decode("b801000000bf01000000488d35").unwrap());
    start_code.extend_from_slice(&[0, 0, 0, 0]); // rip disp
    start_code.push(0xba);
    start_code.extend_from_slice(&4u32.to_le_bytes()); // request_size = 4
    start_code.extend_from_slice(&hex::decode("0f054883ec4031c031ff4889e6ba400000000f05").unwrap());
    start_code.push(0xbf);
    start_code.extend_from_slice(&2u32.to_le_bytes()); // cancel = 2
    start_code.extend_from_slice(&hex::decode("4885c07432bf").unwrap());
    start_code.extend_from_slice(&1u32.to_le_bytes()); // error = 1
    start_code.extend_from_slice(&hex::decode("4883f8").unwrap());
    start_code.push(width as u8);
    start_code.extend_from_slice(&hex::decode("7527488b7c24").unwrap());
    start_code.push((width - 8) as u8);
    start_code.extend_from_slice(&hex::decode("480fcfe8").unwrap());
    start_code.extend_from_slice(&[0, 0, 0, 0]); // call rel32
    start_code.extend_from_slice(
        &hex::decode("48890424b801000000bf010000004889e6ba080000000f0531ffb83c0000000f05").unwrap(),
    );
    let st_sum = verify_static_startup_code(&start_code, 4, width).unwrap();
    assert_eq!(st_sum.cancel_exit_code, 2);
    assert_eq!(st_sum.error_exit_code, 1);

    // 4. Embedded backend assumptions + ABI lowering + 4-category boundary assessment
    let assumptions = default_backend_assumptions();
    assert_eq!(assumptions.kind, "selected-backend-assumption-inventory");
    assert_eq!(assumptions.trusted_components.len(), 5);
    assert_eq!(assumptions.environment.len(), 6);
    assert_eq!(assumptions.limits.len(), 5);
    assert_eq!(assumptions.progress_premises.len(), 3);

    let abi = AbiProfile::linux_x86_64_sysv();
    abi.validate_sysv().unwrap();
    let sret_sig = CallSignature {
        parameters: vec![
            AbiType::u64_type(),
            AbiType::u64_type(),
            AbiType::u64_type(),
            AbiType::u64_type(),
            AbiType::u64_type(),
            AbiType::u64_type(), // spills to stack because rdi holds hidden sret!
        ],
        return_type: AbiType {
            name: "struct24".to_string(),
            abi_class: AbiClass::Memory,
            size_bytes: 24,
            align_bytes: 8,
        },
        variadic: false,
        noexcept: true,
    };
    let lowered = lower_call_signature(&sret_sig, &abi).unwrap();
    assert!(matches!(
        lowered.return_location,
        LoweredReturnLocation::HiddenSret { .. }
    ));
    assert_eq!(lowered.stack_arg_bytes, 8);
    assert!(matches!(
        lowered.parameters[5],
        LoweredParamLocation::Stack { .. }
    ));

    let boundaries = default_closed_boundaries();
    let ok_assess = assess_composition_boundaries(
        &abi,
        &boundaries,
        &[BoundaryCategory::Allocation, BoundaryCategory::SystemInterfaces],
        true,
    )
    .unwrap();
    assert_eq!(ok_assess.outcome, ProofStatus::Conditional);

    let unsup_assess = assess_composition_boundaries(
        &abi,
        &boundaries,
        &[BoundaryCategory::Unwinding],
        true,
    )
    .unwrap();
    assert_eq!(unsup_assess.outcome, ProofStatus::Unsupported);
}

// ---------------------------------------------------------------------------
// 4. `rust_m2::events` Positive & Adversarial Negative Tests
// ---------------------------------------------------------------------------

#[test]
fn rust_m2_events_lsda_machine_fence_frame_and_handoff() {
    // 1. LSDA `.gcc_except_table` parsing (`\xff\xff` + ULEB128 call site)
    let lsda = [0xff, 0xff, 0x01, 0x04, 0x02, 0x05, 0x10, 0x00];
    let pads = parse_lsda_landing_pads(&lsda).unwrap();
    assert_eq!(
        pads,
        vec![LsdaCallSite {
            start: 2,
            end: 7,
            landing_pad: 16,
            action: 0,
        }]
    );
    // Negative LSDA: overlapping call sites rejected
    let bad_lsda = [0xff, 0xff, 0x01, 0x08, 0x02, 0x05, 0x10, 0x00, 0x04, 0x02, 0x12, 0x00];
    assert!(parse_lsda_landing_pads(&bad_lsda).is_err());

    // 2. Event machine decoding: `lock orl $0, -0x40(%rsp)` barrier + `ret`
    let fence_bytes = hex::decode("f0834c24c000c3").unwrap();
    let code = decode_event_function(&fence_bytes, &[], &EventObjectTables::default()).unwrap();
    let barrier_off = verify_fence_barrier(code, EventObjectTables::default(), 5).unwrap();
    assert_eq!(barrier_off, 0);

    // 3. `tzcnt %rcx, %rax; ret` execution
    let tz_bytes = hex::decode("f3480fbcc1c3").unwrap();
    let tz_code = decode_event_function(&tz_bytes, &[], &EventObjectTables::default()).unwrap();
    let mut init = BTreeMap::new();
    init.insert("rcx".to_string(), EventValue::Int(0b1000));
    let mut m = EventMachine::new("scan", tz_code, EventObjectTables::default(), init);
    let out = m
        .run(0, None, |_, _| Ok(None), |_, _| Ok(()))
        .unwrap();
    assert_eq!(out, EventRunOutcome::Return);
    assert_eq!(m.reg("rax"), EventValue::Int(3));

    // Negative: `tzcnt` with 0 input rejected fail-closed!
    let tz_code2 = decode_event_function(&tz_bytes, &[], &EventObjectTables::default()).unwrap();
    let mut init_zero = BTreeMap::new();
    init_zero.insert("rcx".to_string(), EventValue::Int(0));
    let mut m_zero = EventMachine::new("scan", tz_code2, EventObjectTables::default(), init_zero);
    assert!(m_zero.run(0, None, |_, _| Ok(None), |_, _| Ok(())).is_err());

    // Negative: cycle in `EventMachine` rejected (`eb fe` = `jmp 0`)
    let loop_bytes = hex::decode("ebfe").unwrap();
    let loop_code = decode_event_function(&loop_bytes, &[], &EventObjectTables::default()).unwrap();
    let mut m_loop = EventMachine::new("loop", loop_code, EventObjectTables::default(), BTreeMap::new());
    assert!(m_loop.run(0, None, |_, _| Ok(None), |_, _| Ok(())).is_err());

    // 4. Memory coherence & coroutine frame mapping & wake-transfer handoff
    check_memory_coherence_order(
        true,
        true,
        &MemoryOrderObservation {
            first_fence_is_left: true,
            left_observes_closed: false,
            right_observes_lock: true,
            first_lock: LockOrderKind::RegisterFirst,
        },
    )
    .unwrap();
    // Negative coherence: SC fences forbid neither side observing
    assert!(check_memory_coherence_order(
        true,
        true,
        &MemoryOrderObservation {
            first_fence_is_left: true,
            left_observes_closed: false,
            right_observes_lock: false,
            first_lock: LockOrderKind::Skipped,
        },
    )
    .is_err());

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
    let frame = CoroutineFrameSpec {
        def_hash: "def_coro".to_string(),
        poll_instance: "driver::send::{closure#0}".to_string(),
        cancel_instance:
            "std::ptr::drop_glue::<{async fn body of driver::send()}> - shim(Some({async fn body of driver::send()}))"
                .to_string(),
        tag_offset: 0,
        tag_bytes: 1,
        frame_size: 32,
        variants,
    };
    verify_coroutine_frame_mapping(&frame).unwrap();
    let mut bad_frame = frame.clone();
    bad_frame.cancel_instance = "wrong_shim".to_string();
    assert!(verify_coroutine_frame_mapping(&bad_frame).is_err());

    validate_event_path(&["lock".into(), "clone".into(), "unlock".into()]).unwrap();
    assert!(validate_event_path(&["not_a_real_event".into()]).is_err());

    let mut op_traces = BTreeMap::new();
    op_traces.insert(
        "register.install".to_string(),
        (
            "clone".to_string(),
            vec![EventTraceRecord {
                events: vec!["lock".into(), "clone".into(), "unlock".into()],
                tag: None,
            }],
        ),
    );
    let transitions = vec![
        DriverTransitionEdge {
            edge_id: "e0".to_string(),
            owner: "driver".to_string(),
            operation: "register.install".to_string(),
            from_state: "s0".to_string(),
            to_state: "s1".to_string(),
            event_label: Some("registered".to_string()),
        },
        DriverTransitionEdge {
            edge_id: "e1".to_string(),
            owner: "runtime".to_string(),
            operation: "runtime.deliver".to_string(),
            from_state: "s1".to_string(),
            to_state: "s2".to_string(),
            event_label: Some("delivered".to_string()),
        },
    ];
    let mut abs = BTreeMap::new();
    abs.insert("s0".to_string(), "poll".to_string());
    abs.insert("s1".to_string(), "waiting".to_string());
    abs.insert("s2".to_string(), "done".to_string());

    let lowered = lower_driver_handoff(&transitions, &abs, &op_traces).unwrap();
    assert!(lowered.states.contains(&"internal.e0".to_string()));
    assert_eq!(lowered.transitions.len(), 3);

    let spec = RustEventVerificationSpec {
        claim_op: "or".to_string(),
        clear_op: "and".to_string(),
        sc_install: true,
        sc_shutdown: true,
        orders: vec![MemoryOrderObservation {
            first_fence_is_left: false,
            left_observes_closed: true,
            right_observes_lock: false,
            first_lock: LockOrderKind::Skipped,
        }],
        frame,
        operation_traces: op_traces,
        transitions,
        state_abstraction: abs,
        premises: vec!["Baseline Linux x86-64 TSO".to_string()],
    };
    let receipt = verify_rust_event_traces(&spec).unwrap();
    receipt.verify_integrity().unwrap();
    assert_eq!(receipt.status, ProofStatus::Conditional);
    assert!(!receipt.progress.discharged_by_safety);

    // Negative: deserializing RustEventVerificationReceipt with status=proved rejected!
    let mut bad_ev = serde_json::to_value(&receipt).unwrap();
    bad_ev["status"] = serde_json::json!("proved");
    assert!(serde_json::from_value::<RustEventVerificationReceipt>(bad_ev).is_err());

    // Keep EventAddress in scope for explicit verification
    assert_eq!(EventAddress::new("stack", 0).add(-8).offset, -8);
}

// ---------------------------------------------------------------------------
// 5. `rust_m2::matrix` Positive & Adversarial Negative Tests
// ---------------------------------------------------------------------------

#[test]
fn rust_m2_executable_matrix_orchestrator_positive_and_negative_controls() {
    let cargo_sha = "c".repeat(64);
    let space = RustRequestSpace {
        axes: vec!["metrics".to_string(), "tls".to_string()],
        excluded_targets: vec!["aarch64-unknown-linux-gnu".to_string()],
        unstable_features: vec!["unstable-cloud".to_string()],
        cargo_inputs_sha256: cargo_sha.clone(),
    };
    assert_eq!(space.total_stable_requests().unwrap(), 8);
    assert_eq!(space.total_stable_cells().unwrap(), 16);

    let req_default = RustFeatureRequest {
        features: vec![],
        defaults: true,
    };
    let req_tls = RustFeatureRequest {
        features: vec!["tls".to_string()],
        defaults: false,
    };

    let make_cell = |req: &RustFeatureRequest, profile: LoadedTagProfile| -> RustExecutableCellInput {
        let code = match profile {
            LoadedTagProfile::Dev => {
                hex::decode("0fb70783c0ff6683e8027209eb00c64424ff00eb05c64424ff018a4424ff2401c3")
                    .unwrap()
            }
            LoadedTagProfile::Release => {
                hex::decode("0fb70783e0fd6683f8000f94c0c3").unwrap()
            }
        };
        let src = match profile {
            LoadedTagProfile::Dev => {
                "pub fn is_mode(&self) -> bool { matches!(self, Mode::B | Mode::C) }"
            }
            LoadedTagProfile::Release => {
                "pub fn is_mode(&self) -> bool { matches!(self, Mode::A | Mode::C) }"
            }
        };
        let sym = "_RNvMs_4demoNtB2_4Mode7is_mode";
        let elf = build_synthetic_et_dyn(sym, &code);
        let mut providers = BTreeMap::new();
        providers.insert("tag".to_string(), (sym.to_string(), code.clone()));
        let rt = verify_runtime_link_inventory(&elf, &providers, SAMPLE_LD_BINDINGS, BTreeMap::new())
            .unwrap();
        let mut variants = BTreeMap::new();
        variants.insert("A".to_string(), 0);
        variants.insert("B".to_string(), 1);
        variants.insert("C".to_string(), 2);
        variants.insert("D".to_string(), 3);
        let tag = verify_loaded_tag_entry(
            &LoadedTagEntryInput {
                profile,
                definition_id: "def::is_mode".to_string(),
                instance_id: "cgu0:inst_is_mode".to_string(),
                qualified_name: "demo::Mode::is_mode".to_string(),
                symbol: sym.to_string(),
                enum_name: "Mode".to_string(),
                source_snippet: src.to_string(),
                source_sha256: sha256_bytes(src.as_bytes()),
                variants,
                observed_readback: format!("serial {} {}", 0x1000, hex::encode(&code)),
            },
            &rt,
            "tag",
        )
        .unwrap();

        let mut roots = BTreeMap::new();
        roots.insert(
            "def::is_mode".to_string(),
            RustRootCellEntry {
                definition_id: "def::is_mode".to_string(),
                name: Some("demo::Mode::is_mode".to_string()),
                emitted_instances: vec!["cgu0:inst_is_mode".to_string()],
                linked_instances: vec!["cgu0:inst_is_mode".to_string()],
                outcome: ProofStatus::Conditional,
                certificate_sha256: Some(tag.receipt_sha256.clone()),
            },
        );
        roots.insert(
            "def::execute".to_string(),
            RustRootCellEntry {
                definition_id: "def::execute".to_string(),
                name: Some("demo::Session::execute".to_string()),
                emitted_instances: vec!["cgu1:inst_exec".to_string()],
                linked_instances: vec!["cgu1:inst_exec".to_string()],
                outcome: ProofStatus::Unproved,
                certificate_sha256: None,
            },
        );

        let sem = sha256_bytes(format!("{req:?}:{profile:?}").as_bytes());
        RustExecutableCellInput {
            request: req.clone(),
            profile,
            source_revision: "deadbeef1234".to_string(),
            source_dirty: false,
            cargo_inputs_sha256: cargo_sha.clone(),
            cold_semantic_digest: sem.clone(),
            primed_semantic_digest: sem,
            required_operations: vec![
                "demo::Mode::is_mode".to_string(),
                "demo::Session::execute".to_string(),
            ],
            roots,
            runtime_inventory: rt,
            loaded_tag_receipt: tag,
        }
    };

    let input = RustExecutableMatrixInput {
        matrix_id: "rust-driver-exec-matrix".to_string(),
        space: space.clone(),
        requests: vec![req_default.clone(), req_tls.clone()],
        cells: vec![
            make_cell(&req_default, LoadedTagProfile::Dev),
            make_cell(&req_default, LoadedTagProfile::Release),
            make_cell(&req_tls, LoadedTagProfile::Dev),
            make_cell(&req_tls, LoadedTagProfile::Release),
        ],
    };

    let receipt = evaluate_rust_executable_matrix(&input).unwrap();
    receipt.verify_integrity().unwrap();
    assert_eq!(receipt.stable_cells, 16);
    assert_eq!(receipt.selected_cells, 4);
    assert_eq!(receipt.missing_cells, 12);
    assert_eq!(receipt.conditional_roots, 4);
    assert_eq!(receipt.unproved_roots, 4);
    assert_eq!(receipt.transferred, 0);
    assert!(receipt.all_cold_equals_primed);
    assert_eq!(receipt.whole_crate_outcome, ProofStatus::Unproved);
    assert_eq!(receipt.whole_executable_outcome, ProofStatus::Unproved);
    assert!(!receipt.complete);
    assert!(!receipt.progress.discharged_by_safety);

    // Negative 1: Cold vs primed divergence rejected fail-closed
    let mut bad_primed = input.clone();
    bad_primed.cells[0].primed_semantic_digest = "f".repeat(64);
    assert!(evaluate_rust_executable_matrix(&bad_primed).is_err());

    // Negative 2: Missing `release` profile cell rejected fail-closed
    let mut missing_rel = input.clone();
    missing_rel.cells.pop();
    assert!(evaluate_rust_executable_matrix(&missing_rel).is_err());

    // Negative 3: Dirty source tree rejected
    let mut dirty = input.clone();
    dirty.cells[1].source_dirty = true;
    assert!(evaluate_rust_executable_matrix(&dirty).is_err());

    // Negative 4: Promoting an unchecked root rejected
    let mut promoted_root = input.clone();
    promoted_root.cells[0]
        .roots
        .get_mut("def::execute")
        .unwrap()
        .outcome = ProofStatus::Conditional;
    assert!(evaluate_rust_executable_matrix(&promoted_root).is_err());

    // Negative 5: Unsorted or out-of-space feature rejected
    let mut bad_feat = input.clone();
    bad_feat.requests[0].features = vec!["unknown_feat".to_string()];
    assert!(evaluate_rust_executable_matrix(&bad_feat).is_err());

    // Negative 6: Deserializing promoted whole_crate/whole_executable/complete/transferred rejected!
    for (field, bad_val) in [
        ("whole_crate_outcome", serde_json::json!("proved")),
        ("whole_executable_outcome", serde_json::json!("conditional")),
        ("complete", serde_json::json!(true)),
        ("transferred", serde_json::json!(1)),
    ] {
        let mut v = serde_json::to_value(&receipt).unwrap();
        v[field] = bad_val;
        assert!(
            serde_json::from_value::<RustExecutableMatrixReceipt>(v).is_err(),
            "field `{field}` promotion must fail closed on deserialize"
        );
    }
}

// ---------------------------------------------------------------------------
// 6. Extended C++ M2 Pilot (`PilotConfig`, `cxx_flags`, Multi-TU, `include_dirs`, `runtime_boundary_hooks`)
// ---------------------------------------------------------------------------

#[test]
fn pilot_config_cxx_flags_digest_and_fail_closed_serde() {
    let d1 = compute_cxx_flags_digest(
        &["-std=c++23".into(), "-O2".into(), "-fexceptions".into()],
        &[
            "-fexceptions".into(),
            "-DSEASTAR_SCHEDULING_GROUPS_COUNT=16".into(),
        ],
        &["/inc/a".into()],
    )
    .unwrap();
    let d2 = compute_cxx_flags_digest(
        &["-std=c++23".into(), "-O2".into(), "-fexceptions".into()],
        &[
            "-fexceptions".into(),
            "-DSEASTAR_SCHEDULING_GROUPS_COUNT=32".into(),
        ],
        &["/inc/a".into()],
    )
    .unwrap();
    assert_ne!(d1, d2, "cxx_flags digest must change when macro flag changes");

    let cfg = PilotConfig {
        pilot_name: "gate".to_string(),
        profile_id: "c++23-release".to_string(),
        work_dir: PathBuf::from("/tmp/gate-work"),
        clang_bin: None,
        cxx_flags: vec![
            "-fexceptions".to_string(),
            "-DSEASTAR_SCHEDULING_GROUPS_COUNT=16".to_string(),
        ],
        extra_sources: vec![PathBuf::from("src/gate_helper.cc")],
        include_dirs: vec![PathBuf::from("include/seastar")],
        runtime_boundary_hooks: vec![
            "seastar::gate::close_hook".to_string(),
            "seastar::reactor::schedule_hook".to_string(),
        ],
        link_pie_executable: true,
    };
    let json = serde_json::to_string(&cfg).unwrap();
    let parsed: PilotConfig = serde_json::from_str(&json).unwrap();
    assert_eq!(parsed, cfg);

    // Unknown field rejected by deny_unknown_fields
    let mut bad_cfg = serde_json::to_value(&cfg).unwrap();
    bad_cfg["legacy_flag"] = serde_json::json!(true);
    assert!(serde_json::from_value::<PilotConfig>(bad_cfg).is_err());
}

fn discover_real_runner() -> Option<AnTTRunner> {
    AnTTToolchain::discover().ok().map(AnTTRunner::new)
}

#[test]
fn pilot_multi_tu_seastar_gate_cxx_flags_hooks_and_invalidation() {
    let Some(runner) = discover_real_runner() else {
        return;
    };
    let tmp = TempDir::new().unwrap();
    let repo_root = tmp.path().join("repo");
    let custom_inc = repo_root.join("seastar_inc");
    fs::create_dir_all(repo_root.join("include")).unwrap();
    fs::create_dir_all(&custom_inc).unwrap();
    fs::create_dir_all(repo_root.join("src")).unwrap();
    fs::create_dir_all(repo_root.join("models")).unwrap();
    fs::create_dir_all(repo_root.join("work")).unwrap();

    // Custom header in `include_dirs` using `-DSEASTAR_SCHEDULING_GROUPS_COUNT=16`
    atomic_write_text(
        &custom_inc.join("gate_config.hh"),
        r#"#pragma once
#ifndef SEASTAR_SCHEDULING_GROUPS_COUNT
#error "SEASTAR_SCHEDULING_GROUPS_COUNT must be defined via cxx_flags"
#endif
inline constexpr int k_gate_groups = SEASTAR_SCHEDULING_GROUPS_COUNT;
extern "C" int gate_helper_check(int x);
"#,
    )
    .unwrap();

    // Pilot header
    atomic_write_text(
        &repo_root.join("include/gate_pilot.hh"),
        r#"#pragma once
#include "gate_config.hh"
inline int gate_try_enter(int count) {
    if (count < 0 || count >= k_gate_groups) return -1;
    return count + 1;
}
"#,
    )
    .unwrap();

    // Sidecar
    atomic_write_text(
        &repo_root.join("include/gate_pilot.hh.contracts.hpp"),
        "//@ bind {\"id\": \"seastar::gate::try_enter\", \"owner\": {\"file\": \"include/gate_pilot.hh\", \"line\": 3}}\n\
         //@ status ready\n",
    )
    .unwrap();

    // Primary harness TU (uses -fexceptions try/catch + calls external helper TU)
    atomic_write_text(
        &repo_root.join("src/gate_harness.cc"),
        r#"#include "include/gate_pilot.hh"
int main() {
    int r = gate_try_enter(1);
    return gate_helper_check(r);
}
"#,
    )
    .unwrap();

    // Second TU (`extra_sources`) linked together with primary harness!
    atomic_write_text(
        &repo_root.join("src/gate_helper.cc"),
        r#"#include "gate_config.hh"
extern "C" int gate_helper_check(int x) {
    return (x > 0 && x <= k_gate_groups) ? 0 : 1;
}
"#,
    )
    .unwrap();

    // Constructive AnTT model
    atomic_write_text(
        &repo_root.join("models/GateModel.antt"),
        "from Prim.Native.Nat use ℕ\nfrom std.Path use ◌≡◌, refl\npub gate_zero : (0 : ℕ) ≡ 0\ngate_zero = refl\n",
    )
    .unwrap();

    // Valid boundary registry alongside `runtime_boundary_hooks`
    atomic_write_text(
        &repo_root.join("boundaries.toml"),
        r#"schema_version = 1
kind = "boundary-registry"
repository = "seastar-gate-pilot"

[scope]
policy_statement = "Catalogs explicit trust and impossibility boundaries. Entries never permit unconditional proved verdicts, and safety never discharges progress."

[[categories]]
id = "compiler_and_toolchain"
title = "Optimizing compiler and toolchain"
description = "Unverified compiler lowering and optimization pipelines."

[[entries]]
id = "compiler/ordinary-clang-seastar-executable"
category = "compiler_and_toolchain"
title = "Ordinary optimizing Clang C++23 pipeline"
boundary_kind = "unverified-toolchain"
target_patterns = ["ordinary_clang_seastar_executable"]
rationale = "Clang C++23 backend beyond checked IR/x86 edges remains an explicit #219 boundary."
strongest_achievable_guarantee = "Conditional under explicit compiler translation and runtime assumptions."
allowed_verdicts = ["conditional", "unsupported"]
forbidden_verdicts = ["proved"]

[[entries.sources]]
path = "include/gate_pilot.hh"
generated = false
scope = "symbol-scoped"

[[entries.required_assumptions]]
id = "compiler_translation_soundness"
category = "compiler_translation"
description = "Clang 22 backend preserves unchecked linking and CRT startup invariants."
discharge_path = "Run M2 executable assurance pipeline (contracts exec)."

[entries.progress_policy]
discharged_by_safety = false
requires_separate_progress_premises = true
note = "Safety proofs never discharge gate drain progress."
"#,
    )
    .unwrap();

    let cfg_toml = r#"
schema_version = 1

[project]
name = "seastar-gate-pilot"
language = "cpp"
source_roots = ["include", "src"]

[toolchain]
image = "cpp-contracts-toolchain:pinned"
lock_file = "toolchain.lock"
antt_kernel = "both"
allow_axioms = false
allow_holes = false

[boundaries]
registry = "boundaries.toml"

[profiles."c++23-release"]
std = "c++23"
mode = "release"

[exec.pilots.gate]
header = "include/gate_pilot.hh"
sidecar = "include/gate_pilot.hh.contracts.hpp"
harness = "src/gate_harness.cc"
models_dir = "models"
profiles = ["c++23-release"]
"#;
    let cfg = parse_config_str(cfg_toml).unwrap();

    let pilot_cfg = PilotConfig {
        pilot_name: "gate".to_string(),
        profile_id: "c++23-release".to_string(),
        work_dir: repo_root.join("work"),
        clang_bin: None,
        cxx_flags: vec![
            "-fexceptions".to_string(),
            "-DSEASTAR_SCHEDULING_GROUPS_COUNT=16".to_string(),
        ],
        extra_sources: vec![PathBuf::from("src/gate_helper.cc")],
        include_dirs: vec![custom_inc.clone()],
        runtime_boundary_hooks: vec![
            "seastar::gate::close_hook".to_string(),
            "seastar::reactor::schedule_hook".to_string(),
        ],
        link_pie_executable: true,
    };

    let receipt = run_configured_pilot(&repo_root, &cfg, &runner, &pilot_cfg).unwrap();

    // Verify multi-TU + cxx_flags + hooks + conditional capping
    assert_eq!(receipt.executable_outcome, ProofStatus::Conditional);
    assert!(!receipt.unconditional_proved);
    assert!(!receipt.progress.discharged_by_safety);
    assert!(receipt.stage2_llvm_ir.compiler_flags.iter().any(|f| f == "-fexceptions"));
    assert!(!receipt.stage2_llvm_ir.compiler_flags.iter().any(|f| f == "-fno-exceptions"));
    assert_eq!(receipt.stage1_source.extra_source_sha256s.len(), 1);
    assert_eq!(receipt.stage2_llvm_ir.extra_llvm_ir_sha256s.len(), 1);
    assert_eq!(receipt.stage3_x86_64.extra_object_sha256s.len(), 1);
    assert!(receipt.stage3_x86_64.executable_inspection.is_some());
    assert_eq!(
        receipt.stage4_concurrency.runtime_boundary_hooks,
        pilot_cfg.runtime_boundary_hooks
    );

    // Baseline verification succeeds
    let rep_ok = verify_configured_pilot_receipt(&receipt, &repo_root, &cfg, &pilot_cfg);
    assert!(rep_ok.valid, "diagnostics: {:?}", rep_ok.diagnostics);

    // Negative 1: Mutating `cxx_flags` invalidates Axis 3 (`CompilerFlags`)
    let mut mutated_flags = pilot_cfg.clone();
    mutated_flags.cxx_flags = vec![
        "-fexceptions".to_string(),
        "-DSEASTAR_SCHEDULING_GROUPS_COUNT=32".to_string(),
    ];
    let rep_flags = verify_configured_pilot_receipt(&receipt, &repo_root, &cfg, &mutated_flags);
    assert!(!rep_flags.valid);
    assert!(rep_flags.invalidated_axes.contains(&InvalidationAxis::CompilerFlags));

    // Negative 2: Mutating `runtime_boundary_hooks` invalidates Axis 6 (`BoundaryRegistry`)
    let mut mutated_hooks = pilot_cfg.clone();
    mutated_hooks.runtime_boundary_hooks.push("seastar::extra_hook".to_string());
    let rep_hooks = verify_configured_pilot_receipt(&receipt, &repo_root, &cfg, &mutated_hooks);
    assert!(!rep_hooks.valid);
    assert!(rep_hooks.invalidated_axes.contains(&InvalidationAxis::BoundaryRegistry));

    // Negative 3: Mutating `extra_sources` file on disk invalidates Axis 1 (`Source`)
    let helper_path = repo_root.join("src/gate_helper.cc");
    let orig_helper = fs::read_to_string(&helper_path).unwrap();
    atomic_write_text(&helper_path, &format!("{orig_helper}\n// mutated\n")).unwrap();
    let rep_src = verify_pilot_receipt(&receipt, &repo_root, &cfg, Some("c++23-release"), None);
    assert!(!rep_src.valid);
    assert!(rep_src.invalidated_axes.contains(&InvalidationAxis::Source));
    atomic_write_text(&helper_path, &orig_helper).unwrap();

    // Negative 4: Mutating extra TU `.ll` invalidates Axis 7 (`LlvmIr`)
    let extra_ll = PathBuf::from(
        receipt
            .stage2_llvm_ir
            .extra_llvm_ir_sha256s
            .keys()
            .next()
            .unwrap(),
    );
    let orig_ll = fs::read_to_string(&extra_ll).unwrap();
    atomic_write_text(&extra_ll, &format!("{orig_ll}\n; mutated\n")).unwrap();
    let rep_ll = verify_pilot_receipt(&receipt, &repo_root, &cfg, Some("c++23-release"), None);
    assert!(!rep_ll.valid);
    assert!(rep_ll.invalidated_axes.contains(&InvalidationAxis::LlvmIr));
    atomic_write_text(&extra_ll, &orig_ll).unwrap();

    // Negative 5: Mutating extra TU `.o` invalidates Axis 8 (`ObjectAsm`)
    let extra_obj = PathBuf::from(
        receipt
            .stage3_x86_64
            .extra_object_sha256s
            .keys()
            .next()
            .unwrap(),
    );
    let orig_obj = fs::read(&extra_obj).unwrap();
    let mut bad_obj = orig_obj.clone();
    bad_obj[0] ^= 0xff;
    fs::write(&extra_obj, &bad_obj).unwrap();
    let rep_obj = verify_pilot_receipt(&receipt, &repo_root, &cfg, Some("c++23-release"), None);
    assert!(!rep_obj.valid);
    assert!(rep_obj.invalidated_axes.contains(&InvalidationAxis::ObjectAsm));
    fs::write(&extra_obj, &orig_obj).unwrap();

    // Negative 6: Deserializing receipt with runtime_boundary_hooks + executable_outcome=proved rejected!
    let mut bad_rcpt = serde_json::to_value(&receipt).unwrap();
    bad_rcpt["executable_outcome"] = serde_json::json!("proved");
    assert!(serde_json::from_value::<PilotEvidenceReceipt>(bad_rcpt).is_err());

    // Restored state passes cleanly again
    let rep_restored = verify_configured_pilot_receipt(&receipt, &repo_root, &cfg, &pilot_cfg);
    assert!(rep_restored.valid);
}
