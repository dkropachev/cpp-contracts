//! Fail-closed C/eBPF ELF64 (`EM_BPF = 247`) verification tests (`#600`).
//!
//! Compiles real generic XDP/eBPF packet filter C programs with
//! `clang -target bpf -O2 -c` whenever a BPF-capable Clang is available
//! (such as `/usr/bin/clang` inside container `7702c5d1fda9` and Ubuntu CI),
//! and also validates raw ELF64 `EM_BPF` bytecode fixtures so every positive
//! and negative control runs deterministically in every environment.

use contracts_exec::ebpf::{
    build_synthetic_ebpf_elf64, verify_ebpf_elf_bytes, verify_ebpf_elf_object,
    verify_ebpf_witness_against_object, verify_ebpf_witness_fingerprint, EbpfVerifyOptions,
};
use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use tempfile::TempDir;

fn insn(opcode: u8, dst: u8, src: u8, off: i16, imm: i32) -> [u8; 8] {
    let mut b = [0u8; 8];
    b[0] = opcode;
    b[1] = (dst & 0x0f) | ((src & 0x0f) << 4);
    b[2..4].copy_from_slice(&off.to_le_bytes());
    b[4..8].copy_from_slice(&imm.to_le_bytes());
    b
}

fn concat_insns(list: &[[u8; 8]]) -> Vec<u8> {
    let mut out = Vec::with_capacity(list.len() * 8);
    for i in list {
        out.extend_from_slice(i);
    }
    out
}

fn find_bpf_clang() -> Option<PathBuf> {
    let tmp = TempDir::new().ok()?;
    let probe_c = tmp.path().join("probe.c");
    let probe_o = tmp.path().join("probe.o");
    fs::write(&probe_c, "int f(void) { return 0; }\n").ok()?;
    for candidate in ["/usr/bin/clang", "clang"] {
        let ok = Command::new(candidate)
            .args(["-target", "bpf", "-O2", "-c"])
            .arg(&probe_c)
            .arg("-o")
            .arg(&probe_o)
            .output()
            .map(|o| o.status.success())
            .unwrap_or(false);
        if ok && probe_o.exists() {
            return Some(PathBuf::from(candidate));
        }
    }
    None
}

fn compile_bpf_c(clang: &Path, dir: &Path, name: &str, src: &str) -> PathBuf {
    let c_path = dir.join(format!("{name}.c"));
    let o_path = dir.join(format!("{name}.o"));
    fs::write(&c_path, src).expect("write bpf C source");
    let out = Command::new(clang)
        .args(["-target", "bpf", "-O2", "-c"])
        .arg(&c_path)
        .arg("-o")
        .arg(&o_path)
        .output()
        .expect("invoke clang -target bpf");
    assert!(
        out.status.success(),
        "clang -target bpf failed for `{name}`:\n{}",
        String::from_utf8_lossy(&out.stderr)
    );
    o_path
}

#[test]
fn ebpf_real_clang_positive_and_negative_controls() {
    let Some(clang) = find_bpf_clang() else {
        // Synthetic raw-ELF tests below still exercise every verifier check
        // on hosts without a BPF-enabled clang backend.
        return;
    };
    let tmp = TempDir::new().unwrap();

    // Positive control 1: bounded XDP Ethernet/IPv4 packet parser.
    let xdp_good = compile_bpf_c(
        &clang,
        tmp.path(),
        "xdp_good",
        r#"
struct xdp_md {
    unsigned int data;
    unsigned int data_end;
};

__attribute__((section("xdp"), used))
int xdp_eth_filter(struct xdp_md *ctx) {
    unsigned char *data = (unsigned char *)(long)ctx->data;
    unsigned char *data_end = (unsigned char *)(long)ctx->data_end;
    if (data + 14 > data_end)
        return 1; // XDP_DROP
    if (data[12] == 0x08 && data[13] == 0x00)
        return 2; // XDP_PASS
    return 1;
}
"#,
    );
    let witness = verify_ebpf_elf_object(&xdp_good, &EbpfVerifyOptions::default())
        .expect("parse clang BPF object");
    assert!(
        witness.passed,
        "bounded XDP parser should pass, got violations: {:?}",
        witness.violations
    );
    assert_eq!(witness.program_section, "xdp");
    assert!(witness.packet_access_count >= 2);
    assert!(witness.max_verified_packet_offset >= 14);
    assert!(witness.exit_instruction_count >= 1);
    assert!(verify_ebpf_witness_fingerprint(&witness));
    verify_ebpf_witness_against_object(&witness, &xdp_good)
        .expect("sealed witness matches live .o");

    // Negative control (1-bit bytecode tamper in `.o` MUST fail witness re-verification!)
    let mut raw_obj = fs::read(&xdp_good).unwrap();
    let tampered_path = tmp.path().join("xdp_good_tampered.o");
    // Flip 1 bit in the middle of the object (inside the ELF bytes / bytecode).
    let flip_idx = 64.min(raw_obj.len() - 1);
    raw_obj[flip_idx] ^= 0x01;
    fs::write(&tampered_path, &raw_obj).unwrap();
    assert!(
        verify_ebpf_witness_against_object(&witness, &tampered_path).is_err(),
        "1-bit tamper in eBPF .o must invalidate witness"
    );

    // Positive control 2: bounded loop with explicit counter (unroll disabled so Clang emits a back-edge).
    let xdp_loop = compile_bpf_c(
        &clang,
        tmp.path(),
        "xdp_bounded_loop",
        r#"
struct xdp_md {
    unsigned int data;
    unsigned int data_end;
};

__attribute__((section("xdp"), used))
int xdp_bounded_sum(struct xdp_md *ctx) {
    unsigned char *data = (unsigned char *)(long)ctx->data;
    unsigned char *data_end = (unsigned char *)(long)ctx->data_end;
    if (data + 4 > data_end)
        return 1;
    unsigned int acc = 0;
    #pragma clang loop unroll(disable)
    for (int i = 0; i < 4; i++) {
        acc += data[i];
    }
    return (acc & 1) ? 2 : 1;
}
"#,
    );
    let loop_witness = verify_ebpf_elf_object(&xdp_loop, &EbpfVerifyOptions::default())
        .expect("parse bounded-loop BPF object");
    assert!(
        loop_witness.passed,
        "bounded loop XDP program should pass, got violations: {:?}",
        loop_witness.violations
    );
    assert!(loop_witness.packet_access_count >= 4);

    // Negative control 1 (real Clang): unbounded loop / infinite loop fails closed!
    let xdp_inf = compile_bpf_c(
        &clang,
        tmp.path(),
        "xdp_infinite_loop",
        r#"
struct xdp_md {
    unsigned int data;
    unsigned int data_end;
};

__attribute__((section("xdp"), used))
int xdp_spin(struct xdp_md *ctx) {
    unsigned int n = ctx->data;
    volatile unsigned int sink = 0;
    while (n != 0) {
        sink += n;
        n -= 1;
    }
    return (int)sink;
}
"#,
    );
    let inf_witness = verify_ebpf_elf_object(&xdp_inf, &EbpfVerifyOptions::default())
        .expect("parse infinite-loop BPF object");
    assert!(!inf_witness.passed, "unbounded loop must fail closed");
    assert!(
        inf_witness
            .violations
            .iter()
            .any(|v| v.code == "unbounded_loop_or_cycle" || v.code == "state_space_limit_exceeded"),
        "expected unbounded_loop_or_cycle, got: {:?}",
        inf_witness.violations
    );

    // Negative control 2 (real Clang): unallowed BPF helper call fails closed!
    let xdp_helper = compile_bpf_c(
        &clang,
        tmp.path(),
        "xdp_unallowed_helper",
        r#"
struct xdp_md {
    unsigned int data;
    unsigned int data_end;
};

static unsigned long long (*bpf_ktime_get_ns)(void) = (void *)5;

__attribute__((section("xdp"), used))
int xdp_time_check(struct xdp_md *ctx) {
    unsigned long long ts = bpf_ktime_get_ns();
    return (ts & 1) ? 2 : 1;
}
"#,
    );
    let denied_witness = verify_ebpf_elf_object(&xdp_helper, &EbpfVerifyOptions::default())
        .expect("parse helper BPF object");
    assert!(!denied_witness.passed, "unallowed helper must fail closed");
    assert!(
        denied_witness
            .violations
            .iter()
            .any(|v| v.code == "unapproved_bpf_helper"),
        "expected unapproved_bpf_helper, got: {:?}",
        denied_witness.violations
    );

    // Same program PASSES when helper ID 5 is explicitly allowlisted!
    let mut allowed = BTreeSet::new();
    allowed.insert(5);
    let allowed_witness = verify_ebpf_elf_object(
        &xdp_helper,
        &EbpfVerifyOptions {
            allowed_helpers: allowed,
            ..EbpfVerifyOptions::default()
        },
    )
    .expect("parse helper BPF object with allowlist");
    assert!(
        allowed_witness.passed,
        "allowlisted helper 5 should pass, got: {:?}",
        allowed_witness.violations
    );
    assert_eq!(allowed_witness.invoked_helpers, vec![5]);

    // Negative control 3 (real Clang): unguarded packet access fails closed!
    let xdp_oob = compile_bpf_c(
        &clang,
        tmp.path(),
        "xdp_unguarded_pkt",
        r#"
struct xdp_md {
    unsigned int data;
    unsigned int data_end;
};

__attribute__((section("xdp"), used))
int xdp_oob_read(struct xdp_md *ctx) {
    unsigned char *data = (unsigned char *)(long)ctx->data;
    return data[12] == 0x08 ? 2 : 1;
}
"#,
    );
    let oob_witness = verify_ebpf_elf_object(&xdp_oob, &EbpfVerifyOptions::default())
        .expect("parse oob BPF object");
    assert!(!oob_witness.passed, "unguarded packet load must fail closed");
    assert!(
        oob_witness
            .violations
            .iter()
            .any(|v| v.code == "unguarded_packet_access"),
        "expected unguarded_packet_access, got: {:?}",
        oob_witness.violations
    );
}

#[test]
fn ebpf_raw_elf64_positive_and_all_negative_controls() {
    // 1. Positive control: exact bounded XDP parser bytecode
    let good_code = concat_insns(&[
        insn(0xb4, 0, 0, 0, 1),    // w0 = 1
        insn(0x61, 2, 1, 4, 0),    // w2 = *(u32 *)(r1 + 4)  (data_end)
        insn(0x61, 1, 1, 0, 0),    // w1 = *(u32 *)(r1 + 0)  (data)
        insn(0xbf, 3, 1, 0, 0),    // r3 = r1
        insn(0x07, 3, 0, 0, 14),   // r3 += 14
        insn(0x2d, 3, 2, 3, 0),    // if r3 > r2 goto +3 (pc=9 exit)
        insn(0x71, 4, 1, 12, 0),   // w4 = *(u8 *)(r1 + 12)
        insn(0x56, 4, 0, 1, 0x08), // if w4 != 0x08 goto +1 (pc=9 exit)
        insn(0xb4, 0, 0, 0, 2),    // w0 = 2
        insn(0x95, 0, 0, 0, 0),    // exit
    ]);
    let good_elf = build_synthetic_ebpf_elf64("xdp", &good_code);
    let w = verify_ebpf_elf_bytes("xdp_good.o", &good_elf, &EbpfVerifyOptions::default()).unwrap();
    assert!(w.passed, "expected pass, got: {:?}", w.violations);
    assert_eq!(w.packet_access_count, 1);
    assert_eq!(w.max_verified_packet_offset, 13);
    assert!(verify_ebpf_witness_fingerprint(&w));

    // 2. Negative control 1: unbounded backward jump cycle (`ja -1`)
    let cycle_code = concat_insns(&[
        insn(0xb7, 0, 0, 0, 1),  // r0 = 1
        insn(0x05, 0, 0, -1, 0), // ja -1 (self-loop!)
        insn(0x95, 0, 0, 0, 0),  // exit
    ]);
    let cycle_elf = build_synthetic_ebpf_elf64("xdp", &cycle_code);
    let w_cycle =
        verify_ebpf_elf_bytes("cycle.o", &cycle_elf, &EbpfVerifyOptions::default()).unwrap();
    assert!(!w_cycle.passed);
    assert!(w_cycle
        .violations
        .iter()
        .any(|v| v.code == "unbounded_loop_or_cycle"));

    // 3. Negative control 2: unallowed BPF helper call (helper #6 = bpf_trace_printk)
    let helper_code = concat_insns(&[
        insn(0x85, 0, 0, 0, 6), // call 6
        insn(0xb7, 0, 0, 0, 2), // r0 = 2
        insn(0x95, 0, 0, 0, 0), // exit
    ]);
    let helper_elf = build_synthetic_ebpf_elf64("xdp", &helper_code);
    let w_helper =
        verify_ebpf_elf_bytes("helper.o", &helper_elf, &EbpfVerifyOptions::default()).unwrap();
    assert!(!w_helper.passed);
    assert!(w_helper
        .violations
        .iter()
        .any(|v| v.code == "unapproved_bpf_helper"));

    // 4. Negative control 3: unguarded packet access past verified bound (reads offset 14 after checking 14!)
    let oob_code = concat_insns(&[
        insn(0xb4, 0, 0, 0, 1),  // w0 = 1
        insn(0x61, 2, 1, 4, 0),  // w2 = data_end
        insn(0x61, 1, 1, 0, 0),  // w1 = data
        insn(0xbf, 3, 1, 0, 0),  // r3 = r1
        insn(0x07, 3, 0, 0, 14), // r3 += 14
        insn(0x2d, 3, 2, 1, 0),  // if r3 > r2 goto exit
        insn(0x71, 4, 1, 14, 0), // w4 = *(u8 *)(r1 + 14) -> OOB! [14, 15) > 14!
        insn(0x95, 0, 0, 0, 0),  // exit
    ]);
    let oob_elf = build_synthetic_ebpf_elf64("xdp", &oob_code);
    let w_oob = verify_ebpf_elf_bytes("oob.o", &oob_elf, &EbpfVerifyOptions::default()).unwrap();
    assert!(!w_oob.passed);
    assert!(w_oob
        .violations
        .iter()
        .any(|v| v.code == "unguarded_packet_access"));

    // 5. Negative control 4: uninitialized R0 return at EXIT
    let uninit_r0 = concat_insns(&[insn(0x95, 0, 0, 0, 0)]); // immediate exit without setting r0
    let uninit_elf = build_synthetic_ebpf_elf64("xdp", &uninit_r0);
    let w_uninit =
        verify_ebpf_elf_bytes("uninit.o", &uninit_elf, &EbpfVerifyOptions::default()).unwrap();
    assert!(!w_uninit.passed);
    assert!(w_uninit
        .violations
        .iter()
        .any(|v| v.code == "uninitialized_r0_return"));

    // 6. Negative control 5: 1-bit tamper in BPF bytecode invalidates sealed witness
    let tmp = TempDir::new().unwrap();
    let obj_path = tmp.path().join("good.o");
    fs::write(&obj_path, &good_elf).unwrap();
    let disk_w = verify_ebpf_elf_object(&obj_path, &EbpfVerifyOptions::default()).unwrap();
    assert!(disk_w.passed);
    verify_ebpf_witness_against_object(&disk_w, &obj_path).unwrap();

    let mut bit_flipped = good_elf.clone();
    bit_flipped[64] ^= 0x01; // 1-bit flip in first instruction of BPF section
    fs::write(&obj_path, &bit_flipped).unwrap();
    assert!(verify_ebpf_witness_against_object(&disk_w, &obj_path).is_err());
}
