//! End-to-end generic out-of-tree (`--contracts-dir`) + direct `--compile-commands`
//! GNU11 C verification, unified `contracts kernel-abi validate-slice`, and fail-closed
//! mutation controls (`#602`).
//!
//! Uses strictly generic synthetic GNU11 C ring-buffer fixtures (repository-agnostic
//! per `AGENTS.md`).

use contracts_boundaries::kernel_abi::{
    verify_third_party_kernel_slice_fingerprint, ThirdPartyKernelSliceReceipt,
};
use contracts_cli::container::{build_container_argv_with_overlay, ContainerRuntime};
use contracts_cli::run_with_io;
use contracts_schema::ExitCode;
use serde_json::json;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use tempfile::TempDir;

const RING_UAPI_H: &str = r#"#ifndef GENERIC_RING_UAPI_H
#define GENERIC_RING_UAPI_H
#include <stddef.h>
#include <stdint.h>

#define RING_OP_NOP    0u
#define RING_OP_READ   1u
#define RING_OP_CANCEL 2u
#define RING_ERR_INVAL  22
#define RING_ERR_CANCEL 125

#define RING_CONTAINER_OF(ptr, type, member) ({ \
    const typeof(((type *)0)->member) *__mptr = (ptr); \
    (type *)((char *)__mptr - __builtin_offsetof(type, member)); \
})

#define RING_LIKELY(x)   __builtin_expect(!!(x), 1)
#define RING_UNLIKELY(x) __builtin_expect(!!(x), 0)

#define RING_READ_ONCE(x)  (*(const volatile typeof(x) *)&(x))
#define RING_WRITE_ONCE(x, val) do { *(volatile typeof(x) *)&(x) = (val); } while (0)

struct ring_cqe {
    uint64_t user_data;
    int32_t res;
    uint32_t flags;
};

struct ring_state {
    uint32_t head;
    uint32_t tail;
    uint32_t mask;
    uint32_t cq_tail;
    uint32_t cq_mask;
    uint32_t overflow_count;
    struct ring_cqe cqes[16];
};

struct ring_node {
    uint32_t tag;
};

struct ring_req {
    uint64_t user_data;
    uint32_t opcode;
    uint32_t len;
    uint8_t *buf;
    struct ring_node node;
    int32_t canceled;
};

#endif
"#;

const RING_OPS_C_GOOD: &str = r#"#include "ring_uapi.h"

void post_completion(struct ring_state *r, struct ring_req *req, int32_t res) {
    uint32_t slot = r->cq_tail & r->cq_mask;
    r->cqes[slot].user_data = req->user_data;
    r->cqes[slot].res = res;
    r->cqes[slot].flags = 0u;
    __atomic_store_n(&r->cq_tail, r->cq_tail + 1u, __ATOMIC_RELEASE);
}

uint32_t ring_slot_index(uint32_t tail, uint32_t mask) {
    return ({
        typeof(tail) _t = tail;
        _t & mask;
    });
}

uint32_t ring_acquire_head(const struct ring_state *r) {
    return __atomic_load_n(&r->head, __ATOMIC_ACQUIRE);
}

void ring_publish_tail(struct ring_state *r, uint32_t next) {
    __atomic_store_n(&r->tail, next, __ATOMIC_RELEASE);
}

int32_t ring_cancel_req(struct ring_state *r, struct ring_node *node) {
    struct ring_req *req = RING_CONTAINER_OF(node, struct ring_req, node);
    if (RING_UNLIKELY(!r || !req)) {
        return -RING_ERR_INVAL;
    }
    RING_WRITE_ONCE(req->canceled, 1);
    post_completion(r, req, -RING_ERR_CANCEL);
    return 0;
}

int32_t ring_submit_req(struct ring_state *r, struct ring_req *req) {
    if (RING_UNLIKELY(!r || !req)) {
        return -RING_ERR_INVAL;
    }
    if (RING_LIKELY(req->buf != (uint8_t *)0 && req->len > 0u)) {
        req->buf[0] = (uint8_t)(req->opcode & 0xffu);
    }
    post_completion(r, req, 0);
    return 0;
}
"#;

const KERNEL_ABI_CONTRACT_TOML: &str = r#"
schema_version = 1
kind = "kernel-abi-contract"
repository = "example/generic-consumer"
target_os = "linux"
target_arch = "x86_64"

[[syscalls]]
name = "read"
nr_x86_64 = 0
preconditions = ["fd is readable"]
postconditions = ["reads into buffer"]
allowed_errnos = ["EAGAIN", "EBADF", "EINTR", "EINVAL"]

[[syscalls]]
name = "write"
nr_x86_64 = 1
preconditions = ["fd is writable"]
postconditions = ["writes from buffer"]
allowed_errnos = ["EAGAIN", "EBADF", "EINTR", "EINVAL"]

[[syscalls]]
name = "eventfd2"
nr_x86_64 = 290
preconditions = ["valid EFD flags"]
postconditions = ["returns eventfd descriptor"]
allowed_errnos = ["EAGAIN", "EINVAL", "EMFILE", "ENFILE", "ENOMEM"]
probe = "eventfd2"
"#;

fn find_fn_owner(src: &str, fn_name_paren: &str) -> (usize, usize, usize) {
    let offset = src
        .find(fn_name_paren)
        .unwrap_or_else(|| panic!("missing `{fn_name_paren}` in fixture C source"));
    let line = src[..offset].bytes().filter(|&b| b == b'\n').count() + 1;
    let line_start = src[..offset].rfind('\n').map(|i| i + 1).unwrap_or(0);
    let col = offset - line_start + 1;
    (line, col, offset)
}

fn build_sidecar_for_source(src: &str) -> String {
    let (l_post, c_post, o_post) = find_fn_owner(src, "post_completion(");
    let (l_idx, c_idx, o_idx) = find_fn_owner(src, "ring_slot_index(");
    let (l_acq, c_acq, o_acq) = find_fn_owner(src, "ring_acquire_head(");
    let (l_pub, c_pub, o_pub) = find_fn_owner(src, "ring_publish_tail(");
    let (l_can, c_can, o_can) = find_fn_owner(src, "ring_cancel_req(");
    let (l_sub, c_sub, o_sub) = find_fn_owner(src, "ring_submit_req(");

    format!(
        r#"#pragma once
namespace cpp_contract_sidecars {{

//@ target post_completion
//@ bind {{"id":"clang:1111111111111111111111111111111111111111111111111111111111111111","canonical_signature":"void (struct ring_state *, struct ring_req *, int32_t)","owner":{{"file":"src/ring_ops.c","line":{l_post},"column":{c_post},"offset":{o_post}}},"profiles":{{"gnu11-dev":{{}}}}}}
//@ status ready
//@ provenance independent
//@ requires true
//@ ensures bounded_by_mask(cq_mask) && release_store(cq_tail)
//@ throws false
//@ modifies r->cqes, r->cq_tail
void post_completion(struct ring_state *r, struct ring_req *req, int32_t res);

//@ target ring_slot_index
//@ bind {{"id":"clang:2222222222222222222222222222222222222222222222222222222222222222","canonical_signature":"uint32_t (uint32_t, uint32_t)","owner":{{"file":"src/ring_ops.c","line":{l_idx},"column":{c_idx},"offset":{o_idx}}},"profiles":{{"gnu11-dev":{{}}}}}}
//@ status ready
//@ provenance independent
//@ requires true
//@ ensures bounded_by_mask(mask)
//@ throws false
//@ modifies nothing
uint32_t ring_slot_index(uint32_t tail, uint32_t mask);

//@ target ring_acquire_head
//@ bind {{"id":"clang:3333333333333333333333333333333333333333333333333333333333333333","canonical_signature":"uint32_t (const struct ring_state *)","owner":{{"file":"src/ring_ops.c","line":{l_acq},"column":{c_acq},"offset":{o_acq}}},"profiles":{{"gnu11-dev":{{}}}}}}
//@ status ready
//@ provenance independent
//@ requires true
//@ ensures acquire_load(head)
//@ throws false
//@ modifies nothing
uint32_t ring_acquire_head(const struct ring_state *r);

//@ target ring_publish_tail
//@ bind {{"id":"clang:4444444444444444444444444444444444444444444444444444444444444444","canonical_signature":"void (struct ring_state *, uint32_t)","owner":{{"file":"src/ring_ops.c","line":{l_pub},"column":{c_pub},"offset":{o_pub}}},"profiles":{{"gnu11-dev":{{}}}}}}
//@ status ready
//@ provenance independent
//@ requires true
//@ ensures release_store(tail)
//@ throws false
//@ modifies r->tail
void ring_publish_tail(struct ring_state *r, uint32_t next);

//@ target ring_cancel_req
//@ bind {{"id":"clang:5555555555555555555555555555555555555555555555555555555555555555","canonical_signature":"int32_t (struct ring_state *, struct ring_node *)","owner":{{"file":"src/ring_ops.c","line":{l_can},"column":{c_can},"offset":{o_can}}},"profiles":{{"gnu11-dev":{{}}}}}}
//@ status ready
//@ provenance independent
//@ requires true
//@ ensures emits_value(post_completion, -125) && calls_at_least_once(post_completion) && calls_at_most_once(post_completion) && no_access_after(post_completion, buf)
//@ throws false
//@ modifies r->cqes, r->cq_tail
int32_t ring_cancel_req(struct ring_state *r, struct ring_node *node);

//@ target ring_submit_req
//@ bind {{"id":"clang:6666666666666666666666666666666666666666666666666666666666666666","canonical_signature":"int32_t (struct ring_state *, struct ring_req *)","owner":{{"file":"src/ring_ops.c","line":{l_sub},"column":{c_sub},"offset":{o_sub}}},"profiles":{{"gnu11-dev":{{}}}}}}
//@ status ready
//@ provenance independent
//@ requires true
//@ ensures calls_at_least_once(post_completion) && calls_at_most_once(post_completion) && no_access_after(post_completion, buf)
//@ throws false
//@ modifies r->cqes, r->cq_tail, req->buf
int32_t ring_submit_req(struct ring_state *r, struct ring_req *req);

}}
"#
    )
}

fn git_init_and_commit(repo: &Path) -> String {
    let run = |args: &[&str]| {
        let out = Command::new("git")
            .args(args)
            .current_dir(repo)
            .output()
            .expect("git command");
        assert!(
            out.status.success(),
            "git {:?} failed: {}",
            args,
            String::from_utf8_lossy(&out.stderr)
        );
        String::from_utf8_lossy(&out.stdout).trim().to_string()
    };
    run(&["init"]);
    run(&["config", "user.email", "test@example.com"]);
    run(&["config", "user.name", "Test User"]);
    run(&["add", "."]);
    run(&["commit", "-m", "initial upstream C snapshot"]);
    run(&["rev-parse", "HEAD"])
}

fn setup_upstream_and_overlay(
    tmp: &TempDir,
    ring_ops_c: &str,
) -> (PathBuf, PathBuf, PathBuf, String) {
    let upstream = tmp.path().join("upstream-c-repo");
    let overlay = tmp.path().join("contracts-overlay");
    fs::create_dir_all(upstream.join("include")).unwrap();
    fs::create_dir_all(upstream.join("src")).unwrap();
    fs::write(upstream.join("include/ring_uapi.h"), RING_UAPI_H).unwrap();
    fs::write(upstream.join("src/ring_ops.c"), ring_ops_c).unwrap();
    let git_rev = git_init_and_commit(&upstream);

    fs::create_dir_all(overlay.join("contracts")).unwrap();
    fs::create_dir_all(overlay.join("src")).unwrap();
    fs::write(
        overlay.join("contracts.toml"),
        r#"schema_version = 1

[project]
name = "generic-ring-c"
language = "cpp"
source_roots = ["src"]
exclude_prefixes = []

[toolchain]
image = "ghcr.io/dkropachev/cpp-contracts-toolchain:pinned"
lock_file = "contracts/toolchain.lock"
antt_kernel = "both"
allow_axioms = false
allow_holes = false

[boundaries]
registry = "contracts/boundaries.toml"
require_canonical = false

[profiles.gnu11-dev]
std = "gnu11"
mode = "dev"
target_triple = "x86_64-unknown-linux-gnu"
"#,
    )
    .unwrap();
    fs::write(
        overlay.join("contracts/toolchain.lock"),
        "clang=22.1.8\nantt=dual\n",
    )
    .unwrap();
    fs::write(
        overlay.join("contracts/boundaries.toml"),
        r#"schema_version = 1
kind = "boundary-registry"
repository = "generic-ring-c"

[scope]
declared_profiles = ["gnu11-dev"]
policy_statement = "All residual TCB and deeper runtime internals are explicitly cataloged."

[[categories]]
id = "compiler_and_toolchain"
title = "Compiler & Toolchain"
description = "Unverified compiler/toolchain boundaries."

[[categories]]
id = "syscall_and_kernel"
title = "Deeper Kernel & OS Internals"
description = "Deeper mm/fs/block/sched internals outside the verified slice."

[[entries]]
id = "compiler/unchecked-codegen"
category = "compiler_and_toolchain"
title = "Optimizing GNU-C compiler codegen boundary"
boundary_kind = "unverified-toolchain"
boundary_class = "unverified-tcb"
target_patterns = ["ring_*", "post_completion"]
rationale = "Residual optimizing compiler lowering outside verified LLVM IR / ELF slice"
strongest_achievable_guarantee = "conditional"
allowed_verdicts = ["conditional", "unsupported"]
forbidden_verdicts = ["proved"]

[[entries.sources]]
path = "src/ring_ops.c"
scope = "whole-file"

[[entries.required_assumptions]]
id = "compiler_preserves_gnu11_semantics"
category = "compiler_translation"
description = "Pinned Clang 22.1.8 preserves C11/GNU11 memory ordering and scalar semantics"
discharge_path = "M2 ELF64 preservation check"

[entries.progress_policy]
discharged_by_safety = false
requires_separate_progress_premises = true
note = "Safety never discharges progress."

[[entries]]
id = "kernel/deeper-subsystems"
category = "syscall_and_kernel"
title = "Deeper kernel/OS subsystems outside verified ring slice"
boundary_kind = "external-trusted-component"
boundary_class = "unverified-tcb"
target_patterns = ["ring_submit_*"]
rationale = "Deeper mm/fs/block/sched internals outside the verified ring slice"
strongest_achievable_guarantee = "conditional"
allowed_verdicts = ["conditional", "unsupported"]
forbidden_verdicts = ["proved"]

[[entries.sources]]
path = "src/ring_ops.c"
scope = "symbol-scoped"

[[entries.required_assumptions]]
id = "underlying_runtime_honors_abi"
category = "os_kernel_syscall"
description = "Underlying allocator and scheduler honor kernel ABI preconditions"
discharge_path = "Live host kernel conformance gate"

[entries.progress_policy]
discharged_by_safety = false
requires_separate_progress_premises = true
note = "Safety never discharges progress."
"#,
    )
    .unwrap();
    fs::write(
        overlay.join("src/ring_ops.c.contracts.hpp"),
        build_sidecar_for_source(ring_ops_c),
    )
    .unwrap();

    // Generate a standalone Kbuild-style compile_commands.json including GCC-only flags
    // (`-fconserve-stack`, `-mrecord-mcount`, `-mindirect-branch=thunk-extern`,
    // `-mfunction-return=thunk-extern`, `-Wp,-MMD,...`) to verify they are stripped cleanly.
    let cdb_path = tmp.path().join("compile_commands.json");
    let cdb = json!([
        {
            "directory": upstream.to_string_lossy(),
            "file": upstream.join("src/ring_ops.c").to_string_lossy(),
            "arguments": [
                "gcc",
                "-std=gnu11",
                "-D__KERNEL__",
                "-Iinclude",
                "-fconserve-stack",
                "-mrecord-mcount",
                "-mno-fp-ret-in-387",
                "-mindirect-branch=thunk-extern",
                "-mfunction-return=thunk-extern",
                "-ftrivial-auto-var-init=zero",
                "-Wp,-MMD,src/.ring_ops.o.d",
                "-c",
                "src/ring_ops.c",
                "-o",
                "src/ring_ops.o"
            ]
        }
    ]);
    fs::write(&cdb_path, serde_json::to_string_pretty(&cdb).unwrap()).unwrap();

    (upstream, overlay, cdb_path, git_rev)
}

fn pinned_tools_available() -> bool {
    let has_antt = contracts_antt::AnTTToolchain::discover().is_ok();
    let has_clang = contracts_exec::llvm_ir::discover_compiler("clang")
        .and_then(|p| contracts_exec::llvm_ir::probe_compiler_identity(&p))
        .is_ok_and(|id| id.binary_sha256 == "66ccf02b3e12df8800fde29bdc7990b898ac8279b29ad8c4b4da0d4477fd58a3");
    has_antt && has_clang
}

#[test]
fn container_delegation_mounts_contracts_dir_readonly_and_rejects_symlinks() {
    let tmp = TempDir::new().unwrap();
    let upstream = tmp.path().join("upstream");
    let overlay = tmp.path().join("overlay");
    fs::create_dir_all(&upstream).unwrap();
    fs::create_dir_all(&overlay).unwrap();

    let argv = build_container_argv_with_overlay(
        ContainerRuntime::Docker,
        "example/img:pinned",
        &upstream,
        None,
        Some(&overlay),
        &["cpp".into(), "verify".into()],
    )
    .unwrap();
    let mount_spec = format!("{}:/etc/contracts/overlay:ro", overlay.canonicalize().unwrap().display());
    assert!(argv.contains(&mount_spec), "argv={argv:?}");
    assert!(
        argv.windows(2).any(|w| w == ["--contracts-dir", "/etc/contracts/overlay"]),
        "argv={argv:?}"
    );

    #[cfg(unix)]
    {
        let link = tmp.path().join("overlay-link");
        std::os::unix::fs::symlink(&overlay, &link).unwrap();
        assert!(build_container_argv_with_overlay(
            ContainerRuntime::Docker,
            "example/img:pinned",
            &upstream,
            None,
            Some(&link),
            &["cpp".into(), "verify".into()],
        )
        .is_err());
    }
}

#[test]
fn out_of_tree_overlay_lint_rejects_detached_sidecar() {
    let tmp = TempDir::new().unwrap();
    let (upstream, overlay, _cdb, _rev) = setup_upstream_and_overlay(&tmp, RING_OPS_C_GOOD);

    // Positive: overlay lint passes with zero errors against unmodified upstream repo.
    let mut out = Vec::new();
    let mut err = Vec::new();
    let code = run_with_io(
        [
            "contracts",
            "--root",
            upstream.to_str().unwrap(),
            "--contracts-dir",
            overlay.to_str().unwrap(),
            "lint",
            "--fail-on-pending",
        ],
        &mut out,
        &mut err,
    );
    assert_eq!(code, ExitCode::Pass, "stderr={}", String::from_utf8_lossy(&err));

    // Negative: detached/orphan sidecar in overlay (no matching upstream C file) fails closed.
    fs::write(
        overlay.join("src/nonexistent.c.contracts.hpp"),
        "#pragma once\nnamespace cpp_contract_sidecars {}\n",
    )
    .unwrap();
    out.clear();
    err.clear();
    let bad = run_with_io(
        [
            "contracts",
            "--root",
            upstream.to_str().unwrap(),
            "--contracts-dir",
            overlay.to_str().unwrap(),
            "lint",
            "--fail-on-pending",
        ],
        &mut out,
        &mut err,
    );
    assert_eq!(bad, ExitCode::ToolOrIntegrityError);
    assert!(
        String::from_utf8_lossy(&err).contains("orphan sidecar"),
        "stderr={}",
        String::from_utf8_lossy(&err)
    );
}

#[test]
fn end_to_end_readonly_gnu11_c_overlay_verify_validate_slice_and_all_five_negative_controls() {
    if !pinned_tools_available() {
        if std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_some() {
            panic!("pinned Clang 22.1.8 and AnTT dual-kernel tools required");
        }
        eprintln!("skipping live Clang+AnTT overlay verification test (pinned tools unavailable on host)");
        return;
    }

    // --- Positive Control: Unmodified read-only GNU11 C repo + out-of-tree overlay ---
    let tmp = TempDir::new().unwrap();
    let (upstream, overlay, cdb_path, git_rev) = setup_upstream_and_overlay(&tmp, RING_OPS_C_GOOD);
    let work_dir = tmp.path().join("verify-out");

    // Make the upstream C source file strictly read-only to prove zero upstream mutation.
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        let p = upstream.join("src/ring_ops.c");
        let mut perms = fs::metadata(&p).unwrap().permissions();
        perms.set_mode(0o444);
        fs::set_permissions(&p, perms).unwrap();
    }

    let mut out = Vec::new();
    let mut err = Vec::new();
    let code = run_with_io(
        [
            "contracts",
            "--root",
            upstream.to_str().unwrap(),
            "--contracts-dir",
            overlay.to_str().unwrap(),
            "cpp",
            "verify",
            "--compile-commands",
            cdb_path.to_str().unwrap(),
            "--output",
            work_dir.to_str().unwrap(),
            "--json",
        ],
        &mut out,
        &mut err,
    );
    assert_eq!(
        code,
        ExitCode::GateFailed,
        "missing expectation evidence must block release!\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&out),
        String::from_utf8_lossy(&err)
    );
    let report: serde_json::Value = serde_json::from_slice(&out).expect("valid report json");
    assert_eq!(report["whole_project_complete"], json!(false));
    assert_eq!(
        report["gate_report"]["source_verdict"],
        json!("conditional")
    );
    assert!(report["gate_report"]["blockers"]
        .as_array()
        .unwrap()
        .iter()
        .all(|b| b["code"] == "expectation-unsatisfied"));
    assert_eq!(report["source_revision"], json!(git_rev));
    assert_eq!(report["source_dirty"], json!(false));
    assert!(report["contracts_dir_sha256"].as_str().is_some());
    assert!(report["compile_commands_sha256"].as_str().is_some());
    assert!(report["source_file_sha256s"]["src/ring_ops.c"].as_str().is_some());
    assert!(report["sidecar_sha256s"]["src/ring_ops.c.contracts.hpp"].as_str().is_some());
    assert_eq!(report["progress"]["discharged_by_safety"], json!(false));
    assert_eq!(report["unlowered_clause_count"], json!(0));
    assert_eq!(report["structural_ast_audit_count"], json!(6));
    assert_eq!(report["semantic_vc_proved_count"], json!(0));

    // Independent replay against unmodified upstream + overlay must pass.
    out.clear();
    err.clear();
    let replay_code = run_with_io(
        [
            "contracts",
            "--contracts-dir",
            overlay.to_str().unwrap(),
            "replay",
            work_dir.join("clean-bundle").to_str().unwrap(),
            "--verify-against-source",
            upstream.to_str().unwrap(),
            "--strict",
        ],
        &mut out,
        &mut err,
    );
    assert_eq!(
        replay_code,
        ExitCode::Pass,
        "overlay replay failed: {}",
        String::from_utf8_lossy(&err)
    );

    // Mode B live kernel conformance check + unified `contracts kernel-abi validate-slice`.
    let contract_path = tmp.path().join("kernel-abi.toml");
    let live_receipt_path = tmp.path().join("live-receipt.json");
    let slice_receipt_path = tmp.path().join("slice-receipt.json");
    fs::write(&contract_path, KERNEL_ABI_CONTRACT_TOML).unwrap();

    #[cfg(target_os = "linux")]
    {
        out.clear();
        err.clear();
        let check_code = run_with_io(
            [
                "contracts",
                "--container",
                "never",
                "kernel-abi",
                "check",
                "--contract",
                contract_path.to_str().unwrap(),
                "--output",
                live_receipt_path.to_str().unwrap(),
            ],
            &mut out,
            &mut err,
        );
        assert_eq!(
            check_code,
            ExitCode::Pass,
            "live kernel-abi check failed: {}",
            String::from_utf8_lossy(&err)
        );

        out.clear();
        err.clear();
        let slice_code = run_with_io(
            [
                "contracts",
                "--root",
                upstream.to_str().unwrap(),
                "--contracts-dir",
                overlay.to_str().unwrap(),
                "kernel-abi",
                "validate-slice",
                "--contract",
                contract_path.to_str().unwrap(),
                "--static-report",
                work_dir
                    .join("cpp-full-verification-report.json")
                    .to_str()
                    .unwrap(),
                "--live-receipt",
                live_receipt_path.to_str().unwrap(),
                "--expected-revision",
                &git_rev,
                "--output",
                slice_receipt_path.to_str().unwrap(),
                "--format",
                "json",
            ],
            &mut out,
            &mut err,
        );
        assert_eq!(
            slice_code,
            ExitCode::GateFailed,
            "validate-slice failed:\nstdout={}\nstderr={}",
            String::from_utf8_lossy(&out),
            String::from_utf8_lossy(&err)
        );
        let slice_receipt: ThirdPartyKernelSliceReceipt =
            serde_json::from_str(&fs::read_to_string(&slice_receipt_path).unwrap()).unwrap();
        assert!(!slice_receipt.passed);
        assert!(String::from_utf8_lossy(&out).contains("slice/static-gate-incomplete"));
        assert!(verify_third_party_kernel_slice_fingerprint(&slice_receipt));
        assert_eq!(slice_receipt.dual_kernel_axioms_count, 0);
        assert_eq!(slice_receipt.dual_kernel_holes_count, 0);
        assert!(!slice_receipt.progress_discharged_by_safety);
        assert_eq!(slice_receipt.upstream_git_revision, git_rev);
        assert!(slice_receipt.verified_target_count >= 6);
        assert!(slice_receipt.unverified_tcb_boundaries >= 1);

        // Negative Control 5a: Tampered static verification report digest fails closed!
        let tampered_static_path = tmp.path().join("tampered-static.json");
        let mut tampered_static: serde_json::Value = serde_json::from_str(
            &fs::read_to_string(work_dir.join("cpp-full-verification-report.json")).unwrap(),
        )
        .unwrap();
        tampered_static["proved_pure_targets"] = json!(9999);
        fs::write(
            &tampered_static_path,
            serde_json::to_string_pretty(&tampered_static).unwrap(),
        )
        .unwrap();
        out.clear();
        err.clear();
        let bad_static = run_with_io(
            [
                "contracts",
                "--root",
                upstream.to_str().unwrap(),
                "--contracts-dir",
                overlay.to_str().unwrap(),
                "kernel-abi",
                "validate-slice",
                "--contract",
                contract_path.to_str().unwrap(),
                "--static-report",
                tampered_static_path.to_str().unwrap(),
                "--live-receipt",
                live_receipt_path.to_str().unwrap(),
                "--format",
                "json",
            ],
            &mut out,
            &mut err,
        );
        assert_eq!(bad_static, ExitCode::GateFailed);
        assert!(String::from_utf8_lossy(&out).contains("slice/static-report-fingerprint-mismatch"));

        // Negative Control 5b: Tampered upstream C source file on disk fails closed!
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            let p = upstream.join("src/ring_ops.c");
            let mut perms = fs::metadata(&p).unwrap().permissions();
            perms.set_mode(0o644);
            fs::set_permissions(&p, perms).unwrap();
            fs::write(&p, format!("{RING_OPS_C_GOOD}\n/* tampered */\n")).unwrap();
        }
        out.clear();
        err.clear();
        let bad_src = run_with_io(
            [
                "contracts",
                "--root",
                upstream.to_str().unwrap(),
                "--contracts-dir",
                overlay.to_str().unwrap(),
                "kernel-abi",
                "validate-slice",
                "--contract",
                contract_path.to_str().unwrap(),
                "--static-report",
                work_dir
                    .join("cpp-full-verification-report.json")
                    .to_str()
                    .unwrap(),
                "--live-receipt",
                live_receipt_path.to_str().unwrap(),
                "--format",
                "json",
            ],
            &mut out,
            &mut err,
        );
        assert_eq!(bad_src, ExitCode::GateFailed);
        assert!(String::from_utf8_lossy(&out).contains("slice/upstream-source-tampered"));

        // Negative Control 5c: Dirty upstream repository without --allow-dirty fails cpp verify closed!
        let dirty_work = tmp.path().join("dirty-out");
        out.clear();
        err.clear();
        let dirty_code = run_with_io(
            [
                "contracts",
                "--root",
                upstream.to_str().unwrap(),
                "--contracts-dir",
                overlay.to_str().unwrap(),
                "cpp",
                "verify",
                "--compile-commands",
                cdb_path.to_str().unwrap(),
                "--output",
                dirty_work.to_str().unwrap(),
            ],
            &mut out,
            &mut err,
        );
        assert_ne!(dirty_code, ExitCode::Pass);
        assert!(
            String::from_utf8_lossy(&err).contains("unexpected modifications"),
            "stderr={}",
            String::from_utf8_lossy(&err)
        );
    }

    // --- Negative Controls 1..4: Fail-Closed Mutant Kills ---
    let mutants: &[(&str, &str, &str, &str)] = &[
        (
            "mutant-1-broken-ring-mask-bounds",
            "_t & mask;",
            "_t + mask;",
            "missing bitwise mask bounds",
        ),
        (
            "mutant-2a-missing-ecanceled-value",
            "post_completion(r, req, -RING_ERR_CANCEL);",
            "post_completion(r, req, 0);",
            "missing emitted value `-125`",
        ),
        (
            "mutant-2b-silent-cqe-drop",
            "post_completion(r, req, 0);",
            "/* silent CQE drop */",
            "required callee `post_completion` never invoked",
        ),
        (
            "mutant-3a-double-cqe-post",
            "post_completion(r, req, 0);",
            "post_completion(r, req, 0);\n    post_completion(r, req, 0);",
            "violating `calls_at_most_once(post_completion)`",
        ),
        (
            "mutant-3b-premature-buffer-access-after-cqe",
            "post_completion(r, req, 0);",
            "post_completion(r, req, 0);\n    if (req->buf) { req->buf[0] = 0u; }",
            "forbidden post-call access to `buf` after `post_completion`",
        ),
        (
            "mutant-4a-missing-acquire-barrier",
            "__atomic_load_n(&r->head, __ATOMIC_ACQUIRE)",
            "__atomic_load_n(&r->head, __ATOMIC_RELAXED)",
            "missing acquire memory barrier on `head`",
        ),
        (
            "mutant-4b-missing-release-barrier",
            "__atomic_store_n(&r->tail, next, __ATOMIC_RELEASE)",
            "__atomic_store_n(&r->tail, next, __ATOMIC_RELAXED)",
            "missing release memory barrier on `tail`",
        ),
    ];

    for (label, needle, replacement, expected_err) in mutants {
        assert!(
            RING_OPS_C_GOOD.contains(needle),
            "mutant `{label}` needle missing"
        );
        let mutated_src = RING_OPS_C_GOOD.replacen(needle, replacement, 1);
        let mtmp = TempDir::new().unwrap();
        let (m_up, m_ov, m_cdb, _) = setup_upstream_and_overlay(&mtmp, &mutated_src);
        let m_work = mtmp.path().join("out");

        let mut mout = Vec::new();
        let mut merr = Vec::new();
        let mcode = run_with_io(
            [
                "contracts",
                "--root",
                m_up.to_str().unwrap(),
                "--contracts-dir",
                m_ov.to_str().unwrap(),
                "cpp",
                "verify",
                "--compile-commands",
                m_cdb.to_str().unwrap(),
                "--output",
                m_work.to_str().unwrap(),
            ],
            &mut mout,
            &mut merr,
        );
        let stderr_str = String::from_utf8_lossy(&merr);
        assert_ne!(
            mcode,
            ExitCode::Pass,
            "MUTANT SURVIVED ({label})! stdout={}",
            String::from_utf8_lossy(&mout)
        );
        assert!(
            stderr_str.contains(expected_err),
            "mutant `{label}` failed for unexpected reason!\nexpected substring: `{expected_err}`\nactual stderr: {stderr_str}"
        );
    }
}

#[test]
fn preparation_has_no_cache_inputs_or_release_mode() {
    use clap::Parser;
    use contracts_cpp::cli::{Args, Command};
    use contracts_cpp::verify::PreparationStage;

    #[derive(Parser)]
    struct TestCli {
        #[command(flatten)]
        args: Args,
    }

    let parse = |stage: &str, extra: &[&str]| {
        TestCli::try_parse_from(
            ["cpp", "prepare", stage, "--output", "out"]
                .into_iter()
                .chain(extra.iter().copied()),
        )
    };
    assert!(matches!(
        parse("scoped", &[]).unwrap().args.command,
        Command::Prepare {
            stage: PreparationStage::Scoped,
            ..
        }
    ));
    assert!(matches!(
        parse("projections", &["--projection-plan", "plan.json"])
            .unwrap()
            .args
            .command,
        Command::Prepare {
            stage: PreparationStage::Projections,
            ..
        }
    ));
    assert!(parse("verify", &[]).is_err());
    for flag in ["--reuse-projections-sha256", "--reuse-scoped-sha256"] {
        assert!(parse("scoped", &[flag, "pin"]).is_err());
        assert!(parse(
            "projections",
            &["--projection-plan", "plan.json", flag, "pin"]
        )
        .is_err());
    }
}

#[test]
fn scoped_preparation_is_pinned_and_cannot_grant_release() {
    if !pinned_tools_available() {
        assert!(std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_none());
        return;
    }
    let tmp = TempDir::new().unwrap();
    let (upstream, overlay, db, revision) = setup_upstream_and_overlay(&tmp, RING_OPS_C_GOOD);
    let work = tmp.path().join("prepared");
    let run = |args: &[&str], expected| {
        let mut out = Vec::new();
        let mut err = Vec::new();
        let cli = [
            "contracts",
            "--root",
            upstream.to_str().unwrap(),
            "--contracts-dir",
            overlay.to_str().unwrap(),
            "cpp",
        ]
        .into_iter()
        .chain(args.iter().copied())
        .chain([
            "--compile-commands",
            db.to_str().unwrap(),
            "--output",
            work.to_str().unwrap(),
            "--json",
        ]);
        let result = run_with_io(cli, &mut out, &mut err);
        assert_eq!(result, expected, "{}", String::from_utf8_lossy(&err));
        if expected == ExitCode::ToolOrIntegrityError {
            assert!(out.is_empty());
            assert!(!err.is_empty());
            return serde_json::Value::Null;
        }
        serde_json::from_slice(&out).unwrap()
    };
    run(&["prepare", "projections"], ExitCode::ToolOrIntegrityError);
    run(
        &["prepare", "scoped", "--projection-plan", "invalid"],
        ExitCode::ToolOrIntegrityError,
    );
    let receipt = run(&["prepare", "scoped"], ExitCode::Pass);
    assert_eq!(receipt["kind"], "cpp-preparation");
    assert_eq!(receipt["stage"], "scoped");
    assert_eq!(receipt["source_revision"], revision);
    assert!(receipt.get("gate_report").is_none());
    assert!(receipt.get("whole_project_complete").is_none());
    assert!(!work.join("cpp-full-verification-report.json").exists());
    assert!(!work.join("clean-bundle").exists());
    let pin = receipt["snapshot_sha256"].as_str().unwrap();
    assert_eq!(
        pin,
        contracts_schema::sha256_file(&work.join("scoped-evidence.json")).unwrap()
    );
    run(
        &["verify", "--reuse-scoped-sha256", &"0".repeat(64)],
        ExitCode::ToolOrIntegrityError,
    );
    let report = run(
        &["verify", "--reuse-scoped-sha256", pin],
        ExitCode::GateFailed,
    );
    assert_eq!(report["scoped_snapshot_sha256"], pin);
    assert_eq!(report["whole_project_complete"], false);
    assert_eq!(report["equivalence"]["equivalent"], true);
    assert!(report["restored_scoped_targets"].as_u64().unwrap() > 0);
    fs::remove_file(work.join("scoped-evidence.json")).unwrap();
    run(
        &["verify", "--reuse-scoped-sha256", pin],
        ExitCode::ToolOrIntegrityError,
    );
}
