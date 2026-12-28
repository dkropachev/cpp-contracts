"""Comprehensive positive & fail-closed adversarial tests for #205.

Covers BOTH Rust (driver stream atomics, pinned Future::poll, Waker, drop flags,
real C-unwind landingpad Drop, executor fairness #211/#216) AND C++/Seastar
(std::atomic, systemwide_memory_barrier, Clang C++23 coroutine ramp/.resume/
.destroy with real exception unwind, genuine HALO stack elision vs heap frames,
RAII GateHolder/DeferGuard destructors, cooperative shard-reactor fairness
#212/#216), with real compiled-source mutation controls replayed through BOTH
AnTT kernels (`antt-core --kernel both`) and ZERO skips.
"""

from __future__ import annotations

import copy
from dataclasses import replace
from pathlib import Path
import re
import tempfile
import unittest

from cpp_contracts.executable.concurrency_lowering import (
    CPP_SEASTAR_CONCURRENCY_FIXTURE,
    DEFAULT_TOOLCHAIN_IMAGE,
    RUST_CONCURRENCY_FIXTURE,
    ConcurrencyProofError,
    PinHaloSpec,
    attach_concurrency_replay,
    build_concurrency_analysis,
    check_coroutine_lowering,
    check_halo_elision,
    check_publication_protocol,
    compute_analysis_fingerprint,
    compute_concurrency_evidence_fingerprint,
    compute_container_mounts,
    compute_receipt_fingerprint,
    cpp_seastar_coroutine_spec,
    cpp_seastar_protocol_spec,
    detect_toolchain_mode,
    extract_builtin_fixture,
    extract_concurrency_artifacts,
    extract_llvm_memory_events,
    generate_concurrency_obligations,
    order_ge,
    rust_stream_future_spec,
    rust_stream_protocol_spec,
    tso_fence_ok,
    tso_load_ok,
    tso_rmw_ok,
    tso_store_ok,
    tso_store_with_fence_ok,
    validate_concurrency_lowering_evidence,
    verify_concurrency_obligations,
)

TOOLCHAIN_AVAILABLE, CONTAINER_IMAGE = detect_toolchain_mode(DEFAULT_TOOLCHAIN_IMAGE)


class TestMemoryOrderLatticeTsoAndMounts(unittest.TestCase):
    """Exact partial-order lattice, x86-64 TSO rules, and safe podman mount planning."""

    def test_memory_ordering_partial_order(self) -> None:
        for order in ("nonatomic", "relaxed", "acquire", "release", "acq_rel", "seq_cst"):
            self.assertTrue(order_ge(order, order))
            self.assertTrue(order_ge("seq_cst", order))
            self.assertTrue(order_ge(order, "nonatomic"))
        self.assertFalse(order_ge("acquire", "release"))
        self.assertFalse(order_ge("release", "acquire"))
        self.assertTrue(order_ge("acq_rel", "acquire"))
        self.assertTrue(order_ge("acq_rel", "release"))
        self.assertFalse(order_ge("relaxed", "release"))
        self.assertFalse(order_ge("relaxed", "acquire"))
        self.assertFalse(order_ge("acq_rel", "seq_cst"))

    def test_x86_tso_lowering_rules(self) -> None:
        self.assertTrue(tso_load_ok("acquire", "x86_mov_load"))
        self.assertTrue(tso_load_ok("seq_cst", "x86_mov_load"))
        self.assertFalse(tso_load_ok("release", "x86_mov_load"))
        self.assertFalse(tso_load_ok("acquire", "x86_none"))

        self.assertTrue(tso_store_ok("release", "x86_mov_store"))
        self.assertFalse(tso_store_ok("seq_cst", "x86_mov_store"))
        self.assertTrue(tso_store_ok("seq_cst", "x86_xchg"))
        self.assertTrue(tso_store_ok("seq_cst", "x86_lock_rmw"))
        self.assertTrue(tso_store_with_fence_ok("seq_cst", "x86_mov_store", "x86_mfence"))
        self.assertTrue(tso_store_with_fence_ok("seq_cst", "x86_mov_store", "x86_lock_or_fence"))
        self.assertTrue(tso_store_with_fence_ok("seq_cst", "x86_mov_store", "x86_sys_barrier"))
        self.assertFalse(tso_store_with_fence_ok("seq_cst", "x86_mov_store", "x86_none"))
        self.assertFalse(tso_store_with_fence_ok("seq_cst", "x86_mov_store", "x86_sfence"))

        self.assertTrue(tso_rmw_ok("acq_rel", "x86_lock_rmw"))
        self.assertTrue(tso_rmw_ok("seq_cst", "x86_xchg"))
        self.assertFalse(tso_rmw_ok("acq_rel", "x86_mov_store"))

        self.assertTrue(tso_fence_ok("seq_cst", "x86_mfence"))
        self.assertTrue(tso_fence_ok("seq_cst", "x86_lock_or_fence"))
        self.assertTrue(tso_fence_ok("seq_cst", "x86_sys_barrier"))
        self.assertFalse(tso_fence_ok("seq_cst", "x86_compiler_barrier"))
        self.assertFalse(tso_fence_ok("seq_cst", "x86_sfence"))
        self.assertFalse(tso_fence_ok("seq_cst", "x86_lfence"))
        self.assertFalse(tso_fence_ok("seq_cst", "x86_none"))

    def test_container_mounts_never_mount_root(self) -> None:
        # Disjoint top-level prefixes must mount src :ro and out :rw separately (NEVER `/`!)
        mounts = compute_container_mounts(Path("/tmp/src_dir"), Path("/var/tmp/out_dir"))
        self.assertEqual(len(mounts), 2)
        self.assertNotIn(Path("/"), [m[0] for m in mounts])
        self.assertEqual(mounts[0][1], "ro")
        self.assertEqual(mounts[1][1], "rw")

        same = compute_container_mounts(Path("/tmp/same_dir"), Path("/tmp/same_dir"))
        self.assertEqual(same, ((Path("/tmp/same_dir").resolve(), "rw"),))

    def test_anchored_llvm_atomic_parser_immune_to_ssa_names(self) -> None:
        ir = """\
define void @tricky_fn(ptr %release, ptr %acquire) {
start:
  store atomic i8 1, ptr %release syncscope("singlethread") monotonic, align 1
  %v = load atomic i8, ptr %acquire syncscope("workgroup") monotonic, align 1
  %c = cmpxchg ptr %release, i8 1, i8 3 syncscope("agent") acq_rel monotonic, align 1
  ret void
}
"""
        events, violations, unsupported = extract_llvm_memory_events(ir, "tricky_fn")
        self.assertEqual(unsupported, [])
        self.assertEqual(len(events), 3)
        self.assertEqual(events[0].ordering, "relaxed")
        self.assertEqual(events[0].syncscope, "singlethread")
        self.assertEqual(events[1].ordering, "relaxed")
        self.assertEqual(events[1].syncscope, "workgroup")
        self.assertEqual(events[2].ordering, "acq_rel")
        self.assertEqual(events[2].failure_ordering, "relaxed")
        self.assertEqual(events[2].syncscope, "agent")
        self.assertEqual(len(violations), 3)


class TestConcurrencyLoweringEndToEnd(unittest.TestCase):
    """Real rustc + clang++ -std=c++23 + objdump + dual-kernel AnTT verification."""

    @classmethod
    def setUpClass(cls) -> None:
        if not TOOLCHAIN_AVAILABLE:
            raise RuntimeError(
                "Required real toolchain (rustc, clang++, objdump, antt, antt-core or podman image "
                f"{DEFAULT_TOOLCHAIN_IMAGE}) is unavailable; tests must not skip."
            )
        cls._tmp = tempfile.TemporaryDirectory(prefix="cpp_contracts_205_")
        cls.work = Path(cls._tmp.name)
        cls.rust_art = extract_builtin_fixture(
            cls.work / "rust_o2", language="rust", opt_level=2, container_image=CONTAINER_IMAGE
        )
        cls.rust_art_o3 = extract_builtin_fixture(
            cls.work / "rust_o3", language="rust", opt_level=3, container_image=CONTAINER_IMAGE
        )
        cls.rust_art_o0 = extract_builtin_fixture(
            cls.work / "rust_o0", language="rust", opt_level=0, container_image=CONTAINER_IMAGE
        )
        cls.cpp_art = extract_builtin_fixture(
            cls.work / "cpp_o2", language="cpp", opt_level=2, container_image=CONTAINER_IMAGE
        )
        cls.cpp_art_o3 = extract_builtin_fixture(
            cls.work / "cpp_o3", language="cpp", opt_level=3, container_image=CONTAINER_IMAGE
        )

        # Positive Rust O2 analysis + dual-kernel AnTT replay
        cls.rust_mem = check_publication_protocol(
            rust_stream_protocol_spec(), cls.rust_art.llvm_ir_text, cls.rust_art.disassembly_text
        )
        cls.rust_coro = check_coroutine_lowering(
            rust_stream_future_spec(), cls.rust_art.llvm_ir_text, cls.rust_art.disassembly_text
        )
        cls.rust_analysis = build_concurrency_analysis(
            cls.rust_art, cls.rust_mem, cls.rust_coro, source_correspondence="unproved"
        )
        cls.rust_proj = generate_concurrency_obligations(
            cls.rust_analysis, cls.work / "proof_rust_o2", package="rust_stream_proof"
        )
        cls.rust_receipt = verify_concurrency_obligations(
            cls.rust_proj, container_image=CONTAINER_IMAGE
        )
        cls.rust_evidence = attach_concurrency_replay(cls.rust_analysis, cls.rust_receipt)

        # Positive C++/Seastar O2 analysis + dual-kernel AnTT replay
        # Note: `halo_elided=False` is truthful for heap-allocated `seastar_coro_stream_op`,
        # while `check_halo_driver=True` verifies genuine HALO on `seastar_coro_halo_driver`!
        cls.cpp_mem = check_publication_protocol(
            cpp_seastar_protocol_spec(), cls.cpp_art.llvm_ir_text, cls.cpp_art.disassembly_text
        )
        cls.cpp_coro = check_coroutine_lowering(
            cpp_seastar_coroutine_spec(halo_elided=False, check_halo_driver=True),
            cls.cpp_art.llvm_ir_text,
            cls.cpp_art.disassembly_text,
        )
        cls.cpp_analysis = build_concurrency_analysis(
            cls.cpp_art, cls.cpp_mem, cls.cpp_coro, source_correspondence="proved"
        )
        cls.cpp_proj = generate_concurrency_obligations(
            cls.cpp_analysis, cls.work / "proof_cpp_o2", package="cpp_seastar_proof"
        )
        cls.cpp_receipt = verify_concurrency_obligations(
            cls.cpp_proj, container_image=CONTAINER_IMAGE
        )
        cls.cpp_evidence = attach_concurrency_replay(cls.cpp_analysis, cls.cpp_receipt)

    @classmethod
    def tearDownClass(cls) -> None:
        cls._tmp.cleanup()

    def _compile_mutated(self, name: str, language: str, source_text: str):
        sub = self.work / f"mut_{name}"
        sub.mkdir(parents=True, exist_ok=True)
        ext = "rs" if language == "rust" else "cpp"
        src = sub / f"{name}.{ext}"
        src.write_text(source_text, encoding="utf-8")
        return extract_concurrency_artifacts(
            src, sub, language=language, artifact_id=name, opt_level=2, container_image=CONTAINER_IMAGE
        )

    def _assert_dual_kernel_rejected(self, analysis, name: str) -> None:
        """Feed violated analysis into REAL AnTT dual-kernel probe and assert rejection."""
        proj = generate_concurrency_obligations(
            analysis,
            self.work / f"neg_probe_{name}",
            package=f"neg_{name}",
            allow_violated_probe=True,
        )
        receipt = verify_concurrency_obligations(proj, container_image=CONTAINER_IMAGE)
        self.assertEqual(
            receipt.status,
            "unproved",
            f"expected real AnTT to reject mutated obligation {name!r}, got {receipt.status}\n"
            f"elab:\n{receipt.elaboration_log}\nkern:\n{receipt.kernel_log}",
        )
        self.assertNotEqual(receipt.elaboration_exit_code, 0)

    # ------------------------------------------------------------------
    # Positive Real-Toolchain Tests (Rust + C++/Seastar)
    # ------------------------------------------------------------------

    def test_rust_o2_positive_dual_kernel_replay(self) -> None:
        self.assertEqual(self.rust_mem.status, "proved", self.rust_mem.violations)
        self.assertIsNone(self.rust_mem.dekker_counterexample)
        self.assertEqual(self.rust_coro.safety_status, "proved", self.rust_coro.violations)
        self.assertEqual(self.rust_coro.progress["status"], "conditional")
        self.assertIs(self.rust_coro.progress["discharged_by_safety"], False)
        self.assertTrue(self.rust_coro.extracted_facts.ir_cfgs_acyclic)
        self.assertTrue(self.rust_coro.extracted_facts.x86_cfgs_acyclic)
        self.assertTrue(self.rust_coro.extracted_facts.internal_edges_acyclic)
        self.assertEqual(len(self.rust_coro.extracted_facts.exit_paths), 5)

        r = self.rust_receipt
        self.assertEqual(r.status, "proved", f"{r.reason}\n{r.elaboration_log}\n{r.kernel_log}")
        self.assertEqual(r.kernel_mode, "both")
        self.assertTrue(r.axioms_none)
        self.assertTrue(r.holes_zero)
        self.assertEqual(r.elaboration_exit_code, 0)
        self.assertEqual(r.kernel_exit_code, 0)
        self.assertIn("kernel: new", r.kernel_log)
        self.assertIn("kernel: proved", r.kernel_log)
        self.assertIn("axioms: none", r.kernel_log)
        self.assertIn("0 with holes", r.elaboration_log)
        self.assertTrue(r.kernel_log.rstrip().endswith("passed"))
        self.assertEqual(len(r.theorems_verified), 10)

        ok, msg = validate_concurrency_lowering_evidence(self.rust_evidence)
        self.assertTrue(ok, msg)
        self.assertEqual(self.rust_evidence["overall_outcome"], "conditional")

    def test_cpp_seastar_o2_positive_dual_kernel_replay(self) -> None:
        self.assertEqual(self.cpp_mem.status, "proved", self.cpp_mem.violations)
        self.assertTrue(self.cpp_mem.extracted_facts.sys_barrier_observed)
        self.assertTrue(self.cpp_mem.extracted_facts.sys_barrier_ordered)
        self.assertIsNone(self.cpp_mem.dekker_counterexample)

        self.assertEqual(self.cpp_coro.safety_status, "proved", self.cpp_coro.violations)
        self.assertEqual(self.cpp_coro.progress["status"], "conditional")
        self.assertIs(self.cpp_coro.progress["discharged_by_safety"], False)
        self.assertTrue(self.cpp_coro.extracted_facts.ir_cfgs_acyclic)
        self.assertTrue(self.cpp_coro.extracted_facts.x86_cfgs_acyclic)

        # Verify genuine HALO stack elision on companion `seastar_coro_halo_driver`
        halo_ok, halo_msg = check_halo_elision(
            self.cpp_art.llvm_ir_text, self.cpp_art.disassembly_text, "seastar_coro_halo_driver"
        )
        self.assertTrue(halo_ok, halo_msg)

        # Verify real Clang-lowered C++23 coroutine ramp + .resume + .destroy extracted
        resume_sum = next(
            s for s in self.cpp_coro.extracted_facts.ir_summaries if s.function_name == "seastar_coro_stream_op.resume"
        )
        self.assertTrue(resume_sum.found_in_ir and resume_sum.found_in_x86)
        self.assertTrue(resume_sum.has_final_null_resume)
        self.assertTrue(resume_sum.has_wake_call_ir and resume_sum.has_wake_call_x86)

        # Verify cancel_before_suspend accurately extracted outer_gate=1, body_gate=0, defer_guard=0
        cbs = next(ep for ep in self.cpp_coro.extracted_facts.exit_paths if ep.exit_kind == "cancel_before_suspend")
        cbs_map = {res.resource_name: (res.acquired, res.ir_drops) for res in cbs.resources}
        self.assertEqual(cbs_map, {"outer_gate": (True, 1), "body_gate": (False, 0), "defer_guard": (False, 0)})

        r = self.cpp_receipt
        self.assertEqual(r.status, "proved", f"{r.reason}\n{r.elaboration_log}\n{r.kernel_log}")
        self.assertEqual(r.kernel_mode, "both")
        self.assertTrue(r.axioms_none)
        self.assertTrue(r.holes_zero)
        self.assertIn("kernel: new", r.kernel_log)
        self.assertIn("kernel: proved", r.kernel_log)
        self.assertIn("axioms: none", r.kernel_log)
        self.assertIn("0 with holes", r.elaboration_log)
        self.assertEqual(len(r.theorems_verified), 10)

        ok, msg = validate_concurrency_lowering_evidence(self.cpp_evidence)
        self.assertTrue(ok, msg)
        self.assertEqual(self.cpp_evidence["overall_outcome"], "conditional")

    def test_rust_o3_and_cpp_o3_positive_checks(self) -> None:
        rust_o3_mem = check_publication_protocol(
            rust_stream_protocol_spec(),
            self.rust_art_o3.llvm_ir_text,
            self.rust_art_o3.disassembly_text,
        )
        rust_o3_coro = check_coroutine_lowering(
            rust_stream_future_spec(),
            self.rust_art_o3.llvm_ir_text,
            self.rust_art_o3.disassembly_text,
        )
        self.assertEqual(rust_o3_mem.status, "proved", rust_o3_mem.violations)
        self.assertEqual(rust_o3_coro.safety_status, "proved", rust_o3_coro.violations)

        cpp_o3_mem = check_publication_protocol(
            cpp_seastar_protocol_spec(),
            self.cpp_art_o3.llvm_ir_text,
            self.cpp_art_o3.disassembly_text,
        )
        cpp_o3_coro = check_coroutine_lowering(
            cpp_seastar_coroutine_spec(halo_elided=False, check_halo_driver=True),
            self.cpp_art_o3.llvm_ir_text,
            self.cpp_art_o3.disassembly_text,
        )
        self.assertEqual(cpp_o3_mem.status, "proved", cpp_o3_mem.violations)
        self.assertEqual(cpp_o3_coro.safety_status, "proved", cpp_o3_coro.violations)

    def test_rust_o0_uninlined_callees_fail_closed(self) -> None:
        # At rustc -C opt-level=0, AtomicU8::store/load/cmpxchg, pointer null/align
        # checks, and stdlib drop_in_place wrappers are NOT inlined; the verifier MUST
        # fail closed rather than silently turning un-inlined callees into axioms!
        mem = check_publication_protocol(
            rust_stream_protocol_spec(),
            self.rust_art_o0.llvm_ir_text,
            self.rust_art_o0.disassembly_text,
        )
        self.assertEqual(mem.status, "violated")
        coro = check_coroutine_lowering(
            rust_stream_future_spec(),
            self.rust_art_o0.llvm_ir_text,
            self.rust_art_o0.disassembly_text,
        )
        self.assertEqual(coro.safety_status, "violated")
        self.assertIs(coro.progress["discharged_by_safety"], False)

    def test_negative_x86_only_mutations_rejected_by_checker_and_antt(self) -> None:
        # 1. Delete `incq 0x8(%rcx)` in x86-64 `<rust_stream_future_poll>` (IR untouched!)
        mut_rust_drop = self.rust_art.disassembly_text.replace("incq\t0x8(%rcx)", "nop", 1)
        self.assertNotEqual(mut_rust_drop, self.rust_art.disassembly_text)
        c1 = check_coroutine_lowering(rust_stream_future_spec(), self.rust_art.llvm_ir_text, mut_rust_drop)
        self.assertEqual(c1.safety_status, "violated")
        self.assertTrue(any("extracted x86-64 drop count=0" in v for v in c1.violations))
        self._assert_dual_kernel_rejected(
            build_concurrency_analysis(self.rust_art, self.rust_mem, c1), "x86_rust_omit_drop"
        )

        # 2. Shift drop-flag clear offset `movb $0x0, 0x1(%rdi)` -> `movb $0x0, 0x2(%rdi)` in `<rust_stream_future_drop>`
        mut_rust_flag = self.rust_art.disassembly_text.replace("movb\t$0x0, 0x1(%rdi)", "movb\t$0x0, 0x2(%rdi)", 1)
        self.assertNotEqual(mut_rust_flag, self.rust_art.disassembly_text)
        c2 = check_coroutine_lowering(rust_stream_future_spec(), self.rust_art.llvm_ir_text, mut_rust_flag)
        self.assertEqual(c2.safety_status, "violated")
        self.assertTrue(any("double/multi drop" in v for v in c2.violations))
        self._assert_dual_kernel_rejected(
            build_concurrency_analysis(self.rust_art, self.rust_mem, c2), "x86_rust_bad_flag_off"
        )

        # 3. Weaken terminal-state check `cmpl $0x2, %eax` -> `cmpl $0x4, %eax` in `<rust_stream_future_poll>`
        mut_rust_term = self.rust_art.disassembly_text.replace("cmpl\t$0x2, %eax", "cmpl\t$0x4, %eax", 1)
        self.assertNotEqual(mut_rust_term, self.rust_art.disassembly_text)
        c3 = check_coroutine_lowering(rust_stream_future_spec(), self.rust_art.llvm_ir_text, mut_rust_term)
        self.assertEqual(c3.safety_status, "violated")
        self.assertTrue(any("terminal state" in v for v in c3.violations))
        self._assert_dual_kernel_rejected(
            build_concurrency_analysis(self.rust_art, self.rust_mem, c3), "x86_rust_term_cmpl"
        )

        # 4. Delete `incq (%rax)` in C++23 `<seastar_coro_stream_op.resume>` AND `.destroy`
        mut_cpp_drop = self.cpp_art.disassembly_text.replace("incq\t(%rax)", "nop")
        self.assertNotEqual(mut_cpp_drop, self.cpp_art.disassembly_text)
        c4 = check_coroutine_lowering(cpp_seastar_coroutine_spec(), self.cpp_art.llvm_ir_text, mut_cpp_drop)
        self.assertEqual(c4.safety_status, "violated")
        self.assertTrue(any("extracted x86-64 drop count=0" in v for v in c4.violations))
        self._assert_dual_kernel_rejected(
            build_concurrency_analysis(self.cpp_art, self.cpp_mem, c4), "x86_cpp_omit_drop"
        )

        # 5. Delete final-suspend resume-pointer nulling `movq $0x0, (%rbx)` in `<seastar_coro_stream_op.resume>`
        mut_cpp_null = self.cpp_art.disassembly_text.replace("movq\t$0x0, (%rbx)", "nop", 1)
        self.assertNotEqual(mut_cpp_null, self.cpp_art.disassembly_text)
        c5 = check_coroutine_lowering(cpp_seastar_coroutine_spec(), self.cpp_art.llvm_ir_text, mut_cpp_null)
        self.assertEqual(c5.safety_status, "violated")
        self.assertTrue(any("did not null resume pointer" in v for v in c5.violations))
        self._assert_dual_kernel_rejected(
            build_concurrency_analysis(self.cpp_art, self.cpp_mem, c5), "x86_cpp_no_final_null"
        )

    def test_negative_halo_taint_escape_and_external_call_rejected(self) -> None:
        # 1. GEP-derived stack pointer returned + passed to external call -> MUST fail closed!
        ir_escape = """\
define ptr @bad_halo_escape() {
start:
  %frame = alloca [16 x i8], align 8
  %p = getelementptr inbounds i8, ptr %frame, i64 8
  call void @external_escape(ptr %frame)
  ret ptr %p
}
"""
        asm_escape = "0000000000000000 <bad_halo_escape>:\n       0:\tretq\n"
        ok1, reason1 = check_halo_elision(ir_escape, asm_escape, "bad_halo_escape")
        self.assertFalse(ok1)
        self.assertIn("escapes", reason1)

        # 2. Unmodeled external call even without alloca -> MUST fail closed!
        ir_ext = """\
define i64 @bad_halo_ext(i64 %x) {
start:
  call void @opaque_external_fn(i64 %x)
  ret i64 %x
}
"""
        asm_ext = "0000000000000000 <bad_halo_ext>:\n       0:\tretq\n"
        ok2, reason2 = check_halo_elision(ir_ext, asm_ext, "bad_halo_ext")
        self.assertFalse(ok2)
        self.assertIn("unmodeled external call", reason2)

        # 3. `ptrtoint` + `add` stack-address laundering -> MUST fail closed!
        ir_p2i_add = """\
define i64 @bad_halo_ptrtoint_add() {
start:
  %f = alloca [16 x i8], align 8
  %i = ptrtoint ptr %f to i64
  %j = add i64 %i, 8
  ret i64 %j
}
"""
        asm_p2i = "0000000000000000 <bad_halo_ptrtoint_add>:\n       0:\tretq\n"
        ok3, reason3 = check_halo_elision(ir_p2i_add, asm_p2i, "bad_halo_ptrtoint_add")
        self.assertFalse(ok3)
        self.assertIn("escapes", reason3)

        # 4. Aggregate `store { ptr, i64 } %s, ptr @g_leaked` escape -> MUST fail closed!
        ir_agg = """\
@g_leaked = global { ptr, i64 } zeroinitializer
define void @bad_halo_agg_global() {
start:
  %f = alloca [16 x i8], align 8
  %s0 = insertvalue { ptr, i64 } zeroinitializer, ptr %f, 0
  %s1 = insertvalue { ptr, i64 } %s0, i64 16, 1
  store { ptr, i64 } %s1, ptr @g_leaked, align 8
  ret void
}
"""
        asm_agg = "0000000000000000 <bad_halo_agg_global>:\n       0:\tretq\n"
        ok4, reason4 = check_halo_elision(ir_agg, asm_agg, "bad_halo_agg_global")
        self.assertFalse(ok4)
        self.assertIn("escapes", reason4)

        # 5. Real compiled C++23 `store ptr %alloca, ptr @g_leaked` global escape!
        cpp_global_escape = """\
#include <cstdint>
extern "C" {
    void* g_leaked_frame = nullptr;
    uint64_t bad_halo_global_escape(uint64_t v) noexcept {
        uint64_t local_frame = v + 7;
        g_leaked_frame = &local_frame;
        return local_frame;
    }
}
"""
        art_esc = self._compile_mutated("cpp_halo_global_escape", "cpp", cpp_global_escape)
        ok5, reason5 = check_halo_elision(
            art_esc.llvm_ir_text, art_esc.disassembly_text, "bad_halo_global_escape"
        )
        self.assertFalse(ok5)
        self.assertIn("escapes", reason5)

    def test_x86_alu_flags_tail_call_and_unwind_propagation(self) -> None:
        from cpp_contracts.executable.concurrency_lowering.coroutine_lowering import (
            _SimMem,
            _parse_llvm_functions,
            _run_llvm_fn,
            _run_x86_fn,
        )

        # 1. Exact unsigned CF on `addb` wrap (0xFF + 1 -> CF=1 -> `jb` taken -> returns 1)
        #    and signed OF on `incb` (0x7F + 1 -> OF=1, CF preserved!)
        asm_alu = """\
0000000000000000 <alu_probe>:
       0:\tmovb\t$0xff, %al
       2:\taddb\t$0x1, %al
       4:\tjb\t0xa <alu_probe+0xa>
       6:\txorl\t%eax, %eax
       8:\tretq
       a:\tmovb\t$0x7f, %cl
       c:\tincb\t%cl
       e:\tjge\t0x14 <alu_probe+0x14>
      10:\txorl\t%eax, %eax
      12:\tretq
      14:\tmovl\t$0x1, %eax
      19:\tretq
"""
        tr_alu = _run_x86_fn(asm_alu, "alu_probe", [], _SimMem(), wake_symbol="__none__")
        self.assertEqual(tr_alu.outcome, "return")
        self.assertEqual(tr_alu.ret_val[1], 1)

        # 2. Tail-call `jmp` to external alloc MUST return immediately (never fall through to `movl $0xbad, %eax`!)
        asm_tail = """\
0000000000000000 <tail_probe>:
       0:\tmovl\t$0x20, %edi
       5:\tjmp\t0xa <tail_probe+0xa>
\t\t0000000000000006:  R_X86_64_PLT32\t_Znwm-0x4
       a:\tmovl\t$0xbad, %eax
       f:\tretq
"""
        tr_tail = _run_x86_fn(asm_tail, "tail_probe", [], _SimMem(), wake_symbol="__none__")
        self.assertEqual(tr_tail.outcome, "return")
        self.assertEqual(tr_tail.ret_val[0], "ptr")

        # 3. Callee `unwind` propagation in both `_run_llvm_fn` and `_run_x86_fn`!
        ir_unw = """\
define void @inner_unw() {
start:
  invoke void @may_throw() to label %ok unwind label %lp
ok:
  ret void
lp:
  %e = landingpad { ptr, i32 } cleanup
  resume { ptr, i32 } %e
}
define i64 @outer_unw() {
start:
  call void @inner_unw()
  ret i64 99
}
"""
        funcs = _parse_llvm_functions(ir_unw)
        tr_ir = _run_llvm_fn(funcs, "outer_unw", [], _SimMem(), unwind_hook="may_throw", force_unwind=True)
        self.assertEqual(tr_ir.outcome, "unwind")
        self.assertTrue(tr_ir.unwound)

        asm_unw = """\
0000000000000000 <inner_unw>:
       0:\tcallq\t0x5 <inner_unw+0x5>
\t\t0000000000000001:  R_X86_64_PLT32\tmay_throw-0x4
       5:\tretq
       6:\tcallq\t0xb <inner_unw+0xb>
\t\t0000000000000007:  R_X86_64_PLT32\t_Unwind_Resume-0x4

0000000000000010 <outer_unw>:
      10:\tcallq\t0x0 <inner_unw>
      15:\tmovl\t$0x63, %eax
      1a:\tretq
"""
        tr_x86 = _run_x86_fn(
            asm_unw, "outer_unw", [], _SimMem(), wake_symbol="__none__", unwind_hook="may_throw", force_unwind=True
        )
        self.assertEqual(tr_x86.outcome, "unwind")
        self.assertTrue(tr_x86.unwound)

    def test_compiled_rust_saved_loan_corruption_rejected(self) -> None:
        bad_src = RUST_CONCURRENCY_FIXTURE.replace(
            "(*fut).state = 2; // Suspended",
            "(*fut).loaned_slot = std::ptr::null();\n            (*fut).state = 2; // MUTATION: clobbered saved loan!",
            1,
        )
        self.assertNotEqual(bad_src, RUST_CONCURRENCY_FIXTURE)
        art = self._compile_mutated("rust_clobber_loan", "rust", bad_src)
        coro = check_coroutine_lowering(rust_stream_future_spec(), art.llvm_ir_text, art.disassembly_text)
        self.assertEqual(coro.safety_status, "violated")
        self.assertFalse(coro.extracted_facts.pin_halo.saved_loans_live_across_suspend)
        self.assertTrue(any("saved loan" in v for v in coro.violations))
        self._assert_dual_kernel_rejected(
            build_concurrency_analysis(art, self.rust_mem, coro), "compiled_rust_clobber_loan"
        )

    def test_negative_early_peer_load_before_seqcst_store_rejected(self) -> None:
        # Insert an early peer load `movq (%rsi), %rax` BEFORE `xchgb` and `lock orl`!
        sc_pat = re.compile(
            r"(<rust_stream_seqcst_publish>:\n)(.*?)(\n\s*[0-9a-f]+:\s+retq)",
            re.DOTALL,
        )
        m = sc_pat.search(self.rust_art.disassembly_text)
        self.assertIsNotNone(m)
        bad_seqcst = (
            "       0:      \tmovq\t(%rsi), %rax\n"
            "       3:      \tmovq\t%rdx, (%rdi)\n"
            "       6:      \tmovb\t$0x1, %al\n"
            "       8:      \txchgb\t%al, 0x8(%rdi)\n"
            "       b:      \tlock\n"
            "       c:      \torl\t$0x0, -0x40(%rsp)\n"
            "      11:      \tmovq\t(%rsi), %rax"
        )
        mutated_asm = (
            self.rust_art.disassembly_text[: m.start(2)]
            + bad_seqcst
            + self.rust_art.disassembly_text[m.end(2) :]
        )
        mem = check_publication_protocol(
            rust_stream_protocol_spec(), self.rust_art.llvm_ir_text, mutated_asm
        )
        self.assertEqual(mem.status, "violated")
        self.assertIsNotNone(mem.dekker_counterexample)
        self._assert_dual_kernel_rejected(
            build_concurrency_analysis(self.rust_art, mem, self.rust_coro), "early_peer_load"
        )

    def test_negative_ir_evaluator_fails_closed_on_unknown_op_and_unbound_ssa(self) -> None:
        # 1. Unrecognized instruction opcode (`sdiv`) inside `rust_stream_future_drop`
        bad_op_ir = self.rust_art.llvm_ir_text.replace(
            "define void @rust_stream_future_drop",
            "define void @rust_stream_future_drop_orig",
            1,
        ) + "\ndefine void @rust_stream_future_drop(ptr %fut) {\nstart:\n  %x = sdiv i64 42, 2\n  store i8 4, ptr %fut, align 1\n  ret void\n}\n"
        c_op = check_coroutine_lowering(
            rust_stream_future_spec(), bad_op_ir, self.rust_art.disassembly_text
        )
        self.assertEqual(c_op.safety_status, "violated")
        self.assertTrue(any("unsupported LLVM IR instruction" in v for v in c_op.violations))
        self._assert_dual_kernel_rejected(
            build_concurrency_analysis(self.rust_art, self.rust_mem, c_op), "ir_unknown_op"
        )

        # 2. Unbound SSA register (`%ghost`) inside `rust_stream_future_drop`
        bad_ssa_ir = self.rust_art.llvm_ir_text.replace(
            "define void @rust_stream_future_drop",
            "define void @rust_stream_future_drop_orig",
            1,
        ) + "\ndefine void @rust_stream_future_drop(ptr %fut) {\nstart:\n  %x = add i8 %ghost, 1\n  store i8 %x, ptr %fut, align 1\n  ret void\n}\n"
        c_ssa = check_coroutine_lowering(
            rust_stream_future_spec(), bad_ssa_ir, self.rust_art.disassembly_text
        )
        self.assertEqual(c_ssa.safety_status, "violated")
        self.assertTrue(any("unbound SSA register" in v for v in c_ssa.violations))
        self._assert_dual_kernel_rejected(
            build_concurrency_analysis(self.rust_art, self.rust_mem, c_ssa), "ir_unbound_ssa"
        )

    def test_negative_swapped_dummy_ir_rejected(self) -> None:
        # Dummy IR with switch + wake call + store but no real state transitions or drops
        # MUST be rejected by real IR evaluation AND real dual-kernel AnTT!
        dummy_ir = """\
define i8 @rust_stream_future_poll(ptr %fut, ptr %waker_ctx, i8 %ready_flag, i8 %err_flag) {
start:
  %s = load i8, ptr %fut, align 1
  switch i8 %s, label %ret_blk [
    i8 0, label %wake_blk
  ]
wake_blk:
  call void @rust_register_waker(ptr %waker_ctx)
  br label %ret_blk
ret_blk:
  ret i8 0
}
define void @rust_stream_future_drop(ptr %fut) {
start:
  store i8 4, ptr %fut, align 1
  ret void
}
"""
        coro = check_coroutine_lowering(
            rust_stream_future_spec(), dummy_ir, self.rust_art.disassembly_text
        )
        self.assertEqual(coro.safety_status, "violated")
        self._assert_dual_kernel_rejected(
            build_concurrency_analysis(self.rust_art, self.rust_mem, coro), "swapped_dummy_ir"
        )

    # ------------------------------------------------------------------
    # REAL Compiled-Source Mutation Negative Controls (Rust & C++23!)
    # ------------------------------------------------------------------

    def test_compiled_rust_omitted_drop_rejected_by_checker_and_antt(self) -> None:
        bad_src = RUST_CONCURRENCY_FIXTURE.replace(
            "(*(*fut).holder).exits = (*(*fut).holder).exits.wrapping_add(1);",
            "// MUTATION: omitted required holder drop!",
        )
        art = self._compile_mutated("rust_omitted_drop", "rust", bad_src)
        coro = check_coroutine_lowering(rust_stream_future_spec(), art.llvm_ir_text, art.disassembly_text)
        self.assertEqual(coro.safety_status, "violated")
        self.assertTrue(any("omitted drop" in v for v in coro.violations))
        self._assert_dual_kernel_rejected(
            build_concurrency_analysis(art, self.rust_mem, coro), "compiled_rust_omit_drop"
        )

    def test_compiled_rust_double_drop_missing_flag_clear_rejected(self) -> None:
        bad_src = RUST_CONCURRENCY_FIXTURE.replace(
            "(*fut).holder_active = 0;",
            "// MUTATION: forgot to clear drop flag -> double drop!",
        )
        art = self._compile_mutated("rust_double_drop", "rust", bad_src)
        coro = check_coroutine_lowering(rust_stream_future_spec(), art.llvm_ir_text, art.disassembly_text)
        self.assertEqual(coro.safety_status, "violated")
        self.assertTrue(any("double/multi drop" in v for v in coro.violations))
        self._assert_dual_kernel_rejected(
            build_concurrency_analysis(art, self.rust_mem, coro), "compiled_rust_double_drop"
        )

    def test_compiled_rust_resume_after_complete_and_cancel_rejected(self) -> None:
        bad_complete_src = RUST_CONCURRENCY_FIXTURE.replace(
            "_ => 255, // Terminal state (completed/cancelled/error): invalid resume sentinel",
            "3 => { (*fut).state = 1; 0 }\n        _ => 255,",
        )
        art_c = self._compile_mutated("rust_resume_complete", "rust", bad_complete_src)
        coro_c = check_coroutine_lowering(rust_stream_future_spec(), art_c.llvm_ir_text, art_c.disassembly_text)
        self.assertEqual(coro_c.safety_status, "violated")
        self.assertTrue(any("terminal state" in v for v in coro_c.violations))
        self._assert_dual_kernel_rejected(
            build_concurrency_analysis(art_c, self.rust_mem, coro_c), "compiled_rust_res_comp"
        )

        bad_cancel_src = RUST_CONCURRENCY_FIXTURE.replace(
            "_ => 255, // Terminal state (completed/cancelled/error): invalid resume sentinel",
            "4 => { (*fut).state = 2; 0 }\n        _ => 255,",
        )
        art_x = self._compile_mutated("rust_resume_cancel", "rust", bad_cancel_src)
        coro_x = check_coroutine_lowering(rust_stream_future_spec(), art_x.llvm_ir_text, art_x.disassembly_text)
        self.assertEqual(coro_x.safety_status, "violated")
        self.assertTrue(any("terminal state" in v for v in coro_x.violations))
        self._assert_dual_kernel_rejected(
            build_concurrency_analysis(art_x, self.rust_mem, coro_x), "compiled_rust_res_canc"
        )

    def test_compiled_rust_dropped_resuspend_waker_rejected(self) -> None:
        # Remove `rust_register_waker` ONLY on the re-suspend branch (`else`), keeping initial wake intact!
        target = "            } else {\n                rust_register_waker(waker_ctx);\n                (*fut).state = 2; // Suspended"
        self.assertIn(target, RUST_CONCURRENCY_FIXTURE)
        bad_src = RUST_CONCURRENCY_FIXTURE.replace(
            target,
            "            } else {\n                (*fut).state = 2; // MUTATION: dropped re-suspend waker!",
        )
        art = self._compile_mutated("rust_drop_resuspend_wake", "rust", bad_src)
        coro = check_coroutine_lowering(rust_stream_future_spec(), art.llvm_ir_text, art.disassembly_text)
        self.assertEqual(coro.safety_status, "violated")
        self.assertTrue(any("dropped wake registration" in v for v in coro.violations))
        self._assert_dual_kernel_rejected(
            build_concurrency_analysis(art, self.rust_mem, coro), "compiled_rust_drop_resuspend_wake"
        )

    def test_compiled_cpp_omitted_gate_and_defer_destructors_rejected(self) -> None:
        bad_gate_src = CPP_SEASTAR_CONCURRENCY_FIXTURE.replace(
            "c->exits += 1;",
            "// MUTATION: omitted GateHolder destructor exit!",
        )
        art_g = self._compile_mutated("cpp_omit_gate_dtor", "cpp", bad_gate_src)
        coro_g = check_coroutine_lowering(cpp_seastar_coroutine_spec(), art_g.llvm_ir_text, art_g.disassembly_text)
        self.assertEqual(coro_g.safety_status, "violated")
        self.assertTrue(any("omitted drop" in v for v in coro_g.violations))
        self._assert_dual_kernel_rejected(
            build_concurrency_analysis(art_g, self.cpp_mem, coro_g), "compiled_cpp_omit_gate"
        )

        bad_defer_src = CPP_SEASTAR_CONCURRENCY_FIXTURE.replace(
            "*exits += 1;",
            "// MUTATION: omitted DeferGuard destructor!",
        )
        art_d = self._compile_mutated("cpp_omit_defer_dtor", "cpp", bad_defer_src)
        coro_d = check_coroutine_lowering(cpp_seastar_coroutine_spec(), art_d.llvm_ir_text, art_d.disassembly_text)
        self.assertEqual(coro_d.safety_status, "violated")
        self.assertTrue(any("omitted drop" in v for v in coro_d.violations))
        self._assert_dual_kernel_rejected(
            build_concurrency_analysis(art_d, self.cpp_mem, coro_d), "compiled_cpp_omit_defer"
        )

    def test_negative_halo_elided_claimed_on_heap_allocated_coroutine_rejected(self) -> None:
        # `seastar_coro_stream_op` genuinely calls `_Znwm`; claiming `halo_elided=True` MUST fail closed!
        bad_spec = cpp_seastar_coroutine_spec(halo_elided=True, check_halo_driver=False)
        coro = check_coroutine_lowering(
            bad_spec, self.cpp_art.llvm_ir_text, self.cpp_art.disassembly_text
        )
        self.assertEqual(coro.safety_status, "violated")
        self.assertTrue(any("heap-allocating coroutine" in v for v in coro.violations))
        self.assertFalse(coro.extracted_facts.halo_verified_no_heap_alloc)
        self._assert_dual_kernel_rejected(
            build_concurrency_analysis(self.cpp_art, self.cpp_mem, coro), "false_halo_on_heap"
        )

    def test_negative_x86_infinite_jmp_loop_and_ir_cfg_cycle_rejected(self) -> None:
        # 1. Inject an actual x86-64 backward `jmp` loop inside `<rust_stream_future_poll>`!
        marker = "<rust_stream_future_poll>:\n"
        idx = self.rust_art.disassembly_text.find(marker)
        self.assertNotEqual(idx, -1)
        pos = idx + len(marker)
        # Insert `jmp 0x0 <rust_stream_future_poll>` right after first instruction
        next_nl = self.rust_art.disassembly_text.find("\n", pos)
        looped_asm = (
            self.rust_art.disassembly_text[: next_nl + 1]
            + "       2:      \tjmp\t0x0 <rust_stream_future_poll>\n"
            + self.rust_art.disassembly_text[next_nl + 1 :]
        )
        coro_x86 = check_coroutine_lowering(
            rust_stream_future_spec(), self.rust_art.llvm_ir_text, looped_asm
        )
        self.assertEqual(coro_x86.safety_status, "violated")
        self.assertFalse(coro_x86.extracted_facts.x86_cfgs_acyclic)
        self.assertTrue(any("CFG cycle detected in x86-64" in v for v in coro_x86.violations))
        self._assert_dual_kernel_rejected(
            build_concurrency_analysis(self.rust_art, self.rust_mem, coro_x86), "x86_jmp_loop"
        )

        # 2. Inject an LLVM IR CFG cycle in `seastar_coro_stream_op.resume`
        c_marker = "define internal fastcc void @seastar_coro_stream_op.resume"
        c_idx = self.cpp_art.llvm_ir_text.find(c_marker)
        self.assertNotEqual(c_idx, -1)
        brace = self.cpp_art.llvm_ir_text.find("{", c_idx)
        injected_ir = (
            self.cpp_art.llvm_ir_text[: brace + 1]
            + "\n  br label %injected_spin\ninjected_spin:\n  br label %injected_spin\n"
            + self.cpp_art.llvm_ir_text[brace + 1 :]
        )
        coro_ir = check_coroutine_lowering(
            cpp_seastar_coroutine_spec(), injected_ir, self.cpp_art.disassembly_text
        )
        self.assertEqual(coro_ir.safety_status, "violated")
        self.assertTrue(any("CFG cycle detected in LLVM IR" in v for v in coro_ir.violations))
        self._assert_dual_kernel_rejected(
            build_concurrency_analysis(self.cpp_art, self.cpp_mem, coro_ir), "ir_cfg_cycle"
        )

    # ------------------------------------------------------------------
    # Memory Ordering & ALL 6 Review Bypass Regressions
    # ------------------------------------------------------------------

    def test_negative_weaken_release_and_acquire_rejected(self) -> None:
        mutated_rel = self.rust_art.llvm_ir_text.replace(" release,", " monotonic,", 1)
        mem_rel = check_publication_protocol(
            rust_stream_protocol_spec(), mutated_rel, self.rust_art.disassembly_text
        )
        self.assertEqual(mem_rel.status, "violated")
        self._assert_dual_kernel_rejected(
            build_concurrency_analysis(self.rust_art, mem_rel, self.rust_coro), "weaken_release"
        )

        mutated_acq = self.cpp_art.llvm_ir_text.replace(" acquire,", " monotonic,", 1)
        mem_acq = check_publication_protocol(
            cpp_seastar_protocol_spec(), mutated_acq, self.cpp_art.disassembly_text
        )
        self.assertEqual(mem_acq.status, "violated")
        self._assert_dual_kernel_rejected(
            build_concurrency_analysis(self.cpp_art, mem_acq, self.cpp_coro), "weaken_acquire"
        )

    def test_negative_mfence_before_plain_store_in_seqcst_rejected(self) -> None:
        # Place `mfence` BEFORE plain `movb` store + trailing `movq` load (NOT between store and load!)
        sc_pat = re.compile(
            r"(<rust_stream_seqcst_publish>:\n)(.*?)(\n\s*[0-9a-f]+:\s+retq)",
            re.DOTALL,
        )
        m = sc_pat.search(self.rust_art.disassembly_text)
        self.assertIsNotNone(m)
        bad_seqcst = (
            "       0:      \tmfence\n"
            "       3:      \tmovq\t%rdx, (%rdi)\n"
            "       6:      \tmovb\t$0x1, 0x8(%rdi)\n"
            "       a:      \tmovq\t(%rsi), %rax"
        )
        mutated_asm = (
            self.rust_art.disassembly_text[: m.start(2)]
            + bad_seqcst
            + self.rust_art.disassembly_text[m.end(2) :]
        )
        mem = check_publication_protocol(
            rust_stream_protocol_spec(), self.rust_art.llvm_ir_text, mutated_asm
        )
        self.assertEqual(mem.status, "violated")
        self.assertIsNotNone(mem.dekker_counterexample)
        self._assert_dual_kernel_rejected(
            build_concurrency_analysis(self.rust_art, mem, self.rust_coro), "mfence_before_store"
        )

    def test_negative_seqcst_ir_fence_reordered_after_load_rejected(self) -> None:
        pat = re.compile(
            r"(define [^{]*@cpp_seastar_seqcst_publish[^{]*\{\n)(.*?)(^\})",
            re.DOTALL | re.MULTILINE,
        )
        m = pat.search(self.cpp_art.llvm_ir_text)
        self.assertIsNotNone(m)
        body = m.group(2)
        # Move `fence seq_cst` AFTER `load atomic i64`
        lines = body.splitlines()
        f_idx = next(i for i, l in enumerate(lines) if l.strip().startswith("fence "))
        l_idx = next(i for i, l in enumerate(lines) if "load atomic" in l)
        lines[f_idx], lines[l_idx] = lines[l_idx], lines[f_idx]
        mutated_ir = (
            self.cpp_art.llvm_ir_text[: m.start(2)]
            + "\n".join(lines)
            + "\n"
            + self.cpp_art.llvm_ir_text[m.end(2) :]
        )
        mem = check_publication_protocol(
            cpp_seastar_protocol_spec(), mutated_ir, self.cpp_art.disassembly_text
        )
        self.assertEqual(mem.status, "violated")
        self.assertTrue(any("store < fence < load" in v for v in mem.violations))
        self._assert_dual_kernel_rejected(
            build_concurrency_analysis(self.cpp_art, mem, self.cpp_coro), "ir_fence_after_load"
        )

    def test_negative_sys_barrier_reordered_before_store_rejected(self) -> None:
        # Reorder `seastar_systemwide_memory_barrier` BEFORE the release store in IR AND x86-64!
        pat = re.compile(
            r"(define [^{]*@cpp_seastar_sys_barrier_publish[^{]*\{\n)(.*?)(^\})",
            re.DOTALL | re.MULTILINE,
        )
        m = pat.search(self.cpp_art.llvm_ir_text)
        self.assertIsNotNone(m)
        lines = m.group(2).splitlines()
        s_idx = next(i for i, l in enumerate(lines) if "store atomic" in l)
        b_idx = next(i for i, l in enumerate(lines) if "seastar_systemwide_memory_barrier" in l)
        lines[s_idx], lines[b_idx] = lines[b_idx], lines[s_idx]
        mutated_ir = (
            self.cpp_art.llvm_ir_text[: m.start(2)]
            + "\n".join(lines)
            + "\n"
            + self.cpp_art.llvm_ir_text[m.end(2) :]
        )
        mem = check_publication_protocol(
            cpp_seastar_protocol_spec(), mutated_ir, self.cpp_art.disassembly_text
        )
        self.assertEqual(mem.status, "violated")
        self.assertFalse(mem.extracted_facts.sys_barrier_ordered)
        self._assert_dual_kernel_rejected(
            build_concurrency_analysis(self.cpp_art, mem, self.cpp_coro), "sys_barrier_reordered"
        )

    def test_negative_cmpxchg_failure_ordering_weakened_rejected(self) -> None:
        # Weaken ONLY the failure ordering of cmpxchg: `acq_rel acquire` -> `acq_rel monotonic`!
        mutated_ir = self.cpp_art.llvm_ir_text.replace(" acq_rel acquire", " acq_rel monotonic", 1)
        self.assertNotEqual(mutated_ir, self.cpp_art.llvm_ir_text)
        mem = check_publication_protocol(
            cpp_seastar_protocol_spec(), mutated_ir, self.cpp_art.disassembly_text
        )
        self.assertEqual(mem.status, "violated")
        self.assertTrue(any("failure ordering" in v for v in mem.violations))
        self._assert_dual_kernel_rejected(
            build_concurrency_analysis(self.cpp_art, mem, self.cpp_coro), "cmpxchg_fail_ord"
        )

    def test_negative_trailing_payload_store_after_release_rejected(self) -> None:
        # Keep the initial payload store BEFORE release, and ALSO add a second payload store AFTER release!
        pat = re.compile(
            r"(define [^{]*@cpp_seastar_publish[^{]*\{\n)(.*?)(^\})",
            re.DOTALL | re.MULTILINE,
        )
        m = pat.search(self.cpp_art.llvm_ir_text)
        self.assertIsNotNone(m)
        body = m.group(2).replace(
            "  ret void",
            "  store i64 %1, ptr %0, align 8\n  ret void",
        )
        mutated_ir = self.cpp_art.llvm_ir_text[: m.start(2)] + body + self.cpp_art.llvm_ir_text[m.end(2) :]
        mem = check_publication_protocol(
            cpp_seastar_protocol_spec(), mutated_ir, self.cpp_art.disassembly_text
        )
        self.assertEqual(mem.status, "violated")
        self._assert_dual_kernel_rejected(
            build_concurrency_analysis(self.cpp_art, mem, self.cpp_coro), "trailing_payload_store"
        )

    def test_negative_x86_reordered_publish_and_observe_and_admitted_sl_rejected(self) -> None:
        pub_pat = re.compile(
            r"(<rust_stream_publish>:\n)(.*?)(\n\s*[0-9a-f]+:\s+retq)",
            re.DOTALL,
        )
        m = pub_pat.search(self.rust_art.disassembly_text)
        self.assertIsNotNone(m)
        insns = [l for l in m.group(2).splitlines() if l.strip()]
        swapped_asm = (
            self.rust_art.disassembly_text[: m.start(2)]
            + "\n".join(reversed(insns))
            + self.rust_art.disassembly_text[m.end(2) :]
        )
        mem = check_publication_protocol(
            rust_stream_protocol_spec(), self.rust_art.llvm_ir_text, swapped_asm
        )
        self.assertEqual(mem.status, "violated")
        self._assert_dual_kernel_rejected(
            build_concurrency_analysis(self.rust_art, mem, self.rust_coro), "x86_pub_reorder"
        )

        mem_sl = check_publication_protocol(
            cpp_seastar_protocol_spec(),
            self.cpp_art.llvm_ir_text,
            self.cpp_art.disassembly_text,
            allow_store_load_reordering=True,
        )
        self.assertEqual(mem_sl.status, "violated")
        self.assertIsNotNone(mem_sl.dekker_counterexample)
        self._assert_dual_kernel_rejected(
            build_concurrency_analysis(self.cpp_art, mem_sl, self.cpp_coro), "admit_sl_reorder"
        )

    # ------------------------------------------------------------------
    # Stage Separation, Hardened Evidence Validation & Forgery Controls
    # ------------------------------------------------------------------

    def test_negative_discharged_by_safety_and_non_preservation_kinds_rejected(self) -> None:
        base = cpp_seastar_coroutine_spec()
        bad_spec = replace(base, fairness=replace(base.fairness, discharged_by_safety=True))
        coro = check_coroutine_lowering(bad_spec, self.cpp_art.llvm_ir_text, self.cpp_art.disassembly_text)
        self.assertEqual(coro.safety_status, "violated")

        # Extraction receipt itself must NEVER pass preservation validation
        ok, _ = validate_concurrency_lowering_evidence(self.rust_art.receipt)
        self.assertFalse(ok)
        for bogus_kind in ("compilation-only", "hash-only", "differential-run-only", "disassembly-only"):
            forged = copy.deepcopy(self.rust_evidence)
            forged["evidence_kind"] = bogus_kind
            ok, _ = validate_concurrency_lowering_evidence(forged)
            self.assertFalse(ok)

    def test_negative_hardened_evidence_validator_rejects_all_forgeries(self) -> None:
        # 1. Cross-artifact replay raises in attach_concurrency_replay
        with self.assertRaises(ConcurrencyProofError):
            attach_concurrency_replay(self.cpp_analysis, self.rust_receipt)

        # Helper to re-sign fingerprints so we prove individual semantic checks catch forgeries!
        def _resign(ev: dict) -> dict:
            ev["analysis_fingerprint"] = compute_analysis_fingerprint(ev)
            ev["evidence_fingerprint"] = compute_concurrency_evidence_fingerprint(ev)
            ev["kernel_receipt"]["analysis_fingerprint"] = ev["analysis_fingerprint"]
            ev["kernel_receipt"]["receipt_fingerprint"] = compute_receipt_fingerprint(ev["kernel_receipt"])
            return ev

        # 2. Empty/invalid top-level identity & SHA-256 digests
        for field_name, bad_val in (
            ("artifact_id", ""),
            ("language", "python"),
            ("profile_id", ""),
            ("llvm_ir_sha256", "not-a-sha256"),
            ("object_sha256", "1234"),
            ("disassembly_sha256", "G" * 64),
        ):
            ev = copy.deepcopy(self.rust_evidence)
            ev[field_name] = bad_val
            if field_name in ev["kernel_receipt"]:
                ev["kernel_receipt"][field_name] = bad_val
            _resign(ev)
            ok, _ = validate_concurrency_lowering_evidence(ev)
            self.assertFalse(ok, f"expected {field_name}={bad_val!r} to be rejected")

        # 3. Profile mismatch between evidence and receipt
        ev_prof = copy.deepcopy(self.rust_evidence)
        ev_prof["kernel_receipt"]["profile_id"] = "rust-o3"
        ev_prof["kernel_receipt"]["receipt_fingerprint"] = compute_receipt_fingerprint(ev_prof["kernel_receipt"])
        ok, _ = validate_concurrency_lowering_evidence(ev_prof)
        self.assertFalse(ok)

        # 4. Nested memory_ordering / coroutine_lowering violated or tampered fingerprints
        ev_mem = copy.deepcopy(self.rust_evidence)
        ev_mem["memory_ordering"]["status"] = "violated"
        _resign(ev_mem)
        ok, _ = validate_concurrency_lowering_evidence(ev_mem)
        self.assertFalse(ok)

        ev_coro_fp = copy.deepcopy(self.rust_evidence)
        ev_coro_fp["coroutine_lowering"]["fingerprint"] = "0" * 64
        _resign(ev_coro_fp)
        ok, _ = validate_concurrency_lowering_evidence(ev_coro_fp)
        self.assertFalse(ok)

        ev_fair_rel = copy.deepcopy(self.rust_evidence)
        ev_fair_rel["progress"]["fairness_relation"]["discharged_by_safety"] = True
        _resign(ev_fair_rel)
        ok, _ = validate_concurrency_lowering_evidence(ev_fair_rel)
        self.assertFalse(ok)

        # 5. Missing required theorem suffix in kernel_receipt.theorems_verified
        ev_thm = copy.deepcopy(self.rust_evidence)
        ev_thm["kernel_receipt"]["theorems_verified"] = ev_thm["kernel_receipt"]["theorems_verified"][:-1]
        ev_thm["kernel_receipt"]["receipt_fingerprint"] = compute_receipt_fingerprint(ev_thm["kernel_receipt"])
        ok, _ = validate_concurrency_lowering_evidence(ev_thm)
        self.assertFalse(ok)

        # 6. Missing or invalid file digest in kernel_receipt.input_hashes
        ev_ih = copy.deepcopy(self.rust_evidence)
        del ev_ih["kernel_receipt"]["input_hashes"]["src/Lib.antt"]
        ev_ih["kernel_receipt"]["receipt_fingerprint"] = compute_receipt_fingerprint(ev_ih["kernel_receipt"])
        ok, _ = validate_concurrency_lowering_evidence(ev_ih)
        self.assertFalse(ok)

        ev_ih_bad = copy.deepcopy(self.rust_evidence)
        ev_ih_bad["kernel_receipt"]["input_hashes"]["src/Lib.antt"] = "deadbeef"
        ev_ih_bad["kernel_receipt"]["receipt_fingerprint"] = compute_receipt_fingerprint(ev_ih_bad["kernel_receipt"])
        ok, _ = validate_concurrency_lowering_evidence(ev_ih_bad)
        self.assertFalse(ok)


if __name__ == "__main__":
    unittest.main()
