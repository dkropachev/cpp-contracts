//! End-to-end & adversarial mutant tests for LLVM Coroutine Lowering (`coro-split` / HALO)
//! and optimized `-O2`/`-O3` ELF64 preservation validation (#598).
//!
//! Compiles real generic C++20/23 coroutines (with RAII guards across `co_await`, bounded loops,
//! and HALO-eligible stack-elided frames) via Clang at `-O0 -Xclang -disable-llvm-passes`
//! (pre-split) vs. `-O2`/`-O3` (post-split) + ELF64 `.o`, and verifies:
//!   - Positive controls at `-O2` and `-O3` + `cpp_m2` automatic TU wiring
//!   - Negative control 1: Spill/Reload mutant (dropped spill, corrupted reload type) fails closed
//!   - Negative control 2: Destroy-order mutant (swapped LIFO order, dropped dtor) fails closed
//!   - Negative control 3: HALO escape & non-domination mutants fail closed
//!   - Negative control 4: 1-bit `.text` tamper on `.resume` and `.destroy` ELF bytes fails closed

use contracts_exec::coro_lowering::{
    compile_and_validate_coroutine_source, validate_coroutine_lowering_from_ir_and_elf,
};
use contracts_exec::cpp_m2::{
    compile_and_inspect_tu_with_bytes, coro_discharged_by_witness, SymbolBindingKind,
};
use contracts_exec::llvm_ir::extract::{discover_compiler, probe_compiler_identity};
use contracts_exec::target_x86_64::elf_obj::parse_elf64_object_bytes;

const GENERIC_CORO_FIXTURE: &str = r#"#include <coroutine>
#include <cstdint>

extern "C" void raii_log(int tag) noexcept;
extern "C" void ext_await_hook(void* h) noexcept;

struct Guard {
    int id;
    explicit Guard(int i) noexcept : id(i) { raii_log(id); }
    ~Guard() noexcept { raii_log(-id); }
    Guard(const Guard&) = delete;
    Guard& operator=(const Guard&) = delete;
};

struct SuspendWithHook {
    int delta;
    bool await_ready() const noexcept { return false; }
    void await_suspend(std::coroutine_handle<> h) const noexcept { ext_await_hook(h.address()); }
    int await_resume() const noexcept { return delta; }
};

struct SuspendPure {
    int delta;
    bool await_ready() const noexcept { return false; }
    void await_suspend(std::coroutine_handle<>) const noexcept {}
    int await_resume() const noexcept { return delta; }
};

struct Task {
    struct promise_type {
        int result = 0;
        Task get_return_object() noexcept {
            return Task{std::coroutine_handle<promise_type>::from_promise(*this)};
        }
        std::suspend_always initial_suspend() noexcept { return {}; }
        std::suspend_always final_suspend() noexcept { return {}; }
        void return_value(int v) noexcept { result = v; }
        void unhandled_exception() noexcept {}
    };
    std::coroutine_handle<promise_type> h;
    ~Task() noexcept { if (h) h.destroy(); }
};

Task coro_with_raii(int x, int y) {
    Guard g1(1);
    int a = x + 10;
    int r1 = co_await SuspendWithHook{a};
    Guard g2(2);
    int b = y * 3 + r1;
    int acc = 0;
    for (int i = 0; i < 4; ++i) {
        acc += b + i;
    }
    int r2 = co_await SuspendWithHook{acc};
    co_return a + b + r2;
}

__attribute__((noinline))
static void drive_once(std::coroutine_handle<> h) noexcept {
    h.resume();
}

static Task halo_inner(int x) {
    Guard g(10);
    int k = x + 5;
    int r = co_await SuspendPure{k};
    co_return k + r;
}

int halo_caller(int x) {
    Task t = halo_inner(x);
    drive_once(t.h);
    drive_once(t.h);
    return t.h.promise().result;
}
"#;

#[test]
fn positive_controls_o2_o3_and_cpp_m2_integration() {
    let Ok(bin) = discover_compiler("clang++") else {
        return;
    };
    let compiler = probe_compiler_identity(&bin).expect("probe clang++");
    let tmp = tempfile::tempdir().expect("tempdir");
    let src_path = tmp.path().join("generic_coro.cc");
    std::fs::write(&src_path, GENERIC_CORO_FIXTURE).expect("write fixture");

    for opt_flag in ["-O2", "-O3"] {
        let (report, _pre_ir, _post_ir, obj_bytes) = compile_and_validate_coroutine_source(
            &compiler,
            &src_path,
            opt_flag,
            &["-std=gnu++23".into()],
            &[],
            None,
        )
        .unwrap_or_else(|e| panic!("positive control failed at {opt_flag}: {e}"));

        assert!(report.all_passed, "expected all_passed at {opt_flag}");
        assert!(
            report.witnesses.len() >= 2,
            "expected witnesses for both coro_with_raii and halo_inner at {opt_flag}, got {}",
            report.witnesses.len()
        );

        let main_w = report
            .witnesses
            .iter()
            .find(|w| w.coro_name.contains("coro_with_raii"))
            .expect("coro_with_raii witness");
        assert!(main_w.is_fully_verified());
        assert!(main_w.spill_reload_preserved);
        assert!(main_w.destroy_lifo_order_preserved);
        assert!(main_w.final_suspend_done_guard_preserved);
        assert!(main_w.halo_domination_preserved);
        assert!(main_w.elf_bindings_verified);
        assert_eq!(main_w.non_final_suspension_count, 3);
        assert!(main_w.has_final_suspend);
        assert!(main_w.live_param_count >= 2);
        assert!(main_w.elf_bindings.keys().any(|k| k.ends_with(".resume")));
        assert!(main_w.elf_bindings.keys().any(|k| k.ends_with(".destroy")));
        main_w
            .verify_against_object_bytes(&obj_bytes)
            .expect("object witness verification");

        let halo_w = report
            .witnesses
            .iter()
            .find(|w| w.coro_name.contains("halo_inner"))
            .expect("halo_inner witness");
        assert!(halo_w.is_fully_verified());
        assert!(halo_w.halo_domination_preserved);
        assert!(
            !halo_w.halo_elisions.is_empty(),
            "expected HALO stack-elision detected for halo_inner inside halo_caller at {opt_flag}"
        );
        for h in &halo_w.halo_elisions {
            assert!(h.alloca_dominates_all_uses);
            assert!(h.no_heap_alloc_or_free);
            assert!(h.no_lifetime_escape);
            assert!(h.cleanup_reaches_all_exits);
            assert!(h.escape_findings.is_empty());
        }
        assert!(coro_discharged_by_witness(true, Some(main_w)));
        assert!(!coro_discharged_by_witness(true, None));
    }

    // Verify automatic wiring in `cpp_m2::compile_and_inspect_tu_with_bytes`
    let (tu_arts, obj_bytes) = compile_and_inspect_tu_with_bytes(
        &compiler,
        &["-std=gnu++23".into(), "-O2".into()],
        &[],
        "generic_coro.cc",
        GENERIC_CORO_FIXTURE,
    )
    .expect("cpp_m2 compile_and_inspect_tu");
    assert!(
        !tu_arts.coro_witnesses.is_empty(),
        "expected cpp_m2 to attach CoroLoweringPreservationWitness automatically"
    );
    let summary = tu_arts.summarize().expect("summarize TU");
    assert_eq!(summary.coro_witness_count, tu_arts.coro_witnesses.len());

    // Find line of `Task coro_with_raii` in fixture
    let coro_line = GENERIC_CORO_FIXTURE
        .lines()
        .enumerate()
        .find(|(_, l)| l.contains("Task coro_with_raii("))
        .map(|(i, _)| (i + 1) as u64)
        .unwrap();
    let binding = tu_arts.resolve_symbol_binding("generic_coro.cc", coro_line, "coro_with_raii");
    assert_eq!(binding.kind, SymbolBindingKind::DirectElfSymbol);
    let cw = binding
        .coro_witness
        .as_ref()
        .expect("resolved symbol binding carries CoroLoweringPreservationWitness");
    cw.verify_against_object_bytes(&obj_bytes)
        .expect("TU coro witness binds to ELF object bytes");
}

#[test]
fn negative_control_1_spill_and_reload_mutants_fail_closed() {
    let Ok(bin) = discover_compiler("clang++") else {
        return;
    };
    let compiler = probe_compiler_identity(&bin).expect("probe clang++");
    let tmp = tempfile::tempdir().expect("tempdir");
    let src_path = tmp.path().join("spill_mutant.cc");
    std::fs::write(&src_path, GENERIC_CORO_FIXTURE).expect("write fixture");

    let (_, pre_ir, post_ir, obj_bytes) = compile_and_validate_coroutine_source(
        &compiler,
        &src_path,
        "-O2",
        &["-std=gnu++23".into()],
        &[],
        Some("coro_with_raii"),
    )
    .expect("baseline must pass");

    // Mutant 1A: Drop a parameter spill (`store i32 %1, ptr %...`) in the ramp function!
    let mut dropped_spill_lines: Vec<String> = Vec::new();
    let mut dropped = false;
    let mut in_ramp = false;
    for line in post_ir.lines() {
        if line.starts_with("define ") && line.contains("coro_with_raii") && !line.contains(".resume") && !line.contains(".destroy") {
            in_ramp = true;
        } else if line.trim() == "}" {
            in_ramp = false;
        }
        if in_ramp && !dropped && line.trim_start().starts_with("store i32 %1,") {
            dropped = true;
            continue;
        }
        dropped_spill_lines.push(line.to_string());
    }
    assert!(dropped, "failed to locate parameter spill in ramp IR");
    let mutated_drop_ir = dropped_spill_lines.join("\n");
    let err_drop = validate_coroutine_lowering_from_ir_and_elf(
        &pre_ir,
        &mutated_drop_ir,
        &obj_bytes,
        Some("coro_with_raii"),
        "-O2",
    )
    .expect_err("dropped parameter spill MUST fail closed");
    assert!(
        err_drop.to_string().contains("spill") || err_drop.to_string().contains("uninitialized"),
        "unexpected error for dropped spill mutant: {err_drop}"
    );

    // Mutant 1B: Corrupt a reload type (`load i32,` -> `load i16,`) inside `.resume`!
    let mut corrupt_type_lines: Vec<String> = Vec::new();
    let mut corrupted = false;
    let mut in_resume = false;
    for line in post_ir.lines() {
        if line.starts_with("define ") && line.contains("coro_with_raii") && line.contains(".resume") {
            in_resume = true;
        } else if line.trim() == "}" {
            in_resume = false;
        }
        if in_resume && !corrupted && line.contains("= load i32, ptr %") {
            corrupt_type_lines.push(line.replacen("= load i32, ptr %", "= load i16, ptr %", 1));
            corrupted = true;
            continue;
        }
        corrupt_type_lines.push(line.to_string());
    }
    assert!(corrupted, "failed to locate reload in .resume IR");
    let mutated_type_ir = corrupt_type_lines.join("\n");
    let err_type = validate_coroutine_lowering_from_ir_and_elf(
        &pre_ir,
        &mutated_type_ir,
        &obj_bytes,
        Some("coro_with_raii"),
        "-O2",
    )
    .expect_err("corrupted reload type MUST fail closed");
    assert!(
        err_type.to_string().contains("type mismatch"),
        "unexpected error for corrupted reload type mutant: {err_type}"
    );
}

#[test]
fn negative_control_2_destroy_lifo_order_mutants_fail_closed() {
    let Ok(bin) = discover_compiler("clang++") else {
        return;
    };
    let compiler = probe_compiler_identity(&bin).expect("probe clang++");
    let tmp = tempfile::tempdir().expect("tempdir");
    let src_path = tmp.path().join("destroy_mutant.cc");
    std::fs::write(&src_path, GENERIC_CORO_FIXTURE).expect("write fixture");

    let (_, pre_ir, post_ir, obj_bytes) = compile_and_validate_coroutine_source(
        &compiler,
        &src_path,
        "-O2",
        &["-std=gnu++23".into()],
        &[],
        Some("coro_with_raii"),
    )
    .expect("baseline must pass");

    // Mutant 2A: Swap destructor tags in `.destroy` (`raii_log(-2)` <-> `raii_log(-1)` -> FIFO instead of LIFO!)
    let mut swapped_lines: Vec<String> = Vec::new();
    let mut in_destroy = false;
    let mut swapped_count = 0usize;
    for line in post_ir.lines() {
        if line.starts_with("define ") && line.contains("coro_with_raii") && line.contains(".destroy") {
            in_destroy = true;
        } else if line.trim() == "}" {
            in_destroy = false;
        }
        if in_destroy && line.contains("@raii_log(i32 noundef -2)") {
            swapped_lines.push(line.replace("@raii_log(i32 noundef -2)", "@raii_log(i32 noundef -1)"));
            swapped_count += 1;
        } else if in_destroy && line.contains("@raii_log(i32 noundef -1)") {
            swapped_lines.push(line.replace("@raii_log(i32 noundef -1)", "@raii_log(i32 noundef -2)"));
            swapped_count += 1;
        } else {
            swapped_lines.push(line.to_string());
        }
    }
    assert_eq!(swapped_count, 2, "expected to swap both Guard destructors in .destroy");
    let mutated_swap_ir = swapped_lines.join("\n");
    let err_swap = validate_coroutine_lowering_from_ir_and_elf(
        &pre_ir,
        &mutated_swap_ir,
        &obj_bytes,
        Some("coro_with_raii"),
        "-O2",
    )
    .expect_err("swapped RAII destroy order MUST fail closed");
    assert!(
        err_swap.to_string().contains("LIFO"),
        "unexpected error for swapped destroy order: {err_swap}"
    );

    // Mutant 2B: Drop `Guard g2` destructor (`raii_log(-2)`) completely in `.destroy`!
    let mut dropped_dtor_lines: Vec<String> = Vec::new();
    let mut in_destroy = false;
    let mut dropped = false;
    for line in post_ir.lines() {
        if line.starts_with("define ") && line.contains("coro_with_raii") && line.contains(".destroy") {
            in_destroy = true;
        } else if line.trim() == "}" {
            in_destroy = false;
        }
        if in_destroy && !dropped && line.contains("@raii_log(i32 noundef -2)") {
            dropped = true;
            continue;
        }
        dropped_dtor_lines.push(line.to_string());
    }
    assert!(dropped, "expected to drop Guard g2 destructor in .destroy");
    let mutated_drop_ir = dropped_dtor_lines.join("\n");
    let err_drop = validate_coroutine_lowering_from_ir_and_elf(
        &pre_ir,
        &mutated_drop_ir,
        &obj_bytes,
        Some("coro_with_raii"),
        "-O2",
    )
    .expect_err("dropped RAII destructor in .destroy MUST fail closed");
    assert!(
        err_drop.to_string().contains("LIFO"),
        "unexpected error for dropped destructor: {err_drop}"
    );
}

#[test]
fn negative_control_3_halo_escape_and_domination_mutants_fail_closed() {
    let Ok(bin) = discover_compiler("clang++") else {
        return;
    };
    let compiler = probe_compiler_identity(&bin).expect("probe clang++");
    let tmp = tempfile::tempdir().expect("tempdir");
    let src_path = tmp.path().join("halo_mutant.cc");
    std::fs::write(&src_path, GENERIC_CORO_FIXTURE).expect("write fixture");

    let (_, pre_ir, post_ir, obj_bytes) = compile_and_validate_coroutine_source(
        &compiler,
        &src_path,
        "-O2",
        &["-std=gnu++23".into()],
        &[],
        Some("halo_inner"),
    )
    .expect("baseline halo_inner must pass");

    // Mutant 3A: HALO stack-elided frame escapes into a global variable `@leaked_coro_frame`!
    let mut leaked_global_lines: Vec<String> = Vec::new();
    let mut injected = false;
    let mut in_halo_caller = false;
    let mut frame_ssa = String::new();
    for line in post_ir.lines() {
        if line.starts_with("target triple") {
            leaked_global_lines.push(line.to_string());
            leaked_global_lines.push("@leaked_coro_frame = global ptr null, align 8".to_string());
            continue;
        }
        if line.starts_with("define ") && line.contains("halo_caller") {
            in_halo_caller = true;
        } else if line.trim() == "}" {
            in_halo_caller = false;
        }
        if in_halo_caller && frame_ssa.is_empty() && line.contains("= alloca ") {
            if let Some((lhs, _)) = line.trim().split_once(" = ") {
                frame_ssa = lhs.trim().to_string();
            }
        }
        leaked_global_lines.push(line.to_string());
        if in_halo_caller
            && !injected
            && !frame_ssa.is_empty()
            && line.contains(".cleanup")
            && line.trim_start().starts_with("store ptr ")
        {
            leaked_global_lines.push(format!(
                "  store ptr {frame_ssa}, ptr @leaked_coro_frame, align 8"
            ));
            injected = true;
        }
    }
    assert!(injected, "failed to inject HALO global escape into halo_caller");
    let mutated_escape_ir = leaked_global_lines.join("\n");
    let err_esc = validate_coroutine_lowering_from_ir_and_elf(
        &pre_ir,
        &mutated_escape_ir,
        &obj_bytes,
        Some("halo_inner"),
        "-O2",
    )
    .expect_err("HALO global escape MUST fail closed");
    assert!(
        err_esc.to_string().contains("HALO") && err_esc.to_string().contains("global"),
        "unexpected error for HALO global escape mutant: {err_esc}"
    );

    // Mutant 3B: HALO stack-elided frame escapes via `ptrtoint`!
    let mut ptrtoint_lines: Vec<String> = Vec::new();
    let mut injected_p2i = false;
    let mut in_halo_caller = false;
    for line in post_ir.lines() {
        if line.starts_with("define ") && line.contains("halo_caller") {
            in_halo_caller = true;
        } else if line.trim() == "}" {
            in_halo_caller = false;
        }
        ptrtoint_lines.push(line.to_string());
        if in_halo_caller
            && !injected_p2i
            && !frame_ssa.is_empty()
            && line.contains(".cleanup")
            && line.trim_start().starts_with("store ptr ")
        {
            ptrtoint_lines.push(format!(
                "  %leaked_int = ptrtoint ptr {frame_ssa} to i64"
            ));
            injected_p2i = true;
        }
    }
    assert!(injected_p2i);
    let mutated_p2i_ir = ptrtoint_lines.join("\n");
    let err_p2i = validate_coroutine_lowering_from_ir_and_elf(
        &pre_ir,
        &mutated_p2i_ir,
        &obj_bytes,
        Some("halo_inner"),
        "-O2",
    )
    .expect_err("HALO ptrtoint escape MUST fail closed");
    assert!(
        err_p2i.to_string().contains("ptrtoint"),
        "unexpected error for HALO ptrtoint mutant: {err_p2i}"
    );

    // Mutant 3C: HALO frame compiled with an escaping external `await_suspend` call!
    let escaping_halo_src = GENERIC_CORO_FIXTURE.replace("SuspendPure{k}", "SuspendWithHook{k}");
    let esc_path = tmp.path().join("escaping_halo.cc");
    std::fs::write(&esc_path, &escaping_halo_src).expect("write escaping halo fixture");
    let err_ext = compile_and_validate_coroutine_source(
        &compiler,
        &esc_path,
        "-O2",
        &["-std=gnu++23".into()],
        &[],
        Some("halo_inner"),
    )
    .expect_err("HALO frame passed to unverified external call MUST fail closed");
    assert!(
        err_ext.to_string().contains("HALO") && err_ext.to_string().contains("ext_await_hook"),
        "unexpected error for HALO external-call escape: {err_ext}"
    );
}

#[test]
fn negative_control_4_one_bit_elf_text_tamper_on_resume_and_destroy_fails_closed() {
    let Ok(bin) = discover_compiler("clang++") else {
        return;
    };
    let compiler = probe_compiler_identity(&bin).expect("probe clang++");
    let tmp = tempfile::tempdir().expect("tempdir");
    let src_path = tmp.path().join("tamper_test.cc");
    std::fs::write(&src_path, GENERIC_CORO_FIXTURE).expect("write fixture");

    let (report, _, _, obj_bytes) = compile_and_validate_coroutine_source(
        &compiler,
        &src_path,
        "-O2",
        &["-std=gnu++23".into()],
        &[],
        Some("coro_with_raii"),
    )
    .expect("baseline must pass");
    let witness = &report.witnesses[0];
    witness
        .verify_against_object_bytes(&obj_bytes)
        .expect("untampered object passes");

    let parsed_elf = parse_elf64_object_bytes(&obj_bytes, "tamper_test.o").expect("parse elf");

    // Flip 1 bit inside `.resume` `.text` slice -> MUST fail closed!
    let resume_sym = witness
        .elf_bindings
        .keys()
        .find(|k| k.ends_with(".resume"))
        .expect(".resume symbol bound");
    let resume_fn = parsed_elf.get_function(resume_sym).expect(".resume in elf");
    let mut tampered_resume = obj_bytes.clone();
    tampered_resume[resume_fn.file_offset] ^= 0x01;
    let err_res = witness
        .verify_against_object_bytes(&tampered_resume)
        .expect_err("1-bit tamper on .resume .text MUST fail closed");
    assert!(
        err_res.to_string().contains("tamper"),
        "unexpected error on .resume tamper: {err_res}"
    );

    // Flip 1 bit inside `.destroy` `.text` slice -> MUST fail closed!
    let destroy_sym = witness
        .elf_bindings
        .keys()
        .find(|k| k.ends_with(".destroy"))
        .expect(".destroy symbol bound");
    let destroy_fn = parsed_elf.get_function(destroy_sym).expect(".destroy in elf");
    let mut tampered_destroy = obj_bytes.clone();
    tampered_destroy[destroy_fn.file_offset] ^= 0x01;
    let err_des = witness
        .verify_against_object_bytes(&tampered_destroy)
        .expect_err("1-bit tamper on .destroy .text MUST fail closed");
    assert!(
        err_des.to_string().contains("tamper"),
        "unexpected error on .destroy tamper: {err_des}"
    );
}
