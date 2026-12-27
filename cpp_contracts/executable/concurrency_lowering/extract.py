"""Real rustc and Clang C++23 artifact extractor for concurrency lowering (#205).

Compiles authentic Rust and C++23/Seastar synchronization and coroutine sources
to BOTH textual LLVM IR (`.ll`) AND x86-64 ELF object code (`.o`) plus
disassembly (`llvm-objdump -d --no-show-raw-insn`), recording full provenance
digests.

Extraction receipts are tagged `evidence_kind="concurrency-extraction-only"`:
compilation, hashes, and disassembly establish artifact identity only and NEVER
establish semantic preservation.
"""

from __future__ import annotations

from dataclasses import dataclass
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
from typing import Any

DEFAULT_TOOLCHAIN_IMAGE = "7702c5d1fda9"


class ConcurrencyExtractionError(RuntimeError):
    """Compiler, object emission, or disassembly extraction failure."""


RUST_CONCURRENCY_FIXTURE = """\
use std::sync::atomic::{AtomicU64, AtomicU8, Ordering, fence};

#[repr(C)]
pub struct StreamSlot {
    pub payload: u64,
    pub state: AtomicU8, // 0=empty, 1=published, 2=resolved, 3=cancelled
}

#[repr(C)]
pub struct HolderCounter {
    pub enters: u64,
    pub exits: u64,
}

#[repr(C)]
pub struct StreamFuture {
    pub state: u8,         // 0=uninit, 1=registered, 2=suspended, 3=completed, 4=cancelled, 5=error
    pub holder_active: u8, // drop flag: 1 iff holder was acquired and not yet dropped
    pub saved_val: u64,
    pub loaned_slot: *const StreamSlot,
    pub holder: *mut HolderCounter,
}

extern "C" {
    fn rust_register_waker(waker_ctx: *mut u8);
}

#[no_mangle]
pub unsafe extern "C" fn rust_stream_publish(slot: *mut StreamSlot, val: u64) {
    (*slot).payload = val;
    (*slot).state.store(1, Ordering::Release);
}

#[no_mangle]
pub unsafe extern "C" fn rust_stream_observe(slot: *const StreamSlot, out: *mut u64) -> bool {
    if (*slot).state.load(Ordering::Acquire) == 1 {
        *out = (*slot).payload;
        true
    } else {
        false
    }
}

#[no_mangle]
pub unsafe extern "C" fn rust_stream_seqcst_publish(
    slot: *mut StreamSlot,
    peer_flag: *const AtomicU64,
    val: u64,
) -> u64 {
    (*slot).payload = val;
    (*slot).state.store(1, Ordering::SeqCst);
    fence(Ordering::SeqCst);
    (*peer_flag).load(Ordering::SeqCst)
}

#[no_mangle]
pub unsafe extern "C" fn rust_stream_teardown_cas(slot: *const StreamSlot) -> bool {
    (*slot)
        .state
        .compare_exchange(1, 3, Ordering::AcqRel, Ordering::Acquire)
        .is_ok()
}

#[no_mangle]
pub unsafe extern "C" fn rust_stream_future_drop(fut: *mut StreamFuture) {
    if (*fut).holder_active != 0 {
        if !(*fut).holder.is_null() {
            (*(*fut).holder).exits = (*(*fut).holder).exits.wrapping_add(1);
        }
        (*fut).holder_active = 0;
    }
    if (*fut).state < 3 {
        (*fut).state = 4; // Cancelled
    }
}

#[no_mangle]
pub unsafe extern "C" fn rust_stream_future_poll(
    fut: *mut StreamFuture,
    waker_ctx: *mut u8,
    ready_flag: u8,
    err_flag: u8,
) -> u8 {
    match (*fut).state {
        0 => {
            if !(*fut).holder.is_null() {
                (*(*fut).holder).enters = (*(*fut).holder).enters.wrapping_add(1);
                (*fut).holder_active = 1;
            }
            (*fut).state = 1; // Registered
            rust_register_waker(waker_ctx);
            (*fut).state = 2; // Suspended
            0 // Pending
        }
        1 | 2 => {
            if err_flag != 0 {
                (*fut).state = 5; // Error
                rust_stream_future_drop(fut);
                2 // Ready(Err)
            } else if ready_flag != 0 {
                if !(*fut).loaned_slot.is_null()
                    && (*(*fut).loaned_slot).state.load(Ordering::Acquire) == 1
                {
                    (*fut).saved_val = (*(*fut).loaned_slot).payload;
                }
                (*fut).state = 3; // Completed
                rust_stream_future_drop(fut);
                1 // Ready(Ok)
            } else {
                rust_register_waker(waker_ctx);
                (*fut).state = 2; // Suspended
                0 // Pending
            }
        }
        _ => 255, // Terminal state (completed/cancelled/error): invalid resume sentinel
    }
}
"""


CPP_SEASTAR_CONCURRENCY_FIXTURE = """\
#include <atomic>
#include <coroutine>
#include <cstdint>
#include <cstdlib>

struct StreamSlot {
    uint64_t payload;
    std::atomic<uint8_t> state;
};

struct GateCounter {
    uint64_t enters;
    uint64_t exits;
};

extern "C" void seastar_systemwide_memory_barrier() noexcept;
extern "C" void seastar_reactor_register_wake(void* wake_ctx) noexcept;

extern "C" void cpp_seastar_publish(StreamSlot* slot, uint64_t val) noexcept {
    slot->payload = val;
    slot->state.store(1, std::memory_order_release);
}

extern "C" bool cpp_seastar_observe(const StreamSlot* slot, uint64_t* out) noexcept {
    if (slot->state.load(std::memory_order_acquire) == 1) {
        *out = slot->payload;
        return true;
    }
    return false;
}

extern "C" uint64_t cpp_seastar_seqcst_publish(
    StreamSlot* slot,
    const std::atomic<uint64_t>* peer_flag,
    uint64_t val
) noexcept {
    slot->payload = val;
    slot->state.store(1, std::memory_order_seq_cst);
    std::atomic_thread_fence(std::memory_order_seq_cst);
    return peer_flag->load(std::memory_order_seq_cst);
}

extern "C" uint64_t cpp_seastar_sys_barrier_publish(
    StreamSlot* slot,
    const std::atomic<uint64_t>* peer_flag,
    uint64_t val
) noexcept {
    slot->payload = val;
    slot->state.store(1, std::memory_order_release);
    seastar_systemwide_memory_barrier();
    return peer_flag->load(std::memory_order_acquire);
}

extern "C" bool cpp_seastar_teardown_cas(StreamSlot* slot) noexcept {
    uint8_t expected = 1;
    return slot->state.compare_exchange_strong(
        expected,
        3,
        std::memory_order_acq_rel,
        std::memory_order_acquire
    );
}

struct GateHolder {
    GateCounter* c;
    bool active;
    explicit GateHolder(GateCounter* counter) noexcept : c(counter), active(counter != nullptr) {
        if (active) {
            c->enters += 1;
        }
    }
    ~GateHolder() noexcept {
        if (active) {
            c->exits += 1;
            active = false;
        }
    }
    GateHolder(const GateHolder&) = delete;
    GateHolder(GateHolder&& o) noexcept : c(o.c), active(o.active) { o.active = false; }
};

struct DeferGuard {
    uint64_t* exits;
    bool active;
    explicit DeferGuard(uint64_t* counter) noexcept : exits(counter), active(counter != nullptr) {}
    ~DeferGuard() noexcept {
        if (active) {
            *exits += 1;
            active = false;
        }
    }
    DeferGuard(const DeferGuard&) = delete;
};

struct SeastarMiniTask {
    struct promise_type {
        uint64_t result = 0;
        bool ready = false;
        SeastarMiniTask get_return_object() noexcept {
            return SeastarMiniTask{std::coroutine_handle<promise_type>::from_promise(*this)};
        }
        std::suspend_always initial_suspend() noexcept { return {}; }
        std::suspend_always final_suspend() noexcept { return {}; }
        void return_value(uint64_t v) noexcept {
            result = v;
            ready = true;
        }
        void unhandled_exception() noexcept { std::abort(); }
    };
    std::coroutine_handle<promise_type> h;
    ~SeastarMiniTask() noexcept {
        if (h) {
            h.destroy();
        }
    }
};

struct SeastarWakeAwaiter {
    void* wake_ctx;
    uint64_t value;
    bool await_ready() const noexcept { return false; }
    void await_suspend(std::coroutine_handle<>) const noexcept {
        seastar_reactor_register_wake(wake_ctx);
    }
    uint64_t await_resume() const noexcept { return value; }
};

extern "C" SeastarMiniTask seastar_coro_stream_op(
    GateCounter* gate,
    uint64_t* defer_exits,
    void* wake_ctx,
    uint64_t val
) {
    GateHolder holder(gate);
    DeferGuard cleanup(defer_exits);
    uint64_t x = co_await SeastarWakeAwaiter{wake_ctx, val};
    co_return x + 1;
}
"""


def _file_sha256(path: Path) -> str:
    with path.open("rb", buffering=0) as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def _text_sha256(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def _canonical_digest(payload: dict[str, Any]) -> str:
    return hashlib.sha256(
        json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    ).hexdigest()


def detect_toolchain_mode(
    image: str = DEFAULT_TOOLCHAIN_IMAGE,
) -> tuple[bool, str | None]:
    """Return `(available, container_image_or_None)` for rustc/clang++/objdump/AnTT."""
    if (
        shutil.which("antt")
        and shutil.which("antt-core")
        and shutil.which("clang++")
        and shutil.which("rustc")
        and (shutil.which("llvm-objdump") or shutil.which("objdump"))
    ):
        return True, None
    if shutil.which("podman"):
        probe = subprocess.run(
            ["podman", "image", "exists", image],
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
        )
        if probe.returncode == 0:
            return True, image
    return False, None


def _run_tool(
    argv: list[str],
    *,
    cwd: Path,
    container_image: str | None = None,
    mount_dir: Path | None = None,
    timeout: int = 180,
) -> subprocess.CompletedProcess[str]:
    cmd = argv
    if container_image:
        root = (mount_dir or cwd).resolve()
        cmd = [
            "podman",
            "run",
            "--rm",
            "--userns=keep-id",
            "-v",
            f"{root}:{root}:rw",
            "-w",
            str(cwd.resolve()),
            container_image,
            *argv,
        ]
    try:
        proc = subprocess.run(
            cmd,
            cwd=str(cwd),
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            timeout=timeout,
        )
    except (OSError, subprocess.TimeoutExpired) as exc:
        raise ConcurrencyExtractionError(f"failed to execute {' '.join(cmd)}: {exc}") from exc
    if proc.returncode != 0:
        raise ConcurrencyExtractionError(
            f"command failed (exit={proc.returncode}): {' '.join(cmd)}\n"
            f"stdout:\n{proc.stdout}\nstderr:\n{proc.stderr}"
        )
    return proc


@dataclass(frozen=True)
class ExtractionArtifact:
    artifact_id: str
    language: str  # "rust" | "cpp"
    profile_id: str
    opt_level: int
    compiler_version: str
    target_triple: str
    source_path: Path
    source_sha256: str
    llvm_ir_path: Path
    llvm_ir_sha256: str
    llvm_ir_text: str
    object_path: Path
    object_sha256: str
    disassembly_text: str
    disassembly_sha256: str
    receipt: dict[str, Any]

    def to_dict(self) -> dict[str, Any]:
        return dict(self.receipt)


def _extract_target_triple(llvm_ir_text: str) -> str:
    for line in llvm_ir_text.splitlines():
        s = line.strip()
        if s.startswith("target triple ="):
            parts = s.split('"')
            if len(parts) >= 2:
                return parts[1]
    return "x86_64-unknown-linux-gnu"


def extract_concurrency_artifacts(
    source_path: Path | str,
    output_dir: Path | str,
    *,
    language: str,
    artifact_id: str | None = None,
    opt_level: int = 2,
    container_image: str | None = None,
    extra_flags: tuple[str, ...] = (),
) -> ExtractionArtifact:
    """Compile a real Rust or C++23 source to `.ll`, x86-64 `.o`, and disassembly."""
    src = Path(source_path).resolve()
    out_dir = Path(output_dir).resolve()
    out_dir.mkdir(parents=True, exist_ok=True)
    if not src.is_file():
        raise ConcurrencyExtractionError(f"source file not found: {src}")
    if language not in {"rust", "cpp"}:
        raise ConcurrencyExtractionError(f"unsupported language {language!r}")
    if opt_level not in {0, 2, 3}:
        raise ConcurrencyExtractionError(f"unsupported opt_level {opt_level!r}")

    profile_id = f"{language}-o{opt_level}"
    art_id = artifact_id or f"{src.stem}-{profile_id}"
    ll_path = out_dir / f"{art_id}.ll"
    obj_path = out_dir / f"{art_id}.o"

    mount_root = (
        Path(os.path.commonpath([str(src.parent), str(out_dir)]))
        if container_image
        else out_dir
    )

    if language == "rust":
        compiler = "rustc"
        ver = _run_tool([compiler, "--version"], cwd=mount_root, container_image=container_image).stdout.strip().splitlines()[0]
        ll_cmd = [
            compiler,
            "--crate-type=lib",
            f"-C",
            f"opt-level={opt_level}",
            "--emit=llvm-ir",
            *extra_flags,
            str(src),
            "-o",
            str(ll_path),
        ]
        obj_cmd = [
            compiler,
            "--crate-type=lib",
            f"-C",
            f"opt-level={opt_level}",
            "--emit=obj",
            *extra_flags,
            str(src),
            "-o",
            str(obj_path),
        ]
    else:
        compiler = "clang++"
        ver = _run_tool([compiler, "--version"], cwd=mount_root, container_image=container_image).stdout.strip().splitlines()[0]
        ll_cmd = [
            compiler,
            "-std=c++23",
            f"-O{opt_level}",
            "-S",
            "-emit-llvm",
            *extra_flags,
            str(src),
            "-o",
            str(ll_path),
        ]
        obj_cmd = [
            compiler,
            "-std=c++23",
            f"-O{opt_level}",
            "-c",
            *extra_flags,
            str(src),
            "-o",
            str(obj_path),
        ]

    _run_tool(ll_cmd, cwd=mount_root, container_image=container_image, mount_dir=mount_root)
    _run_tool(obj_cmd, cwd=mount_root, container_image=container_image, mount_dir=mount_root)

    if not ll_path.is_file() or not obj_path.is_file():
        raise ConcurrencyExtractionError("expected .ll or .o artifact missing after compilation")

    disasm_tool = "llvm-objdump" if (container_image or shutil.which("llvm-objdump")) else "objdump"
    disasm_args = [disasm_tool, "-d", "-r", "--no-show-raw-insn", str(obj_path)]
    disasm_proc = _run_tool(
        disasm_args,
        cwd=mount_root,
        container_image=container_image,
        mount_dir=mount_root,
    )
    disasm_text = disasm_proc.stdout
    ll_text = ll_path.read_text(encoding="utf-8")

    src_sha = _file_sha256(src)
    ll_sha = _file_sha256(ll_path)
    obj_sha = _file_sha256(obj_path)
    disasm_sha = _text_sha256(disasm_text)
    triple = _extract_target_triple(ll_text)

    payload: dict[str, Any] = {
        "evidence_kind": "concurrency-extraction-only",
        "artifact_id": art_id,
        "language": language,
        "profile_id": profile_id,
        "opt_level": opt_level,
        "compiler_version": ver,
        "target_triple": triple,
        "source_path": str(src),
        "source_sha256": src_sha,
        "llvm_ir_path": str(ll_path),
        "llvm_ir_sha256": ll_sha,
        "object_path": str(obj_path),
        "object_sha256": obj_sha,
        "disassembly_sha256": disasm_sha,
    }
    receipt = {**payload, "receipt_fingerprint": _canonical_digest(payload)}

    return ExtractionArtifact(
        artifact_id=art_id,
        language=language,
        profile_id=profile_id,
        opt_level=opt_level,
        compiler_version=ver,
        target_triple=triple,
        source_path=src,
        source_sha256=src_sha,
        llvm_ir_path=ll_path,
        llvm_ir_sha256=ll_sha,
        llvm_ir_text=ll_text,
        object_path=obj_path,
        object_sha256=obj_sha,
        disassembly_text=disasm_text,
        disassembly_sha256=disasm_sha,
        receipt=receipt,
    )


def extract_builtin_fixture(
    work_dir: Path | str,
    *,
    language: str,
    opt_level: int = 2,
    container_image: str | None = None,
) -> ExtractionArtifact:
    """Write and compile the built-in Rust or C++/Seastar concurrency fixture."""
    root = Path(work_dir).resolve()
    root.mkdir(parents=True, exist_ok=True)
    if language == "rust":
        src = root / f"rust_concurrency_o{opt_level}.rs"
        src.write_text(RUST_CONCURRENCY_FIXTURE, encoding="utf-8")
        art_id = f"rust_stream_o{opt_level}"
    elif language == "cpp":
        src = root / f"cpp_seastar_concurrency_o{opt_level}.cpp"
        src.write_text(CPP_SEASTAR_CONCURRENCY_FIXTURE, encoding="utf-8")
        art_id = f"cpp_seastar_o{opt_level}"
    else:
        raise ConcurrencyExtractionError(f"unsupported fixture language {language!r}")
    return extract_concurrency_artifacts(
        src,
        root,
        language=language,
        artifact_id=art_id,
        opt_level=opt_level,
        container_image=container_image,
    )
