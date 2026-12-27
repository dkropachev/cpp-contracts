"""Real Clang (C++23) and rustc LLVM IR (.ll) extraction driver.

Emits authentic textual LLVM IR from representative C++23 (`clang++ -std=c++23
-S -emit-llvm`) and Rust (`rustc --crate-type=lib --emit=llvm-ir`) sources in
both `dev` (`-O0`/`-C opt-level=0`) and `release` (`-O2`/`-C opt-level=2`)
profiles, binding exact compiler version/identity, target triple, data layout,
flags, and SHA-256 digests.

Extraction receipts are explicitly tagged `evidence_kind="llvm-ir-extraction-only"`:
compilation and digests establish artifact identity only, NEVER preservation.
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

from .parser import LlvmModule, parse_llvm_ir
from .source_spec import BuildProfile, make_profile


class LlvmExtractionError(RuntimeError):
    """Compiler invocation or LLVM IR emission failure."""


# Representative C++23 M2 validation fixture covering all 3 scenarios:
# 1. scalar_convert_add (wrapping u32 add + u32->u64 zero-extend)
# 2. slice_lookup (SliceView { ptr, len } bounds-checked byte lookup, -1 OOB)
# 3. buf_append (stateful ByteBuf { ptr, len, cap } append with bounds check)
CPP_VALIDATION_FIXTURE = """\
#include <cstdint>
#include <cstddef>

struct SliceView {
    const uint8_t* ptr;
    size_t len;
};

struct ByteBuf {
    uint8_t* ptr;
    size_t len;
    size_t cap;
};

extern "C" uint64_t scalar_convert_add(uint32_t a, uint32_t b) {
    uint32_t s = a + b;
    return static_cast<uint64_t>(s);
}

extern "C" int32_t slice_lookup(SliceView s, size_t idx) {
    if (idx < s.len) {
        return static_cast<int32_t>(s.ptr[idx]);
    }
    return -1;
}

extern "C" bool buf_append(ByteBuf* b, uint8_t val) {
    if (b->len < b->cap) {
        b->ptr[b->len] = val;
        b->len = b->len + 1;
        return true;
    }
    return false;
}
"""

# Representative Rust M2 validation fixture covering the exact same 3 scenarios.
RUST_VALIDATION_FIXTURE = """\
#[repr(C)]
pub struct ByteBuf {
    pub ptr: *mut u8,
    pub len: usize,
    pub cap: usize,
}

#[no_mangle]
pub extern "C" fn scalar_convert_add(a: u32, b: u32) -> u64 {
    a.wrapping_add(b) as u64
}

#[no_mangle]
pub extern "C" fn slice_lookup(ptr: *const u8, len: usize, idx: usize) -> i32 {
    if idx < len {
        unsafe { *ptr.add(idx) as i32 }
    } else {
        -1
    }
}

#[no_mangle]
pub extern "C" fn buf_append(b: &mut ByteBuf, val: u8) -> bool {
    if b.len < b.cap {
        unsafe { *b.ptr.add(b.len) = val; }
        b.len += 1;
        true
    } else {
        false
    }
}
"""


def _file_sha256(path: Path) -> str:
    with path.open("rb", buffering=0) as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def _canonical_digest(payload: dict[str, Any]) -> str:
    return hashlib.sha256(json.dumps(payload, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def _run_tool(
    argv: list[str],
    *,
    cwd: Path,
    container_image: str | None = None,
    mount_dir: Path | None = None,
    timeout: int = 120,
) -> subprocess.CompletedProcess[str]:
    cmd = argv
    if container_image:
        root = (mount_dir or cwd).resolve()
        cmd = [
            "podman", "run", "--rm", "--userns=keep-id",
            "-v", f"{root}:{root}:rw",
            "-w", str(cwd.resolve()),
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
        raise LlvmExtractionError(f"failed to run {' '.join(cmd)}: {exc}") from exc
    if proc.returncode != 0:
        raise LlvmExtractionError(
            f"command failed (exit={proc.returncode}): {' '.join(cmd)}\n"
            f"stdout: {proc.stdout}\nstderr: {proc.stderr}"
        )
    return proc


def _compiler_identity(
    compiler: str, *, cwd: Path, container_image: str | None = None
) -> dict[str, Any]:
    ver = _run_tool([compiler, "--version"], cwd=cwd, container_image=container_image).stdout.strip()
    first_line = ver.splitlines()[0] if ver else compiler
    info: dict[str, Any] = {
        "name": compiler,
        "version_line": first_line,
        "container_image": container_image,
    }
    if not container_image:
        resolved = shutil.which(compiler)
        if resolved:
            info["binary_path"] = str(Path(resolved).resolve())
            info["binary_sha256"] = _file_sha256(Path(resolved))
    return info


@dataclass(frozen=True)
class ExtractionOutput:
    llvm_ir_text: str
    module: LlvmModule
    receipt: dict[str, Any]


def extract_llvm_ir(
    source_path: Path | str,
    output_ll_path: Path | str,
    *,
    profile: BuildProfile,
    container_image: str | None = None,
    extra_flags: tuple[str, ...] = (),
) -> ExtractionOutput:
    """Compile a real C++23 or Rust source file to textual LLVM IR (.ll) with full receipt."""
    src = Path(source_path).resolve()
    out = Path(output_ll_path).resolve()
    out.parent.mkdir(parents=True, exist_ok=True)
    if not src.is_file():
        raise LlvmExtractionError(f"source file not found: {src}")

    # Ensure both src and out are under a common mount root when running in podman
    mount_root = Path(os.path.commonpath([str(src.parent), str(out.parent)])) if container_image else out.parent

    if profile.language == "cpp":
        argv = [
            profile.compiler_name,
            *profile.flags,
            *extra_flags,
            str(src),
            "-o",
            str(out),
        ]
    elif profile.language == "rust":
        argv = [
            profile.compiler_name,
            *profile.flags,
            *extra_flags,
            str(src),
            "-o",
            str(out),
        ]
    else:
        raise LlvmExtractionError(f"unsupported language {profile.language!r}")

    compiler_info = _compiler_identity(profile.compiler_name, cwd=mount_root, container_image=container_image)
    _run_tool(argv, cwd=mount_root, container_image=container_image, mount_dir=mount_root)

    if not out.is_file():
        raise LlvmExtractionError(f"compiler succeeded but expected LLVM IR file missing: {out}")

    ir_text = out.read_text()
    module = parse_llvm_ir(ir_text)
    payload: dict[str, Any] = {
        "evidence_kind": "llvm-ir-extraction-only",
        "language": profile.language,
        "profile_id": profile.profile_id,
        "opt_level": profile.opt_level,
        "overflow_checks": profile.overflow_checks,
        "compiler": compiler_info,
        "command": argv,
        "source_path": str(src),
        "source_sha256": _file_sha256(src),
        "llvm_ir_path": str(out),
        "llvm_ir_sha256": module.raw_sha256,
        "canonical_module_sha256": module.canonical_digest(),
        "target_triple": module.target_triple,
        "target_datalayout": module.target_datalayout,
    }
    receipt = {**payload, "receipt_fingerprint": _canonical_digest(payload)}
    return ExtractionOutput(llvm_ir_text=ir_text, module=module, receipt=receipt)


def extract_validation_fixture(
    work_dir: Path | str,
    *,
    language: str,
    profile_id: str,
    container_image: str | None = None,
) -> ExtractionOutput:
    """Write and extract the built-in C++23 or Rust M2 validation fixture for a profile."""
    root = Path(work_dir).resolve()
    root.mkdir(parents=True, exist_ok=True)
    profile = make_profile(language, profile_id)
    if language == "cpp":
        src = root / f"m2_fixture_{profile_id}.cpp"
        src.write_text(CPP_VALIDATION_FIXTURE)
    elif language == "rust":
        src = root / f"m2_fixture_{profile_id}.rs"
        src.write_text(RUST_VALIDATION_FIXTURE)
    else:
        raise LlvmExtractionError(f"unsupported fixture language {language!r}")
    out = root / f"m2_fixture_{language}_{profile_id}.ll"
    return extract_llvm_ir(src, out, profile=profile, container_image=container_image)
