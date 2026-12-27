"""Real Clang (C++23) and rustc Linux x86-64 LLVM IR (.ll) + ELF (.o) extraction driver.

Compiles authentic C++23 (`clang++ -std=c++23`) and Rust (`rustc`) sources to
emit BOTH textual LLVM IR (`.ll`) AND Linux x86-64 ELF64 relocatable object
files (`.o`) from the same source and matching optimization/target profile,
inside the pinned toolchain container (`7702c5d1fda9`) or directly when already
executing inside that container.

Records cryptographic receipts (`source_sha256`, `llvm_ir_sha256`,
`object_sha256`, exact `compiler`, exact `flags`, `target_triple`, `target_cpu`,
`target_features`, `profile_id`, `relocations`).

Extraction receipts are tagged `evidence_kind="x86_64-compilation-extraction-only"`:
compilation, hashes, and disassembly NEVER establish preservation.
"""

from __future__ import annotations

from dataclasses import dataclass
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
from typing import Any

from cpp_contracts.executable.llvm_ir.parser import LlvmModule, parse_llvm_ir
from cpp_contracts.executable.llvm_ir.proof import DEFAULT_TOOLCHAIN_IMAGE
from cpp_contracts.executable.llvm_ir.source_spec import X86_64_LINUX_TRIPLE

from .elf_obj import ElfObjectArtifact, parse_elf64_object


class TargetExtractionError(RuntimeError):
    """Compiler invocation or target artifact emission failure."""


# Baseline Linux x86-64 (x86-64-v1) ISA features guaranteed by the System V AMD64 ABI.
X86_64_BASELINE_FEATURES: frozenset[str] = frozenset({
    "x86-64",
    "cmov",
    "cx8",
    "fxsr",
    "mmx",
    "sse",
    "sse2",
    "x87",
})

# Representative C++23 M2 target-codegen validation fixture covering:
#   1. scalar_convert_add   (wrapping u32 add + u32->u64 zero-extend)
#   2. signed_add_checked   (signed i32 overflow boundaries + error return -1 vs 0 & *out)
#   3. slice_lookup         (SliceView bounds-checked byte lookup, -1 OOB)
#   4. buf_append           (stateful ByteBuf { ptr, len, cap } append)
#   5. spill_and_call       (callee-saved spills, 16-byte call stack alignment, external relocations)
CPP_TARGET_FIXTURE = """\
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

extern "C" int32_t signed_add_checked(int32_t a, int32_t b, int32_t* out) {
    int64_t wide = static_cast<int64_t>(a) + static_cast<int64_t>(b);
    if (wide < -2147483648LL || wide > 2147483647LL) {
        return -1;
    }
    *out = static_cast<int32_t>(wide);
    return 0;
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

extern "C" uint64_t external_sink(uint64_t x);

extern "C" uint64_t spill_and_call(uint64_t a, uint64_t b, uint64_t c) {
    uint64_t first = external_sink(a + b);
    uint64_t second = external_sink(b + c);
    return first + second + a + c;
}
"""

# Representative Rust M2 target-codegen validation fixture covering the exact same 5 scenarios.
RUST_TARGET_FIXTURE = """\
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
pub extern "C" fn signed_add_checked(a: i32, b: i32, out: &mut i32) -> i32 {
    let wide: i64 = (a as i64).wrapping_add(b as i64);
    if wide < (i32::MIN as i64) || wide > (i32::MAX as i64) {
        -1
    } else {
        *out = wide as i32;
        0
    }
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

extern "C" {
    fn external_sink(x: u64) -> u64;
}

#[no_mangle]
pub extern "C" fn spill_and_call(a: u64, b: u64, c: u64) -> u64 {
    let first = unsafe { external_sink(a.wrapping_add(b)) };
    let second = unsafe { external_sink(b.wrapping_add(c)) };
    first.wrapping_add(second).wrapping_add(a).wrapping_add(c)
}
"""

# Additional Rust checked_add fixture (lowers at -O2 to `addl` + `jo` testing x86 OF directly)
RUST_CHECKED_OF_FIXTURE = """\
#[no_mangle]
pub extern "C" fn signed_add_checked_of(a: i32, b: i32, out: &mut i32) -> i32 {
    match a.checked_add(b) {
        Some(v) => {
            *out = v;
            0
        }
        None => -1,
    }
}
"""


@dataclass(frozen=True)
class TargetBuildProfile:
    profile_id: str  # "dev" | "release"
    language: str  # "cpp" | "rust"
    opt_level: int  # 0 | 2 | 3
    overflow_checks: bool
    compiler_name: str  # "clang++" | "rustc"
    target_triple: str = X86_64_LINUX_TRIPLE
    target_cpu: str = "x86-64"
    declared_features: tuple[str, ...] = tuple(sorted(X86_64_BASELINE_FEATURES))
    common_flags: tuple[str, ...] = ()

    def to_dict(self) -> dict[str, Any]:
        return {
            "profile_id": self.profile_id,
            "language": self.language,
            "opt_level": self.opt_level,
            "overflow_checks": self.overflow_checks,
            "compiler_name": self.compiler_name,
            "target_triple": self.target_triple,
            "target_cpu": self.target_cpu,
            "declared_features": list(self.declared_features),
            "common_flags": list(self.common_flags),
        }

    def fingerprint(self) -> str:
        payload = json.dumps(self.to_dict(), sort_keys=True, separators=(",", ":"))
        return hashlib.sha256(payload.encode()).hexdigest()


def make_target_profile(
    language: str,
    profile_id: str,
    *,
    target_cpu: str = "x86-64",
    extra_features: tuple[str, ...] = (),
) -> TargetBuildProfile:
    """Create canonical Linux x86-64 target build profile for C++23 or Rust."""
    feats = tuple(sorted(set(X86_64_BASELINE_FEATURES) | set(extra_features)))
    if language == "cpp":
        if profile_id == "dev":
            flags = ("-std=c++23", "-O0", f"-march={target_cpu}", "-fno-exceptions", "-fno-asynchronous-unwind-tables")
            return TargetBuildProfile(
                profile_id="dev",
                language="cpp",
                opt_level=0,
                overflow_checks=False,
                compiler_name="clang++",
                target_cpu=target_cpu,
                declared_features=feats,
                common_flags=flags,
            )
        if profile_id == "release":
            flags = ("-std=c++23", "-O2", f"-march={target_cpu}", "-fno-exceptions", "-fno-asynchronous-unwind-tables")
            return TargetBuildProfile(
                profile_id="release",
                language="cpp",
                opt_level=2,
                overflow_checks=False,
                compiler_name="clang++",
                target_cpu=target_cpu,
                declared_features=feats,
                common_flags=flags,
            )
    elif language == "rust":
        if profile_id == "dev":
            flags = (
                "--crate-type=lib",
                "-C", "opt-level=0",
                "-C", "overflow-checks=on",
                "-C", "panic=abort",
                "-C", f"target-cpu={target_cpu}",
            )
            return TargetBuildProfile(
                profile_id="dev",
                language="rust",
                opt_level=0,
                overflow_checks=True,
                compiler_name="rustc",
                target_cpu=target_cpu,
                declared_features=feats,
                common_flags=flags,
            )
        if profile_id == "release":
            flags = (
                "--crate-type=lib",
                "-C", "opt-level=2",
                "-C", "panic=abort",
                "-C", f"target-cpu={target_cpu}",
            )
            return TargetBuildProfile(
                profile_id="release",
                language="rust",
                opt_level=2,
                overflow_checks=False,
                compiler_name="rustc",
                target_cpu=target_cpu,
                declared_features=feats,
                common_flags=flags,
            )
    raise ValueError(f"unsupported ({language!r}, {profile_id!r}) target build profile")


def resolve_container_image(container_image: str | None = None) -> str | None:
    """Return `None` when running inside the pinned toolchain container, else the container image."""
    if container_image is not None:
        return container_image
    # If clang++, rustc, antt, and antt-core are all natively available (inside container), run directly.
    if all(shutil.which(b) for b in ("clang++", "rustc", "antt", "antt-core")):
        return None
    return DEFAULT_TOOLCHAIN_IMAGE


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
        raise TargetExtractionError(f"failed to run {' '.join(cmd)}: {exc}") from exc
    if proc.returncode != 0:
        raise TargetExtractionError(
            f"command failed (exit={proc.returncode}): {' '.join(cmd)}\n"
            f"stdout: {proc.stdout}\nstderr: {proc.stderr}"
        )
    return proc


def _compiler_identity(compiler: str, *, cwd: Path, container_image: str | None) -> dict[str, Any]:
    out = _run_tool([compiler, "--version"], cwd=cwd, container_image=container_image).stdout.strip()
    first = out.splitlines()[0] if out else compiler
    info: dict[str, Any] = {
        "name": compiler,
        "version_line": first,
        "container_image": container_image,
    }
    if not container_image:
        resolved = shutil.which(compiler)
        if resolved:
            info["binary_path"] = str(Path(resolved).resolve())
            info["binary_sha256"] = _file_sha256(Path(resolved))
    return info


_TARGET_CPU_RE = re.compile(r'"target-cpu"="([^"]+)"')
_TARGET_FEATURES_RE = re.compile(r'"target-features"="([^"]+)"')


def _features_from_attr_tokens(tokens: tuple[str, ...], default_cpu: str) -> tuple[str, set[str]]:
    body = " ".join(tokens)
    cpus = _TARGET_CPU_RE.findall(body)
    cpu = cpus[0] if cpus else default_cpu
    features: set[str] = set(X86_64_BASELINE_FEATURES)
    for raw_list in _TARGET_FEATURES_RE.findall(body):
        for item in raw_list.split(","):
            item = item.strip()
            if not item:
                continue
            if item.startswith("+"):
                features.add(item[1:])
            elif item.startswith("-"):
                features.discard(item[1:])
    return cpu, features


def extract_target_features_from_ir(
    llvm_ir_text: str,
    elf_obj: ElfObjectArtifact,
    *,
    function_name: str | None = None,
    llvm_module: LlvmModule | None = None,
    default_cpu: str = "x86-64",
) -> tuple[str, tuple[str, ...]]:
    """Extract target CPU and enabled target features via parsed LLVM IR attribute groups.

    Uses `LlvmModule.attribute_groups` and `LlvmFunction.attr_group_refs` (handling
    `!dbg` metadata, `personality`, `comdat`, etc. faithfully).
      - When `function_name` is given: reads STRICTLY that function's attribute groups.
      - When `function_name` is `None`: intersects enabled features across all defined
        functions so a single unrelated function (e.g. `+avx2`) NEVER bleeds features
        into the module default.
      - NEVER unions untrusted ELF `.note.gnu.property` notes into declared features.
    """
    _ = elf_obj  # Explicitly NOT trusted to self-authorize target features!
    mod = llvm_module if llvm_module is not None else parse_llvm_ir(llvm_ir_text)

    if function_name is not None:
        fn = mod.functions.get(function_name)
        if fn is None:
            return default_cpu, tuple(sorted(X86_64_BASELINE_FEATURES))
        tokens: list[str] = []
        for ref in fn.attr_group_refs:
            tokens.extend(mod.attribute_groups.get(ref, ()))
        cpu, feats = _features_from_attr_tokens(tuple(tokens), default_cpu)
        return cpu, tuple(sorted(feats))

    if not mod.functions:
        return default_cpu, tuple(sorted(X86_64_BASELINE_FEATURES))

    common_feats: set[str] | None = None
    cpu = default_cpu
    for fn_name in sorted(mod.functions):
        fn = mod.functions[fn_name]
        tokens = []
        for ref in fn.attr_group_refs:
            tokens.extend(mod.attribute_groups.get(ref, ()))
        fn_cpu, fn_feats = _features_from_attr_tokens(tuple(tokens), default_cpu)
        if common_feats is None:
            common_feats = set(fn_feats)
            cpu = fn_cpu
        else:
            common_feats &= fn_feats
    return cpu, tuple(sorted(common_feats if common_feats is not None else X86_64_BASELINE_FEATURES))


@dataclass(frozen=True)
class TargetExtractionOutput:
    source_path: Path
    llvm_ir_path: Path
    object_path: Path
    llvm_ir_text: str
    llvm_module: LlvmModule
    elf_object: ElfObjectArtifact
    target_cpu: str
    target_features: tuple[str, ...]
    function_target_features: dict[str, tuple[str, ...]]
    profile: TargetBuildProfile
    receipt: dict[str, Any]


def extract_target_artifacts(
    source_path: Path | str,
    work_dir: Path | str,
    *,
    profile: TargetBuildProfile,
    stem: str | None = None,
    container_image: str | None = None,
    extra_flags: tuple[str, ...] = (),
) -> TargetExtractionOutput:
    """Compile a C++23 or Rust source into BOTH LLVM IR (.ll) and ELF64 x86-64 object (.o)."""
    src = Path(source_path).resolve()
    if not src.is_file():
        raise TargetExtractionError(f"source file not found: {src}")
    out_dir = Path(work_dir).resolve()
    out_dir.mkdir(parents=True, exist_ok=True)
    name = stem or f"{src.stem}_{profile.language}_{profile.profile_id}"
    ll_path = out_dir / f"{name}.ll"
    obj_path = out_dir / f"{name}.o"

    effective_image = resolve_container_image(container_image)
    mount_root = Path(os.path.commonpath([str(src.parent), str(out_dir)])) if effective_image else out_dir

    if profile.language == "cpp":
        ll_argv = [
            profile.compiler_name,
            *profile.common_flags,
            *extra_flags,
            "-S",
            "-emit-llvm",
            str(src),
            "-o",
            str(ll_path),
        ]
        obj_argv = [
            profile.compiler_name,
            *profile.common_flags,
            *extra_flags,
            "-c",
            str(src),
            "-o",
            str(obj_path),
        ]
    elif profile.language == "rust":
        ll_argv = [
            profile.compiler_name,
            *profile.common_flags,
            *extra_flags,
            "--emit=llvm-ir",
            str(src),
            "-o",
            str(ll_path),
        ]
        obj_argv = [
            profile.compiler_name,
            *profile.common_flags,
            *extra_flags,
            "--emit=obj",
            str(src),
            "-o",
            str(obj_path),
        ]
    else:
        raise TargetExtractionError(f"unsupported language {profile.language!r}")

    compiler_info = _compiler_identity(profile.compiler_name, cwd=mount_root, container_image=effective_image)
    _run_tool(ll_argv, cwd=mount_root, container_image=effective_image, mount_dir=mount_root)
    _run_tool(obj_argv, cwd=mount_root, container_image=effective_image, mount_dir=mount_root)

    if not ll_path.is_file() or not obj_path.is_file():
        raise TargetExtractionError(f"expected emitted artifacts missing: ll={ll_path}, obj={obj_path}")

    llvm_ir_text = ll_path.read_text()
    llvm_module = parse_llvm_ir(llvm_ir_text)
    elf_object = parse_elf64_object(obj_path)
    target_cpu, target_features = extract_target_features_from_ir(
        llvm_ir_text, elf_object, llvm_module=llvm_module, default_cpu=profile.target_cpu
    )
    fn_target_features: dict[str, tuple[str, ...]] = {}
    for fn_name in sorted(llvm_module.functions):
        _fcpu, ffeats = extract_target_features_from_ir(
            llvm_ir_text, elf_object, function_name=fn_name, llvm_module=llvm_module, default_cpu=profile.target_cpu
        )
        fn_target_features[fn_name] = ffeats

    relocations_summary = {
        fn_name: [r.to_dict() for r in fn_sym.relocations]
        for fn_name, fn_sym in sorted(elf_object.functions.items())
    }
    payload: dict[str, Any] = {
        "evidence_kind": "x86_64-compilation-extraction-only",
        "language": profile.language,
        "profile_id": profile.profile_id,
        "opt_level": profile.opt_level,
        "overflow_checks": profile.overflow_checks,
        "compiler": compiler_info,
        "llvm_command": ll_argv,
        "object_command": obj_argv,
        "source_path": str(src),
        "source_sha256": _file_sha256(src),
        "llvm_ir_path": str(ll_path),
        "llvm_ir_sha256": llvm_module.raw_sha256,
        "object_path": str(obj_path),
        "object_sha256": elf_object.object_sha256,
        "target_triple": llvm_module.target_triple,
        "target_datalayout": llvm_module.target_datalayout,
        "target_cpu": target_cpu,
        "target_features": list(target_features),
        "function_target_features": {k: list(v) for k, v in fn_target_features.items()},
        "relocations": relocations_summary,
    }
    receipt = {**payload, "receipt_fingerprint": _canonical_digest(payload)}
    return TargetExtractionOutput(
        source_path=src,
        llvm_ir_path=ll_path,
        object_path=obj_path,
        llvm_ir_text=llvm_ir_text,
        llvm_module=llvm_module,
        elf_object=elf_object,
        target_cpu=target_cpu,
        target_features=target_features,
        function_target_features=fn_target_features,
        profile=profile,
        receipt=receipt,
    )


def extract_target_validation_fixture(
    work_dir: Path | str,
    *,
    language: str,
    profile_id: str,
    container_image: str | None = None,
    extra_flags: tuple[str, ...] = (),
) -> TargetExtractionOutput:
    """Write and compile the unified C++23 or Rust target-x86-64 validation fixture."""
    root = Path(work_dir).resolve()
    root.mkdir(parents=True, exist_ok=True)
    profile = make_target_profile(language, profile_id)
    if language == "cpp":
        src = root / f"target_fixture_{profile_id}.cpp"
        src.write_text(CPP_TARGET_FIXTURE)
    elif language == "rust":
        src = root / f"target_fixture_{profile_id}.rs"
        src.write_text(RUST_TARGET_FIXTURE)
    else:
        raise TargetExtractionError(f"unsupported fixture language {language!r}")
    return extract_target_artifacts(
        src,
        root,
        profile=profile,
        stem=f"target_fixture_{language}_{profile_id}",
        container_image=container_image,
        extra_flags=extra_flags,
    )
