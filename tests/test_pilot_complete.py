"""Comprehensive end-to-end tests for GitHub Issue #18 (Seastar executable-level pilot).

Composes all four verification stages end-to-end:
  Stage 1: source-level contract verification
  Stage 2: compiler-IR preservation (#15 preservation_summary + propagate_to_claim)
  Stage 3: optimization & code generation (#16 preservation-to-codegen-bridge)
  Stage 4: ABI, linking & external runtime boundaries (#17 abi-linking-boundary-assessment)

Links the composed evidence chain to an actual compiled x86-64 ELF binary (via
``clang++`` when available, with a valid ELF64 fallback), verifies live ELF
headers (PT_GNU_EH_FRAME / PT_GNU_STACK) and exact SHA-256 digests, tests
single-byte binary mutation and multi-axis invalidation across every required
axis, and enforces strict non-promotion and cross-stage join invariants.
"""

import copy
import json
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from cpp_contracts.executable.codegen.actions import input_snapshot, sha256
from cpp_contracts.executable.codegen.bridge import (
    CONDITIONAL_ASSUMPTIONS,
    SUPPORTED_TRANSFORMATIONS,
    TRUSTED_BACKEND_COMPONENTS,
    UNSUPPORTED_TRANSFORMATIONS,
    connect_preservation_to_codegen,
)
from cpp_contracts.executable.codegen.check import implementation_identity as codegen_impl
from cpp_contracts.executable.composition import (
    BoundaryClassification,
    CallSignature,
    DefinedSymbol,
    ExternalModelSpec,
    I32_TYPE,
    ImportedSymbol,
    LINUX_X86_64_SYSV_ABI,
    LINUX_X86_64_SYSV_NO_RED_ZONE_ABI,
    LinkedComponent,
    PTR_TYPE,
    RATTLE_X86_64_LINUX_ABI,
    RuntimeIdentity,
    TrustedExternalDeclaration,
    U64_TYPE,
    VOID_TYPE,
    assess_abi_linking_boundaries,
    default_closed_boundaries,
    inspect_elf_boundaries,
)
from cpp_contracts.executable.pilot import (
    SEASTAR_PILOT_CHAIN_KIND,
    SEASTAR_PILOT_INVALIDATION_AXES,
    Target,
    VALID_EXECUTABLE_OUTCOMES,
    compose_evidence_chain,
    compose_seastar_pilot_chain,
    implementation_identity,
    revalidate_evidence_chain,
    revalidate_seastar_pilot_chain,
    source_evidence_from_components,
)
from cpp_contracts.inventory.extract import digest
from cpp_contracts.preservation.check import (
    AST_FINGERPRINT_FORMAT,
    SEMANTICS as PRES_SCALAR_SEMANTICS,
    implementation_identity as preservation_impl,
    preservation_summary,
)
from cpp_contracts.preservation.state import SEMANTICS as PRES_STATE_SEMANTICS
from cpp_contracts.verification import VerificationError
from cpp_contracts.verification.backend import BackendConfig, backend_identity
from cpp_contracts.verification.check import snapshot as verification_snapshot


GATE_TARGET_ID = "clang:" + "a" * 64
OTHER_TARGET_ID = "clang:" + "b" * 64
MISSING_CALLEE_ID = "clang:" + "c" * 64
REV_CLEAN = "30ef983680b5a2181f61030b61d01a4b881201b2"
REV_MUTATED = "ae7e346cdbf94d3419bd960a61cb07619673160f"
FP_SRC = "1" * 64
FP_DEP = "2" * 64
FP_IR = "3" * 64
FP_CONTRACT = "4" * 64
FP_PROFILE = "5" * 64
FP_AST_OBS = "6" * 64
FP_PRES_IN = "7" * 64
FP_ALT = "9" * 64


SEASTAR_GATE_PILOT_CPP = r"""
#include <cstdint>

namespace seastar_pilot {

struct gate {
    std::uint64_t count = 0;
    bool closed = false;

    bool try_enter() noexcept {
        if (closed) {
            return false;
        }
        ++count;
        return true;
    }

    void leave() noexcept {
        if (count > 0) {
            --count;
        }
    }

    bool close_when_idle() noexcept {
        if (count != 0) {
            return false;
        }
        closed = true;
        return true;
    }

    bool is_closed() const noexcept {
        return closed;
    }
};

}  // namespace seastar_pilot

int main() {
    seastar_pilot::gate g;
    if (!g.try_enter()) {
        return 1;
    }
    if (g.close_when_idle()) {
        return 2;
    }
    g.leave();
    if (!g.close_when_idle()) {
        return 3;
    }
    return g.is_closed() ? 0 : 4;
}
"""


def _synthetic_elf64(*, marker=b"\xb8\x00\x00\x00\x00\xc3", include_eh_frame=False, executable_stack=False):
    """Build a syntactically valid 64-bit x86-64 static PIE ELF with explicit headers."""
    phdrs = [
        # PT_LOAD (RX) covering header + code at offset 0
        (1, 5, 0, 0, 0, 512, 512, 4096),
        # PT_GNU_STACK (RW or RWX)
        (0x6474E551, 7 if executable_stack else 6, 0, 0, 0, 0, 0, 16),
    ]
    if include_eh_frame:
        phdrs.append((0x6474E550, 4, 384, 384, 384, 32, 32, 8))
    data = bytearray(512)
    data[:16] = b"\x7fELF\x02\x01\x01" + bytes(9)
    struct.pack_into("<HHIQQQIHHHHHH", data, 16, 3, 62, 1, 256, 64, 0, 0, 64, 56, len(phdrs), 0, 0, 0)
    for idx, phdr in enumerate(phdrs):
        struct.pack_into("<IIQQQQQQ", data, 64 + idx * 56, *phdr)
    data[256:256 + len(marker)] = marker
    return bytes(data)


def _compile_gate_pilot_elf(directory, *, opt_flag="-O2", name="seastar_gate_pilot"):
    """Compile the Seastar gate pilot C++23 source with real clang++ when installed."""
    directory.mkdir(parents=True, exist_ok=True)
    src_path = directory / (name + ".cc")
    elf_path = directory / name
    src_path.write_text(SEASTAR_GATE_PILOT_CPP)
    clangxx = shutil.which("clang++")
    if clangxx:
        subprocess.run(
            [clangxx, "-std=c++23", opt_flag, "-o", str(elf_path), str(src_path)],
            check=True,
            capture_output=True,
            text=True,
            timeout=30,
        )
        return elf_path, True
    elf_path.write_bytes(_synthetic_elf64(include_eh_frame=True, executable_stack=False))
    return elf_path, False


def _conditional_four_boundaries():
    """All 4 required boundaries explicitly classified as conditional (no unsupported blockers)."""
    return {
        "unwinding": BoundaryClassification(
            category="unwinding",
            status="conditional",
            treatment="noexcept gate pilot avoids C++ exception throwing; EH frame remains inert",
            assumptions=("gate pilot methods are noexcept and never initiate stack unwinding",),
        ),
        "allocation": BoundaryClassification(
            category="allocation",
            status="conditional",
            treatment="bounded by pinned runtime allocator and overflow/memory-refusal model",
            assumptions=("pinned runtime allocator preserves declared object layout and reports refusal",),
        ),
        "assembly": BoundaryClassification(
            category="assembly",
            status="conditional",
            treatment="no user inline assembly; only compiler-emitted x86-64 instructions",
            assumptions=("compiler backend emits only modeled x86-64 instructions",),
        ),
        "system_interfaces": BoundaryClassification(
            category="system_interfaces",
            status="conditional",
            treatment="bounded by pinned Linux x86-64 syscall, loader, and host model",
            assumptions=("Linux x86-64 kernel and loader satisfy pinned x86-model conditions",),
        ),
    }


def _build_four_stage_workspace(
    root,
    *,
    target=Target("c++23-dev", GATE_TARGET_ID, "stateful-pilot"),
    source_outcome="proved",
    source_revision=REV_CLEAN,
    source_dirty=False,
    source_fp=FP_SRC,
    dep_fp=FP_DEP,
    ir_fp=FP_IR,
    contract_fp=FP_CONTRACT,
    profile_fp=FP_PROFILE,
    toolchain=None,
    profile_definitions=None,
    source_location=None,
    source_dependencies=(),
    pres_semantics=PRES_STATE_SEMANTICS,
    pres_fn_outcome="unproved",
    pres_top_outcome="unproved",
    pres_compiler_flags=None,
    presets=("dev", "o3"),
    elf_path=None,
    elf_by_preset=None,
    with_certificate=False,
    backend_notes_diagnostics=0,
    abi=LINUX_X86_64_SYSV_ABI,
    require_sysv_abi=True,
    allow_dynamic_elf=True,
    boundaries=None,
    include_unproved_internal=False,
    include_unresolved_import=False,
    include_foreign_object=False,
    runtime_version="2.39",
    link_order_reversed=False,
    build_input_bytes=b"std-rattle-body-v1",
):
    """Build a completely consistent 4-stage Seastar gate pilot workspace on disk."""
    root.mkdir(parents=True, exist_ok=True)
    toolchain = {"clang_version": "21.1.8", "rattle_revision": "3237c1496bb7566637d2bacf51c67d8c984d4e56"} if toolchain is None else copy.deepcopy(toolchain)
    profile_definitions = {"c++23-dev": ["-std=c++23", "-O2"]} if profile_definitions is None else copy.deepcopy(profile_definitions)
    source_location = {"file": "include/seastar/core/gate.hh", "line": 112} if source_location is None else copy.deepcopy(source_location)
    pres_compiler_flags = {"ctx0": ["-std=c++23", "-O2"]} if pres_compiler_flags is None else copy.deepcopy(pres_compiler_flags)

    # Tool binaries on disk (shared across Stages 1, 2, 3)
    tools_dir = root / "tools"
    tools_dir.mkdir(exist_ok=True)
    antt_bin = tools_dir / "antt"
    core_bin = tools_dir / "antt-core"
    rattle_bin = tools_dir / "rattle"
    if not antt_bin.exists():
        antt_bin.write_bytes(b"antt-binary-v1")
    if not core_bin.exists():
        core_bin.write_bytes(b"antt-core-binary-v1")
    if not rattle_bin.exists():
        rattle_bin.write_bytes(b"rattle-binary-v1")

    antt_lib = {"lib/Lib.antt": FP_SRC}
    source_tools = {
        "repository_revision": "3237c1496bb7566637d2bacf51c67d8c984d4e56",
        "antt_library": copy.deepcopy(antt_lib),
        "binaries": {
            "antt": {"file": str(antt_bin.resolve()), "sha256": sha256(antt_bin)},
            "antt-core": {"file": str(core_bin.resolve()), "sha256": sha256(core_bin)},
        },
    }
    pres_tools = {
        "revision": source_tools["repository_revision"],
        "library": copy.deepcopy(antt_lib),
        "binaries": {
            "antt": copy.deepcopy(source_tools["binaries"]["antt"]),
            "antt_core": copy.deepcopy(source_tools["binaries"]["antt-core"]),
        },
    }

    # Build/obtain ELF binary
    if elf_path is None:
        elf_path, compiled_with_clang = _compile_gate_pilot_elf(root / "bin")
    else:
        compiled_with_clang = False

    # Shared Stage 1 / 2 / 3 binding
    extractor = {"component": "cpp_contracts.ir", "fingerprint": FP_IR}
    contract_obj = {
        "profile_id": target.profile_id,
        "target_id": target.target_id,
        "status": "ready",
        "contract_fingerprint": contract_fp,
        "clauses": {"requires": ["!closed"], "ensures": ["count == old(count) + 1"]},
        "location": copy.deepcopy(source_location),
    }
    type_contracts = [{"name": "seastar_pilot::gate", "invariant": "closed => count == 0"}]

    # Stage 1: source_evidence
    source_evidence = {
        "source_revision": source_revision,
        "source_dirty": source_dirty,
        "target_id": target.target_id,
        "source_location": copy.deepcopy(source_location),
        "source_fingerprint": source_fp,
        "dependency_fingerprint": dep_fp,
        "contract_fingerprint": contract_fp,
        "ir_fingerprint": ir_fp,
        "profile_id": target.profile_id,
        "profile_input_fingerprint": profile_fp,
        "toolchain": copy.deepcopy(toolchain),
        "source_outcome": source_outcome,
        "contract": copy.deepcopy(contract_obj),
        "type_contracts": copy.deepcopy(type_contracts),
        "profile_definitions": copy.deepcopy(profile_definitions),
        "extractor": copy.deepcopy(extractor),
        "tools": copy.deepcopy(source_tools),
        "dependencies": list(source_dependencies),
        "trusted_components": ["Clang/extraction", "AnTT elaborator and both kernels"],
        "external_assumptions": ["gate methods execute on single Seastar shard"],
        "obligation_locations": [
            {"kind": "source-target", "source": copy.deepcopy(source_location)},
            {"kind": "source-contract", "source": {"file": "include/seastar/core/gate.hh.contracts.hpp", "line": 14}},
        ],
        "unexamined_profiles": ["c++26-release"],
    }

    ver_binding_core = {
        "source_revision": source_revision,
        "source_dirty": source_dirty,
        "target_id": target.target_id,
        "source_fingerprint": source_fp,
        "dependency_fingerprint": dep_fp,
        "ir_fingerprint": ir_fp,
        "contract_fingerprint": contract_fp,
        "contract": copy.deepcopy(contract_obj),
        "type_contracts": copy.deepcopy(type_contracts),
        "profile_id": target.profile_id,
        "profile_input_fingerprint": profile_fp,
        "profile_definitions": copy.deepcopy(profile_definitions),
        "toolchain": copy.deepcopy(toolchain),
        "extractor": copy.deepcopy(extractor),
        "external_assumptions": list(source_evidence["external_assumptions"]),
    }
    ver_binding = {**ver_binding_core, "fingerprint": digest(ver_binding_core)}

    # Stage 2: real #15 preservation_report & preservation_summary()
    pres_ext_assumptions = (
        ["standard-scalar-allocation-v1", "cxx-scalar-exception-unwinding-v1", "restricted-cpp-ast-state-model-v5"]
        if pres_semantics == PRES_STATE_SEMANTICS
        else []
    )
    pres_report = {
        "schema_version": 1,
        "kind": "preservation-development-assessment",
        "outcome": pres_top_outcome,
        "semantics": pres_semantics,
        "ast_fingerprint_format": AST_FINGERPRINT_FORMAT,
        "inputs_fingerprint": FP_PRES_IN,
        "implementation": preservation_impl(semantics=pres_semantics),
        "tools": pres_tools,
        "configuration": None,
        "trusted_bridges": ["Clang AST capture", "restricted C++ AST-model adequacy"],
        "external_assumptions": list(pres_ext_assumptions),
        "required_pending": ["IR-to-Rattle-MIR checked relation", "backend/executable composition"],
        "profiles": [
            {
                "id": target.profile_id,
                "status": "extracted",
                "input_fingerprint": profile_fp,
                "functions": [
                    {
                        "target_id": target.target_id,
                        "qualified_name": "seastar_pilot::gate::try_enter",
                        "outcome": pres_fn_outcome,
                        "source_location": copy.deepcopy(source_location),
                        "compiler_flags": copy.deepcopy(pres_compiler_flags),
                        "assumptions": list(pres_ext_assumptions),
                        "binding": {
                            "verification": copy.deepcopy(ver_binding),
                            "ast_observations": FP_AST_OBS,
                        },
                        "relations": [{"context": "ctx0", "status": "checked"}],
                    }
                ],
            },
            {"id": "c++26-release", "status": "unexamined", "functions": []},
        ],
    }
    pres_sum = preservation_summary(pres_report)

    # Stage 3: real #16 codegen_report + connect_preservation_to_codegen()
    cg_root = root / "codegen"
    cg_root.mkdir(exist_ok=True)
    shared_ir_text = json.dumps({"schema_version": 1, "ir_fp": ir_fp}, sort_keys=True)
    shared_contracts_text = json.dumps({"schema_version": 1, "contract_fp": contract_fp}, sort_keys=True)

    configurations = []
    certificates_by_preset = {}
    cert_model_files = {}
    for preset in presets:
        preset_dir = cg_root / preset
        project = preset_dir / "proj"
        exec_root = preset_dir / "execroot"
        (project / "src").mkdir(parents=True, exist_ok=True)
        (project / "antt/src").mkdir(parents=True, exist_ok=True)
        (project / "bazel-bin").mkdir(parents=True, exist_ok=True)
        (exec_root / "bin").mkdir(parents=True, exist_ok=True)
        (exec_root / "inputs").mkdir(parents=True, exist_ok=True)

        (project / "BUILD.bazel").write_text("# gate pilot build\n")
        (project / "MODULE.bazel").write_text("# gate pilot module\n")
        (project / "antt/antt-project.json").write_text("{}\n")
        (project / "src/main.rt").write_text("pub fn main() -> u8 { 0 }\n")
        compiler_copy = exec_root / "bin/rattle"
        compiler_copy.write_bytes(rattle_bin.read_bytes())
        dep_rtb = exec_root / "inputs/std.rtb"
        dep_rtb.write_bytes(build_input_bytes)

        preset_elf_src = (elf_by_preset or {}).get(preset, elf_path)
        verdict_elf = project / "bazel-bin/checked.verdict"
        verdict_elf.write_bytes(Path(preset_elf_src).read_bytes())

        extra_flags = ["-O3", "--whole-program"] if preset == "o3" else []
        action_args = [
            "bin/rattle", "verdict", *extra_flags, "--no-fallback",
            "--output", "bazel-out/k8-fastbuild/bin/checked.verdict",
        ]
        graph = {
            "targets": [{"id": "1", "label": "//:checked"}],
            "pathFragments": [
                {"id": "1", "label": "inputs"},
                {"id": "2", "label": "std.rtb", "parentId": "1"},
                {"id": "3", "label": "bazel-out"},
                {"id": "4", "label": "k8-fastbuild", "parentId": "3"},
                {"id": "5", "label": "bin", "parentId": "4"},
                {"id": "6", "label": "checked.verdict", "parentId": "5"},
            ],
            "artifacts": [
                {"id": "10", "pathFragmentId": "2"},
                {"id": "20", "pathFragmentId": "6"},
            ],
            "depSetOfFiles": [{"id": "100", "directArtifactIds": ["10"], "transitiveDepSetIds": []}],
            "actions": [{
                "targetId": "1",
                "mnemonic": "RattleVerdict",
                "arguments": action_args,
                "inputDepSetIds": ["100"],
                "outputIds": ["20"],
                "environmentVariables": [],
            }],
        }
        graph_path = project / "rattle-actions.json"
        graph_path.write_text(json.dumps(graph))

        src_report = preset_dir / "report.json"
        src_report.write_text('{"kind":"checked-verification"}')
        (preset_dir / "input-ir.json").write_text(shared_ir_text)
        (preset_dir / "input-contracts.json").write_text(shared_contracts_text)

        cfg = BackendConfig(preset=preset, whole_program=(preset == "o3"), fallback=False)
        tools_entry = {
            **source_tools,
            "backend": backend_identity(cfg),
            "binaries": {
                **source_tools["binaries"],
                "rattle": {"file": str(compiler_copy.resolve()), "sha256": sha256(compiler_copy)},
            },
        }
        action_obj = {
            "arguments": action_args,
            "environment": {},
            "inputs": ["inputs/std.rtb"],
        }
        artifacts_map = {
            "action_graph": {"file": str(graph_path), "sha256": sha256(graph_path), "size": graph_path.stat().st_size},
            "checked.verdict": {"file": str(verdict_elf), "sha256": sha256(verdict_elf), "size": verdict_elf.stat().st_size},
        }
        checks_map = {}
        backend_record = {
            "outcome": "unproved",
            "project": str(project),
            "generated_inputs": verification_snapshot(project),
            "execution_root": str(exec_root.resolve()),
            "action": action_obj,
            "compiler": {"file": str(compiler_copy.resolve()), "sha256": sha256(compiler_copy)},
            "backend_inputs": input_snapshot(exec_root, action_obj),
            "artifacts": artifacts_map,
            "checks": checks_map,
        }
        if backend_notes_diagnostics > 0:
            notes_log = preset_dir / "backend-notes.log"
            notes_log.write_text("".join(f"decline #{i}: unsupported lowering\n" for i in range(backend_notes_diagnostics)))
            noted_elf = preset_dir / "noted.elf"
            noted_elf.write_bytes(verdict_elf.read_bytes())
            artifacts_map["noted_executable"] = {
                "file": str(noted_elf), "sha256": sha256(noted_elf), "size": noted_elf.stat().st_size,
            }
            checks_map["backend_notes_capture"] = {
                "status": "checked",
                "exit_code": 0,
                "log": str(notes_log),
                "log_sha256": sha256(notes_log),
            }
            backend_record["backend_notes"] = {
                "status": "checked",
                "log": str(notes_log),
                "log_sha256": sha256(notes_log),
                "diagnostic_count": backend_notes_diagnostics,
                "diagnostics": [f"decline #{i}: unsupported lowering" for i in range(backend_notes_diagnostics)],
                "truncated": False,
                "matches_checked_executable": None,
                "attribution": "separate --notes replay invocation; diagnostics absent from the original build are not attributed to it",
            }

        configurations.append({
            "preset": preset,
            "outcome": "unproved",
            "source_report": str(src_report),
            "source_report_sha256": sha256(src_report),
            "input_ir_sha256": sha256(preset_dir / "input-ir.json"),
            "input_contracts_sha256": sha256(preset_dir / "input-contracts.json"),
            "tools": tools_entry,
            "profiles": [{
                "id": target.profile_id,
                "status": "checked",
                "functions": [{
                    "target_id": target.target_id,
                    "source_binding": copy.deepcopy(ver_binding),
                    "outcome": "unproved",
                    "source_outcome": source_outcome if source_outcome in {"proved", "conditional", "unproved", "unsupported", "tool-error"} else "unproved",
                    "backend": backend_record,
                }],
            }],
        })

        if with_certificate:
            cert_dir = preset_dir / "cert"
            cert_dir.mkdir(parents=True, exist_ok=True)
            mir_bytes = f"mir-gate-pilot-{preset}".encode()
            elf_bytes = verdict_elf.read_bytes()
            mir_file = cert_dir / "source.mir"
            cert_elf_file = cert_dir / "source.elf"
            mir_file.write_bytes(mir_bytes)
            cert_elf_file.write_bytes(elf_bytes)
            (cert_dir / "input.mir").write_bytes(mir_bytes)
            (cert_dir / "output.elf").write_bytes(elf_bytes)
            gen_in = {}
            for subname in ("inputs", "candidate", "gate"):
                sub = cert_dir / subname / "src"
                sub.mkdir(parents=True, exist_ok=True)
                lib = sub / "Lib.antt"
                lib.write_text(f"-- {subname}\n")
                gen_in[subname] = {"src/Lib.antt": {"resolved": str(lib.resolve()), "sha256": sha256(lib)}}
            model_dir = cert_dir / "model-rattle"
            model_dir.mkdir(exist_ok=True)
            mfile = model_dir / "Model.antt"
            mfile.write_text("-- rattle compiler model v1\n")
            cert_model_files[preset] = mfile
            certificates_by_preset[preset] = {
                "kind": "literal-artifact-compilation-certificate",
                "outcome": "unproved",
                "directory": str(cert_dir.resolve()),
                "gate": str((cert_dir / "gate").resolve()),
                "model_mounts": {"Rattle": str(model_dir.resolve())},
                "artifacts": {
                    "mir": {"file": str(mir_file.resolve()), "sha256": sha256(mir_file), "bytes": len(mir_bytes)},
                    "elf": {"file": str(cert_elf_file.resolve()), "sha256": sha256(cert_elf_file), "bytes": len(elf_bytes)},
                },
                "generated_inputs": gen_in,
                "model_inputs": {
                    "Rattle": {"Model.antt": {"resolved": str(mfile.resolve()), "sha256": sha256(mfile)}},
                },
                "checks": {},
            }

    codegen_report = {
        "schema_version": 1,
        "kind": "codegen-development-assessment",
        "outcome": "unproved",
        "implementation": codegen_impl(),
        "entry": {"arguments": []},
        "configurations": configurations,
        "trusted_components": list(TRUSTED_BACKEND_COMPONENTS),
        "backend_assumptions": list(CONDITIONAL_ASSUMPTIONS),
    }

    codegen_bridge = connect_preservation_to_codegen(
        pres_report,
        codegen_report,
        profile_id=target.profile_id,
        target_id=target.target_id,
        certificates=certificates_by_preset if with_certificate else None,
        expected_presets=presets,
    )

    # Stage 4: real #17 assess_abi_linking_boundaries()
    link_dir = root / "linking"
    link_dir.mkdir(exist_ok=True)
    gate_obj = link_dir / "gate_pilot.o"
    main_obj = link_dir / "main.o"
    runtime_so = link_dir / "libc_runtime.so"
    linux_model = link_dir / "linux_syscall_model.antt"
    gate_obj.write_bytes(b"ELF-OBJECT-GATE-V1")
    main_obj.write_bytes(b"ELF-OBJECT-MAIN-V1")
    runtime_so.write_bytes(f"glibc-runtime-{runtime_version}".encode())
    linux_model.write_text("-- pinned Linux x86-64 exit_group model v1\n")

    sig_try_enter = CallSignature((PTR_TYPE,), I32_TYPE, noexcept=True)
    sig_exit_group = CallSignature((I32_TYPE,), VOID_TYPE, noexcept=True)
    sig_main = CallSignature((), I32_TYPE, noexcept=True)

    gate_defs = [
        DefinedSymbol(
            name="seastar_pilot_gate_try_enter",
            kind="internal_unproved" if include_unproved_internal else "internal_proved",
            signature=sig_try_enter,
            abi=abi,
            proof_ref=None if include_unproved_internal else "pilot:gate::try_enter",
        )
    ]
    main_imports = [
        ImportedSymbol(name="seastar_pilot_gate_try_enter", signature=sig_try_enter, abi=abi),
        ImportedSymbol(name="linux_exit_group", signature=sig_exit_group, abi=abi),
    ]
    if include_unresolved_import:
        main_imports.append(
            ImportedSymbol(name="unknown_external_hook", signature=CallSignature((U64_TYPE,), U64_TYPE), abi=abi)
        )

    comp_gate = LinkedComponent(
        name="gate_pilot.o",
        role="object",
        path=gate_obj,
        abi=abi,
        defined_symbols=tuple(gate_defs),
        imported_symbols=(),
        boundary_uses=("allocation",),
    )
    comp_main = LinkedComponent(
        name="main.o",
        role="object",
        path=main_obj,
        abi=abi,
        defined_symbols=(
            DefinedSymbol(name="main", kind="internal_proved", signature=sig_main, abi=abi, proof_ref="pilot:main"),
        ),
        imported_symbols=tuple(main_imports),
        boundary_uses=("system_interfaces",),
    )
    components = [comp_main, comp_gate] if link_order_reversed else [comp_gate, comp_main]
    if include_foreign_object:
        foreign_obj = link_dir / "foreign_ffi.o"
        foreign_obj.write_bytes(b"FOREIGN-OBJECT-V1")
        components.append(LinkedComponent(
            name="foreign_ffi.o",
            role="foreign-object",
            path=foreign_obj,
            abi=abi,
        ))

    runtime_identities = (
        RuntimeIdentity(
            name="glibc",
            version=runtime_version,
            kind="shared-library",
            path=runtime_so,
            abi=abi,
        ),
        RuntimeIdentity(
            name="linux-x86_64-kernel-abi",
            version="6.18",
            kind="kernel-abi",
            declared_digest="a" * 64,
            abi=abi,
        ),
    )
    external_models = (
        ExternalModelSpec(
            name="linux-syscall-model",
            path=linux_model,
            declared_interfaces=("linux_exit_group",),
            signatures={"linux_exit_group": sig_exit_group},
            abi=abi,
            justification="pinned Linux x86-64 exit_group syscall model",
        ),
    )
    trusted_externals = (
        TrustedExternalDeclaration(
            symbol="linux_exit_group",
            external_model="linux-syscall-model",
            component="linux-x86_64-kernel-abi",
            justification="explicitly modeled process termination syscall",
        ),
    )
    effective_boundaries = _conditional_four_boundaries() if boundaries is None else boundaries

    boundary_kwargs = {
        "abi": abi,
        "components": tuple(components),
        "runtime_identities": runtime_identities,
        "boundaries": effective_boundaries,
        "external_models": external_models,
        "trusted_external_declarations": trusted_externals,
        "executable": elf_path,
        "require_sysv_abi": require_sysv_abi,
        "allow_dynamic_elf": allow_dynamic_elf,
    }
    boundary_report = assess_abi_linking_boundaries(**boundary_kwargs)

    return {
        "target": target,
        "source_evidence": source_evidence,
        "preservation_report": pres_report,
        "preservation_summary": pres_sum,
        "codegen_report": codegen_report,
        "codegen_bridge": codegen_bridge,
        "codegen_bridge_revalidation": {
            "preservation_report": pres_report,
            "codegen_report": codegen_report,
            "certificates": certificates_by_preset if with_certificate else None,
            "expected_presets": presets,
        },
        "boundary_report": boundary_report,
        "boundary_revalidation": boundary_kwargs,
        "executable_path": elf_path,
        "compiled_with_clang": compiled_with_clang,
        "gate_obj": gate_obj,
        "main_obj": main_obj,
        "runtime_so": runtime_so,
        "linux_model": linux_model,
        "cert_model_files": cert_model_files,
        "rattle_bin": rattle_bin,
    }


class SeastarPilotEndToEndTests(unittest.TestCase):
    def test_four_stage_seastar_gate_pilot_chain_with_real_compiled_elf(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            ws = _build_four_stage_workspace(root / "pilot", with_certificate=True)
            elf_path = ws["executable_path"]

            # Inspect the real compiled ELF binary directly via #17 inspect_elf_boundaries.
            elf_obs = inspect_elf_boundaries(elf_path.read_bytes())
            self.assertEqual(elf_obs["sha256"], sha256(elf_path))
            self.assertEqual(elf_obs["machine"], "x86-64")
            self.assertEqual(elf_obs["elf_class"], 64)
            self.assertTrue(elf_obs["entry_in_executable_segment"])
            self.assertTrue(elf_obs["has_gnu_stack"])
            self.assertFalse(elf_obs["executable_stack"])
            self.assertTrue(elf_obs["has_eh_frame"])

            chain = compose_seastar_pilot_chain(
                target=ws["target"],
                source_evidence=ws["source_evidence"],
                preservation_summary=ws["preservation_summary"],
                codegen_bridge=ws["codegen_bridge"],
                codegen_bridge_revalidation=ws["codegen_bridge_revalidation"],
                boundary_report=ws["boundary_report"],
                boundary_revalidation=ws["boundary_revalidation"],
                executable_path=elf_path,
                require_clean_revision=True,
            )

            # Structural & non-promotion guarantees
            self.assertEqual(chain["kind"], SEASTAR_PILOT_CHAIN_KIND)
            self.assertEqual(chain["schema_version"], 1)
            self.assertEqual(chain["source_outcome"], "proved")
            self.assertIn(chain["executable_outcome"], VALID_EXECUTABLE_OUTCOMES)
            self.assertNotEqual(chain["executable_outcome"], "proved")
            self.assertEqual(chain["executable_outcome"], "unproved")
            self.assertIs(chain["unconditional_proved"], False)

            # All 4 stages present and cross-bound
            for stage_name in ("source", "preservation", "codegen", "abi_linking"):
                self.assertTrue(chain["stages"][stage_name]["present"], stage_name)
            self.assertTrue(chain["stages"]["codegen"]["revalidated"])
            self.assertTrue(chain["stages"]["abi_linking"]["revalidated"])
            self.assertEqual(sorted(chain["stages"]["codegen"]["presets"]), ["dev", "o3"])
            self.assertEqual(chain["stages"]["abi_linking"]["composition_status"], "composed")
            self.assertEqual(chain["stages"]["abi_linking"]["status"], "conditional")

            # Exact executable SHA-256 and live ELF boundaries linked
            self.assertEqual(chain["executable_artifact"]["sha256"], sha256(elf_path))
            self.assertEqual(chain["executable_artifact"]["size"], elf_path.stat().st_size)
            self.assertTrue(chain["executable_artifact"]["elf_boundaries"]["has_eh_frame"])
            self.assertTrue(chain["executable_artifact"]["elf_boundaries"]["has_gnu_stack"])
            self.assertFalse(chain["executable_artifact"]["elf_boundaries"]["executable_stack"])
            self.assertTrue(chain["boundary_statuses"]["unwinding"].get("elf_eh_frame_present"))

            # Explicit trusted components, boundaries, obligation locations, and separate progress
            self.assertTrue(chain["trusted_components"])
            self.assertTrue(chain["trusted_bridges"])
            self.assertTrue(chain["obligation_locations"])
            self.assertEqual(set(chain["boundary_statuses"]), {"unwinding", "allocation", "assembly", "system_interfaces"})
            self.assertIn("codegen_conditional_assumptions", chain["conditional_boundaries"])
            self.assertIn("abi_linking_conditional_boundaries", chain["conditional_boundaries"])
            self.assertEqual(chain["progress"]["outcome"], "unproved")
            self.assertIs(chain["progress"]["discharged_by_safety"], False)
            self.assertTrue(chain["progress"]["premises"])

            # Live revalidation passes cleanly when untouched
            reval = revalidate_seastar_pilot_chain(
                chain,
                target=ws["target"],
                source_evidence=ws["source_evidence"],
                preservation_summary=ws["preservation_summary"],
                codegen_bridge=ws["codegen_bridge"],
                codegen_bridge_revalidation=ws["codegen_bridge_revalidation"],
                boundary_report=ws["boundary_report"],
                boundary_revalidation=ws["boundary_revalidation"],
                executable_path=elf_path,
                require_clean_revision=True,
            )
            self.assertTrue(reval["valid"])
            self.assertTrue(reval["current"])
            self.assertEqual(reval["invalidated_axes"], [])
            self.assertEqual(reval["current_chain_fingerprint"], chain["chain_fingerprint"])

    def test_distinct_dev_and_o3_elfs_respect_selected_preset(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            dev_elf, _ = _compile_gate_pilot_elf(root / "dev_bin", opt_flag="-O0", name="gate_dev")
            o3_elf, _ = _compile_gate_pilot_elf(root / "o3_bin", opt_flag="-O3", name="gate_o3")
            # Ensure distinct bytes even if synthetic fallback ran
            if sha256(dev_elf) == sha256(o3_elf):
                dev_elf.write_bytes(_synthetic_elf64(marker=b"\xb8\x00\x00\x00\x00\xc3"))
                o3_elf.write_bytes(_synthetic_elf64(marker=b"\x31\xc0\xc3"))
            self.assertNotEqual(sha256(dev_elf), sha256(o3_elf))

            ws = _build_four_stage_workspace(
                root / "ws",
                elf_path=o3_elf,
                elf_by_preset={"dev": dev_elf, "o3": o3_elf},
            )
            chain = compose_seastar_pilot_chain(
                target=ws["target"],
                source_evidence=ws["source_evidence"],
                preservation_summary=ws["preservation_summary"],
                codegen_bridge=ws["codegen_bridge"],
                boundary_report=ws["boundary_report"],
                executable_path=o3_elf,
                selected_preset="o3",
            )
            self.assertEqual(chain["executable_artifact"]["sha256"], sha256(o3_elf))
            self.assertTrue(revalidate_seastar_pilot_chain(chain, target=ws["target"], executable_path=o3_elf)["valid"])

            # Selecting dev when downstream executable is o3 must fail closed!
            with self.assertRaisesRegex(VerificationError, "ELF digest mismatch"):
                compose_seastar_pilot_chain(
                    target=ws["target"],
                    source_evidence=ws["source_evidence"],
                    preservation_summary=ws["preservation_summary"],
                    codegen_bridge=ws["codegen_bridge"],
                    boundary_report=ws["boundary_report"],
                    executable_path=o3_elf,
                    selected_preset="dev",
                )

    def test_legacy_compose_evidence_chain_also_accepts_stage4_boundary_report(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            ws = _build_four_stage_workspace(root / "ws")
            # Build a minimal pilot-component-assessment compatible with compose_evidence_chain
            from tests.test_pilot_guards import _build_component_fixture
            comp_report, _, _ = _build_component_fixture(root / "comp", target=ws["target"])
            chain = compose_evidence_chain(
                target=ws["target"],
                components_report=comp_report,
                composition_report=ws["boundary_report"],
                composition_revalidation=ws["boundary_revalidation"],
                executable_path=ws["executable_path"],
            )
            self.assertEqual(chain["outcome"], "unproved")
            self.assertTrue(revalidate_evidence_chain(
                chain,
                target=ws["target"],
                components_report=comp_report,
                composition_report=ws["boundary_report"],
                composition_revalidation=ws["boundary_revalidation"],
                executable_path=ws["executable_path"],
            ))
            # Also verify source_evidence_from_components extracts clean Stage 1 dict
            # and compose_seastar_pilot_chain accepts pilot-component-assessment directly.
            extracted = source_evidence_from_components(comp_report, ws["target"])
            self.assertEqual(extracted["target_id"], ws["target"].target_id)
            self.assertEqual(extracted["source_outcome"], "proved")
            direct_chain = compose_seastar_pilot_chain(
                target=ws["target"],
                source_evidence=comp_report,
                boundary_report=ws["boundary_report"],
                executable_path=ws["executable_path"],
            )
            self.assertEqual(direct_chain["kind"], SEASTAR_PILOT_CHAIN_KIND)
            self.assertEqual(direct_chain["executable_outcome"], "unproved")
            self.assertEqual(direct_chain["executable_artifact"]["sha256"], sha256(ws["executable_path"]))


class MultiAxisMutationInvalidationTests(unittest.TestCase):
    def test_single_byte_elf_mutation_invalidates_with_executable_bytes_axis(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            ws = _build_four_stage_workspace(root / "ws")
            elf_path = ws["executable_path"]
            chain = compose_seastar_pilot_chain(
                target=ws["target"],
                source_evidence=ws["source_evidence"],
                preservation_summary=ws["preservation_summary"],
                codegen_bridge=ws["codegen_bridge"],
                boundary_report=ws["boundary_report"],
                boundary_revalidation=ws["boundary_revalidation"],
                executable_path=elf_path,
            )
            original_bytes = elf_path.read_bytes()

            # Flip 1 bit in the final byte of the real compiled ELF binary!
            flipped = bytearray(original_bytes)
            flipped[-1] ^= 0x01
            elf_path.write_bytes(bytes(flipped))

            # 1. Disk-only revalidation catches it immediately.
            disk_res = revalidate_seastar_pilot_chain(chain, target=ws["target"], executable_path=elf_path)
            self.assertFalse(disk_res["valid"])
            self.assertFalse(disk_res["current"])
            self.assertIn("executable_bytes", disk_res["invalidated_axes"])

            # 1b. Single-byte flip in the middle of the compiled ELF binary also invalidates.
            mid_flipped = bytearray(original_bytes)
            mid_flipped[len(mid_flipped) // 2] ^= 0x80
            elf_path.write_bytes(bytes(mid_flipped))
            mid_res = revalidate_seastar_pilot_chain(chain, target=ws["target"], executable_path=elf_path)
            self.assertFalse(mid_res["valid"])
            self.assertIn("executable_bytes", mid_res["invalidated_axes"])
            elf_path.write_bytes(bytes(flipped))

            # 2. Full 4-stage revalidation also catches it with executable_bytes axis.
            full_res = revalidate_seastar_pilot_chain(
                chain,
                target=ws["target"],
                source_evidence=ws["source_evidence"],
                preservation_summary=ws["preservation_summary"],
                codegen_bridge=ws["codegen_bridge"],
                boundary_report=ws["boundary_report"],
                boundary_revalidation=ws["boundary_revalidation"],
                executable_path=elf_path,
            )
            self.assertFalse(full_res["valid"])
            self.assertIn("executable_bytes", full_res["invalidated_axes"])

            # 3. Direct composition against the mutated binary raises VerificationError.
            with self.assertRaises(VerificationError):
                compose_seastar_pilot_chain(
                    target=ws["target"],
                    source_evidence=ws["source_evidence"],
                    boundary_report=ws["boundary_report"],
                    executable_path=elf_path,
                )

            # 4. Symlinked executable and non-ELF file also fail with executable_bytes.
            elf_path.write_bytes(original_bytes)
            sym = root / "sym.elf"
            sym.symlink_to(elf_path)
            sym_res = revalidate_seastar_pilot_chain(chain, target=ws["target"], executable_path=sym)
            self.assertFalse(sym_res["valid"])
            self.assertIn("executable_bytes", sym_res["invalidated_axes"])

            non_elf = root / "not_elf.bin"
            non_elf.write_bytes(b"PLAIN_TEXT_NOT_ELF")
            non_elf_res = revalidate_seastar_pilot_chain(chain, target=ws["target"], executable_path=non_elf)
            self.assertFalse(non_elf_res["valid"])
            self.assertIn("executable_bytes", non_elf_res["invalidated_axes"])

            # Restored original ELF validates cleanly again.
            ok_res = revalidate_seastar_pilot_chain(chain, target=ws["target"], executable_path=elf_path)
            self.assertTrue(ok_res["valid"])
            self.assertEqual(ok_res["invalidated_axes"], [])

    def test_on_disk_mutations_to_link_input_model_and_runtime_invalidate_exact_axes(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            ws = _build_four_stage_workspace(root / "ws")
            chain = compose_seastar_pilot_chain(
                target=ws["target"],
                source_evidence=ws["source_evidence"],
                preservation_summary=ws["preservation_summary"],
                codegen_bridge=ws["codegen_bridge"],
                boundary_report=ws["boundary_report"],
                boundary_revalidation=ws["boundary_revalidation"],
                executable_path=ws["executable_path"],
            )

            disk_cases = (
                ("build_link_inputs", ws["gate_obj"], b"ELF-OBJECT-GATE-MUTATED"),
                ("models", ws["linux_model"], b"-- mutated Linux syscall model\n"),
                ("runtime_abi", ws["runtime_so"], b"glibc-runtime-2.40-mutated"),
            )
            for expected_axis, file_path, new_bytes in disk_cases:
                with self.subTest(axis=expected_axis):
                    orig = file_path.read_bytes()
                    try:
                        file_path.write_bytes(new_bytes)
                        res_disk = revalidate_seastar_pilot_chain(chain, target=ws["target"])
                        self.assertFalse(res_disk["valid"])
                        self.assertIn(expected_axis, res_disk["invalidated_axes"])

                        res_full = revalidate_seastar_pilot_chain(
                            chain,
                            target=ws["target"],
                            boundary_report=ws["boundary_report"],
                            boundary_revalidation=ws["boundary_revalidation"],
                        )
                        self.assertFalse(res_full["valid"])
                        self.assertIn(expected_axis, res_full["invalidated_axes"])
                    finally:
                        file_path.write_bytes(orig)

            self.assertTrue(revalidate_seastar_pilot_chain(chain, target=ws["target"])["valid"])

    def test_all_ten_required_invalidation_axes_are_precisely_attributed(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            shared_elf, _ = _compile_gate_pilot_elf(root / "shared_bin")
            alt_elf = root / "alt_bin/alt_gate"
            alt_elf.parent.mkdir(parents=True)
            alt_bytes = bytearray(shared_elf.read_bytes())
            alt_bytes[-1] ^= 0x55
            alt_elf.write_bytes(bytes(alt_bytes))

            base_ws = _build_four_stage_workspace(root / "base", elf_path=shared_elf, with_certificate=True)
            base_chain = compose_seastar_pilot_chain(
                target=base_ws["target"],
                source_evidence=base_ws["source_evidence"],
                preservation_summary=base_ws["preservation_summary"],
                codegen_bridge=base_ws["codegen_bridge"],
                boundary_report=base_ws["boundary_report"],
                boundary_revalidation=base_ws["boundary_revalidation"],
                executable_path=shared_elf,
            )

            mutation_cases = (
                ("source", {"source_revision": REV_MUTATED}),
                ("source", {"source_fp": FP_ALT}),
                ("source", {"source_dirty": True}),
                ("contract", {"contract_fp": FP_ALT}),
                ("dependencies", {"dep_fp": FP_ALT}),
                ("models", {"pres_semantics": PRES_SCALAR_SEMANTICS}),
                ("toolchain", {"toolchain": {"clang_version": "22.0.0", "rattle_revision": "3237c1496bb7566637d2bacf51c67d8c984d4e56"}}),
                ("profile", {"profile_fp": FP_ALT}),
                ("profile", {"profile_definitions": {"c++23-dev": ["-std=c++23", "-O3"]}}),
                ("optimization_flags", {"presets": ("dev",)}),
                ("optimization_flags", {"pres_compiler_flags": {"ctx0": ["-std=c++23", "-O0"]}}),
                ("build_link_inputs", {"build_input_bytes": b"std-rattle-body-v2-mutated"}),
                ("build_link_inputs", {"link_order_reversed": True}),
                ("runtime_abi", {"abi": LINUX_X86_64_SYSV_NO_RED_ZONE_ABI}),
                ("runtime_abi", {"runtime_version": "2.40"}),
                ("executable_bytes", {"elf_path": alt_elf}),
            )
            observed_axes = set()
            for idx, (expected_axis, overrides) in enumerate(mutation_cases):
                with self.subTest(case=idx, expected_axis=expected_axis):
                    kw = {"elf_path": shared_elf, "with_certificate": True, **overrides}
                    mut_ws = _build_four_stage_workspace(root / f"mut_{idx}", **kw)
                    res = revalidate_seastar_pilot_chain(
                        base_chain,
                        target=mut_ws["target"],
                        source_evidence=mut_ws["source_evidence"],
                        preservation_summary=mut_ws["preservation_summary"],
                        codegen_bridge=mut_ws["codegen_bridge"],
                        boundary_report=mut_ws["boundary_report"],
                        boundary_revalidation=mut_ws["boundary_revalidation"],
                        executable_path=mut_ws["executable_path"],
                    )
                    self.assertFalse(res["valid"])
                    self.assertIn(expected_axis, res["invalidated_axes"], f"got {res['invalidated_axes']}")
                    observed_axes.add(expected_axis)

            # Confirm every canonical axis declared in SEASTAR_PILOT_INVALIDATION_AXES was exercised!
            self.assertEqual(observed_axes, set(SEASTAR_PILOT_INVALIDATION_AXES))

            # Mutating ONLY Stage 1 contract_fingerprint (leaving Stage 2/3 stale) returns
            # structured invalidation with "contract" rather than crashing.
            mut_stage1_only = copy.deepcopy(base_ws["source_evidence"])
            mut_stage1_only["contract_fingerprint"] = FP_ALT
            partial_res = revalidate_seastar_pilot_chain(
                base_chain,
                target=base_ws["target"],
                source_evidence=mut_stage1_only,
                preservation_summary=base_ws["preservation_summary"],
                codegen_bridge=base_ws["codegen_bridge"],
                boundary_report=base_ws["boundary_report"],
                executable_path=shared_elf,
            )
            self.assertFalse(partial_res["valid"])
            self.assertIn("contract", partial_res["invalidated_axes"])

            # Mutating certificate compiler model file on disk invalidates via #16 bridge revalidation!
            cert_model = base_ws["cert_model_files"]["dev"]
            orig_cert_model = cert_model.read_text()
            try:
                cert_model.write_text("-- mutated compiler model v2\n")
                cert_res = revalidate_seastar_pilot_chain(
                    base_chain,
                    target=base_ws["target"],
                    codegen_bridge=base_ws["codegen_bridge"],
                    codegen_bridge_revalidation=base_ws["codegen_bridge_revalidation"],
                )
                self.assertFalse(cert_res["valid"])
                self.assertIn("models", cert_res["invalidated_axes"])
            finally:
                cert_model.write_text(orig_cert_model)

            # Mutating pinned Rattle compiler binary on disk invalidates with "toolchain" axis!
            rattle_copy = Path(base_ws["codegen_report"]["configurations"][0]["tools"]["binaries"]["rattle"]["file"])
            orig_rattle = rattle_copy.read_bytes()
            try:
                rattle_copy.write_bytes(b"rattle-binary-mutated")
                tool_res = revalidate_seastar_pilot_chain(
                    base_chain,
                    target=base_ws["target"],
                    codegen_bridge=base_ws["codegen_bridge"],
                    codegen_bridge_revalidation=base_ws["codegen_bridge_revalidation"],
                )
                self.assertFalse(tool_res["valid"])
                self.assertIn("toolchain", tool_res["invalidated_axes"])
            finally:
                rattle_copy.write_bytes(orig_rattle)

            # Mutating constructive seplogic isolation fingerprint invalidates with "models" axis,
            # and a global_rejection on a constructive-isolated Program check fails closed.
            def _bridge_with_iso(bridge, iso_fp, *, kernel_exit=0, global_rejection=False):
                updated = copy.deepcopy(bridge)
                for pinfo in updated["presets"].values():
                    pinfo["program"] = {
                        "reused_from": None,
                        "kernel_exit": kernel_exit,
                        "global_rejection": global_rejection,
                        "checked_items": 46461,
                        "inputs_fingerprint": FP_SRC,
                        "raw_log_sha256": FP_SRC,
                        "constructive_isolation_fingerprint": iso_fp,
                    }
                updated["bridge_fingerprint"] = digest({k: v for k, v in updated.items() if k != "bridge_fingerprint"})
                return updated

            iso_bridge1 = _bridge_with_iso(base_ws["codegen_bridge"], FP_SRC)
            iso_chain = compose_seastar_pilot_chain(
                target=base_ws["target"],
                source_evidence=base_ws["source_evidence"],
                preservation_summary=base_ws["preservation_summary"],
                codegen_bridge=iso_bridge1,
                boundary_report=base_ws["boundary_report"],
                executable_path=shared_elf,
            )
            iso_bridge2 = _bridge_with_iso(base_ws["codegen_bridge"], FP_ALT)
            iso_res = revalidate_seastar_pilot_chain(
                iso_chain,
                target=base_ws["target"],
                source_evidence=base_ws["source_evidence"],
                preservation_summary=base_ws["preservation_summary"],
                codegen_bridge=iso_bridge2,
                boundary_report=base_ws["boundary_report"],
                executable_path=shared_elf,
            )
            self.assertFalse(iso_res["valid"])
            self.assertIn("models", iso_res["invalidated_axes"])

            bad_iso_bridge = _bridge_with_iso(base_ws["codegen_bridge"], FP_SRC, kernel_exit=1, global_rejection=True)
            with self.assertRaisesRegex(VerificationError, "failed global axiom guard"):
                compose_seastar_pilot_chain(
                    target=base_ws["target"],
                    source_evidence=base_ws["source_evidence"],
                    preservation_summary=base_ws["preservation_summary"],
                    codegen_bridge=bad_iso_bridge,
                    boundary_report=base_ws["boundary_report"],
                    executable_path=shared_elf,
                )

            # Finding 4 negative controls: fail-closed even when constructive_isolation_fingerprint is None,
            # and reject malformed non-64-hex constructive_isolation_fingerprint values!
            bad_none_iso = _bridge_with_iso(base_ws["codegen_bridge"], None, kernel_exit=1, global_rejection=True)
            with self.assertRaisesRegex(VerificationError, "failed global axiom guard"):
                compose_seastar_pilot_chain(
                    target=base_ws["target"],
                    source_evidence=base_ws["source_evidence"],
                    preservation_summary=base_ws["preservation_summary"],
                    codegen_bridge=bad_none_iso,
                    boundary_report=base_ws["boundary_report"],
                    executable_path=shared_elf,
                )
            bad_fp_iso = _bridge_with_iso(base_ws["codegen_bridge"], "not-a-sha256", kernel_exit=0, global_rejection=False)
            with self.assertRaisesRegex(VerificationError, "malformed constructive_isolation_fingerprint"):
                compose_seastar_pilot_chain(
                    target=base_ws["target"],
                    source_evidence=base_ws["source_evidence"],
                    preservation_summary=base_ws["preservation_summary"],
                    codegen_bridge=bad_fp_iso,
                    boundary_report=base_ws["boundary_report"],
                    executable_path=shared_elf,
                )

            # Also verify connect_preservation_to_codegen rejects (kernel_exit=1, global_rejection=True,
            # constructive_isolation=None) and malformed constructive_isolation directly in bridge.py!
            from cpp_contracts.executable.codegen.actions import BackendError
            for bad_prog in (
                {"inputs": {}, "result": {"outcome": "unproved", "kernel_exit": 1, "global_rejection": True}},
                {"inputs": {}, "constructive_isolation": "not-a-dict",
                 "result": {"outcome": "unproved", "kernel_exit": 0, "global_rejection": False}},
                {"inputs": {}, "constructive_isolation": {"isolation_fingerprint": "not-a-sha256"},
                 "result": {"outcome": "unproved", "kernel_exit": 0, "global_rejection": False}},
            ):
                bad_cg = copy.deepcopy(base_ws["codegen_report"])
                bad_cg["configurations"][0]["profiles"][0]["functions"][0]["backend"]["program"] = bad_prog
                with patch("cpp_contracts.executable.codegen.check.require_current_artifacts", return_value=True):
                    with self.assertRaises(BackendError):
                        connect_preservation_to_codegen(
                            base_ws["preservation_report"],
                            bad_cg,
                            profile_id=base_ws["target"].profile_id,
                            target_id=base_ws["target"].target_id,
                            expected_presets=("dev", "o3"),
                        )

            # User assembly boundary explicitly marked unsupported propagates to chain outcome.
            asm_bounds = _conditional_four_boundaries()
            asm_bounds["assembly"] = BoundaryClassification(
                category="assembly",
                status="unsupported",
                treatment="user inline assembly unsupported in closed generated-Rattle route",
                reason="unmodeled user inline assembly in pilot binary",
            )
            asm_ws = _build_four_stage_workspace(root / "asm_unsup", elf_path=shared_elf, boundaries=asm_bounds)
            asm_chain = compose_seastar_pilot_chain(
                target=asm_ws["target"],
                source_evidence=asm_ws["source_evidence"],
                preservation_summary=asm_ws["preservation_summary"],
                codegen_bridge=asm_ws["codegen_bridge"],
                boundary_report=asm_ws["boundary_report"],
                executable_path=shared_elf,
            )
            self.assertEqual(asm_chain["executable_outcome"], "unsupported")
            self.assertIn("abi_linking_unsupported_boundaries", asm_chain["unsupported_boundaries"])


class NegativeFixtureAndNonPromotionTests(unittest.TestCase):
    def test_source_proved_alone_never_promotes_to_executable_proved(self):
        with tempfile.TemporaryDirectory() as tmp:
            ws = _build_four_stage_workspace(Path(tmp) / "ws", source_outcome="proved")
            # Stage 1 ONLY (no Stage 2, 3, 4, no executable)
            source_only = compose_seastar_pilot_chain(
                target=ws["target"],
                source_evidence=ws["source_evidence"],
            )
            self.assertEqual(source_only["source_outcome"], "proved")
            self.assertEqual(source_only["executable_outcome"], "unproved")
            self.assertIs(source_only["unconditional_proved"], False)
            self.assertIsNone(source_only["executable_artifact"])
            self.assertFalse(source_only["stages"]["preservation"]["present"])
            self.assertFalse(source_only["stages"]["codegen"]["present"])
            self.assertFalse(source_only["stages"]["abi_linking"]["present"])
            self.assertEqual(source_only["progress"]["outcome"], "unproved")
            self.assertIs(source_only["progress"]["discharged_by_safety"], False)
            self.assertTrue(any("source-level proved evidence alone" in line for line in source_only["limitations"]))

            # Stage 1 + Stage 2 ONLY still cannot claim executable proved
            stage12 = compose_seastar_pilot_chain(
                target=ws["target"],
                source_evidence=ws["source_evidence"],
                preservation_summary=ws["preservation_summary"],
            )
            self.assertEqual(stage12["executable_outcome"], "unproved")
            self.assertIs(stage12["unconditional_proved"], False)

    def test_source_violated_and_tool_error_propagate_honestly(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            violated_ws = _build_four_stage_workspace(root / "viol", source_outcome="violated")
            violated_chain = compose_seastar_pilot_chain(
                target=violated_ws["target"],
                source_evidence=violated_ws["source_evidence"],
                preservation_summary=violated_ws["preservation_summary"],
            )
            self.assertEqual(violated_chain["executable_outcome"], "violated")

            err_ws = _build_four_stage_workspace(root / "err", source_outcome="tool-error")
            err_chain = compose_seastar_pilot_chain(
                target=err_ws["target"],
                source_evidence=err_ws["source_evidence"],
                preservation_summary=err_ws["preservation_summary"],
            )
            self.assertEqual(err_chain["executable_outcome"], "tool-error")

    def test_unproved_internal_function_and_unknown_external_never_become_trusted(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            # 1. Unproved internal function stays in unproved_internal_functions, never trusted.
            ws_unproved = _build_four_stage_workspace(root / "unproved_int", include_unproved_internal=True)
            chain_u = compose_seastar_pilot_chain(
                target=ws_unproved["target"],
                source_evidence=ws_unproved["source_evidence"],
                preservation_summary=ws_unproved["preservation_summary"],
                codegen_bridge=ws_unproved["codegen_bridge"],
                boundary_report=ws_unproved["boundary_report"],
                executable_path=ws_unproved["executable_path"],
            )
            self.assertEqual(chain_u["executable_outcome"], "unproved")
            abi_stage = chain_u["stages"]["abi_linking"]
            self.assertEqual(abi_stage["composition_status"], "incomplete")
            self.assertEqual(len(abi_stage["unproved_internal_functions"]), 1)
            self.assertEqual(abi_stage["unproved_internal_functions"][0]["symbol"], "seastar_pilot_gate_try_enter")
            trusted_syms = {item["symbol"] for item in abi_stage["trusted_external_components"]}
            self.assertNotIn("seastar_pilot_gate_try_enter", trusted_syms)

            # 2. Unknown external interface stays in unresolved_dependencies, never silently trusted.
            ws_unresolved = _build_four_stage_workspace(root / "unresolved_ext", include_unresolved_import=True)
            chain_x = compose_seastar_pilot_chain(
                target=ws_unresolved["target"],
                source_evidence=ws_unresolved["source_evidence"],
                preservation_summary=ws_unresolved["preservation_summary"],
                codegen_bridge=ws_unresolved["codegen_bridge"],
                boundary_report=ws_unresolved["boundary_report"],
                executable_path=ws_unresolved["executable_path"],
            )
            self.assertEqual(chain_x["executable_outcome"], "unproved")
            abi_x = chain_x["stages"]["abi_linking"]
            self.assertEqual(abi_x["composition_status"], "incomplete")
            unresolved_syms = {item["symbol"] for item in abi_x["unresolved_dependencies"]}
            self.assertIn("unknown_external_hook", unresolved_syms)
            trusted_syms_x = {item["symbol"] for item in abi_x["trusted_external_components"]}
            self.assertNotIn("unknown_external_hook", trusted_syms_x)

    def test_unsupported_boundaries_fallback_unwinding_foreign_and_missing_callee_propagate(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)

            # 1. Default closed boundaries (unwinding & assembly unsupported) -> executable_outcome == "unsupported".
            ws_closed = _build_four_stage_workspace(
                root / "closed",
                boundaries=default_closed_boundaries(),
                allow_dynamic_elf=True,
            )
            chain_closed = compose_seastar_pilot_chain(
                target=ws_closed["target"],
                source_evidence=ws_closed["source_evidence"],
                preservation_summary=ws_closed["preservation_summary"],
                codegen_bridge=ws_closed["codegen_bridge"],
                boundary_report=ws_closed["boundary_report"],
                executable_path=ws_closed["executable_path"],
            )
            self.assertEqual(chain_closed["executable_outcome"], "unsupported")
            self.assertEqual(chain_closed["boundary_statuses"]["unwinding"]["status"], "unsupported")
            self.assertEqual(chain_closed["boundary_statuses"]["assembly"]["status"], "unsupported")
            self.assertIn("abi_linking_unsupported_boundaries", chain_closed["unsupported_boundaries"])

            # 2. Foreign-object boundary -> executable_outcome == "unsupported".
            ws_foreign = _build_four_stage_workspace(root / "foreign", include_foreign_object=True)
            chain_foreign = compose_seastar_pilot_chain(
                target=ws_foreign["target"],
                source_evidence=ws_foreign["source_evidence"],
                preservation_summary=ws_foreign["preservation_summary"],
                codegen_bridge=ws_foreign["codegen_bridge"],
                boundary_report=ws_foreign["boundary_report"],
                executable_path=ws_foreign["executable_path"],
            )
            self.assertEqual(chain_foreign["executable_outcome"], "unsupported")
            self.assertTrue(any("foreign-object" in r for r in chain_foreign["stages"]["abi_linking"]["blocking_reasons"]))

            # 3. Backend generator declines (--notes diagnostics) -> unsupported_observed propagates.
            ws_notes = _build_four_stage_workspace(root / "notes", backend_notes_diagnostics=2)
            chain_notes = compose_seastar_pilot_chain(
                target=ws_notes["target"],
                source_evidence=ws_notes["source_evidence"],
                preservation_summary=ws_notes["preservation_summary"],
                codegen_bridge=ws_notes["codegen_bridge"],
                boundary_report=ws_notes["boundary_report"],
                executable_path=ws_notes["executable_path"],
            )
            self.assertEqual(chain_notes["executable_outcome"], "unsupported")
            self.assertIn("codegen_unsupported_observed", chain_notes["unsupported_boundaries"])
            self.assertTrue(chain_notes["stages"]["codegen"]["unsupported_observed"])

            # 4. Missing callee dependency propagates via #15 propagate_to_claim -> unsupported.
            ws_dep = _build_four_stage_workspace(root / "missing_dep", source_dependencies=(MISSING_CALLEE_ID,))
            chain_dep = compose_seastar_pilot_chain(
                target=ws_dep["target"],
                source_evidence=ws_dep["source_evidence"],
                preservation_summary=ws_dep["preservation_summary"],
            )
            self.assertEqual(chain_dep["executable_outcome"], "unsupported")
            self.assertEqual(chain_dep["stages"]["preservation"]["status"], "unsupported")
            self.assertIn("preservation_unsupported_constructs", chain_dep["unsupported_boundaries"])
            self.assertEqual(chain_dep["stages"]["preservation"]["unsupported_constructs"][0]["target_id"], MISSING_CALLEE_ID)

            # 5. Dynamic ELF binary rejected as unsupported when allow_dynamic_elf=False (closed Rattle route).
            if shutil.which("clang++"):
                ws_dyn = _build_four_stage_workspace(root / "dyn_disallowed", allow_dynamic_elf=False)
                chain_dyn = compose_seastar_pilot_chain(
                    target=ws_dyn["target"],
                    source_evidence=ws_dyn["source_evidence"],
                    preservation_summary=ws_dyn["preservation_summary"],
                    codegen_bridge=ws_dyn["codegen_bridge"],
                    boundary_report=ws_dyn["boundary_report"],
                    executable_path=ws_dyn["executable_path"],
                )
                self.assertEqual(chain_dyn["executable_outcome"], "unsupported")
                self.assertTrue(any("dynamic" in r for r in chain_dyn["stages"]["abi_linking"]["blocking_reasons"]))

            # 6. Executable stack ELF rejected as unsupported boundary.
            exec_stack_elf = root / "exec_stack.elf"
            exec_stack_elf.write_bytes(_synthetic_elf64(executable_stack=True))
            ws_xstack = _build_four_stage_workspace(
                root / "xstack",
                elf_path=exec_stack_elf,
                abi=RATTLE_X86_64_LINUX_ABI,
                require_sysv_abi=False,
                allow_dynamic_elf=False,
            )
            chain_xstack = compose_seastar_pilot_chain(
                target=ws_xstack["target"],
                source_evidence=ws_xstack["source_evidence"],
                preservation_summary=ws_xstack["preservation_summary"],
                codegen_bridge=ws_xstack["codegen_bridge"],
                boundary_report=ws_xstack["boundary_report"],
                executable_path=exec_stack_elf,
            )
            self.assertEqual(chain_xstack["executable_outcome"], "unsupported")
            self.assertTrue(chain_xstack["executable_artifact"]["elf_boundaries"]["executable_stack"])

    def test_tampered_chain_dirty_source_and_fallback_bridge_are_rejected(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            ws = _build_four_stage_workspace(root / "ws")
            chain = compose_seastar_pilot_chain(
                target=ws["target"],
                source_evidence=ws["source_evidence"],
                preservation_summary=ws["preservation_summary"],
                codegen_bridge=ws["codegen_bridge"],
                boundary_report=ws["boundary_report"],
                executable_path=ws["executable_path"],
            )

            # Forged & rehashed chains promoting outcome, discharging progress, or clearing pending_edges fail!
            for label, mutator in (
                ("promote-proved", lambda c: c.update(executable_outcome="proved", outcome="proved")),
                ("unconditional-true", lambda c: c.update(unconditional_proved=True)),
                ("progress-discharged", lambda c: c["progress"].update(discharged_by_safety=True)),
                ("progress-proved", lambda c: c["progress"].update(outcome="proved")),
                ("empty-pending", lambda c: c.update(pending_edges=[])),
            ):
                with self.subTest(label=label):
                    forged = copy.deepcopy(chain)
                    mutator(forged)
                    forged["chain_fingerprint"] = digest({k: v for k, v in forged.items() if k != "chain_fingerprint"})
                    res = revalidate_seastar_pilot_chain(forged, target=ws["target"])
                    self.assertFalse(res["valid"])
                    self.assertIn("chain_tampering", res["invalidated_axes"])

            # Dirty source tree rejected under require_clean_revision=True
            dirty_ws = _build_four_stage_workspace(root / "dirty", source_dirty=True)
            with self.assertRaisesRegex(VerificationError, "dirty source tree"):
                compose_seastar_pilot_chain(
                    target=dirty_ws["target"],
                    source_evidence=dirty_ws["source_evidence"],
                    require_clean_revision=True,
                )
            dirty_chain = compose_seastar_pilot_chain(
                target=dirty_ws["target"],
                source_evidence=dirty_ws["source_evidence"],
                require_clean_revision=False,
            )
            clean_check = revalidate_seastar_pilot_chain(dirty_chain, target=dirty_ws["target"], require_clean_revision=True)
            self.assertFalse(clean_check["valid"])
            self.assertIn("source", clean_check["invalidated_axes"])

            # Codegen bridge with fallback=True (rehashed) is rejected fail-closed!
            bad_bridge = copy.deepcopy(ws["codegen_bridge"])
            bad_bridge["presets"]["dev"]["optimization_policy"]["fallback"] = True
            bad_bridge["bridge_fingerprint"] = digest({k: v for k, v in bad_bridge.items() if k != "bridge_fingerprint"})
            with self.assertRaisesRegex(VerificationError, "optimization_policy"):
                compose_seastar_pilot_chain(
                    target=ws["target"],
                    source_evidence=ws["source_evidence"],
                    preservation_summary=ws["preservation_summary"],
                    codegen_bridge=bad_bridge,
                )

            # Implementation identity drift invalidates chain with implementation axis.
            with patch("cpp_contracts.executable.pilot.evidence_chain.implementation_identity",
                       return_value={"fingerprint": "0" * 64}):
                drift_res = revalidate_seastar_pilot_chain(chain, target=ws["target"])
                self.assertFalse(drift_res["valid"])
                self.assertIn("implementation", drift_res["invalidated_axes"])


class CrossStageJoinMismatchTests(unittest.TestCase):
    def test_cross_stage_mismatches_and_tampered_stage_reports_are_rejected(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            ws = _build_four_stage_workspace(root / "base")
            ws_other_target = _build_four_stage_workspace(
                root / "other_target",
                target=Target("c++23-dev", OTHER_TARGET_ID, "stateful-pilot"),
            )
            ws_other_rev = _build_four_stage_workspace(root / "other_rev", source_revision=REV_MUTATED)
            ws_other_contract = _build_four_stage_workspace(root / "other_contract", contract_fp=FP_ALT)
            ws_other_ir = _build_four_stage_workspace(root / "other_ir", ir_fp=FP_ALT)
            ws_other_profile = _build_four_stage_workspace(root / "other_profile", profile_fp=FP_ALT)
            ws_other_dep = _build_four_stage_workspace(root / "other_dep", dep_fp=FP_ALT)

            other_elf = root / "mismatch.elf"
            other_elf.write_bytes(_synthetic_elf64(marker=b"\xb8\x2a\x00\x00\x00\xc3"))

            mismatch_cases = (
                ("stage2-target-mismatch", {
                    "source_evidence": ws["source_evidence"],
                    "preservation_summary": ws_other_target["preservation_summary"],
                }, "lacks unique entry"),
                ("stage2-contract-mismatch", {
                    "source_evidence": ws["source_evidence"],
                    "preservation_summary": ws_other_contract["preservation_summary"],
                }, "contract_fingerprint"),
                ("stage2-ir-mismatch", {
                    "source_evidence": ws["source_evidence"],
                    "preservation_summary": ws_other_ir["preservation_summary"],
                }, "ir_fingerprint"),
                ("stage2-profile-mismatch", {
                    "source_evidence": ws["source_evidence"],
                    "preservation_summary": ws_other_profile["preservation_summary"],
                }, "profile_input_fingerprint"),
                ("stage2-dependency-mismatch", {
                    "source_evidence": ws["source_evidence"],
                    "preservation_summary": ws_other_dep["preservation_summary"],
                }, "dependency_fingerprint"),
                ("stage3-target-mismatch", {
                    "source_evidence": ws["source_evidence"],
                    "codegen_bridge": ws_other_target["codegen_bridge"],
                }, "target_id"),
                ("stage3-revision-mismatch", {
                    "source_evidence": ws["source_evidence"],
                    "codegen_bridge": ws_other_rev["codegen_bridge"],
                }, "source_revision"),
                ("stage3-contract-mismatch", {
                    "source_evidence": ws["source_evidence"],
                    "codegen_bridge": ws_other_contract["codegen_bridge"],
                }, "contract_fingerprint"),
                ("stage3-ir-mismatch", {
                    "source_evidence": ws["source_evidence"],
                    "codegen_bridge": ws_other_ir["codegen_bridge"],
                }, "ir_fingerprint"),
                ("stage3-profile-mismatch", {
                    "source_evidence": ws["source_evidence"],
                    "codegen_bridge": ws_other_profile["codegen_bridge"],
                }, "profile_input_fingerprint"),
                ("stage3-elf-vs-published-mismatch", {
                    "source_evidence": ws["source_evidence"],
                    "codegen_bridge": ws["codegen_bridge"],
                    "executable_path": other_elf,
                }, "ELF digest mismatch"),
                ("stage4-elf-vs-published-mismatch", {
                    "source_evidence": ws["source_evidence"],
                    "boundary_report": ws["boundary_report"],
                    "executable_path": other_elf,
                }, "ELF digest mismatch"),
            )
            for label, kwargs, pattern in mismatch_cases:
                with self.subTest(label=label):
                    with self.assertRaisesRegex(VerificationError, pattern):
                        compose_seastar_pilot_chain(target=ws["target"], **kwargs)

            # Tampered Stage 2 preservation_summary fingerprint rejected
            bad_s2 = copy.deepcopy(ws["preservation_summary"])
            bad_s2["outcome"] = "tool-error"
            with self.assertRaisesRegex(VerificationError, "fingerprint"):
                compose_seastar_pilot_chain(
                    target=ws["target"],
                    source_evidence=ws["source_evidence"],
                    preservation_summary=bad_s2,
                )

            # Tampered Stage 3 codegen_bridge fingerprint rejected
            bad_s3 = copy.deepcopy(ws["codegen_bridge"])
            bad_s3["correspondence_status"] = "forged"
            with self.assertRaisesRegex(VerificationError, "fingerprint"):
                compose_seastar_pilot_chain(
                    target=ws["target"],
                    source_evidence=ws["source_evidence"],
                    codegen_bridge=bad_s3,
                )

            # Tampered Stage 4 boundary_report fingerprint rejected
            bad_s4 = copy.deepcopy(ws["boundary_report"])
            bad_s4["outcome"] = "conditional"
            bad_s4["blocking_reasons"] = ["tampered"]
            with self.assertRaisesRegex(VerificationError, "report_fingerprint"):
                compose_seastar_pilot_chain(
                    target=ws["target"],
                    source_evidence=ws["source_evidence"],
                    boundary_report=bad_s4,
                )

            # Stage 3 vs Stage 2 semantics mismatch rejected
            ws_scalar_pres = _build_four_stage_workspace(root / "scalar_pres", pres_semantics=PRES_SCALAR_SEMANTICS)
            with self.assertRaisesRegex(VerificationError, "semantics"):
                compose_seastar_pilot_chain(
                    target=ws["target"],
                    source_evidence=ws["source_evidence"],
                    preservation_summary=ws_scalar_pres["preservation_summary"],
                    codegen_bridge=ws["codegen_bridge"],
                )


if __name__ == "__main__":
    unittest.main()
