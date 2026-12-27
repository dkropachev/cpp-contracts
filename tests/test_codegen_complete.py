"""Comprehensive Issue #16 tests: preservation-to-codegen bridge, negative fixtures,
explicit transformation/trust/assumption reporting, and multi-axis invalidation.

Runs cleanly in source-regressions with zero skipped tests and no external
Bazel/Rattle Docker dependency.
"""

import copy
import hashlib
import json
from pathlib import Path
import struct
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

from cpp_contracts.executable.codegen import (
    CONDITIONAL_ASSUMPTIONS,
    SUPPORTED_TRANSFORMATIONS,
    TRUSTED_BACKEND_COMPONENTS,
    UNSUPPORTED_TRANSFORMATIONS,
    EntryConfig,
    bridge,
    check,
    connect_preservation_to_codegen,
    extract_optimization_flags,
    invalidation_axes,
    kernel_cache_closure,
    prepare_compilation_certificate,
    reify_elf,
    require_current_artifacts,
    require_current_bridge,
    require_current_certificate,
)
from cpp_contracts.executable.codegen.actions import (
    BackendError,
    input_snapshot,
    mir_arguments,
    notes_arguments,
    sha256,
    verdict_action,
)
from cpp_contracts.executable.codegen.certificate import CERTIFICATE_ROOTS
from cpp_contracts.executable.codegen.check import _notes_summary, implementation_identity
from cpp_contracts.executable.codegen.observation import (
    PENDING as OBS_PENDING,
    ROOTS as OBS_ROOTS,
    SCOPE as OBS_SCOPE,
    _goal as obs_goal,
    _inputs as obs_inputs,
    _models as obs_models,
)
from cpp_contracts.executable.codegen.program import (
    _command as program_command, _statement as program_statement, require_current_program,
)
from cpp_contracts.executable.codegen.theorem import verdict_mir
from cpp_contracts.executable.codegen.transcript import _GLOBAL, kernel_observations
from cpp_contracts.executable.encoding import checksum
from cpp_contracts.inventory.extract import digest
from cpp_contracts.verification.backend import BackendConfig, backend_identity
from cpp_contracts.verification.check import snapshot


TARGET_ID = "a" * 64
PROFILE_ID = "c++23-dev"


def _fnv_main(crate="checked"):
    identifier = 0xCBF29CE484222325
    for byte in crate.encode() + b"\xffmain\xff":
        identifier = ((identifier ^ byte) * 0x100000001B3) % (1 << 64)
    return identifier


MAIN_ID = _fnv_main("checked")


def _word(value, size=8):
    return value.to_bytes(size, "little")


def _compact(value):
    return bytes([value]) if value < 255 else b"\xff" + _word(value, 4)


def _text(value):
    raw = value.encode("utf-8")
    return _compact(len(raw)) + raw


def _packed(payload):
    return _word(len(payload), 4) + payload


def _named(identifier, name, payload=b"\x00"):
    return _word(identifier) + _text(name) + _packed(payload)


def _counted(*items):
    return _compact(len(items)) + b"".join(items)


def _sealed(payload):
    return payload + checksum(payload)


def _theorem_layer(crate, unit, *, boundaries=b"\x00\x00\x00"):
    return (
        _text(crate)
        + unit
        + bytes([0])               # no definitions
        + _word(0, 4)              # zero flag word
        + bytes([0, 0, 0])         # empty strings, headers, named
        + _packed(b"")             # empty packed body
        + bytes([0])               # no typed_depth
        + _word(64, 4)             # type_depth = 64
        + bytes([0, 0, 0])         # empty leveled
        + bytes([0, 0, 0, 0, 0])   # empty used, items, sliced=False, linked, lower=None
        + boundaries               # assembly, inherited, foreign
    )


def _theorem_proof(*layers, compiler="0.1.0-rattle", logic=b"std test"):
    body = (
        bytes(6)                   # 6 StoredInputs tables
        + bytes([0, 0])            # strings, StoredIds
        + _compact(len(layers) - 1)
        + b"".join(layers)
        + _packed(b"")             # shared interface records
        + _text("iface")           # interface prefix matching tail
    )
    versions = bytes(2)
    header = (
        f"rattle {compiler} proof\n".encode("ascii")
        + _word(10)
        + versions
        + checksum(versions)
        + logic
        + b"\x00"
        + _sealed(body)
    )
    tail = b"iface"
    return header + tail + _word(len(tail))


def _build_observable_elf(result_byte=42, *, pad_byte=0):
    """Build a valid ELF64/x86-64 static PIE matching reify_elf and _goal."""
    data = bytearray(4096)
    data[:7] = b"\x7fELF\x02\x01\x01"
    struct.pack_into("<HHIQQQIHHHHHH", data, 16, 3, 62, 1, 300, 64, 1024, 0, 64, 56, 1, 64, 3, 0)
    struct.pack_into("<IIQQQQQQ", data, 64, 1, 5, 0, 0, 0, 4096, 4096, 4096)
    # checked::main at offset 256: mov eax, imm32; ret
    data[256:262] = bytes([184, result_byte & 0xFF, 0, 0, 0, 195])
    # _start at offset 300 (30 bytes)
    data[300:330] = bytes([0x90] * 30)
    names = b"\x00checked::main\x00_start\x00"
    data[768:768 + len(names)] = names
    struct.pack_into("<IIQQQQIIQQ", data, 1088, 0, 3, 0, 0, 768, len(names), 0, 0, 1, 0)
    struct.pack_into("<IIQQQQIIQQ", data, 1152, 0, 2, 0, 0, 800, 48, 1, 0, 8, 24)
    struct.pack_into("<IBBHQQ", data, 800, 1, 2, 0, 1, 256, 6)
    struct.pack_into("<IBBHQQ", data, 824, 15, 2, 0, 1, 300, 30)
    data[-1] = pad_byte & 0xFF
    return bytes(data)


def _valid_observation_log():
    lines = ["kernel: new", "kernel: proved"]
    for name in OBS_ROOTS:
        lines += [
            f'"artifact_entry.{name}" : fixture',
            "-- it rests on 1 other items; items that took an answer from native code: 0; axioms: none",
        ]
    lines.append("passed")
    return "\n".join(lines) + "\n"


def _build_full_evidence_fixture(
    root: Path,
    *,
    compiler_version: str = "0.1.0-rattle",
    rattle_bytes: bytes = b"rattle-v1",
    antt_bytes: bytes = b"antt-v1",
    antt_core_bytes: bytes = b"antt-core-v1",
    bazel_bytes: bytes = b"bazel-v1",
    repo_revision: str = "deadbeef" * 5,
    source_fingerprint: str = "src-fp-1",
    contract_fingerprint: str = "contract-fp-1",
    ir_fingerprint: str = "ir-fp-1",
    profile_input_fingerprint: str = "prof-fp-1",
    ir_json_text: str = '{"ir": 1}\n',
    contracts_json_text: str = '{"contracts": 1}\n',
    entry_arg: int = 41,
    max_type_depth: int = 128,
    elf_pad_by_preset: dict | None = None,
    extra_verdict_args_by_preset: dict | None = None,
    notes_lines_by_preset: dict | None = None,
    backend_rules_salt: str = "rules-v1",
    backend_input_salt: bytes = b"backend-logic-v1",
    main_rt_salt: str = "",
    cert_model_salt: str = "model-v1",
    share_o3_program: bool = True,
    presets_to_build: tuple[str, ...] = ("dev", "o3"),
):
    """Build a complete, internally consistent preservation + dev/O3 codegen + certificate fixture."""
    root.mkdir(parents=True, exist_ok=True)
    elf_pad_by_preset = elf_pad_by_preset or {"dev": 1, "o3": 2}
    extra_verdict_args_by_preset = extra_verdict_args_by_preset or {}
    notes_lines_by_preset = notes_lines_by_preset or {}

    bins_dir = root / "bins"
    bins_dir.mkdir(exist_ok=True)
    rattle_bin = bins_dir / "rattle"
    antt_bin = bins_dir / "antt"
    antt_core_bin = bins_dir / "antt-core"
    bazel_bin = bins_dir / "bazel"
    rattle_bin.write_bytes(rattle_bytes)
    antt_bin.write_bytes(antt_bytes)
    antt_core_bin.write_bytes(antt_core_bytes)
    bazel_bin.write_bytes(bazel_bytes)

    antt_library = {"lib/std.antt": digest({"lib": "std-v1"})}
    pres_tools = {
        "revision": repo_revision,
        "library": dict(antt_library),
        "binaries": {
            "antt": {"file": str(antt_bin), "sha256": sha256(antt_bin)},
            "antt_core": {"file": str(antt_core_bin), "sha256": sha256(antt_core_bin)},
        },
        "environment_acceptance": "synthetic-test-tools",
    }

    # Shared x86-model directory for entry observations.
    model_root = root / "x86-model"
    for name in ("x86", "x86-user"):
        p = model_root / name / "antt"
        p.mkdir(parents=True, exist_ok=True)
        (p / "antt-project.json").write_text("{}\n")
        (p / "A.antt").write_text("-- x86 model\n")

    # Shared AnTT lib + compiler model mounts for certificate preparation.
    antt_root = root / "antt-root"
    for sub in ("lib", "lib/native"):
        (antt_root / sub).mkdir(parents=True, exist_ok=True)
    cert_model = root / "cert-model"
    cert_model.mkdir(exist_ok=True)
    (cert_model / "antt-project.json").write_text(json.dumps({"name": "synthetic_model", "salt": cert_model_salt}))

    # Shared verification binding fields (matching provenance()).
    base_binding = {
        "source_revision": "1234567890abcdef" * 2,
        "source_dirty": False,
        "target_id": TARGET_ID,
        "source_fingerprint": source_fingerprint,
        "dependency_fingerprint": "dep-fp-1",
        "ir_fingerprint": ir_fingerprint,
        "contract_fingerprint": contract_fingerprint,
        "contract": {"target_id": TARGET_ID, "status": "ready"},
        "type_contracts": [],
        "profile_id": PROFILE_ID,
        "profile_input_fingerprint": profile_input_fingerprint,
        "profile_definitions": {"c++23-dev": {"std": "c++23"}},
        "toolchain": {"clang": "19.0"},
        "extractor": {"version": "1"},
        "external_assumptions": [],
    }
    pres_verification_binding = {**base_binding, "tools": pres_tools}
    pres_verification_binding["fingerprint"] = digest(pres_verification_binding)

    # Preservation report + retained relation project/log.
    pres_dir = root / "ast-preservation"
    pres_proj = pres_dir / "rel-proj"
    (pres_proj / "src").mkdir(parents=True, exist_ok=True)
    (pres_proj / "antt-project.json").write_text('{"name":"preservation"}\n')
    (pres_proj / "inputs.json").write_text('{"required_theorems":["preservation.ast_to_ir"]}\n')
    (pres_proj / "src/Lib.antt").write_text("-- preservation obligation\n")
    pres_log = pres_proj / "antt-core.log"
    pres_log.write_text('"preservation.ast_to_ir" : ok\naxioms: none\n')
    pres_generated = {
        "antt-project.json": sha256(pres_proj / "antt-project.json"),
        "inputs.json": sha256(pres_proj / "inputs.json"),
        "src/Lib.antt": sha256(pres_proj / "src/Lib.antt"),
    }
    (pres_dir / "input-ir.json").write_text(ir_json_text)
    (pres_dir / "input-contracts.json").write_text(contracts_json_text)

    preservation_report = {
        "schema_version": 1,
        "kind": "preservation-development-assessment",
        "outcome": "unproved",
        "semantics": "cpp-contracts.ast-scalar.v1",
        "inputs_fingerprint": digest({"ir": ir_fingerprint, "contract": contract_fingerprint, "src": source_fingerprint}),
        "tools": pres_tools,
        "profiles": [{
            "id": PROFILE_ID,
            "status": "extracted",
            "functions": [{
                "target_id": TARGET_ID,
                "qualified_name": "demo::inc",
                "outcome": "unproved",
                "binding": {
                    "verification": pres_verification_binding,
                    "preservation": {"semantics": "cpp-contracts.ast-scalar.v1", "fingerprint": "pres-impl-1"},
                    "ast_observations": digest({"ast": source_fingerprint}),
                },
                "relations": [{
                    "status": "checked",
                    "context": "demo.cc",
                    "project": str(pres_proj),
                    "generated_inputs": pres_generated,
                    "checks": {
                        "both_kernels": {
                            "status": "checked",
                            "exit_code": 0,
                            "log": str(pres_log),
                            "log_sha256": sha256(pres_log),
                        },
                    },
                }],
            }],
        }],
        "trusted_bridges": ["Clang parsing/type checking and actual AST capture"],
        "external_assumptions": [],
    }
    pres_report_path = pres_dir / "report.json"
    pres_report_path.write_text(json.dumps(preservation_report, indent=2) + "\n")

    # Build dev & o3 codegen configurations + compilation certificates.
    configurations = []
    certificates = {}
    dev_program = None
    entry_cfg = EntryConfig((entry_arg,))
    entry_identity = {"generator": "cpp_contracts.executable.codegen.observable-scalar-v1", "arguments": [entry_arg]}
    entry_identity["fingerprint"] = digest(entry_identity)

    main_unit = _counted(_named(MAIN_ID, "checked::main")) + bytes(1)
    theorem_bytes = _theorem_proof(_theorem_layer("checked", main_unit), compiler=compiler_version)
    mir_bytes = _sealed(_word(max_type_depth, 4) + _word(MAIN_ID) + _counted(main_unit) + bytes(1))

    for preset in presets_to_build:
        preset_dir = root / preset
        preset_dir.mkdir(exist_ok=True)
        (preset_dir / "report.json").write_text(json.dumps({"preset": preset, "outcome": "unproved"}) + "\n")
        (preset_dir / "input-ir.json").write_text(ir_json_text)
        (preset_dir / "input-contracts.json").write_text(contracts_json_text)

        backend_cfg = BackendConfig(preset=preset, whole_program=preset == "o3", fallback=False)
        tools_identity = {
            "repository_revision": repo_revision,
            "repository_dirty": False,
            "proof_scope": "full",
            "backend": backend_identity(backend_cfg),
            "backend_rules": {"bazel/rules.bzl": digest({"rules": backend_rules_salt})},
            "antt_library": dict(antt_library),
            "binaries": {
                "antt": {"file": str(antt_bin), "sha256": sha256(antt_bin)},
                "antt-core": {"file": str(antt_core_bin), "sha256": sha256(antt_core_bin)},
                "rattle": {"file": str(rattle_bin), "sha256": sha256(rattle_bin)},
                "bazel": {"file": str(bazel_bin), "sha256": sha256(bazel_bin)},
            },
            "rust_toolchain": "1.88.0",
        }

        project = preset_dir / "project"
        for rel, text in (
            ("BUILD.bazel", f"rattle_binary(o3={preset == 'o3'})"),
            ("MODULE.bazel", "bazel_dep(name='rattle')"),
            ("antt/antt-project.json", "{}"),
            ("antt/src/Lib.antt", "-- source obligations\n"),
            ("specification/src/Lib.antt", "from cpp_contracts_checked.Scalar use source\n"),
            ("specification/src/Scalar.antt", "-- scalar\n"),
            ("specs/Lib.antt",
             f"from Rattle.checked.specs.Scalar use source\n\nabbrev pub entry_status : ℕ\nentry_status = (source {entry_arg}) % 256\n"),
            ("specs/Scalar.antt", "-- scalar\n"),
            ("src/main.rt", f"fn main() {{ /* {main_rt_salt} */ }}\n"),
        ):
            p = project / rel
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text(text)

        # Execution root with checked.theorem, checked_linux_logic, and compiler symlink/copy.
        exec_root = preset_dir / "execroot"
        (exec_root / "bazel-out/k8/bin").mkdir(parents=True, exist_ok=True)
        (exec_root / "bazel-out/k8/bin/checked.theorem").write_bytes(theorem_bytes)
        logic_dir = exec_root / "checked_linux_logic"
        logic_dir.mkdir(exist_ok=True)
        (logic_dir / "logic.bin").write_bytes(backend_input_salt)
        # Quoted-checked.oantt inside checked_linux_logic for Program.theorem statement check.
        q_item = {"name": "code", "private": False, "axiom": False, "kind": "def",
                  "kernel": {"def": "Quoted-checked.code"}}
        q_iface = json.dumps({"exports": [{"spelling": "code", "global": 0, "pub": True}], "globals": [q_item]})
        (logic_dir / "Quoted-checked.oantt").write_text(
            f"--@ module Quoted-checked\n--@ library Quoted-checked\n--@ interface {q_iface}\n"
        )
        # Compiler symlink inside execroot pointing to pinned rattle_bin.
        compiler_link = exec_root / "rattle"
        compiler_link.symlink_to(rattle_bin)

        verdict_args = [
            "rattle", "verdict", "--output", "bazel-out/k8/bin/checked.verdict",
            "--crate-name", "checked", "--checked-logic", "checked_linux_logic",
            "--no-fallback",
        ]
        if preset == "o3":
            verdict_args.extend(["-O3", "--whole-program"])
        verdict_args.extend(extra_verdict_args_by_preset.get(preset, ()))
        verdict_args.append("bazel-out/k8/bin/checked.theorem")

        graph = {
            "targets": [{"id": "1", "label": "//:checked"}, {"id": "2", "label": "//:logic"}],
            "pathFragments": [
                {"id": "1", "label": "bazel-out"},
                {"id": "2", "label": "k8", "parentId": "1"},
                {"id": "3", "label": "bin", "parentId": "2"},
                {"id": "4", "label": "checked.verdict", "parentId": "3"},
                {"id": "5", "label": "checked.theorem", "parentId": "3"},
                {"id": "6", "label": "checked_linux_logic"},
            ],
            "artifacts": [
                {"id": "1", "pathFragmentId": "4"},
                {"id": "2", "pathFragmentId": "5"},
                {"id": "3", "pathFragmentId": "6"},
            ],
            "depSetOfFiles": [
                {"id": "1", "directArtifactIds": ["2", "3"]},
            ],
            "actions": [
                {"mnemonic": "RattleLogic", "targetId": "2", "outputIds": ["3"], "actionKey": f"logic-{preset}"},
                {
                    "mnemonic": "RattleVerdict",
                    "targetId": "1",
                    "outputIds": ["1"],
                    "arguments": verdict_args,
                    "inputDepSetIds": ["1"],
                    "environmentVariables": [{"key": "RATTLE_PRESET", "value": preset}],
                },
            ],
        }
        graph_path = project / "rattle-actions.json"
        graph_path.write_text(json.dumps(graph, indent=2) + "\n")
        action = verdict_action(graph)

        capture = preset_dir / "capture"
        capture.mkdir(exist_ok=True)
        mir_path = capture / "verified.mir"
        mir_path.write_bytes(mir_bytes)
        mir_info = {"file": str(mir_path), **verdict_mir(mir_path, exec_root, action)}

        elf_bytes = _build_observable_elf(result_byte=(entry_arg + 1) % 256, pad_byte=elf_pad_by_preset.get(preset, 0))
        bazel_bin_dir = project / "bazel-bin"
        bazel_bin_dir.mkdir(exist_ok=True)
        checked_elf = bazel_bin_dir / "checked"
        verdict_elf = bazel_bin_dir / "checked.verdict"
        theorem_copy = bazel_bin_dir / "checked.theorem"
        checked_elf.write_bytes(elf_bytes)
        verdict_elf.write_bytes(elf_bytes)
        theorem_copy.write_bytes(theorem_bytes)

        noted_elf = capture / "noted.elf"
        noted_elf.write_bytes(elf_bytes)
        notes_log = capture / "backend-notes.log"
        notes_text = "\n".join(notes_lines_by_preset.get(preset, ())) + ("\n" if notes_lines_by_preset.get(preset) else "")
        notes_log.write_text(notes_text)
        mir_log = capture / "mir.log"
        mir_log.write_text("mir ok\n")

        checks = {
            "verified_mir_capture": {
                "status": "checked",
                "exit_code": 0,
                "cwd": str(exec_root),
                "command": mir_arguments(action, mir_path),
                "log": str(mir_log),
                "log_sha256": sha256(mir_log),
            },
            "backend_notes_capture": {
                "status": "checked",
                "exit_code": 0,
                "cwd": str(exec_root),
                "command": notes_arguments(action, noted_elf),
                "log": str(notes_log),
                "log_sha256": sha256(notes_log),
            },
        }
        artifacts = {
            "action_graph": {"file": str(graph_path), "sha256": sha256(graph_path), "size": graph_path.stat().st_size},
            "verified_mir": mir_info,
            "noted_executable": {"file": str(noted_elf), "sha256": sha256(noted_elf), "size": noted_elf.stat().st_size},
            "checked": {"file": str(checked_elf), "sha256": sha256(checked_elf), "size": checked_elf.stat().st_size},
            "checked.verdict": {"file": str(verdict_elf), "sha256": sha256(verdict_elf), "size": verdict_elf.stat().st_size},
            "checked.theorem": {"file": str(theorem_copy), "sha256": sha256(theorem_copy), "size": theorem_copy.stat().st_size},
        }

        # Program.theorem both-kernel check (shared from dev to o3 when share_o3_program=True).
        caches = kernel_cache_closure(graph)["kernel_inputs"]
        prog_inputs = input_snapshot(exec_root, {"inputs": caches})
        prog_cmd = program_command(str(antt_core_bin), caches)
        stmt = program_statement(exec_root / caches[-1], mir_info)
        if preset == "o3" and share_o3_program and dev_program is not None:
            prog_run = dev_program["run"]
            prog_parsed = kernel_observations(
                Path(prog_run["log"]).read_bytes(), directories=caches,
                roots=["Program.theorem"], whole_exit=prog_run["exit_code"],
            )
            program_record = {"run": prog_run, "inputs": prog_inputs, "result": prog_parsed, "reused_from": "dev"}
        else:
            prog_log = capture / "program.log"
            summary_line = (
                f'"{caches[0]}": 1 module checked; not checked: 0 files with statements alone, '
                '0 second files with the same items; not read: 0 other files'
            )
            prog_lines = [
                "kernel: new", summary_line, "kernel: proved", summary_line, "checked: 5 items",
                stmt,
                "-- it rests on 3 other items; items that took an answer from native code: 1; axioms: none",
                "passed",
            ]
            prog_log.write_text("\n".join(prog_lines) + "\n")
            prog_run = {
                "command": prog_cmd, "cwd": str(exec_root), "status": "checked",
                "exit_code": 0, "log": str(prog_log), "log_sha256": sha256(prog_log),
            }
            prog_parsed = kernel_observations(
                prog_log.read_bytes(), directories=caches, roots=["Program.theorem"], whole_exit=0,
            )
            program_record = {"run": prog_run, "inputs": prog_inputs, "result": prog_parsed}
            if preset == "dev":
                dev_program = program_record

        # Entry observation record.
        obs_dir = capture / "observation"
        (obs_dir / "src").mkdir(parents=True, exist_ok=True)
        goal_text = obs_goal(project, reify_elf(checked_elf), entry_cfg)
        (obs_dir / "src/Lib.antt").write_text(goal_text)
        obs_elab_log = obs_dir / "antt.log"
        obs_elab_log.write_text("ok\n")
        obs_kernel_log = obs_dir / "kernel.log"
        obs_kernel_log.write_text(_valid_observation_log())
        obs_show = [arg for r in OBS_ROOTS for arg in ("--show", "artifact_entry." + r)]
        observation_record = {
            "outcome": "unproved",
            "scope": OBS_SCOPE,
            "pending": list(OBS_PENDING),
            "model_root": str(model_root),
            "model_digest": obs_models(model_root),
            "directory": str(obs_dir),
            "source_inputs": digest(snapshot(project)),
            "inputs": obs_inputs(obs_dir),
            "arguments": [entry_arg],
            "elf_sha256": sha256(checked_elf),
            "checks": {
                "elaboration": {
                    "status": "checked", "exit_code": 0, "cwd": str(obs_dir),
                    "command": [str(antt_bin), "check", "src"],
                    "log": str(obs_elab_log), "log_sha256": sha256(obs_elab_log),
                },
                "both_kernels": {
                    "status": "checked", "exit_code": 0, "cwd": str(obs_dir),
                    "command": [str(antt_core_bin), "--kernel", "both", "--allow-native-ext", "nat",
                                *obs_show, str(obs_dir / "cache")],
                    "log": str(obs_kernel_log), "log_sha256": sha256(obs_kernel_log),
                },
            },
        }

        # Compilation certificate bound to this preset's exact MIR and ELF.
        cert_dir = preset_dir / "cert"
        plan = prepare_compilation_certificate(
            mir_path, checked_elf, "record {}", {"Rattle.codegen": cert_model},
            cert_dir, SimpleNamespace(antt_root=antt_root),
        )
        cert_cache = cert_dir / "fresh-certificate-cache"
        cert_cache.mkdir()
        cert_elab_log = cert_dir / "elaboration.log"
        cert_elab_log.write_text("ok\n")
        cert_kernel_log = cert_dir / "both-kernels.log"
        cert_summary = (
            f'"{cert_cache}": 2 modules checked; not checked: 0 files with statements alone, '
            '0 second files with the same items; not read: 0 other files'
        )
        cert_census = "-- it rests on 10 other items; items that took an answer from native code: 1; axioms: none"
        cert_kernel_log.write_text("\n".join([
            "kernel: new", cert_summary, "kernel: proved", cert_summary, "checked: 12 items",
            f'"{CERTIFICATE_ROOTS[0]}" : T1', cert_census,
            f'"{CERTIFICATE_ROOTS[1]}" : T2', cert_census,
            "passed",
        ]) + "\n")
        cert_obs = kernel_observations(
            cert_kernel_log.read_bytes(), directories=[str(cert_cache)],
            roots=CERTIFICATE_ROOTS, whole_exit=0,
        )
        certificates[preset] = {
            **plan,
            "tools": {"binaries": {"antt-core": {"file": str(antt_core_bin), "sha256": sha256(antt_core_bin)}}},
            "checks": {
                "elaboration": {"status": "checked", "exit_code": 0, "log": str(cert_elab_log), "log_sha256": sha256(cert_elab_log)},
                "both_kernels": {
                    "status": "checked", "exit_code": 0, "cwd": str(cert_dir),
                    "command": [str(antt_core_bin), "--kernel", "both", "-j", "2",
                                "--allow-native-ext", "nat,list,char,string",
                                "--show", CERTIFICATE_ROOTS[0], "--show", CERTIFICATE_ROOTS[1], str(cert_cache)],
                    "log": str(cert_kernel_log), "log_sha256": sha256(cert_kernel_log),
                    "observations": cert_obs,
                },
            },
        }

        opt_flags = extract_optimization_flags(action, preset)
        backend_record = {
            "outcome": "unproved",
            "checks": checks,
            "project": str(project),
            "generated_inputs": snapshot(project),
            "execution_root": str(exec_root),
            "action": action,
            "compiler": {"file": str(rattle_bin.resolve()), "sha256": sha256(rattle_bin)},
            "backend_inputs": input_snapshot(exec_root, action),
            "artifacts": artifacts,
            "backend_notes": _notes_summary(checks["backend_notes_capture"], artifacts),
            "optimization_flags": opt_flags,
            "compiler_version": compiler_version,
            "artifact_digests": {name: item["sha256"] for name, item in sorted(artifacts.items())},
            "program": program_record,
            "observation": observation_record,
        }

        cg_binding = {**base_binding, "tools": tools_identity}
        cg_binding["fingerprint"] = digest(cg_binding)

        configurations.append({
            "preset": preset,
            "outcome": "unproved",
            "optimization_policy": {**tools_identity["backend"], "target_architecture": "x86_64-linux"},
            "source_report": str(preset_dir / "report.json"),
            "source_report_sha256": sha256(preset_dir / "report.json"),
            "input_ir_sha256": sha256(preset_dir / "input-ir.json"),
            "input_contracts_sha256": sha256(preset_dir / "input-contracts.json"),
            "source_inputs_fingerprint": digest({"ir": ir_fingerprint, "preset": "shared"}),
            "tools": tools_identity,
            "external_assumptions": [],
            "profiles": [{
                "id": PROFILE_ID,
                "status": "checked",
                "functions": [{
                    "target_id": TARGET_ID,
                    "source_binding": cg_binding,
                    "outcome": "unproved",
                    "source_outcome": "proved",
                    "backend": backend_record,
                }],
            }],
        })

    codegen_report = {
        "schema_version": 1,
        "kind": "codegen-development-assessment",
        "outcome": "unproved",
        "implementation": implementation_identity(),
        "entry": entry_identity,
        "configurations": configurations,
        "supported_transformations": [dict(item) for item in SUPPORTED_TRANSFORMATIONS],
        "unsupported_transformations": [dict(item) for item in UNSUPPORTED_TRANSFORMATIONS],
        "trusted_components": list(TRUSTED_BACKEND_COMPONENTS),
        "conditional_assumptions": list(CONDITIONAL_ASSUMPTIONS),
        "source_preservation": {
            "file": str(pres_report_path),
            "file_sha256": sha256(pres_report_path),
            "input_ir_sha256": sha256(pres_dir / "input-ir.json"),
            "input_contracts_sha256": sha256(pres_dir / "input-contracts.json"),
            "outcome": preservation_report["outcome"],
            "inputs_fingerprint": preservation_report["inputs_fingerprint"],
        },
    }
    return {
        "root": root,
        "preservation": preservation_report,
        "codegen": codegen_report,
        "certificates": certificates,
        "bins": {"rattle": rattle_bin, "antt": antt_bin, "antt_core": antt_core_bin, "bazel": bazel_bin},
    }


class AssessmentBridgeTests(unittest.TestCase):
    def setUp(self):
        root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        fx = _build_full_evidence_fixture(root)
        self.antt_root = root / "antt-root"
        self.pres = fx["preservation"]
        self.report = fx["codegen"]
        self.second = "b" * 64

        def second_binding(original):
            binding = {**original, "target_id": self.second,
                       "contract": {**original["contract"], "target_id": self.second}}
            binding.pop("fingerprint")
            return {**binding, "fingerprint": digest(binding)}

        functions = self.pres["profiles"][0]["functions"]
        binding = functions[0]["binding"]
        functions.append({**functions[0], "target_id": self.second,
                          "binding": {**binding, "verification": second_binding(binding["verification"])}})
        metadata = self.report["source_preservation"]
        Path(metadata["file"]).write_text(json.dumps(self.pres))
        metadata["file_sha256"] = sha256(metadata["file"])
        for config in self.report["configurations"]:
            functions = config["profiles"][0]["functions"]
            functions.append({"target_id": self.second, "outcome": "unproved", "source_outcome": "unsupported",
                              "source_binding": second_binding(functions[0]["source_binding"])})

    def batch(self):
        return bridge._assessment_bridges(self.pres, self.report, antt_root=self.antt_root)

    def test_batch_matches_individual_bridges_and_checks_both_boundaries(self):
        with patch.object(check, "require_current_artifacts", wraps=require_current_artifacts) as validate:
            bridges = self.batch()
            self.assertEqual(validate.call_count, 2)
            self.assertEqual(validate.call_args_list[0].kwargs, {"antt_root": self.antt_root})
            self.assertEqual(validate.call_args_list[1].kwargs, {})
        self.assertEqual(bridges, [
            connect_preservation_to_codegen(self.pres, self.report, profile_id=PROFILE_ID, target_id=target)
            for target in (TARGET_ID, self.second)
        ])

        # Even the target without a backend depends on the rest of the report.
        Path(self.report["configurations"][1]["source_report"]).write_text("changed")
        with self.assertRaisesRegex(BackendError, "retained source report changed"):
            connect_preservation_to_codegen(self.pres, self.report, profile_id=PROFILE_ID, target_id=self.second)
        with self.assertRaisesRegex(BackendError, "retained source report changed"):
            require_current_bridge(bridges[1], self.pres, self.report)

    def test_change_to_first_target_during_last_build_discards_batch(self):
        build = bridge._build_bridge

        def change_input(*args, **kwargs):
            result = build(*args, **kwargs)
            if result["target_id"] == self.second:
                backend = self.report["configurations"][1]["profiles"][0]["functions"][0]["backend"]
                (Path(backend["execution_root"]) / "checked_linux_logic/logic.bin").write_bytes(b"changed")
            return result

        with patch.object(bridge, "_build_bridge", change_input):
            with self.assertRaisesRegex(BackendError, "retained backend input changed"):
                self.batch()
        self.assertNotIn("preservation_bridges", self.report)

    def test_unexamined_still_checks_artifacts_once(self):
        self.report["configurations"][0]["profiles"][0]["status"] = "unexamined"
        with patch.object(check, "require_current_artifacts", wraps=require_current_artifacts) as validate:
            self.assertEqual(self.batch(), [])
            validate.assert_called_once_with(self.report, antt_root=self.antt_root)

    def test_invalid_later_request_or_duplicate_target_discards_batch(self):
        dev, o3 = [config["profiles"][0]["functions"] for config in self.report["configurations"]]
        dev[1]["target_id"] = ""
        with self.assertRaisesRegex(BackendError, "non-empty target_id"):
            self.batch()
        dev[1]["target_id"] = self.second
        o3.append(o3[1])
        with self.assertRaisesRegex(BackendError, "lacks unique target"):
            self.batch()
        self.assertNotIn("preservation_bridges", self.report)


class PreservationToCodegenBridgeTests(unittest.TestCase):
    def test_supported_dev_and_o3_bridge_closure_and_shared_program_reuse(self):
        with tempfile.TemporaryDirectory() as temporary:
            fx = _build_full_evidence_fixture(Path(temporary))
            bridge = connect_preservation_to_codegen(
                fx["preservation"], fx["codegen"],
                profile_id=PROFILE_ID, target_id=TARGET_ID,
                certificates=fx["certificates"],
            )
            self.assertEqual(bridge["kind"], "preservation-to-codegen-bridge")
            self.assertEqual(bridge["outcome"], "unproved")
            self.assertEqual(bridge["correspondence_status"], "bound")
            self.assertEqual(bridge["profile_id"], PROFILE_ID)
            self.assertEqual(bridge["target_id"], TARGET_ID)
            self.assertEqual(sorted(bridge["presets"]), ["dev", "o3"])

            dev_info = bridge["presets"]["dev"]
            o3_info = bridge["presets"]["o3"]
            self.assertEqual(dev_info["optimization_flags"]["flags"], ["--no-fallback"])
            self.assertEqual(o3_info["optimization_flags"]["flags"], ["--no-fallback", "--whole-program", "-O3"])
            self.assertFalse(dev_info["optimization_flags"]["whole_program"])
            self.assertTrue(o3_info["optimization_flags"]["whole_program"])
            self.assertFalse(dev_info["optimization_flags"]["fallback"])
            self.assertFalse(o3_info["optimization_flags"]["fallback"])
            self.assertEqual(dev_info["compiler_version"], "0.1.0-rattle")
            self.assertEqual(o3_info["compiler_version"], "0.1.0-rattle")
            # Shared Program check reuse (PR #105) preserved cleanly.
            self.assertIsNone(dev_info["program"]["reused_from"])
            self.assertEqual(o3_info["program"]["reused_from"], "dev")
            # Distinct dev/o3 ELF artifacts each bound to their exact SHA-256 and certificate.
            self.assertNotEqual(dev_info["checked_elf"]["sha256"], o3_info["checked_elf"]["sha256"])
            self.assertEqual(dev_info["certificate"]["elf_sha256"], dev_info["checked_elf"]["sha256"])
            self.assertEqual(o3_info["certificate"]["elf_sha256"], o3_info["checked_elf"]["sha256"])
            self.assertEqual(o3_info["certificate"]["mir_sha256"], o3_info["verified_mir"]["sha256"])

            # Bridge revalidation and codegen artifact revalidation with attached bridge both pass.
            self.assertTrue(require_current_bridge(
                bridge, fx["preservation"], fx["codegen"], certificates=fx["certificates"],
            ))
            attached = copy.deepcopy(fx["codegen"])
            attached["preservation_bridges"] = [bridge]
            self.assertTrue(require_current_artifacts(attached))

            # Single-certificate mode matches the corresponding preset automatically.
            single_bridge = connect_preservation_to_codegen(
                fx["preservation"], fx["codegen"],
                profile_id=PROFILE_ID, target_id=TARGET_ID,
                certificates=fx["certificates"]["o3"],
            )
            self.assertIsNone(single_bridge["presets"]["dev"]["certificate"])
            self.assertIsNotNone(single_bridge["presets"]["o3"]["certificate"])
            self.assertTrue(require_current_bridge(
                single_bridge, fx["preservation"], fx["codegen"], certificates=fx["certificates"]["o3"],
            ))

    def test_kernel_cache_closure_and_parallel_directory_hashing_preserved(self):
        with tempfile.TemporaryDirectory() as temporary:
            fx = _build_full_evidence_fixture(Path(temporary))
            graph_file = Path(fx["codegen"]["configurations"][1]["profiles"][0]["functions"][0]["backend"]["artifacts"]["action_graph"]["file"])
            closure = kernel_cache_closure(json.loads(graph_file.read_text()))
            self.assertEqual(closure["kernel_inputs"], ["checked_linux_logic"])
            self.assertEqual(closure["target"], "//:checked")

            # Verify 4-worker batched _directory_hashes (>128 files) stays deterministic & detects edits.
            big_root = Path(temporary) / "big-exec"
            big_cache = big_root / "logic"
            big_cache.mkdir(parents=True)
            expected = {}
            for i in range(160):
                name = f"mod_{i:03d}.oantt"
                content = f"module-{i}".encode()
                (big_cache / name).write_bytes(content)
                expected[name] = hashlib.sha256(content).hexdigest()
            snap = input_snapshot(big_root, {"inputs": ["logic"]})
            self.assertEqual(list(snap["logic"]["files"].items()), list(expected.items()))
            (big_cache / "mod_159.oantt").write_bytes(b"mutated")
            self.assertNotEqual(input_snapshot(big_root, {"inputs": ["logic"]})["logic"]["files"], snap["logic"]["files"])


class ReportingAndBoundariesTests(unittest.TestCase):
    def test_reports_enumerate_transformations_trusted_components_assumptions_and_identities(self):
        with tempfile.TemporaryDirectory() as temporary:
            fx = _build_full_evidence_fixture(Path(temporary))
            bridge = connect_preservation_to_codegen(
                fx["preservation"], fx["codegen"],
                profile_id=PROFILE_ID, target_id=TARGET_ID,
                certificates=fx["certificates"],
            )
            supported_ids = {item["id"] for item in bridge["supported_transformations"]}
            self.assertTrue({
                "dev-preset-proved-whole-program-verdict",
                "o3-whole-program-proved-verdict",
                "verified-mir-and-theorem-layer-projection",
                "x86-64-linux-static-pie-elf64-emission",
            } <= supported_ids)

            unsupported_ids = {item["id"] for item in bridge["unsupported_transformations"]}
            self.assertTrue({
                "whole-build-unproved-fallback",
                "unproved-or-axiom-bearing-verdict",
                "sliced-trial-or-partial-verdict",
                "arbitrary-pass-or-flag-overrides",
                "selected-foreign-or-inline-assembly-boundaries",
                "dynamic-elf-interpreter-relocations-or-wx-segments",
                "non-x86-64-linux-targets",
            } <= unsupported_ids)

            trusted_text = " ".join(bridge["trusted_backend_components"]).lower()
            for needle in ("rattle", "antt", "x86-64", "elf", "loader", "bazel"):
                self.assertIn(needle, trusted_text)

            assumptions_text = " ".join(bridge["conditional_assumptions"]).lower()
            for needle in ("--no-fallback", "--notes", "static pie", "exit_group", "compiler-model"):
                self.assertIn(needle, assumptions_text)

            # Exact compiler/backend versions, flags, profile, and ELF/MIR SHA-256 identities.
            for preset in ("dev", "o3"):
                info = bridge["presets"][preset]
                self.assertEqual(info["optimization_policy"]["preset"], preset)
                self.assertEqual(info["optimization_policy"]["target_architecture"], "x86_64-linux")
                self.assertEqual(info["compiler_version"], "0.1.0-rattle")
                self.assertEqual(info["tool_versions"]["rust_toolchain"], "1.88.0")
                self.assertEqual(len(info["tool_versions"]["rattle_sha256"]), 64)
                self.assertEqual(len(info["checked_elf"]["sha256"]), 64)
                self.assertEqual(len(info["verified_mir"]["sha256"]), 64)
            self.assertEqual(bridge["preservation"]["profile_input_fingerprint"], "prof-fp-1")
            self.assertEqual(bridge["unsupported_observed"], [])

    def test_unsupported_constructs_notes_declines_and_tool_errors_surface_and_never_prove(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            # 1) Function-level --notes diagnostics are surfaced in unsupported_observed.
            fx_notes = _build_full_evidence_fixture(
                root / "notes",
                notes_lines_by_preset={"o3": ["note: function declined fast path, used baseline"]},
            )
            bridge_notes = connect_preservation_to_codegen(
                fx_notes["preservation"], fx_notes["codegen"],
                profile_id=PROFILE_ID, target_id=TARGET_ID,
            )
            self.assertEqual(bridge_notes["outcome"], "unproved")
            self.assertEqual(bridge_notes["presets"]["o3"]["backend_notes"]["diagnostic_count"], 1)
            self.assertTrue(any(item["stage"] == "codegen-notes" and item["preset"] == "o3"
                                for item in bridge_notes["unsupported_observed"]))

            # 2) Unsupported source/preservation target yields outcome="unsupported", never "proved".
            fx_unsup = _build_full_evidence_fixture(root / "unsup")
            fx_unsup["preservation"]["profiles"][0]["functions"][0]["outcome"] = "unsupported"
            pres_path = Path(fx_unsup["codegen"]["source_preservation"]["file"])
            pres_path.write_text(json.dumps(fx_unsup["preservation"], indent=2) + "\n")
            fx_unsup["codegen"]["source_preservation"]["file_sha256"] = sha256(pres_path)
            bridge_unsup = connect_preservation_to_codegen(
                fx_unsup["preservation"], fx_unsup["codegen"],
                profile_id=PROFILE_ID, target_id=TARGET_ID,
            )
            self.assertEqual(bridge_unsup["outcome"], "unsupported")
            self.assertEqual(bridge_unsup["correspondence_status"], "unsupported")
            self.assertTrue(any(item["stage"] == "preservation" for item in bridge_unsup["unsupported_observed"]))

            # 3) Unsupported codegen source function (without backend) yields outcome="unsupported".
            fx_cg_unsup = _build_full_evidence_fixture(root / "cg-unsup")
            fn_o3 = fx_cg_unsup["codegen"]["configurations"][1]["profiles"][0]["functions"][0]
            fn_o3["source_outcome"] = "unsupported"
            fn_o3["outcome"] = "unsupported"
            fn_o3["reason"] = "unsupported inline assembly"
            del fn_o3["backend"]
            bridge_cg_unsup = connect_preservation_to_codegen(
                fx_cg_unsup["preservation"], fx_cg_unsup["codegen"],
                profile_id=PROFILE_ID, target_id=TARGET_ID,
            )
            self.assertEqual(bridge_cg_unsup["outcome"], "unsupported")
            self.assertTrue(any(item["stage"] == "codegen-source" and item["preset"] == "o3"
                                for item in bridge_cg_unsup["unsupported_observed"]))

            # 4) Tool error in preservation propagates to bridge outcome="tool-error".
            fx_err = _build_full_evidence_fixture(root / "tool-err")
            fx_err["preservation"]["outcome"] = "tool-error"
            fx_err["codegen"]["source_preservation"]["outcome"] = "tool-error"
            pres_path = Path(fx_err["codegen"]["source_preservation"]["file"])
            pres_path.write_text(json.dumps(fx_err["preservation"], indent=2) + "\n")
            fx_err["codegen"]["source_preservation"]["file_sha256"] = sha256(pres_path)
            bridge_err = connect_preservation_to_codegen(
                fx_err["preservation"], fx_err["codegen"],
                profile_id=PROFILE_ID, target_id=TARGET_ID,
            )
            self.assertEqual(bridge_err["outcome"], "tool-error")
            self.assertEqual(bridge_err["correspondence_status"], "tool-error")


class NegativeTransformationFixturesTests(unittest.TestCase):
    def test_core_changes_during_ordinary_and_shared_program_validation(self):
        with tempfile.TemporaryDirectory() as temporary:
            original = bytes(1024 * 1024) + b"A"
            changed = original[:-1] + b"B"
            fixture = _build_full_evidence_fixture(Path(temporary), antt_core_bytes=original)
            core = fixture["bins"]["antt_core"]
            report = fixture["codegen"]
            core.write_bytes(changed)
            with self.assertRaisesRegex(BackendError, "retained proof tool binary changed"):
                require_current_artifacts(report)
            core.write_bytes(original)

            for shared in (False, True):
                def check_program(backend, *args, **kwargs):
                    if ("reused_from" in backend["program"]) != shared:
                        return require_current_program(backend, *args, **kwargs)
                    # Change only the final byte after the preset's tool check, then
                    # restore it before any end-of-configuration check could see it.
                    core.write_bytes(changed)
                    try:
                        return require_current_program(backend, *args, **kwargs)
                    finally:
                        core.write_bytes(original)

                with (self.subTest(shared=shared),
                      patch("cpp_contracts.executable.codegen.check.require_current_program", check_program),
                      self.assertRaisesRegex(BackendError, "changed Program evidence")):
                    require_current_artifacts(report)
            self.assertTrue(require_current_artifacts(report))

    def test_forbidden_optimization_and_fallback_flags_rejected_everywhere(self):
        forbidden_flags = (
            "--fallback", "--fallback=1", "--unproved", "--unproved=1",
            "--unproved-module", "--axiom", "--axiom=Prim.Axiom.ac",
            "--baseline", "--sliced", "--trial", "--only", "--image", "--mir",
            "--opt-level", "--opt-level=2", "--passes", "--passes=inline",
            "--pass=dce", "-mllvm", "-O0", "-O1", "-O2", "-Os", "-Oz", "-Ofast", "-O4",
        )
        base_args = ["rattle", "verdict", "--output", "bazel-out/k8/bin/checked.verdict",
                     "--no-fallback", "-O3", "--whole-program", "checked.theorem"]
        for flag in forbidden_flags:
            with self.subTest(flag=flag):
                with self.assertRaises(BackendError):
                    extract_optimization_flags({"arguments": [*base_args, flag]}, "o3")
        # Swapping dev/o3 flags is rejected.
        with self.assertRaises(BackendError):
            extract_optimization_flags({"arguments": base_args}, "dev")
        dev_args = ["rattle", "verdict", "--output", "bazel-out/k8/bin/checked.verdict", "--no-fallback", "checked.theorem"]
        with self.assertRaises(BackendError):
            extract_optimization_flags({"arguments": dev_args}, "o3")
        # Dropping --no-fallback is rejected.
        with self.assertRaises(BackendError):
            extract_optimization_flags({"arguments": [a for a in dev_args if a != "--no-fallback"]}, "dev")

    def test_negative_transformation_fixtures_mutated_elf_mir_cert_transcript_and_presets(self):
        with tempfile.TemporaryDirectory() as temporary:
            fx = _build_full_evidence_fixture(Path(temporary))

            # 1) Mutated machine-code ELF bytes on disk.
            o3_backend = fx["codegen"]["configurations"][1]["profiles"][0]["functions"][0]["backend"]
            o3_elf_path = Path(o3_backend["artifacts"]["checked"]["file"])
            original_elf = o3_elf_path.read_bytes()
            mutated_elf = bytearray(original_elf)
            mutated_elf[257] ^= 0xFF
            o3_elf_path.write_bytes(mutated_elf)
            with self.assertRaises(BackendError):
                connect_preservation_to_codegen(fx["preservation"], fx["codegen"], profile_id=PROFILE_ID, target_id=TARGET_ID)
            # Non-ELF replacement even if hashes are updated.
            o3_elf_path.write_bytes(b"NOT_AN_ELF_PAYLOAD")
            forged_non_elf = copy.deepcopy(fx["codegen"])
            forged_art = forged_non_elf["configurations"][1]["profiles"][0]["functions"][0]["backend"]["artifacts"]
            forged_art["checked"]["sha256"] = sha256(o3_elf_path)
            forged_art["checked.verdict"]["sha256"] = sha256(o3_elf_path)
            with self.assertRaises(BackendError):
                require_current_artifacts(forged_non_elf)
            o3_elf_path.write_bytes(original_elf)

            # 2) Swapped dev/o3 preset labels.
            swapped = copy.deepcopy(fx["codegen"])
            swapped["configurations"][0]["preset"], swapped["configurations"][1]["preset"] = "o3", "dev"
            with self.assertRaises(BackendError):
                connect_preservation_to_codegen(fx["preservation"], swapped, profile_id=PROFILE_ID, target_id=TARGET_ID)

            # 3) Duplicate preset in configurations.
            dup = copy.deepcopy(fx["codegen"])
            dup["configurations"][1]["preset"] = "dev"
            with self.assertRaisesRegex(BackendError, "duplicate"):
                require_current_artifacts(dup)

            # 4) Fallback enabled in backend policy.
            fallback_cfg = copy.deepcopy(fx["codegen"])
            fallback_cfg["configurations"][0]["tools"]["backend"]["fallback"] = True
            with self.assertRaisesRegex(BackendError, "backend policy"):
                connect_preservation_to_codegen(fx["preservation"], fallback_cfg, profile_id=PROFILE_ID, target_id=TARGET_ID)

            # 5) Mismatched certificate (dev cert bound to o3 preset).
            with self.assertRaisesRegex(BackendError, "certificate ELF disagrees"):
                connect_preservation_to_codegen(
                    fx["preservation"], fx["codegen"],
                    profile_id=PROFILE_ID, target_id=TARGET_ID,
                    certificates={"dev": fx["certificates"]["o3"], "o3": fx["certificates"]["dev"]},
                )

            # 6) Certificate with non-ELF output.elf even if sha256 updated.
            cert_copy = copy.deepcopy(fx["certificates"]["dev"])
            cert_elf_file = Path(cert_copy["directory"]) / "output.elf"
            orig_cert_elf = cert_elf_file.read_bytes()
            cert_elf_file.write_bytes(b"FAKE" + orig_cert_elf[4:])
            with self.assertRaises(BackendError):
                require_current_certificate(cert_copy)
            cert_elf_file.write_bytes(orig_cert_elf)

            # 7) Mismatched MIR digest on disk.
            o3_mir_path = Path(o3_backend["artifacts"]["verified_mir"]["file"])
            original_mir = o3_mir_path.read_bytes()
            o3_mir_path.write_bytes(original_mir[:-1] + bytes([original_mir[-1] ^ 1]))
            with self.assertRaises(BackendError):
                connect_preservation_to_codegen(fx["preservation"], fx["codegen"], profile_id=PROFILE_ID, target_id=TARGET_ID)
            o3_mir_path.write_bytes(original_mir)

            # 8) Tampered Program.theorem transcript (global ac/lem exit=1 forged as checked).
            dev_prog = fx["codegen"]["configurations"][0]["profiles"][0]["functions"][0]["backend"]["program"]
            prog_log = Path(dev_prog["run"]["log"])
            orig_prog_log = prog_log.read_text()
            prog_log.write_text(orig_prog_log.replace("passed", _GLOBAL))
            with self.assertRaises(BackendError):
                connect_preservation_to_codegen(fx["preservation"], fx["codegen"], profile_id=PROFILE_ID, target_id=TARGET_ID)
            prog_log.write_text(orig_prog_log)

            # 9) Tampered preservation relation log.
            pres_log = Path(fx["preservation"]["profiles"][0]["functions"][0]["relations"][0]["checks"]["both_kernels"]["log"])
            orig_pres_log = pres_log.read_text()
            pres_log.write_text("tampered\n")
            with self.assertRaisesRegex(BackendError, "preservation relation log changed"):
                connect_preservation_to_codegen(fx["preservation"], fx["codegen"], profile_id=PROFILE_ID, target_id=TARGET_ID)
            pres_log.write_text(orig_pres_log)

            # 10) Selected foreign boundary in theorem layer is rejected by verdict_mir.
            foreign_dir = Path(temporary) / "foreign-boundary"
            foreign_dir.mkdir()
            foreign_unit = _counted(_named(MAIN_ID, "checked::main")) + bytes(1)
            foreign_entry = _word(MAIN_ID) + _text("extern_c_fn") + bytes([0]) + _text("C")
            foreign_layer = _theorem_layer("checked", foreign_unit, boundaries=bytes([0, 0, 1]) + foreign_entry)
            (foreign_dir / "checked.theorem").write_bytes(_theorem_proof(foreign_layer))
            (foreign_dir / "checked.mir").write_bytes(_sealed(_word(128, 4) + _word(MAIN_ID) + _counted(foreign_unit) + bytes(1)))
            with self.assertRaisesRegex(BackendError, "foreign or assembly boundary"):
                verdict_mir(
                    foreign_dir / "checked.mir", foreign_dir,
                    {"arguments": ["rattle", "verdict", "--crate-name", "checked", "checked.theorem"], "inputs": ["checked.theorem"]},
                )

    def test_promoted_proved_outcomes_are_rejected_at_every_layer(self):
        with tempfile.TemporaryDirectory() as temporary:
            fx = _build_full_evidence_fixture(Path(temporary))
            valid_bridge = connect_preservation_to_codegen(
                fx["preservation"], fx["codegen"], profile_id=PROFILE_ID, target_id=TARGET_ID,
            )

            # 1) Promoted codegen report / configuration / function / backend / source_preservation.
            mutations = [
                ("codegen.outcome", lambda p, c: c.__setitem__("outcome", "proved")),
                ("config.outcome", lambda p, c: c["configurations"][0].__setitem__("outcome", "proved")),
                ("func.outcome", lambda p, c: c["configurations"][0]["profiles"][0]["functions"][0].__setitem__("outcome", "proved")),
                ("backend.outcome", lambda p, c: c["configurations"][0]["profiles"][0]["functions"][0]["backend"].__setitem__("outcome", "proved")),
                ("source_pres.outcome", lambda p, c: c["source_preservation"].__setitem__("outcome", "proved")),
                ("pres.outcome", lambda p, c: p.__setitem__("outcome", "proved")),
                ("pres.func.outcome", lambda p, c: p["profiles"][0]["functions"][0].__setitem__("outcome", "proved")),
            ]
            for label, mutate in mutations:
                with self.subTest(layer=label):
                    pres = copy.deepcopy(fx["preservation"])
                    cg = copy.deepcopy(fx["codegen"])
                    mutate(pres, cg)
                    with self.assertRaises(BackendError):
                        connect_preservation_to_codegen(pres, cg, profile_id=PROFILE_ID, target_id=TARGET_ID)

            # 2) Promoted bridge outcome rejected by require_current_bridge and require_current_artifacts.
            forged_bridge = copy.deepcopy(valid_bridge)
            forged_bridge["outcome"] = "proved"
            forged_bridge["bridge_fingerprint"] = digest({k: v for k, v in forged_bridge.items() if k != "bridge_fingerprint"})
            with self.assertRaises(BackendError):
                require_current_bridge(forged_bridge, fx["preservation"], fx["codegen"])
            cg_with_forged = copy.deepcopy(fx["codegen"])
            cg_with_forged["preservation_bridges"] = [forged_bridge]
            with self.assertRaises(BackendError):
                require_current_artifacts(cg_with_forged)

            # 3) Promoted certificate outcome rejected.
            forged_cert = copy.deepcopy(fx["certificates"]["o3"])
            forged_cert["outcome"] = "proved"
            with self.assertRaises(BackendError):
                connect_preservation_to_codegen(
                    fx["preservation"], fx["codegen"], profile_id=PROFILE_ID, target_id=TARGET_ID,
                    certificates={"o3": forged_cert},
                )

    def test_cross_stage_binding_disagreements_between_preservation_and_codegen_fail_closed(self):
        with tempfile.TemporaryDirectory() as temporary:
            fx = _build_full_evidence_fixture(Path(temporary))

            def tamper_codegen_binding(field, value):
                cg = copy.deepcopy(fx["codegen"])
                b = cg["configurations"][1]["profiles"][0]["functions"][0]["source_binding"]
                b[field] = value
                b["fingerprint"] = digest({k: v for k, v in b.items() if k != "fingerprint"})
                return cg

            for field, bad_val in (
                ("source_fingerprint", "other-src"),
                ("contract_fingerprint", "other-contract"),
                ("ir_fingerprint", "other-ir"),
                ("profile_input_fingerprint", "other-prof"),
                ("source_revision", "0" * 32),
                ("source_dirty", True),
            ):
                with self.subTest(field=field):
                    with self.assertRaisesRegex(BackendError, field):
                        connect_preservation_to_codegen(
                            fx["preservation"], tamper_codegen_binding(field, bad_val),
                            profile_id=PROFILE_ID, target_id=TARGET_ID,
                        )

            # Tampered binding fingerprint itself fails.
            bad_fp = copy.deepcopy(fx["codegen"])
            bad_fp["configurations"][0]["profiles"][0]["functions"][0]["source_binding"]["fingerprint"] = "0" * 64
            with self.assertRaisesRegex(BackendError, "binding fingerprint"):
                connect_preservation_to_codegen(fx["preservation"], bad_fp, profile_id=PROFILE_ID, target_id=TARGET_ID)

            # Wrong requested target_id or profile_id fails.
            with self.assertRaises(BackendError):
                connect_preservation_to_codegen(fx["preservation"], fx["codegen"], profile_id=PROFILE_ID, target_id="b" * 64)
            with self.assertRaises(BackendError):
                connect_preservation_to_codegen(fx["preservation"], fx["codegen"], profile_id="c++23-release", target_id=TARGET_ID)

            # Missing expected o3 preset fails when ("dev", "o3") is expected.
            dev_only = copy.deepcopy(fx["codegen"])
            dev_only["configurations"] = [dev_only["configurations"][0]]
            with self.assertRaisesRegex(BackendError, "missing expected preset"):
                connect_preservation_to_codegen(fx["preservation"], dev_only, profile_id=PROFILE_ID, target_id=TARGET_ID)

            # AnTT revision disagreement between preservation and codegen fails.
            bad_rev = copy.deepcopy(fx["preservation"])
            bad_rev["tools"]["revision"] = "1" * 40
            pres_vb = bad_rev["profiles"][0]["functions"][0]["binding"]["verification"]
            pres_vb["tools"]["revision"] = "1" * 40
            pres_vb["fingerprint"] = digest({k: v for k, v in pres_vb.items() if k != "fingerprint"})
            with self.assertRaisesRegex(BackendError, "repository revision"):
                connect_preservation_to_codegen(bad_rev, fx["codegen"], profile_id=PROFILE_ID, target_id=TARGET_ID)


class MultiAxisInvalidationTests(unittest.TestCase):
    def test_invalidation_across_flags_compiler_backend_mir_elf_source_and_certificate(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            base_fx = _build_full_evidence_fixture(root / "base")
            base_bridge = connect_preservation_to_codegen(
                base_fx["preservation"], base_fx["codegen"],
                profile_id=PROFILE_ID, target_id=TARGET_ID,
                certificates=base_fx["certificates"],
            )
            self.assertTrue(require_current_bridge(
                base_bridge, base_fx["preservation"], base_fx["codegen"], certificates=base_fx["certificates"],
            ))

            scenarios = [
                ("optimization_flags", {"extra_verdict_args_by_preset": {"o3": ["--verbose"]}}, "o3.optimization_flags"),
                ("compiler_version", {"compiler_version": "0.2.0-rattle"}, "o3.compiler_version"),
                ("compiler_binary", {"rattle_bytes": b"rattle-v2"}, "o3.compiler_binary_sha256"),
                ("tool_binaries", {"antt_core_bytes": b"antt-core-v2"}, "o3.tool_binaries"),
                ("backend_rules", {"backend_rules_salt": "rules-v2"}, "o3.backend_rules"),
                ("backend_inputs", {"backend_input_salt": b"backend-logic-v2"}, "o3.backend_inputs"),
                ("generated_inputs", {"main_rt_salt": "edited-entry"}, "o3.generated_inputs"),
                ("mir_input", {"max_type_depth": 256}, "o3.mir_digest"),
                ("machine_code_elf", {"elf_pad_by_preset": {"dev": 1, "o3": 99}}, "o3.elf_digest"),
                ("source_fingerprint", {"source_fingerprint": "src-fp-2"}, "preservation.source_fingerprint"),
                ("contract_fingerprint", {"contract_fingerprint": "contract-fp-2"}, "preservation.contract_fingerprint"),
                ("ir_fingerprint", {"ir_fingerprint": "ir-fp-2", "ir_json_text": '{"ir": 2}\n'}, "preservation.ir_fingerprint"),
                ("profile_input", {"profile_input_fingerprint": "prof-fp-2"}, "preservation.profile_input_fingerprint"),
                ("entry_config", {"entry_arg": 42}, "o3.entry_config"),
                ("certificate_model", {"cert_model_salt": "model-v2"}, "o3.certificate_evidence"),
            ]
            for name, overrides, expected_axis in scenarios:
                with self.subTest(axis=name):
                    mut_fx = _build_full_evidence_fixture(root / f"mut-{name}", **overrides)
                    mut_bridge = connect_preservation_to_codegen(
                        mut_fx["preservation"], mut_fx["codegen"],
                        profile_id=PROFILE_ID, target_id=TARGET_ID,
                        certificates=mut_fx["certificates"],
                    )
                    changed = invalidation_axes(base_bridge, mut_bridge)
                    self.assertIn(expected_axis, changed, f"Expected {expected_axis} in {changed}")
                    with self.assertRaisesRegex(BackendError, expected_axis.replace(".", r"\.")):
                        require_current_bridge(
                            base_bridge, mut_fx["preservation"], mut_fx["codegen"],
                            certificates=mut_fx["certificates"],
                        )

            # Live in-place mutation of retained binary or ELF invalidates require_current_bridge immediately.
            o3_elf = Path(base_bridge["presets"]["o3"]["checked_elf"]["file"])
            saved = o3_elf.read_bytes()
            o3_elf.write_bytes(saved[:-1] + bytes([saved[-1] ^ 0x55]))
            with self.assertRaises(BackendError):
                require_current_bridge(
                    base_bridge, base_fx["preservation"], base_fx["codegen"],
                    certificates=base_fx["certificates"],
                )
            o3_elf.write_bytes(saved)
            self.assertTrue(require_current_bridge(
                base_bridge, base_fx["preservation"], base_fx["codegen"],
                certificates=base_fx["certificates"],
            ))


if __name__ == "__main__":
    unittest.main()
