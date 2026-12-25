"""HOST-only soundness, evidence-chain composition, and mutation-invalidation guards for #18.

These tests exercise the pilot component join, source scope map, #17 composition
adapters, and end-to-end evidence-chain composer/validator/invalidation checks
without invoking heavy Bazel/Rattle/AnTT builds or fabricating proofs.
"""

import copy
import json
from pathlib import Path
import struct
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from cpp_contracts.executable.codegen.actions import input_snapshot, sha256
from cpp_contracts.executable.codegen.check import implementation_identity as codegen_impl
from cpp_contracts.executable.composition import (
    LinkInput, SelectedAbi, capture_composition,
)
from cpp_contracts.executable.pilot import (
    Target, check_composition_inputs, check_interface_composition_inputs,
    check_literal_composition_inputs, compose_evidence_chain, evidence_files,
    implementation_identity, invalidated_chain_reasons, validate_evidence_chain,
)
from cpp_contracts.executable.pilot.check import _component_report, _selection
from cpp_contracts.executable.pilot.scope import _map, _scope_report
from cpp_contracts.inventory.extract import digest
from cpp_contracts.verification import VerificationError
from cpp_contracts.verification.backend import BackendConfig, backend_identity
from cpp_contracts.verification.check import file_hash, snapshot as verification_snapshot


TARGET_A = "clang:" + "a" * 64
TARGET_B = "clang:" + "b" * 64
REV_CLEAN = "30ef983680b5a2181f61030b61d01a4b881201b2"
REV_OTHER = "ae7e346cdbf94d3419bd960a61cb07619673160f"
HEX1 = "1" * 64
HEX2 = "2" * 64
HEX3 = "3" * 64
HEX4 = "4" * 64
HEX5 = "5" * 64


def _elf_bytes(marker=b"\x90\xc3"):
    """Minimal syntactically valid 64-bit x86-64 static PIE ELF with one PT_LOAD."""
    data = bytearray(512)
    data[:16] = b"\x7fELF\x02\x01\x01" + bytes(9)
    struct.pack_into("<HHIQQQIHHHHHH", data, 16, 3, 62, 1, 256, 64, 0, 0, 64, 56, 1, 0, 0, 0)
    struct.pack_into("<IIQQQQQQ", data, 64, 1, 5, 0, 0, 0, 512, 512, 4096)
    data[256:256 + len(marker)] = marker
    return bytes(data)


def _signed_binding(
    *,
    profile_id="c++23-dev",
    target_id=TARGET_A,
    source_revision=REV_CLEAN,
    source_dirty=False,
    source_fp=HEX1,
    dep_fp=HEX2,
    ir_fp=HEX3,
    contract_fp=HEX4,
    profile_fp=HEX5,
    tools=None,
    verification_impl=None,
    strategy_impl=None,
    toolchain=None,
    extractor=None,
    type_contracts=None,
    profile_definitions=None,
    external_assumptions=None,
):
    pilot_impl = implementation_identity()
    data = {
        "source_revision": source_revision,
        "source_dirty": source_dirty,
        "target_id": target_id,
        "source_fingerprint": source_fp,
        "dependency_fingerprint": dep_fp,
        "ir_fingerprint": ir_fp,
        "contract_fingerprint": contract_fp,
        "contract": {
            "profile_id": profile_id,
            "target_id": target_id,
            "status": "ready",
            "contract_fingerprint": contract_fp,
            "location": {"file": "include/seastar/core/gate.hh", "line": 112},
        },
        "type_contracts": [] if type_contracts is None else type_contracts,
        "profile_id": profile_id,
        "profile_input_fingerprint": profile_fp,
        "profile_definitions": {"c++23-dev": ["-std=gnu++23", "-O0"]} if profile_definitions is None else profile_definitions,
        "toolchain": {"clang_version": "22.1.8", "rattle": {"revision": "3237c1496bb7566637d2bacf51c67d8c984d4e56"}} if toolchain is None else toolchain,
        "tools": tools if tools is not None else {
            "repository_revision": "3237c1496bb7566637d2bacf51c67d8c984d4e56",
            "antt_library": {"lib/Lib.antt": HEX1},
            "binaries": {
                "antt": {"file": "/usr/local/bin/antt", "sha256": HEX1},
                "antt-core": {"file": "/usr/local/bin/antt-core", "sha256": HEX2},
            },
        },
        "extractor": {"component": "cpp_contracts.ir", "fingerprint": HEX3} if extractor is None else extractor,
        "backend": pilot_impl["verification"] if verification_impl is None else verification_impl,
        "external_assumptions": [] if external_assumptions is None else external_assumptions,
    }
    if strategy_impl is not None:
        data["strategy"] = strategy_impl
    return {**data, "fingerprint": digest(data)}


def _pres_tools_from_source(source_tools):
    return {
        "revision": source_tools["repository_revision"],
        "library": copy.deepcopy(source_tools["antt_library"]),
        "binaries": {
            "antt": copy.deepcopy(source_tools["binaries"]["antt"]),
            "antt_core": copy.deepcopy(source_tools["binaries"]["antt-core"]),
        },
    }


def _build_component_fixture(
    root,
    *,
    target=Target("c++23-dev", TARGET_A, "integration-probe"),
    source_outcome="proved",
    preservation_outcome="unproved",
    preservation_top_outcome="unproved",
    source_dirty=False,
    binding_overrides=None,
    pres_tools_override=None,
):
    pilot_impl = implementation_identity()
    source_dir = root / "source-contracts"
    pres_dir = root / "source-preservation"
    source_dir.mkdir(parents=True, exist_ok=True)
    pres_dir.mkdir(parents=True, exist_ok=True)

    overrides = dict(binding_overrides or {})
    source_binding = _signed_binding(
        profile_id=target.profile_id,
        target_id=target.target_id,
        source_dirty=source_dirty,
        strategy_impl=pilot_impl["strategy"],
        **overrides,
    )
    pres_tools = _pres_tools_from_source(source_binding["tools"]) if pres_tools_override is None else pres_tools_override
    pres_binding = _signed_binding(
        profile_id=target.profile_id,
        target_id=target.target_id,
        source_dirty=source_dirty,
        tools=pres_tools,
        **{k: v for k, v in overrides.items() if k != "tools"},
    )
    ir = {"schema_version": 1, "profiles": [{"id": target.profile_id, "status": "extracted"}]}
    contracts = {"schema_version": 1, "contracts": []}
    inputs_fp = digest({"ir": ir, "contracts": contracts})
    (source_dir / "input-ir.json").write_text(json.dumps(ir))
    (source_dir / "input-contracts.json").write_text(json.dumps(contracts))

    source_report = {
        "schema_version": 1,
        "kind": "source-contract-assessment",
        "proof_scope": "source-contracts",
        "status": "unproved",
        "strategy": pilot_impl["strategy"],
        "inputs_fingerprint": inputs_fp,
        "trusted_components": ["Clang/extraction", "AnTT elaborator and both kernels"],
        "external_assumptions": list(source_binding["external_assumptions"]),
        "profiles": [
            {
                "id": target.profile_id,
                "status": "checked",
                "functions": [
                    {
                        "target_id": target.target_id,
                        "source": {"file": "include/seastar/core/scheduling.hh", "line": 35},
                        "annotation_status": "ready",
                        "outcome": source_outcome,
                        "binding": source_binding,
                        "checks": {"source_contract": {"status": "checked", "exit_code": 0}},
                        "obligations": {"source_contract": str(source_dir / "Lib.antt")},
                    }
                ],
            },
            {"id": "c++26-release", "status": "unexamined", "functions": []},
        ],
    }
    preservation_report = {
        "schema_version": 1,
        "kind": "preservation-development-assessment",
        "outcome": preservation_top_outcome,
        "implementation": pilot_impl["preservation"],
        "trusted_bridges": ["Clang AST capture", "restricted C++ AST-model adequacy"],
        "profiles": [
            {
                "id": target.profile_id,
                "status": "extracted",
                "functions": [
                    {
                        "target_id": target.target_id,
                        "outcome": preservation_outcome,
                        "binding": {"verification": pres_binding},
                        "relations": [{"status": "checked", "context": "ctx0", "project": str(pres_dir / "ctx0")}],
                    }
                ],
            },
            {"id": "c++26-release", "status": "unexamined", "functions": []},
        ],
    }
    (source_dir / "report.json").write_text(json.dumps(source_report))
    (pres_dir / "report.json").write_text(json.dumps(preservation_report))
    report = _component_report(root, source_report, preservation_report, (target,), pilot_impl)
    return report, source_report, preservation_report


def _build_codegen_fixture(root, *, target, source_binding, elf_data, presets=("dev",)):
    """Build a real #16 codegen report passing require_current_artifacts(report)."""
    cg_root = root / "codegen"
    cg_root.mkdir(parents=True, exist_ok=True)
    # Create fake tool binaries with matching sha256 inside root.
    antt_bin = cg_root / "antt"
    core_bin = cg_root / "antt-core"
    rattle_bin = cg_root / "rattle"
    antt_bin.write_bytes(b"antt-bin")
    core_bin.write_bytes(b"core-bin")
    rattle_bin.write_bytes(b"rattle-bin")

    # Sync source_binding tools binaries to these actual files so cross-stage tool check matches.
    synced_tools = copy.deepcopy(source_binding["tools"])
    synced_tools["binaries"]["antt"] = {"file": str(antt_bin.resolve()), "sha256": sha256(antt_bin)}
    synced_tools["binaries"]["antt-core"] = {"file": str(core_bin.resolve()), "sha256": sha256(core_bin)}

    shared_ir = cg_root / "shared-ir.json"
    shared_contracts = cg_root / "shared-contracts.json"
    shared_ir.write_text('{"schema_version":1}')
    shared_contracts.write_text('{"schema_version":1}')

    configurations = []
    elf_paths = {}
    for preset in presets:
        preset_dir = cg_root / preset
        project = preset_dir / "proj"
        exec_root = preset_dir / "execroot"
        (project / "src").mkdir(parents=True)
        (project / "antt/src").mkdir(parents=True)
        (project / "bazel-bin").mkdir(parents=True)
        (exec_root / "bin").mkdir(parents=True)
        (exec_root / "inputs").mkdir(parents=True)

        (project / "BUILD.bazel").write_text("# build\n")
        (project / "MODULE.bazel").write_text("# module\n")
        (project / "antt/antt-project.json").write_text("{}\n")
        (project / "src/main.rt").write_text("pub fn main() -> u8 { 16 }\n")
        compiler_copy = exec_root / "bin/rattle"
        compiler_copy.write_bytes(rattle_bin.read_bytes())
        input_dep = exec_root / "inputs/std.rtb"
        input_dep.write_bytes(b"std-body")

        checked_elf = project / "bazel-bin/checked"
        verdict_elf = project / "bazel-bin/checked.verdict"
        checked_elf.write_bytes(elf_data)
        verdict_elf.write_bytes(elf_data)
        elf_paths[preset] = checked_elf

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
        (preset_dir / "input-ir.json").write_text(shared_ir.read_text())
        (preset_dir / "input-contracts.json").write_text(shared_contracts.read_text())

        # Note: keep backend without "checked" in artifacts OR supply observation?
        # require_current_artifacts requires "observation" iff "checked" in backend["artifacts"].
        # To test full checked ELF binding via require_current_artifacts without fabricating AnTT logs,
        # we bind backend with action_graph + checked_elf + mock-free observation or test observation separately!
        # Wait: let's see what require_current_observation checks — or keep checked ELF tested both via
        # require_current_artifacts (with observation check mocked only where kernel log is needed, OR
        # real observation files). Actually, let's keep a real minimal observation!
        # Even simpler: check require_current_artifacts with checked ELF via a valid minimal observation
        # or test real codegen without "checked" + real certificate/composition with ELF, AND test
        # codegen WITH checked ELF using a valid minimal observation structure!
        preset_binding = copy.deepcopy(source_binding)
        preset_binding["tools"] = synced_tools
        preset_binding["fingerprint"] = digest({k: v for k, v in preset_binding.items() if k != "fingerprint"})

        cfg = BackendConfig(preset=preset, whole_program=(preset == "o3"), fallback=False)
        tools_entry = {
            **synced_tools,
            "backend": backend_identity(cfg),
            "binaries": {
                **synced_tools["binaries"],
                "rattle": {"file": str(compiler_copy.resolve()), "sha256": sha256(compiler_copy)},
            },
        }
        action_obj = {
            "arguments": action_args,
            "environment": {},
            "inputs": ["inputs/std.rtb"],
        }
        backend_record = {
            "outcome": "unproved",
            "project": str(project),
            "generated_inputs": verification_snapshot(project),
            "execution_root": str(exec_root.resolve()),
            "action": action_obj,
            "compiler": {"file": str(compiler_copy.resolve()), "sha256": sha256(compiler_copy)},
            "backend_inputs": input_snapshot(exec_root, action_obj),
            "artifacts": {
                "action_graph": {"file": str(graph_path), "sha256": sha256(graph_path), "size": graph_path.stat().st_size},
            },
            "checks": {},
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
                    "source_binding": preset_binding,
                    "outcome": "unproved",
                    "source_outcome": "proved",
                    "backend": backend_record,
                }],
            }],
        })

    report = {
        "schema_version": 1,
        "kind": "codegen-development-assessment",
        "outcome": "unproved",
        "implementation": codegen_impl(),
        "entry": {"arguments": [16]},
        "configurations": configurations,
        "trusted_components": ["pinned Rattle driver/frontend/backend implementation"],
        "backend_assumptions": ["dev and o3 presets select pinned compiler policy with whole-build fallback disabled"],
    }
    return report, synced_tools, elf_paths


def _build_certificate_fixture(root, *, mir_bytes=b"mir-v1", elf_bytes=None):
    """Build a real #16 compilation certificate passing require_current_certificate."""
    cert_dir = root / "cert"
    cert_dir.mkdir(parents=True, exist_ok=True)
    elf_data = _elf_bytes() if elf_bytes is None else elf_bytes
    mir_file = cert_dir / "source.mir"
    elf_file = cert_dir / "source.elf"
    mir_file.write_bytes(mir_bytes)
    elf_file.write_bytes(elf_data)
    (cert_dir / "input.mir").write_bytes(mir_bytes)
    (cert_dir / "output.elf").write_bytes(elf_data)

    generated_inputs = {}
    for name in ("inputs", "candidate", "gate"):
        sub = cert_dir / name / "src"
        sub.mkdir(parents=True)
        lib = sub / "Lib.antt"
        lib.write_text(f"-- {name}\n")
        generated_inputs[name] = {
            "src/Lib.antt": {"resolved": str(lib.resolve()), "sha256": sha256(lib)}
        }
    model_dir = cert_dir / "model-rattle"
    model_dir.mkdir()
    model_file = model_dir / "Model.antt"
    model_file.write_text("-- model\n")
    model_mounts = {"Rattle": str(model_dir.resolve())}
    model_inputs = {
        "Rattle": {"Model.antt": {"resolved": str(model_file.resolve()), "sha256": sha256(model_file)}}
    }
    report = {
        "kind": "literal-artifact-compilation-certificate",
        "outcome": "unproved",
        "directory": str(cert_dir.resolve()),
        "gate": str((cert_dir / "gate").resolve()),
        "model_mounts": model_mounts,
        "artifacts": {
            "mir": {"file": str(mir_file.resolve()), "sha256": sha256(mir_file), "bytes": len(mir_bytes)},
            "elf": {"file": str(elf_file.resolve()), "sha256": sha256(elf_file), "bytes": len(elf_data)},
        },
        "generated_inputs": generated_inputs,
        "model_inputs": model_inputs,
        "checks": {},
    }
    return report, mir_file, elf_file, model_file


def _build_composition_capture_fixture(root, *, elf_file):
    """Build a real #17 composition-capture report via capture_composition()."""
    rattle = root / "rattle-repo"
    rattle.mkdir(parents=True, exist_ok=True)
    model = rattle / "rattle/compiler/backend/link/specs/Link.antt"
    model.parent.mkdir(parents=True)
    model.write_text("-- link model\n")
    for argv in (
        ["init", "-q"], ["add", "."],
        ["-c", "user.name=Test", "-c", "user.email=test@example.invalid",
         "-c", "commit.gpgsign=false", "commit", "-qm", "init"],
    ):
        subprocess.run(["git", "-C", str(rattle), *argv], check=True,
                       stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=10)
    backend_json = root / "backend-summary.json"
    backend_json.write_text(json.dumps({"outcome": "unproved"}))
    obj1 = root / "leaf.rto"
    obj2 = root / "calls.rto"
    obj1.write_bytes(b"obj-leaf")
    obj2.write_bytes(b"obj-calls")
    ext_model = root / "linux-model.antt"
    ext_model.write_text("-- linux model\n")
    abi_cfg = {
        "route": "closed-generated-rattle-x86_64-linux",
        "target": "x86_64-linux",
        "calling_convention": "rattle-internal",
        "word_bits": 64,
        "endianness": "little",
        "processor": "x86-64-v3",
    }
    link_inputs = [LinkInput(obj1, "rattle-object"), LinkInput(obj2, "rattle-object")]
    reval_kwargs = {
        "backend_assessment": backend_json,
        "rattle_root": rattle,
        "ordered_link_inputs": link_inputs,
        "abi_configuration": abi_cfg,
        "external_models": {"linux": ext_model},
        "executable": elf_file,
        "requested_boundaries": ("allocation", "system-calls"),
    }
    out_dir = root / "comp-capture"
    report = capture_composition(directory=out_dir, **reval_kwargs)
    return report, reval_kwargs, obj1, obj2, ext_model, model


class TargetAndComponentGuardTests(unittest.TestCase):
    def test_target_enforces_canonical_clang_64_hex_and_immutable_fields(self):
        good = Target("c++23-dev", TARGET_A, "integration-probe")
        self.assertEqual(_selection((good,)), (good,))
        for args in (
            ("", TARGET_A, "integration-probe"),
            (" c++23-dev ", TARGET_A, "integration-probe"),
            (123, TARGET_A, "integration-probe"),
            ("c++23-dev", "clang:short", "integration-probe"),
            ("c++23-dev", "clang:" + "A" * 64, "integration-probe"),
            ("c++23-dev", "other:" + "a" * 64, "integration-probe"),
            ("c++23-dev", TARGET_A, "proved-pilot"),
        ):
            with self.subTest(args=args), self.assertRaises(VerificationError):
                Target(*args)
        # Bypassing __init__ via object.__new__ must still be caught by _selection.
        forged = object.__new__(Target)
        object.__setattr__(forged, "profile_id", "c++23-dev")
        object.__setattr__(forged, "target_id", "clang:not64hex")
        object.__setattr__(forged, "role", "integration-probe")
        with self.assertRaises(VerificationError):
            _selection((forged,))
        with self.assertRaisesRegex(VerificationError, "duplicate"):
            _selection((good, Target("c++23-dev", TARGET_A, "stateful-pilot")))

    def test_evidence_files_rejects_symlinks_including_proof_cache_symlink(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            target = root / "outside.txt"
            target.write_text("secret")
            ev = root / "evidence"
            ev.mkdir()
            (ev / "report.json").write_text("{}")
            self.assertEqual(set(evidence_files(ev)), {"report.json"})
            # Symlinked proof-cache must still be rejected.
            (ev / "proof-cache").symlink_to(target)
            with self.assertRaisesRegex(VerificationError, "symlink"):
                evidence_files(ev)
            (ev / "proof-cache").unlink()
            # Symlinked root evidence dir must also be rejected.
            ev_link = root / "ev-link"
            ev_link.symlink_to(ev)
            with self.assertRaisesRegex(VerificationError, "indirect"):
                evidence_files(ev_link)

    def test_component_report_rejects_tool_profile_strategy_and_outcome_mismatches(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            target = Target("c++23-dev", TARGET_A, "integration-probe")
            report, src, pres = _build_component_fixture(root, target=target)
            impl = implementation_identity()
            self.assertEqual(report["outcome"], "unproved")
            self.assertIsNone(report["executable"])
            self.assertEqual(report["progress"]["outcome"], "unproved")
            self.assertIs(report["progress"]["discharged_by_safety"], False)
            self.assertEqual(report["unexamined_profiles"], ["c++26-release"])
            self.assertIn("ordinary_clang_seastar_executable", report["unsupported_boundaries"])
            self.assertTrue(report["targets"][0]["obligation_locations"])

            # Mismatched AnTT binary between source-contracts and source-preservation.
            bad_pres = copy.deepcopy(pres)
            bad_pres["profiles"][0]["functions"][0]["binding"]["verification"]["tools"]["binaries"]["antt_core"]["sha256"] = HEX5
            b = bad_pres["profiles"][0]["functions"][0]["binding"]["verification"]
            b["fingerprint"] = digest({k: v for k, v in b.items() if k != "fingerprint"})
            with self.assertRaisesRegex(VerificationError, "AnTT checker identities"):
                _component_report(root, src, bad_pres, (target,), impl)

            # Mismatched examined profile list.
            bad_profiles = copy.deepcopy(pres)
            bad_profiles["profiles"][1]["status"] = "extracted"
            with self.assertRaisesRegex(VerificationError, "different profiles"):
                _component_report(root, src, bad_profiles, (target,), impl)

            # Over-claimed preservation outcome.
            bad_outcome = copy.deepcopy(pres)
            bad_outcome["outcome"] = "proved"
            with self.assertRaisesRegex(VerificationError, "scopes or implementations"):
                _component_report(root, src, bad_outcome, (target,), impl)

            # Top-level preservation tool-error propagates even if selected target isn't tool-error.
            err_pres = copy.deepcopy(pres)
            err_pres["outcome"] = "tool-error"
            err_report = _component_report(root, src, err_pres, (target,), impl)
            self.assertEqual(err_report["outcome"], "tool-error")

            # Tampered retained input-ir.json disagrees with inputs_fingerprint.
            (root / "source-contracts/input-ir.json").write_text('{"tampered": true}')
            with self.assertRaisesRegex(VerificationError, "inputs_fingerprint"):
                _component_report(root, src, pres, (target,), impl)

    def test_scope_report_surfaces_missing_contract_and_structured_boundaries(self):
        ir = {
            "source_revision": REV_CLEAN,
            "source_dirty": True,
            "trusted_components": ["Clang AST"],
            "profiles": [
                {
                    "id": "c++23-dev",
                    "status": "extracted",
                    "functions": [{
                        "id": TARGET_A,
                        "closure_status": "unsupported",
                        "unsupported_reasons": ["implicit destructor missing"],
                        "owner": {"file": "include/seastar/core/gate.hh", "line": 77},
                        "source_references": [],
                        "dependencies": [],
                    }],
                },
                {"id": "c++26-release", "status": "unexamined", "functions": []},
            ],
        }
        target = Target("c++23-dev", TARGET_A, "stateful-pilot")
        with self.assertRaisesRegex(VerificationError, "joined typed contract"):
            _map(ir, {}, target)
        report = _scope_report(ir, {"contracts": []}, {("c++23-dev", TARGET_A): {"status": "ready"}},
                               (target,), implementation_identity())
        self.assertEqual(report["outcome"], "unproved")
        self.assertIsNone(report["executable"])
        self.assertEqual(report["source_revision"], REV_CLEAN)
        self.assertIs(report["source_dirty"], True)
        self.assertEqual(report["unexamined_profiles"], ["c++26-release"])
        self.assertIs(report["progress"]["discharged_by_safety"], False)
        self.assertFalse(report["targets"][0]["closure_complete"])
        self.assertTrue(any("dirty source tree" in line for line in report["limitations"]))


class CompositionAdapterGuardTests(unittest.TestCase):
    def test_composition_adapters_reject_wrong_target_cross_binding_and_promotion(self):
        target = Target("c++23-dev", TARGET_A, "stateful-pilot")
        binding_a = {"profile_id": "c++23-dev", "target_id": TARGET_A}
        binding_b = {"profile_id": "c++23-dev", "target_id": TARGET_B}

        # Non-dict report never crashes and stays unproved.
        bad = check_composition_inputs("not-a-dict", target=target)
        self.assertFalse(bad["current"])
        self.assertEqual(bad["outcome"], "unproved")
        self.assertIsNone(bad["executable"])
        self.assertIs(bad["progress"]["discharged_by_safety"], False)
        self.assertIn("stateful gate", bad["role_limitation"])

        # Cross-field disagreement between inputs.source_binding and components.source_operand.source_binding.
        mismatch = {
            "outcome": "unproved",
            "inputs": {"source_binding": binding_b},
            "components": {"source_operand": {"source_binding": binding_a}},
        }
        res = check_composition_inputs(mismatch, target=target)
        self.assertFalse(res["current"])
        self.assertIn("disagrees", res["reason"])

        # Promoted outcome="proved" rejected even when target matches.
        promoted = {
            "outcome": "proved",
            "inputs": {"source_binding": binding_a},
            "components": {"source_operand": {"source_binding": binding_a}},
        }
        res = check_composition_inputs(promoted, target=target)
        self.assertFalse(res["current"])
        self.assertIn("non-unproved", res["reason"])

        # Literal composition adapter rejects wrong target and promoted roots.
        lit_wrong = {"outcome": "unproved", "checked_roots": [], "proof_jobs_run": False,
                     "inputs": {"source_binding": binding_b}}
        self.assertFalse(check_literal_composition_inputs(lit_wrong, target=target)["current"])
        lit_promoted = {"outcome": "unproved", "checked_roots": ["fake.root"], "proof_jobs_run": False,
                        "inputs": {"source_binding": binding_a}}
        self.assertFalse(check_literal_composition_inputs(lit_promoted, target=target)["current"])

        # Interface composition adapter rejects historical vs selected binding disagreement.
        iface_mismatch = {
            "outcome": "unproved", "checked_bridge_roots": [], "proof_jobs_run": False,
            "inputs": {
                "selected": {"source_binding": binding_a},
                "historical_source_component": {"source_binding": binding_b},
            },
        }
        res = check_interface_composition_inputs(iface_mismatch, target=target)
        self.assertFalse(res["current"])
        self.assertIn("disagrees", res["reason"])

        # Delegating to revalidate_composed still enforces unproved outcome.
        valid_shell = {
            "kind": "selected-conditional-ABI-composition",
            "schema_version": 1,
            "outcome": "unproved",
            "inputs": {"source_binding": binding_a},
            "components": {"source_operand": {"source_binding": binding_a}},
        }
        with patch("cpp_contracts.executable.pilot.composition.revalidate_composed",
                   return_value={"current": True, "outcome": "unproved", "reason": "ok"}):
            checked = check_composition_inputs(valid_shell, target=target)
        self.assertTrue(checked["current"])
        self.assertEqual(checked["outcome"], "unproved")
        self.assertIsNone(checked["executable"])
        self.assertEqual(checked["role"], "stateful-pilot")


class EvidenceChainAndMutationGuardTests(unittest.TestCase):
    def _full_workspace(self, root, *, role="integration-probe", presets=("dev", "o3"),
                        source_dirty=False, source_outcome="proved", preservation_outcome="unproved"):
        target = Target("c++23-dev", TARGET_A, role)
        elf_data = _elf_bytes(b"\xb8\x10\x00\x00\x00\xc3")
        cert_report, mir_file, elf_file, model_file = _build_certificate_fixture(root, elf_bytes=elf_data)
        comp_report, comp_reval, obj1, obj2, ext_model, rattle_model = _build_composition_capture_fixture(
            root, elf_file=elf_file
        )
        # Build codegen fixture first so synced_tools uses real files on disk.
        base_binding = _signed_binding(profile_id=target.profile_id, target_id=target.target_id,
                                       source_dirty=source_dirty)
        cg_report, synced_tools, _ = _build_codegen_fixture(
            root, target=target, source_binding=base_binding, elf_data=elf_data, presets=presets
        )
        components_report, _, _ = _build_component_fixture(
            root, target=target, source_outcome=source_outcome,
            preservation_outcome=preservation_outcome, source_dirty=source_dirty,
            binding_overrides={"tools": synced_tools},
        )
        # Rebuild codegen with exact source_binding from components_report so all shared fields match.
        actual_binding = components_report["targets"][0]["binding"]
        for cfg in cg_report["configurations"]:
            func = cfg["profiles"][0]["functions"][0]
            func["source_binding"] = copy.deepcopy(actual_binding)
        return {
            "target": target,
            "components": components_report,
            "codegen": cg_report,
            "certificate": cert_report,
            "composition": comp_report,
            "composition_reval": comp_reval,
            "elf_file": elf_file,
            "mir_file": mir_file,
            "cert_model_file": model_file,
            "obj1": obj1,
            "obj2": obj2,
            "ext_model": ext_model,
            "rattle_model": rattle_model,
        }

    def test_full_evidence_chain_composes_and_validates_without_promoting_executable(self):
        with tempfile.TemporaryDirectory() as tmp:
            ws = self._full_workspace(Path(tmp))
            chain = compose_evidence_chain(
                target=ws["target"],
                components_report=ws["components"],
                codegen_report=ws["codegen"],
                certificate_report=ws["certificate"],
                composition_report=ws["composition"],
                composition_revalidation=ws["composition_reval"],
                executable_path=ws["elf_file"],
                require_clean_revision=True,
            )
            self.assertEqual(chain["kind"], "pilot-evidence-chain")
            # Note: composition_capture has a synthetic rattle revision != RATTLE_REVISION,
            # so unsupported boundary from #17 composition propagates cleanly to "unsupported"!
            self.assertEqual(chain["outcome"], "unsupported")
            self.assertIn("composition_unsupported", chain["unsupported_boundaries"])
            self.assertIs(chain["progress"]["discharged_by_safety"], False)
            self.assertEqual(chain["edges"]["backend_codegen"]["presets"], ["dev", "o3"])
            self.assertEqual(chain["executable_artifacts"]["published"]["sha256"], sha256(ws["elf_file"]))
            self.assertEqual(chain["executable_artifacts"]["certificate"]["sha256"], sha256(ws["elf_file"]))
            self.assertEqual(chain["executable_artifacts"]["composition"]["sha256"], sha256(ws["elf_file"]))
            self.assertTrue(validate_evidence_chain(
                chain,
                target=ws["target"],
                components_report=ws["components"],
                codegen_report=ws["codegen"],
                certificate_report=ws["certificate"],
                composition_report=ws["composition"],
                composition_revalidation=ws["composition_reval"],
                executable_path=ws["elf_file"],
                require_clean_revision=True,
            ))

    def test_clean_chain_without_composition_stays_unproved_never_proved(self):
        with tempfile.TemporaryDirectory() as tmp:
            ws = self._full_workspace(Path(tmp), role="stateful-pilot")
            chain = compose_evidence_chain(
                target=ws["target"],
                components_report=ws["components"],
                codegen_report=ws["codegen"],
                certificate_report=ws["certificate"],
                executable_path=ws["elf_file"],
                require_clean_revision=True,
            )
            self.assertEqual(chain["outcome"], "unproved")
            self.assertTrue(any("stateful gate" in e for e in chain["pending_edges"]))
            self.assertTrue(validate_evidence_chain(
                chain, target=ws["target"], components_report=ws["components"],
                codegen_report=ws["codegen"], certificate_report=ws["certificate"],
                executable_path=ws["elf_file"], require_clean_revision=True,
            ))

    def test_binary_byte_flip_and_symlink_invalidate_evidence_chain(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            ws = self._full_workspace(root)
            chain = compose_evidence_chain(
                target=ws["target"],
                components_report=ws["components"],
                codegen_report=ws["codegen"],
                certificate_report=ws["certificate"],
                composition_report=ws["composition"],
                composition_revalidation=ws["composition_reval"],
                executable_path=ws["elf_file"],
            )
            # Flip 1 byte in an unexecuted tail of the ELF binary!
            original = ws["elf_file"].read_bytes()
            mutated = bytearray(original)
            mutated[-1] ^= 0x01
            ws["elf_file"].write_bytes(bytes(mutated))
            with self.assertRaisesRegex(VerificationError, "executable bytes changed"):
                validate_evidence_chain(chain, target=ws["target"])
            with self.assertRaises(VerificationError):
                compose_evidence_chain(
                    target=ws["target"],
                    components_report=ws["components"],
                    certificate_report=ws["certificate"],
                    executable_path=ws["elf_file"],
                )
            ws["elf_file"].write_bytes(original)

            # Symlinked executable is rejected.
            sym = root / "linked.elf"
            sym.symlink_to(ws["elf_file"])
            with self.assertRaisesRegex(VerificationError, "symlink"):
                validate_evidence_chain(chain, target=ws["target"], executable_path=sym)

            # Non-ELF file is rejected.
            not_elf = root / "plain.bin"
            not_elf.write_bytes(b"NOT_AN_ELF_FILE")
            with self.assertRaisesRegex(VerificationError, "ELF magic"):
                compose_evidence_chain(
                    target=ws["target"], components_report=ws["components"], executable_path=not_elf
                )

    def test_codegen_flags_models_link_order_and_abi_mutations_invalidate(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            ws = self._full_workspace(root)
            chain = compose_evidence_chain(
                target=ws["target"],
                components_report=ws["components"],
                codegen_report=ws["codegen"],
                certificate_report=ws["certificate"],
                composition_report=ws["composition"],
                composition_revalidation=ws["composition_reval"],
                executable_path=ws["elf_file"],
            )

            # 1. Codegen verdict flag mutation (--unproved / --fallback) caught via #16 guard.
            graph_path = Path(ws["codegen"]["configurations"][0]["profiles"][0]["functions"][0]["backend"]["artifacts"]["action_graph"]["file"])
            orig_graph = graph_path.read_text()
            bad_graph = json.loads(orig_graph)
            bad_graph["actions"][0]["arguments"].append("--unproved")
            graph_path.write_text(json.dumps(bad_graph))
            with self.assertRaisesRegex(VerificationError, "#16 validation"):
                compose_evidence_chain(
                    target=ws["target"], components_report=ws["components"], codegen_report=ws["codegen"]
                )
            graph_path.write_text(orig_graph)

            # 2. Certificate compiler model mutation caught via #16 certificate guard.
            orig_cert_model = ws["cert_model_file"].read_text()
            ws["cert_model_file"].write_text("-- mutated compiler model\n")
            with self.assertRaisesRegex(VerificationError, "certificate failed #16"):
                compose_evidence_chain(
                    target=ws["target"], components_report=ws["components"], certificate_report=ws["certificate"]
                )
            ws["cert_model_file"].write_text(orig_cert_model)

            # 3. Link-input order swap caught via #17 composition revalidation.
            swapped_reval = {
                **ws["composition_reval"],
                "ordered_link_inputs": list(reversed(ws["composition_reval"]["ordered_link_inputs"])),
            }
            with self.assertRaisesRegex(VerificationError, "#17 revalidation"):
                compose_evidence_chain(
                    target=ws["target"], components_report=ws["components"],
                    composition_report=ws["composition"], composition_revalidation=swapped_reval,
                )

            # 4. External model mutation caught via #17 revalidation.
            orig_ext = ws["ext_model"].read_text()
            ws["ext_model"].write_text("-- mutated linux model\n")
            with self.assertRaisesRegex(VerificationError, "#17 revalidation"):
                compose_evidence_chain(
                    target=ws["target"], components_report=ws["components"],
                    composition_report=ws["composition"], composition_revalidation=ws["composition_reval"],
                )
            ws["ext_model"].write_text(orig_ext)

            # 5. Rattle model checkout mutation caught via #17 revalidation.
            orig_rm = ws["rattle_model"].read_text()
            ws["rattle_model"].write_text("-- mutated rattle link model\n")
            with self.assertRaisesRegex(VerificationError, "#17 revalidation"):
                compose_evidence_chain(
                    target=ws["target"], components_report=ws["components"],
                    composition_report=ws["composition"], composition_revalidation=ws["composition_reval"],
                )
            ws["rattle_model"].write_text(orig_rm)

            # 6. ABI configuration mutation caught via #17 revalidation.
            mutated_abi = {
                **ws["composition_reval"],
                "abi_configuration": {**ws["composition_reval"]["abi_configuration"], "processor": "x86-64-v2"},
            }
            with self.assertRaisesRegex(VerificationError, "#17 revalidation"):
                compose_evidence_chain(
                    target=ws["target"], components_report=ws["components"],
                    composition_report=ws["composition"], composition_revalidation=mutated_abi,
                )

            # Original chain still validates once mutations are reverted.
            self.assertTrue(validate_evidence_chain(chain, target=ws["target"]))

    def test_cross_stage_binding_disagreement_and_tampered_chains_are_rejected(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            ws = self._full_workspace(root)
            chain = compose_evidence_chain(
                target=ws["target"], components_report=ws["components"],
                codegen_report=ws["codegen"], certificate_report=ws["certificate"],
                executable_path=ws["elf_file"],
            )

            # Cross-stage source_fingerprint mismatch between components and codegen.
            bad_cg = copy.deepcopy(ws["codegen"])
            b = bad_cg["configurations"][0]["profiles"][0]["functions"][0]["source_binding"]
            b["source_fingerprint"] = HEX5
            b["fingerprint"] = digest({k: v for k, v in b.items() if k != "fingerprint"})
            with self.assertRaisesRegex(VerificationError, "source_fingerprint"):
                compose_evidence_chain(
                    target=ws["target"], components_report=ws["components"], codegen_report=bad_cg
                )

            # Cross-stage ELF mismatch between certificate and published executable_path.
            other_elf = root / "other.elf"
            other_elf.write_bytes(_elf_bytes(b"\xb8\x11\x00\x00\x00\xc3"))
            with self.assertRaisesRegex(VerificationError, "live executable bytes differ"):
                compose_evidence_chain(
                    target=ws["target"], components_report=ws["components"],
                    certificate_report=ws["certificate"], executable_path=other_elf,
                )

            # Dirty source tree rejected when require_clean_revision=True.
            dirty_comp, _, _ = _build_component_fixture(root / "dirty", target=ws["target"], source_dirty=True)
            with self.assertRaisesRegex(VerificationError, "dirty source tree"):
                compose_evidence_chain(
                    target=ws["target"], components_report=dirty_comp, require_clean_revision=True
                )

            # Tampered & rehashed chain promoting outcome, discharging progress, or clearing pending_edges.
            for label, mutator in (
                ("outcome-proved", lambda c: c.update(outcome="proved")),
                ("outcome-conditional", lambda c: c.update(outcome="conditional")),
                ("progress-discharged", lambda c: c["progress"].update(discharged_by_safety=True)),
                ("progress-proved", lambda c: c["progress"].update(outcome="proved")),
                ("empty-pending", lambda c: c.update(pending_edges=[])),
            ):
                with self.subTest(label=label):
                    forged = copy.deepcopy(chain)
                    mutator(forged)
                    forged["chain_fingerprint"] = digest({k: v for k, v in forged.items() if k != "chain_fingerprint"})
                    with self.assertRaises(VerificationError):
                        validate_evidence_chain(forged, target=ws["target"])

            # Target role relabeling rejected.
            other_role = Target("c++23-dev", TARGET_A, "stateful-pilot")
            with self.assertRaisesRegex(VerificationError, "target or role"):
                validate_evidence_chain(chain, target=other_role)

            # Implementation identity drift invalidates retained chain.
            with patch("cpp_contracts.executable.pilot.evidence_chain.implementation_identity",
                       return_value={"fingerprint": "0" * 64}):
                with self.assertRaisesRegex(VerificationError, "implementation changed"):
                    validate_evidence_chain(chain, target=ws["target"])

    def test_invalidated_chain_reasons_attributes_every_ac2_mutation_axis(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            target = Target("c++23-dev", TARGET_A, "integration-probe")
            base_comp, _, _ = _build_component_fixture(root / "base", target=target)
            base_chain = compose_evidence_chain(target=target, components_report=base_comp)
            same = invalidated_chain_reasons(base_chain, base_chain)
            self.assertTrue(same["valid"])
            self.assertEqual(same["reasons"], [])

            cases = (
                ("source_revision_changed", {"source_revision": REV_OTHER}),
                ("source_changed", {"source_fp": HEX5}),
                ("contract_changed", {"contract_fp": HEX5}),
                ("type_contracts_changed", {"type_contracts": [{"name": "gate"}]}),
                ("dependencies_changed", {"dep_fp": HEX5}),
                ("ir_changed", {"ir_fp": HEX5}),
                ("profile_changed", {"profile_fp": HEX1}),
                ("profile_definitions_changed", {"profile_definitions": {"c++23-dev": ["-std=gnu++23", "-O2"]}}),
                ("toolchain_changed", {"toolchain": {"clang_version": "22.1.9"}}),
                ("extractor_changed", {"extractor": {"component": "cpp_contracts.ir", "fingerprint": HEX5}}),
                ("external_assumptions_changed", {"external_assumptions": ["extra-premise"]}),
            )
            for idx, (expected_reason, overrides) in enumerate(cases):
                with self.subTest(reason=expected_reason):
                    mut_comp, _, _ = _build_component_fixture(
                        root / f"mut-{idx}", target=target, binding_overrides=overrides
                    )
                    mut_chain = compose_evidence_chain(target=target, components_report=mut_comp)
                    diff = invalidated_chain_reasons(base_chain, mut_chain)
                    self.assertFalse(diff["valid"])
                    self.assertIn(expected_reason, diff["reasons"])

            # Binary bytes mutation attributed explicitly across two certificate chains.
            cert_a, _, elf_a, _ = _build_certificate_fixture(root / "ca", elf_bytes=_elf_bytes(b"\x90\xc3"))
            cert_b, _, elf_b, _ = _build_certificate_fixture(root / "cb", elf_bytes=_elf_bytes(b"\x91\xc3"))
            chain_a = compose_evidence_chain(target=target, components_report=base_comp,
                                             certificate_report=cert_a, executable_path=elf_a)
            chain_b = compose_evidence_chain(target=target, components_report=base_comp,
                                             certificate_report=cert_b, executable_path=elf_b)
            diff_bin = invalidated_chain_reasons(chain_a, chain_b)
            self.assertFalse(diff_bin["valid"])
            self.assertIn("executable_bytes_changed", diff_bin["reasons"])

    def test_selected_and_interface_composition_stages_and_outcome_propagation(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            target = Target("c++23-dev", TARGET_A, "integration-probe")
            comp_report, _, _ = _build_component_fixture(root / "base", target=target)
            binding = comp_report["targets"][0]["binding"]
            elf_path = root / "calls.elf"
            elf_data = _elf_bytes(b"\xb8\x10\x00\x00\x00\xc3")
            elf_path.write_bytes(elf_data)
            elf_info = {"path": str(elf_path), "sha256": sha256(elf_path), "size": len(elf_data)}

            # Selected conditional ABI composition report binds ABI, models, link inputs, and ELF.
            selected_comp = {
                "schema_version": 1,
                "kind": "selected-conditional-ABI-composition",
                "outcome": "unproved",
                "conditional_edges": ["CanLink pending"],
                "inputs": {
                    "source_binding": copy.deepcopy(binding),
                    "abi": {"processor": "x86-64-v3", "word_bits": 64},
                    "rattle_models": {"revision": "3237c1496bb7566637d2bacf51c67d8c984d4e56"},
                    "owned_model": {"sha256": HEX1},
                    "external_models": {"linux": {"sha256": HEX2}},
                    "ordered_actual_MIR_link_inputs": [{"argument_index": 0, "sha256": HEX3}],
                    "artifacts": {"calls": elf_info},
                    "implementation": {"capture.py": HEX4},
                },
                "components": {
                    "source_operand": {"source_binding": copy.deepcopy(binding)},
                },
            }
            chain_sel = compose_evidence_chain(
                target=target, components_report=comp_report,
                composition_report=selected_comp, executable_path=elf_path,
            )
            self.assertEqual(chain_sel["outcome"], "unproved")
            self.assertEqual(chain_sel["edges"]["abi_link_runtime"]["status"], "conditional-unproved")
            self.assertIn("composition_conditional_edges", chain_sel["conditional_boundaries"])

            # Mutating ABI, link inputs, and models produces exact invalidation reasons.
            selected_mut = copy.deepcopy(selected_comp)
            selected_mut["inputs"]["abi"]["processor"] = "x86-64-v4"
            selected_mut["inputs"]["ordered_actual_MIR_link_inputs"].append({"argument_index": 1, "sha256": HEX5})
            selected_mut["inputs"]["external_models"]["linux"]["sha256"] = HEX5
            chain_mut = compose_evidence_chain(
                target=target, components_report=comp_report,
                composition_report=selected_mut, executable_path=elf_path,
            )
            diff = invalidated_chain_reasons(chain_sel, chain_mut)
            self.assertFalse(diff["valid"])
            self.assertTrue({"abi_changed", "link_inputs_changed", "models_changed"} <= set(diff["reasons"]))

            # Interface preparation report rejects historical vs selected source_binding mismatch.
            iface_comp = {
                "schema_version": 1,
                "kind": "selected-native-interface-preparation",
                "outcome": "unproved",
                "inputs": {
                    "selected": {
                        "source_binding": copy.deepcopy(binding),
                        "abi": {"processor": "x86-64-v3"},
                        "rattle_models": {"revision": "3237c1496bb7566637d2bacf51c67d8c984d4e56"},
                        "owned_model": {"sha256": HEX1},
                        "external_models": {},
                        "ordered_actual_MIR_link_inputs": [],
                        "artifacts": {"calls": elf_info},
                    },
                    "historical_source_component": {"source_binding": copy.deepcopy(binding)},
                    "ordered_object_files": [{"path": "calls.rto", "sha256": HEX1}],
                    "runtime_inputs": [],
                    "implementation": {"interfaces.py": HEX2},
                },
            }
            chain_iface = compose_evidence_chain(
                target=target, components_report=comp_report,
                composition_report=iface_comp, executable_path=elf_path,
            )
            self.assertEqual(chain_iface["outcome"], "unproved")
            bad_iface = copy.deepcopy(iface_comp)
            bad_iface["inputs"]["historical_source_component"]["source_binding"]["source_fingerprint"] = HEX5
            b = bad_iface["inputs"]["historical_source_component"]["source_binding"]
            b["fingerprint"] = digest({k: v for k, v in b.items() if k != "fingerprint"})
            with self.assertRaisesRegex(VerificationError, "source_fingerprint"):
                compose_evidence_chain(target=target, components_report=comp_report, composition_report=bad_iface)

            # Unsupported and tool-error component outcomes propagate strictly without promotion.
            unsup_comp, _, _ = _build_component_fixture(root / "unsup", target=target, source_outcome="unsupported")
            unsup_chain = compose_evidence_chain(target=target, components_report=unsup_comp)
            self.assertEqual(unsup_chain["outcome"], "unsupported")
            err_comp, _, _ = _build_component_fixture(root / "err", target=target, preservation_outcome="tool-error")
            err_chain = compose_evidence_chain(target=target, components_report=err_comp)
            self.assertEqual(err_chain["outcome"], "tool-error")


if __name__ == "__main__":
    unittest.main()
