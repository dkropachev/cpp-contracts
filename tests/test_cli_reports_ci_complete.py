"""Comprehensive zero-skip acceptance tests for Issue #13 (CLI, reports, and CI)."""

import contextlib
import copy
import hashlib
import io
import json
from pathlib import Path
import re
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT / "scripts") not in sys.path:
    sys.path.insert(0, str(ROOT / "scripts"))

import ci
from cpp_contracts import cli
from cpp_contracts.asynchronous import assess_async_suite, assess_profile_entry
from cpp_contracts.executable.codegen.bridge import BRIDGE_KIND
from cpp_contracts.executable.composition import (
    CallSignature,
    DefinedSymbol,
    ExternalModelSpec,
    ImportedSymbol,
    LINUX_X86_64_SYSV_ABI,
    LinkedComponent,
    RuntimeIdentity,
    TrustedExternalDeclaration,
    U32_TYPE,
    assess_abi_linking_boundaries,
    default_closed_boundaries,
)
from cpp_contracts.incremental import (
    EvidenceStoreError,
    compute_proof_input_key,
    lookup_checked_evidence,
    select_affected_contracts,
    store_checked_evidence,
)
from cpp_contracts.inventory.extract import digest
from cpp_contracts.preservation.check import SUMMARY_KIND, construct_coverage
from cpp_contracts.preservation.state import SEMANTICS as PRESERVATION_SEMANTICS
from cpp_contracts.reports import (
    INCOMPLETE_OMITTED_KINDS,
    OUTCOMES,
    combine_reports,
    overview,
    render_text,
    summarize,
)
from cpp_contracts.runs import Run, RunError, fingerprint, load_run, require_completed_run
from cpp_contracts.shared.schema import unit_fingerprint
from tests.test_shared_interface import hex64, make_add_unit, make_bundle, make_min_unit


def _invoke_cli(argv):
    stdout, stderr = io.StringIO(), io.StringIO()
    with contextlib.redirect_stdout(stdout), contextlib.redirect_stderr(stderr):
        code = cli.main(list(argv))
    return code, stdout.getvalue(), stderr.getvalue()


def _make_coverage_report(*, status="passed", completeness="complete-in-inventoried-inputs",
                          proof_status="unproved", source_revision="a" * 40, source_dirty=False):
    profiles = [
        {"id": "c++23-dev", "status": "inventoried", "reason": None},
        {"id": "c++23-release", "status": "unexamined", "reason": "not selected"},
        {"id": "c++26-dev", "status": "unexamined", "reason": "not selected"},
    ]
    return {
        "schema_version": 1,
        "kind": "annotation-coverage",
        "status": status,
        "source_revision": source_revision,
        "source_dirty": source_dirty,
        "declared_profiles": ["c++23-dev", "c++23-release", "c++26-dev"],
        "examined_profiles": ["c++23-dev"],
        "unexamined_profiles": ["c++23-release", "c++26-dev"],
        "profiles": profiles,
        "annotation_completeness": completeness,
        "counts": {"backlog": 0, "complete": 2, "required": 0},
        "whole_library_status": "scoped",
        "proof_status": proof_status,
        "diagnostics": [],
    }


def _make_verification_and_ir(*, status="proved", outcome="proved", source_revision="a" * 40,
                              source_dirty=False, match_ir_fingerprints=True):
    target_id = "clang:" + "1" * 64
    src_fp = "2" * 64
    dep_fp = "3" * 64
    ir_fp = "4" * 64
    ir = {
        "schema_version": 1,
        "kind": "verification-ir",
        "semantics": "cpp-contracts.scalar-cpp23.v1",
        "implementation": {"fingerprint": "5" * 64},
        "profiles": [
            {
                "id": "c++23-dev",
                "status": "extracted",
                "functions": [
                    {
                        "id": target_id,
                        "source_fingerprint": src_fp,
                        "dependency_fingerprint": dep_fp,
                        "ir_fingerprint": ir_fp if match_ir_fingerprints else "f" * 64,
                        "closure_status": "extracted",
                        "dependencies": [{"target_id": "clang:" + "9" * 64, "kind": "internal"}],
                    }
                ],
            },
            {"id": "c++23-release", "status": "unexamined", "reason": "not selected", "functions": []},
        ],
    }
    verification = {
        "schema_version": 1,
        "kind": "checked-verification",
        "status": status,
        "proof_scope": "full",
        "source_revision": source_revision,
        "source_dirty": source_dirty,
        "trusted_components": ["pinned-clang-22.1.8", "rattle-kernel"],
        "external_assumptions": ["bounded-allocator"],
        "progress": {"status": "unproved", "premises": ["fair-scheduler"], "discharged_by_safety_suite": False},
        "profiles": [
            {
                "id": "c++23-dev",
                "status": "checked",
                "functions": [
                    {
                        "target_id": target_id,
                        "qualified_name": "demo::bounded_inc",
                        "source": {"file": "src/demo.cc", "line": 42},
                        "annotation_status": "ready",
                        "outcome": outcome,
                        "binding": {
                            "source_revision": source_revision,
                            "source_dirty": source_dirty,
                            "source_fingerprint": src_fp,
                            "dependency_fingerprint": dep_fp,
                            "ir_fingerprint": ir_fp,
                            "external_assumptions": ["no-reentrant-signal"],
                        },
                        "checks": {
                            "source_contract": {"status": "checked"},
                            "ir_to_rattle_mir": {"status": "checked"},
                        },
                        "obligations": {
                            "source_contract": "proofs/src/Lib.antt",
                            "ir_to_rattle_mir": "proofs/src/main.rt",
                        },
                    }
                ],
            },
            {"id": "c++23-release", "status": "unexamined", "reason": "not selected", "functions": []},
        ],
    }
    return verification, ir


def _make_async_assessment(*, source_revision="a" * 40):
    fn_id = "clang:" + "a" * 64
    profile = {
        "id": "c++23-dev",
        "status": "extracted",
        "functions": [
            {
                "id": fn_id,
                "qualified_name": "demo::async_step",
                "extraction_status": "extracted",
                "closure_status": "extracted",
                "ir_fingerprint": "7" * 64,
                "obligations": ["memory-safety", "cleanup", "shard-affinity"],
                "assumptions": [],
                "dependencies": [],
            }
        ],
    }
    entry = assess_profile_entry(
        profile,
        fn_id,
        source_revision=source_revision,
        source_artifact="b" * 64,
    )
    suite = assess_async_suite(
        profile,
        [{"function_id": fn_id}],
        source_revision=source_revision,
        source_artifact="b" * 64,
    )
    return entry, suite


def _make_preservation_summary(*, outcome="unproved", unsupported_constructs=()):
    semantics = PRESERVATION_SEMANTICS
    payload = {
        "schema_version": 1,
        "kind": SUMMARY_KIND,
        "semantics": semantics,
        "outcome": outcome,
        "inputs_fingerprint": "1" * 64,
        "implementation_fingerprint": "2" * 64,
        "verification_implementation_fingerprint": "3" * 64,
        "tools": {"repository_revision": "4" * 40},
        "configuration": {"builtin_targets": []},
        "construct_coverage": construct_coverage(semantics),
        "compiler_inputs": {
            "toolchain": {"clang_version": "22.1.8"},
            "profile_definitions": {"dialects": ["c++23"], "modes": ["dev"]},
            "profiles": [
                {"id": "c++23-dev", "status": "extracted", "input_fingerprint": "5" * 64, "compiler_flags": {}},
                {"id": "c++23-release", "status": "unexamined", "input_fingerprint": None, "compiler_flags": {}},
            ],
        },
        "functions": [
            {
                "profile_id": "c++23-dev",
                "target_id": "clang:" + "1" * 64,
                "outcome": outcome,
                "checked_contexts": 1,
                "total_relations": 1,
                "unsupported_reason": "unsupported construct" if unsupported_constructs else None,
                "unsupported_dependencies": [],
                "assumptions": ["preservation-frame-assumption"],
            }
        ],
        "assumptions": {
            "external_assumptions": ["preservation-frame-assumption"],
            "function_assumptions": {"c++23-dev:clang:" + "1" * 64: ["preservation-frame-assumption"]},
        },
        "unsupported_constructs": list(unsupported_constructs),
        "trusted_bridges": ["ast-to-ir-bridge"],
        "required_pending": [],
        "counts": {
            "total_functions": 1,
            "checked_relations": 1,
            "total_relations": 1,
            "unproved_functions": 1 if outcome == "unproved" else 0,
            "unsupported_functions": 0,
            "incomplete_functions": 0,
            "tool_error_functions": 1 if outcome == "tool-error" else 0,
        },
        "propagates_unsupported": bool(unsupported_constructs),
    }
    return {**payload, "fingerprint": digest(payload)}


def _make_codegen_bridge(*, outcome="unproved", source_revision="a" * 40, source_dirty=False):
    body = {
        "schema_version": 1,
        "kind": BRIDGE_KIND,
        "outcome": outcome,
        "correspondence_status": "checked",
        "profile_id": "c++23-dev",
        "target_id": "clang:" + "1" * 64,
        "expected_presets": ["dev", "o3"],
        "preservation": {
            "outcome": "unproved",
            "function_outcome": "unproved",
            "semantics": "cpp-contracts.record-lifetime-cpp23.v6",
            "inputs_fingerprint": "1" * 64,
            "ast_observations": [],
            "source_fingerprint": "2" * 64,
            "contract_fingerprint": "3" * 64,
            "ir_fingerprint": "4" * 64,
            "profile_input_fingerprint": "5" * 64,
            "source_revision": source_revision,
            "source_dirty": source_dirty,
            "relations": {},
        },
        "presets": {},
        "supported_transformations": [],
        "unsupported_transformations": [],
        "unsupported_observed": [],
        "trusted_backend_components": ["rattle-x86-64-emitter"],
        "conditional_assumptions": ["linux-x86-64-sysv-abi"],
        "required_pending": [],
        "implementation": {"fingerprint": "6" * 64},
        "axes": {},
    }
    return {**body, "bridge_fingerprint": digest(body)}


def _make_abi_boundaries(root):
    obj_path = Path(root) / "demo_core.o"
    obj_path.write_bytes(b"ELF-DEMO-CORE")
    model_path = Path(root) / "glibc.model.antt"
    model_path.write_text("-- trusted glibc external model\n")
    abi = LINUX_X86_64_SYSV_ABI
    sig = CallSignature((U32_TYPE,), U32_TYPE)
    comp = LinkedComponent(
        name="demo_core",
        role="object",
        path=obj_path,
        abi=abi,
        defined_symbols=(DefinedSymbol("demo::inc", "internal_proved", sig, abi, proof_ref="proof:demo.inc#v1"),),
        imported_symbols=(ImportedSymbol("glibc_hook", sig, abi, relocation_kind="R_X86_64_PLT32"),),
    )
    runtime = RuntimeIdentity(
        name="glibc",
        version="2.39",
        kind="kernel-abi",
        declared_digest="b" * 64,
        abi=abi,
    )
    model = ExternalModelSpec(
        name="glibc_model",
        path=model_path,
        declared_interfaces=("glibc_hook",),
        signatures={"glibc_hook": sig},
        abi=abi,
        justification="Explicit external model for glibc_hook",
    )
    trusted = TrustedExternalDeclaration(
        symbol="glibc_hook",
        external_model="glibc_model",
        component="glibc",
        justification="Explicitly declared trusted runtime hook",
    )
    return assess_abi_linking_boundaries(
        abi=abi,
        components=[comp],
        runtime_identities=[runtime],
        boundaries=default_closed_boundaries(),
        external_models=[model],
        trusted_external_declarations=[trusted],
    )


class CliDiagnosticsAndExitCodeTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        (self.root / "build").mkdir()
        self.seq = 0

    def out_dir(self):
        self.seq += 1
        return self.root / "build" / f"run-{self.seq}"

    def _source_flags(self, out):
        return [
            "--source-root", str(self.root),
            "--compilation-database", str(self.root / "db.json"),
            "--profiles", str(self.root / "profiles.json"),
            "--toolchain-lock", str(self.root / "lock.json"),
            "--profile", "c++23-dev",
            "--output-directory", str(out),
        ]

    def test_inventory_scaffold_lint_coverage_check_distinct_exits(self):
        # 1. inventory: 0 (inventoried), 1 (unexamined/unsupported), 2 (tool-error)
        for status, expected in (("inventoried", 0), ("unexamined", 1), ("unsupported", 1), ("tool-error", 2)):
            with self.subTest(inventory_status=status):
                out = self.out_dir()
                fake_inv = {
                    "schema_version": 1,
                    "kind": "source-inventory",
                    "source_root": str(self.root),
                    "profiles": [
                        {"id": "c++23-dev", "status": status, "functions": []},
                        {"id": "c++26-release", "status": "unexamined", "functions": []},
                    ],
                }
                with patch("cpp_contracts.inventory.inventory", return_value=fake_inv):
                    code, stdout, _ = _invoke_cli(["inventory", *self._source_flags(out)])
                self.assertEqual(code, expected)
                self.assertIn("run.json", stdout)
                manifest, _ = load_run(out)
                self.assertEqual(manifest["state"], "completed")
                self.assertEqual(manifest["exit_code"], expected)

        # 2. scaffold & lint: 0, 1 (policy/lint fail), 2 (tool-error / malformed)
        inv_path = self.root / "inv.json"
        inv_path.write_text(json.dumps({
            "schema_version": 1,
            "kind": "source-inventory",
            "source_root": str(self.root),
            "profiles": [{"id": "c++23-dev", "status": "inventoried", "functions": []}],
        }))
        out_scaf = self.out_dir()
        with patch("cpp_contracts.contracts.scaffold", return_value=["src/a.contracts.hpp"]):
            code, _, _ = _invoke_cli(["scaffold", "--inventory", str(inv_path), "--output-directory", str(out_scaf)])
        self.assertEqual(code, 0)

        for lint_result, expected in (
            ({"schema_version": 1, "kind": "contract-lint", "status": "passed", "profiles": [{"id": "c++23-dev", "status": "inventoried"}], "contracts": [], "diagnostics": []}, 0),
            ({"schema_version": 1, "kind": "contract-lint", "status": "failed", "profiles": [{"id": "c++23-dev", "status": "inventoried"}], "contracts": [], "diagnostics": [{"code": "stale", "message": "stale binding"}]}, 1),
            ({"schema_version": 1, "kind": "contract-lint", "status": "failed", "profiles": [{"id": "c++23-dev", "status": "inventoried"}], "contracts": [], "diagnostics": [{"code": "tool-error", "message": "libclang crash"}]}, 2),
        ):
            with self.subTest(lint_expected=expected):
                out_lint = self.out_dir()
                with patch("cpp_contracts.contracts.lint", return_value=lint_result):
                    code, _, _ = _invoke_cli(["lint", "--inventory", str(inv_path), "--output-directory", str(out_lint)])
                self.assertEqual(code, expected)

        # 3. coverage-check alias executes check gate with distinct 0 / 1 / 2 exits
        for cov_status, diag, expected in (
            ("passed", [], 0),
            ("failed", [{"code": "completion-required", "message": "new pending"}], 1),
            ("failed", [{"code": "tool-error", "message": "reparse tool failed"}], 2),
        ):
            with self.subTest(coverage_alias_expected=expected):
                out_cov = self.out_dir()
                fake_inv = {
                    "schema_version": 1,
                    "kind": "source-inventory",
                    "source_root": str(self.root),
                    "profiles": [
                        {"id": "c++23-dev", "status": "inventoried", "functions": []},
                        {"id": "c++26-release", "status": "unexamined", "functions": []},
                    ],
                }
                cov = _make_coverage_report(status=cov_status)
                cov["diagnostics"] = diag
                with patch("cpp_contracts.inventory.inventory", return_value=fake_inv), \
                        patch("cpp_contracts.cli.trusted_baseline", return_value=({"schema_version": 1}, {"schema_version": 1, "kind": "ci-baseline"})), \
                        patch("cpp_contracts.coverage.policy._check", return_value=cov):
                    code, _, _ = _invoke_cli([
                        "coverage-check", *self._source_flags(out_cov),
                        "--base-revision", "a" * 40, "--baseline-path", "annotations.json",
                    ])
                self.assertEqual(code, expected)
                manifest, artifacts = load_run(out_cov)
                self.assertEqual(manifest["command"], "coverage-check")
                self.assertEqual(artifacts["coverage.json"]["status"], cov_status)

    def test_verify_shared_strategy_and_interruption_exit_codes(self):
        fake_inv = {
            "schema_version": 1,
            "kind": "source-inventory",
            "source_root": str(self.root),
            "profiles": [{"id": "c++23-dev", "status": "inventoried", "functions": []}],
        }
        fake_lint = {
            "schema_version": 1,
            "kind": "contract-lint",
            "status": "passed",
            "profiles": [{"id": "c++23-dev", "status": "inventoried"}],
            "contracts": [],
            "diagnostics": [],
        }
        for outcome, expected in (
            ("proved", 0),
            ("conditional", 1),
            ("violated", 1),
            ("unproved", 1),
            ("unsupported", 1),
            ("tool-error", 2),
        ):
            with self.subTest(shared_outcome=outcome):
                out = self.out_dir()
                shared_report = {
                    "schema_version": 1,
                    "kind": "shared-verification-report",
                    "status": outcome,
                    "proof_scope": "full",
                    "profiles": [
                        {
                            "id": "c++23-dev",
                            "status": "checked",
                            "functions": [
                                {
                                    "target_id": "clang:" + "1" * 64,
                                    "qualified_name": "demo::fn",
                                    "annotation_status": "ready",
                                    "outcome": outcome,
                                    "binding": {"source_revision": "a" * 40, "source_dirty": False},
                                    "checks": {},
                                }
                            ],
                        }
                    ],
                }

                def fake_shared(_extract, _lock, proof_dir, _tools, **_kw):
                    proof_dir.mkdir(parents=True, exist_ok=True)
                    (proof_dir / "shared-input.json").write_text(json.dumps({
                        "schema_version": 1,
                        "kind": "shared-verification-input",
                        "profiles": [{"id": "c++23-dev", "status": "extracted", "units": []}],
                    }))
                    return shared_report

                with patch("cpp_contracts.inventory.inventory", return_value=fake_inv), \
                        patch("cpp_contracts.contracts.lint", return_value=fake_lint), \
                        patch("cpp_contracts.shared.verify.verify_shared_source", side_effect=fake_shared):
                    code, _, _ = _invoke_cli([
                        "verify", *self._source_flags(out),
                        "--strategy", "shared",
                        "--rattle-root", str(self.root / "rattle"),
                        "--antt", str(self.root / "antt"),
                        "--antt-core", str(self.root / "core"),
                        "--bazel", str(self.root / "bazel"),
                    ])
                self.assertEqual(code, expected)

        # KeyboardInterrupt returns 130 and marks run interrupted without terminal_seal
        out_int = self.out_dir()
        with patch("cpp_contracts.inventory.inventory", side_effect=KeyboardInterrupt):
            code, stdout, stderr = _invoke_cli(["inventory", *self._source_flags(out_int)])
        self.assertEqual(code, 130)
        self.assertEqual(stdout, "")
        self.assertIn("interrupted", stderr)
        manifest, _ = load_run(out_int)
        self.assertEqual(manifest["state"], "interrupted")
        self.assertNotIn("terminal_seal", manifest)


class ReportsSeparationProvenanceAndWave1Tests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        (self.root / "build").mkdir()
        self.seq = 0

    def new_run(self, command="verify"):
        self.seq += 1
        return Run(self.root / "build" / f"run-{self.seq}", self.root, command)

    def test_coverage_profiles_and_strict_separation_from_proof(self):
        cov = _make_coverage_report()
        stage = overview(cov)
        self.assertEqual(stage["declared_profiles"], ["c++23-dev", "c++23-release", "c++26-dev"])
        self.assertEqual(stage["examined_profiles"], ["c++23-dev"])
        self.assertEqual(stage["unexamined_profiles"], ["c++23-release", "c++26-dev"])
        self.assertEqual(stage["annotation_completeness"], "complete-in-inventoried-inputs")
        self.assertEqual(stage["proof_status"], "unproved")

        # Tampered coverage claiming proved MUST fail closed
        bad_proof = copy.deepcopy(cov)
        bad_proof["proof_status"] = "proved"
        with self.assertRaisesRegex(RunError, "proved"):
            overview(bad_proof)

        # Tampered profile lists hiding unexamined profiles MUST fail closed
        bad_unexamined = copy.deepcopy(cov)
        bad_unexamined["unexamined_profiles"] = []
        with self.assertRaisesRegex(RunError, "unexamined_profiles"):
            overview(bad_unexamined)

        # Contract lint and scaffold cannot claim proved
        with self.assertRaisesRegex(RunError, "proved"):
            overview({
                "schema_version": 1,
                "kind": "contract-lint",
                "status": "passed",
                "profiles": [{"id": "c++23-dev", "status": "inventoried"}],
                "contracts": [{"profile_id": "c++23-dev", "status": "ready", "proof_status": "proved"}],
            })
        with self.assertRaisesRegex(RunError, "proved"):
            overview({"schema_version": 1, "kind": "contract-scaffold", "created": [], "proof_status": "proved"})

        # Combining complete ready coverage alone never promotes proof status to proved
        combined = combine_reports(coverage=cov)
        self.assertEqual(combined["coverage"]["annotation_completeness"], "complete-in-inventoried-inputs")
        self.assertEqual(combined["coverage"]["proof_status"], "unproved")
        self.assertEqual(combined["proof"]["status"], "unproved")
        self.assertEqual(combined["progress"]["status"], "unproved")
        self.assertIs(combined["progress"]["discharged_by_safety"], False)
        self.assertEqual(combined["unexamined_profiles"], ["c++23-release", "c++26-dev"])

    def test_combined_report_provenance_and_wave1_attachments(self):
        cov = _make_coverage_report()
        verif, ir = _make_verification_and_ir(status="proved", outcome="proved")
        async_entry, async_suite = _make_async_assessment()
        pres_summary = _make_preservation_summary(outcome="unproved")
        bridge = _make_codegen_bridge(outcome="unproved")
        abi = _make_abi_boundaries(self.root)

        combined = combine_reports(
            coverage=cov,
            verification=verif,
            ir=ir,
            async_assessment=async_suite,
            preservation_summary=pres_summary,
            codegen_bridge=bridge,
            abi_boundaries=abi,
        )
        self.assertEqual(combined["kind"], "combined-contract-report")
        self.assertEqual(combined["source_revision"], "a" * 40)
        self.assertIs(combined["source_dirty"], False)
        self.assertEqual(combined["profile"], "c++23-dev")
        self.assertEqual(combined["declared_profiles"], ["c++23-dev", "c++23-release", "c++26-dev"])
        self.assertEqual(combined["examined_profiles"], ["c++23-dev"])
        self.assertEqual(combined["unexamined_profiles"], ["c++23-release", "c++26-dev"])

        # Provenance: trusted assumptions, obligation locations, dependency status
        ta = combined["trusted_assumptions"]
        self.assertIn("pinned-clang-22.1.8", ta["trusted_components"])
        self.assertIn("ast-to-ir-bridge", ta["trusted_components"])
        self.assertIn("rattle-x86-64-emitter", ta["trusted_components"])
        self.assertIn("glibc", ta["trusted_components"])
        self.assertIn("bounded-allocator", ta["external_assumptions"])
        self.assertIn("no-reentrant-signal", ta["external_assumptions"])
        self.assertIn("preservation-frame-assumption", ta["external_assumptions"])
        self.assertIn("linux-x86-64-sysv-abi", ta["external_assumptions"])

        self.assertEqual(len(combined["obligation_locations"]), 2)
        self.assertEqual(
            {loc["path"] for loc in combined["obligation_locations"]},
            {"proofs/src/Lib.antt", "proofs/src/main.rt"},
        )
        self.assertEqual(combined["dependency_status"]["overall"], "extracted")

        # Conservative non-promotion: attached unproved preservation/bridge and unsupported ABI boundary
        # downgrade overall proof status (never promote to proved).
        self.assertEqual(abi["outcome"], "unsupported")
        self.assertEqual(combined["proof"]["status"], "unsupported")
        without_abi = combine_reports(
            coverage=cov,
            verification=verif,
            ir=ir,
            preservation_summary=pres_summary,
            codegen_bridge=bridge,
        )
        self.assertEqual(without_abi["proof"]["status"], "unproved")
        self.assertEqual(combined["progress"]["status"], "unproved")
        self.assertIs(combined["progress"]["discharged_by_safety"], False)
        self.assertIn("fair-scheduler", combined["progress"]["premises"])

        # Wave 1 sections retained cleanly
        self.assertEqual(combined["async_assessment"]["kind"], "async-suite-assessment")
        self.assertEqual(combined["preservation_summary"]["kind"], "preservation-evidence-summary")
        self.assertEqual(combined["codegen_bridge"]["kind"], "preservation-to-codegen-bridge")
        self.assertEqual(combined["abi_boundaries"]["kind"], "abi-linking-boundary-assessment")
        self.assertIs(combined["abi_boundaries"]["unconditional_proved"], False)

        # Disagreeing source_revision across reports MUST fail closed
        verif_other_rev, _ = _make_verification_and_ir(source_revision="b" * 40)
        with self.assertRaisesRegex(RunError, "source_revision"):
            combine_reports(coverage=cov, verification=verif_other_rev)

        # Tampered Wave 1 reports MUST fail closed
        bad_pres = copy.deepcopy(pres_summary)
        bad_pres["outcome"] = "proved"
        with self.assertRaises(RunError):
            overview(bad_pres)

        bad_bridge = copy.deepcopy(bridge)
        bad_bridge["outcome"] = "proved"
        with self.assertRaises(RunError):
            overview(bad_bridge)

        bad_abi = copy.deepcopy(abi)
        bad_abi["unconditional_proved"] = True
        with self.assertRaises(RunError):
            overview(bad_abi)

        bad_async = copy.deepcopy(async_entry)
        bad_async["progress"]["discharged_by_safety"] = True
        with self.assertRaises(RunError):
            overview(bad_async)

        # All Wave 1 artifacts also summarize and render cleanly inside a completed Run
        run = self.new_run("verify")
        run.add("coverage.json", cov)
        run.add("ir.json", ir)
        run.add("verification.json", verif)
        run.add("async.json", async_suite)
        run.add("preservation.json", pres_summary)
        run.add("bridge.json", bridge)
        run.add("abi.json", abi)
        run.finish(0)
        summary = summarize(run.directory)
        self.assertEqual(summary["provenance"]["source_revision"], "a" * 40)
        self.assertEqual(summary["provenance"]["dependency_status"]["overall"], "extracted")
        self.assertEqual(len(summary["provenance"]["obligation_locations"]), 2)
        text = render_text(summary)
        self.assertIn("declared profiles: c++23-dev, c++23-release, c++26-dev", text)
        self.assertIn("unexamined profiles: c++23-release, c++26-dev", text)
        self.assertIn("async-suite-assessment:", text)
        self.assertIn("preservation-evidence-summary:", text)
        self.assertIn("preservation-to-codegen-bridge:", text)
        self.assertIn("abi-linking-boundary-assessment:", text)


class AtomicRunStateAndStaleRefusalTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        (self.root / "build").mkdir()
        self.seq = 0

    def new_run(self, command="verify"):
        self.seq += 1
        return Run(self.root / "build" / f"run-{self.seq}", self.root, command)

    def test_terminal_seal_prevents_forged_completion_or_post_finalization_mutation(self):
        run = self.new_run("verify")
        verif, ir = _make_verification_and_ir(status="unproved", outcome="unproved")
        run.add("ir.json", ir)
        run.add("verification.json", verif)
        run.finish(1)

        # Adding artifacts or re-finishing after completion is refused
        with self.assertRaises(RunError):
            run.add("extra.json", {"schema_version": 1})
        with self.assertRaises(RunError):
            run.finish(0)

        # Tampering exit_code from 1 to 0 invalidates terminal_seal
        manifest_path = run.directory / "run.json"
        original = json.loads(manifest_path.read_text())
        forged = copy.deepcopy(original)
        forged["exit_code"] = 0
        manifest_path.write_text(json.dumps(forged))
        with self.assertRaisesRegex(RunError, "terminal seal"):
            load_run(run.directory)

        # Stripping terminal_seal from completed run fails closed
        unsealed = copy.deepcopy(original)
        unsealed.pop("terminal_seal", None)
        manifest_path.write_text(json.dumps(unsealed))
        with self.assertRaisesRegex(RunError, "terminal seal"):
            load_run(run.directory)

        # Restoring valid manifest works again, but require_success rejects exit 1
        manifest_path.write_text(json.dumps(original))
        load_run(run.directory)
        with self.assertRaisesRegex(RunError, "failed run"):
            require_completed_run(run.directory, require_success=True)

        # CLI report --require-success fails closed with exit 2 and empty stdout
        code, stdout, stderr = _invoke_cli(["report", "--run", str(run.directory), "--require-success"])
        self.assertEqual(code, 2)
        self.assertEqual(stdout, "")
        self.assertIn("failed run", stderr)

    def test_interrupted_running_and_errored_runs_refuse_current_success_and_omit_partials(self):
        verif, ir = _make_verification_and_ir(status="proved", outcome="proved")
        pres = _make_preservation_summary()
        abi = _make_abi_boundaries(self.root)
        for state in ("running", "interrupted", "tool-error"):
            with self.subTest(state=state):
                run = self.new_run("verify")
                run.add("ir.json", ir)
                run.add("verification.json", verif)
                run.add("preservation.json", pres)
                run.add("abi.json", abi)
                if state == "interrupted":
                    run.fail("killed mid-run", interrupted=True)
                elif state == "tool-error":
                    run.fail("checker crashed", interrupted=False)

                # Cannot promote failed/interrupted run to completed
                if state != "running":
                    with self.assertRaises(RunError):
                        run.finish(0)

                # summarize omits all partial proof & Wave 1 artifacts
                summary = summarize(run.directory)
                self.assertEqual(summary["evidence_state"], "incomplete-run")
                self.assertEqual(summary["current_proof_status"], "unproved")
                self.assertEqual(
                    set(summary["omitted_partial_proof_artifacts"]),
                    {"verification.json", "preservation.json", "abi.json"},
                )
                for omitted_name in ("verification.json", "preservation.json", "abi.json"):
                    self.assertNotIn(omitted_name, summary["artifacts"])

                # --require-completed fails closed with exit 2 and empty stdout
                code, stdout, stderr = _invoke_cli(["report", "--run", str(run.directory), "--require-completed"])
                self.assertEqual(code, 2)
                self.assertEqual(stdout, "")
                self.assertIn("incomplete run", stderr)

                # Existing failed directory cannot be reused for a new Run
                with self.assertRaises(FileExistsError):
                    Run(run.directory, self.root, "verify")

    def test_interrupted_run_with_injected_terminal_seal_is_rejected(self):
        run = self.new_run("verify")
        run.add("scaffold.json", {"schema_version": 1, "kind": "contract-scaffold", "created": [], "proof_status": "unproved"})
        run.fail("interrupted", interrupted=True)
        run.manifest["terminal_seal"] = "a" * 64
        run.save()
        with self.assertRaisesRegex(RunError, "terminal seal"):
            load_run(run.directory)


class MultiAxisCacheInvalidationTests(unittest.TestCase):
    def test_all_six_invalidation_axes_change_proof_input_key_and_miss_cache(self):
        u_callee = make_min_unit("cpp")
        u_caller = make_add_unit("cpp", wrapping=True)
        u_caller["target_id"] = "clang:" + hex64("cpp:caller")
        u_caller["qualified_name"] = "demo::caller"
        u_caller["dependencies"] = [{
            "target_id": u_callee["target_id"],
            "qualified_name": u_callee["qualified_name"],
            "kind": "internal",
            "status": "extracted",
            "used_as_axiom": False,
        }]
        u_caller["unit_fingerprint"] = unit_fingerprint(u_caller)
        bundle = make_bundle(u_callee)
        bundle["profiles"][0]["units"] = [u_callee, u_caller]
        pid = bundle["profiles"][0]["id"]

        tool_id = {"repository_revision": "r1", "binaries": {"antt": "h1", "rattle": "h2"}}
        verifier_id = {"fingerprint": hex64("model-v1")}
        base_sel = select_affected_contracts(bundle, None, tool_identity=tool_id, verifier_identity=verifier_id)
        base_key = base_sel["profiles"][pid]["proof_input_keys"][u_caller["target_id"]]

        # Store valid evidence for base_key
        with tempfile.TemporaryDirectory() as tmp:
            store = Path(tmp) / "store"
            passing = {
                "target_id": u_caller["target_id"],
                "qualified_name": u_caller["qualified_name"],
                "language": "cpp",
                "annotation_status": "ready",
                "outcome": "proved",
                "checks": {"source_contract": {"status": "checked"}, "ir_to_rattle_mir": {"status": "checked"}},
                "evidence_stages": {
                    "source_to_model": {"status": "checked"},
                    "source_contract": {"status": "checked"},
                    "ir_to_rattle_mir": {"status": "checked"},
                },
                "obligations": {"source_contract": "a", "ir_to_rattle_mir": "b"},
                "binding": {"fingerprint": hex64("binding")},
            }
            store_checked_evidence(store, base_key, passing, proof_scope="full")
            hit, err = lookup_checked_evidence(store, base_key, required_proof_scope="full")
            self.assertIsNotNone(hit)
            self.assertIsNone(err)

            # Axis 1: Source change
            b_src = copy.deepcopy(bundle)
            b_src["profiles"][0]["units"][1]["freshness"]["source_fingerprint"] = hex64("new-src")
            b_src["profiles"][0]["units"][1]["unit_fingerprint"] = unit_fingerprint(b_src["profiles"][0]["units"][1])

            # Axis 2: Contract change
            b_ctr = copy.deepcopy(bundle)
            b_ctr["profiles"][0]["units"][1]["freshness"]["contract_fingerprint"] = hex64("new-contract")
            b_ctr["profiles"][0]["units"][1]["contract"]["contract_fingerprint"] = hex64("new-contract")
            b_ctr["profiles"][0]["units"][1]["unit_fingerprint"] = unit_fingerprint(b_ctr["profiles"][0]["units"][1])

            # Axis 3: Dependency (callee) change
            b_dep = copy.deepcopy(bundle)
            b_dep["profiles"][0]["units"][0]["freshness"]["ir_fingerprint"] = hex64("callee-v2")
            b_dep["profiles"][0]["units"][0]["unit_fingerprint"] = unit_fingerprint(b_dep["profiles"][0]["units"][0])

            # Axis 4: Profile change
            b_prof = copy.deepcopy(bundle)
            b_prof["profiles"][0]["configuration"]["flags"] = ["-std=c++26", "-O3"]

            # Axis 5: Toolchain / compiler change
            b_tc = copy.deepcopy(bundle)
            b_tc["frontend"]["compiler_identity"]["version"] = "23.0.0"

            axes = [
                ("source", b_src, tool_id, verifier_id),
                ("contract", b_ctr, tool_id, verifier_id),
                ("dependency", b_dep, tool_id, verifier_id),
                ("profile", b_prof, tool_id, verifier_id),
                ("compiler-toolchain", b_tc, tool_id, verifier_id),
                ("proof-tool", bundle, {**tool_id, "binaries": {"antt": "h_new", "rattle": "h2"}}, verifier_id),
                ("model-verifier", bundle, tool_id, {"fingerprint": hex64("model-v2")}),
            ]
            for label, b_mut, t_mut, v_mut in axes:
                with self.subTest(axis=label):
                    sel = select_affected_contracts(b_mut, None, tool_identity=t_mut, verifier_identity=v_mut)
                    mut_key = sel["profiles"][pid]["proof_input_keys"][u_caller["target_id"]]
                    self.assertNotEqual(mut_key["key"], base_key["key"])
                    miss, reason = lookup_checked_evidence(store, mut_key, required_proof_scope="full")
                    self.assertIsNone(miss)
                    self.assertIsNotNone(reason)

            # Scope separation: source-contracts key differs and cannot hit full scope
            sc_key = compute_proof_input_key(
                bundle, bundle["profiles"][0], u_caller,
                tool_identity=tool_id, verifier_identity=verifier_id, proof_scope="source-contracts",
            )
            self.assertNotEqual(sc_key["key"], base_key["key"])
            with self.assertRaises(EvidenceStoreError):
                store_checked_evidence(store, sc_key, {**passing, "outcome": "violated"}, proof_scope="source-contracts")


class CiPolicyAndLocalVerificationTests(unittest.TestCase):
    WAVE1_AND_ISSUE13_FILES = (
        "test_coverage_policy_complete.py",
        "test_async_end_to_end.py",
        "test_preservation_complete.py",
        "test_codegen_complete.py",
        "test_composition_complete.py",
        "test_cli_reports_ci_complete.py",
    )

    def test_wave1_and_issue13_zero_skip_tests_registered_in_ci_source_files(self):
        for name in self.WAVE1_AND_ISSUE13_FILES:
            with self.subTest(module=name):
                self.assertIn(name, ci.SOURCE_FILES)
                path = ROOT / "tests" / name
                self.assertTrue(path.is_file())
                source = path.read_text()
                self.assertIsNone(
                    re.search(r"^\s*@unittest\.skip", source, re.MULTILINE),
                    f"{name} must not contain unittest skip decorators",
                )
        self.assertEqual(len(ci.SOURCE_FILES), len(set(ci.SOURCE_FILES)))
        registered = ci.registered_inputs("source")
        for name in self.WAVE1_AND_ISSUE13_FILES:
            self.assertIn(name, registered)

    def test_ci_test_result_enforces_zero_skip_and_no_expected_failures(self):
        class PassCase(unittest.TestCase):
            def test_ok(self):
                self.assertTrue(True)

        class SkipCase(unittest.TestCase):
            def test_skip(self):
                self.skipTest("forbidden skip")

        class ExpectedFailCase(unittest.TestCase):
            @unittest.expectedFailure
            def test_xfail(self):
                self.assertTrue(False)

        class FailCase(unittest.TestCase):
            def test_fail(self):
                self.assertEqual(1, 2)

        for cls, expected_status in (
            (PassCase, "passed"),
            (SkipCase, "failed"),
            (ExpectedFailCase, "failed"),
            (FailCase, "failed"),
        ):
            with self.subTest(cls=cls.__name__):
                suite = unittest.defaultTestLoader.loadTestsFromTestCase(cls)
                res = ci.test_result(suite, stream=io.StringIO())
                self.assertEqual(res["status"], expected_status)

    def test_local_full_verification_dispatches_no_upstream_workflows(self):
        ci_source = (ROOT / "scripts/ci.py").read_text()
        self.assertIn("full", ci.SUITES)
        self.assertTrue(ci.FULL_PROOF_FILES)
        for forbidden in ("workflow_dispatch", "gh workflow", "api.github.com"):
            self.assertNotIn(forbidden, ci_source)

    def test_docs_cli_documents_subcommands_exit_codes_and_invariants(self):
        doc = (ROOT / "docs/cli.md").read_text()
        for required_phrase in (
            "inventory",
            "scaffold",
            "lint",
            "coverage-check",
            "verify-rust",
            "--strategy shared",
            "--evidence-store",
            "--previous-index",
            "--max-workers",
            "--require-completed",
            "--require-success",
            "terminal_seal",
            "declared_profiles",
            "unexamined_profiles",
            "combine_reports",
            "scripts/ci.py full",
        ):
            with self.subTest(doc_phrase=required_phrase):
                self.assertIn(required_phrase, doc)


if __name__ == "__main__":
    unittest.main()
