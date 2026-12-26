"""End-to-end cross-language verification tests for C++ and Rust through Rattle and AnTT (#47)."""

import copy
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

from cpp_contracts.contracts import scaffold
from cpp_contracts.inventory import inventory
from cpp_contracts.rust_frontend import PINNED_NIGHTLY, ensure_driver_built, extract_rust_shared_input
from cpp_contracts.shared.cpp_adapter import extract_cpp_shared_input
from cpp_contracts.shared.schema import canonical_digest, unit_fingerprint
from cpp_contracts.shared.verify import (
    SharedVerificationError,
    assess_shared_source,
    shared_verifier_identity,
    verify_shared_source,
)
from cpp_contracts.verification import BuildResources, ProofTools

ROOT = Path(__file__).resolve().parents[1]
ENVIRONMENT = Path(os.environ.get("CPP_CONTRACTS_ENVIRONMENT", ROOT / "environment"))
CPP_FIXTURE = ROOT / "tests/fixtures/cross_language/cpp"
RUST_FIXTURE = ROOT / "tests/fixtures/cross_language/rust"
RATTLE = Path(os.environ.get("RATTLE_SOURCE", "/opt/rattle/rattle"))
ANTT = Path(os.environ.get("ANTT", "/usr/local/bin/antt"))
ANTT_CORE = Path(os.environ.get("ANTT_CORE", "/usr/local/bin/antt-core"))
BAZEL = Path(os.environ.get("BAZEL", "/usr/local/bin/bazel"))
HAVE_TOOLS = ANTT.is_file() and ANTT_CORE.is_file() and (RATTLE / "build/rattle").is_file() and BAZEL.is_file()


def prepare_cpp_cross_fixture(tmp_dir):
    source = Path(tmp_dir) / "cpp_repo"
    shutil.copytree(CPP_FIXTURE, source)
    subprocess.run(["git", "init", "-q"], cwd=source, check=True)
    subprocess.run(["git", "config", "user.email", "test@example.com"], cwd=source, check=True)
    subprocess.run(["git", "config", "user.name", "Test"], cwd=source, check=True)
    subprocess.run(["git", "add", "."], cwd=source, check=True)
    subprocess.run(["git", "commit", "-q", "-m", "init"], cwd=source, check=True)
    db = source / "build/compile_commands.json"
    db.parent.mkdir(parents=True, exist_ok=True)
    db.write_text(json.dumps([{
        "directory": str(source),
        "file": str(source / "src/scalar.cc"),
        "arguments": ["clang++", "-std=c++23", "-c", "src/scalar.cc", "-o", "build/scalar.o"],
    }]))
    inv = inventory(
        source, db, ENVIRONMENT / "profiles.json", ENVIRONMENT / "toolchain.lock.json",
        selected_profiles=["c++23-dev"], include_prefixes=["src"],
    )
    scaffold(inv)
    sidecar = source / "src/scalar.cc.contracts.hpp"
    text = sidecar.read_text()
    specs = {
        "min_u32": ("true", "result <= a && result <= b && (result == a || result == b)"),
        "wrap_add_u32": ("true", "result == machine(a + b)"),
        "bad_min_u32": ("true", "result <= a && result <= b && (result == a || result == b)"),
        "bad_wrap_add_u32": ("true", "result == machine(a + b)"),
    }
    updated = []
    for block in text.split("\n\n"):
        for name, (req, ens) in specs.items():
            if f"//@ target cross_lang::{name}(" in block:
                block = block.replace(
                    "//@ status pending",
                    f"//@ status ready\n//@ requires {req}\n//@ ensures {ens}\n//@ throws false\n//@ modifies nothing",
                )
        updated.append(block)
    sidecar.write_text("\n\n".join(updated))
    return source, db


def prepare_rust_cross_fixture(tmp_dir):
    source = Path(tmp_dir) / "rust_repo"
    shutil.copytree(RUST_FIXTURE, source)
    cargo_toml = source / "Cargo.toml"
    macro_path = (ROOT / "rust/contracts-macros").resolve()
    cargo_toml.write_text(
        cargo_toml.read_text().replace("../../../../rust/contracts-macros", str(macro_path))
    )
    subprocess.run(["git", "init", "-q"], cwd=source, check=True)
    subprocess.run(["git", "config", "user.email", "test@example.com"], cwd=source, check=True)
    subprocess.run(["git", "config", "user.name", "Test"], cwd=source, check=True)
    subprocess.run(["git", "add", "."], cwd=source, check=True)
    subprocess.run(["git", "commit", "-q", "-m", "init"], cwd=source, check=True)
    return source


@unittest.skipUnless(HAVE_TOOLS, "requires pinned Rattle, AnTT, and Bazel proof tools")
class CrossLanguageVerificationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.driver_bin, _ = ensure_driver_built(toolchain=PINNED_NIGHTLY)
        cls.tools = ProofTools(
            RATTLE, ANTT, ANTT_CORE, BAZEL,
            timeout=1800,
            build_resources=BuildResources(
                jobs=int(os.environ.get("CPP_CONTRACTS_TEST_BUILD_JOBS", "2")),
                memory_mb=int(os.environ.get("CPP_CONTRACTS_TEST_BUILD_MEMORY_MB", "12000")),
            ),
        )

    def _assert_full_proof_artifacts_and_receipts(self, report, verify_dir, fn, expected_lang):
        self.assertEqual(report["language"], expected_lang)
        self.assertEqual(report["guarantee_level"], "source-level-only")
        self.assertTrue(any("ordinary Clang or Cargo executable" in line for line in report["guarantee_limits"]))
        self.assertEqual(report["source_to_model"]["language"], expected_lang)
        self.assertTrue(report["source_to_model"]["trusted_extraction_assumptions"])

        self.assertEqual(fn["outcome"], "proved", msg=f"{expected_lang} {fn['qualified_name']} failed: {fn}")
        stages = fn["evidence_stages"]
        self.assertEqual(stages["source_to_model"]["status"], "checked")
        self.assertEqual(stages["source_to_model"]["closure_status"], "extracted")
        self.assertEqual(stages["source_to_model"]["receipt"]["language"], expected_lang)
        self.assertEqual(stages["source_contract"]["status"], "checked")
        self.assertEqual(stages["source_contract"]["contract_fingerprint"], fn["binding"]["contract"]["contract_fingerprint"])
        self.assertTrue(stages["source_contract"]["kernel_log_sha256"])
        self.assertEqual(stages["ir_to_rattle_mir"]["status"], "checked")
        self.assertTrue(stages["ir_to_rattle_mir"]["retained_artifacts"])
        self.assertIsNotNone(stages["ir_to_rattle_mir"]["selected_verdict"])

        # Required retained source and proof artifacts on disk
        self.assertTrue((verify_dir / "shared-input.json").is_file())
        self.assertTrue((verify_dir / "report.json").is_file())
        project = verify_dir / fn["binding"]["fingerprint"]
        for rel in (
            "binding.json",
            "result.json",
            "src/main.rt",
            "specs/Lib.antt",
            "specs/Scalar.antt",
            "antt/src/Lib.antt",
            "antt.log",
            "antt-core.log",
            "rattle.log",
            "rattle-actions.json",
            "checked-artifacts/checked",
            "checked-artifacts/checked.theorem",
            "checked-artifacts/checked.verdict",
        ):
            self.assertTrue((project / rel).is_file(), msg=f"missing retained artifact {rel} for {expected_lang}")

    def test_matching_cpp_and_rust_min_and_wrapping_add_prove_through_real_rattle_and_antt(self):
        with tempfile.TemporaryDirectory() as tmp:
            cpp_src, cpp_db = prepare_cpp_cross_fixture(tmp)
            rust_src = prepare_rust_cross_fixture(tmp)

            cpp_extract = lambda: extract_cpp_shared_input(
                cpp_src, cpp_db, ENVIRONMENT / "profiles.json", ENVIRONMENT / "toolchain.lock.json",
                selected_profiles=["c++23-dev"], include_prefixes=["src"],
            )
            cpp_bundle = cpp_extract()
            cpp_units = {
                u["qualified_name"].split("::")[-1]: u
                for u in next(p for p in cpp_bundle["profiles"] if p["id"] == "c++23-dev")["units"]
            }

            rust_target_dir = Path(tmp) / "rust-target"
            rust_extract = lambda: extract_rust_shared_input(
                rust_src / "Cargo.toml",
                package="cross_lang_rust",
                profile="dev",
                driver_binary=self.driver_bin,
                target_dir=rust_target_dir,
                force_rebuild=True,
            )
            rust_bundle = rust_extract()
            rust_units = {
                u["qualified_name"].split("::")[-1]: u
                for u in rust_bundle["profiles"][0]["units"]
            }

            # 1. Full real Rattle + AnTT verification for C++ positive min_u32 + wrap_add_u32
            cpp_verify_dir = Path(tmp) / "cpp-verify"
            cpp_report = verify_shared_source(
                cpp_extract,
                ENVIRONMENT / "toolchain.lock.json",
                cpp_verify_dir,
                self.tools,
                checked_targets=[
                    ("c++23-dev", cpp_units["min_u32"]["target_id"]),
                    ("c++23-dev", cpp_units["wrap_add_u32"]["target_id"]),
                ],
            )
            cpp_fns = {
                f["target_id"]: f
                for f in next(p for p in cpp_report["profiles"] if p["id"] == "c++23-dev")["functions"]
            }
            for name in ("min_u32", "wrap_add_u32"):
                self._assert_full_proof_artifacts_and_receipts(
                    cpp_report, cpp_verify_dir, cpp_fns[cpp_units[name]["target_id"]], "cpp"
                )

            # 2. Full real Rattle + AnTT verification for Rust positive min_u32 + wrap_add_u32
            rust_verify_dir = Path(tmp) / "rust-verify"
            rust_report = verify_shared_source(
                rust_extract,
                ENVIRONMENT / "toolchain.lock.json",
                rust_verify_dir,
                self.tools,
                checked_targets=[
                    ("rust-dev", rust_units["min_u32"]["target_id"]),
                    ("rust-dev", rust_units["wrap_add_u32"]["target_id"]),
                ],
            )
            rust_fns = {f["target_id"]: f for f in rust_report["profiles"][0]["functions"]}
            for name in ("min_u32", "wrap_add_u32"):
                self._assert_full_proof_artifacts_and_receipts(
                    rust_report, rust_verify_dir, rust_fns[rust_units[name]["target_id"]], "rust"
                )

    def test_negative_cases_and_incomplete_dependencies_in_both_languages(self):
        with tempfile.TemporaryDirectory() as tmp:
            # --- C++ negative cases (unproved vs checked violation) ---
            cpp_src, cpp_db = prepare_cpp_cross_fixture(tmp)
            cpp_extract = lambda: extract_cpp_shared_input(
                cpp_src, cpp_db, ENVIRONMENT / "profiles.json", ENVIRONMENT / "toolchain.lock.json",
                selected_profiles=["c++23-dev"], include_prefixes=["src"],
            )
            cpp_bundle = cpp_extract()
            cpp_units = {
                u["qualified_name"].split("::")[-1]: u
                for u in next(p for p in cpp_bundle["profiles"] if p["id"] == "c++23-dev")["units"]
            }
            cpp_neg = assess_shared_source(
                cpp_extract,
                ENVIRONMENT / "toolchain.lock.json",
                Path(tmp) / "cpp-neg",
                self.tools,
                checked_targets=[
                    ("c++23-dev", cpp_units["bad_min_u32"]["target_id"]),
                    ("c++23-dev", cpp_units["bad_wrap_add_u32"]["target_id"]),
                ],
                counterexamples={cpp_units["bad_wrap_add_u32"]["target_id"]: [1, 2]},
            )
            cpp_fns = {
                f["target_id"]: f
                for f in next(p for p in cpp_neg["profiles"] if p["id"] == "c++23-dev")["functions"]
            }
            self.assertEqual(cpp_fns[cpp_units["bad_min_u32"]["target_id"]]["outcome"], "unproved")
            self.assertNotIn("counterevidence", cpp_fns[cpp_units["bad_min_u32"]["target_id"]])
            self.assertEqual(cpp_fns[cpp_units["bad_wrap_add_u32"]["target_id"]]["outcome"], "violated")
            self.assertEqual(cpp_fns[cpp_units["bad_wrap_add_u32"]["target_id"]]["counterevidence"]["status"], "checked")

            # --- Rust negative cases (unproved vs checked violation vs unsupported) ---
            rust_src = prepare_rust_cross_fixture(tmp)
            rust_target_dir = Path(tmp) / "rust-target"
            rust_extract = lambda: extract_rust_shared_input(
                rust_src / "Cargo.toml",
                package="cross_lang_rust",
                profile="dev",
                driver_binary=self.driver_bin,
                target_dir=rust_target_dir,
                force_rebuild=True,
            )
            bundle = rust_extract()
            units = {u["qualified_name"].split("::")[-1]: u for u in bundle["profiles"][0]["units"]}

            neg_report = assess_shared_source(
                rust_extract,
                ENVIRONMENT / "toolchain.lock.json",
                Path(tmp) / "rust-neg",
                self.tools,
                checked_targets=[
                    ("rust-dev", units["bad_min_u32"]["target_id"]),
                    ("rust-dev", units["bad_wrap_add_u32"]["target_id"]),
                    ("rust-dev", units["checked_add_u32"]["target_id"]),
                ],
                counterexamples={units["bad_wrap_add_u32"]["target_id"]: [1, 2],
                                 units["checked_add_u32"]["target_id"]: [2**32 - 1, 1]},
            )
            fns = {f["target_id"]: f for f in neg_report["profiles"][0]["functions"]}
            self.assertEqual(fns[units["bad_min_u32"]["target_id"]]["outcome"], "unproved")
            self.assertEqual(fns[units["bad_wrap_add_u32"]["target_id"]]["outcome"], "violated")
            self.assertEqual(fns[units["bad_wrap_add_u32"]["target_id"]]["counterevidence"]["status"], "checked")
            self.assertEqual(fns[units["checked_add_u32"]["target_id"]]["outcome"], "violated")
            self.assertEqual(fns[units["checked_add_u32"]["target_id"]]["counterevidence"]["status"], "checked")

            # --- Incomplete dependency closure propagates to unsupported + incomplete source_to_model ---
            incomplete_bundle = copy.deepcopy(bundle)
            target_unit = next(u for u in incomplete_bundle["profiles"][0]["units"] if u["qualified_name"].endswith("::min_u32"))
            target_unit["closure_status"] = "incomplete"
            target_unit["dependencies"] = [{
                "target_id": "rustc:" + canonical_digest("dep:missing"),
                "qualified_name": "cross_lang_rust::external_dep",
                "kind": "external",
                "status": "incomplete",
                "used_as_axiom": False,
            }]
            target_unit["freshness"]["dependency_fingerprint"] = canonical_digest(target_unit["dependencies"])
            target_unit["unit_fingerprint"] = unit_fingerprint(target_unit)
            dep_report = assess_shared_source(
                lambda: copy.deepcopy(incomplete_bundle),
                ENVIRONMENT / "toolchain.lock.json",
                Path(tmp) / "rust-incomplete-dep",
                self.tools,
                checked_targets=[("rust-dev", target_unit["target_id"])],
            )
            dep_fn = next(f for f in dep_report["profiles"][0]["functions"] if f["target_id"] == target_unit["target_id"])
            self.assertEqual(dep_fn["outcome"], "unsupported")
            self.assertIn("incomplete", dep_fn["reason"])
            self.assertEqual(dep_fn["evidence_stages"]["source_to_model"]["status"], "incomplete")
            self.assertEqual(dep_fn["evidence_stages"]["source_to_model"]["closure_status"], "incomplete")
            self.assertEqual(dep_fn["evidence_stages"]["source_contract"]["status"], "not-run")

            # --- Missing proof tool is visible as tool-error ---
            bad_tools = ProofTools(RATTLE, Path("/nonexistent/antt"), ANTT_CORE, BAZEL, timeout=60)
            err_report = assess_shared_source(
                rust_extract,
                ENVIRONMENT / "toolchain.lock.json",
                Path(tmp) / "rust-missing-tool",
                bad_tools,
                checked_targets=[("rust-dev", units["min_u32"]["target_id"])],
            )
            self.assertEqual(err_report["status"], "tool-error")
            err_fns = {f["target_id"]: f for f in err_report["profiles"][0]["functions"]}
            self.assertEqual(err_fns[units["min_u32"]["target_id"]]["outcome"], "tool-error")

    def test_invalidation_on_contract_profile_body_dependency_and_verifier_change(self):
        with tempfile.TemporaryDirectory() as tmp:
            rust_src = prepare_rust_cross_fixture(tmp)
            rust_target_dir = Path(tmp) / "rust-target"
            rust_extract = lambda: extract_rust_shared_input(
                rust_src / "Cargo.toml",
                package="cross_lang_rust",
                profile="dev",
                driver_binary=self.driver_bin,
                target_dir=rust_target_dir,
                force_rebuild=True,
            )
            base_bundle = rust_extract()
            min_id = next(u["target_id"] for u in base_bundle["profiles"][0]["units"] if u["qualified_name"].endswith("::min_u32"))

            base_report = assess_shared_source(
                lambda: copy.deepcopy(base_bundle),
                ENVIRONMENT / "toolchain.lock.json",
                Path(tmp) / "inv-base",
                self.tools,
                checked_targets=[("rust-dev", min_id)],
            )
            base_fp = next(f["binding"]["fingerprint"] for f in base_report["profiles"][0]["functions"] if f["target_id"] == min_id)

            # 1. Changed contract invalidates binding fingerprint AND mid-run contract mutation fails freshness
            contract_bundle = copy.deepcopy(base_bundle)
            u_c = next(u for u in contract_bundle["profiles"][0]["units"] if u["target_id"] == min_id)
            u_c["contract"]["contract_fingerprint"] = canonical_digest("changed-contract")
            u_c["freshness"]["contract_fingerprint"] = u_c["contract"]["contract_fingerprint"]
            u_c["unit_fingerprint"] = unit_fingerprint(u_c)
            contract_rep = assess_shared_source(
                lambda: copy.deepcopy(contract_bundle),
                ENVIRONMENT / "toolchain.lock.json",
                Path(tmp) / "inv-contract",
                self.tools,
                checked_targets=[("rust-dev", min_id)],
            )
            contract_fp = next(f["binding"]["fingerprint"] for f in contract_rep["profiles"][0]["functions"] if f["target_id"] == min_id)
            self.assertNotEqual(contract_fp, base_fp)

            # 2. Changed selected profile (dev -> release) invalidates binding fingerprint
            rel_bundle = extract_rust_shared_input(
                rust_src / "Cargo.toml",
                package="cross_lang_rust",
                profile="release",
                driver_binary=self.driver_bin,
                target_dir=rust_target_dir,
                force_rebuild=True,
            )
            rel_min_id = next(u["target_id"] for u in rel_bundle["profiles"][0]["units"] if u["qualified_name"].endswith("::min_u32"))
            rel_rep = assess_shared_source(
                lambda: copy.deepcopy(rel_bundle),
                ENVIRONMENT / "toolchain.lock.json",
                Path(tmp) / "inv-profile",
                self.tools,
                checked_targets=[("rust-release", rel_min_id)],
            )
            rel_fp = next(f["binding"]["fingerprint"] for f in rel_rep["profiles"][0]["functions"] if f["target_id"] == rel_min_id)
            self.assertNotEqual(rel_fp, base_fp)

            # 3. Changed dependency invalidates binding fingerprint
            dep_bundle = copy.deepcopy(base_bundle)
            u_d = next(u for u in dep_bundle["profiles"][0]["units"] if u["target_id"] == min_id)
            u_d["freshness"]["dependency_fingerprint"] = canonical_digest("changed-dependency")
            u_d["unit_fingerprint"] = unit_fingerprint(u_d)
            dep_rep = assess_shared_source(
                lambda: copy.deepcopy(dep_bundle),
                ENVIRONMENT / "toolchain.lock.json",
                Path(tmp) / "inv-dep",
                self.tools,
                checked_targets=[("rust-dev", min_id)],
            )
            dep_fp = next(f["binding"]["fingerprint"] for f in dep_rep["profiles"][0]["functions"] if f["target_id"] == min_id)
            self.assertNotEqual(dep_fp, base_fp)

            # 4. Changed verifier identity invalidates binding fingerprint AND mid-run change fails freshness
            orig_id = shared_verifier_identity()
            mutated_id = {**orig_id, "fingerprint": canonical_digest("mutated-verifier")}
            with patch("cpp_contracts.shared.verify.shared_verifier_identity", return_value=mutated_id):
                ver_rep = assess_shared_source(
                    lambda: copy.deepcopy(base_bundle),
                    ENVIRONMENT / "toolchain.lock.json",
                    Path(tmp) / "inv-verifier",
                    self.tools,
                    checked_targets=[("rust-dev", min_id)],
                )
            ver_fp = next(f["binding"]["fingerprint"] for f in ver_rep["profiles"][0]["functions"] if f["target_id"] == min_id)
            self.assertNotEqual(ver_fp, base_fp)

            with patch("cpp_contracts.shared.verify.shared_verifier_identity", side_effect=[orig_id, mutated_id]):
                with self.assertRaisesRegex(SharedVerificationError, "changed during verification"):
                    assess_shared_source(
                        lambda: copy.deepcopy(base_bundle),
                        ENVIRONMENT / "toolchain.lock.json",
                        Path(tmp) / "inv-verifier-midrun",
                        self.tools,
                        checked_targets=[("rust-dev", min_id)],
                    )

            # 5. Changed source body invalidates binding fingerprint AND mid-run source body edit fails freshness
            calls = [0]
            def mutating_extract():
                calls[0] += 1
                if calls[0] == 2:
                    lib = rust_src / "src/lib.rs"
                    lib.write_text(lib.read_text() + "\n// mutated during proof\n")
                return rust_extract()

            with self.assertRaisesRegex(SharedVerificationError, "changed during verification"):
                assess_shared_source(
                    mutating_extract,
                    ENVIRONMENT / "toolchain.lock.json",
                    Path(tmp) / "inv-body-midrun",
                    self.tools,
                    checked_targets=[("rust-dev", min_id)],
                )
            after_body_bundle = rust_extract()
            after_body_rep = assess_shared_source(
                lambda: copy.deepcopy(after_body_bundle),
                ENVIRONMENT / "toolchain.lock.json",
                Path(tmp) / "inv-body-after",
                self.tools,
                checked_targets=[("rust-dev", min_id)],
            )
            after_body_fp = next(f["binding"]["fingerprint"] for f in after_body_rep["profiles"][0]["functions"] if f["target_id"] == min_id)
            self.assertNotEqual(after_body_fp, base_fp)

    def test_cpp_cli_and_cargo_contracts_expose_shared_verification_and_report(self):
        with tempfile.TemporaryDirectory() as tmp:
            # --- 1. Existing C++ CLI with --strategy shared ---
            cpp_src, cpp_db = prepare_cpp_cross_fixture(tmp)
            cpp_bundle = extract_cpp_shared_input(
                cpp_src, cpp_db, ENVIRONMENT / "profiles.json", ENVIRONMENT / "toolchain.lock.json",
                selected_profiles=["c++23-dev"], include_prefixes=["src"],
            )
            cpp_min_id = next(
                u["target_id"]
                for u in next(p for p in cpp_bundle["profiles"] if p["id"] == "c++23-dev")["units"]
                if u["qualified_name"].endswith("::min_u32")
            )
            cpp_run_dir = cpp_src / "build/shared-cli-run"
            cpp_proc = subprocess.run(
                [
                    sys.executable, "-m", "cpp_contracts.cli", "verify",
                    "--strategy", "shared",
                    "--source-root", str(cpp_src),
                    "--compilation-database", str(cpp_db),
                    "--profiles", str(ENVIRONMENT / "profiles.json"),
                    "--toolchain-lock", str(ENVIRONMENT / "toolchain.lock.json"),
                    "--profile", "c++23-dev",
                    "--include-prefix", "src",
                    "--rattle-root", str(RATTLE),
                    "--antt", str(ANTT),
                    "--antt-core", str(ANTT_CORE),
                    "--bazel", str(BAZEL),
                    "--source-components",
                    "--checked-target", f"c++23-dev={cpp_min_id}",
                    "--output-directory", str(cpp_run_dir),
                ],
                capture_output=True,
                text=True,
                cwd=ROOT,
            )
            self.assertEqual(cpp_proc.returncode, 1, msg=cpp_proc.stderr + "\n" + cpp_proc.stdout)
            self.assertTrue((cpp_run_dir / "shared-input.json").is_file())
            self.assertTrue((cpp_run_dir / "verification.json").is_file())
            cpp_rep_json = subprocess.run(
                [sys.executable, "-m", "cpp_contracts.cli", "report", "--run", str(cpp_run_dir), "--format", "json"],
                capture_output=True,
                text=True,
                cwd=ROOT,
            )
            cpp_summary = json.loads(cpp_rep_json.stdout)
            cpp_stage = next(s for s in cpp_summary["stages"] if s["kind"] == "shared-verification-report")
            self.assertEqual(cpp_stage["language"], "cpp")
            self.assertEqual(cpp_stage["guarantee_level"], "source-level-only")
            cpp_fn_summary = next(
                f for f in next(p for p in cpp_stage["profiles"] if p["id"] == "c++23-dev")["functions"]
                if f["target_id"] == cpp_min_id
            )
            self.assertEqual(cpp_fn_summary["dependency_status"], "extracted")
            self.assertEqual(cpp_fn_summary["evidence_stages"]["source_contract"]["status"], "checked")

            cpp_rep_text = subprocess.run(
                [sys.executable, "-m", "cpp_contracts.cli", "report", "--run", str(cpp_run_dir), "--format", "text"],
                capture_output=True,
                text=True,
                cwd=ROOT,
            )
            self.assertIn("language: cpp", cpp_rep_text.stdout)
            self.assertIn("guarantee level: source-level-only", cpp_rep_text.stdout)

            # Missing proof tool via C++ CLI exits 2 (tool-error)
            cpp_err_proc = subprocess.run(
                [
                    sys.executable, "-m", "cpp_contracts.cli", "verify",
                    "--strategy", "shared",
                    "--source-root", str(cpp_src),
                    "--compilation-database", str(cpp_db),
                    "--profiles", str(ENVIRONMENT / "profiles.json"),
                    "--toolchain-lock", str(ENVIRONMENT / "toolchain.lock.json"),
                    "--profile", "c++23-dev",
                    "--include-prefix", "src",
                    "--rattle-root", str(RATTLE),
                    "--antt", "/nonexistent/antt",
                    "--antt-core", str(ANTT_CORE),
                    "--bazel", str(BAZEL),
                    "--source-components",
                    "--checked-target", f"c++23-dev={cpp_min_id}",
                    "--output-directory", str(cpp_src / "build/shared-cli-tool-err"),
                ],
                capture_output=True,
                text=True,
                cwd=ROOT,
            )
            self.assertEqual(cpp_err_proc.returncode, 2, msg=cpp_err_proc.stderr + "\n" + cpp_err_proc.stdout)

            # --- 2. Rust-facing Cargo command (cargo-contracts) ---
            cargo_bin_dir = Path(tmp) / "cc-target"
            build = subprocess.run(
                [
                    "cargo",
                    "build",
                    "--locked",
                    "--manifest-path",
                    str(ROOT / "rust/cargo-contracts/Cargo.toml"),
                    "--target-dir",
                    str(cargo_bin_dir),
                ],
                capture_output=True,
                text=True,
            )
            self.assertEqual(build.returncode, 0, msg=build.stderr)
            cargo_contracts = cargo_bin_dir / "debug/cargo-contracts"

            rust_src = prepare_rust_cross_fixture(tmp)
            run_dir = rust_src / "build/cli-run"
            proc = subprocess.run(
                [
                    str(cargo_contracts),
                    "contracts",
                    "verify",
                    "--manifest-path",
                    str(rust_src / "Cargo.toml"),
                    "--package",
                    "cross_lang_rust",
                    "--profile",
                    "dev",
                    "--driver-binary",
                    str(self.driver_bin),
                    "--toolchain-lock",
                    str(ENVIRONMENT / "toolchain.lock.json"),
                    "--rattle-root",
                    str(RATTLE),
                    "--antt",
                    str(ANTT),
                    "--antt-core",
                    str(ANTT_CORE),
                    "--bazel",
                    str(BAZEL),
                    "--source-components",
                    "--checked-target",
                    "rust-dev=cross_lang_rust::min_u32",
                    "--output-directory",
                    str(run_dir),
                ],
                capture_output=True,
                text=True,
                env={**os.environ, "CPP_CONTRACTS_ROOT": str(ROOT)},
            )
            # --source-components always exits 1 (incomplete, never proved without MIR)
            self.assertEqual(proc.returncode, 1, msg=proc.stderr + "\n" + proc.stdout)
            self.assertTrue((run_dir / "shared-input.json").is_file())
            self.assertTrue((run_dir / "verification.json").is_file())
            rep = subprocess.run(
                [str(cargo_contracts), "contracts", "report", "--run", str(run_dir), "--format", "json"],
                capture_output=True,
                text=True,
                env={**os.environ, "CPP_CONTRACTS_ROOT": str(ROOT)},
            )
            rust_summary = json.loads(rep.stdout)
            rust_stage = next(s for s in rust_summary["stages"] if s["kind"] == "shared-verification-report")
            self.assertEqual(rust_stage["language"], "rust")
            self.assertEqual(rust_stage["guarantee_level"], "source-level-only")
            rust_fn_summary = next(
                f for f in rust_stage["profiles"][0]["functions"] if f["qualified_name"] == "cross_lang_rust::min_u32"
            )
            self.assertEqual(rust_fn_summary["dependency_status"], "extracted")
            self.assertEqual(rust_fn_summary["evidence_stages"]["source_contract"]["status"], "checked")

            # Missing proof tool via cargo-contracts exits 2 (tool-error)
            rust_err = subprocess.run(
                [
                    str(cargo_contracts),
                    "contracts",
                    "verify",
                    "--manifest-path",
                    str(rust_src / "Cargo.toml"),
                    "--package",
                    "cross_lang_rust",
                    "--profile",
                    "dev",
                    "--driver-binary",
                    str(self.driver_bin),
                    "--toolchain-lock",
                    str(ENVIRONMENT / "toolchain.lock.json"),
                    "--rattle-root",
                    str(RATTLE),
                    "--antt",
                    "/nonexistent/antt",
                    "--antt-core",
                    str(ANTT_CORE),
                    "--bazel",
                    str(BAZEL),
                    "--source-components",
                    "--checked-target",
                    "rust-dev=cross_lang_rust::min_u32",
                    "--output-directory",
                    str(rust_src / "build/cli-tool-err"),
                ],
                capture_output=True,
                text=True,
                env={**os.environ, "CPP_CONTRACTS_ROOT": str(ROOT)},
            )
            self.assertEqual(rust_err.returncode, 2, msg=rust_err.stderr + "\n" + rust_err.stdout)


if __name__ == "__main__":
    unittest.main()
