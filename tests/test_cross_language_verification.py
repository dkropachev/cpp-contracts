"""End-to-end cross-language verification tests for C++ and Rust through Rattle and AnTT (#47)."""

import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

from cpp_contracts.contracts import scaffold
from cpp_contracts.inventory import inventory
from cpp_contracts.rust_frontend import PINNED_NIGHTLY, ensure_driver_built, extract_rust_shared_input
from cpp_contracts.shared.cpp_adapter import extract_cpp_shared_input
from cpp_contracts.shared.verify import SharedVerificationError, assess_shared_source, verify_shared_source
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
            timeout=600,
            build_resources=BuildResources(jobs=2, memory_mb=8000),
        )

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
            cpp_report = verify_shared_source(
                cpp_extract,
                ENVIRONMENT / "toolchain.lock.json",
                Path(tmp) / "cpp-verify",
                self.tools,
                checked_targets=[
                    ("c++23-dev", cpp_units["min_u32"]["target_id"]),
                    ("c++23-dev", cpp_units["wrap_add_u32"]["target_id"]),
                ],
            )
            self.assertEqual(cpp_report["language"], "cpp")
            self.assertEqual(cpp_report["guarantee_level"], "source-level-only")
            cpp_fns = {
                f["target_id"]: f
                for f in next(p for p in cpp_report["profiles"] if p["id"] == "c++23-dev")["functions"]
            }
            for name in ("min_u32", "wrap_add_u32"):
                fn = cpp_fns[cpp_units[name]["target_id"]]
                self.assertEqual(fn["outcome"], "proved", msg=f"C++ {name} failed: {fn}")
                self.assertEqual(fn["evidence_stages"]["source_to_model"]["status"], "checked")
                self.assertEqual(fn["evidence_stages"]["source_contract"]["status"], "checked")
                self.assertEqual(fn["evidence_stages"]["ir_to_rattle_mir"]["status"], "checked")

            # 2. Full real Rattle + AnTT verification for Rust positive min_u32 + wrap_add_u32
            rust_report = verify_shared_source(
                rust_extract,
                ENVIRONMENT / "toolchain.lock.json",
                Path(tmp) / "rust-verify",
                self.tools,
                checked_targets=[
                    ("rust-dev", rust_units["min_u32"]["target_id"]),
                    ("rust-dev", rust_units["wrap_add_u32"]["target_id"]),
                ],
            )
            self.assertEqual(rust_report["language"], "rust")
            self.assertEqual(rust_report["guarantee_level"], "source-level-only")
            rust_fns = {f["target_id"]: f for f in rust_report["profiles"][0]["functions"]}
            for name in ("min_u32", "wrap_add_u32"):
                fn = rust_fns[rust_units[name]["target_id"]]
                self.assertEqual(fn["outcome"], "proved", msg=f"Rust {name} failed: {fn}")
                self.assertEqual(fn["evidence_stages"]["source_to_model"]["status"], "checked")
                self.assertEqual(fn["evidence_stages"]["source_contract"]["status"], "checked")
                self.assertEqual(fn["evidence_stages"]["ir_to_rattle_mir"]["status"], "checked")

    def test_negative_cases_classify_unproved_vs_violated_and_unsupported_and_missing_tool(self):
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
            bundle = rust_extract()
            units = {u["qualified_name"].split("::")[-1]: u for u in bundle["profiles"][0]["units"]}

            # Without counterexample -> bad_min_u32 is unproved (refusal, NOT violated);
            # With counterexample [1, 2] -> bad_wrap_add_u32 is violated (checked counterexample);
            # checked_add_u32 -> unsupported (overflow-checked + in dev profile).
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
                counterexamples={units["bad_wrap_add_u32"]["target_id"]: [1, 2]},
            )
            fns = {f["target_id"]: f for f in neg_report["profiles"][0]["functions"]}
            self.assertEqual(fns[units["bad_min_u32"]["target_id"]]["outcome"], "unproved")
            self.assertEqual(fns[units["bad_wrap_add_u32"]["target_id"]]["outcome"], "violated")
            self.assertEqual(fns[units["bad_wrap_add_u32"]["target_id"]]["counterevidence"]["status"], "checked")
            self.assertEqual(fns[units["checked_add_u32"]["target_id"]]["outcome"], "unsupported")

            # Missing proof tool is visible as tool-error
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

            # Source body change during verification invalidates freshness!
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
                    Path(tmp) / "rust-stale",
                    self.tools,
                    checked_targets=[("rust-dev", units["min_u32"]["target_id"])],
                )

    def test_cargo_contracts_cli_command_runs_and_reports(self):
        with tempfile.TemporaryDirectory() as tmp:
            # Build cargo-contracts binary on stable/host or active cargo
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
            self.assertTrue((run_dir / "verification.json").is_file())
            rep = subprocess.run(
                [str(cargo_contracts), "contracts", "report", "--run", str(run_dir), "--format", "json"],
                capture_output=True,
                text=True,
                env={**os.environ, "CPP_CONTRACTS_ROOT": str(ROOT)},
            )
            self.assertIn("shared-verification-report", rep.stdout)


if __name__ == "__main__":
    unittest.main()
