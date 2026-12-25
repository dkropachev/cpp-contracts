"""Tests for adapting the existing C++ scalar verification path to the shared interface (#44)."""

import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

from cpp_contracts.contracts import lint, scaffold
from cpp_contracts.inventory import inventory
from cpp_contracts.shared.cpp_adapter import adapt_cpp_bundle, extract_cpp_shared_input
from cpp_contracts.shared.scalar import SharedUnsupported, check_unit_supported, generate_from_unit
from cpp_contracts.shared.schema import INPUT_KIND, SEMANTICS, validate_shared_input
from cpp_contracts.shared.verify import assess_shared_source, verify_shared_source
from cpp_contracts.verification import BuildResources, ProofTools

ROOT = Path(__file__).resolve().parents[1]
ENVIRONMENT = Path(os.environ.get("CPP_CONTRACTS_ENVIRONMENT", ROOT / "environment"))
FIXTURE = ROOT / "tests/fixtures/verification"
RATTLE = Path(os.environ.get("RATTLE_SOURCE", "/opt/rattle/rattle"))
ANTT = Path(os.environ.get("ANTT", "/usr/local/bin/antt"))
ANTT_CORE = Path(os.environ.get("ANTT_CORE", "/usr/local/bin/antt-core"))
BAZEL = Path(os.environ.get("BAZEL", "/usr/local/bin/bazel"))


def prepare_cpp_fixture(tmp_dir):
    source = Path(tmp_dir) / "repo"
    shutil.copytree(FIXTURE, source)
    subprocess.run(["git", "init", "-q"], cwd=source, check=True)
    subprocess.run(["git", "config", "user.email", "test@example.com"], cwd=source, check=True)
    subprocess.run(["git", "config", "user.name", "Test"], cwd=source, check=True)
    subprocess.run(["git", "add", "."], cwd=source, check=True)
    subprocess.run(["git", "commit", "-q", "-m", "initial"], cwd=source, check=True)
    db = source / "build/compile_commands.json"
    db.parent.mkdir(parents=True, exist_ok=True)
    db.write_text(json.dumps([{
        "directory": str(source),
        "file": str(source / "src/cases.cc"),
        "arguments": ["clang++", "-std=c++23", "-c", "src/cases.cc", "-o", "build/cases.o"],
    }]))
    inv = inventory(
        source, db, ENVIRONMENT / "profiles.json", ENVIRONMENT / "toolchain.lock.json",
        selected_profiles=["c++23-dev"], include_prefixes=["src"],
    )
    scaffold(inv)
    sidecar = source / "src/cases.cc.contracts.hpp"
    text = sidecar.read_text()
    conditions = {
        "identity": ("true", "result == old(x)"),
        "larger": ("true", "result >= x && result >= y"),
        "increment": ("x < 4294967295", "result == x + 1"),
        "wrap": ("true", "result == machine(x + 1)"),
        "product": ("x <= 100 && y <= 100", "result == x * y"),
        "conditional": ("true", "result == (x != 0 ? x : y)"),
        "narrow": ("true", "result < 4294967296"),
        "broken": ("x < 4294967294", "result == x + 1"),
    }
    blocks = text.split("\n\n")
    updated = []
    for block in blocks:
        for name, (req, ens) in conditions.items():
            if f"//@ target checked::{name}(" in block or f"//@ target {name}(" in block:
                block = block.replace(
                    "//@ status pending",
                    f"//@ status ready\n//@ requires {req}\n//@ ensures {ens}\n//@ throws false\n//@ modifies nothing",
                )
        updated.append(block)
    sidecar.write_text("\n\n".join(updated))
    return source, db


class SharedCppAdapterTests(unittest.TestCase):
    def test_cpp_adapter_requires_no_rust_modules_or_tools(self):
        # C++-only consumers can import and use the C++ adapter without Rust installed.
        self.assertNotIn("cpp_contracts.rust_frontend", sys.modules)
        self.assertTrue(callable(extract_cpp_shared_input))
        self.assertTrue(callable(adapt_cpp_bundle))

    def test_real_cpp_fixture_adapts_to_shared_interface_preserving_binding_and_unsupported(self):
        with tempfile.TemporaryDirectory() as tmp:
            source, db = prepare_cpp_fixture(tmp)
            bundle = extract_cpp_shared_input(
                source, db, ENVIRONMENT / "profiles.json", ENVIRONMENT / "toolchain.lock.json",
                selected_profiles=["c++23-dev"], include_prefixes=["src"],
            )
            validate_shared_input(bundle)
            self.assertEqual(bundle["kind"], INPUT_KIND)
            self.assertEqual(bundle["semantics"], SEMANTICS)
            self.assertEqual(bundle["language"], "cpp")
            profile = next(p for p in bundle["profiles"] if p["id"] == "c++23-dev")
            self.assertEqual(profile["status"], "extracted")
            by_name = {u["qualified_name"].split("::")[-1]: u for u in profile["units"]}
            for supported_name in ("identity", "larger", "increment", "wrap", "product", "conditional", "narrow"):
                unit = by_name[supported_name]
                self.assertEqual(unit["extraction_status"], "extracted")
                self.assertEqual(unit["source_receipt"]["language"], "cpp")
                self.assertTrue(unit["source_receipt"]["sidecar_file"].endswith(".contracts.hpp"))
                check_unit_supported(unit)
                out = Path(tmp) / ("gen-" + supported_name)
                files = generate_from_unit(unit, out, RATTLE, RATTLE.parent / "antt")
                self.assertIn("src/main.rt", files)
                self.assertIn("antt/src/Lib.antt", files)
            # Loop or caller in the fixture remains explicitly unsupported.
            for unsupported_name in ("loop_sum", "caller"):
                if unsupported_name in by_name:
                    with self.assertRaises(SharedUnsupported):
                        check_unit_supported(by_name[unsupported_name])

    @unittest.skipUnless(ANTT.is_file() and ANTT_CORE.is_file() and (RATTLE / "build/rattle").is_file(),
                         "requires pinned AnTT and Rattle proof tools")
    def test_shared_source_contracts_check_positive_and_reject_broken_cpp(self):
        with tempfile.TemporaryDirectory() as tmp:
            source, db = prepare_cpp_fixture(tmp)
            extract = lambda: extract_cpp_shared_input(
                source, db, ENVIRONMENT / "profiles.json", ENVIRONMENT / "toolchain.lock.json",
                selected_profiles=["c++23-dev"], include_prefixes=["src"],
            )
            bundle = extract()
            profile = next(p for p in bundle["profiles"] if p["id"] == "c++23-dev")
            by_name = {u["qualified_name"].split("::")[-1]: u for u in profile["units"]}
            tools = ProofTools(RATTLE, ANTT, ANTT_CORE, BAZEL, timeout=300,
                               build_resources=BuildResources(jobs=2, memory_mb=8000))
            report = assess_shared_source(
                extract,
                ENVIRONMENT / "toolchain.lock.json",
                Path(tmp) / "shared-assess",
                tools,
                checked_targets=[
                    ("c++23-dev", by_name["wrap"]["target_id"]),
                    ("c++23-dev", by_name["broken"]["target_id"]),
                ],
                counterexamples={by_name["broken"]["target_id"]: [1]},
            )
            self.assertEqual(report["language"], "cpp")
            self.assertEqual(report["guarantee_level"], "source-level-only")
            fn_by_id = {f["target_id"]: f for f in next(p for p in report["profiles"] if p["id"] == "c++23-dev")["functions"]}
            wrap_res = fn_by_id[by_name["wrap"]["target_id"]]
            broken_res = fn_by_id[by_name["broken"]["target_id"]]
            self.assertEqual(wrap_res["evidence_stages"]["source_contract"]["status"], "checked")
            self.assertEqual(broken_res["outcome"], "violated")
            self.assertEqual(broken_res["counterevidence"]["status"], "checked")


if __name__ == "__main__":
    unittest.main()
