"""Real Clang inventory and sidecar lint exercise the durable backlog policy."""

import contextlib
import copy
import io
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
from unittest.mock import patch
import unittest

from cpp_contracts.contracts import lint, scaffold
from cpp_contracts.contracts.sidecars import binding, stub
from cpp_contracts.coverage import CoverageError, bootstrap, check, combine
from cpp_contracts.coverage.policy import digest
from cpp_contracts.inventory import inventory

ENVIRONMENT = Path(os.environ.get("CPP_CONTRACTS_ENVIRONMENT", Path(__file__).parents[1] / "environment"))


class CoverageTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        shutil.copytree(Path(__file__).parent / "fixtures/coverage", self.root, dirs_exist_ok=True)
        self.git("init", "-q")
        self.git("add", ".")
        self.git("-c", "user.name=Fixture", "-c", "user.email=fixture@example.invalid", "commit", "-qm", "Initial source")
        self.revision = self.git("rev-parse", "HEAD").strip()
        self.database = self.root / "compile_commands.json"
        self.database.write_text(json.dumps([{"directory": str(self.root), "file": "api.cc", "arguments": ["clang++", "-I.", "-c", "api.cc"]}]))
        self.synchronization = {"baseline": {"repository": "fixture/library", "sha": self.revision},
                                "upstream": {"sha": self.revision}, "synchronization": {"method": "fast-forward"}}
        self.report = self.inventory()
        self.baseline, self.created = bootstrap(self.report, self.synchronization)

    def git(self, *args):
        return subprocess.check_output(["git", "-C", str(self.root), *args], text=True)

    def inventory(self, **options):
        return inventory(self.root, self.database, ENVIRONMENT / "profiles.json", ENVIRONMENT / "toolchain.lock.json",
                         selected_profiles=["c++23-dev"], **options)

    def refresh(self, report, ready=False):
        # An explicit test-only reviewed binding refresh: keep annotations, never
        # call bootstrap again to excuse new or changed pending work.
        grouped = {}
        for profile in report["profiles"]:
            for entry in profile["functions"]:
                item = grouped.setdefault(entry["id"], (entry, {}))
                item[1][profile["id"]] = {k: entry[k] for k in ("source_fingerprint", "dependency_fingerprint")}
                item[1][profile["id"]]["input_fingerprint"] = profile["input_fingerprint"]
        for path in self.root.glob("*.contracts.hpp"):
            lines = path.read_text().splitlines()
            for index, line in enumerate(lines):
                if line.startswith("//@ bind "):
                    payload = json.loads(line.removeprefix("//@ bind "))
                    entry, profiles = grouped[payload["id"]]
                    lines[index] = "//@ bind " + json.dumps({**binding(entry), "profiles": profiles, "toolchain": report["toolchain"]["lock_fingerprint"]}, sort_keys=True)
            text = "\n".join(lines) + "\n"
            if ready:
                text = text.replace("//@ status pending", "//@ status ready\n//@ requires true\n//@ ensures true\n//@ throws false\n//@ modifies nothing")
            path.write_text(text)

    def test_initial_backlog_classification_and_profiles(self):
        result = check(self.report, self.baseline)
        self.assertEqual(result["status"], "passed", result)
        self.assertEqual(result["counts"]["backlog"], 4)
        self.assertEqual({f["classification"] for f in result["functions"]}, {"definition", "defaulted", "deleted"})
        self.assertEqual(sum(p["status"] == "unexamined" for p in result["profiles"]), 5)
        self.assertIn("unexamined", result["whole_library_status"])
        self.assertEqual(result["annotation_completeness"], "backlog")

    def test_missing_entry_and_changed_pending_fail(self):
        path = self.root / "api.cc.contracts.hpp"
        original = path.read_text()
        path.unlink()
        self.assertEqual(check(self.report, self.baseline)["status"], "failed")
        path.write_text(original)
        source = self.root / "api.cc"
        source.write_text(source.read_text().replace("value + 1", "value + 2"))
        current = self.inventory()
        self.assertEqual(check(current, self.baseline)["status"], "failed")
        self.refresh(current)
        result = check(current, self.baseline)
        self.assertEqual(result["status"], "failed")
        self.assertTrue(all(f["completion"] == "required" for f in result["functions"]))
        self.refresh(current, ready=True)
        result = check(current, self.baseline)
        self.assertEqual(result["status"], "passed", result)
        self.assertTrue(all(f["review_status"] == "invalidated" and f["proof_status"] == "unproved" for f in result["functions"]))
        self.assertEqual(result["annotation_completeness"], "complete-in-inventoried-inputs")

    def test_new_pending_function_never_becomes_initial_backlog(self):
        (self.root / "new.hh").write_text("inline int added() { return 1; }\n")
        source = self.root / "api.cc"
        source.write_text(source.read_text() + '#include "new.hh"\n')
        current = self.inventory()
        scaffold(current)
        self.refresh(current)
        result = check(current, self.baseline)
        added = next(f for f in result["functions"] if f["name"] == "added")
        self.assertEqual(added["completion"], "required")
        self.assertEqual(result["status"], "failed")

    def test_unobserved_new_header_is_visible(self):
        (self.root / "unobserved.hh").write_text("inline int forgotten() { return 0; }\n")
        result = check(self.inventory(), self.baseline)
        self.assertIn("unobserved.hh", result["profiles"][0]["unobserved_source_files"])
        self.assertIn("unexamined", result["whole_library_status"])

    def test_annotation_model_and_handwritten_proof_edits_invalidate(self):
        path = self.root / "api.cc.contracts.hpp"
        path.write_text(path.read_text().replace("//@ status pending", "//@ status pending\n//@ model stable(value) -> bool = true\n//@ proof increment.antt"))
        (self.root / "increment.antt").write_text("-- unproved input\n")
        result = check(self.report, self.baseline)
        self.assertEqual(result["status"], "failed")
        changed = next(f for f in result["functions"] if f["name"] == "increment")
        self.assertEqual(changed["review_status"], "invalidated")
        first = changed["proof_input_fingerprint"]
        (self.root / "increment.antt").write_text("-- changed proof input\n")
        second = next(f for f in check(self.report, self.baseline)["functions"] if f["name"] == "increment")
        self.assertNotEqual(first, second["proof_input_fingerprint"])

    def test_scope_narrowing_and_profile_removal_fail(self):
        narrowed = self.inventory(include_prefixes=("api.cc",))
        self.assertEqual(check(narrowed, self.baseline)["status"], "failed")
        baseline = copy.deepcopy(self.baseline)
        baseline["profiles"][1]["status"] = "inventoried"
        baseline["baseline_fingerprint"] = digest({k: v for k, v in baseline.items() if k != "baseline_fingerprint"})
        self.assertIn("profile-unexamined", {d["code"] for d in check(self.report, baseline)["diagnostics"]})

    def test_distinct_actual_configuration_reports_join_without_hiding_status(self):
        other = inventory(self.root, self.database, ENVIRONMENT / "profiles.json", ENVIRONMENT / "toolchain.lock.json",
                          selected_profiles=["c++26-release"])
        result = combine({"c++23-dev": self.report, "c++26-release": other})
        self.assertEqual(sum(p["status"] == "inventoried" for p in result["profiles"]), 2)
        self.assertEqual(len(result["configuration_reports"]), 2)
        self.assertTrue(all(e["profile_visibility"]["c++26-release"] == "visible" for e in result["profiles"][0]["functions"]))
        broken = copy.deepcopy(other)
        broken["scope"]["include_prefixes"] = ["src"]
        with self.assertRaises(CoverageError):
            combine({"c++23-dev": self.report, "c++26-release": broken})

    def test_command_context_edit_invalidates_pending(self):
        commands = json.loads(self.database.read_text())
        commands[0]["arguments"].append("-DNEW_CONFIGURATION=1")
        self.database.write_text(json.dumps(commands))
        current = self.inventory()
        self.refresh(current)
        result = check(current, self.baseline)
        self.assertEqual(result["status"], "failed")
        self.assertTrue(all(f["completion"] == "required" for f in result["functions"]))

    def test_type_model_edit_invalidates_pending_dependents(self):
        path = self.root / "api.hh.contracts.hpp"
        lines = path.read_text().splitlines()
        for index, line in enumerate(lines):
            if line.startswith("//@ type "):
                lines[index] += "\n//@ model nonnegative(self) -> bool = self.count >= 0"
        path.write_text("\n".join(lines) + "\n")
        result = check(self.report, self.baseline)
        self.assertEqual(result["status"], "failed")
        self.assertTrue(all(f["review_status"] == "invalidated" for f in result["functions"]))

    def test_disappearing_id_is_not_silently_excused(self):
        # Real source removal still needs explicit review: the report must not
        # infer deletion merely from a missing identity in a reduced AST.
        source = self.root / "api.cc"
        source.write_text('#include "api.hh"\n')
        header = self.root / "api.hh"
        header.write_text(header.read_text().replace("int increment(int value);\n", ""))
        current = self.inventory()
        (self.root / "api.cc.contracts.hpp").unlink()
        self.refresh(current)
        result = check(current, self.baseline)
        self.assertIn("function-unexamined", {d["code"] for d in result["diagnostics"]})

    def test_cli_never_overwrites_baseline_or_leaves_stale_success(self):
        from cpp_contracts.coverage.__main__ import main
        source = self.root / "inventory.json"
        source.write_text(json.dumps(self.report))
        baseline = self.root / "initial.json"
        baseline.write_text(json.dumps(self.baseline))
        output = self.root / "coverage.json"
        argv = ["coverage", "check", "--inventory", str(source), "--baseline", str(baseline), "--output", str(output)]
        with patch("sys.argv", argv):
            self.assertEqual(main(), 0)
        self.assertEqual(json.loads(output.read_text())["status"], "passed")
        source.write_text("bad JSON")
        with patch("sys.argv", argv), contextlib.redirect_stderr(io.StringIO()):
            self.assertEqual(main(), 2)
        self.assertFalse(output.exists())
        before = baseline.read_bytes()
        argv = ["coverage", "bootstrap", "--inventory", str(source), "--baseline", str(baseline), "--synchronization", str(self.root / "sync.json")]
        with patch("sys.argv", argv), contextlib.redirect_stderr(io.StringIO()):
            self.assertEqual(main(), 2)
        self.assertEqual(baseline.read_bytes(), before)

    def test_bootstrap_requires_synchronized_ancestry_and_preserves_sidecars(self):
        before = {p: p.read_bytes() for p in self.root.glob("*.contracts.hpp")}
        record = copy.deepcopy(self.synchronization)
        record["baseline"]["sha"] = record["upstream"]["sha"] = "0" * 40
        with self.assertRaises(CoverageError):
            bootstrap(self.report, record)
        self.assertEqual(before, {p: p.read_bytes() for p in before})
        corrupt = copy.deepcopy(self.baseline)
        corrupt["functions"].clear()
        with self.assertRaises(CoverageError):
            check(self.report, corrupt)


if __name__ == "__main__":
    unittest.main()
