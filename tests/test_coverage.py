"""Real Clang inventory and sidecar lint exercise the durable backlog policy."""

import contextlib
import copy
import io
import json
from unittest.mock import patch
import unittest

from cpp_contracts.contracts import lint, scaffold
from cpp_contracts.coverage import CoverageError, bootstrap, check, combine
from cpp_contracts.coverage.policy import digest, snapshot, source_files

if __package__:
    from .contract_fixture import CoverageFixture, refresh_bindings
else:
    from contract_fixture import CoverageFixture, refresh_bindings


class CoverageTests(CoverageFixture):
    def refresh(self, report, ready=False):
        refresh_bindings(self.root, report, ready=ready)

    def test_initial_backlog_classification_and_profiles(self):
        result = check(self.report, self.baseline)
        self.assertEqual(result["status"], "passed", result)
        self.assertEqual(result["counts"], {"backlog": 4, "complete": 0, "required": 0})
        self.assertEqual({f["classification"] for f in result["functions"]}, {"definition", "defaulted", "deleted"})
        by_class = {c: [f["name"] for f in result["functions"] if f["classification"] == c]
                    for c in ("definition", "defaulted", "deleted")}
        self.assertEqual(by_class["defaulted"], ["Counter::Counter"])
        self.assertEqual(by_class["deleted"], ["Counter::Counter"])
        self.assertCountEqual(by_class["definition"], ["Counter::get", "increment"])
        declared = [f"{d}-{m}" for d in result["profile_definitions"]["dialects"]
                    for m in result["profile_definitions"]["modes"]]
        self.assertEqual([p["id"] for p in result["profiles"]], declared)
        unexamined = [p for p in result["profiles"] if p["status"] == "unexamined"]
        self.assertEqual(len(unexamined), 5)
        self.assertTrue(all(p["reason"] == "not selected" for p in unexamined))
        self.assertIn("unexamined", result["whole_library_status"])
        self.assertEqual(result["annotation_completeness"], "backlog")
        self.assertEqual(result["proof_status"], "unproved")
        self.assertTrue(all(f["proof_status"] == "unproved" for f in result["functions"]))

    def test_missing_entry_and_changed_pending_fail(self):
        path = self.root / "api.cc.contracts.hpp"
        original = path.read_text()
        path.unlink()
        missing = check(self.report, self.baseline)
        self.assertEqual(missing["status"], "failed")
        self.assertIn("missing", {d["code"] for d in missing["diagnostics"]})
        self.assertEqual(missing["annotation_completeness"], "unknown")
        self.assertEqual(missing["proof_status"], "unproved")
        self.assertIn("ready annotations are not proofs", missing["limits"])
        self.assertEqual(len(missing["profiles"]), 6)
        unexamined = [p for p in missing["profiles"] if p["status"] == "unexamined"]
        self.assertEqual(len(unexamined), 5)
        self.assertTrue(all(p["reason"] == "not selected" for p in unexamined))
        path.write_text(original)
        source = self.root / "api.cc"
        source.write_text(source.read_text().replace("value + 1", "value + 2"))
        current = self.inventory()
        self.assertEqual(check(current, self.baseline)["status"], "failed")
        self.refresh(current)
        result = check(current, self.baseline)
        self.assertEqual(result["status"], "failed")
        self.assertEqual(result["annotation_completeness"], "incomplete")
        self.assertEqual(result["counts"], {"backlog": 0, "complete": 0, "required": 4})
        self.assertTrue(all(f["completion"] == "required" for f in result["functions"]))
        self.refresh(current, ready=True)
        result = check(current, self.baseline)
        self.assertEqual(result["status"], "passed", result)
        self.assertEqual(result["proof_status"], "unproved")
        self.assertIn("ready annotations are not proofs", result["limits"])
        self.assertTrue(all(f["review_status"] == "invalidated" and f["proof_status"] == "unproved"
                            and f["annotation_status"] == "ready" and f["completion"] == "complete"
                            for f in result["functions"]))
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
        self.assertEqual(result["annotation_completeness"], "incomplete")
        self.assertEqual(result["status"], "failed")

    def test_unobserved_new_header_is_visible(self):
        (self.root / "unobserved.hh").write_text("inline int forgotten() { return 0; }\n")
        result = check(self.inventory(), self.baseline)
        self.assertEqual(result["status"], "failed")
        self.assertIn("new-unobserved-source", {d["code"] for d in result["diagnostics"]})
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
        other = self.inventory(selected_profiles=["c++26-release"])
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

    def test_partial_completion_keeps_unchanged_backlog_and_rejects_ready_regression(self):
        path = self.root / "api.cc.contracts.hpp"
        original = path.read_text()
        ready_clause = "//@ status ready\n//@ requires true\n//@ ensures true\n//@ throws false\n//@ modifies nothing"
        path.write_text(original.replace("//@ status pending", ready_clause))
        partial = check(self.report, self.baseline)
        self.assertEqual(partial["status"], "passed", partial)
        self.assertEqual(partial["counts"], {"backlog": 3, "complete": 1, "required": 0})
        self.assertEqual(partial["annotation_completeness"], "backlog")
        self.assertEqual(partial["proof_status"], "unproved")
        increment = next(f for f in partial["functions"] if f["name"] == "increment")
        self.assertEqual(increment["completion"], "complete")
        self.assertEqual(increment["review_status"], "invalidated")
        self.assertEqual(increment["proof_status"], "unproved")
        self.assertTrue(all(f["completion"] == "backlog" and f["review_status"] == "unchanged"
                            for f in partial["functions"] if f["name"] != "increment"))

        # Re-bootstrapping preserves existing ready annotations and rejects regressing them to pending.
        ready_baseline, created = bootstrap(self.report, self.synchronization)
        self.assertEqual(created, [])
        baseline_increment = next(f for f in ready_baseline["functions"] if f["name"] == "increment")
        self.assertEqual(baseline_increment["annotation_status"], "ready")
        path.write_text(original)
        regressed = check(self.report, ready_baseline)
        self.assertEqual(regressed["status"], "failed")
        self.assertEqual(regressed["annotation_completeness"], "incomplete")
        self.assertIn("completion-required", {d["code"] for d in regressed["diagnostics"]})

    def test_defaulted_deleted_declaration_only_and_inventory_exclusions(self):
        header = self.root / "api.hh"
        original_header = header.read_text()
        header_sidecar = self.root / "api.hh.contracts.hpp"
        original_sidecar = header_sidecar.read_text()
        header.write_text(original_header + "int declared_only(int value);\n")
        current = self.inventory()
        header_sidecar.unlink()
        scaffold(current)
        self.refresh(current)
        checked = lint(current)
        self.assertEqual(checked["status"], "passed", checked)
        snap = snapshot(current, checked)
        declared = next(f for f in snap["functions"] if f["name"] == "declared_only")
        self.assertEqual(declared["classification"], "declaration-only")

        # Invalid/missing classification is refused explicitly.
        malformed = copy.deepcopy(current)
        malformed["profiles"][0]["functions"][0]["classification"] = "unknown"
        with self.assertRaisesRegex(CoverageError, "explicit inventory classification"):
            snapshot(malformed, checked)

        # Removing the contract entry for a deleted constructor fails lint.
        blocks = header_sidecar.read_text().split("\n\n")
        deleted_id = next(f["id"] for f in current["profiles"][0]["functions"] if f["classification"] == "deleted")
        header_sidecar.write_text("\n\n".join(b for b in blocks if deleted_id not in b))
        missing_deleted = check(current, self.baseline)
        self.assertEqual(missing_deleted["status"], "failed")
        self.assertTrue(any(d["code"] == "missing" and d.get("target_id") == deleted_id
                            for d in missing_deleted["diagnostics"]))

        # Files in excluded inventory components never enter source_files or trigger new-unobserved-source.
        header.write_text(original_header)
        header_sidecar.write_text(original_sidecar)
        self.refresh(self.report)
        for excluded_path in ("tests/unit.cc", "apps/demo.cc", "third_party/ext.hh",
                              "vendor/dep.hh", "generated/gen.cc", "build/tmp.cc"):
            full = self.root / excluded_path
            full.parent.mkdir(parents=True, exist_ok=True)
            full.write_text("int excluded_fn() { return 0; }\n")
        result = check(self.inventory(), self.baseline)
        self.assertEqual(result["status"], "passed", result)
        self.assertEqual(result["source_files"], ["api.cc", "api.hh"])
        self.assertEqual(result["profiles"][0]["unobserved_source_files"], [])
        self.assertNotIn("api.cc.contracts.hpp", result["source_files"])

        # Configured exclude_prefixes follow the same inventory policy.
        (self.root / "skipped/hidden.hh").parent.mkdir()
        (self.root / "skipped/hidden.hh").write_text("inline int h() { return 0; }\n")
        excluded_report = self.inventory(exclude_prefixes=("skipped",))
        self.assertNotIn("skipped/hidden.hh", source_files(excluded_report))

    def test_snapshot_iterates_translation_units_once(self):
        checked = lint(self.report)
        reads = []

        class CountingList(list):
            def __iter__(self):
                reads.append(1)
                return super().__iter__()

        report = copy.deepcopy(self.report)
        report["profiles"][0]["translation_units"] = CountingList(report["profiles"][0]["translation_units"])
        snap = snapshot(report, checked)
        self.assertEqual(len(reads), 1)
        self.assertEqual(snap["profiles"][0]["unobserved_source_files"], [])


class MultiProfileCoverageTests(unittest.TestCase):
    """Multi-profile backlog completion tracks per-profile bindings without cross-profile reuse."""

    def setUp(self):
        import os
        from pathlib import Path
        import subprocess
        import tempfile
        from cpp_contracts.inventory import inventory

        self._inventory = inventory
        self.env = Path(os.environ.get("CPP_CONTRACTS_ENVIRONMENT", Path(__file__).parents[1] / "environment"))
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name) / "repo"
        self.root.mkdir()
        (self.root / "gate.hh").write_text("""#pragma once
namespace seastar {
struct Gate {
    int count = 0;
#ifdef SEASTAR_GATE_HOLDER_DEBUG
    void debug_hold() noexcept { count += 1; }
#else
    void debug_hold() noexcept { }
#endif
};
}
""")
        (self.root / "future.hh").write_text("""#pragma once
namespace seastar {
#ifdef SEASTAR_DEBUG_PROMISE
int report_failed(int code) noexcept;
#else
inline int report_failed(int code) noexcept { return code; }
#endif
}
""")
        (self.root / "future.cc").write_text("""#include "future.hh"
namespace seastar {
#ifdef SEASTAR_DEBUG_PROMISE
int report_failed(int code) noexcept { return code + 1; }
#endif
}
""")
        (self.root / "memory_diagnostics.hh").write_text("""#pragma once
namespace seastar {
void dump_memory(int level) noexcept;
}
""")
        (self.root / "memory.cc").write_text("""#include "memory_diagnostics.hh"
#include "future.hh"
#include "gate.hh"
namespace seastar {
#ifndef SEASTAR_DEFAULT_ALLOCATOR
void dump_memory(int level) noexcept { (void)level; }
#endif
int entry(Gate& g, int code) noexcept {
    g.debug_hold();
    dump_memory(code);
    return report_failed(code);
}
}
""")
        self.dev_db = self.root / "dev_commands.json"
        self.debug_db = self.root / "debug_commands.json"
        self.dev_db.write_text(json.dumps([
            {"directory": str(self.root), "file": "memory.cc",
             "arguments": ["clang++", "-I.", "-c", "memory.cc"]},
        ]))
        self.debug_db.write_text(json.dumps([
            {"directory": str(self.root), "file": name,
             "arguments": ["clang++", "-I.", "-DSEASTAR_GATE_HOLDER_DEBUG",
                           "-DSEASTAR_DEBUG_PROMISE", "-DSEASTAR_DEFAULT_ALLOCATOR", "-c", name]}
            for name in ("memory.cc", "future.cc")
        ]))
        git = lambda *args: subprocess.check_output(
            ["git", "-c", "commit.gpgsign=false", "-c", "user.name=Fixture",
             "-c", "user.email=fixture@example.invalid", "-C", str(self.root), *args],
            text=True, stderr=subprocess.STDOUT, timeout=30,
        )
        git("init", "-q")
        git("add", ".")
        git("commit", "-qm", "Initial multi-profile fixture")
        revision = git("rev-parse", "HEAD").strip()
        self.sync = {
            "baseline": {"repository": "fixture/seastar", "sha": revision},
            "upstream": {"sha": revision},
            "synchronization": {"method": "fast-forward"},
        }

    def combined(self):
        dev = self._inventory(self.root, self.dev_db, self.env / "profiles.json",
                              self.env / "toolchain.lock.json", selected_profiles=["c++23-dev"])
        debug = self._inventory(self.root, self.debug_db, self.env / "profiles.json",
                                self.env / "toolchain.lock.json", selected_profiles=["c++23-debug"])
        release = self._inventory(self.root, self.dev_db, self.env / "profiles.json",
                                  self.env / "toolchain.lock.json", selected_profiles=["c++23-release"])
        return combine({"c++23-dev": dev, "c++23-debug": debug, "c++23-release": release})

    def test_multiprofile_bootstrap_and_debug_only_pending_edit_requires_completion(self):
        initial = self.combined()
        baseline, created = bootstrap(initial, self.sync)
        self.assertCountEqual(created, [
            "future.cc.contracts.hpp",
            "future.hh.contracts.hpp",
            "gate.hh.contracts.hpp",
            "memory.cc.contracts.hpp",
            "memory_diagnostics.hh.contracts.hpp",
        ])
        initial_check = check(initial, baseline)
        self.assertEqual(initial_check["status"], "passed", initial_check)
        self.assertEqual(initial_check["examined_profiles"], ["c++23-dev", "c++23-debug", "c++23-release"])
        self.assertEqual(initial_check["unexamined_profiles"], ["c++26-dev", "c++26-debug", "c++26-release"])
        self.assertEqual(initial_check["proof_status"], "unproved")

        # Edit ONLY future.cc (which defines report_failed ONLY in c++23-debug).
        future_cc = self.root / "future.cc"
        future_cc.write_text(future_cc.read_text().replace("code + 1", "code + 2"))
        updated = self.combined()
        refresh_bindings(self.root, updated)
        result = check(updated, baseline)
        self.assertEqual(result["status"], "failed")
        self.assertEqual(result["annotation_completeness"], "incomplete")
        self.assertEqual(result["proof_status"], "unproved")

        required_diags = [d for d in result["diagnostics"] if d["code"] == "completion-required"]
        self.assertTrue(required_diags)
        # Every completion-required diagnostic belongs to c++23-debug (dev/release were untouched).
        self.assertEqual({d["profile_id"] for d in required_diags}, {"c++23-debug"})
        report_rows = {
            f["profile_id"]: f for f in result["functions"] if f["name"] == "seastar::report_failed"
        }
        self.assertEqual(report_rows["c++23-debug"]["completion"], "required")
        self.assertEqual(report_rows["c++23-debug"]["review_status"], "invalidated")
        self.assertEqual(report_rows["c++23-dev"]["completion"], "backlog")
        self.assertEqual(report_rows["c++23-dev"]["review_status"], "unchanged")
        self.assertEqual(report_rows["c++23-release"]["completion"], "backlog")
        self.assertEqual(report_rows["c++23-release"]["review_status"], "unchanged")

    def test_ready_function_per_profile_invalidation_under_profile_annotations(self):
        initial = self.combined()
        scaffold(initial)
        refresh_bindings(self.root, initial, ready=True)
        ready_baseline, created = bootstrap(initial, self.sync)
        self.assertEqual(created, [])
        baseline_fps = {
            (f["profile_id"], f["name"]): f["input_fingerprint"]
            for f in ready_baseline["functions"]
        }
        initial_check = check(initial, ready_baseline)
        self.assertEqual(initial_check["status"], "passed", initial_check)
        self.assertTrue(all(f["completion"] == "complete" and f["review_status"] == "unchanged"
                            for f in initial_check["functions"]))

        # Edit ONLY future.cc (compiled ONLY in c++23-debug).
        future_cc = self.root / "future.cc"
        future_cc.write_text(future_cc.read_text().replace("code + 1", "code + 2"))
        updated = self.combined()

        # 1. Unrefreshed debug-only change fails closed with stale binding.
        stale = check(updated, ready_baseline)
        self.assertEqual(stale["status"], "failed")
        self.assertIn("stale", {d["code"] for d in stale["diagnostics"]})

        # 2. Refreshed debug-only change invalidates c++23-debug while keeping c++23-dev
        #    and c++23-release unchanged on both combined (seastar::entry) and disjoint
        #    (seastar::report_failed) blocks.
        refresh_bindings(self.root, updated)
        refreshed = check(updated, ready_baseline)
        self.assertEqual(refreshed["status"], "passed", refreshed)
        self.assertEqual(refreshed["proof_status"], "unproved")
        by_key = {(f["profile_id"], f["name"]): f for f in refreshed["functions"]}
        for name in ("seastar::entry", "seastar::report_failed"):
            self.assertEqual(by_key[("c++23-debug", name)]["review_status"], "invalidated")
            self.assertNotEqual(by_key[("c++23-debug", name)]["review_input_fingerprint"],
                                baseline_fps[("c++23-debug", name)])
            for unchanged_profile in ("c++23-dev", "c++23-release"):
                self.assertEqual(by_key[(unchanged_profile, name)]["review_status"], "unchanged")
                self.assertEqual(by_key[(unchanged_profile, name)]["review_input_fingerprint"],
                                 baseline_fps[(unchanged_profile, name)])

        # 3. Editing a shared predicate clause on the combined seastar::entry block
        #    invalidates ALL profiles bound by that block (dev, debug, release).
        entry_id = next(f["id"] for f in updated["profiles"][0]["functions"]
                        if f["qualified_name"] == "seastar::entry")
        mem_sidecar = self.root / "memory.cc.contracts.hpp"
        lines = mem_sidecar.read_text().splitlines()
        out = []
        in_entry = False
        for line in lines:
            if line.startswith("//@ bind "):
                in_entry = json.loads(line.removeprefix("//@ bind "))["id"] == entry_id
            if in_entry and line == "//@ ensures true":
                out.append("//@ ensures code == code")
                in_entry = False
                continue
            out.append(line)
        mem_sidecar.write_text("\n".join(out) + "\n")
        predicate_edited = check(updated, ready_baseline)
        self.assertEqual(predicate_edited["status"], "passed", predicate_edited)
        edited_by_key = {(f["profile_id"], f["name"]): f for f in predicate_edited["functions"]}
        for profile_id in ("c++23-dev", "c++23-debug", "c++23-release"):
            self.assertEqual(edited_by_key[(profile_id, "seastar::entry")]["review_status"], "invalidated")
            self.assertNotEqual(edited_by_key[(profile_id, "seastar::entry")]["review_input_fingerprint"],
                                baseline_fps[(profile_id, "seastar::entry")])
        # Unrelated disjoint dev/release report_failed remains unchanged.
        self.assertEqual(edited_by_key[("c++23-dev", "seastar::report_failed")]["review_status"], "unchanged")
        self.assertEqual(edited_by_key[("c++23-release", "seastar::report_failed")]["review_status"], "unchanged")


if __name__ == "__main__":
    unittest.main()
