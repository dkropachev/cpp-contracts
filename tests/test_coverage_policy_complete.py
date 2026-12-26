"""Comprehensive tests for Issue #7 whole-library annotation coverage acceptance criteria."""

import copy
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

from cpp_contracts import annotation_session
from cpp_contracts.contracts import lint, scaffold
from cpp_contracts.contracts.sidecars import binding
from cpp_contracts.coverage import CoverageError, bootstrap, check, combine
from cpp_contracts.coverage.durable import bootstrap_durable, check_durable
from cpp_contracts.coverage.policy import digest, snapshot, source_files
from cpp_contracts.inventory import inventory
from cpp_contracts.inventory.durable import inventory_durable, stream_digest
from cpp_contracts.inventory.extract import EXCLUDED_PARTS


ENVIRONMENT = Path(os.environ.get("CPP_CONTRACTS_ENVIRONMENT", Path(__file__).parents[1] / "environment"))


def _refresh_bindings(root, report, *, ready=False, target_names=None):
    grouped = {}
    for profile in report["profiles"]:
        for entry in profile["functions"]:
            item = grouped.setdefault(entry["id"], (entry, {}))
            item[1][profile["id"]] = {
                "source_fingerprint": entry["source_fingerprint"],
                "dependency_fingerprint": entry["dependency_fingerprint"],
                "input_fingerprint": profile["input_fingerprint"],
            }
    ready_block = (
        "//@ status ready\n"
        "//@ requires true\n"
        "//@ ensures true\n"
        "//@ throws false\n"
        "//@ modifies nothing"
    )
    for path in sorted(root.glob("*.contracts.hpp")):
        lines = path.read_text().splitlines()
        out = []
        current_name = None
        for line in lines:
            if line.startswith("//@ bind "):
                payload = json.loads(line.removeprefix("//@ bind "))
                entry, profiles = grouped[payload["id"]]
                current_name = entry["qualified_name"]
                refreshed = {
                    **binding(entry),
                    "profiles": profiles,
                    "toolchain": report["toolchain"]["lock_fingerprint"],
                }
                out.append("//@ bind " + json.dumps(refreshed, sort_keys=True))
            elif ready and line == "//@ status pending" and (target_names is None or current_name in target_names):
                out.append(ready_block)
            else:
                out.append(line)
        path.write_text("\n".join(out) + "\n")


class CoveragePolicyEndToEndTests(unittest.TestCase):
    """Real Clang + sidecar lint + durable + AnnotationSession tests for Issue #7."""

    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.base = Path(temporary.name)
        self.root = self.base / "repo"
        self.root.mkdir()
        (self.root / "api.hh").write_text(
            "#pragma once\n"
            "struct Counter {\n"
            "    int count;\n"
            "    Counter() = default;\n"
            "    Counter(const Counter&) = delete;\n"
            "    int get() const { return count; }\n"
            "};\n"
            "int increment(int value);\n"
            "int external_hook(int x);\n"
            "void forbidden(double) = delete;\n"
        )
        (self.root / "api.cc").write_text(
            '#include "api.hh"\n'
            "int increment(int value) { return value + 1; }\n"
        )
        self.git("init", "-q")
        self.git("add", ".")
        self.git("-c", "user.name=Fixture", "-c", "user.email=fixture@example.invalid", "commit", "-qm", "Initial")
        self.revision = self.git("rev-parse", "HEAD").strip()
        self.database = self.root / "compile_commands.json"
        self.database.write_text(
            json.dumps([{"directory": str(self.root), "file": "api.cc", "arguments": ["clang++", "-I.", "-c", "api.cc"]}])
        )
        self.synchronization = {
            "baseline": {"repository": "fixture/library", "sha": self.revision},
            "upstream": {"sha": self.revision},
            "synchronization": {"method": "fast-forward"},
        }
        self.report = self.inventory()
        self.baseline, self.created = bootstrap(self.report, self.synchronization)

    def git(self, *args):
        return subprocess.check_output(["git", "-C", str(self.root), *args], text=True)

    def inventory(self, *, selected_profiles=("c++23-dev",), **options):
        return inventory(
            self.root,
            self.database,
            ENVIRONMENT / "profiles.json",
            ENVIRONMENT / "toolchain.lock.json",
            selected_profiles=list(selected_profiles),
            **options,
        )

    def test_unchanged_initial_pending_backlog_accepted_and_visible(self):
        expected_declared = [
            f"{dialect}-{mode}"
            for dialect in self.report["profile_definitions"]["dialects"]
            for mode in self.report["profile_definitions"]["modes"]
        ]
        self.assertEqual(self.baseline["declared_profiles"], expected_declared)
        self.assertEqual(self.baseline["examined_profiles"], ["c++23-dev"])
        self.assertEqual(self.baseline["unexamined_profiles"], [p for p in expected_declared if p != "c++23-dev"])

        result = check(self.report, self.baseline)
        self.assertEqual(result["status"], "passed", result)
        self.assertEqual(result["annotation_completeness"], "backlog")
        self.assertEqual(result["proof_status"], "unproved")
        self.assertEqual(result["counts"], {"backlog": 6, "complete": 0, "required": 0})
        self.assertEqual(result["declared_profiles"], expected_declared)
        self.assertEqual(result["examined_profiles"], ["c++23-dev"])
        self.assertEqual(result["unexamined_profiles"], [p for p in expected_declared if p != "c++23-dev"])
        self.assertTrue(
            all(
                f["annotation_status"] == "pending"
                and f["completion"] == "backlog"
                and f["review_status"] == "unchanged"
                and f["proof_status"] == "unproved"
                for f in result["functions"]
            )
        )

    def test_missing_entry_new_pending_changed_pending_fail_and_ready_passes_unproved(self):
        # 1. Missing entry fails lint while keeping declared/examined/unexamined profiles explicit.
        cc_sidecar = self.root / "api.cc.contracts.hpp"
        original_cc_sidecar = cc_sidecar.read_text()
        cc_sidecar.unlink()
        missing = check(self.report, self.baseline)
        self.assertEqual(missing["status"], "failed")
        self.assertIn("missing", {d["code"] for d in missing["diagnostics"]})
        self.assertEqual(missing["annotation_completeness"], "unknown")
        self.assertEqual(missing["proof_status"], "unproved")
        self.assertEqual(len(missing["declared_profiles"]), 6)
        self.assertEqual(missing["examined_profiles"], ["c++23-dev"])
        self.assertEqual(len(missing["unexamined_profiles"]), 5)
        cc_sidecar.write_text(original_cc_sidecar)

        # 2. New function with status: pending fails completion requirement.
        (self.root / "extra.hh").write_text("#pragma once\ninline int added_fn(int x) { return x * 2; }\n")
        api_cc = self.root / "api.cc"
        api_cc.write_text(api_cc.read_text() + '#include "extra.hh"\n')
        after_add = self.inventory()
        scaffold(after_add)
        _refresh_bindings(self.root, after_add)
        pending_new = check(after_add, self.baseline)
        self.assertEqual(pending_new["status"], "failed")
        self.assertEqual(pending_new["annotation_completeness"], "incomplete")
        added_entry = next(f for f in pending_new["functions"] if f["name"] == "added_fn")
        self.assertEqual(added_entry["completion"], "required")
        self.assertEqual(added_entry["review_status"], "invalidated")
        self.assertIn("completion-required", {d["code"] for d in pending_new["diagnostics"]})

        # 3. Changed function with status: pending fails even after binding refresh.
        api_cc.write_text(api_cc.read_text().replace("value + 1", "value + 3"))
        after_edit = self.inventory()
        _refresh_bindings(self.root, after_edit)
        pending_changed = check(after_edit, self.baseline)
        self.assertEqual(pending_changed["status"], "failed")
        self.assertEqual(pending_changed["annotation_completeness"], "incomplete")
        self.assertTrue(all(f["completion"] == "required" for f in pending_changed["functions"]))

        # 4. Changed & new functions with ready contract + updated binding pass, but remain unproved.
        _refresh_bindings(self.root, after_edit, ready=True)
        passed = check(after_edit, self.baseline)
        self.assertEqual(passed["status"], "passed", passed)
        self.assertEqual(passed["annotation_completeness"], "complete-in-inventoried-inputs")
        self.assertEqual(passed["proof_status"], "unproved")
        self.assertIn("ready annotations are not proofs", passed["limits"])
        self.assertTrue(
            all(
                f["annotation_status"] == "ready"
                and f["completion"] == "complete"
                and f["review_status"] == "invalidated"
                and f["proof_status"] == "unproved"
                for f in passed["functions"]
            )
        )

    def test_defaulted_deleted_classification_and_exclusion_policy(self):
        result = check(self.report, self.baseline)
        by_class = {}
        for fn in result["functions"]:
            by_class.setdefault(fn["classification"], []).append(fn["name"])
        self.assertEqual(by_class["defaulted"], ["Counter::Counter"])
        self.assertCountEqual(by_class["deleted"], ["Counter::Counter", "forbidden"])
        self.assertEqual(by_class["declaration-only"], ["external_hook"])
        self.assertCountEqual(by_class["definition"], ["Counter::get", "increment"])

        # Implicit compiler-generated special members (e.g., ~Counter, move ctor/assign) are not listed.
        names = [fn["name"] for fn in result["functions"]]
        self.assertNotIn("Counter::~Counter", names)
        self.assertNotIn("Counter::operator=", names)

        # Excluded categories (tests, apps, vendor, vendored, third_party, generated, build) are excluded.
        for excluded_rel in (
            "tests/test_counter.cc",
            "apps/main.cc",
            "vendor/lib.hh",
            "vendored/dep.cc",
            "third_party/ext.hh",
            "generated/auto.cc",
            "build/out.cc",
        ):
            full = self.root / excluded_rel
            full.parent.mkdir(parents=True, exist_ok=True)
            full.write_text("inline int ignored_fn() { return 0; }\n")
        after_excluded = check(self.inventory(), self.baseline)
        self.assertEqual(after_excluded["status"], "passed", after_excluded)
        self.assertEqual(after_excluded["source_files"], ["api.cc", "api.hh"])
        self.assertEqual(after_excluded["profiles"][0]["unobserved_source_files"], [])

        # A new first-party header cannot be silently dropped from whole-library tracking.
        (self.root / "first_party_unobserved.hh").write_text("inline int missed() { return 7; }\n")
        unobserved = check(self.inventory(), self.baseline)
        self.assertEqual(unobserved["status"], "failed")
        self.assertIn("new-unobserved-source", {d["code"] for d in unobserved["diagnostics"]})
        self.assertIn("first_party_unobserved.hh", unobserved["profiles"][0]["unobserved_source_files"])

    def test_multi_profile_report_names_declared_examined_and_unexamined_profiles(self):
        dev = self.inventory(selected_profiles=("c++23-dev",))
        rel = self.inventory(selected_profiles=("c++26-release",))
        combined = combine({"c++23-dev": dev, "c++26-release": rel})
        # Re-scaffold sidecars cleanly for the combined two-profile report.
        for sidecar in self.root.glob("*.contracts.hpp"):
            sidecar.unlink()
        multi_baseline, _ = bootstrap(combined, self.synchronization)
        multi_result = check(combined, multi_baseline)
        self.assertEqual(multi_result["status"], "passed", multi_result)
        self.assertEqual(
            multi_result["declared_profiles"],
            ["c++23-dev", "c++23-debug", "c++23-release", "c++26-dev", "c++26-debug", "c++26-release"],
        )
        self.assertEqual(multi_result["examined_profiles"], ["c++23-dev", "c++26-release"])
        self.assertEqual(
            multi_result["unexamined_profiles"],
            ["c++23-debug", "c++23-release", "c++26-dev", "c++26-debug"],
        )
        self.assertIn("unexamined", multi_result["whole_library_status"])
        self.assertEqual(multi_result["proof_status"], "unproved")

        # Dropping a previously examined profile must fail with profile-unexamined.
        _refresh_bindings(self.root, dev)
        dropped = check(dev, multi_baseline)
        self.assertEqual(dropped["status"], "failed")
        self.assertIn("profile-unexamined", {d["code"] for d in dropped["diagnostics"]})
        self.assertEqual(dropped["examined_profiles"], ["c++23-dev"])
        self.assertIn("c++26-release", dropped["unexamined_profiles"])

    def test_strict_separation_of_ready_annotations_and_proof_status_including_durable(self):
        _refresh_bindings(self.root, self.report, ready=True)
        result = check(self.report, self.baseline)
        self.assertEqual(result["status"], "passed", result)
        self.assertEqual(result["annotation_completeness"], "complete-in-inventoried-inputs")
        self.assertEqual(result["counts"], {"backlog": 0, "complete": 6, "required": 0})
        self.assertEqual(result["proof_status"], "unproved")
        self.assertTrue(all(f["annotation_status"] == "ready" and f["proof_status"] == "unproved" for f in result["functions"]))
        self.assertIn("ready annotations are not proofs", result["limits"])
        self.assertIn("passing policy is not whole-library annotation completeness", result["limits"])
        self.assertIn("unobserved files and unexamined configurations remain outside any completeness claim", result["limits"])

        # Durable bootstrap/check produce identical baseline and coverage results.
        durable_dir = self.base / "durable-inventory"
        inventory_durable(
            durable_dir,
            self.root,
            self.database,
            ENVIRONMENT / "profiles.json",
            ENVIRONMENT / "toolchain.lock.json",
            selected_profiles=["c++23-dev"],
        )
        durable_baseline, created = bootstrap_durable(durable_dir, self.synchronization)
        self.assertEqual(created, [])
        ordinary_baseline, _ = bootstrap(self.report, self.synchronization)
        self.assertEqual(durable_baseline, ordinary_baseline)
        durable_result = check_durable(durable_dir, self.baseline)
        self.assertEqual(durable_result, result)
        self.assertEqual(durable_result["proof_status"], "unproved")

    def test_fingerprint_invalidation_on_source_header_and_compile_flag_changes(self):
        initial = check(self.report, self.baseline)
        initial_fp = {
            f["name"]: (f["review_input_fingerprint"], f["proof_input_fingerprint"])
            for f in initial["functions"]
            if f["classification"] == "definition"
        }

        # (a) Source file change invalidates binding and review/proof fingerprints.
        api_cc = self.root / "api.cc"
        orig_cc = api_cc.read_text()
        api_cc.write_text(orig_cc.replace("value + 1", "value + 5"))
        src_report = self.inventory()
        self.assertEqual(check(src_report, self.baseline)["status"], "failed")
        _refresh_bindings(self.root, src_report, ready=True)
        src_checked = check(src_report, self.baseline)
        self.assertEqual(src_checked["status"], "passed", src_checked)
        inc_after_src = next(f for f in src_checked["functions"] if f["name"] == "increment")
        self.assertEqual(inc_after_src["review_status"], "invalidated")
        self.assertNotEqual(inc_after_src["review_input_fingerprint"], initial_fp["increment"][0])
        self.assertNotEqual(inc_after_src["proof_input_fingerprint"], initial_fp["increment"][1])
        fp_after_src = inc_after_src["proof_input_fingerprint"]

        # (b) Header file change invalidates binding and review/proof fingerprints across observers.
        api_hh = self.root / "api.hh"
        api_hh.write_text(api_hh.read_text().replace("return count;", "return count + 0;"))
        hdr_report = self.inventory()
        self.assertEqual(check(hdr_report, self.baseline)["status"], "failed")
        _refresh_bindings(self.root, hdr_report, ready=True)
        hdr_checked = check(hdr_report, self.baseline)
        self.assertEqual(hdr_checked["status"], "passed", hdr_checked)
        inc_after_hdr = next(f for f in hdr_checked["functions"] if f["name"] == "increment")
        get_after_hdr = next(f for f in hdr_checked["functions"] if f["name"] == "Counter::get")
        self.assertNotEqual(inc_after_hdr["proof_input_fingerprint"], fp_after_src)
        self.assertNotEqual(get_after_hdr["proof_input_fingerprint"], initial_fp["Counter::get"][1])
        fp_after_hdr = {f["target_id"]: f["proof_input_fingerprint"] for f in hdr_checked["functions"]}

        # (c) Compile-flag change invalidates binding and review/proof fingerprints for all functions.
        commands = json.loads(self.database.read_text())
        commands[0]["arguments"].append("-DCOVERAGE_FLAG_TEST=1")
        self.database.write_text(json.dumps(commands))
        flag_report = self.inventory()
        self.assertEqual(check(flag_report, self.baseline)["status"], "failed")
        _refresh_bindings(self.root, flag_report, ready=True)
        flag_checked = check(flag_report, self.baseline)
        self.assertEqual(flag_checked["status"], "passed", flag_checked)
        for fn in flag_checked["functions"]:
            self.assertEqual(fn["review_status"], "invalidated")
            self.assertNotEqual(fn["proof_input_fingerprint"], fp_after_hdr[fn["target_id"]])
            self.assertEqual(fn["proof_status"], "unproved")

    def test_annotation_session_guard_capture_determinism_and_soundness(self):
        # Reset sidecars so AnnotationSession performs bootstrap + lint + check cleanly.
        for sidecar in self.root.glob("*.contracts.hpp"):
            sidecar.unlink()
        durable_dir = self.base / "durable-session"
        inventory_durable(
            durable_dir,
            self.root,
            self.database,
            ENVIRONMENT / "profiles.json",
            ENVIRONMENT / "toolchain.lock.json",
            selected_profiles=["c++23-dev"],
        )
        session_dir = self.base / "session-out"
        with annotation_session.AnnotationSession(durable_dir, session_dir) as sess:
            sess_baseline, _ = sess.bootstrap(self.synchronization)
            sess_lint = sess.lint()
            sess_check = sess.check(sess_baseline)
        self.assertEqual(sess_lint["status"], "passed")
        self.assertEqual(sess_baseline, self.baseline)
        self.assertEqual(sess_check, check(self.report, self.baseline))
        self.assertEqual(sess_check["proof_status"], "unproved")
        self.assertEqual(sess_check["examined_profiles"], ["c++23-dev"])
        self.assertEqual(len(sess_check["unexamined_profiles"]), 5)

        receipt = annotation_session.validate_session_receipt(session_dir)
        self.assertEqual(receipt["status"], "complete")
        self.assertEqual(receipt["metadata_recoveries"], 1)
        self.assertEqual([op["operation"] for op in receipt["operations"]], ["bootstrap", "lint", "check"])
        # Guard captures: 1 recovery + 2 guards in bootstrap + 2 guards in lint + 2 guards in check = 7 total captures.
        self.assertEqual(len(receipt["captures"]), 7)

        # Mutate + restore a held source header mid-session must fail and leave receipt incomplete.
        tampered_session_dir = self.base / "session-tampered"
        with self.assertRaisesRegex(annotation_session.AnnotationSessionError, "mutate/restore"):
            with annotation_session.AnnotationSession(durable_dir, tampered_session_dir) as sess:
                sess.lint()
                header = self.root / "api.hh"
                original_bytes = header.read_bytes()
                header.write_bytes(original_bytes + b"\n// mutated\n")
                header.write_bytes(original_bytes)
                sess.check(sess_baseline)
        with self.assertRaises(annotation_session.AnnotationSessionError):
            annotation_session.validate_session_receipt(tampered_session_dir)


class CoveragePolicyInvariantTests(unittest.TestCase):
    """Pure policy & session encoding soundness unit tests (no Clang invocation required)."""

    def _minimal_report_and_lint(self, root):
        (root / "api.hh").write_text("int f();\n")
        definitions = {"dialects": ["c++23"], "modes": {"dev": ["-O0"], "release": ["-O2"]}}
        fn_id = "clang:" + "1" * 64
        report = {
            "schema_version": 1,
            "kind": "source-inventory",
            "source_root": str(root),
            "source_revision": "a" * 40,
            "source_dirty": False,
            "toolchain": {"lock_fingerprint": "b" * 64},
            "profile_definitions": definitions,
            "scope": {
                "include_prefixes": ["."],
                "exclude_prefixes": [],
                "excluded_path_components": sorted(EXCLUDED_PARTS),
                "whole_library_status": "unexamined; only supplied translation units and their includes are inventoried",
            },
            "profiles": [
                {
                    "id": "c++23-dev",
                    "status": "inventoried",
                    "reason": None,
                    "input_fingerprint": "c" * 64,
                    "translation_units": [{"file": "api.hh", "status": "parsed", "dependencies": []}],
                    "functions": [
                        {
                            "id": fn_id,
                            "qualified_name": "f",
                            "owner": {"file": "api.hh", "line": 1, "column": 5, "offset": 4},
                            "classification": "declaration-only",
                            "annotation_required": True,
                            "source_fingerprint": "d" * 64,
                            "dependency_fingerprint": "e" * 64,
                        }
                    ],
                },
                {
                    "id": "c++23-release",
                    "status": "unexamined",
                    "reason": "not selected",
                    "input_fingerprint": None,
                    "translation_units": [],
                    "functions": [],
                },
            ],
        }
        checked = {
            "schema_version": 1,
            "kind": "contract-lint",
            "status": "passed",
            "toolchain_fingerprint": "b" * 64,
            "profiles": [
                {"id": "c++23-dev", "status": "inventoried", "input_fingerprint": "c" * 64},
                {"id": "c++23-release", "status": "unexamined", "input_fingerprint": None},
            ],
            "contracts": [
                {
                    "target_id": fn_id,
                    "profile_id": "c++23-dev",
                    "status": "ready",
                    "source_fingerprint": "d" * 64,
                    "dependency_fingerprint": "e" * 64,
                    "proof_status": "unproved",
                }
            ],
            "types": [
                {
                    "type_id": "2" * 64,
                    "profile_id": "c++23-dev",
                    "proof_status": "unproved",
                }
            ],
        }
        return report, checked

    def test_snapshot_refuses_spoofed_proved_status_on_function_or_type_contract(self):
        with tempfile.TemporaryDirectory() as tmp:
            report, checked = self._minimal_report_and_lint(Path(tmp))
            snap = snapshot(report, checked)
            self.assertEqual(snap["declared_profiles"], ["c++23-dev", "c++23-release"])
            self.assertEqual(snap["examined_profiles"], ["c++23-dev"])
            self.assertEqual(snap["unexamined_profiles"], ["c++23-release"])

            bad_fn = copy.deepcopy(checked)
            bad_fn["contracts"][0]["proof_status"] = "proved"
            with self.assertRaisesRegex(CoverageError, "proved"):
                snapshot(report, bad_fn)

            bad_type = copy.deepcopy(checked)
            bad_type["types"][0]["proof_status"] = "proved"
            with self.assertRaisesRegex(CoverageError, "proved"):
                snapshot(report, bad_type)

    def test_snapshot_refuses_missing_or_invalid_classification_and_annotation_required_false(self):
        with tempfile.TemporaryDirectory() as tmp:
            report, checked = self._minimal_report_and_lint(Path(tmp))

            missing_cls = copy.deepcopy(report)
            del missing_cls["profiles"][0]["functions"][0]["classification"]
            with self.assertRaisesRegex(CoverageError, "explicit inventory classification"):
                snapshot(missing_cls, checked)

            invalid_cls = copy.deepcopy(report)
            invalid_cls["profiles"][0]["functions"][0]["classification"] = "implicit"
            with self.assertRaisesRegex(CoverageError, "explicit inventory classification"):
                snapshot(invalid_cls, checked)

            not_required = copy.deepcopy(report)
            not_required["profiles"][0]["functions"][0]["annotation_required"] = False
            with self.assertRaisesRegex(CoverageError, "require annotation"):
                snapshot(not_required, checked)

    def test_source_files_refuses_tampered_exclusion_policy(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            report, _ = self._minimal_report_and_lint(root)
            (root / "src").mkdir()
            (root / "src" / "core.cc").write_text("int core() { return 1; }\n")
            self.assertEqual(source_files(report), ["api.hh", "src/core.cc"])

            # Widening exclusions to silently drop a first-party directory is refused.
            widened = copy.deepcopy(report)
            widened["scope"]["excluded_path_components"].append("src")
            with self.assertRaisesRegex(CoverageError, "exclusion policy"):
                source_files(widened)

            # Removing an agreed excluded component (e.g., tests) is also refused.
            narrowed = copy.deepcopy(report)
            narrowed["scope"]["excluded_path_components"].remove("tests")
            with self.assertRaisesRegex(CoverageError, "exclusion policy"):
                source_files(narrowed)

    def test_snapshot_refuses_profile_definition_mismatch(self):
        with tempfile.TemporaryDirectory() as tmp:
            report, checked = self._minimal_report_and_lint(Path(tmp))
            report["profiles"].pop()  # Silently drop unexamined c++23-release
            checked["profiles"].pop()
            with self.assertRaisesRegex(CoverageError, "declared profile definitions"):
                snapshot(report, checked)

    def test_single_pass_context_digest_and_verified_retention_soundness(self):
        fields = annotation_session.native_roles._QUERY_RECEIPT_FIELDS
        raw = b"0 matches.\n"
        receipt = dict.fromkeys(fields, None)
        receipt.update(
            kind="native-query-transaction",
            schema_version=1,
            raw_output_sha256=hashlib.sha256(raw).hexdigest(),
            source="api.cc",
            arguments=["-std=c++23"],
            dependencies=[{"path": f"h{i}.hh", "sha256": f"{i:064x}"} for i in range(150)],
            driver_only_dependencies=[],
            preprocessing={"macro_expansions": [{"name": f"M{i}", "line": i} for i in range(260)]},
            vfs={"fallthrough": False, "files": [{"virtual_path": "/a", "parsed_path": "a", "sha256": "f" * 64}]},
        )
        receipt["fingerprint"] = stream_digest({k: v for k, v in receipt.items() if k != "fingerprint"})
        expected_context_digest = stream_digest(annotation_session._context(receipt))
        self.assertEqual(annotation_session._context_and_digest(receipt), expected_context_digest)

        with tempfile.TemporaryDirectory() as tmp:
            writer = annotation_session.AnnotationSession("unused", tmp)
            writer._retain({"raw_output": raw, "receipt": receipt}, verify_query=True)
            self.assertEqual(writer._last_retained[2], expected_context_digest)
            raw_bytes = gzip.decompress((Path(tmp) / "000001.raw.gz").read_bytes())
            receipt_bytes = gzip.decompress((Path(tmp) / "000001.receipt.json.gz").read_bytes())
            self.assertEqual(raw_bytes, raw)
            self.assertEqual(receipt_bytes, json.dumps(receipt, sort_keys=True, separators=(",", ":")).encode())

            # Mutating any context field without resealing must fail seal verification.
            receipt["dependencies"][0]["sha256"] = "f" * 64
            with self.assertRaisesRegex(annotation_session.AnnotationSessionError, "seal differs"):
                annotation_session._context_and_digest(receipt)


if __name__ == "__main__":
    unittest.main()
