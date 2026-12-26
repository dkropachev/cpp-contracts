"""HOST-only tests for unsupported scheduling & incomplete dependency propagation.

Verifies Issue #11 Acceptance Criterion 3 without dispatching external tools.
"""

import subprocess
import unittest
from unittest.mock import patch

from cpp_contracts.asynchronous import (
    classify_closure_propagation,
    inspect_entry,
    propagate_async_statuses,
)
from cpp_contracts.inventory.extract import digest
from cpp_contracts.ir.schema import IRError


def _fn_id(name):
    return "clang:" + digest({"dep_test": name})


def _fn(fn_id, *, extraction="extracted", closure="extracted", dependencies=()):
    return {
        "id": fn_id,
        "extraction_status": extraction,
        "closure_status": closure,
        "ir_fingerprint": digest({"ir": fn_id}),
        "obligations": ["safety"],
        "assumptions": [],
        "dependencies": list(dependencies),
    }


def _dep(target, *, kind="internal", status="unproved", axiom=False):
    return {"target": target, "kind": kind, "status": status, "used_as_axiom": axiom}


class AsyncDependencyPropagationTests(unittest.TestCase):
    def setUp(self):
        self.addCleanup(patch.stopall)
        patch.object(subprocess, "Popen", side_effect=AssertionError("host test dispatched a tool")).start()

    def test_incomplete_runtime_dependency_propagates_transitively_to_caller(self):
        caller = _fn_id("caller")
        middle = _fn_id("middle")
        unknown_runtime = _fn_id("unknown_runtime")
        profile = {
            "id": "c++23-debug",
            "status": "extracted",
            "functions": [
                _fn(caller, closure="incomplete", dependencies=[_dep(middle, status="incomplete")]),
                _fn(middle, closure="incomplete", dependencies=[_dep(unknown_runtime, kind="external", status="assumption-required")]),
            ],
        }
        result = classify_closure_propagation(profile, caller)
        self.assertEqual(result["effective_closure_status"], "incomplete")
        self.assertEqual(result["incomplete_dependencies"], sorted([middle, unknown_runtime]))
        self.assertEqual(result["unsupported_dependencies"], [])
        self.assertEqual(result["propagation_paths"]["incomplete"][unknown_runtime], [caller, middle, unknown_runtime])
        self.assertFalse(result["axioms_present"])

    def test_unsupported_coroutine_or_scheduler_propagates_over_incomplete(self):
        caller = _fn_id("caller")
        coro = _fn_id("suspend_with_owner")
        unknown = _fn_id("unknown_runtime")
        profile = {
            "id": "c++23-debug",
            "status": "extracted",
            "functions": [
                _fn(caller, closure="unsupported", dependencies=[
                    _dep(coro, status="unsupported"),
                    _dep(unknown, kind="external", status="assumption-required"),
                ]),
                _fn(coro, extraction="unsupported", closure="unsupported"),
            ],
        }
        result = classify_closure_propagation(
            profile,
            caller,
            coroutine_evidence=[{"function": coro, "status": "unsupported"}],
        )
        self.assertEqual(result["effective_closure_status"], "unsupported")
        self.assertEqual(result["unsupported_dependencies"], [coro])
        self.assertEqual(result["incomplete_dependencies"], [unknown])

    def test_cycles_terminate_and_propagate_incomplete_dependencies(self):
        a, b, missing = _fn_id("a"), _fn_id("b"), _fn_id("missing_sched")
        profile = {
            "id": "c++23-debug",
            "status": "extracted",
            "functions": [
                _fn(a, closure="incomplete", dependencies=[_dep(b, status="incomplete")]),
                _fn(b, closure="incomplete", dependencies=[_dep(a, status="incomplete"), _dep(missing, status="missing")]),
            ],
        }
        result = classify_closure_propagation(profile, a)
        self.assertEqual(result["effective_closure_status"], "incomplete")
        self.assertIn(missing, result["incomplete_dependencies"])
        self.assertEqual(result["propagation_paths"]["incomplete"][missing], [a, b, missing])

    def test_unpropagated_incomplete_or_unsupported_dependency_is_rejected(self):
        caller = _fn_id("caller")
        unknown_runtime = _fn_id("unknown_runtime")
        coro = _fn_id("coro_entry")

        # Claiming extracted when a dependency is missing
        bad_incomplete = {
            "id": "c++23-debug",
            "status": "extracted",
            "functions": [
                _fn(caller, closure="extracted", dependencies=[_dep(unknown_runtime, kind="external", status="assumption-required")]),
            ],
        }
        with self.assertRaisesRegex(IRError, "failed to propagate incomplete"):
            classify_closure_propagation(bad_incomplete, caller)

        # Claiming incomplete when an unsupported coroutine dependency exists
        bad_unsupported = {
            "id": "c++23-debug",
            "status": "extracted",
            "functions": [
                _fn(caller, closure="incomplete", dependencies=[_dep(coro, status="unproved")]),
                _fn(coro, extraction="extracted", closure="extracted"),
            ],
        }
        with self.assertRaisesRegex(IRError, "failed to propagate unsupported"):
            classify_closure_propagation(
                bad_unsupported,
                caller,
                coroutine_evidence=[{"function": coro, "status": "unsupported"}],
            )

    def test_axiom_dependency_anywhere_in_closure_is_rejected(self):
        caller = _fn_id("caller")
        helper = _fn_id("helper")
        profile = {
            "id": "c++23-debug",
            "status": "extracted",
            "functions": [
                _fn(caller, closure="extracted", dependencies=[_dep(helper)]),
                _fn(helper, closure="extracted", dependencies=[_dep(_fn_id("sched"), kind="external", status="unproved", axiom=True)]),
            ],
        }
        with self.assertRaisesRegex(IRError, "cannot be used as an axiom"):
            classify_closure_propagation(profile, caller)

    def test_inspect_entry_surfaces_dependency_propagation(self):
        caller = _fn_id("runtime_dependency")
        unknown = _fn_id("unknown_runtime")
        ir = {
            "source_revision": "1" * 40,
            "profiles": [{
                "id": "c++23-debug",
                "status": "extracted",
                "functions": [
                    _fn(caller, closure="incomplete", dependencies=[_dep(unknown, kind="external", status="assumption-required")]),
                ],
            }],
        }
        analysis = {
            "kind": "async-source-development",
            "schema_version": 1,
            "proof_status": "unproved",
            "ir": ir,
            "coroutine_evidence": [],
        }
        analysis["fingerprint"] = digest(analysis)
        with patch("cpp_contracts.asynchronous.validate", return_value=analysis):
            report = inspect_entry(analysis, "c++23-debug", caller)
        self.assertEqual(report["safety"]["status"], "incomplete")
        self.assertEqual(report["progress"]["status"], "incomplete")
        self.assertEqual(report["dependency_propagation"]["effective_closure_status"], "incomplete")
        self.assertEqual(report["dependency_propagation"]["incomplete_dependencies"], [unknown])

    def test_unsupported_scheduling_construct_propagates_across_profile(self):
        caller = _fn_id("sched_caller")
        relay = _fn_id("sched_relay")
        alien = _fn_id("alien_submit")
        profile = {
            "id": "c++23-debug",
            "status": "extracted",
            "functions": [
                _fn(caller, closure="unsupported", dependencies=[_dep(relay, status="unsupported-scheduling")]),
                {
                    **_fn(relay, closure="unsupported", dependencies=[_dep(alien, kind="external", status="unsupported-scheduling")]),
                    "unsupported_scheduling": ["alien::submit_to"],
                },
            ],
        }
        table = propagate_async_statuses(profile)
        self.assertEqual(table[caller]["effective_closure_status"], "unsupported")
        self.assertEqual(table[caller]["unsupported_scheduling"][relay]["constructs"], ["alien::submit_to"])
        self.assertEqual(table[caller]["propagation_paths"]["unsupported"][alien], [caller, relay, alien])


if __name__ == "__main__":
    unittest.main()
