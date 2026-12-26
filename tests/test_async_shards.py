"""HOST-only tests for shard ownership, cross-shard transfer, and negative gates.

Verifies Issue #11 Deliverable 3 and Acceptance Criterion 2 without dispatching
any external compiler or proof checker.
"""

import subprocess
import unittest
from unittest.mock import patch

from cpp_contracts.asynchronous import (
    ShardAccessViolation,
    ShardModel,
    audit_shard_violations,
    enforce_shard_transfer_soundness,
)
from cpp_contracts.inventory.extract import digest
from cpp_contracts.ir.schema import IRError


def _target(name):
    return "clang:" + digest({"shard_target": name})


class ShardOwnershipModelTests(unittest.TestCase):
    def setUp(self):
        self.addCleanup(patch.stopall)
        patch.object(subprocess, "Popen", side_effect=AssertionError("host test dispatched a tool")).start()

    def test_valid_cross_shard_transfer_access_and_cleanup(self):
        model = ShardModel()
        model.allocate_resource("buf", owner_shard=0)
        model.access_resource(0, "buf")
        model.enqueue_message("slot0", active_shard=0, owner_shard=0, destination_shard=1,
                              resource_id="buf", transfer=True)
        # While in transit, neither shard may access or release the resource.
        with self.assertRaises(ShardAccessViolation) as ctx:
            model.access_resource(0, "buf")
        self.assertEqual(ctx.exception.kind, "in-transit-access")
        with self.assertRaises(ShardAccessViolation) as ctx:
            model.release_resource(1, "buf")
        self.assertEqual(ctx.exception.kind, "in-transit-access")

        model.receive_message("slot0", active_shard=1)
        # Old owner can no longer access; new owner can access and release once.
        with self.assertRaises(ShardAccessViolation) as ctx:
            model.access_resource(0, "buf")
        self.assertEqual(ctx.exception.kind, "wrong-resource-shard")
        model.access_resource(1, "buf")
        released = model.release_resource(1, "buf")
        self.assertEqual(released.cleanups, 1)

        snap = model.snapshot()
        self.assertEqual(snap["proof_status"], "unproved")
        self.assertEqual(snap["resources"]["buf"]["state"], "released")
        self.assertEqual(snap["resources"]["buf"]["owner_shard"], 1)

    def test_cancellation_releases_resource_exactly_once(self):
        model = ShardModel()
        model.allocate_resource("res", owner_shard=0)
        model.enqueue_message("slot0", active_shard=0, owner_shard=0, destination_shard=0,
                              resource_id="res", transfer=True)
        model.cancel_slot("slot0", active_shard=0, owner_shard=0)
        self.assertEqual(model.resources["res"].state, "released")
        self.assertEqual(model.resources["res"].cleanups, 1)
        with self.assertRaises(ShardAccessViolation) as ctx:
            model.access_resource(0, "res")
        self.assertEqual(ctx.exception.kind, "use-after-release")
        with self.assertRaises(ShardAccessViolation) as ctx:
            model.release_resource(0, "res")
        self.assertEqual(ctx.exception.kind, "double-release")

    def test_shard_ownership_and_transfer_error_kinds_are_rejected(self):
        # 1. Wrong shard access (mirrors async_fixture::wrong_shard)
        m1 = ShardModel()
        with self.assertRaises(ShardAccessViolation) as ctx:
            m1.require_owner(active_shard=1, owner_shard=0)
        self.assertEqual(ctx.exception.kind, "wrong-shard-access")

        # 2. Missing ownership transfer on cross-shard send (mirrors missing_transfer)
        m2 = ShardModel()
        m2.allocate_resource("r", owner_shard=0)
        with self.assertRaises(ShardAccessViolation) as ctx:
            m2.enqueue_message("s", active_shard=0, owner_shard=0, destination_shard=1,
                               resource_id="r", transfer=False)
        self.assertEqual(ctx.exception.kind, "missing-ownership-transfer")

        # 3. Broken transfer: sender omits ownership update, receiver catches it (mirrors broken_transfer)
        m3 = ShardModel()
        m3.allocate_resource("r", owner_shard=0)
        m3.enqueue_message("s", active_shard=0, owner_shard=0, destination_shard=1,
                           resource_id="r", transfer=False, omit_ownership_update=True)
        with self.assertRaises(ShardAccessViolation) as ctx:
            m3.receive_message("s", active_shard=1)
        self.assertEqual(ctx.exception.kind, "broken-transfer")

        # 4. Wrong resource shard (mirrors wrong_resource_shard)
        m4 = ShardModel()
        m4.allocate_resource("r", owner_shard=0)
        with self.assertRaises(ShardAccessViolation) as ctx:
            m4.access_resource(active_shard=1, resource_id="r")
        self.assertEqual(ctx.exception.kind, "wrong-resource-shard")

        # 5. Duplicate queue on already-queued slot
        m5 = ShardModel()
        m5.enqueue_message("s", active_shard=0, owner_shard=0, destination_shard=1)
        with self.assertRaises(ShardAccessViolation) as ctx:
            m5.enqueue_message("s", active_shard=0, owner_shard=0, destination_shard=1)
        self.assertEqual(ctx.exception.kind, "duplicate-queue")

        # 6. Wrong destination receive
        with self.assertRaises(ShardAccessViolation) as ctx:
            m5.receive_message("s", active_shard=2)
        self.assertEqual(ctx.exception.kind, "wrong-destination-receive")


class ShardNegativeEnforcementTests(unittest.TestCase):
    def setUp(self):
        self.addCleanup(patch.stopall)
        patch.object(subprocess, "Popen", side_effect=AssertionError("host test dispatched a tool")).start()

    def test_shard_and_transfer_errors_cannot_receive_proved_or_conditional_result(self):
        wrong_shard_id = _target("wrong_shard")
        broken_transfer_id = _target("broken_transfer")
        missing_transfer_id = _target("missing_transfer")
        classifications = {
            wrong_shard_id: "wrong-shard-access",
            broken_transfer_id: "broken-transfer",
            missing_transfer_id: "missing-ownership-transfer",
        }

        # Unproved / violated-with-checked-counterevidence are accepted
        valid_report = {
            "profiles": [{
                "id": "c++23-debug",
                "functions": [
                    {
                        "target_id": wrong_shard_id,
                        "outcome": "violated",
                        "counterevidence": {"status": "checked"},
                        "dependencies": [],
                    },
                    {
                        "target_id": broken_transfer_id,
                        "outcome": "unproved",
                        "dependencies": [],
                    },
                    {
                        "target_id": missing_transfer_id,
                        "outcome": "incomplete",
                        "dependencies": [],
                    },
                ],
            }]
        }
        audit = enforce_shard_transfer_soundness(valid_report, shard_error_targets=classifications)
        self.assertTrue(audit["enforced"])
        self.assertEqual(audit["proof_status"], "unproved")
        self.assertEqual(len(audit["targets"]), 3)

        # Unconditional proved OR conditional MUST be rejected
        for bad_outcome in ("proved", "conditional"):
            with self.subTest(bad_outcome=bad_outcome):
                bad_report = {
                    "profiles": [{
                        "id": "c++23-debug",
                        "functions": [{"target_id": broken_transfer_id, "outcome": bad_outcome, "dependencies": []}],
                    }]
                }
                with self.assertRaisesRegex(IRError, "cannot receive outcome"):
                    enforce_shard_transfer_soundness(bad_report, shard_error_targets=classifications)

        # Violated without checked counterevidence MUST be rejected
        unchecked_violation = {
            "profiles": [{
                "id": "c++23-debug",
                "functions": [{
                    "target_id": wrong_shard_id,
                    "outcome": "violated",
                    "counterevidence": {"status": "unproved"},
                    "dependencies": [],
                }],
            }]
        }
        with self.assertRaisesRegex(IRError, "checked counterevidence"):
            enforce_shard_transfer_soundness(unchecked_violation, shard_error_targets=classifications)

        # Axiom dependency MUST be rejected
        axiom_report = {
            "profiles": [{
                "id": "c++23-debug",
                "functions": [{
                    "target_id": wrong_shard_id,
                    "outcome": "unproved",
                    "dependencies": [{"target": _target("require_owner"), "used_as_axiom": True}],
                }],
            }]
        }
        with self.assertRaisesRegex(IRError, "axiom dependency"):
            enforce_shard_transfer_soundness(axiom_report, shard_error_targets=classifications)

    def test_audit_shard_violations_downgrades_proved_and_records_diagnostics(self):
        model = ShardModel()
        model.allocate_resource("res", owner_shard=0)
        with self.assertRaises(ShardAccessViolation):
            model.enqueue_message("slot", active_shard=0, owner_shard=0, destination_shard=1,
                                  resource_id="res", transfer=False)
        audited = audit_shard_violations("proved", shard_model=model)
        self.assertTrue(audited["has_violations"])
        self.assertEqual(audited["effective_outcome"], "unproved")
        self.assertEqual(audited["downgraded_from"], "proved")
        self.assertEqual(audited["violation_kinds"], ["missing-ownership-transfer"])
        self.assertTrue(any(d["code"] == "shard-violation-refused-proved" for d in audited["diagnostics"]))

        checked = audit_shard_violations("proved", shard_model=model, counterevidence={"status": "checked"})
        self.assertEqual(checked["effective_outcome"], "violated")
        self.assertEqual(checked["downgraded_from"], "proved")


if __name__ == "__main__":
    unittest.main()
