"""HOST-only tests for compiled async fixture trace differential supplements.

Verifies Issue #11 Acceptance Criterion 5 without dispatching external tools.
"""

import copy
import subprocess
import unittest
from unittest.mock import patch

from cpp_contracts.asynchronous import (
    CompiledTraceObservation,
    enforce_supplement_cannot_certify,
    supplemental_trace_evidence,
    validate_trace_supplement,
)
from cpp_contracts.inventory.extract import digest
from cpp_contracts.ir.schema import IRError


def _target(name):
    return "clang:" + digest({"trace_target": name})


class AsyncCompiledTraceSupplementTests(unittest.TestCase):
    def setUp(self):
        self.addCleanup(patch.stopall)
        patch.object(subprocess, "Popen", side_effect=AssertionError("host test dispatched a tool")).start()

    def test_matching_and_mismatching_trace_observations_are_classified_soundly(self):
        complete_id = _target("complete")
        broken_id = _target("broken_transfer")
        obs_match = CompiledTraceObservation(
            profile_id="c++23-debug",
            function_id=complete_id,
            qualified_name="async_fixture::complete",
            arguments=(19,),
            compiled_outcome={"kind": "normal", "value": 19},
            reference_outcome={"kind": "normal", "value": 19},
            sanitizer_clean=True,
        )
        obs_diff = CompiledTraceObservation(
            profile_id="c++23-debug",
            function_id=broken_id,
            qualified_name="async_fixture::broken_transfer",
            arguments=(),
            compiled_outcome={"kind": "exception", "value": 49},
            reference_outcome={"kind": "exception", "value": 48},
            sanitizer_clean=True,
        )
        artifact = supplemental_trace_evidence(
            [obs_match, obs_diff],
            source_artifact="a" * 64,
            source_revision="2" * 40,
        )
        self.assertEqual(artifact["role"], "supplemental-trace")
        self.assertEqual(artifact["evidence_role"], "supplemental-differential-only")
        self.assertFalse(artifact["certifies_correspondence"])
        self.assertEqual(artifact["proof_status"], "unproved")
        self.assertEqual(artifact["observation_count"], 2)
        self.assertEqual(artifact["mismatch_count"], 1)
        self.assertFalse(artifact["all_matched"])
        # Discrepancy is NOT labeled as a confirmed bug
        self.assertEqual(artifact["discrepancies"][0]["classification"], "differential-discrepancy")

    def test_tampered_trace_supplement_cannot_claim_correspondence_or_proved(self):
        obs = CompiledTraceObservation(
            profile_id="c++23-debug",
            function_id=_target("transfer"),
            qualified_name="async_fixture::transfer",
            arguments=(1,),
            compiled_outcome={"kind": "normal", "value": 92},
            reference_outcome={"kind": "normal", "value": 92},
        )
        artifact = supplemental_trace_evidence([obs], source_artifact="b" * 64, source_revision="3" * 40)
        self.assertTrue(artifact["all_matched"])
        validate_trace_supplement(artifact)

        for field, bad_value in (
            ("role", "proof-verdict"),
            ("certifies_correspondence", True),
            ("proof_status", "proved"),
            ("evidence_role", "checked-correspondence"),
        ):
            with self.subTest(field=field):
                tampered = copy.deepcopy(artifact)
                tampered[field] = bad_value
                tampered["fingerprint"] = digest({k: v for k, v in tampered.items() if k != "fingerprint"})
                with self.assertRaisesRegex(IRError, "strictly supplemental and unproved"):
                    validate_trace_supplement(tampered)

        bad_fp = copy.deepcopy(artifact)
        bad_fp["fingerprint"] = "0" * 64
        with self.assertRaisesRegex(IRError, "fingerprint mismatch"):
            validate_trace_supplement(bad_fp)

    def test_compiled_trace_supplement_cannot_certify_unproved_mir_correspondence(self):
        target_id = _target("transfer")
        obs = CompiledTraceObservation(
            profile_id="c++23-debug",
            function_id=target_id,
            qualified_name="async_fixture::transfer",
            arguments=(1,),
            compiled_outcome={"kind": "normal", "value": 92},
            reference_outcome={"kind": "normal", "value": 92},
        )
        artifact = supplemental_trace_evidence([obs], source_artifact="c" * 64, source_revision="4" * 40)

        # Unproved report with unproved MIR check is honest and accepted
        honest_report = {
            "profiles": [{
                "id": "c++23-debug",
                "functions": [{
                    "target_id": target_id,
                    "outcome": "unproved",
                    "checks": {"ir_to_rattle_mir": {"status": "unproved"}},
                }],
            }]
        }
        audit = enforce_supplement_cannot_certify(artifact, honest_report)
        self.assertFalse(audit["certifies_correspondence"])
        self.assertEqual(audit["observed_targets"], 1)

        # Claiming proved without checked MIR correspondence MUST be rejected
        dishonest_report = {
            "profiles": [{
                "id": "c++23-debug",
                "functions": [{
                    "target_id": target_id,
                    "outcome": "proved",
                    "checks": {"ir_to_rattle_mir": {"status": "unproved"}},
                }],
            }]
        }
        with self.assertRaisesRegex(IRError, "cannot certify"):
            enforce_supplement_cannot_certify(artifact, dishonest_report)

        # Populating ir_to_rattle_mir from compiled trace supplement MUST be rejected
        forged_mir = {
            "profiles": [{
                "id": "c++23-debug",
                "functions": [{
                    "target_id": target_id,
                    "outcome": "proved",
                    "checks": {"ir_to_rattle_mir": {"status": "checked", "source": "compiled-trace-supplement"}},
                }],
            }]
        }
        with self.assertRaisesRegex(IRError, "cannot populate ir_to_rattle_mir"):
            enforce_supplement_cannot_certify(artifact, forged_mir)


if __name__ == "__main__":
    unittest.main()
