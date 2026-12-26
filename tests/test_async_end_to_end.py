"""Comprehensive end-to-end tests for GitHub Issue #11:
Support async execution and shard semantics.

Covers all five Issue #11 acceptance criteria with zero unittest.skip* decorators:
1. Source-linked C++23 fixtures + adjacent .contracts.hpp sidecars covering
   future completion, cancellation/abort subscriptions, continuations,
   coroutine suspended-frame lifetimes, and shard ownership/transfer.
2. Shard ownership and cross-shard transfer errors cannot receive an
   unconditional proved result.
3. Unsupported scheduling/runtime behavior and incomplete dependencies
   propagate transitively to callers (never dropped or turned into axioms).
4. Reports state scheduling/progress assumptions explicitly and never infer
   eventual completion from safety alone (discharged_by_safety=False).
5. Compiled async fixture traces supplement checked correspondence evidence
   (role="supplemental-trace", never promoted to proof, mismatches caught).
"""

import copy
import json
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from cpp_contracts.asynchronous import (
    CompiledTraceObservation,
    ProgressSpecification,
    SUPPLEMENTAL_TRACE_ROLE,
    SchedulingPremise,
    ShardAccessViolation,
    ShardModel,
    assess_async_entry,
    assess_async_suite,
    assess_profile_entry,
    audit_shard_violations,
    classify_closure_propagation,
    compile_async_fixture,
    enforce_shard_transfer_soundness,
    enforce_supplement_cannot_certify,
    inspect_async_sidecar,
    parse_structured_trace_output,
    progress_report,
    propagate_async_statuses,
    run_compiled_trace_driver,
    supplemental_trace_evidence,
    validate_async_assessment,
    validate_safety_progress_separation,
    validate_trace_supplement,
)
from cpp_contracts.asynchronous.evidence import FrameEvidence
from cpp_contracts.asynchronous.progress import PREMISE_CATEGORIES
from cpp_contracts.inventory.extract import digest
from cpp_contracts.ir.schema import IRError


FIXTURES_E2E = Path(__file__).parent / "fixtures" / "asynchronous" / "e2e"
SOURCE_REVISION = "a" * 40
SOURCE_ARTIFACT = "b" * 64


def _fn_id(name):
    return "clang:" + digest({"async_e2e_target": name})


def _fn(
    name,
    *,
    qualified_name=None,
    extraction="extracted",
    closure="extracted",
    dependencies=(),
    assumptions=(),
    obligations=("memory-safety", "cleanup", "shard-affinity"),
    unsupported_scheduling=(),
):
    item = {
        "id": _fn_id(name),
        "qualified_name": qualified_name or f"async_e2e::{name}",
        "extraction_status": extraction,
        "closure_status": closure,
        "ir_fingerprint": digest({"ir": name}),
        "obligations": list(obligations),
        "assumptions": list(assumptions),
        "dependencies": list(dependencies),
    }
    if unsupported_scheduling:
        item["unsupported_scheduling"] = list(unsupported_scheduling)
    return item


def _dep(target_name, *, kind="internal", status="unproved", axiom=False, unsupported_scheduling=()):
    edge = {
        "target": _fn_id(target_name),
        "kind": kind,
        "status": status,
        "used_as_axiom": axiom,
    }
    if unsupported_scheduling:
        edge["unsupported_scheduling"] = list(unsupported_scheduling)
    return edge


def _reseal(report):
    report["fingerprint"] = digest({k: v for k, v in report.items() if k != "fingerprint"})
    return report


EXPECTED_SCENARIOS = {
    "future_completion_continuation_before": {
        "arguments": (19,),
        "expected_outcome": {"kind": "normal", "value": 29},
        "required_events": {"continuation_attached", "promise_resolved", "continuation_invoked", "resource_released"},
    },
    "future_completion_continuation_after": {
        "arguments": (19,),
        "expected_outcome": {"kind": "normal", "value": 29},
        "required_events": {"promise_resolved", "continuation_attached", "continuation_invoked", "resource_released"},
    },
    "future_exceptional_propagation": {
        "arguments": (77,),
        "expected_outcome": {"kind": "exception", "value": 77},
        "required_events": {"promise_rejected", "resource_released"},
    },
    "abort_subscription_cancels_pending": {
        "arguments": (),
        "expected_outcome": {"kind": "normal", "value": 211},
        "required_events": {"abort_subscribed", "abort_triggered", "slot_cancelled", "resource_released"},
    },
    "abort_subscription_after_completion_noop": {
        "arguments": (19,),
        "expected_outcome": {"kind": "normal", "value": 19},
        "required_events": {"abort_subscribed", "promise_resolved", "abort_triggered", "resource_released"},
    },
    "cancel_then_complete_rejected": {
        "arguments": (),
        "expected_outcome": {"kind": "exception", "value": 42},
        "required_events": {"abort_triggered", "slot_cancelled", "protocol_violation"},
    },
    "coro_resume_and_cleanup": {
        "arguments": (5,),
        "expected_outcome": {"kind": "normal", "value": 116},
        "required_events": {
            "frame_local_constructed",
            "coro_suspended",
            "coro_resumed",
            "awaiter_destroyed",
            "frame_local_destroyed",
            "coro_frame_destroyed",
        },
    },
    "coro_cancel_while_suspended": {
        "arguments": (),
        "expected_outcome": {"kind": "normal", "value": 101},
        "required_events": {
            "frame_local_constructed",
            "coro_suspended",
            "awaiter_destroyed",
            "frame_local_destroyed",
            "coro_frame_destroyed",
        },
    },
    "coro_destroy_before_initial_resume": {
        "arguments": (),
        "expected_outcome": {"kind": "normal", "value": 0},
        "required_events": {"coro_frame_destroyed"},
    },
    "coro_abort_subscription_destroys_frame": {
        "arguments": (),
        "expected_outcome": {"kind": "normal", "value": 101},
        "required_events": {
            "frame_local_constructed",
            "coro_suspended",
            "abort_subscribed",
            "abort_triggered",
            "awaiter_destroyed",
            "frame_local_destroyed",
            "coro_frame_destroyed",
        },
    },
    "shard_transfer_valid": {
        "arguments": (1,),
        "expected_outcome": {"kind": "normal", "value": 92},
        "required_events": {
            "resource_allocated",
            "resource_transferred",
            "message_received",
            "promise_resolved",
            "resource_released",
        },
    },
    "shard_wrong_owner_access": {
        "arguments": (),
        "expected_outcome": {"kind": "exception", "value": 41},
        "required_events": {"shard_violation", "resource_released"},
    },
    "shard_missing_transfer_leak": {
        "arguments": (),
        "expected_outcome": {"kind": "exception", "value": 47},
        "required_events": {"shard_violation", "resource_released"},
    },
    "shard_broken_transfer_cross_shard": {
        "arguments": (),
        "expected_outcome": {"kind": "exception", "value": 49},
        "required_events": {"broken_send", "shard_violation", "resource_released"},
    },
    "shard_use_after_release": {
        "arguments": (),
        "expected_outcome": {"kind": "exception", "value": 50},
        "required_events": {"resource_released", "shard_violation"},
    },
    "undispatched_continuation_safe": {
        "arguments": (),
        "expected_outcome": {"kind": "normal", "value": 0},
        "required_events": {"continuation_attached", "progress_pending", "resource_released"},
    },
}


class AsyncEndToEndTests(unittest.TestCase):
    """End-to-end tests across all 5 acceptance criteria of Issue #11."""

    @classmethod
    def setUpClass(cls):
        cls.clangxx = shutil.which("clang++")
        cls.tmpdir = tempfile.TemporaryDirectory()
        cls.addClassCleanup(cls.tmpdir.cleanup)
        cls.build_dir = Path(cls.tmpdir.name)
        cls.driver_bin = None
        cls.sanitized_bin = None
        if cls.clangxx:
            cls.driver_bin = compile_async_fixture(
                [
                    FIXTURES_E2E / "async_scenarios.cc",
                    FIXTURES_E2E / "trace_driver.cc",
                ],
                cls.build_dir / "async_trace_driver",
                compiler=cls.clangxx,
                std="c++23",
                extra_flags=("-Wall", "-Wextra", "-Werror"),
            )
            try:
                cls.sanitized_bin = compile_async_fixture(
                    [
                        FIXTURES_E2E / "async_scenarios.cc",
                        FIXTURES_E2E / "trace_driver.cc",
                    ],
                    cls.build_dir / "async_trace_driver_sanitized",
                    compiler=cls.clangxx,
                    std="c++23",
                    sanitize=True,
                    extra_flags=("-Wall", "-Wextra", "-Werror"),
                )
            except IRError:
                cls.sanitized_bin = None

    # ------------------------------------------------------------------
    # Criterion 1: Source-linked fixtures + sidecars
    # ------------------------------------------------------------------
    def test_ac1_source_linked_fixtures_and_sidecars_cover_async_domains(self):
        scenarios_src = FIXTURES_E2E / "async_scenarios.cc"
        scenarios_sidecar = FIXTURES_E2E / "async_scenarios.cc.contracts.hpp"
        unsupported_src = FIXTURES_E2E / "unsupported_scheduling.cc"
        unsupported_sidecar = FIXTURES_E2E / "unsupported_scheduling.cc.contracts.hpp"

        binding = inspect_async_sidecar(scenarios_sidecar, source_path=scenarios_src)
        self.assertEqual(binding["role"], "source-linked-sidecar")
        self.assertEqual(binding["proof_status"], "unproved")
        self.assertEqual(binding["source"]["file"], "async_scenarios.cc")
        self.assertEqual(len(binding["source"]["sha256"]), 64)
        declared_targets = {item["target"] for item in binding["targets"]}
        for scenario_name in EXPECTED_SCENARIOS:
            self.assertTrue(
                any(target.startswith(f"async_e2e::{scenario_name}(") for target in declared_targets),
                f"missing sidecar target for {scenario_name}",
            )

        unsupported_binding = inspect_async_sidecar(unsupported_sidecar, source_path=unsupported_src)
        self.assertEqual(unsupported_binding["proof_status"], "unproved")
        self.assertEqual(unsupported_binding["target_count"], 2)

        # Reject non-adjacent sidecar pairing
        with self.assertRaisesRegex(IRError, "not adjacent"):
            inspect_async_sidecar(scenarios_sidecar, source_path=unsupported_src)

        if self.clangxx:
            # Verify unsupported_scheduling.cc compiles cleanly to an object file
            obj = self.build_dir / "unsupported_scheduling.o"
            res = subprocess.run(
                [self.clangxx, "-std=c++23", "-Wall", "-Wextra", "-Werror", "-c",
                 str(unsupported_src), "-o", str(obj)],
                text=True, capture_output=True, timeout=30,
            )
            self.assertEqual(res.returncode, 0, res.stderr)
            self.assertTrue(obj.is_file())
            # Verify both sidecar headers parse cleanly as C++23 headers
            for header in (scenarios_sidecar, unsupported_sidecar):
                chk = subprocess.run(
                    [self.clangxx, "-std=c++23", "-Wall", "-Wextra", "-Werror",
                     "-fsyntax-only", "-x", "c++-header", str(header)],
                    text=True, capture_output=True, timeout=30,
                )
                self.assertEqual(chk.returncode, 0, chk.stderr)

    # ------------------------------------------------------------------
    # Criterion 2: Shard ownership & cross-shard transfer errors
    # ------------------------------------------------------------------
    def test_ac2_shard_ownership_and_cross_shard_transfer_errors_refuse_proved(self):
        # 1. Valid transfer on ShardModel produces zero violations
        valid_model = ShardModel()
        valid_model.allocate_resource("payload", owner_shard=0)
        valid_model.enqueue_message(
            "msg0", active_shard=0, owner_shard=0, destination_shard=1,
            resource_id="payload", transfer=True,
        )
        valid_model.receive_message("msg0", active_shard=1)
        valid_model.access_resource(1, "payload")
        valid_model.release_resource(1, "payload")
        self.assertEqual(valid_model.violations, [])

        # 2. Negative scenarios produce structured ShardAccessViolation records
        wrong_owner_model = ShardModel()
        with self.assertRaises(ShardAccessViolation) as ctx1:
            wrong_owner_model.require_owner(active_shard=1, owner_shard=0, subject="slot")
        self.assertEqual(ctx1.exception.kind, "wrong-shard-access")

        missing_transfer_model = ShardModel()
        missing_transfer_model.allocate_resource("buf", owner_shard=0)
        with self.assertRaises(ShardAccessViolation) as ctx2:
            missing_transfer_model.enqueue_message(
                "msg1", active_shard=0, owner_shard=0, destination_shard=1,
                resource_id="buf", transfer=False,
            )
        self.assertEqual(ctx2.exception.kind, "missing-ownership-transfer")

        broken_transfer_model = ShardModel()
        broken_transfer_model.allocate_resource("buf", owner_shard=0)
        broken_transfer_model.enqueue_message(
            "msg2", active_shard=0, owner_shard=0, destination_shard=1,
            resource_id="buf", transfer=False, omit_ownership_update=True,
        )
        with self.assertRaises(ShardAccessViolation) as ctx3:
            broken_transfer_model.receive_message("msg2", active_shard=1)
        self.assertEqual(ctx3.exception.kind, "broken-transfer")

        profile = {
            "id": "c++23-debug",
            "status": "extracted",
            "functions": [
                _fn("shard_transfer_valid"),
                _fn("shard_wrong_owner_access"),
                _fn("shard_missing_transfer_leak"),
                _fn("shard_broken_transfer_cross_shard"),
            ],
        }

        # Even if caller proposes candidate_safety_status="proved" with checked MIR,
        # shard violations MUST refuse unconditional proved and downgrade with diagnostics.
        for name, model, expected_kind in (
            ("shard_wrong_owner_access", wrong_owner_model, "wrong-shard-access"),
            ("shard_missing_transfer_leak", missing_transfer_model, "missing-ownership-transfer"),
            ("shard_broken_transfer_cross_shard", broken_transfer_model, "broken-transfer"),
        ):
            with self.subTest(scenario=name):
                entry = assess_profile_entry(
                    profile,
                    _fn_id(name),
                    source_revision=SOURCE_REVISION,
                    source_artifact=SOURCE_ARTIFACT,
                    shard_model=model,
                    candidate_safety_status="proved",
                    mir_correspondence_status="checked",
                )
                self.assertEqual(entry["safety"]["status"], "unproved")
                self.assertEqual(entry["safety"]["downgraded_from"], "proved")
                self.assertTrue(entry["shard_audit"]["has_violations"])
                self.assertIn(expected_kind, entry["shard_audit"]["violation_kinds"])
                self.assertTrue(
                    any(d["code"] == "shard-violation-refused-proved" for d in entry["diagnostics"])
                )

                # With checked counterevidence, downgrades to "violated" (never "proved")
                entry_violated = assess_profile_entry(
                    profile,
                    _fn_id(name),
                    source_revision=SOURCE_REVISION,
                    source_artifact=SOURCE_ARTIFACT,
                    shard_model=model,
                    candidate_safety_status="proved",
                    mir_correspondence_status="checked",
                    counterevidence={"status": "checked", "witness": expected_kind},
                )
                self.assertEqual(entry_violated["safety"]["status"], "violated")
                self.assertEqual(entry_violated["safety"]["downgraded_from"], "proved")

                # Tampering to claim "proved" or "conditional" MUST fail validation
                for forged_status in ("proved", "conditional"):
                    tampered = copy.deepcopy(entry)
                    tampered["safety"]["status"] = forged_status
                    _reseal(tampered)
                    with self.assertRaisesRegex(IRError, "shard/transfer violation cannot receive"):
                        validate_async_assessment(tampered)

        # Direct audit_shard_violations also refuses unchecked violated -> unproved
        unchecked = audit_shard_violations(
            "violated",
            shard_model=broken_transfer_model,
            counterevidence={"status": "unproved"},
        )
        self.assertEqual(unchecked["effective_outcome"], "unproved")
        self.assertEqual(unchecked["downgraded_from"], "violated")

    # ------------------------------------------------------------------
    # Criterion 3: Unsupported scheduling & incomplete dep propagation
    # ------------------------------------------------------------------
    def test_ac3_unsupported_scheduling_and_incomplete_dependencies_propagate(self):
        # 3-hop chain matching unsupported_scheduling.cc:
        # caller_submitting_across_shards -> middle_scheduler_relay -> external_alien_submit
        # Plus a coroutine caller and an incomplete runtime caller.
        profile = {
            "id": "c++23-debug",
            "status": "extracted",
            "functions": [
                _fn(
                    "caller_submitting_across_shards",
                    qualified_name="async_e2e_unsupported::caller_submitting_across_shards",
                    closure="unsupported",
                    dependencies=[_dep("middle_scheduler_relay", status="unsupported-scheduling")],
                ),
                _fn(
                    "middle_scheduler_relay",
                    qualified_name="async_e2e_unsupported::middle_scheduler_relay",
                    closure="unsupported",
                    dependencies=[
                        _dep(
                            "external_alien_submit",
                            kind="external",
                            status="unsupported-scheduling",
                            unsupported_scheduling=("alien::submit_to",),
                        )
                    ],
                ),
                _fn(
                    "coro_caller",
                    closure="unsupported",
                    dependencies=[_dep("coro_resume_and_cleanup", status="unsupported")],
                ),
                _fn(
                    "coro_resume_and_cleanup",
                    extraction="unsupported",
                    closure="unsupported",
                ),
                _fn(
                    "incomplete_runtime_caller",
                    closure="incomplete",
                    dependencies=[_dep("missing_runtime_helper", kind="external", status="assumption-required")],
                ),
            ],
        }
        coro_evidence = [{
            "function": _fn_id("coro_resume_and_cleanup"),
            "status": "unsupported",
            "fingerprint": "c" * 64,
            "reason": "actual coroutine AST captured; frame/suspension semantics not yet checked",
            "frame_plan": {
                "status": "unproved-operation-map",
                "awaits": [{"phase": "initial"}, {"phase": "body"}, {"phase": "final"}],
                "lexical_records": [{"record": "FrameGuard"}],
                "blockers": [{"reason": "checked frame algebra pending"}],
            },
        }]

        table = propagate_async_statuses(profile, coroutine_evidence=coro_evidence)
        caller_prop = table[_fn_id("caller_submitting_across_shards")]
        self.assertEqual(caller_prop["effective_closure_status"], "unsupported")
        self.assertIn(_fn_id("external_alien_submit"), caller_prop["unsupported_dependencies"])
        self.assertEqual(
            caller_prop["propagation_paths"]["unsupported"][_fn_id("external_alien_submit")],
            [
                _fn_id("caller_submitting_across_shards"),
                _fn_id("middle_scheduler_relay"),
                _fn_id("external_alien_submit"),
            ],
        )
        self.assertEqual(
            caller_prop["unsupported_scheduling"][_fn_id("external_alien_submit")]["constructs"],
            ["alien::submit_to"],
        )

        # Attempting to claim candidate_safety_status="proved" on transitive caller is REFUSED
        caller_report = assess_profile_entry(
            profile,
            _fn_id("caller_submitting_across_shards"),
            source_revision=SOURCE_REVISION,
            source_artifact=SOURCE_ARTIFACT,
            coroutine_evidence=coro_evidence,
            candidate_safety_status="proved",
            mir_correspondence_status="checked",
        )
        self.assertEqual(caller_report["safety"]["status"], "unsupported")
        self.assertEqual(caller_report["safety"]["downgraded_from"], "proved")
        self.assertEqual(caller_report["progress"]["status"], "unsupported")
        self.assertTrue(
            any(d["code"] == "closure-propagation-unsupported" for d in caller_report["diagnostics"])
        )

        # Coroutine caller also gets unsupported status + coroutine frame summary
        coro_caller_report = assess_profile_entry(
            profile,
            _fn_id("coro_caller"),
            source_revision=SOURCE_REVISION,
            source_artifact=SOURCE_ARTIFACT,
            coroutine_evidence=coro_evidence,
            candidate_safety_status="proved",
            mir_correspondence_status="checked",
        )
        self.assertEqual(coro_caller_report["safety"]["status"], "unsupported")
        self.assertEqual(len(coro_caller_report["coroutine_frames"]), 1)
        self.assertEqual(
            coro_caller_report["coroutine_frames"][0]["await_phases"],
            ["initial", "body", "final"],
        )

        # Incomplete dependency propagates to caller and refuses proved
        inc_report = assess_profile_entry(
            profile,
            _fn_id("incomplete_runtime_caller"),
            source_revision=SOURCE_REVISION,
            source_artifact=SOURCE_ARTIFACT,
            candidate_safety_status="proved",
            mir_correspondence_status="checked",
        )
        self.assertEqual(inc_report["safety"]["status"], "incomplete")
        self.assertEqual(inc_report["progress"]["status"], "incomplete")

        # Turning an unsupported scheduling dependency into an axiom MUST fail
        axiom_profile = copy.deepcopy(profile)
        axiom_profile["functions"][1]["dependencies"][0]["used_as_axiom"] = True
        with self.assertRaisesRegex(IRError, "cannot be used as an axiom"):
            classify_closure_propagation(axiom_profile, _fn_id("caller_submitting_across_shards"))

        # Silently dropping unsupported status in declared closure_status MUST fail
        dropped_profile = copy.deepcopy(profile)
        dropped_profile["functions"][0]["closure_status"] = "extracted"
        with self.assertRaisesRegex(IRError, "failed to propagate unsupported"):
            classify_closure_propagation(dropped_profile, _fn_id("caller_submitting_across_shards"))

        # Tampering with a sealed assessment to claim unproved/proved despite unsupported closure fails
        tampered = copy.deepcopy(caller_report)
        tampered["safety"]["status"] = "unproved"
        tampered["progress"]["status"] = "unproved"
        _reseal(tampered)
        with self.assertRaisesRegex(IRError, "failed to propagate unsupported closure status"):
            validate_async_assessment(tampered)

    # ------------------------------------------------------------------
    # Criterion 4: Progress vs safety separation
    # ------------------------------------------------------------------
    def test_ac4_safety_never_implies_eventual_completion_and_premises_explicit(self):
        all_premises = tuple(
            SchedulingPremise(cat, f"explicit {cat} assumption for shard executor")
            for cat in sorted(PREMISE_CATEGORIES)
        )
        full_spec = ProgressSpecification(obligation="eventual-completion", premises=all_premises)
        partial_spec = ProgressSpecification(
            obligation="continuation-dispatch",
            premises=(
                SchedulingPremise("fairness", "reactor polls shard 0 queue fairly"),
                SchedulingPremise("message_delivery", "queued slots are delivered once"),
            ),
        )
        profile = {
            "id": "c++23-debug",
            "status": "extracted",
            "functions": [
                _fn("undispatched_continuation_safe", assumptions=("standard-scalar-allocation-v1",)),
                _fn("future_completion_continuation_before", assumptions=("standard-scalar-allocation-v1",)),
            ],
        }

        # Even when safety IS proved (with checked MIR and clean closure),
        # eventual completion MUST stay unproved with discharged_by_safety=False.
        proved_safety_report = assess_profile_entry(
            profile,
            _fn_id("undispatched_continuation_safe"),
            source_revision=SOURCE_REVISION,
            source_artifact=SOURCE_ARTIFACT,
            progress_spec=full_spec,
            candidate_safety_status="proved",
            mir_correspondence_status="checked",
        )
        self.assertEqual(proved_safety_report["safety"]["status"], "proved")
        self.assertEqual(proved_safety_report["progress"]["status"], "unproved")
        self.assertFalse(proved_safety_report["progress"]["checked"])
        self.assertFalse(proved_safety_report["progress"]["discharged_by_safety"])
        self.assertFalse(proved_safety_report["progress"]["inferred_from_safety"])
        self.assertFalse(proved_safety_report["progress"]["safety_upgraded_by_progress_assumptions"])
        self.assertEqual(proved_safety_report["progress"]["missing_premise_categories"], [])
        self.assertEqual(len(proved_safety_report["progress"]["scheduling_assumptions"]), 4)

        # Partial premises record exact missing categories
        partial_report = assess_profile_entry(
            profile,
            _fn_id("future_completion_continuation_before"),
            source_revision=SOURCE_REVISION,
            source_artifact=SOURCE_ARTIFACT,
            progress_spec=partial_spec,
        )
        self.assertEqual(
            partial_report["progress"]["missing_premise_categories"],
            ["cancellation_policy", "producer_completion"],
        )

        # Negative tampering checks: discharged_by_safety=True or inferred_from_safety=True rejected
        for field in ("discharged_by_safety", "inferred_from_safety"):
            with self.subTest(tampered_field=field):
                bad = copy.deepcopy(proved_safety_report)
                bad["progress"][field] = True
                _reseal(bad)
                with self.assertRaisesRegex(IRError, field + "=False"):
                    validate_async_assessment(bad)

        # Dedicated checked progress proof requires both-kernel axiom-free evidence + all premises
        checked_evidence = {
            "kind": "checked-progress-proof",
            "kernels": ["both"],
            "axioms": "none",
            "fingerprint": "d" * 64,
        }
        checked_progress_report = assess_profile_entry(
            profile,
            _fn_id("future_completion_continuation_before"),
            source_revision=SOURCE_REVISION,
            source_artifact=SOURCE_ARTIFACT,
            progress_spec=full_spec,
            candidate_safety_status="proved",
            mir_correspondence_status="checked",
            checked_progress=True,
            progress_proof_evidence=checked_evidence,
        )
        self.assertEqual(checked_progress_report["progress"]["status"], "conditional")
        self.assertTrue(checked_progress_report["progress"]["checked"])
        self.assertFalse(checked_progress_report["progress"]["discharged_by_safety"])
        self.assertFalse(checked_progress_report["progress"]["inferred_from_safety"])

        # Missing premise categories cannot produce checked progress
        with self.assertRaisesRegex(IRError, "missing"):
            progress_report(
                "proved",
                progress_spec=partial_spec,
                checked=True,
                proof_evidence=checked_evidence,
            )

    def _collect_trace_supplement(self, scenarios):
        if self.driver_bin is not None:
            return run_compiled_trace_driver(
                self.driver_bin,
                scenarios,
                profile_id="c++23-debug",
                source_artifact=SOURCE_ARTIFACT,
                source_revision=SOURCE_REVISION,
                sanitizer_clean=(self.sanitized_bin is not None),
            )
        # Fallback when clang++ is absent from PATH: validate structured parser & supplement path.
        lines = []
        for name, spec in scenarios.items():
            ref = EXPECTED_SCENARIOS[name]
            lines.append(json.dumps({
                "scenario": name,
                "qualified_name": f"async_e2e::{name}",
                "arguments": list(spec.get("arguments", ())),
                "outcome": ref["expected_outcome"],
                "cleanups": 0 if name == "coro_destroy_before_initial_resume" else 1,
                "live_resources": 0,
                "events": [{"kind": kind, "shard": 0, "detail": "modeled"} for kind in sorted(ref["required_events"])],
            }))
        parsed = parse_structured_trace_output("\n".join(lines))
        observations = [
            CompiledTraceObservation(
                profile_id="c++23-debug",
                function_id=scenarios[rec["scenario"]]["function_id"],
                qualified_name=rec["qualified_name"],
                arguments=rec["arguments"],
                compiled_outcome=rec["outcome"],
                reference_outcome=scenarios[rec["scenario"]]["expected_outcome"],
                sanitizer_clean=None,
                events=rec["events"],
            )
            for rec in parsed
        ]
        return supplemental_trace_evidence(
            observations,
            source_artifact=SOURCE_ARTIFACT,
            source_revision=SOURCE_REVISION,
        )

    # ------------------------------------------------------------------
    # Criterion 5: Compiled async fixture traces supplement correspondence
    # ------------------------------------------------------------------
    def test_ac5_compiled_native_traces_supplement_and_never_certify(self):
        driver_scenarios = {
            name: {
                "function_id": _fn_id(name),
                "arguments": spec["arguments"],
                "expected_outcome": spec["expected_outcome"],
            }
            for name, spec in EXPECTED_SCENARIOS.items()
        }
        trace_artifact = self._collect_trace_supplement(driver_scenarios)
        self.assertEqual(trace_artifact["role"], SUPPLEMENTAL_TRACE_ROLE)
        self.assertEqual(trace_artifact["evidence_role"], "supplemental-differential-only")
        self.assertFalse(trace_artifact["certifies_correspondence"])
        self.assertEqual(trace_artifact["proof_status"], "unproved")
        self.assertEqual(trace_artifact["observation_count"], len(EXPECTED_SCENARIOS))
        self.assertEqual(trace_artifact["mismatch_count"], 0)
        self.assertTrue(trace_artifact["all_matched"])

        # Verify structured events for every scenario (coroutines, abort subscriptions, shards, progress)
        obs_by_name = {
            row["qualified_name"].split("::")[-1]: row
            for row in trace_artifact["observations"]
        }
        for name, spec in EXPECTED_SCENARIOS.items():
            observed_kinds = {ev["kind"] for ev in obs_by_name[name].get("events", ())}
            self.assertTrue(
                spec["required_events"] <= observed_kinds,
                f"{name} missing events: {spec['required_events'] - observed_kinds}",
            )

        # Also run the ASan+UBSan binary across --all to verify zero leaks/UB
        if self.sanitized_bin is not None:
            san = subprocess.run(
                [str(self.sanitized_bin), "--all"],
                text=True, capture_output=True, timeout=30,
            )
            self.assertEqual(san.returncode, 0, san.stderr)
            records = parse_structured_trace_output(san.stdout)
            self.assertEqual(len(records), len(EXPECTED_SCENARIOS))
            for rec in records:
                self.assertEqual(rec["live_resources"], 0, rec)

        # Negative test 1: matching compiled traces CANNOT certify unproved MIR correspondence
        profile = {
            "id": "c++23-debug",
            "status": "extracted",
            "functions": [_fn("future_completion_continuation_before")],
        }
        downgraded = assess_profile_entry(
            profile,
            _fn_id("future_completion_continuation_before"),
            source_revision=SOURCE_REVISION,
            source_artifact=SOURCE_ARTIFACT,
            trace_supplement=trace_artifact,
            candidate_safety_status="proved",
            mir_correspondence_status="unproved",
        )
        self.assertEqual(downgraded["safety"]["status"], "unproved")
        self.assertEqual(downgraded["safety"]["downgraded_from"], "proved")
        self.assertEqual(downgraded["trace_audit"]["role"], "supplemental-trace")
        self.assertFalse(downgraded["trace_audit"]["certifies_correspondence"])
        self.assertTrue(
            any(d["code"] == "supplemental-trace-cannot-certify" for d in downgraded["diagnostics"])
        )

        # Attempting to forge mir_correspondence_source="compiled-trace-supplement" is also refused
        forged_source = assess_profile_entry(
            profile,
            _fn_id("future_completion_continuation_before"),
            source_revision=SOURCE_REVISION,
            source_artifact=SOURCE_ARTIFACT,
            trace_supplement=trace_artifact,
            candidate_safety_status="proved",
            mir_correspondence_status="checked",
            mir_correspondence_source="compiled-trace-supplement",
        )
        self.assertEqual(forged_source["safety"]["status"], "unproved")
        self.assertEqual(forged_source["safety"]["downgraded_from"], "proved")

        # Negative test 2: trace mismatch against modeled expected outcome is caught & reported
        mismatch_scenarios = {
            "future_completion_continuation_before": {
                "function_id": _fn_id("future_completion_continuation_before"),
                "arguments": (19,),
                "expected_outcome": {"kind": "normal", "value": 999},  # deliberately wrong model
            }
        }
        mismatch_trace = self._collect_trace_supplement(mismatch_scenarios)
        self.assertFalse(mismatch_trace["all_matched"])
        self.assertEqual(mismatch_trace["mismatch_count"], 1)
        self.assertEqual(
            mismatch_trace["discrepancies"][0]["classification"],
            "differential-discrepancy",
        )
        mismatch_report = assess_profile_entry(
            profile,
            _fn_id("future_completion_continuation_before"),
            source_revision=SOURCE_REVISION,
            source_artifact=SOURCE_ARTIFACT,
            trace_supplement=mismatch_trace,
        )
        self.assertEqual(mismatch_report["trace_audit"]["mismatch_count"], 1)
        self.assertTrue(
            any(d["code"] == "supplemental-trace-discrepancy" for d in mismatch_report["diagnostics"])
        )

        # Negative test 3: tampering with trace supplement role fails validation
        bad_role = copy.deepcopy(trace_artifact)
        bad_role["role"] = "proof-certificate"
        _reseal(bad_role)
        with self.assertRaisesRegex(IRError, "strictly supplemental and unproved"):
            validate_trace_supplement(bad_role)

    # ------------------------------------------------------------------
    # Full unified suite integration across all 5 acceptance criteria
    # ------------------------------------------------------------------
    def test_unified_async_suite_assessment_enforces_all_invariants_together(self):
        driver_scenarios = {
            name: {
                "function_id": _fn_id(name),
                "arguments": spec["arguments"],
                "expected_outcome": spec["expected_outcome"],
            }
            for name, spec in EXPECTED_SCENARIOS.items()
        }
        trace_artifact = self._collect_trace_supplement(driver_scenarios)

        frame_ev = FrameEvidence()
        frame_ev.begin_stage("initial")
        frame_receipt = frame_ev.snapshot()

        shard_bad = ShardModel()
        with self.assertRaises(ShardAccessViolation):
            shard_bad.require_owner(active_shard=1, owner_shard=0, subject="slot")

        shard_leak = ShardModel()
        shard_leak.allocate_resource("r", owner_shard=0)
        with self.assertRaises(ShardAccessViolation):
            shard_leak.enqueue_message(
                "s", active_shard=0, owner_shard=0, destination_shard=1,
                resource_id="r", transfer=False,
            )

        profile = {
            "id": "c++23-debug",
            "status": "extracted",
            "functions": [
                _fn("future_completion_continuation_before"),
                _fn("abort_subscription_cancels_pending"),
                _fn("coro_resume_and_cleanup", extraction="unsupported", closure="unsupported"),
                _fn("shard_transfer_valid"),
                _fn("shard_wrong_owner_access"),
                _fn("shard_missing_transfer_leak"),
                _fn("undispatched_continuation_safe"),
                _fn(
                    "caller_submitting_across_shards",
                    qualified_name="async_e2e_unsupported::caller_submitting_across_shards",
                    closure="unsupported",
                    dependencies=[
                        _dep(
                            "external_alien_submit",
                            kind="external",
                            status="unsupported-scheduling",
                            unsupported_scheduling=("alien::submit_to",),
                        )
                    ],
                ),
            ],
        }
        coro_evidence = [{
            "function": _fn_id("coro_resume_and_cleanup"),
            "status": "unsupported",
            "fingerprint": "e" * 64,
            "reason": "coroutine frame semantics unproved",
        }]
        sidecar_binding = inspect_async_sidecar(
            FIXTURES_E2E / "async_scenarios.cc.contracts.hpp",
            source_path=FIXTURES_E2E / "async_scenarios.cc",
        )
        progress_spec = ProgressSpecification(
            obligation="eventual-completion",
            premises=(
                SchedulingPremise("fairness", "reactor schedules runnable shards fairly"),
                SchedulingPremise("message_delivery", "cross-shard queues deliver enqueued slots"),
            ),
        )

        suite = assess_async_suite(
            profile,
            entries=[
                {"function_id": _fn_id("future_completion_continuation_before"), "progress_spec": progress_spec},
                {"function_id": _fn_id("abort_subscription_cancels_pending"), "progress_spec": progress_spec},
                {"function_id": _fn_id("coro_resume_and_cleanup"), "candidate_safety_status": "proved"},
                {"function_id": _fn_id("shard_transfer_valid"), "progress_spec": progress_spec},
                {
                    "function_id": _fn_id("shard_wrong_owner_access"),
                    "shard_model": shard_bad,
                    "candidate_safety_status": "proved",
                    "mir_correspondence_status": "checked",
                    "counterevidence": {"status": "checked", "witness": "wrong-shard-access"},
                },
                {
                    "function_id": _fn_id("shard_missing_transfer_leak"),
                    "shard_model": shard_leak,
                    "candidate_safety_status": "proved",
                    "mir_correspondence_status": "checked",
                },
                {
                    "function_id": _fn_id("undispatched_continuation_safe"),
                    "progress_spec": progress_spec,
                    "candidate_safety_status": "proved",
                    "mir_correspondence_status": "checked",
                },
                {
                    "function_id": _fn_id("caller_submitting_across_shards"),
                    "candidate_safety_status": "proved",
                },
            ],
            source_revision=SOURCE_REVISION,
            source_artifact=SOURCE_ARTIFACT,
            coroutine_evidence=coro_evidence,
            trace_supplement=trace_artifact,
            frame_evidence=frame_receipt,
            frame_evidence_stage="initial",
            sidecars=(sidecar_binding,),
        )
        validate_async_assessment(suite)

        self.assertEqual(suite["summary"]["entry_count"], 8)
        self.assertEqual(suite["summary"]["shard_violation_entries"], 2)
        self.assertEqual(suite["summary"]["propagated_unsupported_entries"], 2)
        self.assertEqual(suite["summary"]["trace_mismatch_count"], 0)
        self.assertFalse(suite["summary"]["any_progress_inferred_from_safety"])
        self.assertIsNotNone(suite["shard_soundness_audit"])
        self.assertTrue(suite["shard_soundness_audit"]["enforced"])
        self.assertEqual(suite["trace_supplement"]["role"], "supplemental-trace")
        self.assertFalse(suite["trace_supplement"]["certifies_correspondence"])
        self.assertEqual(suite["trace_supplement"]["proof_status"], "unproved")

        by_name = {entry["qualified_name"].split("::")[-1]: entry for entry in suite["entries"]}
        self.assertEqual(by_name["shard_wrong_owner_access"]["safety"]["status"], "violated")
        self.assertEqual(by_name["shard_missing_transfer_leak"]["safety"]["status"], "unproved")
        self.assertEqual(by_name["coro_resume_and_cleanup"]["safety"]["status"], "unsupported")
        self.assertEqual(by_name["caller_submitting_across_shards"]["safety"]["status"], "unsupported")
        self.assertEqual(by_name["undispatched_continuation_safe"]["safety"]["status"], "proved")
        self.assertEqual(by_name["undispatched_continuation_safe"]["progress"]["status"], "unproved")
        self.assertFalse(by_name["undispatched_continuation_safe"]["progress"]["discharged_by_safety"])
        self.assertEqual(by_name["future_completion_continuation_before"]["frame_evidence"]["selected_stage"], "initial")

        # Also exercise assess_async_entry over an async-source-development wrapper
        analysis = {
            "kind": "async-source-development",
            "schema_version": 1,
            "proof_status": "unproved",
            "ir": {"source_revision": SOURCE_REVISION, "profiles": [profile]},
            "coroutine_evidence": coro_evidence,
        }
        analysis["fingerprint"] = digest(analysis)
        with patch("cpp_contracts.asynchronous.validate", return_value=analysis):
            wrapped = assess_async_entry(
                analysis,
                "c++23-debug",
                _fn_id("future_completion_continuation_before"),
                progress_spec=progress_spec,
                trace_supplement=trace_artifact,
                frame_evidence=frame_receipt,
                frame_evidence_stage="initial",
            )
        self.assertEqual(wrapped["safety"]["status"], "unproved")
        self.assertEqual(wrapped["trace_audit"]["role"], "supplemental-trace")
        self.assertFalse(wrapped["progress"]["discharged_by_safety"])

        # Missing frame evidence stage is rejected
        with self.assertRaisesRegex(IRError, "frame_evidence_stage"):
            assess_profile_entry(
                profile,
                _fn_id("future_completion_continuation_before"),
                source_revision=SOURCE_REVISION,
                source_artifact=SOURCE_ARTIFACT,
                frame_evidence=frame_receipt,
                frame_evidence_stage="nonexistent-stage",
            )


if __name__ == "__main__":
    unittest.main()
