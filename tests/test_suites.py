"""Suite acceptance policy, core Seastar coverage, provenance, and invalidation tests.

These unit tests use deliberate synthetic checker records to test selection,
rejection, dependency visibility, and invalidation policies. They are not proof
tool receipts or Seastar source acceptance.
"""

import copy
from dataclasses import replace
from pathlib import Path
import tempfile
import unittest

from cpp_contracts.asynchronous.traces import CompiledTraceObservation, supplemental_trace_evidence
from cpp_contracts.inventory.extract import digest
from cpp_contracts.suites import (
    CORE_SEASTAR_AREAS,
    PROGRESS_OBLIGATIONS,
    Case,
    Suite,
    SuiteError,
    invalidated_cases,
    run_suite,
    validate_core_seastar_suite,
    validate_suite_provenance,
)
from cpp_contracts.suites.runner import _select


def _cid(seed):
    return "clang:" + digest({"seed": seed})


def _hex(seed):
    return digest({"hex": seed})


def _obligation(file="src/api.cc", line=10):
    return {
        "kind": "source-correspondence",
        "status": "unproved",
        "source": {
            "begin": {"file": file, "line": line, "column": 1, "offset": 0},
            "end": {"file": file, "line": line + 5, "column": 1, "offset": 40},
        },
    }


def _make_pair(
    target_id,
    profile_id,
    outcome,
    *,
    annotation="ready",
    assumptions=(),
    revision="a090d791793d673c120dcd3752747ddc59c6476d",
    dirty=False,
    dependencies=None,
    closure_status="extracted",
    extraction_status="extracted",
    source_file="src/api.cc",
    source_line=10,
):
    src_fp = _hex((target_id, "src"))
    dep_fp = _hex((target_id, "dep"))
    ir_fp = _hex((target_id, "ir"))
    contract_fp = _hex((target_id, "contract"))
    prof_fp = _hex((profile_id, "profile"))
    binding_data = {
        "source_revision": revision,
        "source_dirty": dirty,
        "target_id": target_id,
        "profile_id": profile_id,
        "source_fingerprint": src_fp,
        "dependency_fingerprint": dep_fp,
        "ir_fingerprint": ir_fp,
        "contract_fingerprint": contract_fp,
        "profile_input_fingerprint": prof_fp,
        "toolchain": {"clang_version": "22.1.8"},
        "tools": {"repository_revision": "3237c1496bb7566637d2bacf51c67d8c984d4e56"},
        "extractor": {"component": "cpp_contracts.ir", "fingerprint": _hex("extractor")},
        "backend": {"component": "cpp_contracts.verification", "fingerprint": _hex("backend")},
        "strategy": {"name": "lifetime", "fingerprint": _hex("strategy")},
        "type_contracts": [],
        "external_assumptions": list(assumptions),
    }
    binding = {**binding_data, "fingerprint": digest(binding_data)}
    if outcome == "violated":
        checks = {
            "source_contract": {"status": "unproved"},
            "ir_to_rattle_mir": {"status": "checked"},
            "backend_action_graph": {"status": "checked"},
        }
        counterevidence = {
            "status": "checked",
            "arguments": [0],
            "checks": {
                "elaboration": {"status": "checked"},
                "kernels": {"status": "checked"},
            },
        }
    else:
        checks = {
            "source_contract": {"status": "checked"},
            "source_contract_kernel": {"status": "checked"},
            "ir_to_rattle_mir": {"status": "checked"},
            "backend_action_graph": {"status": "checked"},
        }
        counterevidence = None
    fn = {
        "target_id": target_id,
        "qualified_name": target_id,
        "checks": checks if annotation == "ready" else {},
        "binding": binding,
        "annotation_status": annotation,
        "outcome": outcome,
        "source": {"file": source_file, "line": source_line},
    }
    if counterevidence is not None:
        fn["counterevidence"] = counterevidence
    defn = {
        "id": target_id,
        "source_fingerprint": src_fp,
        "dependency_fingerprint": dep_fp,
        "ir_fingerprint": ir_fp,
        "dependencies": list(dependencies or []),
        "closure_status": closure_status,
        "extraction_status": extraction_status,
        "obligations": [_obligation(source_file, source_line)],
    }
    contract = {
        "profile_id": profile_id,
        "target_id": target_id,
        "status": annotation,
        "contract_fingerprint": contract_fp,
        "source_fingerprint": src_fp,
        "dependency_fingerprint": dep_fp,
    }
    return fn, defn, contract


def _bundle(profile_id, items, *, supporting=None, extra_profiles=None):
    functions = [fn for fn, _, _ in items]
    definitions = [defn for _, defn, _ in items]
    contract_rows = [contract for _, _, contract in items]
    ir_profile = {"id": profile_id, "status": "extracted", "functions": definitions}
    if supporting is not None:
        ir_profile["supporting_definitions"] = supporting
    ir = {
        "toolchain": {"clang_version": "22.1.8"},
        "implementation": {"component": "cpp_contracts.ir", "fingerprint": _hex("extractor")},
        "profiles": [ir_profile, *(extra_profiles or [])],
    }
    contracts = {
        "kind": "contract-lint",
        "schema_version": 1,
        "status": "passed",
        "profiles": [{"id": p["id"], "status": "inventoried" if p["status"] == "extracted" else p["status"]}
                     for p in ir["profiles"]],
        "contracts": contract_rows,
        "types": [],
    }
    verif_profiles = [
        {"id": profile_id, "status": "checked", "reason": None, "functions": functions},
        *(
            {"id": p["id"], "status": p["status"], "reason": p.get("reason"), "functions": []}
            for p in (extra_profiles or [])
        ),
    ]
    verification = {
        "kind": "checked-verification",
        "proof_scope": "full",
        "inputs_fingerprint": digest({"ir": ir, "contracts": contracts}),
        "profiles": verif_profiles,
        "trusted_components": ["policy-test-only"],
        "external_assumptions": sorted(
            {a for fn in functions for a in fn["binding"]["external_assumptions"]}
        ),
    }
    return verification, ir, contracts


class SuitePolicyTests(unittest.TestCase):
    def setUp(self):
        self.pos_id = _cid("positive")
        self.neg_id = _cid("negative")
        self.suite = Suite(
            "policy-test",
            ("cleanup",),
            (
                Case("cleanup-positive", self.pos_id, "c++23-dev", ("cleanup",)),
                Case("cleanup-negative", self.neg_id, "c++23-dev", ("cleanup",), "violated"),
            ),
        )
        self.suite.validate()
        self.verification, self.ir, self.contracts = _bundle(
            "c++23-dev",
            [
                _make_pair(self.pos_id, "c++23-dev", "proved"),
                _make_pair(self.neg_id, "c++23-dev", "violated"),
            ],
        )

    def select(self, verification=None, ir=None, contracts=None, suite=None, differential_traces=None):
        v = self.verification if verification is None else verification
        i = self.ir if ir is None else ir
        c = self.contracts if contracts is None else contracts
        return _select(suite or self.suite, v, i, contracts=c, differential_traces=differential_traces)

    def test_policy_requires_canonical_ids_positive_areas_and_checked_negative(self):
        for suite in (
            replace(self.suite, required_areas=("cleanup", "shard-ownership")),
            replace(self.suite, cases=self.suite.cases[:1]),
            replace(self.suite, cases=(self.suite.cases[0], self.suite.cases[0])),
            replace(self.suite, cases=(replace(self.suite.cases[0], target_id="not-canonical"), self.suite.cases[1])),
            replace(self.suite, cases=(replace(self.suite.cases[0], expected_outcome="unsupported"), self.suite.cases[1])),
            replace(self.suite, required_areas=["cleanup"]),
            replace(self.suite, progress_premises=("fairness", "  fairness  ")),
            replace(self.suite, name="   "),
        ):
            with self.subTest(suite=suite), self.assertRaises(SuiteError):
                suite.validate()

        two_area = Suite(
            "two-area",
            ("cleanup", "cancellation"),
            (
                Case("pos", self.pos_id, "c++23-dev", ("cleanup", "cancellation")),
                Case("neg", self.neg_id, "c++23-dev", ("cleanup",), "violated"),
            ),
            require_negative_per_area=True,
        )
        with self.assertRaisesRegex(SuiteError, "cancellation"):
            two_area.validate()

    def test_core_seastar_suite_validation_enforces_all_seven_areas(self):
        cases = []
        items = []
        for area in CORE_SEASTAR_AREAS:
            pid = _cid(f"pos-{area}")
            nid = _cid(f"neg-{area}")
            cases.append(Case(f"{area}-pos", pid, "c++23-dev", (area,)))
            cases.append(Case(f"{area}-neg", nid, "c++23-dev", (area,), "violated"))
            items.append(_make_pair(pid, "c++23-dev", "proved"))
            items.append(_make_pair(nid, "c++23-dev", "violated"))
        full_suite = Suite("core-seastar", CORE_SEASTAR_AREAS, tuple(cases), require_negative_per_area=True)
        self.assertTrue(validate_core_seastar_suite(full_suite))

        verif, ir, contracts = _bundle("c++23-dev", items)
        report = _select(full_suite, verif, ir, contracts=contracts)
        self.assertEqual(report["status"], "passed")
        self.assertTrue(report["core_seastar_coverage"]["complete"])
        self.assertEqual(report["core_seastar_coverage"]["covered_areas"], list(CORE_SEASTAR_AREAS))
        self.assertEqual(report["core_seastar_coverage"]["missing_positive_areas"], [])
        self.assertEqual(report["core_seastar_coverage"]["missing_negative_areas"], [])
        self.assertEqual(report["progress"]["status"], "unproved")
        self.assertIs(report["progress"]["discharged_by_safety_suite"], False)
        self.assertEqual(report["progress"]["obligations"], list(PROGRESS_OBLIGATIONS))

        # Omitting any required area fails validate_core_seastar_suite.
        for missing in CORE_SEASTAR_AREAS:
            reduced_areas = tuple(a for a in CORE_SEASTAR_AREAS if a != missing)
            reduced_cases = tuple(c for c in cases if missing not in c.areas)
            partial = Suite("missing-" + missing, reduced_areas, reduced_cases)
            with self.subTest(missing_area=missing), self.assertRaisesRegex(SuiteError, missing):
                validate_core_seastar_suite(partial)

        # Missing a negative fixture for one of the 7 areas fails validate_core_seastar_suite.
        without_one_neg = tuple(c for c in cases if c.name != "shard-ownership-neg")
        no_shard_neg = Suite("no-shard-neg", CORE_SEASTAR_AREAS, without_one_neg)
        with self.assertRaisesRegex(SuiteError, "shard-ownership"):
            validate_core_seastar_suite(no_shard_neg)

        # A 1-area suite may pass its own plan while explicitly showing incomplete core Seastar coverage.
        single_report = self.select()
        self.assertEqual(single_report["status"], "passed")
        self.assertFalse(single_report["core_seastar_coverage"]["complete"])
        self.assertEqual(single_report["core_seastar_coverage"]["covered_areas"], ["cleanup"])
        self.assertEqual(len(single_report["core_seastar_coverage"]["missing_positive_areas"]), 6)
        self.assertEqual(len(single_report["core_seastar_coverage"]["missing_negative_areas"]), 6)

    def test_assessment_missing_mir_action_graph_and_contradictory_positive_cannot_pass(self):
        for change in ("assessment", "mir", "action-graph", "kernel", "pending", "unsupported", "tool-error", "contradictory-witness"):
            report = copy.deepcopy(self.verification)
            positive = report["profiles"][0]["functions"][0]
            if change == "assessment":
                report.update(kind="source-contract-assessment", proof_scope="source-contracts")
            elif change == "mir":
                positive["checks"]["ir_to_rattle_mir"]["status"] = "unproved"
            elif change == "action-graph":
                positive["checks"]["backend_action_graph"]["status"] = "tool-error"
            elif change == "kernel":
                del positive["checks"]["source_contract_kernel"]
            elif change == "pending":
                positive["annotation_status"] = "pending"
            elif change == "tool-error":
                positive["checks"]["source_contract"]["status"] = "tool-error"
            elif change == "contradictory-witness":
                positive["counterevidence"] = {"status": "checked", "arguments": [1]}
            else:
                positive["outcome"] = "unsupported"
            with self.subTest(change=change):
                selected = self.select(report)
                self.assertEqual(selected["status"], "incomplete")
                self.assertEqual(selected["cases"][0]["status"], "incomplete")

    def test_negative_fixture_rejects_timeouts_unchecked_witness_missing_action_graph_and_contradiction(self):
        for change in (
            "unproved",
            "tool-error",
            "witness-status",
            "witness-no-args",
            "witness-elaboration",
            "witness-kernels",
            "mir",
            "action-graph",
            "source-tool-error",
            "contradictory-proved",
        ):
            report = copy.deepcopy(self.verification)
            negative = report["profiles"][0]["functions"][1]
            if change in {"unproved", "tool-error"}:
                negative["outcome"] = change
            elif change == "witness-status":
                negative["counterevidence"]["status"] = "unproved"
            elif change == "witness-no-args":
                del negative["counterevidence"]["arguments"]
            elif change == "witness-elaboration":
                negative["counterevidence"]["checks"]["elaboration"]["status"] = "unproved"
            elif change == "witness-kernels":
                negative["counterevidence"]["checks"]["kernels"]["status"] = "unproved"
            elif change == "mir":
                negative["checks"]["ir_to_rattle_mir"]["status"] = "unproved"
            elif change == "action-graph":
                negative["checks"]["backend_action_graph"]["status"] = "unproved"
            elif change == "source-tool-error":
                negative["checks"]["source_contract"]["status"] = "tool-error"
            else:
                negative["checks"]["source_contract"]["status"] = "checked"
                negative["checks"]["source_contract_kernel"] = {"status": "checked"}
            with self.subTest(change=change):
                selected = self.select(report)
                self.assertEqual(selected["status"], "incomplete")
                self.assertEqual(selected["cases"][1]["status"], "incomplete")

    def test_canonical_revision_clean_source_locations_and_obligations_are_required(self):
        for change in ("dirty", "no-revision", "bad-source", "no-obligations", "bad-obligation-loc", "ir-drift", "profile-status"):
            verif = copy.deepcopy(self.verification)
            ir = copy.deepcopy(self.ir)
            contracts = copy.deepcopy(self.contracts)
            pos = verif["profiles"][0]["functions"][0]
            pos_def = ir["profiles"][0]["functions"][0]
            if change == "dirty":
                pos["binding"]["source_dirty"] = True
            elif change == "no-revision":
                pos["binding"]["source_revision"] = "   "
            elif change == "bad-source":
                pos["source"] = {"file": "src/api.cc", "line": 0}
            elif change == "no-obligations":
                pos_def["obligations"] = []
            elif change == "bad-obligation-loc":
                pos_def["obligations"] = [{"kind": "source-correspondence", "source": {"file": "", "line": 1}}]
            elif change == "ir-drift":
                pos_def["ir_fingerprint"] = _hex("tampered-ir")
            elif change == "profile-status":
                verif["profiles"][0]["status"] = "tool-error"
            verif["inputs_fingerprint"] = digest({"ir": ir, "contracts": contracts})
            with self.subTest(change=change):
                selected = _select(self.suite, verif, ir, contracts=contracts)
                self.assertEqual(selected["status"], "incomplete")

        # Tampered inputs_fingerprint raises SuiteError fail-closed.
        tampered = copy.deepcopy(self.verification)
        tampered["inputs_fingerprint"] = _hex("wrong-inputs")
        with self.assertRaises(SuiteError):
            _select(self.suite, tampered, self.ir, contracts=self.contracts)

    def test_transitive_dependencies_axioms_and_visibility_of_incomplete_targets(self):
        helper_id = _cid("helper")
        extra_unsupported_id = _cid("unrelated-unsupported")
        pending_id = _cid("unrelated-pending")

        # 1. Transitive unsupported/incomplete/axiom dependency fails the case even if top-level says extracted.
        for mode in ("direct-axiom", "transitive-axiom", "transitive-unsupported", "missing-callee", "dep-status-incomplete"):
            verif, ir, contracts = _bundle(
                "c++23-dev",
                [
                    _make_pair(
                        self.pos_id,
                        "c++23-dev",
                        "proved",
                        dependencies=[
                            {
                                "target": helper_id,
                                "status": "incomplete" if mode == "dep-status-incomplete" else "extracted",
                                "used_as_axiom": mode == "direct-axiom",
                            }
                        ],
                    ),
                    _make_pair(self.neg_id, "c++23-dev", "violated"),
                ],
                supporting=(
                    []
                    if mode == "missing-callee"
                    else [
                        {
                            "id": helper_id,
                            "extraction_status": "unsupported" if mode == "transitive-unsupported" else "extracted",
                            "closure_status": "unsupported" if mode == "transitive-unsupported" else "extracted",
                            "dependencies": (
                                [{"target": _cid("deep"), "status": "extracted", "used_as_axiom": True}]
                                if mode == "transitive-axiom"
                                else []
                            ),
                        }
                    ]
                ),
            )
            with self.subTest(mode=mode):
                selected = _select(self.suite, verif, ir, contracts=contracts)
                self.assertEqual(selected["status"], "incomplete")
                self.assertEqual(selected["cases"][0]["status"], "incomplete")
                self.assertFalse(selected["cases"][0]["dependency_audit"]["complete"])

        # 2. Unrelated unsupported/incomplete ready functions and pending functions remain visible
        #    while declared cases still pass and whole_library_status stays incomplete.
        verif, ir, contracts = _bundle(
            "c++23-dev",
            [
                _make_pair(self.pos_id, "c++23-dev", "proved"),
                _make_pair(self.neg_id, "c++23-dev", "violated"),
                _make_pair(
                    extra_unsupported_id,
                    "c++23-dev",
                    "unsupported",
                    closure_status="unsupported",
                    extraction_status="unsupported",
                ),
                _make_pair(pending_id, "c++23-dev", "unproved", annotation="pending"),
            ],
            extra_profiles=[{"id": "c++26-dev", "status": "unexamined", "reason": "not selected", "functions": []}],
        )
        selected = _select(self.suite, verif, ir, contracts=contracts)
        self.assertEqual(selected["status"], "passed")
        self.assertEqual(len(selected["annotation_backlog"]), 1)
        self.assertEqual(selected["annotation_backlog"][0]["target_id"], pending_id)
        self.assertEqual(len(selected["incomplete_dependencies"]), 1)
        self.assertEqual(selected["incomplete_dependencies"][0]["target_id"], extra_unsupported_id)
        self.assertEqual(selected["dependency_summary"]["unsupported_closures"], 1)
        self.assertEqual(selected["backlog_summary"]["whole_library_status"], "incomplete")
        self.assertEqual(selected["backlog_summary"]["unexamined_profiles"], ["c++26-dev"])

    def test_dependency_index_is_shared_across_interleaved_cases_and_summary(self):
        class CountedDefinitions(list):
            scans = 0

            def __iter__(self):
                self.scans += 1
                return super().__iter__()

        helper = _cid("helper")
        first = CountedDefinitions([{"id": helper, "closure_status": "extracted"}])
        second = CountedDefinitions([{"id": helper, "closure_status": "unsupported"}])
        unused = CountedDefinitions()
        profile = self.ir["profiles"][0]
        profile["supporting_definitions"] = first
        profile["functions"][0]["dependencies"] = [{"target": helper}]
        fn, definition, _ = _make_pair(self.pos_id, "other", "proved", dependencies=[{"target": helper}])
        self.verification["profiles"].append({"id": "other", "status": "checked", "functions": [fn]})
        self.ir["profiles"].extend([
            {"id": "other", "status": "extracted", "functions": [definition], "native_supporting_definitions": second},
            {"id": "unused", "functions": [], "supporting_definitions": unused},
        ])
        pos, neg = self.suite.cases
        suite = replace(self.suite, cases=(pos, replace(pos, name="other-positive", profile_id="other"), neg))

        # Omit contract fingerprinting so the counts measure only dependency indexing.
        report = _select(suite, self.verification, self.ir)
        self.assertEqual((first.scans, second.scans, unused.scans), (1, 1, 0))
        self.assertEqual([case["status"] for case in report["cases"]], ["passed", "incomplete", "passed"])
        audit = report["cases"][1]["dependency_audit"]
        self.assertEqual(audit["unsupported"], [helper])
        (row,) = report["incomplete_dependencies"]
        self.assertEqual(row["profile_id"], "other")
        self.assertEqual(row["unsupported_dependencies"], [helper])
        self.assertIsNot(row["unsupported_dependencies"], audit["unsupported"])

    def test_fresh_support_resolves_dependencies_but_cannot_replace_case_targets(self):
        profile = self.ir["profiles"][0]
        helper = _cid("helper")
        profile["functions"][0]["dependencies"] = [{"target": helper}]
        profile["supporting_definitions"] = [{"id": helper, "closure_status": "unsupported"}]
        profile["native_supporting_definitions"] = [
            None,
            {"id": []},
            {"id": helper, "closure_status": "extracted", "dependencies": [{"target": self.pos_id}]},
        ]
        self.verification["inputs_fingerprint"] = digest({"ir": self.ir, "contracts": self.contracts})
        self.assertEqual(self.select()["status"], "passed")

        profile["native_supporting_definitions"].clear()
        profile["supporting_definitions"].append(profile["functions"].pop())
        self.verification["inputs_fingerprint"] = digest({"ir": self.ir, "contracts": self.contracts})
        report = self.select()
        self.assertEqual(report["cases"][0]["dependency_audit"]["unsupported"], [helper])
        self.assertEqual(report["cases"][1]["reason"], "canonical target/profile was not freshly examined")
        self.assertEqual(report["incomplete_dependencies"][1]["incomplete_dependencies"], [self.neg_id])

    def test_negative_boundary_assumptions_are_explicit_exact_and_still_require_mir(self):
        boundary = ("declared-external-boundary",)
        negative = replace(self.suite.cases[1], external_assumptions=boundary)
        suite = replace(self.suite, cases=(self.suite.cases[0], negative))
        suite.validate()
        verif, ir, contracts = _bundle(
            "c++23-dev",
            [
                _make_pair(self.pos_id, "c++23-dev", "proved"),
                _make_pair(self.neg_id, "c++23-dev", "violated", assumptions=boundary),
            ],
        )
        selected = _select(suite, verif, ir, contracts=contracts)
        self.assertEqual(selected["status"], "passed")
        self.assertEqual(selected["cases"][1]["case"]["external_assumptions"], boundary)
        self.assertEqual(selected["external_assumptions"], list(boundary))
        for change in ("missing-boundary", "different-boundary", "mir", "counterevidence"):
            changed = copy.deepcopy(verif)
            row = changed["profiles"][0]["functions"][1]
            if change == "missing-boundary":
                row["binding"]["external_assumptions"] = []
            elif change == "different-boundary":
                row["binding"]["external_assumptions"] = ["another-boundary"]
            elif change == "mir":
                row["checks"]["ir_to_rattle_mir"]["status"] = "unproved"
            else:
                row["counterevidence"]["status"] = "unproved"
            with self.subTest(change=change):
                self.assertEqual(_select(suite, changed, ir, contracts=contracts)["status"], "incomplete")
        for positive in (
            replace(self.suite.cases[0], external_assumptions=boundary),
            replace(self.suite.cases[0], expected_outcome="conditional"),
        ):
            with self.subTest(positive=positive), self.assertRaises(SuiteError):
                replace(suite, cases=(positive, negative)).validate()

    def test_provenance_validation_and_invalidation_causes(self):
        base = self.select()
        base["suite_fingerprint"] = digest(base["suite"])
        base["suite_implementation"] = {"runner.py": _hex("impl-v1")}
        self.assertTrue(validate_suite_provenance(base))

        unchanged = invalidated_cases(base, copy.deepcopy(base))
        self.assertTrue(unchanged["all_valid"])
        self.assertEqual(unchanged["valid_cases"], ["cleanup-negative", "cleanup-positive"])
        self.assertEqual(unchanged["invalidated_cases"], {})

        # Each individual provenance mutation invalidates only the affected case with exact cause.
        single_case_changes = [
            ("source_fingerprint", "source_changed"),
            ("contract_fingerprint", "contract_changed"),
            ("dependency_fingerprint", "dependencies_changed"),
            ("ir_fingerprint", "ir_model_changed"),
            ("profile_input_fingerprint", "profile_changed"),
            ("source_revision", "source_revision_changed"),
            ("toolchain_fingerprint", "toolchain_changed"),
            ("tools_fingerprint", "tools_changed"),
            ("extractor_fingerprint", "extractor_changed"),
            ("backend_fingerprint", "backend_changed"),
            ("strategy_fingerprint", "strategy_changed"),
            ("type_contracts_fingerprint", "type_contracts_changed"),
        ]
        for field, expected_reason in single_case_changes:
            mutated = copy.deepcopy(base)
            prov = mutated["cases"][0]["provenance"]
            prov[field] = _hex("changed-" + field) if field != "source_revision" else "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb"
            prov["case_provenance_fingerprint"] = digest(
                {k: v for k, v in prov.items() if k != "case_provenance_fingerprint"}
            )
            diff = invalidated_cases(base, mutated)
            with self.subTest(field=field):
                self.assertFalse(diff["all_valid"])
                self.assertEqual(diff["valid_cases"], ["cleanup-negative"])
                self.assertEqual(diff["invalidated_cases"], {"cleanup-positive": [expected_reason]})

        # Suite implementation change invalidates every case.
        impl_changed = copy.deepcopy(base)
        impl_changed["suite_implementation"] = {"runner.py": _hex("impl-v2")}
        diff_impl = invalidated_cases(base, impl_changed)
        self.assertFalse(diff_impl["all_valid"])
        self.assertIn("suite_implementation_changed", diff_impl["suite_invalidations"])
        self.assertEqual(diff_impl["valid_cases"], [])
        self.assertEqual(
            set(diff_impl["invalidated_cases"]),
            {"cleanup-positive", "cleanup-negative"},
        )

        # Tampered case provenance fingerprint fails validation.
        tampered = copy.deepcopy(base)
        tampered["cases"][0]["provenance"]["source_fingerprint"] = _hex("silent-tamper")
        with self.assertRaises(SuiteError):
            validate_suite_provenance(tampered)

    def test_differential_trace_supplements_remain_non_certifying_and_surface_discrepancies(self):
        matching_trace = supplemental_trace_evidence(
            [
                CompiledTraceObservation(
                    profile_id="c++23-dev",
                    function_id=self.pos_id,
                    qualified_name="demo::ok",
                    arguments=(1,),
                    compiled_outcome={"kind": "normal", "value": 2},
                    reference_outcome={"kind": "normal", "value": 2},
                    sanitizer_clean=True,
                )
            ],
            source_artifact=_hex("src-artifact"),
            source_revision="a090d791793d673c120dcd3752747ddc59c6476d",
        )
        mismatched_trace = supplemental_trace_evidence(
            [
                CompiledTraceObservation(
                    profile_id="c++23-dev",
                    function_id=self.neg_id,
                    qualified_name="demo::bad",
                    arguments=(0,),
                    compiled_outcome={"kind": "normal", "value": 1},
                    reference_outcome={"kind": "normal", "value": 2},
                    sanitizer_clean=True,
                )
            ],
            source_artifact=_hex("src-artifact"),
            source_revision="a090d791793d673c120dcd3752747ddc59c6476d",
        )

        # Matching traces never upgrade an incomplete proof result.
        unproved_verif = copy.deepcopy(self.verification)
        unproved_verif["profiles"][0]["functions"][0]["checks"]["ir_to_rattle_mir"]["status"] = "unproved"
        incomplete = self.select(unproved_verif, differential_traces=[matching_trace])
        self.assertEqual(incomplete["status"], "incomplete")
        self.assertEqual(incomplete["differential_traces"]["status"], "matched")
        self.assertIs(incomplete["differential_traces"]["certifies_correspondence"], False)
        self.assertEqual(incomplete["differential_traces"]["proof_status"], "unproved")

        # Mismatched traces surface discrepancies visibly.
        with_mismatch = self.select(differential_traces=[matching_trace, mismatched_trace])
        self.assertEqual(with_mismatch["differential_traces"]["status"], "discrepancies-detected")
        self.assertEqual(with_mismatch["differential_traces"]["mismatch_count"], 1)
        self.assertEqual(len(with_mismatch["differential_traces"]["discrepancies"]), 1)

        # Claiming correspondence certification or proved status is rejected fail-closed.
        for field, value in (("certifies_correspondence", True), ("proof_status", "proved")):
            bad = copy.deepcopy(matching_trace)
            bad[field] = value
            with self.subTest(field=field), self.assertRaises(SuiteError):
                self.select(differential_traces=[bad])

    def test_conditional_positive_case_requires_exact_assumptions_and_full_checks(self):
        boundary = ("runtime-allocator-boundary",)
        positive = replace(
            self.suite.cases[0],
            expected_outcome="conditional",
            external_assumptions=boundary,
        )
        suite = replace(self.suite, cases=(positive, self.suite.cases[1]))
        suite.validate()
        verif, ir, contracts = _bundle(
            "c++23-dev",
            [
                _make_pair(self.pos_id, "c++23-dev", "conditional", assumptions=boundary),
                _make_pair(self.neg_id, "c++23-dev", "violated"),
            ],
        )
        selected = _select(suite, verif, ir, contracts=contracts)
        self.assertEqual(selected["status"], "passed")
        self.assertEqual(selected["cases"][0]["provenance"]["external_assumptions"], list(boundary))

        # Extra unannounced assumption fails the conditional case.
        extra = copy.deepcopy(verif)
        extra["profiles"][0]["functions"][0]["binding"]["external_assumptions"] = [*boundary, "extra"]
        self.assertEqual(_select(suite, extra, ir, contracts=contracts)["status"], "incomplete")

    def test_multi_obligation_negative_accepts_secondary_kernel_refusal(self):
        report = copy.deepcopy(self.verification)
        neg = report["profiles"][0]["functions"][1]
        neg["checks"]["source_contract"]["status"] = "checked"
        neg["checks"]["source_contract_kernel"] = {"status": "checked"}
        neg["checks"]["kernel:obligations.secondary"] = {"status": "unproved"}
        self.assertEqual(self.select(report)["status"], "passed")

    def test_progress_is_separate_from_safety(self):
        report = self.select()
        self.assertEqual(report["status"], "passed")
        self.assertEqual(report["progress"]["status"], "unproved")
        self.assertIs(report["progress"]["discharged_by_safety_suite"], False)
        self.assertEqual(report["progress"]["obligations"], list(PROGRESS_OBLIGATIONS))

    def test_arbitrary_report_scope_output_and_existing_runs_are_rejected(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            for options, output in (
                ({"proof_scope": "source-contracts"}, root / "build/run"),
                ({}, root / "outside"),
            ):
                with self.subTest(options=options), self.assertRaises(SuiteError):
                    run_suite(self.suite, root, "unused", "unused", "unused", output, None, **options)
            (root / "build/run").mkdir(parents=True)
            with self.assertRaises(SuiteError):
                run_suite(self.suite, root, "unused", "unused", "unused", root / "build/run", None)
            (root / "build/link").symlink_to(root / "outside")
            with self.assertRaises(SuiteError):
                run_suite(self.suite, root, "unused", "unused", "unused", root / "build/link/run", None)


if __name__ == "__main__":
    unittest.main()
