"""Synthetic receipt/transport/refusal tests; these do not prove mathematical claims."""

from copy import deepcopy
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from cpp_contracts.executable.composition import CompositionError, SelectedAbi
from cpp_contracts.executable.composition import checked_interfaces as checked
from cpp_contracts.executable.composition.evidence import _GLOBAL_GUARD
from cpp_contracts.executable.composition.interfaces import _parse_exact_log
from cpp_contracts.executable.composition.selected import _file


def terms_fixture():
    inputs = {"internal_edges": [{"import_index": 5, "definition_index": 2},
                                 {"import_index": 0, "definition_index": 2}]}
    statements = checked._expected_statements(inputs)
    return inputs, {"terms": [{"name": root, "statement": statements[root], "axioms": []}
                              for root in checked.BRIDGE_ROOTS]}


class ExactTypedTermsTests(unittest.TestCase):
    def test_complete59_both_log_keeps_whole_guard_and_all8_full_types(self):
        inputs, parsed = terms_fixture()
        directories = ["/synthetic-cache/" + str(i) for i in range(59)]
        argv = checked._PREFIX + [word for root in checked.BRIDGE_ROOTS for word in ("--show", root)] + directories
        lines = []
        for phase in ("new", "proved"):
            lines.append("kernel: " + phase)
            lines.extend('"' + path + '": 1 module checked;' for path in directories)
        lines.append("checked: synthetic protocol fixture")
        for term in parsed["terms"]:
            lines.extend([term["statement"],
                          "-- it rests on 7 other items; items that took an answer from native code: 2; axioms: none"])
        lines.append(_GLOBAL_GUARD)
        result = _parse_exact_log("\n".join(lines), argv, checked.BRIDGE_ROOTS, directories, 1)
        checked._check_statements(result, inputs)
        self.assertEqual(result["whole_exit_code"], 1)
        self.assertEqual(result["cache_count"], 59)
        self.assertEqual(len(result["terms"]), 8)

    def test_full_operand_signature_and_binder_mutants_rejected(self):
        inputs, original = terms_fixture()
        for old, new in [
            ("Rattle-artifact_calls-specs.Main.selected", "OtherProgram.main"),
            ("Convention.in_word", "Convention.in_float"),
            ("Calls.import_5", "Calls.import_4"),
            ("Leaf.definition_2", "Leaf.definition_3"),
            ("count = \\nat 0", "count = \\nat 1"),
            ('(this_target : "RattleSpecs.ThisTarget.ThisTarget") → ', ""),
        ]:
            with self.subTest(old=old):
                parsed = deepcopy(original)
                term = next(term for term in parsed["terms"] if old in term["statement"])
                term["statement"] = term["statement"].replace(old, new, 1)
                with self.assertRaises(CompositionError):
                    checked._check_statements(parsed, inputs)

    def test_root_loss_reorder_or_axiom_status_cannot_be_a_credential(self):
        inputs, original = terms_fixture()
        for parsed in ({"terms": original["terms"][:-1]}, {"terms": list(reversed(original["terms"]))}, deepcopy(original)):
            if parsed.get("terms") == original["terms"]:
                parsed["terms"][0]["axioms"] = ["unproved"]
            with self.assertRaises(CompositionError):
                checked._check_statements(parsed, inputs)

    def test_actual_edge_indices_are_part_of_the_type_not_a_role_label(self):
        inputs, parsed = terms_fixture()
        inputs["internal_edges"][0]["import_index"] = 0
        with self.assertRaises(CompositionError):
            checked._check_statements(parsed, inputs)


class SourceViewTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.addCleanup(self.temporary.cleanup)
        self.root = Path(self.temporary.name)
        self.source = self.root / "source.rt"
        self.source.write_text("original")
        manifest = self.root / "source-identities.json"
        manifest.write_text("{}")
        self.plan = {"source_identities": {"file": str(manifest)}}
        row = _file(self.source)
        actual = {"resolved_path": row["resolved_path"], "sha256": row["sha256"], "bytes": row["size"]}
        self.expected = {str(self.source): actual}
        for i in range(9985):
            path = "/opt/rattle/_synthetic_unobserved_image_ledger/" + str(i)
            self.expected[path] = {"resolved_path": path, "sha256": "synthetic", "bytes": 1}
        self.views = {path: {"logical": item, "canonical": item,
                            "logical_matches": True, "canonical_matches": True}
                      for path, item in self.expected.items()}
        self.after = self.views

    def read(self, path):
        path = Path(path)
        if path.name == "source-identities.json":
            return {"files": self.expected}
        return self.after if path.name == "source-views-after.json" else self.views

    def test_host_and_historical_image_views_are_distinguished(self):
        with patch.object(checked, "_read", side_effect=self.read):
            result = checked._source_views_current(self.plan, self.root)
        self.assertEqual(result["canonical_host_readable"], 1)
        self.assertEqual(result["canonical_image_only"], 9985)
        self.assertIn("not a new image observation", result["scope"])

    def test_equal_but_stale_capture_flags_are_not_currentness(self):
        self.views[str(self.source)]["logical_matches"] = False
        with patch.object(checked, "_read", side_effect=self.read), self.assertRaises(CompositionError):
            checked._source_views_current(self.plan, self.root)

    def test_actual_host_source_drift_or_loss_refused(self):
        for change in (lambda: self.source.write_text("changed"), lambda: self.source.unlink()):
            change()
            with patch.object(checked, "_read", side_effect=self.read), self.assertRaises(CompositionError):
                checked._source_views_current(self.plan, self.root)


class SavedConsumerTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.addCleanup(self.temporary.cleanup)
        self.root = Path(self.temporary.name)
        self.arguments = {}
        for key in ("positive_run", "rattle_root", "program_run", "object_run", "model_kernel_run"):
            path = self.root / key
            path.mkdir()
            self.arguments[key] = path
        objects = self.root / "objects"
        objects.mkdir()
        paths = []
        for name in ("calls", "bridge", "leaf"):
            path = objects / (name + ".rto")
            path.write_text("synthetic-" + name)
            paths.append(path)
        self.arguments.update(object_files=paths, runtime_inputs=[], external_models={})
        input_files = self.root / "inputs"
        input_files.mkdir()
        for key in ("kernel_audit", "program_plan", "object_plan", "function_records", "source_operand_receipt"):
            path = input_files / (key + ".json")
            path.write_text("{}")
            self.arguments[key] = path
        self.bridge_run = self.root / "bridge_run"
        self.bridge_run.mkdir()
        packet = self.root / "bridge_packet"
        packet.mkdir()
        self.bridge_plan = packet / "plan.json"
        self.bridge_plan.write_text("{}")
        self.native_run = self.root / "native_run"
        self.native_run.mkdir()
        self.cache_root = self.root / "actual-cache"
        self.cache_root.mkdir()
        manifests = {}
        for name in ("cache", "decoder20-cache", "native33-cache", "interface236-cache"):
            path = input_files / (name + "-after.json")
            path.write_text(json.dumps({str(self.cache_root): {}}))
            manifests[name] = {"after": _file(path)}
        self.inputs = {"implementation": checked._implementation(), "ordered_object_files": [_file(p) for p in paths],
                       "runtime_inputs": [], "selected": {"external_models": {}},
                       "matrix": {"counts": {"definitions": 29, "imports": 11, "blocks": 8, "unresolved_imports": 9},
                                  "definitions": list(range(29)), "imports": list(range(11)), "blocks": list(range(8)),
                                  "runtime_start_defined": False, "link_witness": None, "source_to_native_witness": None},
                       "historical_source_component": {"observing_producer": "8fb", "current_assessor_validation": False,
                                                        "source_root_files": {}},
                       "checked_interface_component": {"actual_scoped_terms": {"whole_exit_code": 1},
                                                       "native_producer": {"execution_record": {"path": str(self.native_run / "status.json")}},
                                                       "inventories": manifests}}

    def assess(self, name="assessment"):
        with patch.object(checked, "_checked_snapshot", return_value=deepcopy(self.inputs)):
            return checked.assess_checked_interface_composition(directory=self.root / name, bridge_plan=self.bridge_plan,
                                                               bridge_run=self.bridge_run, **self.arguments)

    def revalidate(self, report, **changes):
        with patch.object(checked, "_checked_snapshot", return_value=deepcopy(self.inputs)) as snapshot:
            result = checked.revalidate_checked_interface_composition(report, bridge_plan=self.bridge_plan,
                         bridge_run=self.bridge_run, **dict(self.arguments, **changes))
            return result, snapshot.call_count

    def test_save_json_reload_revalidate_retains_checked8_and_global_failure(self):
        report = self.assess()
        saved = json.loads((self.root / "assessment/report.json").read_text())
        result, calls = self.revalidate(saved)
        self.assertEqual(saved, report)
        self.assertTrue(result["current"])
        self.assertEqual(result["checked_bridge_roots"], list(checked.BRIDGE_ROOTS))
        self.assertEqual(result["outcome"], "unproved")
        self.assertEqual(calls, 1)
        self.assertEqual(saved["inputs"]["checked_interface_component"]["actual_scoped_terms"]["whole_exit_code"], 1)
        self.assertFalse(saved["inputs"]["historical_source_component"]["current_assessor_validation"])
        self.assertIsNone(saved["boundary_matrix"]["link_witness"])

    def test_abi_order_runtime_external_model_refused_before_expensive_replay(self):
        report = self.assess()
        for changes in [dict(abi=SelectedAbi(stack_pointer_mod_16=0)),
                        dict(object_files=list(reversed(self.arguments["object_files"]))),
                        dict(runtime_inputs=[self.arguments["object_files"][0]]),
                        dict(external_models={"unknown": self.arguments["object_files"][0]})]:
            result, calls = self.revalidate(report, **changes)
            self.assertFalse(result["current"])
            self.assertEqual(result["checked_bridge_roots"], [])
            self.assertEqual(calls, 0)

    def test_byte_drift_refused_without_relabeling_historical_producer(self):
        report = self.assess()
        self.arguments["object_files"][1].write_text("changed-interface")
        result, calls = self.revalidate(report)
        self.assertFalse(result["current"])
        self.assertEqual(calls, 0)
        self.assertEqual(report["inputs"]["historical_source_component"]["observing_producer"], "8fb")

    def test_dropped_boundary_root_or_promoted_scope_is_refused(self):
        saved = json.loads(json.dumps(self.assess()))
        mutations = []
        dropped = deepcopy(saved)
        dropped["boundary_matrix"]["definitions"].pop()
        mutations.append(dropped)
        dropped = deepcopy(saved)
        dropped["checked_bridge_roots"].pop()
        mutations.append(dropped)
        for key, value in [("outcome", "proved"), ("scope", "closed executable"),
                           ("obligation_gaps", {}), ("proof_jobs_run", True)]:
            changed = deepcopy(saved)
            changed[key] = value
            mutations.append(changed)
        for changed in mutations:
            with self.subTest(changed=changed):
                result, calls = self.revalidate(changed)
                self.assertFalse(result["current"])
                self.assertEqual(calls, 0)

    def test_implementation_drift_refused(self):
        report = self.assess()
        with patch.object(checked, "_implementation", return_value={"different": "implementation"}):
            result, calls = self.revalidate(report)
        self.assertFalse(result["current"])
        self.assertEqual(calls, 0)

    def test_full_source_proof_or_term_change_is_refused_after_replay(self):
        report = self.assess()
        self.inputs["checked_interface_component"]["actual_scoped_terms"]["whole_exit_code"] = 0
        result, calls = self.revalidate(report)
        self.assertFalse(result["current"])
        self.assertEqual(calls, 1)

    def test_output_overlap_and_reuse_refused(self):
        with patch.object(checked, "_checked_snapshot", return_value=deepcopy(self.inputs)):
            for path in (self.bridge_run, self.native_run, self.cache_root):
                with self.subTest(path=path), self.assertRaises(CompositionError):
                    checked.assess_checked_interface_composition(directory=path / "overwrite", bridge_plan=self.bridge_plan,
                                                                bridge_run=self.bridge_run, **self.arguments)
        self.assess()
        with self.assertRaises(FileExistsError):
            self.assess()

    def test_old_preparation_report_is_not_checked_evidence(self):
        with self.assertRaises(CompositionError):
            self.revalidate({"schema_version": 1, "kind": "selected-native-interface-preparation"})


if __name__ == "__main__":
    unittest.main()
