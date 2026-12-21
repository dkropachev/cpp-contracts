"""Protocol tests only. No synthetic proof is accepted by a live reader."""

from copy import deepcopy
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from cpp_contracts.executable.composition import CompositionError
from cpp_contracts.executable.composition import providers as p
from cpp_contracts.executable.composition.evidence import _GLOBAL_GUARD


class ProviderTests(unittest.TestCase):
    def setUp(self):
        self.terms = []
        for role in ("main", "bridge", "leaf"):
            root, statement = p._statement(role)
            self.terms.append({"name": root, "statement": statement, "axioms": []})

    def test_provider_premises_and_conclusions_are_not_interchangeable(self):
        parsed = {"terms": self.terms}
        self.assertEqual(list(p._selected(parsed)), ["main", "bridge", "leaf"])
        for before, after in [
            ("Bridge.selected", "Leaf.selected"),
            ("BridgePlan.function_id", "LeafPlan.function_id"),
            ("direct_needs.@abbrev", "arbitrary_needs"),
            ("BridgeProvider.definitions", "LeafProvider.definitions"),
            ("program.functions", "reduced_program.functions"),
            ("choices.tables.needs", "other.tables.needs"),
            ("HoldsFunction", "HoldsCode"),
            ("{𝓁}", "{0}"),
        ]:
            with self.subTest(before=before), self.assertRaises(CompositionError):
                changed = deepcopy(parsed)
                row = changed["terms"][1]
                row["statement"] = row["statement"].replace(before, after)
                p._selected(changed)

    def test_helper_requires_arithmetic_and_the_extended_definition_list(self):
        name, statement = p._statement("arithmetic")
        term = {"name": name, "statement": statement, "axioms": []}

        def select(row):
            return p._selected({"terms": [row]}, ("arithmetic",))

        self.assertEqual(select(term), {"arithmetic": term})
        for before, after in [
            ("Arithmetic.selected", "Leaf.selected"),
            ("HelperPlan.function_id", "LeafPlan.function_id"),
            ("helper_needs", "direct_needs"),
            ("AllObjects.definitions", "MainProvider.definitions"),
            ("choices.tables.needs", "alternative.tables.needs"),
            ("program.functions", "other.functions"),
        ]:
            with self.subTest(before=before), self.assertRaises(CompositionError):
                select(dict(term, statement=statement.replace(before, after)))
        with self.assertRaises(CompositionError):
            select(dict(term, axioms=["assumed_helper"]))
        with self.assertRaises(CompositionError):
            select(self.terms[0])

    def test_dependency_mentions_do_not_count_as_a_selected_census(self):
        names = [t["name"] for t in self.terms]
        command = p._PREFIX + [w for n in names for w in ("--show", n)] + ["cache"]
        summary = '"cache": 1 module checked; not checked: 0 files with statements alone'
        lines = ["kernel: new", summary, "kernel: proved", summary, "checked: fixture"]
        census = "-- it rests on 2 other items; items that took an answer from native code: 0; axioms: none"
        for row in self.terms:
            lines.extend([row["statement"], census])
        lines.extend([self.terms[0]["statement"], "", _GLOBAL_GUARD])

        def parse():
            return p._parse_exact_log("\n".join(lines), command, names, ["cache"], 1)

        parsed = parse()
        self.assertEqual(parsed["whole_exit_code"], 1)
        self.assertEqual(len(p._selected(parsed)), 3)
        lines[-2] = census
        with self.assertRaises(CompositionError):
            parse()
        lines[-2] = ""
        lines[6] = census.replace("none", "unproved_internal")
        with self.assertRaises(CompositionError):
            parse()

    def test_missing_or_duplicate_or_axiomatic_family_refused(self):
        for terms in [self.terms[1:], self.terms * 2, [dict(t, axioms=["assume_body"]) for t in self.terms]]:
            with self.assertRaises(CompositionError):
                p._selected({"terms": terms})

    def test_unreviewed_plan_rejected_before_following_paths(self):
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / "plan.json"
            path.write_text("not JSON")
            with self.assertRaises(CompositionError):
                p.assess_providers(path, reviewed_sha256="0" * 64)
            self.assertFalse(p.revalidate_providers({}, path, reviewed_sha256="0" * 64)["current"])

    def test_saved_verdict_cannot_override_replay(self):
        expected = {"selected": self.terms, "whole_exit": 1, "outcome": "unproved"}
        with patch.object(p, "assess_providers", return_value=expected):
            def check(report):
                return p.revalidate_providers(report, "plan.json", reviewed_sha256="0" * 64)
            self.assertTrue(check(json.loads(json.dumps(expected)))["current"])
            for changed in [dict(expected, outcome="proved"), dict(expected, whole_exit=0), dict(expected, selected=[])]:
                self.assertEqual(check(changed), {"current": False, "outcome": "unproved"})
