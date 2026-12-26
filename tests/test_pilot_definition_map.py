import unittest

from cpp_contracts.executable.pilot.scope import Target, VerificationError, _map


ENTRY_ID = "clang:" + "1" * 64
SUPPORT_ID = "clang:" + "2" * 64
IMPLICIT_ID = "clang:" + "3" * 64
NESTED_ID = "clang:" + "4" * 64
UNUSED_ID = "clang:" + "5" * 64
UNSELECTED_ID = "clang:" + "6" * 64
EXTERNAL_ID = "clang:" + "7" * 64


def definition(identity, references=(), calls=(), *, closure_status=None, used_as_axiom=False,
               unsupported_reasons=()):
    item = {
        "id": identity,
        "source_references": [{"id": key} for key in references],
        "dependencies": [{"target": key, "used_as_axiom": used_as_axiom} for key in calls],
    }
    if closure_status is not None:
        item["closure_status"] = closure_status
    if unsupported_reasons:
        item["unsupported_reasons"] = list(unsupported_reasons)
    return item


class PilotDefinitionMap(unittest.TestCase):
    def setUp(self):
        self.profile = {
            "id": "dev", "status": "extracted",
            "functions": [definition(ENTRY_ID, [SUPPORT_ID], [IMPLICIT_ID], closure_status="extracted")],
            "supporting_definitions": [definition(SUPPORT_ID, [UNSELECTED_ID], closure_status="extracted")],
            "native_supporting_definitions": [
                definition(IMPLICIT_ID, [NESTED_ID], [EXTERNAL_ID], closure_status="extracted"),
                definition(NESTED_ID, [ENTRY_ID], closure_status="extracted"),
                definition(UNUSED_ID, closure_status="extracted"),
            ],
        }

    def scope(self):
        return _map({"profiles": [self.profile]}, {("dev", ENTRY_ID): {}},
                    Target("dev", ENTRY_ID, "stateful-pilot"))

    def test_mixed_cycle_and_missing_edges(self):
        report = self.scope()
        ids = [item["id"] for item in report["observed_definitions"]]
        self.assertCountEqual(ids, [ENTRY_ID, SUPPORT_ID, IMPLICIT_ID, NESTED_ID])
        self.assertEqual(report["unselected_references"], [{"id": UNSELECTED_ID}])
        self.assertEqual(report["unresolved_dependencies"], [
            {"caller": IMPLICIT_ID, "dependency": {"target": EXTERNAL_ID, "used_as_axiom": False}}])
        self.assertFalse(report["closure_complete"])
        self.assertEqual(report["assumed_dependencies"], [])
        self.assertEqual(report["executable_outcome"], "unproved")

    def test_duplicate_identity_cannot_replace_selected_definition(self):
        self.profile["native_supporting_definitions"].append(definition(ENTRY_ID))
        with self.assertRaisesRegex(VerificationError, "ambiguous"):
            self.scope()

    def test_absent_native_support_stays_unresolved(self):
        del self.profile["native_supporting_definitions"]
        report = self.scope()
        self.assertEqual(report["unresolved_dependencies"][0]["dependency"]["target"], IMPLICIT_ID)
        self.assertFalse(report["closure_complete"])

    def test_empty_dependencies_with_unsupported_lowering_is_never_complete(self):
        self.profile["functions"] = [definition(
            ENTRY_ID, closure_status="unsupported", unsupported_reasons=["destructor body missing"]
        )]
        self.profile["supporting_definitions"] = []
        self.profile["native_supporting_definitions"] = []
        report = self.scope()
        self.assertEqual(report["unresolved_dependencies"], [])
        self.assertEqual(report["unselected_references"], [])
        self.assertFalse(report["closure_complete"])
        self.assertEqual(len(report["unsupported_definitions"]), 1)
        self.assertEqual(report["unsupported_definitions"][0]["reasons"], ["destructor body missing"])

    def test_axiom_dependency_is_surfaced_and_prevents_complete_closure(self):
        self.profile["functions"] = [definition(ENTRY_ID, calls=[SUPPORT_ID], closure_status="extracted",
                                                used_as_axiom=True)]
        self.profile["supporting_definitions"] = [definition(SUPPORT_ID, closure_status="extracted")]
        self.profile["native_supporting_definitions"] = []
        report = self.scope()
        self.assertEqual(len(report["assumed_dependencies"]), 1)
        self.assertEqual(report["assumed_dependencies"][0]["caller"], ENTRY_ID)
        self.assertFalse(report["closure_complete"])
