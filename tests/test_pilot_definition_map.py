import unittest

from cpp_contracts.executable.pilot.scope import Target, VerificationError, _map


def definition(identity, references=(), calls=()):
    return {"id": identity, "source_references": [{"id": key} for key in references],
            "dependencies": [{"target": key, "used_as_axiom": False} for key in calls]}


class PilotDefinitionMap(unittest.TestCase):
    def setUp(self):
        self.profile = {"id": "dev", "status": "extracted",
                        "functions": [definition("clang:entry", ["support"], ["implicit"])],
                        "supporting_definitions": [definition("support", ["unselected"])],
                        "native_supporting_definitions": [
                            definition("implicit", ["nested"], ["external"]),
                            definition("nested", ["clang:entry"]), definition("unused")]}

    def scope(self):
        return _map({"profiles": [self.profile]}, {("dev", "clang:entry"): {}},
                    Target("dev", "clang:entry", "stateful-pilot"))

    def test_mixed_cycle_and_missing_edges(self):
        report = self.scope()
        ids = [item["id"] for item in report["observed_definitions"]]
        self.assertCountEqual(ids, ["clang:entry", "support", "implicit", "nested"])
        self.assertEqual(report["unselected_references"], [{"id": "unselected"}])
        self.assertEqual(report["unresolved_dependencies"], [
            {"caller": "implicit", "dependency": {"target": "external", "used_as_axiom": False}}])
        self.assertEqual(report["executable_outcome"], "unproved")

    def test_duplicate_identity_cannot_replace_selected_definition(self):
        self.profile["native_supporting_definitions"].append(definition("clang:entry"))
        with self.assertRaisesRegex(VerificationError, "ambiguous"):
            self.scope()

    def test_absent_native_support_stays_unresolved(self):
        del self.profile["native_supporting_definitions"]
        self.assertEqual(self.scope()["unresolved_dependencies"][0]["dependency"]["target"], "implicit")
