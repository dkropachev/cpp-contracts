from copy import deepcopy
import unittest

from cpp_contracts.executable.codegen.actions import BackendError
from cpp_contracts.executable.codegen.runtime import runtime_roots


def example(module):
    public = {"module.@generated": "def", "Matches": "record", "loaded": "sealed"}
    symbols = [{"name": name, "kind": "record" if kind == "record" else "def",
                "private": False, "axiom": False, "kernel": {kind: module + "." + name}}
               for name, kind in public.items()]
    symbols.append({"name": "Matches.byte", "scope_name": "byte", "private": False, "axiom": False,
                    "kernel": {"fieldfn": module + ".Matches.byte"},
                    "kind": {"field": 1, "index": 0, "pub": True}})
    exports = [{"global": i, "pub": True, "spelling": name} for i, name in enumerate(public)]
    return ({"module": module, "all_actual_InterfaceJSON": {"exports": exports, "globals": symbols}},
            {"public": public, "fields": {"Matches": ["byte"]}})


class RuntimeExports(unittest.TestCase):
    def setUp(self):
        self.view, spec = example("A")
        self.expected = {"A": spec}

    def test_projections_belong_to_their_parent(self):
        self.assertEqual(runtime_roots([self.view], self.expected), ["A.loaded"])
        for change in [{"field": 2}, {"field": True}, {"index": 1}, {"index": False}, {"pub": False}]:
            with self.subTest(change=change), self.assertRaises(BackendError):
                view = deepcopy(self.view)
                view["all_actual_InterfaceJSON"]["globals"][-1]["kind"].update(change)
                runtime_roots([view], self.expected)

    def test_missing_duplicate_and_rebound_projection(self):
        for operation in ("drop", "repeat", "other", "flatten"):
            view = deepcopy(self.view)
            interface = view["all_actual_InterfaceJSON"]
            symbols = interface["globals"]
            if operation == "drop":
                symbols.pop()
            elif operation == "repeat":
                symbols.append(symbols[-1])
            elif operation == "flatten":
                interface["exports"].append({"global": 3, "pub": True, "spelling": "Matches.byte"})
            else:
                symbols[-1]["kernel"]["fieldfn"] = "B.Matches.byte"
            with self.subTest(operation=operation), self.assertRaises(BackendError):
                runtime_roots([view], self.expected)

    def test_independent_public_contract(self):
        for change in [{"axiom": True}, {"private": True}, {"kernel": {"def": "A.loaded"}},
                       {"kernel": {"sealed": "B.loaded"}}, {"kernel": {"unadmitted": True}}]:
            view = deepcopy(self.view)
            view["all_actual_InterfaceJSON"]["globals"][2].update(change)
            with self.subTest(change=change), self.assertRaises(BackendError):
                runtime_roots([view], self.expected)

    def test_modules_and_local_name_collisions(self):
        other, spec = example("B")
        expected = {**self.expected, "B": spec}
        self.assertEqual(runtime_roots([self.view, other], expected), ["A.loaded", "B.loaded"])
        for views in ([self.view], [other, other], [other, example("C")[0]]):
            with self.assertRaises(BackendError):
                runtime_roots(views, expected)

    def test_invalid_global_indices(self):
        for index in (-1, 10, False, 2):
            view = deepcopy(self.view)
            view["all_actual_InterfaceJSON"]["exports"][0]["global"] = index
            with self.subTest(index=index), self.assertRaises(BackendError):
                runtime_roots([view], self.expected)
