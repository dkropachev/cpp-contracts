"""Receipt representation checks; no frontend or proof tool runs."""
import copy
import json
from pathlib import Path
import tempfile
import unittest

from cpp_contracts.preservation.receipts import require_same_strategy_receipt


class StrategyReceiptTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.receipt = Path(temporary.name) / "strategy-before.json"
        self.identity = {
            "external_assumptions": ("allocation", "unwinding", "ast-model"),
            "implementation_source": {"class": "Installed", "sha256": "source"},
            "implementation": {
                "fingerprint": "complete",
                "delegate": {"component_adapter": {"operations": ("Expr", "Code", "run")}},
                "source_request": ["source", "compdb", "profiles", "lock"],
                "options": {"selected_profiles": ["c++23-dev"], "parse_excluded": False},
            },
        }
        self.receipt.write_text(json.dumps(self.identity))

    def test_nested_tuples_match_without_changing_in_process_identity(self):
        original = copy.deepcopy(self.identity)
        self.assertNotEqual(self.identity, json.loads(self.receipt.read_text()))
        require_same_strategy_receipt(self.identity, self.receipt)
        self.assertEqual(self.identity, original)
        self.assertIs(type(self.identity["external_assumptions"]), tuple)
        self.assertIs(type(self.identity["implementation"]["delegate"]["component_adapter"]["operations"]), tuple)

    def test_semantic_changes_at_both_original_tuple_paths_and_other_fields_refused(self):
        paths = (
            ("external_assumptions", 1),
            ("implementation_source", "sha256"),
            ("implementation", "fingerprint"),
            ("implementation", "delegate", "component_adapter", "operations", 1),
            ("implementation", "source_request", 0),
            ("implementation", "options", "selected_profiles", 0),
        )
        for path in paths:
            changed = json.loads(json.dumps(self.identity))
            item = changed
            for key in path[:-1]:
                item = item[key]
            item[path[-1]] = "different"
            self.receipt.write_text(json.dumps(changed))
            with self.subTest(path=path), self.assertRaisesRegex(ValueError, "complete serialized"):
                require_same_strategy_receipt(self.identity, self.receipt)

    def test_extra_or_missing_receipt_field_refused(self):
        for mutation in ("extra", "missing"):
            changed = json.loads(json.dumps(self.identity))
            if mutation == "extra":
                changed["new_semantic_field"] = "different"
            else:
                del changed["implementation"]["options"]
            self.receipt.write_text(json.dumps(changed))
            with self.subTest(mutation=mutation), self.assertRaises(ValueError):
                require_same_strategy_receipt(self.identity, self.receipt)

    def test_boolean_cannot_be_replaced_by_equal_python_integer(self):
        changed = json.loads(json.dumps(self.identity))
        changed["implementation"]["options"]["parse_excluded"] = 0
        self.receipt.write_text(json.dumps(changed))
        self.assertEqual(changed["implementation"]["options"]["parse_excluded"], False)
        with self.assertRaises(ValueError):
            require_same_strategy_receipt(self.identity, self.receipt)

    def test_object_key_order_is_irrelevant(self):
        self.receipt.write_text(json.dumps(self.identity, sort_keys=True))
        require_same_strategy_receipt(self.identity, self.receipt)

    def test_invalid_json_or_nonserializable_identity_refused(self):
        with self.assertRaises(TypeError):
            require_same_strategy_receipt({"unexpected": object()}, self.receipt)
        self.receipt.write_text("not JSON")
        with self.assertRaises(json.JSONDecodeError):
            require_same_strategy_receipt(self.identity, self.receipt)

    def test_nonfinite_identity_refused(self):
        for value in (float("nan"), float("inf"), float("-inf")):
            with self.subTest(value=value), self.assertRaises(ValueError):
                require_same_strategy_receipt({"unexpected": value}, self.receipt)


if __name__ == "__main__":
    unittest.main()
