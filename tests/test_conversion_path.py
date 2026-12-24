"""Real Clang projection of an inherited conversion. No external libraries."""

import copy
import json
import os
from pathlib import Path
import tempfile
import unittest

from cpp_contracts.inventory.extract import digest
from cpp_contracts.ir.schema import IRError
from cpp_contracts.lifetime import extract_lifetime
from cpp_contracts.lifetime.algebra import Reify
from cpp_contracts.lifetime.projected_getter import validate_use
from cpp_contracts.lifetime.rattle import Emit
from cpp_contracts.lifetime.schema import validate_type

ENV = Path(os.environ.get("CPP_CONTRACTS_ENVIRONMENT", Path(__file__).parents[1] / "environment"))

SOURCE = """
struct Flag { unsigned long value; bool live; };
struct Layer : Flag {};
struct Payload : Layer {};
struct Base {
    Payload payload;
    bool active() const noexcept { return payload.live; }
    bool negated() const noexcept { return !payload.live; }
    virtual bool dispatch() const noexcept { return payload.live; }
};
struct State : Base { explicit operator bool() const noexcept { return this->active(); } };
struct Wrong : Base { explicit operator bool() const noexcept { return this->negated(); } };
struct Virtual : Base { explicit operator bool() const noexcept { return this->dispatch(); } };
struct Shared : virtual Base { explicit operator bool() const noexcept { return this->active(); } };
struct Owner {
    virtual ~Owner() {}
    State state;
    mutable State mutable_state;
    Wrong wrong;
    Virtual dynamic;
    Shared shared;
    bool read() const noexcept { return bool(state); }
    bool modified() const noexcept { return bool(mutable_state); }
    bool indirect() const noexcept { return bool(wrong); }
    bool virtual_call() const noexcept { return bool(dynamic); }
    bool virtual_base() const noexcept { return bool(shared); }
    bool other(const Owner& x) const noexcept { return bool(x.state); }
    bool effect() const noexcept { ++mutable_state.payload.value; return bool(state); }
    bool flip() const noexcept { return !bool(state); }
};
"""


class ConversionTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        root = Path(tmp.name)
        (root / "src").mkdir()
        (root / "src/unit.cc").write_text(SOURCE)
        db = root / "compile_commands.json"
        db.write_text(json.dumps([dict(directory=str(root), file="src/unit.cc",
                                       arguments=["clang++", "-c", "src/unit.cc"])]))
        cls.ir = extract_lifetime(root, db, ENV / "profiles.json", ENV / "toolchain.lock.json",
                                  include_prefixes=["src"], selected_profiles=["c++23-dev"])
        profile, = [p for p in cls.ir["profiles"] if p["id"] == "c++23-dev"]
        cls.profile = profile["id"]
        cls.functions = {f["qualified_name"]: f for f in profile["functions"]}
        cls.read = cls.functions["Owner::read"]

    def test_capture(self):
        self.assertEqual(self.read["closure_status"], "extracted", self.read["unsupported"])
        record = self.read["parameters"][0]["type"]["referent"]
        capture = record["borrowed_getter"]["conversion"]
        self.assertEqual(record["fields"], [])
        self.assertEqual([e["kind"] for e in capture["path"]], ["field", "base", "field", "base", "base", "field"])
        self.assertEqual(capture["path"][-1]["usr"], "c:@S@Flag@FI@live")
        self.assertEqual(len(capture["definitions"]), 3)

    def test_unsupported(self):
        for name in ("modified", "indirect", "virtual_call", "virtual_base", "other", "effect", "flip"):
            with self.subTest(name=name):
                self.assertEqual(self.functions["Owner::" + name]["extraction_status"], "unsupported")

    def test_projection_has_separate_subobject_states(self):
        model = Reify(self.ir, self.profile, self.read["id"])
        target = Emit(self.ir, self.profile, self.read["id"], {})
        self.assertEqual(model.inputs, target.inputs)
        self.assertEqual(model.origins, target.origins)
        self.assertEqual(model.next_address, 36)
        self.assertEqual(model.next_address, target.address)
        self.assertEqual([i["kind"] for i in model.inputs[0:28:4]], ["entry-state"] * 6 + ["entry-value"])
        self.assertEqual(model.inputs[24]["type"]["kind"], "bool")
        self.assertIn("pub fn verified", target.render())
        self.assertFalse(model.entry_analysis["source_acceptance"])
        self.assertIn("nonvirtual-subobject-path", [x["kind"] for x in model.entry_analysis["unresolved_obligations"]])

    def test_path_is_bound_to_method_and_layout(self):
        record = copy.deepcopy(self.read["parameters"][0]["type"]["referent"])
        with self.assertRaises(IRError):
            validate_use(dict(self.read, id="other"), record)
        view = record["borrowed_getter"]
        view["conversion"]["path"][-1]["offset_bits"] += 8
        view["fingerprint"] = digest({k: v for k, v in view.items() if k != "fingerprint"})
        with self.assertRaises(IRError):
            validate_type(record)

    def test_emitted_body_checks_every_level(self):
        from cpp_contracts.lifetime.target import Parser, execute

        target = Emit(self.ir, self.profile, self.read["id"], {})
        text = target.render()
        start = text.index("\n{\nlet mut m0")
        block = Parser(text[start:text.index("\n}\n\n#[total]", start) + 2].strip()).block()
        inputs = {"cell_index": ("num", 0)}
        for i, item in enumerate(target.inputs):
            if item["type"]["kind"] == "bool" and item["kind"] != "proof-observation-selector":
                inputs[f"p{i}"] = ("bool", True)
            else:
                inputs[f"p{i}"] = ("num", 2 if item["kind"] == "entry-state" else 0)
        for flag in (True, False):
            inputs["p24"] = ("bool", flag)
            result = execute(block, inputs, {})
            self.assertEqual(result["$result"], ("num", 1))
            self.assertEqual(result["m1"], ("num", int(flag)))
            self.assertEqual(result["m32"], result["m1"])
        for i, item in enumerate(target.inputs[:28]):
            if item["kind"] == "entry-value":
                continue
            for bad in ([0, 1, 3, 4] if item["kind"] == "entry-state" else [False]):
                with self.subTest(index=i, value=bad):
                    key = f"p{i}"
                    damaged = {**inputs, key: (inputs[key][0], bad)}
                    self.assertEqual(execute(block, damaged, {})["$result"], ("num", 4))
