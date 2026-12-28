"""Compiler-derived field moves, constant inputs and all arms of a Rust match."""

from copy import deepcopy
from pathlib import Path
import subprocess
import tempfile
import unittest

from cpp_contracts.rust_frontend.coverage import PINNED_NIGHTLY, inventory_workspace
from cpp_contracts.rust_frontend.structured import RustExtractionError, obligation, structured_plan
from cpp_contracts.verification.structured import RULES, _generate, verify_structured
from cpp_contracts.verification.trace import TransferFailure
from cpp_contracts.verification.transfer import certificate_digest, check_certificate
from tests.test_rust_source_proofs import ROOT, TOOLS

SOURCE = """
pub struct Pair(pub u32, pub u32);
pub struct Bound(pub i64);
impl Bound { pub const LOW: Self = Self(i64::MIN); }
pub const MASK: u8 = 4;
#[repr(u8)]
pub enum Opcode { Read = 7, Write = 13 }
pub const READ: Opcode = Opcode::Read;
pub enum Input { Error(u32), Empty, Value(u32) }
pub enum Good { Empty, Value(u32) }
pub fn separate(input: Input) -> Result<Good, u32> {
    let good = match input {
        Input::Error(e) => return Err(e),
        Input::Empty => Good::Empty,
        Input::Value(v) => Good::Value(v),
    };
    Ok(good)
}
pub fn value(input: &Input) -> Option<u32> {
    match input { Input::Value(v) => Some(*v), _ => None }
}
pub fn other(input: Input) -> u32 {
    match input { Input::Value(v) => v, _ => panic!() }
}
"""

LAWS = {
    "demo::Bound::LOW": dict(kind="field", type="Bound", variant="Bound", field="i64", bits=1 << 63),
    "demo::MASK": dict(kind="integer", type="u8", bits=4),
    "demo::READ": dict(kind="discriminant", type="Opcode", variant="Read", bits=7),
    "demo::separate": dict(kind="separate", input="demo::Input", error="Error", success="Good"),
    "demo::value": dict(kind="project", input="demo::Input", variant="Value", field="0", borrow=False),
}


class StructuredTests(unittest.TestCase):
    @staticmethod
    def capture(root, source):
        (root / "Cargo.toml").write_text('[package]\nname="demo"\nversion="0.1.0"\nedition="2021"\n')
        (root / "src").mkdir()
        (root / "src/lib.rs").write_text(source)
        subprocess.run(["cargo", "+" + PINNED_NIGHTLY, "generate-lockfile", "--offline"], cwd=root, check=True)
        return inventory_workspace(root / "Cargo.toml", packages=["demo"])["profiles"]

    @classmethod
    def setUpClass(cls):
        with tempfile.TemporaryDirectory() as directory:
            cls.profiles = cls.capture(Path(directory), SOURCE)

    def test_compiled_mutations_fail_at_the_changed_definition(self):
        changed = (SOURCE.replace("Opcode::Read;", "Opcode::Write;")
                   .replace("Self(i64::MIN)", "Self(i64::MAX)")
                   .replace("return Err(e)", "return Ok(Good::Value(e))"))
        with tempfile.TemporaryDirectory() as directory:
            for profile in self.capture(Path(directory), changed):
                for name, reason in (("READ", "wrong constant constructor"), ("Bound::LOW", "wrong constant bits"),
                                     ("separate", "wrong result for Error")):
                    key, = [k for k, r in profile["definitions"].items() if r["name"] == "demo::" + name]
                    with self.assertRaisesRegex(RustExtractionError, name + ".*" + key + ".*" + reason):
                        obligation(key, profile["definitions"][key], LAWS["demo::" + name])

    def definition(self, name):
        (key, row), = [(k, r) for k, r in self.profiles[0]["definitions"].items() if r["name"] == name]
        return key, deepcopy(row)

    def test_complete_profiles(self):
        for profile in self.profiles:
            plan = structured_plan(profile, LAWS)
            laws = {claim["name"]: claim["proof"] for claim in plan["claims"].values()}
            self.assertEqual(set(laws), LAWS.keys() | {"demo::Pair", "demo::Bound", "demo::Input::Error",
                                                      "demo::Input::Value", "demo::Good::Value"})
            self.assertEqual(laws["demo::Pair"]["moves"], [1, 2])
            self.assertEqual([a["actual"][0] for a in laws["demo::separate"]["arms"]], ["Err", "Ok", "Ok"])
            self.assertIsNone(self.definition("demo::Input::Empty")[1]["structured"])
            self.assertIsNone(self.definition("demo::other")[1]["structured"])

    def test_same_type_reordering_and_wrong_variant(self):
        key, row = self.definition("demo::Pair")
        row["structured"]["body"]["moves"].reverse()
        with self.assertRaisesRegex(RustExtractionError, "field move order"):
            obligation(key, row, {"kind": "constructor"})
        key, row = self.definition("demo::Input::Value")
        row["structured"]["body"]["aggregate"] = self.definition(
            "demo::Input::Error")[1]["structured"]["body"]["aggregate"]
        with self.assertRaisesRegex(RustExtractionError, "wrong aggregate variant"):
            obligation(key, row, {"kind": "constructor"})

    def test_provenance_type_and_active_branch(self):
        key, row = self.definition("demo::value")
        with self.assertRaisesRegex(RustExtractionError, "mismatched"):
            obligation("different", row, LAWS[row["name"]])
        graph = row["structured"]["body"]["graph"]
        graph["types"][3] = "&u64"
        with self.assertRaisesRegex(RustExtractionError, "assignment type"):
            obligation(key, row, LAWS[row["name"]])
        key, row = self.definition("demo::value")
        first = row["structured"]["body"]["graph"]["blocks"][0]
        first["cases"][0]["value"] = 0
        with self.assertRaisesRegex(RustExtractionError, "inactive variant"):
            obligation(key, row, LAWS[row["name"]])

    def test_redirect_error_to_success_and_reject_cleanup(self):
        key, row = self.definition("demo::separate")
        graph = row["structured"]["body"]["graph"]
        first = graph["blocks"][0]
        first["cases"][0]["target"] = first["successors"][0] = first["cases"][1]["target"]
        with self.assertRaisesRegex(RustExtractionError, "wrong result for Error"):
            obligation(key, row, LAWS[row["name"]])
        first["cleanup"] = True
        with self.assertRaisesRegex(RustExtractionError, "cleanup"):
            obligation(key, row, LAWS[row["name"]])

    def test_changed_constant_operand_and_missing_selection(self):
        key, row = self.definition("demo::Bound::LOW")
        block, = row["structured"]["body"]["graph"]["blocks"]
        block["statements"][0]["value"]["fields"][0]["bits"] -= 1
        with self.assertRaisesRegex(RustExtractionError, "wrong constant bits"):
            obligation(key, row, LAWS[row["name"]])
        with self.assertRaisesRegex(RustExtractionError, "missing structured laws"):
            structured_plan(self.profiles[0], {"unknown": LAWS["demo::value"]})

    @unittest.skipUnless(TOOLS.antt.is_file() and TOOLS.antt_core.is_file(), "requires pinned proof image")
    def test_positive_kernels_and_false_move_equation(self):
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory)
            lock = ROOT / "environment/toolchain.lock.json"
            for profile in self.profiles:
                root = output / profile["id"]
                result = verify_structured(profile, LAWS, lock, root, TOOLS)
                self.assertEqual(set(result["kernels"]), {"new", "proved"})
                self.assertEqual(len(result["claims"]), len(set(result["claims"].values())))
                certificate_digest(root, result, "structured")

            plan = deepcopy(structured_plan(self.profiles[0], LAWS))
            pair, = [c for c in plan["claims"].values() if c["name"] == "demo::Pair"]
            pair["proof"]["moves"].reverse()
            source, names = _generate(plan, "bad")
            root = output / "negative"
            root.mkdir()
            (root / "spec.json").write_text("{}")
            with self.assertRaises(TransferFailure) as failure:
                check_certificate({"kernels": {}}, root, TOOLS, "bad", source, project="structured", modules=[RULES])
            self.assertEqual(failure.exception.stage, "elaboration")
            log = (root / "antt.log").read_text()
            self.assertIn("TypeMismatch", log)
            self.assertIn(names[self.definition("demo::Pair")[0]].split(".")[-1], log)
