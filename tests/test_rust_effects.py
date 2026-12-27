"""Trace integer and promoted origins in compiler-selected MIR."""
from pathlib import Path
import tempfile
import unittest

from cpp_contracts.rust_frontend import extract_rust_shared_input
from cpp_contracts.rust_frontend.effects import at, trace_effects
from tests.test_rust_integers import make_workspace


class EffectTests(unittest.TestCase):
    def graph(self, source):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            manifest = make_workspace(root)
            (root / 'src/lib.rs').write_text(source)
            bundle = extract_rust_shared_input(manifest, package="machine_widths",
                                               include_uncontracted=True, target_dir=root / "target")
            unit, = bundle["profiles"][0]["units"]
            return unit["source_receipt"]

    def test_signed_patterns_and_default(self):
        graph = self.graph("""
pub fn code(x: i16) -> Result<u16, i32> {
    match x {
        -2 => Ok(65535),
        -1 => Err(-1),
        _ => Err(-2),
    }
}
""")["effects"]
        paths = trace_effects(graph, stop_at_backedge=True)["paths"]
        self.assertEqual(len(paths), 3)
        self.assertEqual({p["events"][0][2]: p["events"][-1][1][-1] for p in paths}, {
            ("i16", -2): ("u16", 65535), ("i16", -1): ("i32", -1),
            ("otherwise", "i16", (-2, -1)): ("i32", -2),
        })
        block, = [b for b in graph["blocks"] if b["kind"] == "switch"]
        block["integer"]["width"] = 32
        self.assertEqual(trace_effects(graph)["status"], "unsupported")
        block["integer"]["width"] = 16
        block["cases"][0]["value"] = 65536
        self.assertEqual(trace_effects(graph)["status"], "unsupported")
        block["cases"][0]["value"] = block["cases"][1]["value"]
        self.assertEqual(trace_effects(graph)["status"], "unsupported")

    def test_promoted_closure_and_signed_predicate(self):
        receipt = self.graph("""
pub fn test(n: i32) -> Result<bool, ()> {
    (|x: i32| Ok(x < -10))(n)
}
""")
        graph = receipt["effects"]
        child, = graph["closures"]
        parent, = trace_effects(graph)["paths"]
        origin = ("promoted", receipt["def_hash"], 0, child["def_path"])
        self.assertEqual(parent["events"][0][3:], (("ref", at(origin, "*")), ("tuple", ("arg", 1))))
        path, = trace_effects(child["effects"])["paths"]
        self.assertEqual(path["events"][-1][1][-1], ("Lt", "i32", ("arg", 2), ("i32", -10)))

    def test_struct_result_and_unsigned_arithmetic(self):
        receipt = self.graph("""
pub struct Run(usize);
pub fn run(n: usize) -> Run { Run(if n >= 3 { n * 2 } else { 0 }) }
""")
        paths = trace_effects(receipt["effects"])["paths"]
        self.assertEqual(len(paths), 2)
        yes, = [p for p in paths if p["events"][0][2]]
        test, check, returned = yes["events"]
        self.assertEqual(test, ("branch", ("Ge", ("arg", 1), ("usize", 3)), True))
        product = ("MulWithOverflow", ("arg", 1), ("usize", 2))
        self.assertEqual(check, ("assert", at(product, 1), False))
        self.assertEqual(returned, ("return", ("construct", "Run", "Run", at(product, 0))))
