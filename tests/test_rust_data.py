"""Scalar projections, snapshots and unsupported Rust aliasing boundaries."""

from pathlib import Path
import tempfile
import unittest

from cpp_contracts.rust_frontend import RustContractError, extract_rust_shared_input
from cpp_contracts.shared.scalar import generate_from_unit
from tests.test_rust_integers import make_workspace


class RustDataTests(unittest.TestCase):
    def extract(self, root, source):
        manifest = make_workspace(root)
        (root / "src/lib.rs").write_text("use cpp_contracts_macros::contract;\n" + source)
        profile = extract_rust_shared_input(manifest, package="machine_widths",
                                            include_uncontracted=True)["profiles"][0]
        return {unit["qualified_name"].split("::")[-1]: unit for unit in profile["units"]}

    def test_shared_scalar_and_shared_record_reads_keep_field_identity(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            units = self.extract(root, """
pub struct Pair { pub left: u32, pub right: u32 }
#[contract(ensures(result == pair.right.wrapping_add(delta)))]
pub fn read(pair: &Pair, delta: &u32) -> u32 {
    pair.right.wrapping_add(*delta)
}
""")
            unit = units["read"]
            self.assertEqual([p["name"] for p in unit["parameters"]], ["pair.left", "pair.right", "delta"])
            pair, delta = unit["source_receipt"]["parameter_projections"]
            self.assertTrue(pair["shared"] and pair["record"])
            self.assertTrue(delta["shared"])
            self.assertFalse(delta["record"])
            self.assertEqual(pair["bindings"][1]["name"], "pair.right")
            project = root / "read"
            generate_from_unit(unit, project, root / "rattle", root / "antt")
            self.assertIn("(p1).wrapping_add(p2)", (project / "src/main.rt").read_text())

    def test_owned_field_update_is_path_local_and_preserves_old(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            units = self.extract(root, """
pub struct Pair { pub left: u32, pub right: u32 }
#[contract(ensures(result == if old(pair.left) < pair.right { pair.right } else { old(pair.left) }))]
pub fn larger(mut pair: Pair) -> u32 {
    if pair.left < pair.right { pair.left = pair.right; }
    pair.left
}
""")
            unit = units["larger"]
            self.assertFalse(unit["source_receipt"]["parameter_projections"][0]["shared"])
            project = root / "larger"
            generate_from_unit(unit, project, root / "rattle", root / "antt")
            source = (project / "src/main.rt").read_text()
            self.assertIn("if (p0 < p1)", source)
            self.assertIn("return p1;", source)
            self.assertIn("return p0;", source)

    def test_unmodelled_mutable_references_and_destruction_fail_closed(self):
        with tempfile.TemporaryDirectory() as directory:
            units = self.extract(Path(directory), """
pub struct Owner { pub value: u32 }
impl Drop for Owner { fn drop(&mut self) {} }
pub fn consume(owner: Owner) -> u32 { owner.value }
pub fn store(x: &mut u32) -> u32 { *x = 7; *x }
""")
            for name in ("consume", "store"):
                self.assertEqual(units[name]["extraction_status"], "unsupported")
                self.assertEqual(units[name]["source_receipt"]["parameter_projections"], [])

    def test_unknown_field_is_never_a_fresh_symbol(self):
        with tempfile.TemporaryDirectory() as directory:
            with self.assertRaisesRegex(RustContractError, "pair.typo"):
                self.extract(Path(directory), """
pub struct Pair { pub value: u32 }
#[contract(ensures(result == pair.typo))]
pub fn read(pair: &Pair) -> u32 { pair.value }
""")

    def test_integer_patterns_preserve_negative_discriminants(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            unit = self.extract(root, """
#[contract(ensures(result == if n == -2 { 2 } else { if n == -1 { 1 } else { 0 } }))]
pub fn classify(n: i32) -> u8 {
    match n { -2 => 2, -1 => 1, _ => 0 }
}
""")["classify"]
            project = root / "classify"
            generate_from_unit(unit, project, root / "rattle", root / "antt")
            source = (project / "src/main.rt").read_text()
            self.assertIn("p0 == 4294967294u32", source)
            self.assertIn("p0 == 4294967295u32", source)

    def test_option_result_and_enum_switches_refine_payloads(self):
        from cpp_contracts.shared.scalar import generate_counterexample_from_unit

        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            units = self.extract(root, """
pub enum Decision { Abort, Same, Next }
#[contract(ensures(result == if v.tag == 0 { 0 } else { v.Some }))]
pub fn optional(v: Option<u16>) -> u16 {
    match v { None => 0, Some(x) => x }
}
#[contract(ensures(result == if v.tag == 0 { v.Ok } else { v.Err }))]
pub fn outcome(v: Result<u16, u32>) -> u32 {
    match v { Ok(x) => x as u32, Err(y) => y }
}
#[contract(ensures(result == if v.tag == 0 { 0 } else { 1 }))]
pub fn retry(v: Decision) -> u8 {
    match v { Decision::Abort => 0, _ => 1 }
}
""")
            for name, variants in (("optional", ["None", "Some"]), ("outcome", ["Ok", "Err"]),
                                   ("retry", ["Abort", "Same", "Next"])):
                unit = units[name]
                projection, = unit["source_receipt"]["parameter_projections"]
                self.assertEqual([v["name"] for v in projection["variants"]], variants)
                project = root / name
                generate_from_unit(unit, project, root / "rattle", root / "antt")
                self.assertIn(f"p0 < {len(variants)} →", (project / "antt/src/Lib.antt").read_text())
                invalid = [len(variants)] + [0] * (len(unit["parameters"]) - 1)
                with self.assertRaisesRegex(ValueError, "enum"):
                    generate_counterexample_from_unit(unit, project, invalid, root / "antt")
