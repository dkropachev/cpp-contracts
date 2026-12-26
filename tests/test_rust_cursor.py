"""The byte cursor must retain both the returned prefix and suffix origin."""

from copy import deepcopy
from pathlib import Path
import tempfile
import unittest

from cpp_contracts.rust_frontend import extract_rust_shared_input
from cpp_contracts.shared.schema import SharedSchemaError, unit_fingerprint, validate_unit
from cpp_contracts.shared.scalar import generate_from_unit, generate_counterexample_from_unit

from tests.test_rust_integers import make_workspace

FUNCTION = """
#[contract(modifies(buf), ensures(result == (count <= old(buf.len))
    && buf.len == if result { old(buf.len) - count } else { old(buf.len) }))]
pub fn prefix<'a>(count: usize, buf: &mut &'a [u8]) -> Result<&'a [u8], Short> {
    if buf.len() < count {
        return Err(Short(count, buf.len()));
    }
    let (head, tail) = buf.split_at(count);
    *buf = tail;
    Ok(head)
}
"""
SOURCE = ("pub struct Short(pub usize, pub usize);\n" + FUNCTION
          + FUNCTION.replace("fn prefix", "fn skipped").replace("*buf = tail;", "")
          + FUNCTION.replace("fn prefix", "fn exact").replace("< count", "<= count"))
WRONG_BORROW = FUNCTION[FUNCTION.index("pub fn"):].replace("fn prefix", "fn suffix").replace("Ok(head)", "Ok(tail)")


class CursorTests(unittest.TestCase):
    def test_return_origin_lifetime_and_cursor_are_checked(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            manifest = make_workspace(root)
            (root / "src/lib.rs").write_text("use cpp_contracts_macros::contract;\n" + SOURCE + WRONG_BORROW)
            data = extract_rust_shared_input(manifest, package="machine_widths", include_uncontracted=True,
                                             target_dir=root / "target")
            units = {u["qualified_name"].split("::")[-1]: u for u in data["profiles"][0]["units"]}
            unit = units["prefix"]
            receipt = unit["source_receipt"]
            self.assertTrue(receipt["cursor_split"]["else"]["consumed"])
            self.assertFalse(units["skipped"]["source_receipt"]["cursor_split"]["else"]["consumed"])
            self.assertEqual(units["suffix"]["extraction_status"], "unsupported")
            self.assertEqual(unit["parameters"][1]["name"], "buf.len")
            generate_from_unit(unit, root / "project", root, root)
            code = (root / "project/src/main.rt").read_text()
            self.assertIn("verified_state_0", code)
            self.assertIn("if (p0 <= p1)", code)
            with self.assertRaisesRegex(ValueError, "does not inhabit"):
                generate_counterexample_from_unit(unit, root / "project",
                                                  [0, 1 << (receipt["pointer_width"] - 1)], root)
            bad = deepcopy(unit)
            bad["source_receipt"]["cursor_split"]["else"]["split"] = False
            bad["unit_fingerprint"] = unit_fingerprint(bad)
            with self.assertRaisesRegex(SharedSchemaError, "prefix or suffix"):
                validate_unit(bad)
