"""MIR ownership transfer, scope cleanup and destructor freshness."""

import tempfile
from pathlib import Path
import unittest

from cpp_contracts.rust_frontend import extract_rust_shared_input
from tests.test_rust_integers import make_workspace


GUARDS = """
pub struct Guard<'a> { flag: &'a mut bool }
impl Drop for Guard<'_> {
    fn drop(&mut self) { *self.flag = false; }
}

#[contract(modifies(flag), ensures(!flag))]
pub fn scoped(flag: &mut bool, early: bool) {
    let owner = Guard { flag };
    if early { return; }
    let _moved = owner;
}

#[contract(modifies(flag), ensures(!flag))]
pub fn explicit(flag: &mut bool) {
    let owner = Guard { flag };
    drop(owner)
}

pub struct Broken<'a> { flag: &'a mut bool }
impl Drop for Broken<'_> {
    fn drop(&mut self) { *self.flag = true; }
}

#[contract(modifies(flag), ensures(!flag))]
pub fn broken_cleanup(flag: &mut bool) {
    let _guard = Broken { flag };
}
"""

REFUSED = """
pub fn leaked(flag: &mut bool) {
    let owner = Guard { flag };
    std::mem::forget(owner);
}
pub struct Panics<'a> { flag: &'a mut bool }
impl Drop for Panics<'_> {
    fn drop(&mut self) { *self.flag = false; panic!(); }
}
pub fn unwind(flag: &mut bool) { let _guard = Panics { flag }; }
"""


class RustOwnershipTests(unittest.TestCase):
    def test_linear_guard_cleanup_and_destructor_change(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            manifest = make_workspace(root)
            source = root / "src/lib.rs"

            def extract(text):
                source.write_text("use cpp_contracts_macros::contract;\n" + text + REFUSED)
                bundle = extract_rust_shared_input(manifest, package="machine_widths",
                                                   include_uncontracted=True, target_dir=root / "target")
                return {u["qualified_name"].split("::")[-1]: u for u in bundle["profiles"][0]["units"]}

            units = extract(GUARDS)
            scoped = units["scoped"]
            cleanups = scoped["source_receipt"]["cleanups"]
            self.assertEqual(sorted(len(c["transfers"]) for c in cleanups), [1, 2])
            self.assertTrue(all(not c["value"] and not c["explicit"] for c in cleanups))
            explicit, = units["explicit"]["source_receipt"]["cleanups"]
            self.assertTrue(explicit["explicit"])
            self.assertEqual(units["leaked"]["extraction_status"], "unsupported")
            self.assertEqual(units["unwind"]["extraction_status"], "unsupported")
            changed = extract(GUARDS.replace("false", "true ", 1))["scoped"]
            self.assertEqual(scoped["freshness"]["source_fingerprint"], changed["freshness"]["source_fingerprint"])
            self.assertNotEqual(scoped["freshness"]["dependency_fingerprint"],
                                changed["freshness"]["dependency_fingerprint"])
            self.assertTrue(all(c["value"] for c in changed["source_receipt"]["cleanups"]))

    def test_closure_calls_keep_their_own_graph_and_captures(self):
        from cpp_contracts.rust_frontend.effects import trace_effects

        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            manifest = make_workspace(root)
            source = root / "src/lib.rs"

            def extract(shift):
                source.write_text("""
pub fn positions(length: usize) -> Vec<usize> {
    (0..length).map(|i| (i + length) << SHIFT).collect()
}
""".replace("SHIFT", shift))
                bundle = extract_rust_shared_input(manifest, package="machine_widths",
                                                   include_uncontracted=True, target_dir=root / "target")
                unit, = bundle["profiles"][0]["units"]
                graph = unit["source_receipt"]["effects"]
                child, = graph["closures"]
                parent, = trace_effects(graph)["paths"]
                self.assertEqual(parent["events"][0][-1],
                                 ("closure", child["def_path"], ("ref", ("arg", 1))))
                path, = trace_effects(child["effects"])["paths"]
                self.assertTrue(path["returned"])
                self.assertEqual(path["events"][-1][1][0], "Shl")
                self.assertEqual(path["events"][-1][1][1][1][0], "AddWithOverflow")
                return trace_effects(graph)["graph_fingerprint"]

            self.assertNotEqual(extract("1u32"), extract("2u32"))
