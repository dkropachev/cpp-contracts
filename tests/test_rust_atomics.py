"""The compiler identifies the atomic event, receiver and constant ordering."""

from copy import deepcopy
from pathlib import Path
import tempfile
import unittest

from cpp_contracts.rust_frontend import extract_rust_shared_input
from cpp_contracts.shared.scalar import generate_from_unit, SharedUnsupported
from cpp_contracts.shared.schema import SharedSchemaError, validate_unit, unit_fingerprint
from tests.test_rust_integers import make_workspace

SOURCE = """
use cpp_contracts_macros::contract;
use std::sync::atomic::{AtomicU64, Ordering};

#[contract(ordering(Acquire), modifies(word), ensures(result == old(word) && word == (old(word) | mask) && (word & mask) == mask))]
pub fn claim(word: &AtomicU64, mask: u64) -> u64 { word.fetch_or(mask, Ordering::Acquire) }

#[contract(ordering(Release), modifies(word), ensures(result == old(word) && word == (old(word) & mask)))]
pub fn clear(word: &AtomicU64, mask: u64) -> u64 { word.fetch_and(mask, Ordering::Release) }

#[contract(ordering(Relaxed), ensures(result == word))]
pub fn observe(word: &AtomicU64) -> u64 { word.load(Ordering::Relaxed) }

#[contract(ordering(Acquire), modifies(word), ensures(result == old(word) && word == (old(word) | mask) && (word & mask) == mask))]
pub fn relaxed(word: &AtomicU64, mask: u64) -> u64 { word.fetch_or(mask, Ordering::Relaxed) }

#[contract(ordering(Release), modifies(word), ensures(result == old(word) && word == (old(word) & mask)))]
pub fn toggle(word: &AtomicU64, mask: u64) -> u64 { word.fetch_xor(mask, Ordering::Release) }
"""

UNSUPPORTED = """
#[contract(ensures(result == word))]
pub fn implicit(word: &AtomicU64) -> u64 { word.load(Ordering::Relaxed) }

#[contract(ordering(Relaxed), ensures(result == word))]
pub fn repeated(word: &AtomicU64) -> u64 {
    let _ = word.load(Ordering::Relaxed);
    word.load(Ordering::Relaxed)
}

#[contract(ordering(Relaxed), ensures(result == word))]
pub fn scalar(word: u64) -> u64 { word }
"""


class AtomicTests(unittest.TestCase):
    def test_single_linearization_point(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            manifest = make_workspace(root)
            (root / "src/lib.rs").write_text(SOURCE + UNSUPPORTED)
            bundle = extract_rust_shared_input(manifest, package="machine_widths", target_dir=root / "target")
            units = {u["qualified_name"].split("::")[-1]: u for u in bundle["profiles"][0]["units"]}
            for name in ("claim", "clear", "observe", "relaxed", "toggle"):
                unit = units[name]
                generate_from_unit(unit, root / name, root, root)
                receipt = unit["source_receipt"]
                self.assertEqual(receipt["atomic_event"]["parameter"], "p0")
                self.assertEqual(receipt["mutable_parameters"], [] if name == "observe" else ["p0"])
            event = units["relaxed"]["source_receipt"]["atomic_event"]
            self.assertEqual(event["ordering"], "Relaxed")
            self.assertEqual(units["relaxed"]["contract"]["models"]["atomic_ordering"], "Acquire")
            self.assertEqual(units["toggle"]["source_receipt"]["atomic_event"]["operation"], "fetch_xor")
            for name in ("implicit", "repeated", "scalar"):
                with self.assertRaises(SharedUnsupported):
                    generate_from_unit(units[name], root / name, root, root)
            malformed = deepcopy(units["observe"])
            malformed["source_receipt"]["atomic_event"]["ordering"] = "Release"
            malformed["unit_fingerprint"] = unit_fingerprint(malformed)
            with self.assertRaisesRegex(SharedSchemaError, "atomic operation"):
                validate_unit(malformed)
