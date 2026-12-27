"""Source-to-MIR checks at rustc's drop-elaborated stage."""

import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from cpp_contracts.rust_frontend import extract_rust_shared_input
from cpp_contracts.rust_frontend.preservation import STAGE, derive_preservation
from cpp_contracts.verification.preservation import verify_preservation
from tests.test_rust_integers import make_workspace
from tests.test_rust_source_proofs import ROOT, TOOLS

LOCK = ROOT / "environment/toolchain.lock.json"
SOURCE = """use cpp_contracts_macros::contract;

#[contract(ensures(result == if x == 0 { 1 } else { x }))]
pub fn floor(x: u64) -> u64 { if x == 0 { 1 } else { x } }

#[contract(ensures(result == x.wrapping_add(42)))]
pub fn wrap(x: u64) -> u64 { x.wrapping_add(42) }

#[contract(ensures(result == x))]
pub fn widen(x: i8) -> i128 { x as i128 }

#[contract(requires(x < 127), ensures(result == x + 1))]
pub fn inc(x: i8) -> i8 { x + 1 }

#[contract(ensures(result == if x == 0 { 1 } else { x }))]
pub fn caller(x: u64) -> u64 { floor(x) }

#[contract(modifies(x), ensures(result == old(x) && x == 7))]
pub fn store(x: &mut u8) -> u8 { let before = *x; *x = 3; *x = 7; before }

#[contract(requires(x < 255), ensures(result == if x == 0 { 0 } else { x + 1 }))]
pub fn boxed(x: u8) -> u8 {
    let _first = Box::new(x);
    if x == 0 { return 0; }
    let _second = Box::new(7u8);
    x.checked_add(1).unwrap()
}

// The postcondition deliberately leaves the choice of branch open.
#[contract(ensures(result <= 1))]
pub fn weak(x: u8) -> u8 { if x == 0 { 1 } else { 0 } }
"""
ROOTS = ("floor", "wrap", "widen", "inc", "caller", "store", "boxed", "weak")


def qualified(name):
    return "machine_widths::" + name


class Fixture(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)
        self.manifest = make_workspace(self.root)
        self.source = self.root / "src/lib.rs"
        self.source.write_text(SOURCE)

    def selection(self, names=ROOTS, **options):
        return dict(package="machine_widths", roots=list(map(qualified, names)),
                    target_dir=self.root / "target", **options)

    def derive(self, *args, **kwargs):
        return derive_preservation(self.manifest, **self.selection(*args, **kwargs))

    def verify(self, output, *args, expected=None, **kwargs):
        return verify_preservation(self.manifest, LOCK, self.root / output, TOOLS, expected=expected,
                                   **self.selection(*args, **kwargs))


class CaptureTests(Fixture):
    def test_trees_are_independent_and_profile_specific(self):
        dev = self.derive()
        release = self.derive(profile="release")
        self.assertEqual(dev["stage"], STAGE)
        self.assertNotEqual(dev["input"], release["input"])
        for name in ROOTS:
            left, right = [s["claims"][qualified(name)] for s in (dev, release)]
            self.assertEqual(left["inputs"]["source_fingerprint"], right["inputs"]["source_fingerprint"])
            self.assertEqual(left["trees"]["text"], right["trees"]["text"])
            if name != "caller":
                self.assertEqual(left["trees"]["source"], right["trees"]["source"])
        for spec in (dev, release):
            call = spec["claims"][qualified("caller")]["trees"]["source"]["body"]["tail"]
            self.assertEqual(call["def_hash"], spec["claims"][qualified("floor")]["def_hash"])
        self.assertIn("AddWithOverflow", str(dev["claims"][qualified("inc")]["trees"]["mir"]))
        self.assertNotIn("AddWithOverflow", str(release["claims"][qualified("inc")]["trees"]["mir"]))
        claim = dev["claims"][qualified("boxed")]
        self.assertNotIn("destroy", str(claim["source"]))
        self.assertIn("destroy", str(claim["mir"]))
        self.assertIn("sourceExit', 1", str(claim["source"]))
        self.assertIn("mirExit', 1", str(claim["mir"]))
        self.assertIn("invoke", str(dev["claims"][qualified("caller")]["source"]))

    def test_stale_replay_cannot_change_profile_contract_source_or_target(self):
        old = self.derive(["weak"])
        self.assertEqual(self.verify("profile", ["weak"], profile="release", expected=old)["stage"],
                         "correspondence")
        self.assertEqual(self.verify("instance", ["wrap"], expected=old)["stage"], "correspondence")
        for name, source in (("contract", SOURCE.replace("result <= 1", "result <= 2")),
                             ("body", SOURCE.replace("else { 0 }", "else { 1 }"))):
            self.source.write_text(source)
            result = self.verify(name, ["weak"], expected=old)
            self.assertEqual(result["stage"], "correspondence")
            self.assertFalse(result["passed"])

    def test_unsupported_code_and_missing_leaf_block_the_theorem(self):
        self.source.write_text(SOURCE + """
#[contract(ensures(result == x))]
pub fn looped(mut x: u8) -> u8 { while x > 0 { x -= 1; } x }
#[contract(ensures(result == x))]
pub fn unsafe_read(x: u8) -> u8 { unsafe { std::ptr::read(&x) } }
#[contract(ensures(result == x))]
pub fn copies(x: u8) -> u8 { let _v = vec![x]; x }
#[contract(ensures(result == x))]
pub fn identity<T>(x: u8) -> u8 { x }
""")
        for name in ("caller", "looped", "unsafe_read", "copies", "identity", "missing"):
            with self.subTest(name=name):
                result = self.verify(name, [name])
                self.assertEqual(result["status"], "unsupported", result)
                self.assertFalse(result["passed"])
                self.assertEqual(json.loads((self.root / name / "report.json").read_text()), result)
        self.assertEqual(self.verify("empty", [])["status"], "unsupported")
        self.assertEqual(self.verify("invalid", ["inc"], witnesses={qualified("inc"): [256]})["status"],
                         "unsupported")


@unittest.skipUnless(TOOLS.antt.is_file() and TOOLS.antt_core.is_file(), "requires pinned proof image")
class KernelTests(Fixture):
    def test_dev_release_and_panic_abort(self):
        for profile in ("dev", "release"):
            witnesses = {qualified("wrap"): [2**64 - 1], qualified("widen"): [128], qualified("inc"): [126]}
            expected = self.derive(profile=profile, witnesses=witnesses)
            result = self.verify(profile, profile=profile, witnesses=witnesses, expected=expected)
            self.assertTrue(result["passed"], result.get("reason"))
            self.assertEqual(result["source_correspondence"], "checked")
            self.assertEqual(set(result["kernels"]), {"new", "proved"})
            self.assertEqual(set(result["claims"]), set(map(qualified, ROOTS)))
            for claim in result["claims"].values():
                self.assertEqual(len(claim["theorems"]), 4)
        result = self.verify("abort", ["boxed", "inc"], panic="abort")
        self.assertTrue(result["passed"], result.get("reason"))

    def test_unprovable_postcondition_or_empty_domain(self):
        for name, source in (("wrong", SOURCE.replace("x.wrapping_add(42) }", "x.wrapping_add(43) }")),
                             ("empty", SOURCE.replace("ensures(result == x.wrapping", "requires(false), ensures(result == x.wrapping"))):
            self.source.write_text(source)
            result = self.verify(name, ["wrap"])
            self.assertEqual(result["stage"], "elaboration")
            self.assertFalse(result["passed"])

    def test_mir_only_mutations_require_semantic_failure(self):
        def wrong_branch(blocks):
            branch = next(b for b in blocks if b["kind"] == "switch")
            case, = branch["cases"]
            case["target"], branch["otherwise"] = branch["otherwise"], case["target"]

        def skip_cleanup(blocks):
            call = next(b for b in blocks if b.get("callee", "").endswith("::unwrap"))
            drop = blocks[call["on_panic"]]
            self.assertTrue(drop["cleanup"])
            self.assertEqual(drop["kind"], "drop")
            call["on_panic"] = drop["normal"]

        def wrong_store(blocks):
            stmt = next(s for b in blocks for s in b["statements"] if s.get("dest") == [1, "*"])
            self.assertEqual(stmt["value"], {"u8": 3})
            # Alter only the intermediate write. Entry, result and final
            # value remain identical on every input.
            stmt["value"] = {"u8": 6}

        for name, mutate in (("weak", wrong_branch), ("boxed", skip_cleanup), ("store", wrong_store)):
            with self.subTest(name=name):
                def altered(*args, **kwargs):
                    bundle = extract_rust_shared_input(*args, **kwargs)
                    unit = next(u for u in bundle["profiles"][0]["units"] if u["qualified_name"] == qualified(name))
                    mutate(unit["source_receipt"]["preservation"]["mir"]["blocks"])
                    return bundle

                # No stale fingerprint comparison. Generate a new theorem for
                # each broken MIR, retaining the exact HIR and contract.
                with patch("cpp_contracts.rust_frontend.preservation.extract_rust_shared_input", altered):
                    result = self.verify(name, [name])
                self.assertFalse(result["passed"])
                self.assertEqual(result["stage"], "elaboration", result.get("reason"))
                log = (self.root / name / "antt.log").read_text()
                self.assertIn("preserves0", log)
