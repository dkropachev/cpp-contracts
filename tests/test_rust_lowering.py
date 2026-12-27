"""Source-linked obligations on rustc's codegen partitions and inline scopes."""

import json
import os
import unittest
from unittest.mock import patch

from cpp_contracts.rust_frontend import extract_rust_shared_input
from tests.test_rust_preservation import Fixture, ROOTS, SOURCE, TOOLS, qualified

# Keep standalone mono items for the stage comparison. floor still inlines
# into caller. Its function pointer also requires a standalone body.
CASES = SOURCE.replace("pub fn ", "#[inline(never)]\npub fn ").replace(
    "#[inline(never)]\npub fn floor", "pub fn floor"
) + """
#[used]
static KEEP: fn(u64) -> u64 = floor;

#[contract(requires(x < 255), ensures(result == if x == 0 { 0 } else { x + 1 }))]
pub fn partial(x: u8) -> u8 {
    let pair = (Box::new(x), Box::new(4u8));
    let _head = pair.0;
    if x == 0 { return 0; }
    x + 1
}

#[contract(ensures(result == x))]
#[inline(never)]
pub fn dead(x: u8) -> u8 {
    if x == 0 { return 0; }
    if x == 0 { return 7; }
    x
}

#[contract(ensures(result == x.wrapping_add(3)))]
#[inline(never)]
pub fn folded(x: u64) -> u64 {
    let k = 1u64 + 2u64;
    x.wrapping_add(k)
}

#[contract(ensures(result == x.wrapping_add(17)))]
fn embedded(x: u64) -> u64 { x.wrapping_add(17) }

#[inline(never)]
pub fn boundary(x: i64, n: u8) -> u64 { embedded(x as u64) << n }
"""
FUNCTIONS = (*ROOTS, "partial", "dead", "folded", "embedded")


class Lowering(Fixture):
    def setUp(self):
        super().setUp()
        self.source.write_text(CASES)

    def selection(self, names=FUNCTIONS, **options):
        return super().selection(names, codegen=True, **options)

    def mutation(self, name, mutate, output, profile="release"):
        def altered(*args, **kwargs):
            bundle = extract_rust_shared_input(*args, **kwargs)
            unit, = [u for u in bundle["profiles"][0]["units"] if u["qualified_name"] == qualified(name)]
            mutate(unit["source_receipt"]["preservation"])
            return bundle

        with patch("cpp_contracts.rust_frontend.preservation.extract_rust_shared_input", altered):
            result = self.verify(output, [name], profile=profile)
        self.assertFalse(result["passed"])
        return result

    def test_codegen_capture(self):
        dev, release = (self.derive(profile=p) for p in ("dev", "release"))
        for description in (dev, release):
            for claim in description["claims"].values():
                trees = claim["trees"]
                self.assertEqual(trees["mir"]["phase"], "Runtime(PostCleanup)")
                self.assertEqual(trees["optimized"]["phase"], "Runtime(Optimized)")
                self.assertTrue(trees["units"] or trees["sites"])
        self.assertEqual(dev["transformations"]["mir_opt_level"], 1)
        self.assertEqual(release["transformations"]["mir_opt_level"], 2)
        cases = release["claims"]
        self.assertIn(cases[qualified("floor")]["def_hash"], cases[qualified("caller")]["trees"]["optimized"]["inlined"])
        self.assertEqual(len(cases[qualified("embedded")]["fragments"]), 1)
        self.assertIn("relocate", str(cases[qualified("partial")]["optimized"]))
        self.assertIn("AddUnchecked", str(cases[qualified("boxed")]["trees"]["optimized"]))
        dead = cases[qualified("dead")]
        self.assertLess(str(dead["optimized"]).count("choose"), str(dead["mir"]).count("choose"))
        self.assertIn({"u64": 3}, cases[qualified("folded")]["trees"]["optimized"]["blocks"][0]
                      ["statements"][-1]["value"]["args"])

    def test_cycles_stages_and_settings_fail_closed(self):
        def cycle(trees):
            branch = trees["optimized"]["blocks"][0]
            self.assertEqual(branch["kind"], "switch")
            branch["otherwise"] = branch["block"]
            branch["successors"][-1] = branch["block"]

        for label, change, reason in (
            ("loop", cycle, "cyclic MIR"),
            ("missing", lambda t: t.pop("optimized"), "missing optimized MIR"),
            ("stage", lambda t: t["optimized"].update(phase=t["mir"]["phase"]), "phase mismatch"),
            ("instance", lambda t: t["optimized"].update(def_hash="other"), "instance"),
            ("partition", lambda t: t.update(units=[]), "no standalone"),
            ("passes", lambda t: t["settings"].update(mir_enable_passes=[["GVN", False]]), "settings"),
        ):
            with self.subTest(label=label):
                result = self.mutation("dead", change, label)
                self.assertEqual(result["status"], "unsupported", result)
                self.assertIn(reason, result["reason"])
        for label, change, reason in (
            ("unresolved", lambda t: t["sites"][0].update(region=None), "unsupported inlined instance"),
            ("duplicate", lambda t: t["sites"].extend(t["sites"]), "duplicated inline sites"),
        ):
            with self.subTest(label=label):
                result = self.mutation("embedded", change, label)
                self.assertEqual(result["status"], "unsupported", result)
                self.assertIn(reason, result["reason"])
        old = self.derive(["inc"], profile="release")
        with patch.dict(os.environ, {"RUSTFLAGS": "-C overflow-checks=yes"}):
            result = self.verify("stale", ["inc"], profile="release", expected=old)
        self.assertEqual(result["stage"], "correspondence")

    @unittest.skipUnless(TOOLS.antt.is_file() and TOOLS.antt_core.is_file(), "requires pinned proof image")
    def test_both_kernels(self):
        for profile in ("dev", "release"):
            report = self.verify(profile, profile=profile)
            self.assertTrue(report["passed"], report.get("reason"))
            self.assertEqual(report["lowering"], "checked")
            self.assertEqual(set(report["kernels"]), {"new", "proved"})
            self.assertEqual(set(report["claims"]), set(map(qualified, FUNCTIONS)))
            spec = json.loads((self.root / profile / "spec.json").read_text())
            for name, claim in report["claims"].items():
                self.assertEqual(len(claim["theorems"]), 8 + 2 * len(spec["claims"][name]["fragments"]))
        report = self.verify("abort", ["boxed", "inc", "partial"], panic="abort")
        self.assertTrue(report["passed"], report.get("reason"))

    @unittest.skipUnless(TOOLS.antt.is_file() and TOOLS.antt_core.is_file(), "requires pinned proof image")
    def test_mutate_only_codegen_input(self):
        def drop(trees):
            blocks = trees["optimized"]["blocks"]
            block = next(b for b in blocks if b["kind"] == "drop" and len(b["place"]) == 2 and not b["cleanup"])
            block.update(kind="goto", successors=[block["normal"]])

        def misfold(trees):
            block, = [b for b in trees["optimized"]["blocks"] if b["kind"] == "assert"]
            block["condition"] = block["expected"]

        def cleanup(trees):
            blocks = trees["optimized"]["blocks"]
            panic, = [b for b in blocks if b.get("callee") == "std::option::unwrap_failed"]
            first = blocks[panic["on_panic"]]
            self.assertTrue(first["cleanup"])
            panic["on_panic"] = first["normal"]
            panic["successors"] = [first["normal"]]

        def swapped(trees):
            layout, = [l for l in trees["optimized"]["layouts"] if l["offsets"] == [0, 8]]
            layout["offsets"].reverse()

        def inlined(trees):
            site, = trees["sites"]
            block, = site["region"]["blocks"]
            statement, = block["statements"]
            statement["value"]["args"][1] = {"u64": 16}

        for label, name, mutate, profile, theorem in (
            ("drop", "partial", drop, "release", "lowers0"),
            ("overflow", "inc", misfold, "dev", "lowers0"),
            ("cleanup", "boxed", cleanup, "release", "lowers0"),
            ("layout", "partial", swapped, "release", "layout0"),
            ("inlined", "embedded", inlined, "release", "inlined0p0"),
        ):
            with self.subTest(label=label):
                result = self.mutation(name, mutate, label, profile)
                self.assertEqual(result.get("stage"), "elaboration", result.get("reason"))
                self.assertIn(theorem, (self.root / label / "antt.log").read_text())
