"""Fresh compiler paths, distinct safety proofs and actual memory-order mutations."""

from pathlib import Path
import shutil
import tempfile
import unittest

from cpp_contracts.rust_frontend import extract_rust_shared_input
from cpp_contracts.rust_frontend.concurrent import derive_concurrency, verify_concurrency
from cpp_contracts.rust_frontend.memory import ATOMIC, ORDER, U64, publication_orders, rmw, scan_words
from cpp_contracts.rust_frontend.refinement import make_obligations
from tests.test_rust_source_proofs import ROOT, TOOLS

FIXTURE = Path(__file__).parent / "fixtures/concurrency"
MUTATIONS = {
    "duplicate claim": (" & 1 == 0", "; true"),
    "early clear": ("= true;\n        false", "= true;\n        true"),
    "wrong slot": ("r.slot.lock()", "r.neighbor.lock()"),
    "wrong generation": ("entry.generation = generation", "entry.generation = 0"),
    "lost tracker update": ("*r.tracker.lock().unwrap() = true;", ""),
    "stale completion": ("entry.generation != generation", "entry.generation == generation"),
    "duplicate delivery": ("_ => false,", "_ => {entry.status = Status::Ready; false},"),
}


class ConcurrentTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.root = Path(tmp.name)
        cls.src = cls.root / "reservation"
        shutil.copytree(FIXTURE, cls.src, ignore=shutil.ignore_patterns("target", "Cargo.lock"))
        cls.source = (cls.src / "src/lib.rs").read_text()

    def extract(self, source):
        (self.src / "src/lib.rs").write_text(source)
        bundle = extract_rust_shared_input(self.src / "Cargo.toml", package="reservation",
                                           include_uncontracted=True, target_dir=self.root / "target")
        units = {u["source_receipt"]["def_path"]: u for u in bundle["profiles"][0]["units"]}
        return bundle, units

    def check(self, source, name, failure=None):
        bundle, units = self.extract(source)

        spec = make_obligations(**derive_concurrency(bundle, units, {}))
        bad = spec["concrete"]["terminal"].keys() - {"destroyed"}
        if failure:
            self.assertIn(failure, bad)
        else:
            self.assertFalse(bad)
            self.assertEqual(spec["operations"].keys(), units.keys() | {"destroy"})
        if TOOLS.antt.is_file() and TOOLS.antt_core.is_file():
            report = verify_concurrency(self.src / "Cargo.toml", ROOT / "environment/toolchain.lock.json",
                                        self.root / name, TOOLS, package="reservation", target_dir=self.root / "target")
            if failure:
                self.assertEqual(report.get("stage"), "elaboration", report)
                self.assertFalse(report["passed"])
            else:
                self.assertTrue(report["passed"], report)
                self.assertEqual(report["source_correspondence"], "checked")
                self.assertEqual(report["kernels"].keys(), {"new", "proved"})
        return units

    def test_guarded_ownership(self):
        self.check(self.source, "original")
        for name, (before, after) in MUTATIONS.items():
            with self.subTest(name=name):
                self.assertIn(before, self.source)
                self.check(self.source.replace(before, after, 1), name,
                           "wrong generation" if name == "stale completion" else name)

    def test_both_fences_and_both_lock_orders(self):
        def orders(units):
            return publication_orders(*((units[r]["source_receipt"]["effects"]["blocks"], "once-init", "once-read")
                                        for r in ("install", "scan")))

        _, units = self.extract(self.source)
        executions = orders(units)
        self.assertEqual({o["first_fence"] for o in executions}, {"left", "right"})
        self.assertEqual({o["first_lock"] for o in executions}, {None, "scan", "register"})
        self.assertTrue(all(o["left_observes"] or o["first_lock"] == "register" for o in executions))
        for role in ("install", "scan"):
            with self.subTest(role=role):
                before, after = self.source.split("pub fn " + role)
                weak = before + "pub fn " + role + after.replace("SeqCst", "AcqRel", 1)
                units = self.check(weak, role, "missed publication")
                self.assertIn(dict(first_fence=None, first_lock=None, left_observes=False,
                                   right_observes=False), orders(units))

    def test_unsupported_synchronization_blocks_derivation(self):
        for old, new in (("Ordering::Release", "Ordering::Relaxed"),
                         ("if entry.generation != generation", "entry.generation = generation; if entry.generation != generation"),
                         ("fetch_or", "fetch_xor"), ("r.closed.get()", "r.published.get()"),
                         ("entry.generation = generation;", "r.used.store(0, Ordering::Relaxed);"),
                         ("|| ()", "|| {r.used.store(0, Ordering::Relaxed);}")):
            with self.subTest(new=new), self.assertRaises(ValueError):
                derive_concurrency(*self.extract(self.source.replace(old, new, 1)), {})

    def test_scan_materializes_each_observation_once(self):
        self.assertEqual(scan_words(iter([0])), "candidate")
        self.assertEqual(scan_words(iter([U64]), quiescent=iter([U64])), "exhausted")
        with self.assertRaises(ValueError):
            scan_words(iter([]))
        with self.assertRaises(ValueError):
            scan_words([1], quiescent=[True])

    def test_other_bits_and_no_atomic_snapshot(self):
        def change(word, mask, acquire):
            operation = "fetch_or" if acquire else "fetch_and"
            event = ("call", "core", ATOMIC + operation, "receiver", ("u64", mask if acquire else U64 ^ mask),
                     ("construct", ORDER, "Acquire" if acquire else "Release"))
            return rmw(event, "receiver", word, mask)

        for i in range(64):
            for j in range(64):
                if i != j:
                    a, b = 1 << i, 1 << j
                    old, new = change(a, b, True)
                    self.assertEqual((old, new), (a, a | b))
                    self.assertEqual(change(new, a, False), (new, b))
                    self.assertEqual(change(new, a, True), (new, new))
        # The first load sees word 0 full. Free one bit before filling word 1.
        snapshots = [(U64, U64 - 1), (U64 - 1, U64 - 1), (U64 - 1, U64)]
        observed = (snapshots[0][0], snapshots[-1][1])
        self.assertEqual(scan_words(observed), "observed-full")
        self.assertEqual(scan_words(observed, quiescent=observed), "exhausted")
        for state in snapshots:
            self.assertEqual(scan_words(state, quiescent=state), "candidate")
            with self.assertRaises(ValueError):
                scan_words(observed, quiescent=state)


@unittest.skipUnless(TOOLS.antt.is_file() and TOOLS.antt_core.is_file(), "requires pinned proof image")
class MemoryRuleTests(unittest.TestCase):
    def test_parametric_memory_rules(self):
        from cpp_contracts.verification.temporal import ModelClaim, verify_safety_model

        assumptions = {"order": "one-hot RMW in modification order"}
        fences = {"left": "registration fence is SC", "right": "scan fence is SC",
                  "mutex": "handoff is release-acquire", "once": "coherent OnceLock publication"}
        claims = [
            ModelClaim("unique_claim", "a second claim sees the reserved bit", assumptions, {}),
            ModelClaim("reusable", "the next claim sees the cleared bit", assumptions, {}),
            ModelClaim("visibility", "no stranded registration after shutdown", fences,
                       {"left": "weak_registration", "right": "weak_scan"}),
        ]
        with tempfile.TemporaryDirectory() as d:
            report = verify_safety_model(ROOT / "cpp_contracts/verification/Memory.antt", claims,
                                         ROOT / "environment/toolchain.lock.json", Path(d) / "proof", TOOLS)
            self.assertTrue(report["passed"], (Path(d) / "proof/antt.log").read_text())
