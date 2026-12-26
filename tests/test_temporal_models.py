"""Monitor proof scope, negative scenarios and missing named theorems."""

from pathlib import Path
import tempfile
import unittest

from cpp_contracts.verification.temporal import ProgressClaim, verify_progress_model, VerificationError
from tests.test_rust_source_proofs import ROOT, TOOLS


class TemporalModelTests(unittest.TestCase):
    def test_safety_claim_cannot_discharge_progress(self):
        from cpp_contracts.verification.temporal import ModelClaim, verify_safety_model

        claim = ModelClaim("simple", "safety", {"bound": "in range"}, {})
        claim.validate()
        with self.assertRaises(VerificationError):
            verify_progress_model(None, [claim], None, None, TOOLS)
        with self.assertRaises(VerificationError):
            verify_safety_model(None, [ProgressClaim("goal", "progress", {"fair": "fair"}, {"fair": "stall"})],
                                None, None, TOOLS)

    def test_countermodels_reference_explicit_premises(self):
        for names in ({}, {"unknown": "stalled"}, {"fair": "other.library"}):
            with self.assertRaises(VerificationError):
                ProgressClaim("example", "eventually polled", {"fair": "task is polled"}, names).validate()

    @unittest.skipUnless(TOOLS.antt.is_file() and TOOLS.antt_core.is_file(), "requires pinned proof image")
    def test_named_kernels_and_missing_theorem(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            model = root / "Example.antt"
            model.write_text("""pub mod Temporal
from progress.Temporal use Leads, Eventually, compose, absent
from Prim.Native.Nat use ℕ, zero
from std.Bool use false, true
from std.Path use ◌≡◌

pub polled : {P Q R : ℕ → Type 0} → Leads P Q → Leads Q R → Leads P R
polled ready fair = compose ready fair

pub starved : Eventually (λ t. false ≡ true) zero → false ≡ true
starved = absent (λ t p. p) zero
""")
            claims = [
                ProgressClaim(name, "eventually polled", {"ready": "becomes ready", "fair": "polling is fair"},
                              {"fair": "starved"}) for name in ("polled", "missing")
            ]
            report = verify_progress_model(model, claims, ROOT / "environment/toolchain.lock.json",
                                           root / "proofs", TOOLS)
            self.assertFalse(report["passed"])
            self.assertEqual(report["guarantee_level"], "model-only")
            checked, missing = report["claims"]
            self.assertEqual(checked["model_status"], "conditional")
            self.assertEqual(checked["source_correspondence"], "unproved")
            self.assertNotEqual(missing["model_status"], "conditional")


class FiniteSafetyTests(unittest.TestCase):
    def test_reachable_closure_and_shortest_failure(self):
        from cpp_contracts.verification.finite import check_invariant

        def successors(state):
            yield "step", (state + 1) % 5
            yield "skip", (state + 2) % 5

        proof = check_invariant(0, successors, lambda s: None, limit=5)
        self.assertEqual(proof["status"], "closed")
        self.assertEqual(len(proof["transitions"]), 10)
        self.assertEqual(set(proof["states"]), set(range(5)))
        self.assertEqual(check_invariant(0, successors, lambda s: None, limit=4)["status"], "unsupported")
        bad = check_invariant(0, successors, lambda s: "bad" if s == 4 else None, limit=5)
        self.assertEqual(bad["trace"], [(0, "skip", 2), (2, "skip", 4)])

    def test_fair_suffix_may_require_several_different_cycles(self):
        from cpp_contracts.verification.finite import check_invariant, check_leads_to

        edges = {
            0: [("start", 1)],
            1: [("left", 2), ("right", 3), ("finish", 4)],
            2: [("restart", 1)], 3: [("restart", 1)], 4: [("end", 4)],
        }
        closure = check_invariant(0, edges.get, lambda s: None, limit=5)

        def run(justice):
            return check_leads_to(closure, lambda s: s == 1, lambda s: s == 4, justice)

        fair = {name: lambda s, event, t, n=name: event in (n, "end") for name in ("left", "right")}
        bad = run(fair)
        self.assertEqual(bad["status"], "violated")
        self.assertEqual(bad["prefix"], [(0, "start", 1)])
        self.assertEqual(bad["cycle"][0][0], bad["cycle"][-1][2])
        self.assertTrue({"left", "right"} <= {e[1] for e in bad["cycle"]})
        self.assertEqual(run({**fair, "finish": lambda s, e, t: e == "end"})["status"], "checked")
        self.assertEqual(run({"impossible": lambda s, e, t: False})["status"], "unsupported")
        self.assertEqual(run({})["status"], "violated")
