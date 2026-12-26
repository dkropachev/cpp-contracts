"""Check the kernel theorem, source binding, negative cases and receipt integrity."""

from copy import deepcopy
from dataclasses import replace
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from cpp_contracts.rust_frontend import boolean_poll
from cpp_contracts.rust_frontend.refinement import make_obligations
from cpp_contracts.verification import transfer
from cpp_contracts.verification.check import file_hash
from cpp_contracts.verification.trace import check_concrete_progress
from tests.test_rust_integers import make_workspace
from tests.test_rust_source_proofs import ROOT, TOOLS

LOCK = ROOT / "environment/toolchain.lock.json"
DRIVER = ROOT / "rust/driver/target/debug/cpp-contracts-rustc-driver"
SELECTION = dict(package="machine_widths", definition="machine_widths::poll",
                 driver_binary=DRIVER if DRIVER.exists() else None)
SOURCE = """
use cpp_contracts_macros::contract;

#[contract(ensures(result == ready))]
pub fn poll(ready: bool) -> bool { if ready { true } else { false } }
"""


@unittest.skipUnless(TOOLS.antt.is_file() and TOOLS.antt_core.is_file(), "requires pinned proof image")
class TransferTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            manifest = make_workspace(root)
            (root / "src/lib.rs").write_text(SOURCE)
            cls.inputs = boolean_poll.derive_boolean_poll(manifest, **SELECTION)

    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)
        self.output = self.root / "proof"
        self.inputs = deepcopy(self.inputs)

    def run_transfer(self, expected=None, tools=TOOLS, lock=LOCK):
        spec = make_obligations(**self.inputs)
        return transfer.verify_transfer(spec, lock, self.output, tools, derive=lambda: expected or self.inputs)

    def test_source_and_changed_rust_branch(self):
        manifest = make_workspace(self.root)
        code = self.root / "src/lib.rs"
        code.write_text(SOURCE)
        result = boolean_poll.verify_boolean_poll(manifest, LOCK, self.output, TOOLS, **SELECTION)
        self.assertTrue(result["passed"], result.get("reason"))
        self.assertEqual(result["binding"]["adapter"], file_hash(boolean_poll.__file__))
        self.assertEqual(result["guarantee_level"], "conditional-source")
        self.assertEqual(result["rattle_correspondence"], "not-run")
        self.assertEqual(result["claims"]["complete"]["premises"], ["input-ready"])
        for kernel in ("new", "proved"):
            receipt = result["kernels"][kernel]
            self.assertEqual(receipt["status"], "checked")
            self.assertEqual(receipt["log_sha256"], file_hash(receipt["log"]))
            self.assertIn(result["theorem"] + "_" + kernel, Path(receipt["log"]).read_text())
        spec = json.loads((self.output / "spec.json").read_text())
        self.assertEqual(check_concrete_progress(spec, "complete")["status"], "checked")
        starvation = check_concrete_progress(spec, "complete", omit=["input-ready"])
        self.assertEqual(starvation["status"], "violated")
        self.assertEqual({e for _, e, _ in starvation["cycle"]}, {"clear", "evaluate-clear", "pending"})
        # Keep the original postcondition. The transfer must follow MIR.
        code.write_text(SOURCE.replace("{ true }", "{ false }"))
        bad = boolean_poll.verify_boolean_poll(manifest, LOCK, self.root / "bad", TOOLS, **SELECTION)
        self.assertFalse(bad["passed"])
        self.assertNotEqual(bad["fingerprint"], result["fingerprint"])
        self.assertEqual(bad["stage"], "simulation")

    def test_missing_concrete_edge(self):
        expected = deepcopy(self.inputs)
        self.inputs["concrete"]["transitions"].pop("clear")
        self.assertEqual(self.run_transfer(expected)["stage"], "correspondence")

    def test_missing_abstract_edge(self):
        self.inputs["abstract"]["transitions"].pop("clear")
        self.assertEqual(self.run_transfer()["stage"], "simulation")

    def test_bad_initial(self):
        self.inputs["abstract"]["initial"] = "set"
        self.assertEqual(self.run_transfer()["stage"], "initial")

    def test_bad_terminal(self):
        self.inputs["abstract"]["terminal"]["done"] = "false"
        self.assertEqual(self.run_transfer()["stage"], "terminal")

    def test_unreachable_trigger(self):
        self.inputs["abstract"]["states"].append("never")
        self.inputs["abstract"]["terminal"]["never"] = "unreachable"
        self.inputs["claims"]["complete"]["trigger"] = ["never"]
        self.assertEqual(self.run_transfer()["stage"], "reachability")

    def test_divergence_even_if_fairness_rules_it_out(self):
        self.inputs["concrete"]["transitions"]["spin"] = {
            "from": "live", "to": "live", "event": None, "operation": "branch"}
        self.assertEqual(self.run_transfer()["stage"], "internal-progress")

    def test_inconsistent_fairness_after_one_path(self):
        for side in ("concrete", "abstract"):
            g = self.inputs[side]
            g["states"].append("stuck")
            for s in ("live", "stuck"):
                edge = {"from": s, "to": "stuck", "event": "delay"}
                if side == "concrete":
                    edge["operation"] = "input"
                g["transitions"]["stuck-" + s] = edge
        self.inputs["abstraction"]["stuck"] = "stuck"
        self.assertEqual(self.run_transfer()["stage"], "fair-continuation")

    def test_unfair_projection(self):
        self.inputs["concrete"]["fairness"]["input-ready"] = ["clear"]
        self.assertEqual(self.run_transfer()["stage"], "fairness-projection")

    def test_abstract_starvation_is_possible(self):
        self.inputs["abstract"]["fairness"].clear()
        self.assertEqual(self.run_transfer()["stage"], "abstract-progress")

    def test_safety_only_is_checked_in_antt(self):
        claim = self.inputs["claims"]["complete"]
        claim.update(kind="safety", outcome=["live"])
        self.inputs["concrete"]["fairness"].clear()
        self.inputs["abstract"]["fairness"].clear()
        good = self.run_transfer()
        self.assertTrue(good["passed"], good.get("reason"))
        self.assertEqual(good["source_correspondence"], "unproved")
        claim.update(outcome=["done"])
        self.output = self.root / "bad"
        bad = self.run_transfer()
        self.assertEqual(bad["stage"], "elaboration")
        self.assertIn("invariant0", Path(bad["elaboration"]["log"]).read_text())

    def test_substituted_receipt(self):
        invoke = transfer.invoke

        def swap(args, cwd, log, **kwargs):
            receipt = invoke(args, cwd, log, **kwargs)
            if log.name == "proved.log":
                log.write_bytes((cwd / "new.log").read_bytes())
                receipt["log_sha256"] = file_hash(log)
            return receipt

        with patch.object(transfer, "invoke", swap):
            result = self.run_transfer()
        self.assertFalse(result["passed"])
        self.assertIn("substituted", result["reason"])

    def test_tool_errors_are_distinct(self):
        self.assertEqual(self.run_transfer(lock=self.root / "missing")["status"], "tool-error")
        self.output = self.root / "missing-tool"
        tools = replace(TOOLS, antt=self.root / "missing")
        self.assertEqual(self.run_transfer(tools=tools)["status"], "tool-error")
        self.output = self.root / "error"
        with patch.object(transfer, "invoke", return_value={"status": "tool-error"}):
            self.assertEqual(self.run_transfer()["status"], "tool-error")
