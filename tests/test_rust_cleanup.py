"""Real rustc drop-shim, coroutine and assertion cleanup receipts."""

from copy import deepcopy
from pathlib import Path
import subprocess
import tempfile
import unittest

from cpp_contracts.rust_frontend.cleanup import cleanup_plan, glue_claim
from cpp_contracts.rust_frontend.coverage import PINNED_NIGHTLY, inventory_workspace
from cpp_contracts.verification.cleanup import RULES, _certificate, verify_cleanup
from cpp_contracts.verification.trace import TransferFailure
from cpp_contracts.verification.transfer import certificate_digest, check_certificate
from tests.test_rust_source_proofs import ROOT, TOOLS

SOURCE = """
pub struct Pair(pub String, pub String);
pub fn index(pair: Pair, i: usize) -> u8 {
    let x = [3u8; 3][i];
    drop(pair);
    x
}
pub async fn hold(first: String, second: String) {
    std::future::ready(first).await;
    std::future::ready(second).await;
}
"""


class CleanupTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "Cargo.toml").write_text('[package]\nname="demo"\nversion="0.1.0"\nedition="2021"\n')
            (root / "src").mkdir()
            (root / "src/lib.rs").write_text(SOURCE)
            subprocess.run(["cargo", "+" + PINNED_NIGHTLY, "generate-lockfile", "--offline"], cwd=root, check=True)
            cls.profiles = inventory_workspace(root / "Cargo.toml", packages=["demo"], cleanup_observers=())["profiles"]

    def test_unresumed_suspended_poisoned_and_returned(self):
        for profile in self.profiles:
            plan = cleanup_plan(profile)
            frame, = plan["frames"].values()
            self.assertIn("claim", frame)
            states = frame["claim"]["states"]
            self.assertEqual({s["variant"] for s in states.values()}, set(range(5)))
            self.assertEqual(len(states["start.0.0"]["owned"]), 2)
            self.assertTrue(any(end == "abort" for _, _, end in states["start.0.0"]["paths"]))

    def test_dispatch_independent_of_ownership(self):
        profile = deepcopy(self.profiles[0])
        owner, = [r for r in profile["definitions"].values() if r.get("async")]
        frame, = owner["frames"]
        frame["poll_blocks"][0]["ownership"]["statements"] = []
        record = cleanup_plan(profile)["frames"][frame["def_hash"]]
        self.assertIn("open", record)
        self.assertEqual(len(record["dispatch"]["arms"]), 5)
        frame["drop_blocks"][0]["cases"].pop()
        self.assertEqual(cleanup_plan(profile)["frames"][frame["def_hash"]]["open"], "missing drop arm")
        owner["frames"] = []
        with self.assertRaisesRegex(ValueError, "missing async constructor target"):
            cleanup_plan(profile)

    def test_missing_panic_and_leaked_resource(self):
        profile = deepcopy(self.profiles[0])
        row, = (r for r in profile["definitions"].values() if r["name"] == "demo::index")
        block, = (b for b in row["boundaries"]["exit_flow"][0] if b["kind"] == "assert")
        block["unwind"] = "resume"
        with self.assertRaisesRegex(ValueError, "unaccounted panic"):
            cleanup_plan(profile)
        profile = deepcopy(self.profiles[0])
        frame, = [f for r in profile["definitions"].values() for f in r.get("frames", [])]
        drop = next(b for b in frame["drop_blocks"] if b["kind"] == "drop" and "field" in b)
        drop.update(kind="goto", successors=[drop["normal"]])
        self.assertIn("open", cleanup_plan(profile)["frames"][frame["def_hash"]])

    def test_omission_and_duplicate_destructor(self):
        pair, = [r["glue_flow"] for r in self.profiles[0]["instances"].values()
                 if r["kind"] == "drop-glue" and r["args"] == "[Pair]"]
        self.assertEqual(glue_claim(pair)["owned"], [0, 1])
        wrong = deepcopy(pair)
        last = wrong["blocks"][wrong["blocks"][0]["normal"]]
        last["field"] = 0
        with self.assertRaisesRegex(ValueError, "double release"):
            glue_claim(wrong)
        last.update(kind="goto", successors=[last["normal"]])
        with self.assertRaisesRegex(ValueError, "omitted destructor"):
            glue_claim(wrong)

    @unittest.skipUnless(TOOLS.antt.is_file() and TOOLS.antt_core.is_file(), "requires pinned proof image")
    def test_kernels_and_rejected_poisoned_drop(self):
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory)
            for profile in self.profiles:
                root = output / profile["id"]
                result = verify_cleanup(profile, ROOT / "environment/toolchain.lock.json", root, TOOLS)
                certificate_digest(root, result, "cleanup")
            plan = cleanup_plan(self.profiles[0])
            frame, = plan["frames"].values()
            frame["claim"]["states"]["final.2"]["paths"][0][1].append("c0")
            source, _ = _certificate(plan, "bad")
            root = output / "negative"
            root.mkdir()
            (root / "spec.json").write_text("{}")
            with self.assertRaises(TransferFailure) as failure:
                check_certificate({"kernels": {}}, root, TOOLS, "bad", source, project="cleanup", modules=[RULES])
            self.assertEqual(failure.exception.stage, "elaboration")
            self.assertIn("TypeMismatch", (root / "antt.log").read_text())
