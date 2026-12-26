"""Real coroutine StateTransform fixtures and forged ownership receipts."""

from copy import deepcopy
from pathlib import Path
import tempfile
import unittest

from cpp_contracts.rust_frontend import extract_rust_shared_input
from cpp_contracts.rust_frontend.frame import _abstract_name, check_frame, verify_frame
from cpp_contracts.verification import ProofTools
from tests.test_rust_integers import make_workspace

SOURCE = """
type Job = std::pin::Pin<Box<dyn std::future::Future<Output=u64>>>;
pub async fn run(first: Job, second: Job) -> u64 {
    let other = second;
    first.await;
    other.await
}
pub async fn nested(job: Job) -> u64 {
    async move { job.await }.await
}
pub async fn repeat(mut select: impl FnMut() -> bool) {
    while select() { std::future::ready(()).await; }
}
pub async fn flags(discard: bool, resource: String) {
    if discard { drop(resource); }
    std::future::ready(()).await;
}
pub async fn borrow() -> u64 {
    let mut n = 0;
    std::future::poll_fn(|_| {
        let mut inner = || { n += 1; };
        inner();
        std::task::Poll::Ready(())
    }).await;
    n
}
"""


class FrameTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            manifest = make_workspace(root)
            (root / "src/lib.rs").write_text(SOURCE)
            driver = Path(__file__).resolve().parents[1] / "rust/driver/target/debug/cpp-contracts-rustc-driver"
            cls.bundle = extract_rust_shared_input(
                manifest, package="machine_widths", include_uncontracted=True, target_dir=root / "target",
                driver_binary=driver if driver.exists() else None)
        cls.frames = {f["def_path"]: (u, f) for u in cls.bundle["profiles"][0]["units"]
                      for f in u["source_receipt"]["coroutines"]}

    def run_frame(self):
        return deepcopy(self.frames["run::{closure#0}"][1])

    def test_fixed_point_and_each_suspension(self):
        self.assertEqual(len(self.frames), 6)
        for name, (_, frame) in self.frames.items():
            with self.subTest(frame=name):
                proof = check_frame(frame)
                self.assertEqual(proof["status"], "checked", proof)
                states = proof["states"]
                for key, state in states.items():
                    if state["phase"] != "waiting":
                        continue
                    outgoing = {e["target"] for e in proof["transitions"] if e["source"] == key}
                    self.assertEqual({states[t]["phase"] for t in outgoing}, {"poll", "cancel"})
                    for t in outgoing:
                        self.assertEqual(states[t]["variant"], state["variant"])
                        successors = {e["target"] for e in proof["transitions"] if e["source"] == t}
                        if states[t]["phase"] == "poll":
                            self.assertIn(key, successors)
                        else:
                            self.assertIn("cancelled", {states[s]["phase"] for s in successors})
                    if name.startswith("borrow"):
                        self.assertTrue(any(v["loans"] for v in state["values"].values()))
                    if name.startswith("repeat"):
                        self.assertFalse(proof["awaits"][3]["pin"]["needs_drop"])
                        self.assertTrue(any(states[e["source"]]["phase"] == states[e["target"]]["phase"]
                                            == "poll" for e in proof["transitions"]))

    def test_nested_poller_closures_have_distinct_owning_definitions(self):
        _, frame = self.frames["borrow::{closure#0}"]
        parent, = [c for c in frame["closures"] if c["parent_hash"] == frame["def_hash"]]
        child, = [c for c in frame["closures"] if c["parent_hash"] == parent["def_hash"]]
        self.assertNotEqual(child["def_hash"], parent["def_hash"])
        self.assertTrue(parent["blocks"])
        self.assertTrue(child["blocks"])

    def test_reject_redirected_pin_variant_and_drop(self):
        frame = self.run_frame()
        first = check_frame(frame)["awaits"][3]
        pin = first["pin"]
        self.assertEqual(len(first["cancellation"]), 2)
        other = first["cancellation"][1]
        self.assertEqual(other["type"], pin["type"])
        changed = deepcopy(frame)
        block = changed["poll_blocks"][pin["block"]]
        block["saved_pin"].update(field=other["field"], saved=0)
        block["ownership"]["statements"][-2][2][0][1][-1] = other["field"]
        self.assertEqual(check_frame(changed)["status"], "unsupported")
        changed = deepcopy(frame)
        changed["poll_blocks"][first["pending_return"]]["saved_variant"] = 4
        self.assertEqual(check_frame(changed)["status"], "unsupported")
        for duplicate in (False, True):
            changed = deepcopy(frame)
            drop = changed["drop_blocks"][other["block"]]
            if duplicate:
                drop["field"] = pin["field"]
                drop["ownership"]["term"]["drop"][-1] = pin["field"]
            else:
                drop.update(kind="goto", successors=[drop["normal"]])
            self.assertEqual(check_frame(changed)["status"], "unsupported")

    def test_drop_flag_separates_live_and_already_moved_states(self):
        _, frame = self.frames["flags::{closure#0}"]
        proof = check_frame(frame)
        waits = [s for s in proof["states"].values() if s["phase"] == "waiting"]
        self.assertEqual(len(waits), 2)
        self.assertNotEqual(*[_abstract_name(frame, s) for s in waits])
        self.assertEqual({s["values"]["s2"]["flag"] for s in waits}, {True, False})
        self.assertEqual({s["values"]["s2"]["flag"] == ("s0" in s["values"]) for s in waits}, {True})
        changed = deepcopy(frame)
        switch, = [b for b in changed["drop_blocks"][1:] if b["kind"] == "switch"]
        switch["ownership"]["inputs"] = [["bool", False]]
        self.assertEqual(check_frame(changed)["status"], "unsupported")

    def test_projection_cannot_hide_leaks_or_substituted_futures(self):
        frame = self.run_frame()
        proof = check_frame(frame)
        wait = next(s for s in proof["states"].values() if s["phase"] == "waiting")
        leak = next(s for s in proof["states"].values() if s["phase"] == "ready")
        leak["values"] = wait["values"]
        with self.assertRaisesRegex(ValueError, "residual"):
            _abstract_name(frame, leak)
        changed = deepcopy(wait)
        changed["values"]["s99"] = wait["values"]["s0"]
        with self.assertRaisesRegex(ValueError, "hides"):
            _abstract_name(frame, changed)
        # Swap the two initialized values without changing the pin metadata.
        first = proof["awaits"][3]
        root = first["pin"]["frame"]
        left, right = [root, 3, 0], [root, 3, 1]
        block = frame["poll_blocks"][frame["poll_blocks"][first["producer"]]["normal"]]
        block["ownership"]["statements"].extend([
            ["assign", 999, [["move", left]]],
            ["assign", left, [["move", right]]],
            ["assign", right, [["move", 999]]],
        ])
        self.assertIn("substituted", check_frame(frame)["reason"])

    def test_missing_rules_and_moved_values_include_paths(self):
        frame = self.run_frame()
        await_ = check_frame(frame)["awaits"][3]
        poll = frame["poll_blocks"][await_["repoll"]]
        del poll["ownership"]["term"]["unwind"]
        report = check_frame(frame)
        self.assertEqual(report["status"], "unsupported")
        self.assertEqual(report["path"][-1], poll["block"])
        for kind in ("raw", "read"):
            frame = self.run_frame()
            call = frame["poll_blocks"][await_["pin"]["block"]]
            root = await_["pin"]["frame"]
            call["ownership"]["statements"].append(["assign", 999, [[kind, [root, 0]]]])
            report = check_frame(frame)
            self.assertEqual(report["status"], "unsupported")
            self.assertIn("alias" if kind == "raw" else "moved", report["reason"])
            self.assertEqual(report["path"][-1], call["block"])
        self.assertEqual(check_frame(frame, budget=1)["status"], "unsupported")

    def test_ready_and_cleanup_drops_are_required(self):
        for cleanup in (False, True):
            frame = self.run_frame()
            drop = next(b for b in frame["poll_blocks"]
                        if b["kind"] == "drop" and b["cleanup"] is cleanup)
            drop.update(kind="goto", successors=[drop["normal"]])
            report = check_frame(frame)
            self.assertEqual(report["status"], "unsupported")
            self.assertIn(drop["block"], report["path"])

    @unittest.skipUnless(Path("/usr/local/bin/antt").is_file(), "requires pinned proof image")
    def test_kernel_checks_reachable_frame_relation(self):
        binary = Path("/usr/local/bin")
        tools = ProofTools(Path("/opt/rattle/rattle"), binary / "antt", binary / "antt-core", binary / "bazel")
        lock = Path(__file__).resolve().parents[1] / "environment/toolchain.lock.json"
        identities = {"driver": self.bundle["frontend"]["compiler_identity"]["driver_sha256"]}
        for name, (unit, frame) in self.frames.items():
            with self.subTest(frame=name), tempfile.TemporaryDirectory() as root:
                report = verify_frame(self.bundle, unit, frame, lock, Path(root) / "proof", tools,
                                      tools=identities)
                self.assertEqual(report["status"], "checked", report)
                self.assertEqual(set(report["kernels"]), {"new", "proved"})
                self.assertEqual(set(report["claims"]), {"saved-awaitee", "frame-consumed"})
