"""Compile the waker fixture and its source mutations before deriving any graph."""

from copy import deepcopy
from pathlib import Path
import tempfile
import unittest

from cpp_contracts.rust_frontend import extract_rust_shared_input
from cpp_contracts.rust_frontend.waker import check_waker, derive_waker, verify_waker
from cpp_contracts.verification import ProofTools
from tests.test_rust_integers import make_workspace


ROOT = Path(__file__).resolve().parents[1]
DRIVER = ROOT / "rust/driver/target/debug/cpp-contracts-rustc-driver"
BINARY = DRIVER if DRIVER.is_file() else None
SOURCE = (ROOT / "tests/fixtures/waker/lib.rs").read_text()


def extract(source):
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        manifest = make_workspace(root)
        (root / "src/lib.rs").write_text(source)
        bundle = extract_rust_shared_input(manifest, package="machine_widths",
                                           include_uncontracted=True, target_dir=root / "target",
                                           driver_binary=BINARY)
    units = {u["source_receipt"]["def_path"].split("::")[-1]: u for u in bundle["profiles"][0]["units"]}
    frame, = units["run"]["source_receipt"]["coroutines"]
    return dict(bundle=bundle, unit=units["run"], frame=frame, poll=units["poll"], register=units["check"],
                resolve=units["resolve"], shutdown=units["shutdown"], default=units["default"],
                tools={"driver": bundle["frontend"]["compiler_identity"]["driver_sha256"]})


class WakerTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.selection = extract(SOURCE)

    def test_lock_orders_and_pre_return_delivery(self):
        report = check_waker(**self.selection)
        self.assertEqual(report["status"], "conditional", report)
        edges = report["inputs"]["concrete"]["transitions"].values()

        def run(*events):
            states = {"poll"}
            for event in events:
                states = {e["to"] for e in edges if e["from"] in states and e["event"] == event}
            return states

        initial = ("register", "pending")
        for source in ("resolve", "shutdown"):
            self.assertEqual(run(source, "ready"), {"ready"})
            self.assertEqual(run(*initial, "spurious", source, "ready"), {"ready"})
            self.assertEqual(run(*initial, "spurious", "replace", source, "wake", "deliver", "pending",
                                 "duplicate", "coalesce", "repoll", "ready"), {"ready"})
            for suffix in ((), (source,), (source, "wake"), (source, "wake", "deliver")):
                self.assertEqual(run(*initial, *suffix, "cancel"), {"cancelled"})
        for edge in edges:
            self.assertNotIn(edge["from"], {"ready", "cancelled"})

    def replay(self, report, witness):
        edges = report["inputs"]["concrete"]["transitions"]
        state = "poll"
        events = []
        for key in ("prefix", "suffix", "cycle"):
            if key == "suffix":
                self.assertEqual(state, witness["trigger"])
            start = state
            for src, edge, dst in witness[key]:
                self.assertEqual((state, src, dst), (src, edges[edge]["from"], edges[edge]["to"]))
                state = dst
                events.append(edges[edge]["event"])
        self.assertTrue(witness["cycle"])
        self.assertEqual(state, start)
        for premise in witness["justice"]:
            fair = report["inputs"]["concrete"]["fairness"][premise]
            self.assertTrue(any(key in fair for _, key, _ in witness["cycle"]))
        return events

    def test_delivery_and_scheduler_can_starve_separately(self):
        report = check_waker(**self.selection)
        for key, stage in (("delivery", "issued.waiting"), ("scheduler", "runnable.waiting")):
            witness = report["omitted"][key]
            self.assertEqual(witness["status"], "violated")
            self.assertEqual(witness["cycle"][0][0], stage)
            self.replay(report, witness)

    def test_source_counterexamples(self):
        for name, source, event in (
            ("resolve.Some", SOURCE.replace("w.wake();", "drop(w);", 1), "drop"),
            ("resolve.Some", SOURCE.replace("w.wake();", "", 1), "drop"),
            ("shutdown.Some", SOURCE.replace("w.wake();", "drop(w);").replace("drop(w);", "w.wake();", 1), "drop"),
            ("replace", SOURCE.replace("old.clone_from(cx.waker())", "()"), "replace"),
        ):
            with self.subTest(mutation=name):
                selected = extract(source)
                report = check_waker(**selected)
                self.assertEqual(report["status"], "violated", report.get("reason"))
                events = self.replay(report, report["counterexample"])
                self.assertIn(event, events)
                self.assertTrue(report["paths"][name])
                with self.assertRaises(ValueError):
                    derive_waker(**selected)

    def test_mixed_source_and_wrong_frame_fail_closed(self):
        other = extract(SOURCE.replace("w.wake();", "drop(w);"))
        with self.assertRaises(ValueError):
            derive_waker(**dict(self.selection, resolve=other["resolve"]))
        frame = deepcopy(self.selection["frame"])
        frame["def_hash"] = "stale"
        with self.assertRaises(ValueError):
            derive_waker(**dict(self.selection, frame=frame))

    def test_wrong_poll_and_duplicate_notification_fail_closed(self):
        for source in (SOURCE.replace("self.0 = Some(ticket)", "drop(ticket)"),
                       SOURCE.replace("w.wake();", "w.wake_by_ref(); w.wake();"),
                       SOURCE.replace("drop(guard);", ""),
                       SOURCE.replace("*guard = old;", "drop(old);")):
            with self.assertRaises(ValueError):
                derive_waker(**extract(source))

    @unittest.skipUnless(Path("/usr/local/bin/antt").is_file(), "requires pinned proof image")
    def test_two_kernels(self):
        binary = Path("/usr/local/bin")
        tools = ProofTools(Path("/opt/rattle/rattle"), binary / "antt", binary / "antt-core", binary / "bazel")

        definitions = {key: self.selection[key]["source_receipt"]["def_path"]
                       for key in ("unit", "poll", "register", "resolve", "shutdown", "default")}
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            manifest = make_workspace(root)
            (root / "src/lib.rs").write_text(SOURCE)
            result = verify_waker(manifest, ROOT / "environment/toolchain.lock.json", root / "proof",
                                  tools, package="machine_widths", definitions=definitions, driver_binary=BINARY)
            self.assertEqual(result["status"], "checked", result)
            self.assertEqual(result["guarantee_level"], "conditional-source")
            self.assertEqual(result["source_correspondence"], "checked")
            self.assertEqual(set(result["kernels"]), {"new", "proved"})
            self.assertIn("repoll", result["claims"])
