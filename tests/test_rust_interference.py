"""Replay compiler paths across lock, callback, channel and atomic boundaries."""

from dataclasses import replace
import json
from pathlib import Path
import shutil
import tempfile
import unittest

from cpp_contracts.rust_frontend.effects import at
from cpp_contracts.rust_frontend.interference import Protocol, analyze_interference, lock_interleavings
from cpp_contracts.rust_frontend.interference_proof import generate_model, verify_interference
from cpp_contracts.rust_frontend.inventory import inventory_rust
from tests.test_rust_source_proofs import ROOT, TOOLS

FIXTURE = ROOT / "tests/fixtures/concurrency"
EXTRA = """
pub fn callback(r: &Reservation, w: &std::task::Waker) {
    let mut entry = r.slot.lock().unwrap();
    *r.tracker.lock().unwrap() = true;
    entry.status = Status::Ready;
    drop(entry);
    w.wake_by_ref();
}

pub fn enqueue(r: &Reservation, q: &std::sync::mpsc::SyncSender<u64>, fail: bool) {
    let entry = r.slot.lock().unwrap();
    if fail {
        q.send(entry.generation).unwrap();
        panic!();
    }
}

pub async fn reserve(wait: impl std::future::Future<Output = ()>) {
    wait.await
}
"""
SENDER = ("std", "std::sync::mpsc::SyncSender::<T>::send")
WAKE = ("core", "std::task::Waker::wake_by_ref")


def receiver(field):
    return ("ref", at(("arg", 1), "*", "." + field))


def protocol():
    single = {receiver("slot"): "slot"}
    pair = {**single, receiver("tracker"): "tracker"}
    tasks = ("install", "scan", "complete", "cancel", "claim", "release", "callback", "enqueue", "reserve")
    return Protocol(
        tasks={task: task for task in tasks},
        locks={"install": single, "scan": single, "complete": pair, "cancel": pair, "callback": pair,
               "enqueue": single},
        calls={
            ("std", "std::sync::OnceLock::<T>::get"): (),
            ("std", "std::sync::OnceLock::<T>::get_or_init"): ("initializer",),
            ("core", "std::option::Option::<T>::is_some"): (),
            ("core", "std::result::Result::<T, E>::unwrap"): (),
            ("core", "std::future::IntoFuture::into_future"): (),
            ("core", "std::future::get_context"): (),
            ("core", "std::pin::Pin::<Ptr>::new_unchecked"): (),
            SENDER: ("capacity",), WAKE: ("notification",),
        },
        services={"capacity": (), "notification": (), "initializer": ()},
        awaits={"reserve": {"impl std::future::Future<Output = ()>": "capacity"}},
        drops={"reserve": ()},
        atomics={role: {receiver("used"): "word"} for role in ("claim", "release")},
        publication=(("install", "once-init", "once-read"), ("scan", "once-init", "once-read")),
    )


class InterferenceTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.root = Path(tmp.name)
        cls.src = cls.root / "reservation"
        shutil.copytree(FIXTURE, cls.src, ignore=shutil.ignore_patterns("target", "Cargo.lock"))
        cls.source = (cls.src / "src/lib.rs").read_text() + EXTRA
        cls.manifest = cls.src / "Cargo.toml"
        cls.selection = dict(package="reservation", target_dir=cls.root / "target")
        cls.policy = protocol()

    def extract(self, old=None, new=""):
        source = self.source
        if old is not None:
            self.assertIn(old, source)
            source = source.replace(old, new, 1)
        (self.src / "src/lib.rs").write_text(source)
        return inventory_rust(self.manifest, **self.selection)

    def test_registration_completion_and_teardown(self):
        data = analyze_interference(self.extract(), self.policy)
        self.assertEqual(data["status"], "derived")
        self.assertEqual(data["contention"], "unbounded")
        self.assertEqual(data["scheduler_fairness"], "unproved")
        ranks = data["graph"]["ranks"]
        self.assertLess(ranks["slot"], ranks["tracker"])
        self.assertLess(ranks["slot"], ranks["capacity"])
        self.assertLess(ranks["callback"], ranks["notification"])
        paths = data["paths"]
        wait, = [s for p in paths for s in p["steps"] if s["kind"] == "await"]
        self.assertEqual(wait["targets"], ("capacity",))
        self.assertIsNotNone(wait["state"]["drop"])
        selected = [next(i for i, p in enumerate(paths)
                         if p["actor"] == role and any(s["kind"] == "lock" for s in p["steps"]))
                    for role in ("install", "complete", "scan", "callback")]
        self.assertFalse(lock_interleavings(data, selected[:1])["contended"])
        busy = lock_interleavings(data, selected)
        self.assertEqual(busy["status"], "checked")
        self.assertTrue(busy["contended"])
        with self.assertRaisesRegex(ValueError, "incomplete"):
            lock_interleavings(data, selected, limit=2)

    def test_competing_reverse_order_has_a_stalled_schedule(self):
        changed = self.extract(EXTRA, EXTRA.replace(
            "let mut entry = r.slot.lock().unwrap();\n    *r.tracker.lock().unwrap() = true;",
            "let mut tracker = r.tracker.lock().unwrap();\n"
            "    let mut entry = r.slot.lock().unwrap();\n    *tracker = true;"
        ).replace("drop(entry);", "drop(entry); drop(tracker);"))
        data = analyze_interference(changed, self.policy)
        self.assertEqual(set(data["graph"]["cycle"]), {"tracker", "slot"})
        indices = [next(i for i, p in enumerate(data["paths"]) if p["actor"] == actor
                        and sum(s["kind"] == "lock" for s in p["steps"]) == 2)
                   for actor in ("callback", "cancel")]
        stalled = lock_interleavings(data, indices)
        self.assertEqual(stalled["status"], "stalled")
        self.assertEqual({s["owner"] for s in stalled["blocked"]}, {0, 1})

    def test_panic_prefix_keeps_the_only_send_and_held_guard(self):
        inventory = self.extract()
        services = {**self.policy.services, "capacity": ("complete",)}
        data = analyze_interference(inventory, replace(self.policy, services=services))
        self.assertEqual(set(data["graph"]["cycle"]), {"slot", "capacity", "complete"})
        edge, = [e for e in data["graph"]["edges"] if (e["source"], e["target"]) == ("slot", "capacity")]
        site, = edge["sites"]
        prefix = data["paths"][site["path"]]
        self.assertTrue(prefix["panic_prefix"])
        self.assertEqual(site["held"], ["slot"])
        self.assertEqual(prefix["steps"][site["step"]]["callee"], SENDER)
        self.assertNotIn("unlock", [s["kind"] for s in prefix["steps"]])
        with self.assertRaisesRegex(ValueError, "complete paths"):
            lock_interleavings(data, [site["path"]])

    def test_finished_interval_does_not_erase_another_owner(self):
        def path(actor, actions):
            return dict(actor=actor, steps=[dict(kind="lock" if op == "+" else "unlock", resource=key)
                                           for op, key in actions.split()])

        data = {"paths": [path("first", "+A +B -B -A"), path("second", "+A -A +B +A -A -B")]}
        for indices in ([0, 1], [1, 0]):
            with self.subTest(indices=indices):
                witness = lock_interleavings(data, indices)
                self.assertEqual(witness["status"], "stalled")
                self.assertEqual({(step["task"], step["owner"]) for step in witness["blocked"]},
                                 {(0, 1), (1, 0)})
                self.assertEqual({(step["actor"], step["resource"]) for step in witness["blocked"]},
                                 {("first", "B"), ("second", "A")})

    def test_saturated_channel_and_callback_reentry(self):
        inventory = self.extract()
        for service, provider in (("capacity", "complete"), ("notification", "callback")):
            with self.subTest(service=service):
                services = {**self.policy.services, service: (provider,)}
                data = analyze_interference(inventory, replace(self.policy, services=services))
                self.assertIn(provider, data["graph"]["cycle"])
                self.assertIn(service, data["graph"]["cycle"])
        for key in (SENDER, WAKE):
            calls = dict(self.policy.calls)
            del calls[key]
            with self.assertRaisesRegex(ValueError, "unknown synchronization"):
                analyze_interference(inventory, replace(self.policy, calls=calls))
        with self.assertRaisesRegex(ValueError, "unknown service"):
            analyze_interference(inventory, replace(self.policy, awaits={"reserve": {}}))

    def test_missing_protection_and_unknown_synchronization(self):
        for old, new in (
            ("drop(entry);\n    w.wake_by_ref();", "w.wake_by_ref();\n    drop(entry);"),
            ("r.slot.lock()", "r.neighbor.lock()"),
            ("r.closed.get()", "r.published.get()"),
            ("entry.generation = generation;", "std::thread::yield_now();"),
            ("fetch_and", "fetch_xor"),
            ("r.used.fetch_or(1, Ordering::Acquire)", "0u64"),
        ):
            with self.subTest(new=new), self.assertRaises(ValueError):
                analyze_interference(self.extract(old, new), self.policy)

    def test_rejects_synchronous_owner_with_discarded_frame(self):
        changed = self.extract("pub async fn reserve(wait: impl std::future::Future<Output = ()>) {\n    wait.await",
                               "pub fn reserve(wait: impl std::future::Future<Output = ()>) {\n"
                               "    drop(async move { wait.await });")
        with self.assertRaisesRegex(ValueError, "direct async constructor"):
            analyze_interference(changed, self.policy)

    def test_persistent_error_and_unsupported_reports(self):
        for status, extra in (("tool-error", "fn broken() { let bad: u64 = false; }"),
                              ("unsupported", EXTRA.replace("w.wake_by_ref();", "std::thread::yield_now();"))):
            with self.subTest(status=status):
                (self.src / "src/lib.rs").write_text(self.source.replace(EXTRA, extra))
                root = self.root / status
                report = verify_interference(self.manifest, self.policy, ROOT / "environment/toolchain.lock.json",
                                             root, TOOLS, **self.selection)
                self.assertFalse(report["passed"])
                self.assertEqual(report, json.loads((root / "report.json").read_text()))
                self.assertEqual(report["status"], status, report)
                self.assertEqual(report["temporal_validity"], "not-claimed")
                self.assertEqual(report["source_correspondence"], "unproved")
                self.assertNotIn("model", report)

    def test_lost_visibility(self):
        for old in ("Acquire", "Release", "SeqCst"):
            with self.subTest(order=old):
                data = analyze_interference(self.extract(old, "AcqRel" if old == "SeqCst" else "Relaxed"),
                                            self.policy)
                self.assertEqual(data["status"], "violated")
                self.assertTrue(data["weak_edges"])
                if old == "SeqCst":
                    self.assertEqual(data["publication"]["counterexample"],
                                     dict(first_fence=None, left_observes=False, right_observes=False))

    @unittest.skipUnless(TOOLS.antt.is_file() and TOOLS.antt_core.is_file(), "requires pinned proof image")
    def test_both_kernels_and_rejected_certificates(self):
        from cpp_contracts.verification.temporal import ModelClaim, verify_safety_model

        inventory = self.extract()
        lock = ROOT / "environment/toolchain.lock.json"
        report = verify_interference(self.manifest, self.policy, lock, self.root / "positive", TOOLS,
                                     **self.selection)
        self.assertTrue(report["passed"], report)
        self.assertEqual(report["status"], "conditional")
        self.assertEqual(report["source_correspondence"], "checked")
        self.assertEqual(report["model"]["guarantee_level"], "model-only")
        self.assertTrue({"acyclic", "interference", "paths_safe", "visibility"} <= report["model"]["kernels"].keys())

        # Change each declaration independently of its certificate. This
        # exercises the kernel input even if source checking already failed.
        original = generate_model(analyze_interference(inventory, self.policy))
        for name, before, after in (("unguarded", "(lock ", "(wait "),
                                    ("decreasing", " = (above base)", " = base"),
                                    ("weak", "(barrier true ", "(barrier false ")):
            with self.subTest(name=name):
                prefix, programs = original.split("pub paths_safe")
                text = (prefix.replace(before, after) + "pub paths_safe" + programs if name == "decreasing"
                        else prefix + "pub paths_safe" + programs.replace(before, after, 1))
                self.assertNotEqual(text, original)
                source = self.root / (name + ".antt")
                source.write_text(text)
                claims = [ModelClaim("paths_safe", "invalid certificate", {"order": "strict"}, {})]
                rejected = verify_safety_model(source, claims, lock, self.root / name, TOOLS)
                self.assertFalse(rejected["passed"])
                self.assertEqual(rejected["claims"][0]["model_status"], "unproved")
