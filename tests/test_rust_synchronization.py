"""Use actual compiler paths for fences, mutex drops and wake notifications."""

from pathlib import Path
import tempfile
import unittest

from cpp_contracts.rust_frontend import extract_rust_shared_input
from cpp_contracts.rust_frontend.synchronization import check_order
from tests.test_rust_integers import make_workspace

SOURCE = """
use std::sync::{Mutex, OnceLock, atomic::{fence, Ordering}};
use std::task::Waker;
pub fn notify(closed: &OnceLock<bool>, value: &Mutex<bool>, wake: Waker) {
    closed.get_or_init(|| true);
    fence(Ordering::SeqCst);
    let mut guard = value.lock().unwrap();
    *guard = true;
    drop(guard);
    wake.wake();
}
"""


class SynchronizationTests(unittest.TestCase):
    def test_retry_bitmap_keeps_previous_atomic_result(self):
        from cpp_contracts.rust_frontend.effects import at, result, trace_effects
        from cpp_contracts.rust_frontend.memory import ATOMIC, ORDER

        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            manifest = make_workspace(root)
            (root / "src/lib.rs").write_text("""
use std::sync::atomic::{AtomicU64, Ordering};
pub fn retry(word: &AtomicU64, mut used: u64, bit: u64) -> u64 {
    let previous = word.fetch_or(bit, Ordering::Acquire);
    used |= previous;
    used
}
""")
            data = extract_rust_shared_input(manifest, package="machine_widths",
                                             include_uncontracted=True, target_dir=root / "target")
            unit, = data["profiles"][0]["units"]
            path, = trace_effects(unit["source_receipt"]["effects"])["paths"]
            self.assertEqual(path["events"], (
                ("call", "core", ATOMIC + "fetch_or", ("ref", at(("arg", 1), "*")), ("arg", 3),
                 ("construct", ORDER, "Acquire")),
                ("return", ("BitOr", ("arg", 2), result(0))),
            ))

    def test_normal_paths_keep_lock_and_fence_order(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            manifest = make_workspace(root)

            def check(source):
                (root / "src/lib.rs").write_text(source)
                data = extract_rust_shared_input(manifest, package="machine_widths",
                                                  include_uncontracted=True, target_dir=root / "target")
                unit, = data["profiles"][0]["units"]
                graph = unit["source_receipt"]["synchronization"]
                return check_order(graph, ("once-init", "fence-seqcst", "mutex-lock", "mutex-drop", "wake"))

            self.assertEqual(check(SOURCE)["status"], "checked")
            self.assertEqual(check(SOURCE.replace("wake.wake();", ""))["status"], "missing")
            for mutation in (SOURCE.replace("SeqCst", "Acquire"),
                             SOURCE.replace("drop(guard);", ""),
                             SOURCE.replace("drop(guard);", "if *guard { drop(guard); }")):
                finding = check(mutation)
                self.assertEqual(finding["status"], "out-of-order")
                self.assertEqual(finding["path"][0], 0)

    def test_loop_must_reestablish_prefix_for_every_wake(self):
        graph = [dict(block=i, cleanup=False, event=event, kind="call", successors=edges)
                 for i, (event, edges) in enumerate([("mutex-lock", [1]), ("mutex-drop", [2]), ("wake", [0])])]
        sequence = ("mutex-lock", "mutex-drop", "wake")
        self.assertEqual(check_order(graph, sequence)["status"], "checked")
        graph[2]["successors"].append(2)
        self.assertEqual(check_order(graph, sequence)["path"], [0, 1, 2, 2])
        self.assertEqual(check_order(graph, sequence, persistent=True)["status"], "checked")
        graph[2]["successors"].append(10)
        self.assertEqual(check_order(graph, sequence)["status"], "unsupported")

    def test_guarded_enum_take_binds_only_same_guard_and_moved_waker(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            manifest = make_workspace(root)
            source = """
use std::{sync::Mutex, task::Waker};
#[derive(Default)]
pub enum State { #[default] Free, Waiting(Option<Waker>), Ready(String) }
pub fn complete(slot: &Mutex<State>, other: &Mutex<State>, data: String) -> bool {
    let mut state = slot.lock().unwrap();
    let mut unrelated = other.lock().unwrap();
    match std::mem::take(&mut *state) {
        State::Waiting(waker) => {
            *state = State::Ready(data);
            drop(state);
            if let Some(w) = waker { w.wake(); }
            true
        }
        old => { *state = old; false }
    }
}
"""

            def extract(text):
                (root / "src/lib.rs").write_text(text)
                data = extract_rust_shared_input(manifest, package="machine_widths",
                                                 include_uncontracted=True, target_dir=root / "target")
                units = {u["qualified_name"].split("::")[-1]: u for u in data["profiles"][0]["units"]}
                self.assertEqual(units["default"]["source_receipt"]["constructor"]["variant"], "Free")
                return units["complete"]["source_receipt"]["guarded_take"]

            def outcomes(text):
                return {(p["input"], p["registered"], p["write"], p["restored"], p["wakes"], p["result"])
                        for p in extract(text)["paths"]}

            self.assertEqual(outcomes(source), {
                ("Waiting", False, "Ready", False, 0, True),
                ("Waiting", True, "Ready", False, 1, True),
                ("Free", None, "Free", True, 0, False),
                ("Ready", None, "Ready", True, 0, False),
            })
            lost = outcomes(source.replace("w.wake()", "drop(w)"))
            self.assertIn(("Waiting", True, "Ready", False, 0, True), lost)
            duplicate = outcomes(source.replace("old; false", "old; true"))
            self.assertIn(("Ready", None, "Ready", True, 0, True), duplicate)
            self.assertIsNone(extract(source.replace("*state = State::Ready", "*unrelated = State::Ready")))

    def test_effects_follow_the_taken_value_into_a_conditional_write(self):
        from cpp_contracts.rust_frontend.effects import at, result, trace_effects

        source = """
pub struct Pending { held: Option<String>, other: Option<String> }
pub fn resume(p: &mut Pending, again: bool) -> Option<String> {
    let item = p.held.take();
    if again {
        p.held = item;
        None
    } else {
        item
    }
}
"""
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            manifest = make_workspace(root)

            def extract(text):
                (root / "src/lib.rs").write_text(text)
                data = extract_rust_shared_input(manifest, package="machine_widths",
                                                 include_uncontracted=True, target_dir=root / "target")
                fn, = data["profiles"][0]["units"]
                return fn["source_receipt"]["effects"]

            graph = extract(source)
            paths = trace_effects(graph)["paths"]
            self.assertEqual(len(paths), 2)
            pending, ready = sorted((path["events"] for path in paths), key=len, reverse=True)
            field = at(("arg", 1), "*", ".held")
            self.assertEqual(pending[0][-1], ("mut", field))
            self.assertEqual(pending[1], ("branch", ("arg", 2), True))
            self.assertEqual(pending[-2], ("write", field, result(0)))
            self.assertEqual(ready[-1], ("return", result(0)))
            wrong = trace_effects(extract(source.replace("p.held =", "p.other =")))
            self.assertFalse(any(pending[-2] in path["events"] for path in wrong["paths"]))
            self.assertEqual(trace_effects(graph, budget=1)["paths"], [])
            graph["blocks"][0]["normal"] = 0
            self.assertEqual(trace_effects(graph)["status"], "unsupported")

    def test_loop_reports_only_origins_read_on_reentry(self):
        from cpp_contracts.rust_frontend.effects import trace_effects

        source = """
pub fn advance(p: &mut u64, mut current: u64, next: u64) -> Option<u64> {
    while current != u64::MAX {
        *p = current;
        current = next;
    }
    Some(current)
}
"""
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            manifest = make_workspace(root)
            (root / "src/lib.rs").write_text(source)
            data = extract_rust_shared_input(manifest, package="machine_widths",
                                             include_uncontracted=True, target_dir=root / "target")
            fn, = data["profiles"][0]["units"]
            graph = fn["source_receipt"]["effects"]
            self.assertEqual(trace_effects(graph)["status"], "unsupported")
            observed = trace_effects(graph, stop_at_backedge=True)
            self.assertEqual(observed["status"], "observed")
            loop, = [p for p in observed["paths"] if "backedge" in p]
            self.assertEqual(loop["restart"], 0)
            self.assertEqual(loop["changed"], ((("arg", 2), ("arg", 3)),))
            self.assertEqual(loop["events"][-1], ("write", ("at", ("arg", 1), "*"), ("arg", 2)))

    def test_paired_publication_requires_two_sc_fences(self):
        from cpp_contracts.rust_frontend.synchronization import publication_pair

        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            manifest = make_workspace(root)
            (root / "src/lib.rs").write_text("""
use std::sync::{OnceLock, atomic::{Ordering, fence}};
pub fn publish(a: &OnceLock<bool>, b: &OnceLock<bool>) -> bool {
    a.get_or_init(|| true);
    fence(Ordering::SeqCst);
    b.get().is_some()
}
pub fn weak(a: &OnceLock<bool>, b: &OnceLock<bool>) -> bool {
    b.get_or_init(|| true);
    fence(Ordering::AcqRel);
    a.get().is_some()
}
pub fn late(a: &OnceLock<bool>, b: &OnceLock<bool>) -> bool {
    b.get_or_init(|| true);
    let got = a.get().is_some();
    fence(Ordering::SeqCst);
    got
}
""")
            data = extract_rust_shared_input(manifest, package="machine_widths",
                                             include_uncontracted=True, target_dir=root / "target")
            sides = {u["source_receipt"]["def_path"]: (u["source_receipt"]["synchronization"], "once-init", "once-read")
                     for u in data["profiles"][0]["units"]}
            sc = sides["publish"]
            positive = publication_pair(sc, sc)
            self.assertEqual(positive["status"], "conditional", positive)
            self.assertEqual(len(positive["permitted"]), 4)
            self.assertFalse(positive["counterexample"])
            for pair in ((sides["weak"], sc), (sc, sides["weak"])):
                negative = publication_pair(*pair)
                self.assertEqual(negative["status"], "violated")
                self.assertEqual(negative["counterexample"], {
                    "first_fence": None, "left_observes": False, "right_observes": False})
            self.assertEqual(publication_pair(sc, sides["late"])["status"], "unsupported")

    def test_guard_release_belongs_to_the_acquired_mutex_before_wake(self):
        from cpp_contracts.rust_frontend.synchronization import check_mutex_guards

        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            manifest = make_workspace(root)

            def check(finish):
                (root / "src/lib.rs").write_text("""
use std::sync::Mutex;
pub fn update(a: &Mutex<bool>, b: &Mutex<bool>, w: std::task::Waker, early: bool) {
    let mut first = a.lock().unwrap();
    *first = true;
    if early { return; }
    let mut second = b.lock().unwrap();
    *second = false;
    drop(second);
    FINISH
}
""".replace("FINISH", finish))
                data = extract_rust_shared_input(manifest, package="machine_widths",
                                                 include_uncontracted=True, target_dir=root / "target")
                unit, = data["profiles"][0]["units"]
                return check_mutex_guards(unit["source_receipt"]["effects"])

            good = check("drop(first); w.wake();")
            self.assertEqual(good["status"], "checked", good)
            short, long = sorted(good["paths"], key=lambda p: len(p["guards"]))
            self.assertEqual(len(short["guards"]), 1)
            a, b = long["guards"]
            self.assertNotEqual(a["mutex"], b["mutex"])
            self.assertNotEqual(a["release"], b["release"])
            self.assertTrue(a["uses"] and b["uses"])
            self.assertEqual(check("w.wake(); drop(first);")["reason"], "wake while holding a mutex")
            self.assertEqual(check("std::mem::forget(first); w.wake();")["reason"], "unmodeled guard transfer")
