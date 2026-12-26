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
