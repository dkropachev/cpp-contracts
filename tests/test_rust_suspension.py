"""Relate nested coroutine bodies to the compiler's actual dispatch cases."""

from copy import deepcopy
from pathlib import Path
import tempfile
import unittest

from cpp_contracts.rust_frontend import extract_rust_shared_input
from cpp_contracts.rust_frontend.suspension import link_states
from tests.test_rust_integers import make_workspace

SOURCE = """
pub async fn waiting(x: u64) -> u64 {
    let guard = String::from("connected");
    let y = std::future::ready(x).await;
    let z = async move { std::future::ready(y).await }.await;
    drop(guard);
    z
}
"""


class RustSuspensionTests(unittest.TestCase):
    def test_nested_awaits_retain_their_own_saved_fields_and_drop_paths(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            manifest = make_workspace(root)
            (root / "src/lib.rs").write_text(SOURCE)
            bundle = extract_rust_shared_input(manifest, package="machine_widths",
                                               include_uncontracted=True, target_dir=root / "target")
            unit, = bundle["profiles"][0]["units"]
            self.assertEqual(unit["extraction_status"], "unsupported")
            frames = unit["source_receipt"]["coroutines"]
            self.assertEqual(len(frames), 2)
            outer, inner = sorted(frames, key=lambda f: len(f["def_path"]))
            self.assertNotEqual(outer["def_hash"], inner["def_hash"])
            guard = next(field["index"] for field in outer["saved"] if field["type"].endswith("::String"))
            for frame, count in ((outer, 2), (inner, 1)):
                links = frame["dispatch"]
                self.assertEqual(links, link_states(frame))
                self.assertEqual(links["status"], "linked", links)
                self.assertEqual(len(links["states"]), count)
                self.assertEqual(sum(b["kind"] == "poll" for b in frame["blocks"]), count)
                for state in links["states"]:
                    self.assertNotEqual(state["resume"], state["cancel"])
                    if frame is outer:
                        self.assertIn(guard, state["saved"])
            broken = deepcopy(outer)
            broken["drop_blocks"][0]["cases"].pop()
            self.assertEqual(link_states(broken)["status"], "unsupported")
            broken = deepcopy(outer)
            broken["variants"][3]["fields"].append(999)
            self.assertEqual(link_states(broken)["status"], "unsupported")
