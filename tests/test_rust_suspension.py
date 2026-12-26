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

    def test_reservations_follow_the_true_edge_through_yield_and_backedge(self):
        from cpp_contracts.rust_frontend.suspension import check_reservations

        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            manifest = make_workspace(root)

            def check(launch):
                (root / "src/lib.rs").write_text("""
fn reserve(x: bool) -> bool { x }
fn consume() {}
pub async fn run(x: bool) {
    consume();
    loop {
        if reserve(x) {
            std::future::ready(()).await;
            consume();
            EXTRA
        } else { break; }
    }
}
""".replace("EXTRA", launch))
                data = extract_rust_shared_input(manifest, package="machine_widths",
                                                  include_uncontracted=True, target_dir=root / "target")
                receipts = {u["qualified_name"].split("::")[-1]: u["source_receipt"]
                            for u in data["profiles"][0]["units"]}
                frame, = receipts["run"]["coroutines"]
                args = (frame, receipts["reserve"]["def_hash"], receipts["consume"]["def_hash"])
                self.assertEqual(check_reservations(*args)["status"], "unreserved")
                return check_reservations(*args, initial=1)

            passed = check("")
            self.assertEqual(passed["status"], "checked", passed)
            self.assertEqual(len(passed["uses"]), 2)
            self.assertEqual(check("consume();")["status"], "unreserved")

    def test_pending_result_must_reenter_and_cancel_the_saved_future(self):
        from cpp_contracts.rust_frontend.suspension import check_await_paths

        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            manifest = make_workspace(root)
            (root / "src/lib.rs").write_text("""
pub async fn run(job: std::pin::Pin<Box<dyn std::future::Future<Output=u64>>>) -> u64 {
    job.await
}
""")
            data = extract_rust_shared_input(manifest, package="machine_widths",
                                             include_uncontracted=True, target_dir=root / "target")
            frame, = data["profiles"][0]["units"][0]["source_receipt"]["coroutines"]
            report = check_await_paths(frame)
            self.assertEqual(report["status"], "checked", report)
            state, = report["states"]
            for graph, block, key, wrong in [
                ("poll_blocks", "pending_return", "saved_variant", 1),
                ("poll_blocks", "pending_return", "result_variant", "Ready"),
                ("drop_blocks", "drop", "drop_type", "other"),
                ("drop_blocks", "drop", "variant", 2),
                ("blocks", "poll", "poll_cases", {}),
            ]:
                changed = deepcopy(frame)
                changed[graph][state[block]][key] = wrong
                self.assertEqual(check_await_paths(changed)["status"], "unsupported")

            for key, wrong in [("field", state["field"] + 1), ("variant", 4), ("needs_drop", False),
                               ("path", []), ("type", "another future")]:
                changed = deepcopy(frame)
                changed["poll_blocks"][state["pin"]["block"]]["saved_pin"][key] = wrong
                self.assertEqual(check_await_paths(changed)["status"], "unsupported")

    def test_live_wait_progress_requires_each_runtime_premise_and_ready_return(self):
        from cpp_contracts.rust_frontend.progress import check_poll_progress

        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            manifest = make_workspace(root)
            (root / "src/lib.rs").write_text("""
type Job = std::pin::Pin<Box<dyn std::future::Future<Output=u64>>>;
pub async fn run(first: Job, second: Job) -> u64 {
    let other = second;
    first.await;
    other.await
}
""")
            data = extract_rust_shared_input(manifest, package="machine_widths",
                                             include_uncontracted=True, target_dir=root / "target")
            frame, = data["profiles"][0]["units"][0]["source_receipt"]["coroutines"]
            premises = {3: "First job settles", 4: "Second job settles"}
            proof = check_poll_progress(frame, premises)
            self.assertEqual(proof["status"], "conditional", proof.get("reason"))
            self.assertEqual(len(proof["omitted"]), 8)
            for violation in proof["omitted"].values():
                self.assertEqual(violation["status"], "violated")
                self.assertTrue(violation["cycle"])
            first, second = proof["awaits"]["states"]
            self.assertEqual(len(first["cancellation"]), 2)
            self.assertEqual(first["lowered_type"], second["lowered_type"])
            broken = deepcopy(frame)
            broken["drop_blocks"][first["drop"]]["field"] = first["cancellation"][1]["field"]
            self.assertEqual(check_poll_progress(broken, premises)["status"], "unsupported")
            revised = check_poll_progress(frame, {**premises, 3: "Changed premise"})
            self.assertNotEqual(proof["fingerprint"], revised["fingerprint"])
            self.assertEqual(check_poll_progress(frame, {3: "One"})["status"], "unsupported")
            self.assertEqual(check_poll_progress(frame, premises, budget=1)["status"], "unsupported")
            for change in (dict(result_variant="Pending"), dict(saved_variant=4),
                           dict(kind="goto", successors=[first["pin"]["block"]])):
                broken = deepcopy(frame)
                done, = [b for b in broken["poll_blocks"] if b.get("result_variant") == "Ready"]
                done.update(change)
                self.assertNotEqual(check_poll_progress(broken, premises)["status"], "conditional")

    def test_next_selection_is_weaker_than_termination(self):
        from cpp_contracts.rust_frontend.progress import check_poll_progress

        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            manifest = make_workspace(root)
            (root / "src/lib.rs").write_text("""
pub async fn run() {
    loop { std::future::ready(()).await; }
}
""")
            data = extract_rust_shared_input(manifest, package="machine_widths",
                                             include_uncontracted=True, target_dir=root / "target")
            frame, = data["profiles"][0]["units"][0]["source_receipt"]["coroutines"]
            premises = {3: "Ready immediately"}
            proof = check_poll_progress(frame, premises, one_step=True)
            self.assertEqual(proof["status"], "conditional", proof.get("reason"))
            self.assertFalse(proof["awaits"]["states"][0]["pin"]["needs_drop"])
            forever = check_poll_progress(frame, premises)
            self.assertEqual(forever["status"], "violated", forever.get("reason"))
            self.assertTrue(forever["fair_paths"]["cycle"])

    def test_promoted_enum_payload_and_permit_follow_distinct_branches(self):
        from cpp_contracts.rust_frontend.effects import at, result
        from cpp_contracts.rust_frontend.suspension import trace_poll_paths

        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            manifest = make_workspace(root)
            (root / "src/lib.rs").write_text("""
fn reserve() -> Result<u32, ()> { Ok(1) }
fn submit(x: u32) -> u32 { x }
pub async fn run() -> u32 {
    match reserve() {
        Ok(x) => submit(x),
        Err(_) => std::future::ready(0).await,
    }
}
""")
            bundle = extract_rust_shared_input(manifest, package="machine_widths",
                                               include_uncontracted=True, target_dir=root / "target")
            unit, = [u for u in bundle["profiles"][0]["units"] if u["qualified_name"].endswith("::run")]
            from cpp_contracts.rust_frontend.inventory import internal_call_sites
            target, = [u for u in bundle["profiles"][0]["units"] if u["qualified_name"].endswith("::submit")]
            frame, = unit["source_receipt"]["coroutines"]
            site, = internal_call_sites(unit, target)
            self.assertEqual(site["frame"], frame["def_hash"])
            changed = deepcopy(target)
            changed["source_receipt"]["def_hash"] = "changed"
            self.assertFalse(internal_call_sites(unit, changed))
            trace = trace_poll_paths(frame)
            self.assertEqual(trace["status"], "observed", trace)
            success, = [p for p in trace["paths"] if p["events"][1] == ("branch", result(0), "Ok")]
            submit, = [e for e in success["events"] if e[0] == "call" and e[2].endswith("submit")]
            self.assertEqual(submit[3:], (at(result(0), "Ok", 0),))
            waiting, = [p for p in trace["paths"] if p["events"][-1][0] == "suspend"]
            self.assertEqual(waiting["events"][1], ("branch", result(0), "Err"))
            self.assertEqual(trace_poll_paths(frame, budget=1)["status"], "unsupported")
            broken = deepcopy(frame)
            broken["blocks"][0]["facts"] = None
            self.assertEqual(trace_poll_paths(broken)["status"], "unsupported")
