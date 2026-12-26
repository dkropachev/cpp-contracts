"""Real generic Rust, kernel replay and ownership counterexamples."""

from copy import deepcopy
import json
from pathlib import Path
import shutil
import tempfile
import unittest

from cpp_contracts.rust_frontend import extract_rust_shared_input
from cpp_contracts.rust_frontend.collections import (
    Buffer, PREMISES, RULES, _proposition, derive_collections, verify_collections,
)
from cpp_contracts.shared.schema import unit_fingerprint
from cpp_contracts.verification.temporal import ModelClaim, verify_safety_model
from tests.test_rust_source_proofs import ROOT, TOOLS

FIXTURE = ROOT / "tests/fixtures/collections"
LOCK = ROOT / "environment/toolchain.lock.json"
PROOFS = TOOLS.antt.is_file() and TOOLS.antt_core.is_file()
CONTRACTS = {
    "consume": {"0": [1, 2], "1": [0, 0]},
    "empty": {"normal": [0]},
    "borrow": {"normal": [1]},
    "pause": {"cancel": [], "resume": [], "ready": []},
    "upgrade": {"normal": [1]},
}


class CollectionTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.src = self.root / "collections"
        shutil.copytree(FIXTURE, self.src, ignore=shutil.ignore_patterns("target", "Cargo.lock"))
        self.manifest = self.src / "Cargo.toml"
        self.lib = self.src / "src/lib.rs"
        self.source = self.lib.read_text()
        self.cargo = dict(package="collections", target_dir=self.root / "target")

    def extract(self):
        bundle = extract_rust_shared_input(self.manifest, include_uncontracted=True, **self.cargo)
        units = {u["source_receipt"]["def_path"]: u for u in bundle["profiles"][0]["units"]}
        return bundle, units

    def paths(self):
        bundle, units = self.extract()
        return {name: derive_collections(bundle, units[name], contract)["paths"]
                for name, contract in CONTRACTS.items()}

    def test_buffer_invariants(self):
        self.assertTrue(Buffer(7, 1, 2, 2, True).exclusive)
        for invalid in [(0, 1, 3, 2, True), (1, -1, 1, 2, False), (True, 0, 0, 0, True),
                        (1, 0, 0, 1, 0), (1, 1, -1, 0, True)]:
            with self.assertRaises(ValueError):
                Buffer(*invalid)

    def test_observed_paths(self):
        paths = self.paths()
        full = paths["consume"]["0"]["events"]
        self.assertEqual([e for e in full if e[0] == "push"], [["push", 3, 1, 1], ["push", 4, 2, 2]])
        self.assertEqual(full[-2:], [["retain", 3, 1], ["retain", 4, 2]])
        early = paths["consume"]["1"]["events"]
        self.assertIn(["expired", 2, 1], early)
        self.assertIn(["drain", 4, 2, True], early)
        self.assertIn(["exhausted"], paths["empty"]["normal"]["events"])
        self.assertIn(["acquire", 2, 1], paths["upgrade"]["normal"]["events"])
        self.assertIn(["clone_at", 1, 0, 1, 1], paths["borrow"]["normal"]["events"])
        for mode in ("cancel", "resume"):
            events = paths["pause"][mode]["events"]
            self.assertEqual(events[-3:], [["park"], ["drain", 2, 2, True], ["close"]])

    def test_reject_unsupported_rust(self):
        for old, new in [
            ("&v[0]", "&v[1]"),
            ("drop(out);", "std::mem::forget(out);"),
            ("drop(first);", "std::hint::black_box(first);"),
            ("v.into_iter().next()", "v.into_iter().rev().next()"),
        ]:
            self.assertIn(old, self.source)
            self.lib.write_text(self.source.replace(old, new, 1))
            with self.subTest(new=new), self.assertRaises(ValueError):
                self.paths()

    def test_reject_unrelated_async_body_and_wrong_captures(self):
        bundle, units = self.extract()
        unit = units["pause"]
        ctor = unit["source_receipt"]["effects"]["blocks"][0]["statements"][0]["value"]
        ctor["captures"][:2] = [{"move": [2]}, {"move": [1]}]
        unit["unit_fingerprint"] = unit_fingerprint(unit)
        with self.assertRaisesRegex(ValueError, "async constructor"):
            derive_collections(bundle, unit, CONTRACTS["pause"])

        wrapper = self.source.replace("pub async fn pause", "pub fn pause")
        wrapper = wrapper.replace("gate: F) {", "gate: F) { let future = async move {")
        wrapper = wrapper.replace("drop(it);", "drop(it); }; std::mem::forget(future);")
        self.lib.write_text(wrapper)
        bundle, units = self.extract()
        self.assertEqual(len(units["pause"]["source_receipt"]["coroutines"]), 1)
        with self.assertRaisesRegex(ValueError, "direct async"):
            derive_collections(bundle, units["pause"], CONTRACTS["pause"])

    def test_reject_nested_option_results(self):
        for name, old in (("empty", "v.into_iter().next()"), ("borrow", "Some(Arc::clone(r))")):
            with self.subTest(name=name):
                prefix, body = self.source.split(f"pub fn {name}")
                body = body.replace("Option<Arc<T>>", "Option<Option<Arc<T>>>", 1)
                self.lib.write_text(prefix + f"pub fn {name}" + body.replace(old, f"Some({old})", 1))
                bundle, units = self.extract()
                with self.assertRaisesRegex(ValueError, "only Some"):
                    derive_collections(bundle, units[name], CONTRACTS[name])

    def test_durable_failures(self):
        for status, mutation, message in [
            ("unsupported", self.source.replace("drop(first);", "std::mem::forget(first);"),
             "unsupported call"),
            ("tool-error", self.source + "\ncompile_error!(\"build failed\");", "Cargo extraction failed"),
        ]:
            with self.subTest(status=status):
                self.lib.write_text(mutation)
                root = self.root / status
                report = verify_collections(self.manifest, {"consume": CONTRACTS["consume"]},
                                            LOCK, root, TOOLS, **self.cargo)
                self.assertEqual(report, json.loads((root / "report.json").read_text()))
                self.assertEqual(report["status"], status)
                self.assertIn(message, report["reason"])
                self.assertFalse(report["passed"])
                self.assertEqual(report["source_correspondence"], "unproved")

    def test_source_and_path_binding(self):
        bundle, units = self.extract()
        with self.assertRaisesRegex(ValueError, "path contracts"):
            derive_collections(bundle, units["consume"], {"0": [1, 2]})
        unit = units["consume"]
        calls = [b for b in unit["source_receipt"]["effects"]["blocks"] if "collection_impl" in b]
        calls[0]["collection_impl"]["name"] = "unrelated::clone"
        unit["unit_fingerprint"] = unit_fingerprint(unit)
        with self.assertRaisesRegex(ValueError, "unsupported impl"):
            derive_collections(bundle, unit, CONTRACTS["consume"])
        unit["source_receipt"]["def_hash"] = "different"
        with self.assertRaisesRegex(ValueError, "compiler-selected"):
            derive_collections(bundle, unit, CONTRACTS["consume"])

    @unittest.skipUnless(PROOFS, "requires pinned proof image")
    def test_fresh_source_and_both_kernels(self):
        result = verify_collections(self.manifest, CONTRACTS, LOCK, self.root / "positive", TOOLS, **self.cargo)
        self.assertTrue(result["passed"], result.get("reason"))
        self.assertEqual(result["status"], "checked")
        self.assertEqual(result["source_correspondence"], "checked")
        self.assertEqual(set(result["frames"]["pause"]["kernels"]), {"new", "proved"})
        self.assertEqual(set(result["safety"]["kernels"]), {f"ownership_{i}" for i in range(8)} | {"repeat_pending"})
        # Real Rust taking the right two elements but returning them in reverse.
        self.lib.write_text(self.source.replace("(out, it.next())", "(it.next(), out)"))
        result = verify_collections(self.manifest, {"consume": CONTRACTS["consume"]}, LOCK,
                                    self.root / "reversed", TOOLS, **self.cargo)
        self.assertEqual(result["source_correspondence"], "checked")
        self.assertFalse(result["passed"])
        self.assertEqual(result["status"], "unproved")
        self.assertEqual(result["safety"]["elaboration"]["status"], "unproved")

    @unittest.skipUnless(PROOFS, "requires pinned proof image")
    def test_kernel_counterexamples(self):
        # Check rejection by computation of false. A malformed proof or
        # unrelated elaboration error cannot pass a negative control.
        paths = self.paths()
        cases = [
            ("growth", "consume", "0", ["push", 4, 2, 2], [["push", 4, 2, 1]]),
            ("order", "consume", "0", ["take", 3, 1], [["take", 4, 2]]),
            ("bounds", "borrow", "normal", ["index", 1, 0, 1, 1], [["index", 1, 1, 1, 1]]),
            ("invented_loan", "borrow", "normal", ["index", 1, 0, 1, 1], []),
            ("stale", "borrow", "normal", ["clone_at", 1, 0, 1, 1], [["clone_at", 0, 0, 1, 1]]),
            ("alias", "borrow", "normal", ["clone_at", 1, 0, 1, 1], [["duplicate", 1, 1]]),
            ("lost", "borrow", "normal", ["retain", 2, 1], []),
            ("dead", "consume", "1", ["expired", 2, 1], [["acquire", 2, 1], ["release", 5, 1, True]]),
            ("mid_drop", "pause", "cancel", ["drain", 2, 2, True], [["drain", 2, 2, True], ["exhausted"]]),
            ("weak", "upgrade", "normal", ["unweak", 2, 1], []),
            ("early_drop", "upgrade", "normal", ["drain", 1, 1, False], [["drain", 1, 1, True]]),
            ("double_drop", "consume", "1", ["release", 3, 1, True], [["release", 3, 1, True]] * 2),
            ("partial", "pause", "cancel", ["drain", 2, 2, True], []),
            ("empty", "empty", "normal", ["exhausted"], [["take", 1, 1]]),
        ]
        model = RULES.read_text()
        claims = []
        for label, name, arm, event, replacement in cases:
            path = deepcopy(paths[name][arm])
            index = path["events"].index(event)
            path["events"][index:index + 1] = replacement
            if label == "lost":
                path["expected"] = []  # No returned owner to account for the missing release.
            if label == "order":
                path["events"][index + 1] = ["take", 3, 1]
            theorem = f"reject_{label}"
            model += f"\npub {theorem} : So (not {_proposition(path)})\n{theorem} = refl\n"
            claims.append(ModelClaim(theorem, f"Reject {label}", PREMISES, {}))
        source = self.root / "Rejected.antt"
        source.write_text(model)
        result = verify_safety_model(source, claims, LOCK, self.root / "controls", TOOLS)
        self.assertTrue(result["passed"], Path(result["elaboration"]["log"]).read_text())
