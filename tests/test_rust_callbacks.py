"""Callback observations must survive deduplication and edits to receiver or capture."""

from copy import deepcopy
from pathlib import Path
import subprocess
import tempfile
import unittest

from cpp_contracts.rust_frontend.callbacks import callback_contract, callback_obligations, callback_result
from cpp_contracts.rust_frontend.coverage import inventory_workspace, PINNED_NIGHTLY, RustExtractionError


class Callbacks(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        work = tempfile.TemporaryDirectory()
        cls.addClassCleanup(work.cleanup)
        root = Path(work.name)
        manifest = root / "Cargo.toml"
        manifest.write_text('[package]\nname="callbacks"\nversion="0.1.0"\nedition="2021"\n')
        (root / "src").mkdir()
        (root / "src/lib.rs").write_text("""
            pub trait Policy {
                fn decide(&mut self) -> Option<u8> { None }
            }
            pub struct Override;
            impl Policy for Override {
                fn decide(&mut self) -> Option<u8> { Some(42) }
            }
            pub fn twice(p: &mut dyn Policy) { p.decide(); p.decide(); }
            pub fn forward(n: u8, cb: fn(u8) -> u8) -> Result<(), u8> {
                let f = || Err(cb(n));
                f()
            }
            pub fn identity(n: u8) -> u8 { n }
            pub fn explicit(n: u8) -> Result<(), u8> { forward(n, identity) }
            pub fn other(cb: fn(u8) -> u8, n: u8) -> Result<(), u8> { forward(n, cb) }
        """)
        subprocess.run(["cargo", "+" + PINNED_NIGHTLY, "generate-lockfile", "--offline"],
                       cwd=root, check=True)
        cls.profiles = inventory_workspace(manifest, packages=["callbacks"])["profiles"]

    def test_both_calls_keep_receiver_and_override(self):
        for profile in self.profiles:
            rows = callback_obligations(profile)
            site, = [rec for key, rec in rows.items() if isinstance(key, tuple)
                     and key[2].startswith("callbacks::Policy::decide ")]
            self.assertEqual(site["default"], site["method"])
            target, = site["overrides"]
            self.assertEqual(profile["definitions"][target]["implements"], site["method"])
            self.assertEqual(len(site["sites"]), 2)
            self.assertEqual({s["receiver"]["mode"] for s in site["sites"]}, {"unique"})
            self.assertIn("admissible", site["gap"])
            contract = callback_contract(site)
            self.assertEqual(contract["provider"], "unproved")
            self.assertCountEqual(contract["local_candidates"], [site["default"], target])

    def test_pointer_and_capture(self):
        for profile in self.profiles:
            rows = callback_obligations(profile)
            defs = profile["definitions"]
            owner, = [k for k, r in defs.items() if r["name"].endswith("forward::{closure#0}")]
            env, = rows[owner]["environments"]
            self.assertEqual([field["type"] for field in env["fields"]], ["&fn(u8) -> u8", "&u8"])
            self.assertEqual([b["names"] for b in env["borrows"]], [["cb"], ["n"]])
            _, call, result = callback_result(defs[owner])
            self.assertEqual(call[0], rows[owner, "indirect-call", "fn(u8) -> u8"]["sites"][0]["block"])
            self.assertEqual(result, ("construct", "std::result::Result", "Err", ("result",)))
            names = {r["name"]: r for r in defs.values()}
            for caller in ("explicit", "other"):
                site, = names["callbacks::" + caller]["boundaries"]["calls"]
                origin = site["pointers"][0]["reified"]
                if caller == "other":
                    self.assertIsNone(origin)
                else:
                    self.assertEqual(defs[origin["id"]]["name"], "callbacks::identity")

    def test_missing_call_or_capture(self):
        for suffix, part, reason in (("::twice", "calls", "missing or ambiguous dispatch"),
                                     ("::forward", "captures", "missing environment construction")):
            altered = deepcopy(self.profiles[0])
            row, = [r for r in altered["definitions"].values() if r["name"].endswith(suffix)]
            row["boundaries"][part].clear()
            with self.assertRaisesRegex(RustExtractionError, reason):
                callback_obligations(altered)
