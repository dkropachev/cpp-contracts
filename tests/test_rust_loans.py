"""Live rustc projections and changes rejected before proof credit."""

from copy import deepcopy
from pathlib import Path
import subprocess
import tempfile
import unittest

from cpp_contracts.rust_frontend.coverage import PINNED_NIGHTLY, inventory_workspace
from cpp_contracts.rust_frontend.loans import check_delegate, check_prefix, copy_implementations
from cpp_contracts.verification.loans import _generate, loan_plan, verify_loans
from cpp_contracts.verification.trace import TransferFailure
from cpp_contracts.verification.transfer import certificate_digest, check_certificate
from tests.test_rust_source_proofs import ROOT, TOOLS


SOURCE = """
#[derive(Clone, Copy)]
pub struct Inner { pub a: u16, pub b: u32 }
pub struct State { pub inner: Inner, pub bytes: Vec<u8>, pub old: Option<Vec<u8>> }
pub fn set(s: &mut State, n: u16) { s.inner.a = n; }
pub fn replace(s: &mut State, v: Vec<u8>) { s.old = Some(v); }
pub fn lend(s: &mut State) -> &mut Inner { &mut s.inner }
pub fn view(s: &State) -> &[u8] { &s.bytes[..] }
pub fn split(s: &mut State) -> (&mut u16, &mut u32) { (&mut s.inner.a, &mut s.inner.b) }
"""
INDEX = ("alloc", "<std::vec::Vec<T, A> as std::ops::Index<I>>::index")


class LoanTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            manifest = root / "Cargo.toml"
            manifest.write_text('[package]\nname="demo"\nversion="0.1.0"\nedition="2021"\n')
            (root / "src").mkdir()
            (root / "src/lib.rs").write_text(SOURCE)
            subprocess.run(["cargo", "+" + PINNED_NIGHTLY, "generate-lockfile", "--offline"], cwd=root, check=True)
            cls.profiles = inventory_workspace(manifest, packages=["demo"])["profiles"]

    def method(self, name, index=0):
        (key, row), = [(k, r) for k, r in self.profiles[index]["definitions"].items() if r["name"] == "demo::" + name]
        return key, deepcopy(row)

    def test_nested_and_replacement(self):
        for i, profile in enumerate(self.profiles):
            plan = check_prefix(*self.method("set", i))
            self.assertEqual(plan["stop"], "return")
            write = plan["accesses"][-1]
            self.assertEqual((write["fields"], write["value"]), ([".inner", ".a"], {"argument": 2}))
            self.assertEqual(len(write["siblings"]), 3)
            plan = check_prefix(*self.method("replace", i))
            self.assertEqual(plan["stop"], "normal return after drop")
            self.assertTrue(plan["accesses"][-1]["replaces"])
            self.assertEqual(plan["accesses"][-1]["value"], {"Some": {"argument": 2}})
            marker, = profile["unsafe_impls"]
            self.assertIn((marker["unit"], marker["self_adt"]), copy_implementations(profile))

    def test_expired_input_and_overlap(self):
        key, row = self.method("view")
        check_delegate(key, row, ".bytes", INDEX, full=True)
        w = row["loans"]
        local, = w["end"]["args"][0]["move"]
        w["entry"].append({"dead": local})
        with self.assertRaisesRegex(ValueError, "expired loan"):
            check_delegate(key, row, ".bytes", INDEX, full=True)
        key, row = self.method("split")
        first, second = check_prefix(key, row)["accesses"]
        self.assertNotEqual(first["offset"], second["offset"])
        loans = [stmt["value"] for stmt in row["loans"]["entry"] if stmt.get("value", {}).get("mut", [0])[0] == 1]
        loans[1]["mut"] = loans[0]["mut"]
        with self.assertRaisesRegex(ValueError, "overlapping mutable access"):
            check_prefix(key, row)

    def test_wrong_offset_or_shared_access(self):
        key, row = self.method("set")
        fields = row["loans"]["arguments"][0]["layout"]["fields"]
        fields[0]["offset"] = fields[1]["offset"]
        with self.assertRaisesRegex(ValueError, "field offset"):
            check_prefix(key, row)
        key, row = self.method("lend")
        row["loans"]["arguments"][0]["mode"] = "shared"
        with self.assertRaisesRegex(ValueError, "shared argument"):
            check_prefix(key, row)

    @unittest.skipUnless(TOOLS.antt.is_file() and TOOLS.antt_core.is_file(), "requires pinned proof image")
    def test_dual_replay_and_bad_extent(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            for i, profile in enumerate(self.profiles):
                keys = [self.method(n, i)[0] for n in ("set", "lend", "view", "split", "replace")]
                folder = root / profile["id"]
                result = verify_loans(profile, keys, ROOT / "environment/toolchain.lock.json", folder, TOOLS)
                self.assertEqual(result["claims"].keys(), set(keys))
                certificate_digest(folder, result, "loans")
            plan = loan_plan(profile, [keys[0]])
            write = plan["claims"][keys[0]]["accesses"][-1]
            write["offset"] = write["extent"]
            source, _ = _generate(plan, "bad")
            negative = root / "negative"
            negative.mkdir()
            (negative / "spec.json").write_text("{}")
            with self.assertRaises(TransferFailure) as failure:
                check_certificate({"kernels": {}}, negative, TOOLS, "bad", source, project="loans", modules=[])
            self.assertEqual(failure.exception.stage, "elaboration")
            self.assertIn("TypeMismatch", (negative / "antt.log").read_text())
