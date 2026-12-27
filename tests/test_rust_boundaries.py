"""Live Rust boundary extraction, concrete replay and dual-kernel checks."""

from dataclasses import replace
import json
from pathlib import Path
import shutil
import tempfile
import unittest
from unittest.mock import patch

from cpp_contracts.rust_frontend.boundaries import (
    BoundaryInventory, FillContract, Pointer, _check_root, check_fill, verify_fill,
)
from cpp_contracts.rust_frontend.collections import Buffer
from cpp_contracts.rust_frontend.coverage import inventory_workspace
from cpp_contracts.rust_frontend.extract import RustExtractionError
from cpp_contracts.verification import ProofTools

ROOT = Path(__file__).resolve().parents[1]
FIXTURE = ROOT / "tests/fixtures/boundaries"
TOOLS = ProofTools(Path("/opt/rattle/rattle"), Path("/usr/local/bin/antt"),
                   Path("/usr/local/bin/antt-core"), Path("/usr/local/bin/bazel"))


class TraceTests(unittest.TestCase):
    def setUp(self):
        self.buffer = Buffer(5, 3, 1, 4, True)
        self.pointer = Pointer(5, 3, 0x1001, 3, 7)

    def run_trace(self, buf=None, ptr=None, writes=((7, 1),), status=1, **kw):
        return check_fill(buf or self.buffer, ptr or self.pointer, base=0x1000,
                          thread=7, writes=writes, status=status, **kw)

    def test_partial_and_error(self):
        self.assertEqual(self.run_trace(), replace(self.buffer, initialized=2))
        self.assertEqual(self.run_trace(status=-1), self.buffer)
        self.assertEqual(self.run_trace(writes=((7, 1), (7, 2), (7, 3)), status=3),
                         replace(self.buffer, initialized=4))

    def test_zero_length_forbids_writes_and_null(self):
        full = replace(self.buffer, initialized=4)
        end = replace(self.pointer, address=0x1004, extent=0)
        self.assertEqual(self.run_trace(full, end, (), 0), full)
        with self.assertRaises(ValueError):
            self.run_trace(full, end, ((7, 4),), 1)
        with self.assertRaises(ValueError):
            check_fill(Buffer(1, 1, 0, 0, True), Pointer(1, 1, 0, 0, 7),
                       base=0, thread=7, writes=(), status=0)

    def test_provenance_lifetime_alias_thread_alignment_extent(self):
        for change in (dict(allocation=6), dict(epoch=2), dict(thread=9),
                       dict(address=0x1002), dict(extent=4), dict(extent=-1)):
            with self.subTest(change=change), self.assertRaises(ValueError):
                self.run_trace(ptr=replace(self.pointer, **change))
        with self.assertRaises(ValueError):
            self.run_trace(buf=replace(self.buffer, exclusive=False))
        with self.assertRaisesRegex(ValueError, "misaligned"):
            self.run_trace(alignment=2)
        with self.assertRaises(ValueError):
            check_fill(self.buffer, replace(self.pointer, address=65534), base=65533,
                       thread=7, writes=(), status=0, pointer_width=16)

    def test_overstated_prefix_and_disallowed_actions(self):
        for status in (2, 0, -2, True):
            with self.subTest(status=status), self.assertRaises(ValueError):
                self.run_trace(status=status)
        for event in ((8, 1), (7, 2), (7, 0), ("read", 1), ("unwind",), ("retain",), ("free",)):
            with self.subTest(event=event), self.assertRaises(ValueError):
                self.run_trace(writes=(event,), status=-1)


class CompilerTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        temp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(temp.cleanup)
        cls.work = Path(temp.name)
        cls.manifest = cls.copy("original")
        cls.report = cls.compile(cls.manifest)
        cls.contracts = []
        for profile in ("dev", "release"):
            index = BoundaryInventory(cls.report, profile)
            site, = (s for s in index.reachable(index.graph.roots) if s["kind"] == "ffi-call")
            # The test trusts the checked-in mock, pinned to the exact rlib
            # compiled in this temporary workspace for each profile.
            cls.contracts.append(FillContract("path+<workspace>/provider#mock-fill@1.2.0",
                                             "mock_fill::fill", site["artifact_sha256"], profile))

    @classmethod
    def copy(cls, folder):
        return shutil.copytree(FIXTURE, cls.work / folder,
                               ignore=shutil.ignore_patterns("target", "build")) / "Cargo.toml"

    @staticmethod
    def compile(manifest):
        return inventory_workspace(manifest, packages=["buffer-client"])

    def test_calls_propagate_to_parent_in_both_profiles(self):
        for profile in ("dev", "release"):
            index = BoundaryInventory(self.report, profile)
            checked = _check_root(index, "buffer_client::forward", self.contracts)
            self.assertEqual(len(checked["chain"]), 2)
            self.assertEqual(len(checked["trusted"]), 3)
            parent, child = checked["chain"]
            sites = list(index.reachable([parent]))
            block, = (s for s in sites if s["kind"] == "unsafe-block")
            self.assertIn(parent, block["callers"])
            call, = (s for s in sites if s["kind"] == "ffi-call")
            self.assertEqual(call["owner"], child)
            self.assertEqual(call["provider"], self.contracts[0].package_id)
            self.assertTrue(call["unsafe"])

    def test_version_signature_ownership_errors_and_artifact_must_match(self):
        index = BoundaryInventory(self.report, "dev")
        with self.assertRaisesRegex(RustExtractionError, "missing"):
            _check_root(index, "buffer_client::forward", ())
        for change in (dict(package_id="mock-fill@1.1"), dict(function="elsewhere"),
                       dict(artifact_sha256="0" * 64), dict(profile="release"), dict(abi="Rust"),
                       dict(alignment=4), dict(error=-2), dict(ownership="take"), dict(unwind=True)):
            with self.subTest(change=change), self.assertRaisesRegex(RustExtractionError, "mismatched"):
                _check_root(index, "buffer_client::forward", [replace(self.contracts[0], **change)])

    def test_changed_code_under_same_version_blocks_dependent_claim(self):
        provider = self.manifest.parent / "provider/src/lib.rs"
        original = provider.read_text()
        self.addCleanup(provider.write_text, original)
        provider.write_text(original.replace("MaybeUninit::new(42)", "MaybeUninit::new(99)"))
        index = BoundaryInventory(self.compile(self.manifest), "dev")
        with self.assertRaisesRegex(RustExtractionError, "mismatched"):
            _check_root(index, "buffer_client::forward", self.contracts)

    def test_bad_lengths_extra_calls_and_recursion_are_unsupported(self):
        manifest = self.copy("bad")
        with (manifest.parent / "src/lib.rs").open("a") as out:
            out.write("""
pub fn too_long(buf: &mut [MaybeUninit<u8>]) -> isize {
    let n = buf.len() + 1;
    unsafe { mock_fill::fill(buf.as_mut_ptr(), n) }
}
pub fn reborrow(buf: &mut [MaybeUninit<u8>]) -> isize {
    let ptr = buf.as_mut_ptr();
    unsafe { mock_fill::fill(ptr, buf.len()) }
}
pub fn overstate(buf: &mut [MaybeUninit<u8>]) -> isize {
    receive(buf) + 1
}
pub fn twice(buf: &mut [MaybeUninit<u8>]) -> isize {
    let n = buf.len();
    unsafe {
        mock_fill::fill(buf.as_mut_ptr(), n);
        mock_fill::fill(buf.as_mut_ptr(), n)
    }
}
pub fn recurse(buf: &mut [MaybeUninit<u8>]) -> isize { recurse(buf) }
""")
        index = BoundaryInventory(self.compile(manifest), "dev")
        for name in ("too_long", "reborrow", "overstate", "twice", "recurse"):
            with self.subTest(name=name), self.assertRaises(RustExtractionError):
                _check_root(index, "buffer_client::" + name, self.contracts)
        twice, = (k for k, v in index.profile["definitions"].items() if v["name"].endswith("::twice"))
        calls = [s for s in index.reachable([twice]) if s["kind"] == "ffi-call"]
        self.assertEqual(len(calls), 2)
        self.assertNotEqual(calls[0]["block"], calls[1]["block"])

    def test_foreign_declaration_and_unsafe_marker_have_no_implicit_summary(self):
        manifest = self.copy("foreign")
        with (manifest.parent / "src/lib.rs").open("a") as out:
            out.write("""
unsafe extern "C" { fn opaque(ptr: *mut u8); }
pub struct Marker;
unsafe impl Send for Marker {}
pub unsafe fn call(ptr: *mut u8) { unsafe { *ptr = 0; opaque(ptr) } }
""")
        index = BoundaryInventory(self.compile(manifest), "dev")
        sites = list(index.reachable(index.graph.roots))
        self.assertTrue(any(s["kind"] == "unsafe-impl" for s in sites))
        self.assertTrue(any(s["kind"] == "raw-place" for s in sites))
        self.assertTrue(any(s["kind"] == "ffi-call" and s["provider"] is None for s in sites))
        with self.assertRaisesRegex(RustExtractionError, "unsafe trait"):
            _check_root(index, "buffer_client::forward", self.contracts)

    def test_raw_address_is_separate_from_raw_access(self):
        manifest = self.copy("raw")
        with (manifest.parent / "src/lib.rs").open("a") as out:
            out.write("""
pub fn address(x: &mut u8) -> *mut u8 { &raw mut *x }
pub unsafe fn read(x: *const u8) -> u8 { unsafe { *x } }
""")
        report = self.compile(manifest)
        for profile in ("dev", "release"):
            index = BoundaryInventory(report, profile)
            sites = [s for s in index.reachable(index.graph.roots) if s["kind"].startswith("raw-")]
            observed = [(s["kind"], index.profile["definitions"][s["owner"]]["name"]) for s in sites]
            self.assertCountEqual(observed, [
                ("raw-address", "buffer_client::address"), ("raw-place", "buffer_client::read"),
            ])

    def test_function_items_preserve_provider_and_indirect_calls_stay_open(self):
        manifest = self.copy("callbacks")
        with (manifest.parent / "provider/src/lib.rs").open("a") as out:
            out.write("pub fn identity(x: u8) -> u8 { x }\n")
        with (manifest.parent / "src/lib.rs").open("a") as out:
            out.write("""
pub type Callback = unsafe extern "C" fn(*mut MaybeUninit<u8>, usize) -> isize;
pub fn handle() -> Callback { mock_fill::fill }
pub fn safe_handle() -> fn(u8) -> u8 { mock_fill::identity }
pub unsafe fn invoke(cb: Callback, p: *mut MaybeUninit<u8>, n: usize) -> isize {
    unsafe { cb(p, n) }
}
""")
        report = self.compile(manifest)
        for profile in ("dev", "release"):
            index = BoundaryInventory(report, profile)
            keys = {row["name"]: key for key, row in index.profile["definitions"].items()}
            for source, function, abi, unsafe in (("handle", "fill", "C", True),
                                                   ("safe_handle", "identity", "Rust", False)):
                key = keys["buffer_client::" + source]
                items = [s for s in index.reachable([key]) if s["kind"] == "function-item"]
                item, = items
                self.assertEqual(item["name"], "mock_fill::" + function)
                self.assertEqual(item["provider"], self.contracts[0].package_id)
                self.assertEqual(item["abi"], abi)
                self.assertEqual(item["unsafe"], unsafe)
                self.assertTrue(item["target"])
                self.assertEqual(item["owner"], key)
            indirect, = (s for s in index.reachable([keys["buffer_client::invoke"]])
                         if s["kind"] == "indirect-call")
            self.assertIsNone(indirect["provider"])
            self.assertIsNone(indirect.get("target"))

    def verify(self, directory, contracts, manifest=None, packages=("buffer-client",)):
        output = self.work / directory
        result = verify_fill(
            manifest or self.manifest, packages=packages,
            roots=["buffer_client::forward", "buffer_client::receive"],
            contracts=contracts, toolchain_lock=ROOT / "environment/toolchain.lock.json",
            output=output, tools=TOOLS,
        )
        self.assertEqual(json.loads((output / "report.json").read_text()), result)
        return result

    def test_failures_are_retained_and_classified(self):
        for index, packages in enumerate(([], ["unknown-package"], ["buffer-client"] * 2)):
            invalid = self.verify(f"selection{index}", self.contracts, packages=packages)
            self.assertFalse(invalid["passed"])
            self.assertEqual(invalid["status"], "unsupported")
            self.assertIn("select each workspace library", invalid["reason"])
        missing = self.verify("missing", self.contracts[:1])
        self.assertFalse(missing["passed"])
        self.assertEqual(missing["status"], "unsupported")
        self.assertIn("missing or mismatched contract", missing["reason"])
        broken = self.copy("invalid")
        (broken.parent / "src/lib.rs").write_text("fn invalid(")
        failed = self.verify("broken", self.contracts, broken)
        self.assertFalse(failed["passed"])
        self.assertEqual(failed["status"], "tool-error")
        self.assertIn("coverage build failed", failed["reason"])

    def test_concurrent_source_change_invalidates_result(self):
        provider = self.manifest.parent / "provider/src/lib.rs"
        original = provider.read_text()
        self.addCleanup(provider.write_text, original)

        def change_provider(*args, **kwargs):
            provider.write_text(original.replace("MaybeUninit::new(42)", "MaybeUninit::new(43)"))
            return {"passed": True, "claims": []}

        with patch("cpp_contracts.rust_frontend.boundaries.verify_safety_model", change_provider):
            result = self.verify("race", self.contracts)
        self.assertFalse(result["passed"])
        self.assertEqual(result["status"], "tool-error")
        self.assertIn("clean compiler replay", result["reason"])

    @unittest.skipUnless(TOOLS.antt.is_file(), "requires pinned proof image")
    def test_source_and_model_are_independent(self):
        result = self.verify("proof", self.contracts)
        self.assertTrue(result["passed"], result.get("reason"))
        self.assertEqual(result["status"], "conditional")
        self.assertEqual(len(result["source_correspondence"]["operations"]), 4)
        self.assertEqual(result["temporal"], "unproved")
        self.assertEqual(set(result["safety"]["kernels"]),
                         {"preserves", "overstate", "cleanup", "error_growth",
                          "returns_owner", "retained"})
        self.assertTrue(all(c["source_correspondence"] == "unproved" for c in result["safety"]["claims"]))


if __name__ == "__main__":
    unittest.main()
