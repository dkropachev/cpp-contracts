"""Actual rustc rlib members, including mutations before instruction decoding."""

from copy import deepcopy
import hashlib
import json
import unittest
from unittest.mock import patch

from cpp_contracts.executable.target_x86_64 import X86_64_BASELINE_FEATURES
from cpp_contracts.rust_frontend import extract_rust_shared_input
from cpp_contracts.rust_frontend.machine_inline import check_regions
from cpp_contracts.rust_frontend.rlib import members
from tests.test_rust_llvm import CASES, NAMES, PROOFS
from tests.test_rust_preservation import Fixture, qualified

ROOTS = (*NAMES, "signed", "caller")
SOURCE = CASES + """
#[contract(ensures(result == x))]
#[no_mangle]
pub fn signed(x: i32) -> i64 { x as i64 }

#[contract(ensures(result == if x == 0 { 1 } else { x }))]
#[no_mangle]
pub fn caller(x: u64) -> u64 { floor(x) }
"""


class InlineMachine(unittest.TestCase):
    def test_mask_copied_before_live_input(self):
        # movabs rdx, 1<<63 / mov r12, rdx / xor rbx, r12
        owner = dict(unit="cgu", symbol="fn", object=dict(features=sorted(X86_64_BASELINE_FEATURES)))
        region = dict(unit="cgu", symbol="fn", input="%x", limits=[1 << 64])
        claim = dict(trees=dict(llvm=[owner]), llvm_regions=[region])
        site = dict(symbol="fn", input="%x", constants=[(0, 10)], copy=(10, 13), ranges=[(13, 16)],
                    low="rbx", out="rbx", clobbers=["rdx", "r12", "rbx"])

        def check(copy):
            raw = bytes.fromhex("48ba0000000000000080" + copy + "4c31e3")
            check_regions(claim, [site], lambda _: (raw, ()))

        check("4989d4")
        self.assertEqual(region["machine"]["instructions"], 3)
        self.assertEqual(region["machine"]["program"],
                         ("mirExit", 0, ("xor_bits", ("parameter", 1), ("literal", 1 << 63))))
        for copy, reason in (("4989cc", "constant copy"), ("4189d4", "constant copy"),
                             ("4989d5", "undeclared"), ("4889d3", "overlaps")):
            with self.subTest(copy=copy), self.assertRaisesRegex(ValueError, reason):
                check(copy)


class Machine(Fixture):
    def setUp(self):
        super().setUp()
        self.source.write_text(SOURCE)
        self.bundles = {}

    def selection(self, names=ROOTS, **options):
        return super().selection(names, codegen=True, llvm=True, machine=True, **options)

    def test_only_regular_archives_with_unique_members(self):
        header = b"item.o/".ljust(48) + b"4".ljust(10) + b"`\n"
        first = b"!<arch>\n" + header + b"abcd"
        self.assertEqual(members(first), {"item.o": (68, 72)})
        for bad in (first[:-1], b"!<thin>\n", first + header + b"efgh"):
            with self.assertRaises(ValueError):
                members(bad)

    def test_members_and_paths(self):
        for profile in ("dev", "release"):
            spec = self.derive(profile=profile)
            self.assertEqual(spec["machine_stage"], "Linux x86-64 ELF64 relocatable object")
            for name in ROOTS:
                claim = spec["claims"][qualified(name)]
                target, = claim["trees"]["llvm"]
                obj = target["object"]
                archive, = (self.root/"target").rglob(obj["archive"])
                data = archive.read_bytes()
                (start, end), = [span for key, span in members(data).items() if "." + obj["unit"] + "." in key]
                self.assertEqual(start, obj["offset"])
                self.assertEqual(obj["object_sha256"], hashlib.sha256(data[start:end]).hexdigest())
                offset = start + obj["function"]["file_offset"]
                size = obj["function"]["size"]
                self.assertEqual(obj["text"], data[offset:offset+size].hex())
                self.assertEqual(obj["function"]["name"], name)
                self.assertGreater(claim["machine_abi"]["max_instructions"], 0)
            self.assertIn("extend", str(spec["claims"][qualified("signed")]["machine"]))
            append = spec["claims"][qualified("append")]
            self.assertIn("deposit", str(append["machine"]))
            self.assertEqual(append["machine_abi"]["returns"], 2)
            caller = spec["claims"][qualified("caller")]["machine_abi"]
            if profile == "dev":
                call, = caller["calls"]
                self.assertTrue(call["stack_aligned_16"])
                self.assertEqual(call["symbol"], "floor")
                self.assertTrue(append["machine_abi"]["excluded_panics"])
                self.assertTrue(any("panic_bounds_check" in n for n in append["machine_abi"]["unresolved"]))
            else:
                self.assertFalse(caller["calls"])

    def mutate(self, label, name, change, profile="release"):
        if profile not in self.bundles:
            self.bundles[profile] = extract_rust_shared_input(
                self.manifest, package="machine_widths", profile=profile, panic="unwind",
                target_dir=self.root/"target", preservation_roots=list(map(qualified, ROOTS)),
                codegen=True, llvm=True, machine=True,
            )
        observed = deepcopy(self.bundles[profile])
        unit, = [u for u in observed["profiles"][0]["units"] if u["qualified_name"] == qualified(name)]
        obj = unit["source_receipt"]["preservation"]["llvm"][0]["object"]
        change(obj)
        # Keep the local digest consistent to exercise the semantics.
        obj["function"]["bytes_sha256"] = hashlib.sha256(bytes.fromhex(obj["text"])).hexdigest()
        roots = [name, "floor"] if name == "caller" else [name]
        with patch("cpp_contracts.rust_frontend.preservation.extract_rust_shared_input", return_value=observed):
            report = self.verify(label, roots, profile=profile)
        self.assertFalse(report["passed"], report)
        self.assertEqual(report["machine"], "unproved")
        return report

    def replace(self, old, new):
        def change(obj):
            self.assertEqual(obj["text"].count(old), 1)
            obj["text"] = obj["text"].replace(old, new)
        return change

    def test_rejects_bad_width_alignment_register_and_relocation(self):
        def remove_call_frame(obj):
            # With debuginfo rustc also spills the argument into this
            # slot. Remove the complete prologue, preserving call offsets.
            start = obj["text"].index("ff15")
            self.assertIn(obj["text"][:start], ("50", "5048893c24"))
            obj["text"] = "90" * (start // 2) + obj["text"][start:]

        for label, profile, name, change, reason in (
            ("width", "release", "append", self.replace("4088340a", "4089340a"), "store"),
            ("offset", "release", "append", self.replace("48895710", "4889570f"), "store"),
            ("register", "release", "widen", self.replace("89f8", "89f0"), "register"),
            ("stack", "dev", "caller", remove_call_frame, "rsp_delta"),
            ("encoding", "release", "widen", self.replace("89f8", "0f0b"), "ud2"),
            ("relocation", "dev", "caller", lambda o: o["function"]["relocations"][0].update(addend=0), "addend"),
            ("cpu", "release", "bias", lambda o: o.update(cpu="native"), "artifact"),
        ):
            with self.subTest(label=label):
                report = self.mutate(label, name, change, profile)
                self.assertEqual(report["status"], "unsupported")
                self.assertIn(reason, report["reason"])

    @unittest.skipUnless(PROOFS, "requires pinned proof image")
    def test_both_kernels(self):
        for profile, signed in (("dev", 1 << 31), ("release", (1 << 31)-1)):
            witnesses = {
                qualified("read_at"): [1, 0, 0], qualified("signed"): [signed],
                qualified("append"): [0, 0, 0, 255], qualified("lookup"): [0, 0, (1 << 64)-1],
            }
            report = self.verify(profile, profile=profile, witnesses=witnesses)
            self.assertTrue(report["passed"], report.get("reason"))
            self.assertEqual(set(report["kernels"]), {"new", "proved"})
            before, after = report["archives"]
            self.assertEqual(list(before["members"].values()), list(after["members"].values()))
            self.assertEqual(report["machine"], "checked")
            self.assertEqual(report["linkage"], "unproved")
            self.assertEqual(report["executable"], "not-claimed")
            self.assertTrue(all(len(c["theorems"]) == 13 for c in report["claims"].values()))
            spec = json.loads((self.root/profile/"spec.json").read_text())
            self.assertEqual(spec["claims"][qualified("signed")]["limits"], [1 << 32])

    @unittest.skipUnless(PROOFS, "requires pinned proof image")
    def test_semantic_rejections(self):
        for label, name, old, new in (
            ("edge", "lookup", "7305", "7205"),
            ("carry", "floor", "4883d000", "4883d001"),
            ("mask", "bias", "804831f8", "404831f8"),
            ("step", "append", "488d5101", "488d5102"),
        ):
            with self.subTest(label=label):
                report = self.mutate(label, name, self.replace(old, new))
                self.assertEqual(report.get("stage"), "elaboration", report.get("reason"))
                self.assertIn("assembles0", (self.root/label/"antt.log").read_text())
