"""Same-session LLVM validation. Mutants are injected before SSA translation."""

from copy import deepcopy
import json
import unittest
from unittest.mock import patch

from cpp_contracts.rust_frontend import extract_rust_shared_input
from cpp_contracts.rust_frontend.llvm import observe
from tests.test_rust_preservation import Fixture, TOOLS, qualified

# External entry points keep the functions present in the library without
# changing inlining, optimization, LTO or the number of codegen units.
CASES = """use cpp_contracts_macros::contract;

#[contract(ensures(result == x))]
#[no_mangle]
pub fn widen(x: u32) -> u64 { x as u64 }

#[contract(ensures(result == x.wrapping_add(9223372036854775808u64)))]
#[no_mangle]
pub fn bias(x: u64) -> u64 { x.wrapping_add(9223372036854775808) }

#[contract(ensures(result == if x == 0 { 1 } else { x }))]
#[no_mangle]
pub fn floor(x: u64) -> u64 { if x == 0 { 1 } else { x } }

#[contract(ensures(result == if index < bytes.len { bytes.byte } else { 0 }))]
#[no_mangle]
pub fn lookup(bytes: &[u8], index: usize) -> u8 {
    if index < bytes.len() { bytes[index] } else { 0 }
}

#[contract(requires(index < bytes.len), ensures(result == bytes.byte))]
#[no_mangle]
pub fn read_at(bytes: &[u8], index: usize) -> u8 { bytes[index] }

#[contract(modifies(x), ensures(result == old(x) && x == v))]
#[no_mangle]
pub fn modify(x: &mut u8, v: u8) -> u8 { let old = *x; *x = v; old }

#[contract(modifies(buf), ensures(result == (old(buf.len) < buf.cap)
    && buf.len == if result { old(buf.len) + 1 } else { old(buf.len) }
    && buf.byte == if result { v } else { old(buf.byte) }))]
#[no_mangle]
pub fn append(buf: &mut (&mut [u8], usize), v: u8) -> bool {
    let i = (*buf).1;
    if i < (*buf).0.len() {
        (*buf).0[i] = v;
        (*buf).1 = i + 1;
        true
    } else { false }
}
"""
NAMES = ("widen", "bias", "floor", "lookup", "read_at", "modify", "append")
PROOFS = TOOLS.antt.is_file() and TOOLS.antt_core.is_file()


class Llvm(Fixture):
    def setUp(self):
        super().setUp()
        self.source.write_text(CASES)
        self.bundles = {}

    def selection(self, names=NAMES, **options):
        return super().selection(names, codegen=True, llvm=True, **options)

    def mutation(self, output, name, change, profile="release"):
        if profile not in self.bundles:
            self.bundles[profile] = extract_rust_shared_input(
                self.manifest, package="machine_widths", profile=profile, panic="unwind",
                target_dir=self.root/"target", preservation_roots=list(map(qualified, NAMES)),
                codegen=True, llvm=True,
            )
        observed = deepcopy(self.bundles[profile])
        unit, = [u for u in observed["profiles"][0]["units"] if u["qualified_name"] == qualified(name)]
        change(unit["source_receipt"]["preservation"]["llvm"][0])
        with patch("cpp_contracts.rust_frontend.preservation.extract_rust_shared_input", return_value=observed):
            result = self.verify(output, [name], profile=profile)
        self.assertFalse(result["passed"], result)
        self.assertEqual(result["llvm"], "unproved")
        return result

    def replace(self, old, new):
        def change(record):
            self.assertIn(old, record["body"])
            record["body"] = record["body"].replace(old, new, 1)
        return change

    def test_capture(self):
        for profile in ("dev", "release"):
            spec = self.derive(profile=profile)
            self.assertEqual(spec["codegen_stage"], "instance_mir")
            self.assertEqual(spec["llvm_stage"], "post-optimization LLVM IR")
            for name in NAMES:
                claim = spec["claims"][qualified(name)]
                trees = claim["trees"]
                self.assertEqual(trees["abi"], "Rust")
                self.assertEqual(trees["symbol"], name)
                self.assertEqual(trees["lto"], "off" if profile == "dev" else "thin-local")
                self.assertEqual([e["unit"] for e in trees["llvm"]], trees["units"])
                self.assertTrue(claim["llvm_layout"])
            append = spec["claims"][qualified("append")]
            self.assertEqual(append["trees"]["referent"]["offsets"], [0, 16])
            self.assertIn("deposit", str(append["llvm"]))
            self.assertIn("fetch", str(spec["claims"][qualified("lookup")]["llvm"]))
            if profile == "release":
                self.assertIn("fits_add", str(append["llvm"]))
                self.assertIn("xor_bits", str(spec["claims"][qualified("bias")]["llvm"]))
            else:
                self.assertIn("invalid", str(append["llvm"]))

    def test_unsupported_ir(self):
        for label, name, change, error in (
            ("unknown", "floor", self.replace("@llvm.umax.i64", "@llvm.fake.i64"), "intrinsic"),
            ("convention", "widen", self.replace("define ", "define fastcc "), "calling convention"),
            ("poison", "widen", self.replace("zext i32 %x", "zext i32 poison"), "poison"),
            ("alias", "lookup", self.replace("!noundef !", "!alias.scope !"), "metadata"),
            ("volatile", "append", self.replace("store i8", "store volatile i8"), "flags"),
            ("width", "append", self.replace("store i8", "store i32"), "type"),
            ("region", "append", self.replace("i64 16\n", "i64 15\n"), "offset"),
            ("symbol", "floor", lambda e: e.update(symbol="other"), "symbol"),
            ("triple", "floor", lambda e: e.update(context=e["context"].replace("x86_64", "wrong")), "module"),
            ("intruder", "widen", self.replace("start:", "start:\n  call void @llvm.assume(i1 false)"), "intrinsic"),
        ):
            with self.subTest(label=label):
                result = self.mutation(label, name, change)
                self.assertEqual(result["status"], "unsupported", result)
                self.assertIn(error, result["reason"])

    def test_split_body_in_another_partition_blocks_capture(self):
        data = self.root/"first.ll"
        extra = self.root/"second.ll"
        for unit, path, symbol in (("first", data, "f"), ("other", extra, "f.cold")):
            path.write_text(f'source_filename = "{unit}"\ntarget triple = "x"\ntarget datalayout = "e"\n'
                            f'define i8 @{symbol}() {{\n  ret i8 0\n}}\n')
        trees = dict(symbol="f", units=["first"], partitions=["first", "other"], lto="off",
                     llvm_paths=[str(data), str(extra)])
        with self.assertRaisesRegex(ValueError, "split"):
            observe({"functions": [{"preservation": trees}]}, self.root, 0)

    @unittest.skipUnless(PROOFS, "requires pinned proof image")
    def test_both_kernels(self):
        for profile in ("dev", "release"):
            witnesses = {qualified("read_at"): [1, 0, 0]} if profile == "dev" else {
                qualified("read_at"): [(1 << 63)-1, 255, (1 << 63)-2],
                qualified("append"): [(1 << 63)-1, (1 << 63)-2, 0, 255],
                qualified("lookup"): [(1 << 63)-1, 255, (1 << 64)-1],
                qualified("widen"): [(1 << 32)-1], qualified("bias"): [(1 << 64)-1],
            }
            report = self.verify(profile, profile=profile, witnesses=witnesses)
            self.assertTrue(report["passed"], report.get("reason"))
            self.assertEqual(report["llvm"], "checked")
            self.assertEqual(report["executable"], "not-claimed")
            self.assertEqual(set(report["kernels"]), {"new", "proved"})
            self.assertTrue(all(len(c["theorems"]) == 11 for c in report["claims"].values()))
            spec = json.loads((self.root/profile/"spec.json").read_text())
            self.assertEqual(spec["claims"][qualified("append")]["limits"], [2**63, 2**64, 256, 256])

    @unittest.skipUnless(PROOFS, "requires pinned proof image")
    def test_semantic_rejections(self):
        for label, profile, name, old, new, theorem in (
            ("align", "release", "lookup", "align 1", "align 2", "llvmLayout0"),
            ("flag", "dev", "bias", "add i64", "add nuw i64", "emits0"),
            ("offset", "release", "append", "i64 8\n", "i64 16\n", "emits0"),
            ("store", "release", "append", "store i8 %v", "store i8 1", "emits0"),
            ("bound", "release", "lookup", "icmp ult", "icmp ule", "emits0"),
            ("value", "dev", "lookup", "store i8 0", "store i8 7", "emits0"),
            ("tag", "dev", "append", "store i8 1", "store i8 2", "emits0"),
            ("range", "release", "widen", "4294967296", "4294967295", "emits0"),
        ):
            with self.subTest(label=label):
                result = self.mutation(label, name, self.replace(old, new), profile)
                self.assertEqual(result.get("stage"), "elaboration", result.get("reason"))
                self.assertIn(theorem, (self.root/label/"antt.log").read_text())
