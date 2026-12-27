"""A real rustc/LLD link. The peer alone must not make a bad image admissible."""

import json
import struct
import subprocess
import unittest
from unittest.mock import patch

from cpp_contracts.rust_frontend import static_link
from tests.test_rust_llvm import PROOFS
from tests.test_rust_preservation import Fixture, qualified


class Linkage(Fixture):
    exchange = dict(request=b"read", prefix=b"value", error=b"failure")

    def setUp(self):
        super().setUp()
        self.source.write_text("""use cpp_contracts_macros::contract;

#[contract(ensures(result == x))]
#[no_mangle]
pub fn widen(x: u32) -> u64 { x as u64 }

#[contract(ensures(result == x.wrapping_add(9223372036854775808u64)))]
#[no_mangle]
pub fn bias(x: u64) -> u64 { x.wrapping_add(9223372036854775808) }
""")
        self.image = self.root / "image"

    def selection(self, names=("bias",), **options):
        return super().selection(names, codegen=True, llvm=True, machine=True, **options)

    def build(self):
        spec = self.derive()
        static_link.link(spec, self.root / "target", self.image, self.exchange, build=True)
        self.claim = spec["claims"][qualified("bias")]
        return spec["linkage"]

    def observe(self):
        return static_link.observe(self.image, self.claim, self.exchange)

    def smoke(self):
        word = 0x1000200030004
        for reply, code, output in (
            (b"value" + word.to_bytes(8, "big"), 0, (word + (1 << 63)).to_bytes(8, "little")),
            (b"failure", 1, b""),
            (b"", 2, b""),
        ):
            run = subprocess.run([self.image / "client"], input=reply, env={}, capture_output=True, timeout=3)
            self.assertEqual((run.returncode, run.stdout), (code, b"read" + output))

    def test_loaded_placements_and_unobserved_mutations(self):
        evidence = self.build()
        self.smoke()
        self.assertEqual(evidence, self.observe())
        client = self.image / "client"
        original = client.read_bytes()
        shoff, = struct.unpack_from("<Q", original, 40)
        rela, = struct.unpack_from("<Q", original, shoff + 3 * 64 + 24)
        text = evidence["image"]["segments"][2]["offset"]
        for offset, failure in (
            (rela + 24 + 16, "relocation"), (text + 72, "relocated startup"),
            (text + 112, "loaded provider"), (64 + 3 * 56 + 4, "permissions"),
        ):
            with self.subTest(offset=offset):
                mutated = bytearray(original)
                mutated[offset] ^= 1
                client.write_bytes(mutated)
                if offset < text or offset >= rela:
                    self.smoke()  # Linux ignores retained .rela.text in this static image.
                with self.assertRaisesRegex(ValueError, failure):
                    self.observe()
                client.write_bytes(original)
        self.claim["machine_abi"]["arguments"] = ["rsi"]
        self.smoke()
        with self.assertRaisesRegex(ValueError, "provider"):
            self.observe()

    def test_unsupported_provider_and_ambiguous_peer(self):
        spec = self.derive(["widen"])
        with self.assertRaisesRegex(ValueError, "provider"):
            static_link.link(spec, self.root / "target", self.image, self.exchange, build=True)
        self.build()
        with self.assertRaisesRegex(ValueError, "ambiguous"):
            static_link.observe(self.image, self.claim, dict(self.exchange, error=bytes(13)))

    @unittest.skipUnless(PROOFS, "requires pinned proof image")
    def test_both_kernels_and_semantic_rejection(self):
        proof = self.verify("valid", exchange=self.exchange)
        self.assertTrue(proof["passed"], proof.get("reason"))
        self.assertEqual(proof["executable"], "conditional")
        self.assertEqual(set(proof["kernels"]), {"new", "proved"})
        self.assertIn("preservation.sourceToLoaded", proof["claims"][qualified("bias")]["theorems"])
        expected = json.loads((self.root / "valid/spec.json").read_text())
        expected["linkage"]["runtime"]["allocator"] = "malloc"
        changed = self.verify("runtime", exchange=self.exchange, expected=expected)
        self.assertFalse(changed["passed"])
        self.assertEqual(changed["stage"], "correspondence")
        # Change the decoded exit status to test the theorem independently of ELF parsing.
        decode = static_link._start
        with patch.object(static_link, "_start", side_effect=lambda *a: dict(decode(*a), cancel=1)):
            failed = self.verify("status", exchange=self.exchange)
        self.assertFalse(failed["passed"])
        self.assertEqual(failed["stage"], "elaboration")
        self.assertIn("sourceToLoaded", (self.root / "status/antt.log").read_text())
