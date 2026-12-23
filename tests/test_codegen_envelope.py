"""Whole-file framing, independent of compiler proof status."""

from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from cpp_contracts.executable.codegen import mir_envelope
from cpp_contracts.executable.codegen.actions import BackendError
from cpp_contracts.executable.encoding import checksum


def word(n):
    return n.to_bytes(8, "little")


def named(n):
    return word(n) + b"\x01f" + (3).to_bytes(4, "little") + b"raw"


def payload(main=7, other=8, hints=b"\x00"):
    # Crates 0 and 2 contain a function and a declaration each. Crate 1 is empty.
    return ((128).to_bytes(4, "little") + word(main) + b"\x03"
            + b"\x01" + named(other) + b"\x01" + named(10) + bytes(2)
            + b"\x01" + named(7) + b"\x01" + named(12) + hints)


class EnvelopeTests(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.path = Path(tmp.name) / "program.mir"

    def read(self, raw):
        self.path.write_bytes(raw + checksum(raw))
        return mir_envelope(self.path)

    def test_complete_order_and_hint_runs_without_expanding_zeros(self):
        hints = b"\x02" + word(3) + b"abc" + word(1 << 50) + word(0) + word(9)
        raw = payload(hints=hints)
        result = self.read(raw)
        self.assertEqual(result["outcome"], "unproved")
        self.assertEqual(result["entry"], {"crate": 2, "index": 0})
        self.assertEqual(result["crates"][1], {"functions": [], "declarations": []})
        for crate, ids in ((0, (8, 10)), (2, (7, 12))):
            for kind, identifier in zip(("functions", "declarations"), ids):
                item, = result["crates"][crate][kind]
                start = item["named_offset"]
                self.assertEqual(raw[start:start + item["named_size"]], named(identifier))
        self.assertEqual(result["hint_length"], (1 << 50) + 12)
        self.assertEqual([r["size"] for r in result["hint_runs"]], [3, 0])

    def test_checked_framing_with_recomputed_checksums(self):
        for broken in (payload(main=10), payload(other=7), payload() + b"x", payload()[:-1],
                       payload(hints=b"\x01" + word(3) + b"ab" + word(1)),
                       payload(hints=b"\x01" + word(1) + b"x" + word((1 << 64) - 1)),
                       payload()[:12] + b"\xff" + bytes(4), payload()[:12] + bytes(1)):
            with self.subTest(raw=broken), self.assertRaises(BackendError):
                self.read(broken)

    def test_changes_outside_main_are_bound(self):
        original = self.read(payload())
        changed = self.read(payload(other=9))
        self.assertEqual(original["crates"][2], changed["crates"][2])
        self.assertNotEqual(original["crates"][0], changed["crates"][0])
        self.path.write_bytes(payload() + checksum(payload(other=9)))
        with self.assertRaisesRegex(BackendError, "checksum"):
            mir_envelope(self.path)
