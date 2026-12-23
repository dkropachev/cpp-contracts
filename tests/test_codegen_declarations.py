"""Literal header comparisons only, with no native tool invocation."""
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from cpp_contracts.executable.codegen.actions import BackendError
from cpp_contracts.executable.codegen.declarations import _checksum, compare_mir_declaration
from cpp_contracts.executable.codegen.mir import reify_mir_function, reify_mir_header


def packed(data):
    return len(data).to_bytes(4, "little") + data


def sequence(*items):
    return bytes([len(items) + 1]) + packed(b"".join(items)) if items else bytes(1)


def term(tag, number, *args):
    return bytes([tag]) + number.to_bytes(8, "little") + sequence(*(bytes([arg]) for arg in args))


def header(terms, arguments=b"\x00", result=b"\x09\x01", tail=bytes(3)):
    return packed(b"\x00" + sequence(*terms) + arguments + result + tail)


class Declarations(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.path = Path(tmp.name) / "program.mir"
        self.prefix = [bytes([0, 4]), term(4, 101, 0)]
        self.install(header(self.prefix + [term(8, 99)]))
        self.declaration = dict(symbol=["Function", 1], name=list(b"f"))
        self.interface(header(self.prefix))

    def install(self, payload):
        name = (1).to_bytes(8, "little") + b"\x01f"
        self.path.write_bytes(bytes(12) + b"\x01\x01" + name + payload + b"\x00")

    def interface(self, payload):
        self.declaration["interface"] = list(payload + _checksum(payload))

    def compare(self):
        return compare_mir_declaration(self.path, function_id=1, declaration=self.declaration)

    def test_original_deallocate_checksum(self):
        raw = bytes.fromhex("0e0000000000040300000004020200000000e80f81d056345d2a")
        self.assertEqual(_checksum(raw[:-8]), raw[-8:])

    def test_named_result_and_visible_impl(self):
        result = self.compare()
        self.assertEqual(result["object_terms"][1], {"kind": "Named", "id": 101, "arguments": [0]})
        self.assertEqual(result["remaining_mir_terms"], [{"kind": "Impl", "id": 99, "arguments": []}])
        self.assertFalse(result["identical_header_payload"])
        self.assertEqual((result["outcome"], result["abi"]), ("unproved", "unresolved"))
        with self.assertRaises(BackendError):
            reify_mir_function(self.path, function_id=1)

    def test_malformed_headers_even_with_current_checksum(self):
        for bad in (header(self.prefix[:-1]), header([term(4, 1, 0)]), header([term(8, 1), term(4, 101, 0)]),
                    header(self.prefix, result=b"\x09\x00"), header(self.prefix, result=b"\x01"),
                    header(self.prefix, arguments=sequence(b"\x04")), header(self.prefix, tail=bytes(4)),
                    header(self.prefix, tail=bytes([0, 1, 0])), header([self.prefix[0], term(4, 102, 0)]),
                    header(self.prefix) + b"x"):
            self.interface(bad)
            with self.subTest(payload=bad), self.assertRaises(BackendError):
                self.compare()

    def test_bad_identity_and_bytes(self):
        original = self.declaration
        for field, value in (("symbol", ["Function", True]), ("symbol", ["Function", 2]),
                             ("name", [1]), ("interface", [False]), ("interface", [0] * 65537)):
            self.declaration = dict(original, **{field: value})
            with self.subTest(field=field), self.assertRaises(BackendError):
                self.compare()
        self.declaration = deepcopy(original)
        self.declaration["interface"][-1] ^= 1
        with self.assertRaisesRegex(BackendError, "checksum"):
            self.compare()

    def test_mir_term_refusals(self):
        for bad in (term(4, 99, 1), term(8, 1), term(3, 1), term(4, 1)[:-1] + bytes([2, 2, 0, 0, 0, 0, 0])):
            self.install(header([self.prefix[0], bad]))
            with self.subTest(term=bad), self.assertRaises(BackendError):
                reify_mir_header(self.path, function_id=1)

    def test_missing_unique_and_duplicate_named_declarations(self):
        self.assertEqual(self.compare()["mir"]["missing_term_declarations"], [99, 101])
        envelope = self.path.read_bytes()[:-1]
        declaration = (101).to_bytes(8, "little") + b"\x01T" + packed(b"opaque")
        self.path.write_bytes(envelope + b"\x01" + declaration)
        result = self.compare()["mir"]
        self.assertEqual(result["missing_term_declarations"], [99])
        record, = result["term_declarations"]
        self.assertEqual((record["name"], record["id"], record["named_size"]), ("T", 101, len(declaration)))
        self.assertEqual(self.path.read_bytes()[record["named_offset"]:], declaration)
        self.path.write_bytes(envelope + b"\x02" + declaration * 2)
        with self.assertRaisesRegex(BackendError, "ambiguous"):
            self.compare()
