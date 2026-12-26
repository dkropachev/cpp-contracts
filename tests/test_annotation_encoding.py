"""Offline parity tests for receipt compression and sealing."""
import gzip
import hashlib
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from cpp_contracts import annotation_session as session
from cpp_contracts.inventory.durable import DurableError, stream_digest


class ReceiptEncodingTests(unittest.TestCase):
    def test_canonical_arrays(self):
        for count in (0, 1, 127, 128, 129, 256, 257):
            rows = [{"name": 'a"λ\\\n', "location": {"offset": i, "file": "x.hh"}}
                    for i in range(count)]
            value = {"z": {"macro_expansions": rows}, "a": [None, True, 0, -1.5, "😀"]}
            with self.subTest(count=count):
                expected = json.dumps(value, sort_keys=True, separators=(",", ":")).encode()
                self.assertEqual(b"".join(session._receipt_chunks(value)), expected)
                self.assertEqual(session._receipt_digest(value), stream_digest(value))

    def test_fallback_preserves_order_and_bytes(self):
        for item in ({"large": "x" * 65536}, {"n": 2**100}, [1, 2], (3, 4),
                     {str(i): i for i in range(17)}):
            rows = [None] * 128 + [item, -1] + [None] * 129
            self.assertFalse(session._fits_batch([item]))
            self.assertEqual(session._receipt_digest(rows), stream_digest(rows))

    def test_non_string_keys_and_nonfinite_values(self):
        for value in ([{"x": {1: 3}}], {False: "false"}, [{"x": object()}]):
            with self.assertRaises(DurableError):
                session._receipt_digest(value)
        for n in (float("nan"), float("inf"), float("-inf")):
            with self.assertRaises(ValueError):
                session._receipt_digest([{"nested": n}])

    def test_retention(self):
        with tempfile.TemporaryDirectory() as directory:
            writer = session.AnnotationSession("unused", directory)
            raw = b"query"
            receipt = {"raw_output_sha256": hashlib.sha256(raw).hexdigest(),
                       "rows": [{"unicode": "ß", "idx": i} for i in range(257)]}
            receipt["fingerprint"] = stream_digest(receipt)
            writer._retain({"raw_output": raw, "receipt": receipt})
            self.assertEqual(gzip.decompress((Path(directory) / "000001.raw.gz").read_bytes()), raw)
            expected = json.dumps(receipt, sort_keys=True, separators=(",", ":")).encode()
            compressed = (Path(directory) / "000001.receipt.json.gz").read_bytes()
            self.assertEqual(gzip.decompress(compressed), expected)

    def test_receipt_bound_refuses_oversized_chunk_before_write(self):
        with tempfile.TemporaryDirectory() as directory:
            writer = session.AnnotationSession("unused", directory)
            receipt = {"raw_output_sha256": "unreached", "fingerprint": "unreached"}
            chunk = b"x" * (1024 * 1024)
            with patch.object(session, "_receipt_chunks", return_value=iter([chunk] * 129)):
                with self.assertRaisesRegex(session.AnnotationSessionError, "exceeds retained artifact bound"):
                    writer._retain({"raw_output": b"", "receipt": receipt})
            self.assertEqual(writer._captures, [])
            with gzip.open(Path(directory) / "000001.receipt.json.gz") as stream:
                for _ in range(128):
                    self.assertEqual(stream.read(len(chunk)), chunk)
                self.assertEqual(stream.read(1), b"")

    def test_context_seal_rejects_changed_subtree(self):
        fields = session.native_roles._QUERY_RECEIPT_FIELDS
        receipt = dict.fromkeys(fields, None)
        receipt.update(kind="native-query-transaction", schema_version=1,
                       preprocessing={"macro_expansions": [{"name": "first"}] * 129})
        receipt["fingerprint"] = stream_digest({k: v for k, v in receipt.items() if k != "fingerprint"})
        observed = session._context(receipt)
        self.assertEqual(session._receipt_digest(observed), stream_digest(observed))
        self.assertEqual(session._context_and_digest(receipt), stream_digest(observed))
        receipt["preprocessing"]["macro_expansions"][-1] = {"name": "different"}
        with self.assertRaisesRegex(session.AnnotationSessionError, "seal differs"):
            session._context(receipt)
        with self.assertRaisesRegex(session.AnnotationSessionError, "seal differs"):
            session._context_and_digest(receipt)

    def test_small_plain_dict_batching_matches_canonical_stream(self):
        value = {
            "functions": {
                f"clang:{i:064x}": {
                    "source": {"file": "api.hh", "line": i, "column": 1, "offset": i * 8},
                    "result": {"kind": "integer", "bits": 32, "signed": True, "cpp": "int"},
                    "result_category": "rvalue",
                }
                for i in range(40)
            },
            "meta": {"unicode": "λ😀\"\\", "flag": False, "empty": None, "num": -42},
        }
        expected = json.dumps(value, sort_keys=True, separators=(",", ":")).encode()
        self.assertEqual(b"".join(session._receipt_chunks(value)), expected)
        self.assertEqual(session._receipt_digest(value), stream_digest(value))

    def test_verified_query_retention_single_pass_and_tamper_cleanup(self):
        fields = session.native_roles._QUERY_RECEIPT_FIELDS
        raw = b"0 matches.\n"
        receipt = dict.fromkeys(fields, None)
        receipt.update(
            kind="native-query-transaction",
            schema_version=1,
            raw_output_sha256=hashlib.sha256(raw).hexdigest(),
            preprocessing={"macro_expansions": [{"name": "M", "line": i} for i in range(130)]},
            dependencies=[{"path": "api.hh", "sha256": "a" * 64}],
            driver_only_dependencies=[],
        )
        receipt["fingerprint"] = stream_digest({k: v for k, v in receipt.items() if k != "fingerprint"})
        with tempfile.TemporaryDirectory() as directory:
            writer = session.AnnotationSession("unused", directory)
            writer._retain({"raw_output": raw, "receipt": receipt}, verify_query=True)
            self.assertEqual(len(writer._captures), 1)
            self.assertIsNotNone(writer._last_retained)
            self.assertIs(writer._last_retained[0], receipt)
            self.assertEqual(writer._last_retained[1], receipt["fingerprint"])
            self.assertEqual(writer._last_retained[2], stream_digest(session._context(receipt)))
            expected = json.dumps(receipt, sort_keys=True, separators=(",", ":")).encode()
            self.assertEqual(gzip.decompress((Path(directory) / "000001.receipt.json.gz").read_bytes()), expected)

            # Tampered fingerprint must raise NativeRoleError and leave no partial capture files.
            tampered = dict(receipt)
            tampered["fingerprint"] = "0" * 64
            with self.assertRaisesRegex(session.native_roles.NativeRoleError, "fingerprint differ"):
                writer._retain({"raw_output": raw, "receipt": tampered}, verify_query=True)
            self.assertEqual(len(writer._captures), 1)
            self.assertFalse((Path(directory) / "000002.raw.gz").exists())
            self.assertFalse((Path(directory) / "000002.receipt.json.gz").exists())

            # Tampered raw output hash must fail before opening any file.
            with self.assertRaisesRegex(session.native_roles.NativeRoleError, "raw bytes"):
                writer._retain({"raw_output": b"changed", "receipt": receipt}, verify_query=True)
            self.assertEqual(len(writer._captures), 1)
            self.assertFalse((Path(directory) / "000002.raw.gz").exists())


if __name__ == "__main__":
    unittest.main()
