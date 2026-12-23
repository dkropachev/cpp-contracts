"""Synthetic protocol/data/transport tests; these fixtures are not mathematical evidence."""

from copy import deepcopy
from dataclasses import asdict
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from cpp_contracts.executable.composition import CompositionError, SelectedAbi
from cpp_contracts.executable.composition.evidence import _GLOBAL_GUARD
from cpp_contracts.executable.composition.rto import Refusal, reify_object
from cpp_contracts.executable.encoding import checksum
from cpp_contracts.executable.composition.selected import _file


def compact(n):
    return bytes([n]) if n < 255 else b'\xff' + n.to_bytes(4, 'little')


def packed(b):
    return len(b).to_bytes(4, 'little') + b


def data_file(payload):
    return payload + checksum(payload)


def small_object_bytes(*, symbol=7, sum_delta=0, trailing=b''):
    block = data_file(b'\0')
    name, interface = b'leaf', b'parameters'
    declaration = bytes(1) + (7).to_bytes(8, 'little') + compact(len(name)) + name + packed(interface)
    index = data_file(b'\1' + declaration + packed(len(block).to_bytes(8, 'little')) + packed(block[-8:]))
    front = block + index + data_file(len(index).to_bytes(4, 'little'))
    import_sum = (3 * int.from_bytes(checksum(name), 'little')
                  + int.from_bytes(checksum(interface), 'little') + sum_delta) % (1 << 64)
    row = (bytes(1) + symbol.to_bytes(8, 'little') + import_sum.to_bytes(8, 'little')
           + bytes(4) + len(declaration).to_bytes(4, 'little'))
    declared = declaration + trailing
    head = data_file(packed(b'') * 5 + bytes(3) + b'\1' + row + len(front).to_bytes(8, 'little')
                     + len(declared).to_bytes(4, 'little'))
    footer = data_file(len(head).to_bytes(4, 'little')) + data_file((len(head) + len(declared)).to_bytes(4, 'little'))
    versions = data_file(bytes(2))
    return (b'rattle synthetic object\n' + len(versions).to_bytes(8, 'little') + versions
            + data_file((128).to_bytes(4, 'little')) + front + declared + head + footer)


class ObjectAndGoalTests(unittest.TestCase):
    def test_original_allocator_checksum(self):
        raw = bytes.fromhex("0e0000000000040300000004020200000000e80f81d056345d2a")
        self.assertEqual(checksum(raw[:-8]), raw[-8:])

    def test_checked_components_and_imports_still_require_kernel_evidence(self):
        with tempfile.TemporaryDirectory() as temporary:
            path = Path(temporary) / 'empty.rto'
            data = small_object_bytes()
            path.write_bytes(data)
            model = reify_object(path)
            self.assertEqual(model['literal'], list(data))
            self.assertEqual(model['object']['definitions'], [])
            self.assertEqual(model['object']['imports'][0]['symbol'], ['Function', 7])
            self.assertEqual(len(model['blocks']), 1)
            self.assertEqual(model['checked_roots'], [])
            self.assertIn('kernel decoder equalities remain unproved', model['checksum_validation'])
            for offset in range(data.index(b'\n') + 1, len(data)):
                mutated = bytearray(data)
                mutated[offset] ^= 1
                path.write_bytes(mutated)
                with self.subTest(offset=offset), self.assertRaises(Refusal):
                    reify_object(path)
            for change in (dict(symbol=9), dict(sum_delta=1), dict(trailing=b'x')):
                path.write_bytes(small_object_bytes(**change))
                with self.subTest(change=change), self.assertRaisesRegex(Refusal, 'listing'):
                    reify_object(path)
            path.write_bytes(data[:-1])
            with self.assertRaises(Refusal):
                reify_object(path)

    def test_oversized_input_refused_before_reading_it(self):
        with tempfile.TemporaryDirectory() as temporary:
            path = Path(temporary) / 'large.rto'
            with path.open('wb') as stream:
                stream.truncate(65537)
            with self.assertRaises(Refusal):
                reify_object(path)
