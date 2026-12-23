"""Synthetic Rattle serializations for structural joins, never proof terms."""

import json
import tempfile
import unittest
from pathlib import Path

from cpp_contracts.executable.codegen.actions import BackendError
from cpp_contracts.executable.codegen.theorem import match_theorem_layers, theorem_layers, verdict_mir
from cpp_contracts.executable.encoding import checksum


MAIN = 11682713926800403167


def word(n, width=8):
    return n.to_bytes(width, "little")


def counted(*parts):
    return bytes([len(parts)]) + b"".join(parts)


def text(value):
    return bytes([len(value.encode())]) + value.encode()


def sealed(data):
    return data + checksum(data)


def named(identifier, name, body=b"opaque"):
    return word(identifier) + text(name) + word(len(body), 4) + body


def layer(crate, unit, *, sliced=False, used=(), named_ids=(), headers=(), items=(), linked=(), lower=None, assembly=(), foreign=()):
    def edges(rows):
        return counted(*(word(i) + text("name") + counted(*map(word, needs)) for i, needs in rows))

    return (text(crate) + unit + bytes(6) + edges(headers) + counted(*map(word, named_ids))
            + bytes(5) + word(128, 4) + bytes(3) + counted(*(word(i) + word(1) for i in used))
            + edges(items) + bytes([sliced]) + counted(*(word(i) + text("name") for i in linked))
            + (b"\0" if lower is None else b"\1" + word(lower, 4)) + counted(*assembly) + bytes(1) + counted(*foreign))


def proof(*layers, compiler=b"123456789abcdef0"):
    tail = b"0123456789abcdefpayload"
    encoded = (bytes(8) + counted(*layers[:-1]) + layers[-1] + bytes(4) + b"\x10" + tail[:16])
    return (b"rattle " + compiler + b" proof\n" + word(10) + sealed(bytes(2)) + b"std test\n\0"
            + sealed(encoded) + tail + word(len(tail)))


class LayerTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.main = counted(named(MAIN, "checked::main")) + bytes(1)
        self.helper = counted(named(2, "helper")) + bytes(1)
        self.data = bytes(1) + counted(named(3, "data"))
        self.app = self.root / "checked.theorem"
        self.app.write_bytes(proof(layer("checked", self.main, used=[2])))
        self.lib = self.root / "lib.theorem"
        self.lib.write_bytes(proof(layer("lib", self.data, lower=0),
                                   layer("lib", self.helper, used=[3])))

    def join(self, *units, depth=128, crate="checked"):
        path = self.root / "result.mir"
        path.write_bytes(sealed(word(depth, 4) + word(MAIN) + counted(*units) + bytes(1)))
        return match_theorem_layers(path, [self.app, self.lib], main_crate=crate)

    def test_layers_follow_imports_then_reverse_and_reject_reordered_or_changed_units(self):
        units = [self.main, self.helper, self.data]
        result = self.join(*units)
        self.assertEqual(result["outcome"], "unproved")
        self.assertEqual([row["input"] for row in result["ordered_layers"]], [0, 1, 1])
        self.assertEqual([row["lower"] for row in result["ordered_layers"]], [None, None, 0])
        for candidate in ([self.main, self.data, self.helper], units[:2],
                          [self.main, self.helper, self.data.replace(b"opaque", b"alterS")]):
            with self.subTest(units=candidate), self.assertRaises(BackendError):
                self.join(*candidate)
        with self.assertRaisesRegex(BackendError, "depth"):
            self.join(*units, depth=127)
        with self.assertRaisesRegex(BackendError, "another theorem"):
            self.join(*units, crate="lib")

    def test_sliced_library_closes_over_header_and_item_edges(self):
        both = counted(named(2, "helper"), named(8, "unused")) + self.data[1:]
        self.lib.write_bytes(proof(layer("lib", both, sliced=True,
                                         headers=[(2, [4])], items=[(4, [3]), (3, []), (8, [])])))
        projected = self.helper[:-1] + self.data[1:]
        result = self.join(self.main, projected)
        self.assertTrue(result["ordered_layers"][1]["sliced"])
        for incorrect in (self.helper, both, self.data):
            with self.assertRaisesRegex(BackendError, "bytes differ"):
                self.join(self.main, incorrect)

    def test_unused_boundary_metadata_is_retained_but_selected_interfaces_are_refused(self):
        for kind, encoded in (("assembly", named(17, "routine") + bytes([1, 2, 25, 33])),
                              ("foreign", word(17) + text("unused") + bytes(1) + text("no crossing")),
                              ("foreign", word(17) + text("import") + bytes([1]) + word(2, 4) + b"fn"
                               + bytes([1, 34]) + text("contract"))):
            with self.subTest(kind=kind):
                for used in ([], [17]):
                    self.lib.write_bytes(proof(layer("lib", self.helper, sliced=True, items=[(2, used)],
                                                     **{kind: [encoded]})))
                    if used:
                        with self.assertRaisesRegex(BackendError, "boundary"):
                            self.join(self.main, self.helper)
                    else:
                        record, = self.join(self.main, self.helper)["ordered_layers"][1]["boundaries"]
                        self.assertEqual((record["id"], record["kind"], record["size"]), (17, kind, len(encoded)))

    def test_cycles_missing_linked_items_and_different_compilers_are_refused(self):
        for data, reason in ((proof(layer("lib", self.helper, used=[MAIN])), "cyclic"),
                             (proof(layer("lib", self.helper, used=[8], linked=[8])), "missing linked"),
                             (proof(layer("lib", self.helper), compiler=b"fedcba9876543210"), "compiler")):
            self.lib.write_bytes(data)
            with self.subTest(reason=reason), self.assertRaisesRegex(BackendError, reason):
                self.join(self.main, self.helper)

    def test_header_and_tail_association(self):
        data = self.app.read_bytes()
        for changed in (data[:-1], data.replace(b"opaque", b"change"), data.replace(b"std test", b"axiom: q"),
                        data.replace(b"abcdefpayload", b"abcdeFpayload"), data.replace(b" proof", b" other")):
            self.app.write_bytes(changed)
            with self.assertRaises(BackendError):
                theorem_layers(self.app)

    def test_actual_verdict_order_and_retained_theorem_inputs_required(self):
        self.join(self.main, self.helper, self.data)
        path = self.root / "result.mir"
        args = ["rattle", "verdict", "--crate-name", "checked", self.app.name, self.lib.name]
        action = {"arguments": args, "inputs": ["logic", self.lib.name, self.app.name]}
        report = verdict_mir(path, self.root, action)
        self.assertEqual(report["layer_match"]["ordered_layers"][0]["crate"], "checked")
        self.assertEqual(json.loads(json.dumps(report)), report)
        for bad in (args[:-1], args + ["--extra"], args + [self.lib.name], args[4:]):
            with self.subTest(args=bad), self.assertRaises(BackendError):
                verdict_mir(path, self.root, dict(action, arguments=bad))
        self.app.write_bytes(proof(layer("checked", self.main.replace(b"opaque", b"change"), used=[2])))
        with self.assertRaisesRegex(BackendError, "bytes differ"):
            verdict_mir(path, self.root, action)
