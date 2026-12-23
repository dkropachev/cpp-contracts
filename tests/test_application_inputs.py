from copy import deepcopy
import unittest

from cpp_contracts.executable.composition import CompositionError
from cpp_contracts.executable.composition.application import _merge_orders, _merge_views


class ApplicationInputs(unittest.TestCase):
    def test_shared_suffix_keeps_each_reader_order(self):
        orders = [["a", "c"], ["b", "c", "d"], ["b", "e", "d"]]
        merged = _merge_orders(orders)
        self.assertEqual(sorted(merged), list("abcde"))
        for order in orders:
            self.assertEqual([x for x in merged if x in order], order)

    def test_ambiguous_order_refused(self):
        for orders in [[[]], [["a", "a"]], [["a", "b"], ["b", "c"], ["c", "a"]]]:
            with self.subTest(orders=orders), self.assertRaises(CompositionError):
                _merge_orders(orders)

    def setUp(self):
        self.row = dict(module="M", items=3, file="/a/M.oantt", bytes=49, sha256="first",
                        kernel_bytes=15, kernel_sha256="kernel")
        self.audit = dict(all_views_retained=True, conflicts=[], missing_imports=[], part_views=[],
                          whole_modules={"M": [self.row]}, reader_files=1)
        self.inventory = {"/a": {"M.oantt": {"bytes": 49, "sha256": "first"}}}

    def test_identical_kernel_views_keep_both_sources(self):
        views, modules = {}, {}
        _merge_views(self.audit, self.inventory, views, modules)
        second = deepcopy(self.audit)
        row = second["whole_modules"]["M"][0]
        row.update(file="/b/M.oantt", bytes=50, sha256="second")
        inventory = {"/b": {"M.oantt": {"bytes": 50, "sha256": "second"}}}
        _merge_views(second, inventory, views, modules)
        self.assertEqual(len(views), 2)
        self.assertEqual(len(modules), 1)
        for key in ("kernel_sha256", "kernel_bytes", "items"):
            with self.subTest(key=key), self.assertRaises(CompositionError):
                changed = deepcopy(second)
                changed["whole_modules"]["M"][0][key] = "different"
                _merge_views(changed, inventory, {}, modules)

    def test_partial_or_unbound_view_rejected(self):
        for mutation in [dict(all_views_retained=False), dict(conflicts=["M"]), dict(missing_imports=["N"]),
                         dict(part_views=["M"]), dict(reader_files=2), dict(whole_modules={"M": []}),
                         dict(whole_modules={"M": [self.row, self.row]}),
                         dict(whole_modules={"M": [dict(self.row, sha256="changed")]})]:
            with self.subTest(mutation=mutation), self.assertRaises(CompositionError):
                _merge_views({**self.audit, **mutation}, self.inventory, {}, {})
