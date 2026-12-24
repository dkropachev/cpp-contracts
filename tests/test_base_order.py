"""Check constructor sequencing against Clang's instantiated typed AST."""

import subprocess
import unittest

from cpp_contracts.inventory import driver_identity
from cpp_contracts.inventory.extract import digest
from cpp_contracts.ir.schema import IRError
from cpp_contracts.lifetime.algebra import cell, code, equal, lit, seq, write
from cpp_contracts.lifetime.base_order import check_order, constructor_order, definition, replacement_order


class BaseOrderTests(unittest.TestCase):
    def compile(self, ctor="Owner() : Sink(&item) {}", move=""):
        source = """
#include <new>
#include <utility>
struct Base { int value = 0; };
struct State : Base { State() noexcept {} };
struct Sink {
    Base* saved;
    Sink(Base* value = nullptr) : saved(value) {}
    void bind(Base* ptr) { saved = ptr; }
};
struct Owner : Sink {
    State item;
    State other;
    """ + ctor + """
    void redirect(Owner&& x) {
        if (saved == &x.item) { """ + move + """ }
    }
};
"""
        return subprocess.check_output([driver_identity()["path"], "-std=gnu++23", "-x", "c++", "-fsyntax-only",
                                        "-Xclang", "-ast-dump=json", "-Xclang", "-ast-dump-filter",
                                        "-Xclang", "Owner", "-"], text=True, input=source)

    def order(self, ctor):
        return constructor_order(definition(self.compile(ctor), "_ZN5OwnerC1Ev"), "item")

    def redirect(self, move):
        node = definition(self.compile(move=move), "_ZN5Owner8redirectEOS_")
        return replacement_order(node, "item", "saved")

    def test_initializer_order_precedes_written_order(self):
        # Initializing the member first in the spelling cannot precede the base.
        check = code("require", equal(cell(4), lit(1)))
        for ctor in ("Owner() : Sink(&item) {}", "Owner() : item(), Sink(&item) {}"):
            facts = self.order(ctor)
            self.assertTrue(facts["before_member_construction"])
            self.assertFalse(facts["source_acceptance"])
            self.assertEqual(check_order(facts, reviewed_digest=digest(facts)),
                             seq(write(4, lit(0)), check, write(4, lit(1))))

    def test_binding_after_member_construction(self):
        for ctor in ("Owner() { saved = &item; }", "Owner() { bind(&item); }"):
            facts = self.order(ctor)
            self.assertFalse(facts["before_member_construction"])
            self.assertEqual(check_order(facts, reviewed_digest=digest(facts)),
                             seq(write(4, lit(0)), write(4, lit(1)), code("require", equal(cell(4), lit(1)))))
            self.assertEqual(facts, self.order(ctor))

    def test_reject_indirect_conditional_or_other_member(self):
        for ctor in ("Owner() : Sink(&other) {}", "Owner() { if (!saved) bind(&item); }",
                     "Owner() { auto f = [this] { bind(&item); }; f(); }",
                     "Owner() { bind(&item); saved = nullptr; }"):
            with self.subTest(ctor=ctor), self.assertRaises(IRError):
                self.order(ctor)

    def test_replacement_and_assignment_have_different_base_identities(self):
        stale = self.redirect("saved = &item; new (&item) State(std::move(x.item));")
        fresh = self.redirect("item = std::move(x.item); saved = &item;")
        self.assertEqual(stale["site"], "save-before-replacement")
        self.assertEqual(fresh["site"], "assign-before-save")
        self.assertNotEqual(check_order(stale, reviewed_digest=digest(stale)),
                            check_order(fresh, reviewed_digest=digest(fresh)))
        with self.assertRaises(IRError):
            check_order(stale, reviewed_digest=digest(fresh))
        fresh["slot"] = "other"
        with self.assertRaises(IRError):
            check_order(fresh, reviewed_digest=digest(fresh))

    def test_reject_unrelated_replacement_or_assignment(self):
        for move in ("saved = &item; new (&other) State(std::move(x.item));",
                     "other = std::move(x.item); saved = &item;",
                     "item = std::move(x.other); saved = &item;",
                     "saved = &item; item = std::move(x.item);"):
            with self.subTest(move=move), self.assertRaises(IRError):
                self.redirect(move)

    def test_require_unique_definition(self):
        dump = self.compile()
        for text in ("", dump + dump):
            with self.assertRaisesRegex(IRError, "ambiguous"):
                definition(text, "_ZN5OwnerC1Ev")
