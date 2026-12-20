"""Synthetic transcript refusal tests; these do not replace real kernel checks."""

import unittest

from cpp_contracts.executable.composition import CompositionError
from cpp_contracts.executable.composition.evidence import _GLOBAL_GUARD, _kernel_invocation, _parse_kernel_log


class KernelEvidenceTests(unittest.TestCase):
    def text(self, ending="passed", census="none"):
        return ("kernel: new\n1 module checked; synthetic summary\n"
                "kernel: proved\n1 module checked; synthetic summary\nchecked: synthetic\n"
                '"selected.term" : synthetic_type\n'
                "-- it rests on 2 other items; items that took an answer from native code: 1; axioms: "
                + census + "\n" + ending + "\n")

    def parse(self, text, code=0):
        return _parse_kernel_log(text, ("selected.term",), exit_code=code, cache_count=1)

    def test_scoped_terms_preserve_whole_guard_failure(self):
        parsed = self.parse(self.text(_GLOBAL_GUARD), 1)
        self.assertEqual(parsed["whole_exit_code"], 1)
        self.assertEqual(parsed["whole_diagnostic"], [_GLOBAL_GUARD])
        self.assertEqual(parsed["terms"][0]["axioms"], [])

    def test_incomplete_or_limited_phase_cannot_supply_terms(self):
        for text in (self.text().replace("kernel: proved", "missing phase"),
                     self.text().replace("checked: synthetic", "not checked: task limit\nchecked: synthetic"),
                     self.text().replace("1 module checked; synthetic summary\n", "", 1)):
            with self.assertRaises(CompositionError):
                self.parse(text)

    def test_selected_axioms_and_missing_roots_are_rejected(self):
        for text in (self.text(census="Prim.Axiom.ac"), self.text().replace('"selected.term"', '"another.term"')):
            with self.assertRaises(CompositionError):
                self.parse(text)

    def test_invocation_cannot_relax_kernel_axioms_or_native_extensions(self):
        argv = ["/usr/local/bin/antt-core", "--kernel", "both", "--allow-native-ext", "nat",
                "--show", "selected.term", "/synthetic/cache"]
        self.assertTrue(_kernel_invocation(argv, ("selected.term",), "nat"))
        for extra in (["--allow-axioms=Prim.Axiom.ac"], ["--kernel", "new"], ["--force=0"]):
            self.assertFalse(_kernel_invocation(argv + extra, ("selected.term",), "nat"))
        self.assertFalse(_kernel_invocation(argv, ("selected.term",), "nat,list,char,string"))

    def test_other_failures_and_claimed_exit_are_rejected(self):
        for text, code in ((self.text("antt-core: another error"), 1),
                           (self.text(_GLOBAL_GUARD), 0), (self.text(), 1)):
            with self.assertRaises(CompositionError):
                self.parse(text, code)


if __name__ == "__main__":
    unittest.main()
