"""Pure target/proof-generator tests; no frontend, checker, or target execution."""
import unittest

from cpp_contracts.lifetime.algebra import Unsupported
from cpp_contracts.lifetime.fullstate import (generate, low_mask_facts, low_mask_width,
                                             natural, return_bridge)


class MaskBridgeTests(unittest.TestCase):
    def test_actual_u32_mask_operand_keeps_wrapping_u64_modulo(self):
        term = ('&', ('wrapping_add', ('cast', 'u64', ('input', 'p0', 'u32')),
                     ('num', 1)), ('num', 4294967295))
        facts = low_mask_facts(term, {'p0': 'known.args.p0'})
        self.assertEqual(facts, ((32, '((known.args.p0 + 1) % 18446744073709551616)'),))
        self.assertEqual(natural(term), '(((p0 + 1) % 18446744073709551616) % 4294967296)')
        proof = return_bridge('source_form known.args.p0 known.args.cell_index known.ranges.p0',
                              'source_zero_tail known.args.p0 known.args.cell_index known.ranges.p0 outside',
                              12, mask_facts=facts)
        self.assertIn('low_mask_32 value = bit_and-two-pow-sub-one 32 value', proof)
        self.assertIn('low_mask_32 (((known.args.p0 + 1) % 18446744073709551616))', proof)
        self.assertNotIn('known.m1', proof)
        self.assertNotIn('known.wrapping_add', proof)

    def test_actual_mask_operand_operators_are_imported(self):
        term = ('&', ('wrapping_add', ('cast', 'u64', ('input', 'p0', 'u32')),
                     ('num', 1)), ('num', 4294967295))
        facts = low_mask_facts(term, {'p0': 'known.args.p0'})
        proof = return_bridge('form', 'tail', 12, mask_facts=facts)
        imported = {name.strip() for line in proof.splitlines()
                    if line.startswith('from Prim.Native.Nat use ')
                    for name in line.removeprefix('from Prim.Native.Nat use ').split(',')}
        # These are the operators in the actual emitted wrap operand, whose
        # explicit instantiation must resolve names before any tactic runs.
        required = {f'◌{operator}◌' for operator in ('+', '%')
                    if any(f' {operator} ' in operand for _, operand in facts)}
        self.assertEqual(required, {'◌+◌', '◌%◌'})
        self.assertTrue(required <= imported, (required, imported))

    def test_public_goal_and_every_selector_signature_are_unchanged(self):
        baseline = return_bridge('form', 'tail', 12)
        candidate = return_bridge('form', 'tail', 12, mask_facts=((32, 'known.args.p0'),))
        def signatures(text):
            return [line for line in text.splitlines()
                    if line.startswith(('pub selector_', 'pub in_bounds', 'pub verified-returns'))]
        self.assertEqual(signatures(candidate), signatures(baseline))
        self.assertEqual(sum(line.startswith('pub selector_') for line in candidate.splitlines()), 13)
        self.assertIn('coverage 12 known.args.cell_index', candidate)
        self.assertIn('(λ outside. selector_tail known outside)', candidate)
        self.assertNotIn('requires', candidate)

    def test_exact_finite_widths_and_operands_are_deduplicated(self):
        first = ('&', ('input', 'p0', 'u64'), ('num', 255))
        second = ('&', first, ('num', 4294967295))
        facts = low_mask_facts(('if', ('bool', True), second, second), {'p0': 'known.args.p0'})
        self.assertEqual(facts, ((8, 'known.args.p0'), (32, '(known.args.p0 % 256)')))
        proof = return_bridge('form', 'tail', 4, mask_facts=facts)
        self.assertEqual(proof.count('pub low_mask_8 :'), 1)
        self.assertEqual(proof.count('pub low_mask_32 :'), 1)
        self.assertNotIn('pub low_mask_64', proof)

    def test_mask_extremes_remain_mathematical_equalities(self):
        self.assertEqual(low_mask_width(('num', 0)), 0)
        self.assertEqual(low_mask_width(('num', 2**64-1)), 64)
        self.assertIn('value % 18446744073709551616',
                      return_bridge('form', 'tail', 4, mask_facts=((64, 'known.args.p0'),)))

    def test_invalid_or_non_low_masks_refuse(self):
        for mask in (('num', 5), ('num', -1), ('num', True), ('num', 2**64), ('input', 'p0', 'u64')):
            with self.subTest(mask=mask), self.assertRaises(Unsupported):
                low_mask_facts(('&', ('input', 'p0', 'u64'), mask), {'p0': 'known.args.p0'})

    def test_missing_actual_input_binding_refuses(self):
        with self.assertRaisesRegex(Unsupported, 'actual target input'):
            low_mask_facts(('&', ('input', 'p0', 'u32'), ('num', 255)), {})

    def test_subtraction_and_multiplication_import_their_actual_operators(self):
        for operation, symbol in [('wrapping_sub', '◌-◌'), ('wrapping_mul', '◌*◌')]:
            with self.subTest(operation=operation):
                term = ('&', (operation, ('input', 'p0', 'u64'), ('num', 2)), ('num', 255))
                facts = low_mask_facts(term, {'p0': 'known.args.p0'})
                proof = return_bridge('form', 'tail', 12, mask_facts=facts)
                self.assertIn('from Prim.Native.Nat use '+symbol+'\n', proof)
                self.assertIn('low_mask_8 ('+facts[0][1]+')', proof)
                self.assertNotIn('cond', facts[0][1])

    def test_conditional_and_boolean_mask_operands_refuse_before_elaboration(self):
        operands = [('if', ('bool', True), ('num', 1), ('num', 2)),
                    ('bool', True), ('input', 'p0', 'bool'),
                    ('cast', 'u64', ('input', 'p0', 'bool')),
                    ('wrapping_add', ('input', 'p0', 'bool'), ('num', 1)),
                    ('==', ('input', 'p0', 'u64'), ('num', 0))]
        for operand in operands:
            with self.subTest(operand=operand), self.assertRaisesRegex(Unsupported, 'low-mask operand'):
                low_mask_facts(('&', operand, ('num', 255)), {'p0': 'known.args.p0'})

    def test_mask_free_return_bridge_retains_the_original_tactic(self):
        self.assertEqual(low_mask_facts(('num', 1), {}), ())
        proof = return_bridge('form', 'tail', 4)
        self.assertNotIn('native.Bits', proof)
        self.assertNotIn('low_mask_', proof)
        self.assertIn('(grind_qf only (known, selector_is))', proof)

    def test_target_generation_keeps_all_twelve_cells_and_original_u32_range(self):
        # This small target exercises the pass, not C++/MIR correspondence.
        text = ('#![targets("x86_64-linux")]\n\n#[total]\n'
                'pub fn verified(p0: u32, cell_index: u64) -> u64\n'
                ' ensures { result ≡ specs.source p0 cell_index }\n{\n'
                + '\n'.join(f'let mut m{i} = 0u64;' for i in range(12)) + '\n'
                + 'm0=1u64;\nm1=(((p0 as u64)).wrapping_add(1u64) & 4294967295u64);\n'
                + '(if ' + ' else if '.join(f'cell_index == {i}u64 {{m{i}}}' for i in range(12))
                + ' else {0u64})\n}\n\n#[total]\nfn main() {}\n')
        original = text
        inputs = [{'kind': 'source-parameter', 'type': {'kind': 'integer', 'bits': 32}}]
        executable, specification, mirror = generate(text, inputs, 12)
        self.assertIn('m1 = (((p0 as u64)).wrapping_add(1u64) & 4294967295u64);', executable)
        self.assertEqual(text, original)
        self.assertIn('p0 < 4294967296', specification)
        self.assertNotIn('p0 < 4294967295', specification)
        self.assertIn('pub source_form : (p0 : ℕ) (cell_index : ℕ)', specification)
        self.assertIn('pub source_zero_tail : (p0 : ℕ) (cell_index : ℕ)', specification)
        self.assertIn('pub selector_11', mirror)
        self.assertIn('pub selector_tail', mirror)
        self.assertIn('low_mask_32', mirror)
