"""Full-store generation over the independent emitter's target language."""
import unittest
from unittest.mock import patch

from cpp_contracts.lifetime import fullstate, target
from cpp_contracts.lifetime.algebra import Unsupported


class FullStoreTests(unittest.TestCase):
    PROGRAM = """pub fn verified(%s, cell_index: u64) -> u64
{
let mut m0 = 0u64;
let mut m1 = 0u64;
let mut m2 = 0u64;
let mut m3 = 0u64;
m0 = (if p0 == 0u64 {1u64} else {2u64});
(if cell_index == 0u64 {m0} else if cell_index == 1u64 {m1}
 else if cell_index == 2u64 {m2} else if cell_index == 3u64 {m3} else {0u64})
}

#[total]
fn main() {}
"""

    def test_one_execution_per_choice_vector_even_when_summaries_coincide(self):
        text = self.PROGRAM % 'p0: u64, p1: u64'
        inputs = [{'kind': 'allocation-failure'}, {'kind': 'exception-storage-failure'}]
        # Only expression conditionals, so execute has no nested statement blocks.
        with patch.object(target, 'parse_program', wraps=target.parse_program) as parse, \
                patch.object(target, 'execute', wraps=target.execute) as execute:
            executable, proof, _ = fullstate.generate(text, inputs, 4)
        parse.assert_called_once()
        self.assertEqual(execute.call_count, 4)
        self.assertIn('if (p0 == 0u64) {\nif (p1 == 0u64)', executable)
        self.assertEqual(executable.count('if (p1 == 0u64)'), 2)
        self.assertEqual(executable.count('m0 = 1u64;'), 2)
        self.assertEqual(executable.count('m0 = 2u64;'), 2)
        summary = next(line for line in proof.splitlines() if line.startswith('executable_summary '))
        self.assertEqual(summary, 'executable_summary p0 p1 cell_index = (cond (eqb p0 0) '
                                  '(cond (eqb cell_index 0) 1 0) (cond (eqb cell_index 0) 2 0))')
        self.assertIn('source_cell_0 (suc failure0) (suc failure1)', proof)

    def test_invalid_environmental_slots_are_rejected(self):
        for parameters, count, reason in [
            ('p0: u32', 1, 'must be u64'),
            ('p0: u64', 2, 'slots differ'),
            (', '.join(f'p{i}: u64' for i in range(9)), 9, 'eight environmental slots'),
        ]:
            with self.subTest(parameters=parameters), self.assertRaisesRegex(Unsupported, reason):
                fullstate.generate(self.PROGRAM % parameters, [{'kind': 'allocation-failure'}] * count, 4)
