"""Literal span and typed-binding refusals; synthetic inputs are not proofs."""

from copy import deepcopy
from dataclasses import asdict
from pathlib import Path
import tempfile
import unittest

from cpp_contracts.executable.composition import CompositionError, SelectedAbi
from cpp_contracts.executable.composition.literal import _binding, _source_goal
from cpp_contracts.executable.composition.selected import _file


class LiteralCompositionTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.addCleanup(self.temporary.cleanup)
        self.file = Path(self.temporary.name) / 'synthetic-elf-bytes'
        self.file.write_bytes(bytes([0xb8, 42, 0, 0, 0, 0xc3, 1, 2, 3, 4]))
        artifact = _file(self.file)
        self.selected = {'program': {'main': 123}, 'abi': asdict(SelectedAbi()),
                         'artifacts': {'calls': artifact}, 'signatures': {
                             'leaf': {'parameters': [{'bits': 32}], 'result': {'bits': 32}},
                             'bridge': {'parameters': [{'bits': 32}], 'result': {'bits': 32}},
                             'main': {'parameters': [], 'result': {'bits': 8}}}}
        self.model = {'file': artifact['resolved_path'], 'sha256': artifact['sha256'],
                      'bytes': artifact['size'], 'entry': 4102, 'relocations': [],
                      'segments': [{'addr': 4096, 'offset': 0, 'fileSize': 10, 'executable': True}],
                      'symbols': [{'name': 'calls::main', 'offset': 0, 'address': 4096,
                                   'size': 6, 'bytes': list(self.file.read_bytes()[:6])},
                                  {'name': '_start', 'offset': 6, 'address': 4102,
                                   'size': 4, 'bytes': list(self.file.read_bytes()[6:])}]}

    def test_literal_main_leaves_absent_callees_and_interfaces_uninvented(self):
        bound = _binding(self.selected, self.model, 42)
        self.assertEqual(bound['main']['function_id'], 123)
        self.assertIsNone(bound['objects'])
        self.assertIsNone(bound['declaration_interface'])
        self.assertEqual([item['emitted_function_present'] for item in bound['source_callees']], [False, False])
        self.assertIn('no Runtime Start', bound['runtime_entry']['scope'])

    def test_literal_candidate_spans_and_actual_identity_must_agree(self):
        changes = [('sha256', lambda m: m.update(sha256='wrong')),
                   ('file', lambda m: m.update(file='/wrong')),
                   ('entry', lambda m: m.update(entry=4103)),
                   ('bytes', lambda m: m['symbols'][0]['bytes'].__setitem__(1, 41)),
                   ('mapping', lambda m: m['segments'][0].update(offset=1)),
                   ('duplicate', lambda m: m['symbols'].append(deepcopy(m['symbols'][0]))),
                   ('relocations', lambda m: m.update(relocations=[{'type': 4}]))]
        for name, mutate in changes:
            with self.subTest(name=name):
                model = deepcopy(self.model)
                mutate(model)
                with self.assertRaises(CompositionError):
                    _binding(self.selected, model, 42)
        self.file.write_bytes(self.file.read_bytes() + b'changed')
        with self.assertRaises(CompositionError):
            _binding(self.selected, self.model, 42)

    def test_source_types_identifier_abi_and_requested_result_are_checked(self):
        for key, value in [('main', True), ('main', 2**64), ('main', -1)]:
            selected = deepcopy(self.selected)
            selected['program'][key] = value
            with self.assertRaises(CompositionError):
                _binding(selected, self.model, 42)
        for role, field, value in [('main', 'result', {'bits': 32}),
                                  ('leaf', 'parameters', [{'bits': 8}])]:
            selected = deepcopy(self.selected)
            selected['signatures'][role][field] = value
            with self.assertRaises(CompositionError):
                _binding(selected, self.model, 42)
        changed_abi = deepcopy(self.selected)
        changed_abi['abi']['stack_pointer_mod_16'] = 0
        with self.assertRaises(CompositionError):
            _binding(changed_abi, self.model, 42)
        for result in (True, -1, 256):
            with self.assertRaises(CompositionError):
                _binding(self.selected, self.model, result)

    def test_requested_source_result_is_independent_of_the_candidate_immediate(self):
        # A wrong requested result must still be an obligation about the
        # original source, not inferred as true from a candidate byte sequence.
        self.assertEqual(_binding(self.selected, self.model, 41)['main']['requested_source_result'], 41)
        source = _source_goal(41)
        self.assertIn('from Rattle.leaf.specs use entry_status', source)
        self.assertIn('source_entry_status : entry_status ≡ 41', source)
        self.assertIn('source_entry_status = refl', source)
        self.assertNotIn('axiom', source)


if __name__ == '__main__':
    unittest.main()
