"""HOST-only guards: no compiler, frontend, proof, container or workflow call."""
import copy
import json
from pathlib import Path
import shutil
import tempfile
import unittest

from test_preservation_full_mir import (ROOT, CONTRACTS, SCOPE, binding_shape,
                                        program_shape, source_portability)


class FullMirPreparationTests(unittest.TestCase):
    def source_fixture(self, directory):
        source = Path(directory) / 'source'
        shutil.copytree(ROOT / 'tests/fixtures/lifetime', source)
        scope = json.loads(SCOPE.read_text())
        # Synthetic metadata tests guard behavior only; never supplies an AST,
        # IR, correspondence theorem, proof receipt or frontend observation.
        bindings = [{'id': fid, 'canonical_signature': 'synthetic-host-only',
                     'profiles': {'c++23-dev': {'source_fingerprint': 'a' * 64,
                         'input_fingerprint': 'b' * 64, 'dependency_fingerprint': 'c' * 64}}}
                    for fid in scope['all_target_ids']]
        scope['binding_nonprovenance_sha256'] = {row['id']: binding_shape(row) for row in bindings}
        sidecar = source / 'src/cases.cc.contracts.hpp'
        sidecar.write_bytes(CONTRACTS.read_bytes() + b''.join(
            ('//@ bind ' + json.dumps(row) + '\n').encode() for row in bindings))
        return source, scope, bindings

    def write_bindings(self, source, bindings):
        (source / 'src/cases.cc.contracts.hpp').write_bytes(CONTRACTS.read_bytes() + b''.join(
            ('//@ bind ' + json.dumps(row) + '\n').encode() for row in bindings))

    def test_cpp_and_all_annotations_are_guarded_without_frontend(self):
        with tempfile.TemporaryDirectory() as temporary:
            source, scope, _ = self.source_fixture(temporary)
            result = source_portability(source, scope)
            self.assertIn('unproved', result['proof_status'])
            cpp = source / 'src/cases.cc'
            cpp.write_bytes(cpp.read_bytes().replace(b'throw value;', b'throw 0u;', 1))
            with self.assertRaisesRegex(ValueError, r'C\+\+ body'):
                source_portability(source, scope)
        with tempfile.TemporaryDirectory() as temporary:
            source, scope, _ = self.source_fixture(temporary)
            p = source / 'src/cases.cc.contracts.hpp'
            p.write_bytes(p.read_bytes().replace(b'//@ requires true', b'//@ requires value == 0', 1))
            with self.assertRaisesRegex(ValueError, 'nonbinding'):
                source_portability(source, scope)

    def test_only_two_provenance_fields_can_change_and_are_required(self):
        with tempfile.TemporaryDirectory() as temporary:
            source, scope, bindings = self.source_fixture(temporary)
            for field in ('input_fingerprint', 'dependency_fingerprint'):
                bindings[0]['profiles']['c++23-dev'][field] = 'd' * 64
            self.write_bindings(source, bindings)
            source_portability(source, scope)
            bindings[0]['profiles']['c++23-dev']['source_fingerprint'] = 'e' * 64
            self.write_bindings(source, bindings)
            with self.assertRaisesRegex(ValueError, 'beyond the two'):
                source_portability(source, scope)
        for field, value in (('input_fingerprint', ''), ('dependency_fingerprint', None)):
            row = {'id': 'test', 'profiles': {'c++23-dev': {
                'input_fingerprint': 'b' * 64, 'dependency_fingerprint': 'c' * 64}}}
            row['profiles']['c++23-dev'][field] = value
            with self.assertRaisesRegex(ValueError, 'actual observing-context'):
                binding_shape(row)

    def test_canonical_scope_and_all_other_binding_fields_are_guarded(self):
        for change in ('target', 'qualifiers', 'missing'):
            with self.subTest(change=change), tempfile.TemporaryDirectory() as temporary:
                source, scope, bindings = self.source_fixture(temporary)
                if change == 'target':
                    bindings[0]['id'] = 'clang:' + 'f' * 64
                elif change == 'qualifiers':
                    bindings[0]['qualifiers'] = ['changed']
                else:
                    bindings.pop()
                self.write_bindings(source, bindings)
                with self.assertRaises(ValueError):
                    source_portability(source, scope)

    def program_fixture(self, directory):
        root = Path(directory)
        for part in ('specification/inputs', 'src', 'antt/src', 'proofs'):
            (root / part).mkdir(parents=True, exist_ok=True)
        (root / 'specification/inputs/executable-layout.json').write_text(json.dumps({'cells': 72}))
        (root / 'specification/inputs/ast-context-0.json').write_text(json.dumps({
            'object_relation': [None] * 10, 'input_relation': [0, 1, 2]}))
        (root / 'src/main.rt').write_text('pub fn verified(p0: u32, p1: u64, p2: u64, cell_index: u64) -> u64\n'
            ' ensures { result ≡ specs.source p0 p1 p2 cell_index }\n')
        obligations = ''.join(name + ' : (p0 : ℕ) → (p1 : ℕ) → (p2 : ℕ) → '
            + ('(cell_index : ℕ) → ' if name == 'ir_to_mir_operand' else '') + 'p0 < 4294967296 → test\n'
            for name in ('ast_to_ir_context_0', 'ast_to_mir_operand_context_0', 'ir_to_mir_operand'))
        (root / 'antt/src/Lib.antt').write_text(obligations)
        (root / 'proofs/Lib.antt').write_text('from Rattle.checked.crate.needs use verified-returns-goal\n'
            + ''.join('pub selector_' + str(i) + ' test\n' for i in range(72))
            + 'pub selector_tail test 72 ≤ known.args.cell_index\ncoverage 72 known.args.cell_index\n')
        return root

    def test_generated_shape_requires_full_store_machine_and_unbounded_domains(self):
        scope = json.loads(SCOPE.read_text())
        changes = [('specification/inputs/executable-layout.json', '72', '71'),
            ('src/main.rt', 'p1: u64', 'p1: u8'),
            ('src/main.rt', 'specs.source', 'other.source'),
            ('antt/src/Lib.antt', 'p0 < 4294967296 →', 'p0 < 4294967296 → p1 < 2 →'),
            ('antt/src/Lib.antt', 'p0 < 4294967296 →', 'p0 < 4294967296 → p0 < 100 →'),
            ('proofs/Lib.antt', 'pub selector_71 ', 'pub missing_selector '),
            ('proofs/Lib.antt', 'pub selector_tail ', 'pub missing_tail '),
            ('proofs/Lib.antt', 'Rattle.checked.crate.needs', 'Rattle.other.crate.needs')]
        for relative, before, after in changes:
            with self.subTest(change=(relative, after)), tempfile.TemporaryDirectory() as temporary:
                root = self.program_fixture(temporary)
                self.assertIn('unproved', program_shape(root, scope)['proof_status'])
                path = root / relative
                path.write_text(path.read_text().replace(before, after))
                with self.assertRaises(ValueError):
                    program_shape(root, scope)

    def test_current_cli_default_constructor_and_evidence_aware_base_factory(self):
        from cpp_contracts.lifetime.algebra import Reify
        from cpp_contracts.lifetime.evidence import LifetimeEvidence
        from cpp_contracts.preservation.strategy import StateCorrespondenceStrategy
        from cpp_contracts.preservation.source_stage import LiteralStateSourceStrategy
        paths = (Path('/unused/source'), Path('/unused/compile_commands.json'),
                 ROOT / 'environment/profiles.json', ROOT / 'environment/toolchain.lock.json')
        default = StateCorrespondenceStrategy(*paths, selected_profiles=['c++23-dev'])
        self.assertIsNone(default.delegate.component_adapter)
        evidence = LifetimeEvidence(builtin_targets=())
        literal = LiteralStateSourceStrategy(*paths, source_evidence=evidence, selected_profiles=['c++23-dev'])
        self.assertIs(literal.delegate.source_evidence, evidence)
        self.assertIs(literal.delegate.component_adapter.Reifier, Reify)
        self.assertIs(literal.extension, literal.delegate.extension)
        self.assertEqual(default.options, literal.options)
        self.assertEqual(default.inputs, literal.inputs)


if __name__ == '__main__':
    unittest.main()
