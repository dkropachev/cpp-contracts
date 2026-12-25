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
from cpp_contracts.executable.composition.interfaces import (
    FUNCTIONS, GAPS, PROGRAM_ROOTS, _function_spans, _header_goals, _parse_exact_log,
    object_boundary_matrix, prepare_interface_composition, revalidate_interface_composition,
)
from cpp_contracts.executable.composition.layout import (
    Layout, MAX_IMAGE_BYTES, MAX_NAME_BYTES, MAX_OFFSET, require_declarations,
)
from cpp_contracts.executable.composition.placement import _body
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


def objects_fixture():
    models = {}
    roles = [('calls', 1, 'calls::main', 21, 6), ('bridge', 2, 'bridge::forward', 4, 1),
             ('leaf', 3, 'leaf::verified', 4, 1)]
    for ordinal, (role, identifier, name, count, blocks) in enumerate(roles):
        definitions = []
        for i in range(count):
            declaration = {'symbol': ['Function', identifier if i == 2 else 100 + 100 * ordinal + i],
                           'name': list(name.encode()) if i == 2 else [65 + i],
                           'interface': [ordinal + 1] * (20 if role == 'calls' else 26)}
            definitions.append({'declaration': declaration,
                                'contents': {'kind': 'Code', 'bytes': [0xc3], 'relocations': []}})
        models[role] = {'object': {'definitions': definitions, 'imports': []},
                        'blocks': [{'offset': i, 'length': 1, 'literal': [i], 'definitions': []}
                                   for i in range(blocks)]}
    models['calls']['object']['imports'] = [deepcopy(models['bridge']['object']['definitions'][2]['declaration'])]
    models['calls']['object']['imports'] += [{'symbol': ['Function', 1000 + i], 'name': [65 + i], 'interface': [i]}
                                           for i in range(8)]
    models['bridge']['object']['imports'] = [deepcopy(models['leaf']['object']['definitions'][2]['declaration'])]
    models['leaf']['object']['imports'] = [{'symbol': ['Function', 4], 'name': [72], 'interface': [4]}]
    return models


def functions_fixture():
    return {role: {'id': i + 1, 'module': module, 'name': name,
                   'arguments': [] if role == 'main' else ['Ty.Int IntTy.U32'],
                   'result': 'Ty.Int IntTy.U8' if role == 'main' else 'Ty.Int IntTy.U32',
                   'terms': [], 'interface_bytes': [9, 0, 0, 0, 1]}
            for i, (role, (module, _, name)) in enumerate(FUNCTIONS.items())}


class BaselineLayoutTests(unittest.TestCase):
    def test_baseline_call_requires_the_expected_provider_and_offset(self):
        code = {"kind": "Code", "bytes": list(bytes.fromhex("0f8c00000000e800000000")),
                "relocations": [{"offset": 2, "field": ["Near"], "target": ["Runtime", "Overflow"]},
                                {"offset": 7, "field": ["Near"], "target": ["Function", 3]}]}
        callee = {"address": 90, "item": 3}
        self.assertEqual(_body(code, 100, 120, callee), bytes.fromhex("0f8c0e000000e8ebffffff"))
        for change in ({"target": ["Function", 4]}, {"field": ["WordLow"]}, {"offset": 3}):
            changed = deepcopy(code)
            changed["relocations"][1].update(change)
            with self.subTest(change=change), self.assertRaisesRegex(Refusal, "relocation"):
                _body(changed, 100, 120, callee)
        with self.assertRaisesRegex(Refusal, "out of range"):
            _body(code, 100, 106 + 2**31, callee)

    def test_slot_pointer_and_name_accounting(self):
        layout = Layout()
        pointer = {"offset": 1, "addend": MAX_IMAGE_BYTES}
        value = {"kind": "Constant", "bytes": bytes(9), "align": 16, "pointers": [pointer]}
        layout.add(("Static", 9), b"module::unnamed-1", value)
        layout.add(("Thunk", 7), b"foo", {"kind": "Code", "bytes": b"x", "relocations": [{"field": ["Near"]}]})
        layout.add(("Static", 8), b"a-b::named", dict(value, pointers=[]))
        layout.add(("Shortcut", 6), b"memo", {"kind": "Cache", "size": 0, "align": 1})
        self.assertEqual(layout.image_bytes, 8 * 4096 + 32 + 24 + 16 + 32)
        self.assertEqual(layout.name_bytes, 10 + len(b"a-b::named") + 1)
        self.assertEqual(layout.max_alignment, 16)
        self.assertTrue(layout.has_near)
        layout.validate()

    def test_invalid_definition_or_pointer(self):
        for symbol, kind in ((("Function", 1), "Constant"), (("Runtime", "Start"), "Constant"),
                             (("Static", 2000), "Constant"), (("Static", 2002), "Variable"),
                             (("Static", 8), "ThreadLocal"), (("ThreadLocal", 4), "Zeroed"),
                             (("Marker", "PointersEnd"), "Code"), (("Shortcut", 1), "Code")):
            with self.subTest(symbol=symbol), self.assertRaises(Refusal):
                Layout().add(symbol, b"", {"kind": kind, "bytes": b"x", "align": 1})
        for align, offset, addend in ((0, 0, 0), (3, 0, 0), (1, 1, 0), (1, 0, MAX_IMAGE_BYTES + 1)):
            with self.subTest(align=align, offset=offset, addend=addend), self.assertRaises(Refusal):
                Layout().add(("Static", 8), b"", {"kind": "Variable", "bytes": bytes(8), "align": align,
                                                   "pointers": [{"offset": offset, "addend": addend}]})

    def test_size_alignment_and_near_limits(self):
        Layout(image_bytes=MAX_IMAGE_BYTES, max_alignment=4096, name_bytes=MAX_NAME_BYTES - 1).validate()
        Layout(image_bytes=MAX_OFFSET, has_near=True).validate()
        for layout in (Layout(image_bytes=MAX_IMAGE_BYTES + 1), Layout(name_bytes=MAX_NAME_BYTES),
                       Layout(image_bytes=MAX_IMAGE_BYTES, max_alignment=8192),
                       Layout(image_bytes=MAX_OFFSET + 1, has_near=True)):
            with self.subTest(layout=layout), self.assertRaises(Refusal):
                layout.validate()
        for field in ("Near", "Address", "NearOrStub", "AddressOrStub", "WordLow"):
            layout = Layout()
            layout.add(("Function", 5), b"f", {"kind": "Code", "bytes": bytes(7),
                                               "relocations": [{"field": [field]}]})
            self.assertEqual(layout.has_near, field in ("Near", "Address"))

    def test_local_declarations_and_runtime_exceptions(self):
        declared = {("Function", 1)}
        require_declarations("a", [("Marker", "LoadAddress"), ("Static", 2001), ("Runtime", "Copy"),
                                    ("Function", 1)], declared)
        for key in (("Static", 2000), ("Static", 2002), ("Function", 2), ("Recipe", 2)):
            with self.subTest(key=key), self.assertRaisesRegex(Refusal, "undeclared target"):
                require_declarations("a", [key], declared)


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

    def test_every_definition_import_block_and_runtime_gap_accounted(self):
        matrix = object_boundary_matrix(objects_fixture(), [1, 2, 3, 4])
        self.assertEqual(matrix['counts'], {'definitions': 29, 'imports': 11, 'blocks': 8, 'unresolved_imports': 9})
        self.assertFalse(matrix['runtime_start_defined'])
        self.assertIsNone(matrix['link_witness'])
        self.assertIsNone(matrix['source_to_native_witness'])
        self.assertIn('missing internal native body', matrix['imports'][-1]['treatment'])
        self.assertEqual(matrix['ordered_objects'], ['calls', 'bridge', 'leaf'])
        self.assertIn('unsupported', matrix['boundary_cases']['unwinding'])

    def test_known_internal_declaration_interface_or_name_mismatch_refused(self):
        for field in ('interface', 'name'):
            with self.subTest(field=field):
                models = objects_fixture()
                models['calls']['object']['imports'][0][field][0] ^= 1
                with self.assertRaises(CompositionError):
                    object_boundary_matrix(models)

    def test_duplicate_definition_and_dropped_relocation_cannot_hide(self):
        models = objects_fixture()
        models['calls']['object']['definitions'][0]['contents']['bytes'] = [0xe8, 0, 0, 0, 0]
        models['calls']['object']['definitions'][0]['contents']['relocations'] = [
            {'offset': 1, 'field': ['Near'], 'target': ['Runtime', 'Overflow']}]
        matrix = object_boundary_matrix(models)
        self.assertEqual(matrix['targets'][0]['target'], ['Runtime', 'Overflow'])
        self.assertFalse(matrix['targets'][0]['definition_present'])
        models['leaf']['object']['definitions'][0] = deepcopy(models['calls']['object']['definitions'][0])
        with self.assertRaises(CompositionError):
            object_boundary_matrix(models)

    def test_typed_goals_bind_real_header_and_signature_operands_without_holes(self):
        models, functions = objects_fixture(), functions_fixture()
        sources, roots, bindings, edges = _header_goals(models, functions)
        self.assertEqual(len(roots), 8)
        source = sources['Interfaces.antt']
        self.assertIn('main_header ≡ record main_selected', source)
        self.assertIn('signature_for shapes (function_of leaf_selected).parameters', source)
        self.assertIn('pub main_import : main_import_declaration ≡ main_import_definition.declaration', source)
        self.assertNotIn(': _', source)
        self.assertNotIn('= axiom', source)
        self.assertNotIn('CanLink objects', source)
        self.assertEqual(len(bindings['main']['native_interface_bytes']), 20)
        self.assertEqual(len(bindings['bridge']['native_interface_bytes']), 26)
        self.assertNotEqual(bindings['main']['native_interface_bytes'], bindings['main']['canonical_payload'])
        self.assertEqual(len(edges), 2)

    def test_unknown_callee_type_or_missing_actual_body_is_not_an_assumption(self):
        functions = functions_fixture()
        functions['leaf']['arguments'] = ['Ty.Int IntTy.U8']
        with self.assertRaises(CompositionError):
            _header_goals(objects_fixture(), functions)
        models = objects_fixture()
        del models['bridge']['object']['definitions'][2]
        with self.assertRaises(CompositionError):
            _header_goals(models, functions_fixture())


class CompleteFunctionSpanTests(unittest.TestCase):
    def test_entire_records_and_closed_ids_must_match(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            mir, records = root / 'calls.mir', {}
            data = (128).to_bytes(4, 'little') + (1).to_bytes(8, 'little') + b'XX'
            terms = []
            for i, (role, (module, _, name)) in enumerate(FUNCTIONS.items()):
                identifier = i + 1
                arguments = [] if role == 'main' else ['Ty.Int IntTy.U32']
                argument_bytes = b'' if not arguments else b'\x02' + packed(b'\x06\x02')
                if not arguments:
                    argument_bytes = b'\0'
                result = b'\x06\x00' if role == 'main' else b'\x06\x02'
                signature = b'\0\0' + argument_bytes + result
                body = bytes([13, 0, 0])
                payload = signature + b'\0\0\x02' + packed(body)
                item = packed(payload)
                name_bytes = name.encode()
                named = identifier.to_bytes(8, 'little') + compact(len(name_bytes)) + name_bytes + item
                offset = len(data)
                canonical = signature + bytes(3)
                records[module] = dict(name=name, id=identifier, named_offset=offset, named_bytes=list(named),
                                       item_offset=offset + 8 + len(compact(len(name_bytes))) + len(name_bytes),
                                       item_bytes=list(item), generic_parameter_count=0, terms=[], arguments=arguments,
                                       result='Ty.Int IntTy.U8' if role == 'main' else 'Ty.Int IntTy.U32',
                                       variables=[], body_count=1, body_bytes=list(body),
                                       interface_bytes=list(packed(canonical)), max_type_depth=128, envelope_main=1)
                data += named
                terms.append({'name': 'Own17Program.' + role,
                              'statement': f'synthetic.functions (\\nat {identifier})) "Rattle-artifact_calls-specs.{module}.selected.@abbrev" {{0}}'})
            mir.write_bytes(data)
            identity = _file(mir)
            for record in records.values():
                record.update(sha256=identity['sha256'], file_bytes=identity['size'])
            path = root / 'functions.json'
            path.write_text(json.dumps(records))
            actual = _function_spans(path, identity, terms)
            self.assertEqual(len(actual), 4)
            self.assertEqual(actual['main']['body_bytes'], [13, 0, 0])
            self.assertEqual(actual['leaf']['arguments'], ['Ty.Int IntTy.U32'])
            for field, value in [('variables', ['Ty.Unit']), ('body_bytes', [13]), ('result', 'Ty.Int IntTy.U32'),
                                 ('item_offset', 0)]:
                changed = deepcopy(records)
                changed['Main'][field] = value
                path.write_text(json.dumps(changed))
                with self.subTest(field=field), self.assertRaises(CompositionError):
                    _function_spans(path, identity, terms)
            path.write_text(json.dumps(records))
            changed_terms = deepcopy(terms)
            changed_terms[0]['statement'] = changed_terms[0]['statement'].replace('nat 1', 'nat 9')
            with self.assertRaises(CompositionError):
                _function_spans(path, identity, changed_terms)
            path.write_text(json.dumps({k:v for k,v in records.items() if k != 'Arithmetic'}))
            with self.assertRaises(CompositionError):
                _function_spans(path, identity, terms)


class CapturedProtocolTests(unittest.TestCase):
    def setUp(self):
        self.inputs = ['cache-' + str(i) for i in range(41)]
        self.argv = ['/usr/local/bin/antt-core', '--kernel', 'both', '--allow-native-ext', 'nat,char,string']
        for name in PROGRAM_ROOTS:
            self.argv += ['--show', name]
        self.argv += self.inputs + ['ProgramLookup.core.antt']
        lines = []
        for phase in ('new', 'proved'):
            lines += ['kernel: ' + phase]
            lines += ['"' + folder + '": 1 module checked; not checked: 0 files with statements alone; not read: 0 other files'
                      for folder in self.inputs]
        lines += ['checked: 123 items']
        for root in PROGRAM_ROOTS:
            lines += ['"' + root + '" : "synthetic.type"',
                      '-- it rests on 10 other items; items that took an answer from native code: 1; axioms: none']
        self.text = '\n'.join(lines + [_GLOBAL_GUARD])

    def test_full_order_and_singular_protocol_keeps_whole_failure(self):
        result = _parse_exact_log(self.text, self.argv, PROGRAM_ROOTS, self.inputs, 1)
        self.assertEqual(result['whole_exit_code'], 1)
        self.assertEqual(result['ordered_cache_inputs']['proved'], self.inputs)
        self.assertEqual(len(result['terms']), 13)

    def test_no_caller_status_can_hide_missing_phase_or_census(self):
        bad = [self.text.replace('kernel: proved', 'kernel: omitted'),
               self.text.replace('axioms: none', 'axioms: "unknown"', 1),
               self.text.replace('axioms: none', '\naxioms: none', 1),
               self.text.replace('"cache-2": 1 module checked;', '"other": 1 module checked;', 1),
               self.text.replace(_GLOBAL_GUARD, 'antt-core: TypeMismatch')]
        for text in bad:
            with self.subTest(text=text[-100:]), self.assertRaises(CompositionError):
                _parse_exact_log(text, self.argv, PROGRAM_ROOTS, self.inputs, 1)
        with self.assertRaises(CompositionError):
            _parse_exact_log(self.text, self.argv, PROGRAM_ROOTS, self.inputs, 143)


class SavedReportTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        workspace = self.root / 'inputs'
        workspace.mkdir()
        self.files = {}
        for name in ('source', 'runtime', 'model', 'proof', 'object'):
            path = workspace / name
            path.write_text(name)
            self.files[name] = path
        self.kw = dict(positive_run=workspace, kernel_audit=self.files['proof'], rattle_root=workspace,
                       program_plan=self.files['proof'], program_run=workspace, object_plan=self.files['proof'],
                       object_run=workspace, model_kernel_run=workspace, function_records=self.files['source'],
                       object_files=[self.files['object']], source_operand_receipt=self.files['source'],
                       runtime_inputs=[self.files['runtime']], external_models={'external-model': self.files['model']})
        self.patch = patch('cpp_contracts.executable.composition.interfaces._interface_snapshot', side_effect=self.snapshot)
        self.patch.start()
        self.addCleanup(self.patch.stop)

    def snapshot(self, **arguments):
        # Transport fixture, NOT a substitute for the independently tested
        # packet/transcript/data validation or any actual proof component.
        abi = arguments.get('abi', SelectedAbi())
        if abi != SelectedAbi():
            raise CompositionError('unsupported ABI')
        from cpp_contracts.executable.composition.capture import _implementation
        return {'selected': {'external_models': {n: _file(p) for n, p in arguments['external_models'].items()}},
                'implementation': _implementation(), 'ordered_object_files': [_file(p) for p in arguments['object_files']],
                'matrix': object_boundary_matrix(objects_fixture(), [1, 2, 3, 4]),
                'requested_bridge_roots': ['unchecked.bridge'],
                'goal_sources': {'Lib.antt': '-- synthetic transport only\n'},
                'all_source_proof_model_files': {n: _file(p) for n, p in self.files.items()},
                'runtime_inputs': [_file(p) for p in arguments['runtime_inputs']],
                'external_models': {n: _file(p) for n, p in arguments['external_models'].items()}, 'abi': asdict(abi)}

    def prepare(self, name='out'):
        return prepare_interface_composition(directory=self.root / name, **self.kw)

    def test_save_load_revalidate_keeps_unchecked_roots_and_complete_boundaries(self):
        self.prepare()
        saved = json.loads((self.root / 'out/report.json').read_text())
        result = revalidate_interface_composition(saved, **self.kw)
        self.assertTrue(result['current'])
        self.assertEqual(result['outcome'], 'unproved')
        self.assertEqual(saved['checked_bridge_roots'], [])
        self.assertEqual(saved['obligation_gaps'], GAPS)
        self.assertEqual(saved['boundary_matrix']['counts']['definitions'], 29)

    def test_independent_source_runtime_model_proof_and_object_mutations_invalidate(self):
        report = self.prepare()
        for name, path in self.files.items():
            with self.subTest(name=name):
                old = path.read_bytes()
                path.write_bytes(old + b'changed')
                self.assertFalse(revalidate_interface_composition(report, **self.kw)['current'])
                path.write_bytes(old)
        self.assertTrue(revalidate_interface_composition(report, **self.kw)['current'])

    def test_link_order_repetition_abi_and_generated_goal_drift_invalidate(self):
        report = self.prepare()
        for argument, value in [('runtime_inputs', []), ('object_files', [self.files['object']] * 2),
                                ('abi', SelectedAbi(stack_pointer_mod_16=0)), ('external_models', {})]:
            with self.subTest(argument=argument):
                changed = dict(self.kw, **{argument: value})
                self.assertFalse(revalidate_interface_composition(report, **changed)['current'])
        path = self.root / 'out/Lib.antt'
        path.write_text('-- altered theorem\n')
        self.assertFalse(revalidate_interface_composition(report, **self.kw)['current'])

    def test_forged_status_or_dropped_boundary_cannot_promote_report(self):
        report = self.prepare()
        for mutate in (lambda r: r.update(outcome='proved'), lambda r: r.update(checked_bridge_roots=['unchecked.bridge']), lambda r: r.update(applicability='proved'),
                       lambda r: r.update(scope='unconditional executable proof'),
                       lambda r: r['boundary_matrix']['imports'].pop(), lambda r: r['obligation_gaps'].pop('closed-native-link')):
            changed = deepcopy(report)
            mutate(changed)
            self.assertFalse(revalidate_interface_composition(changed, **self.kw)['current'])

    def test_output_cannot_overlap_input_or_reuse_failed_attempt(self):
        with self.assertRaises(CompositionError):
            prepare_interface_composition(directory=self.root / 'inputs/inside', **self.kw)
        self.prepare()
        with self.assertRaises(FileExistsError):
            self.prepare()


if __name__ == '__main__':
    unittest.main()
