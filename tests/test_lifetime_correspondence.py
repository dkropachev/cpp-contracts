"""Pure metadata tests; no Clang, proof checker or native target is invoked."""
import copy
import unittest

from cpp_contracts.lifetime.correspondence import compiler_correspondence


SOURCE = {'begin': {'file': 'unit.cc', 'line': 1, 'column': 1, 'offset': 0},
          'end': {'file': 'unit.cc', 'line': 1, 'column': 2, 'offset': 1}}


def node(op, identity, **fields):
    return {'op': op, 'id': identity, 'source': SOURCE, **fields}


def fixture():
    cleanup = node('destroy', 'local-cleanup', invocation=node('call', 'dtor-call', target='dtor'))
    result = node('record-return', 'result-return', initializer=node('literal', 'init'),
                  cleanup=node('destroy', 'result-cleanup', invocation=None))
    functions = [
        {'id': 'entry', 'ir_fingerprint': 'entry-hash', 'noexcept': False,
         'closure_status': 'extracted', 'body': node('scope', 'entry-body', statements=[
             node('expression', 'invoke', expression=node('call', 'callee', target='factory'))])},
        {'id': 'factory', 'noexcept': False, 'closure_status': 'extracted',
         'body': node('scope', 'factory-body', statements=[
             node('construct', 'local', cleanup=cleanup), result])},
        {'id': 'dtor', 'noexcept': False, 'closure_status': 'extracted',
         'body': node('scope', 'dtor-body', statements=[node('throw', 'actual-throw')])}]
    return {'source_revision': 'revision', 'profiles': [{'id': 'profile', 'functions': functions}]}


class CorrespondenceTests(unittest.TestCase):
    def report(self, ir=None):
        return compiler_correspondence(ir or fixture(), 'profile', 'entry')

    def test_actual_canonical_cleanup_effect_and_source_are_retained(self):
        ir = fixture(); original = copy.deepcopy(ir); report = self.report(ir)
        self.assertEqual(ir, original)
        self.assertEqual(report['status'], 'unproved')
        self.assertFalse(report['native_binary_acceptance'])
        occurrence, = report['occurrences']
        self.assertEqual(occurrence['function_id'], 'factory')
        cleanup, = occurrence['potentially_throwing_cleanup']
        self.assertEqual(cleanup['target_id'], 'dtor')
        self.assertEqual(cleanup['effects'][0]['node'], 'actual-throw')
        self.assertEqual(cleanup['source'], SOURCE)

    def test_noexcept_barrier_is_not_an_escaping_throw(self):
        ir = fixture(); ir['profiles'][0]['functions'][2]['noexcept'] = True
        report = self.report(ir)
        self.assertEqual(report['boundary'], 'not-identified')
        self.assertEqual(report['status'], 'unproved')
        self.assertFalse(report['native_binary_acceptance'])

    def test_caught_or_unreachable_throw_is_only_conservative_evidence(self):
        report = self.report()
        self.assertIn('not a path-feasibility proof', report['occurrences'][0]['reachability'])
        self.assertIn('not an observed binary failure', report['historical_observation'])

    def test_earlier_exited_scope_does_not_remain_in_return_cleanup(self):
        ir = fixture(); body = ir['profiles'][0]['functions'][1]['body']
        body['statements'][0] = node('scope', 'exited', statements=[body['statements'][0]])
        self.assertEqual(self.report(ir)['boundary'], 'not-identified')

    def test_later_declaration_is_not_return_cleanup(self):
        ir = fixture(); body = ir['profiles'][0]['functions'][1]['body']
        body['statements'].reverse()
        self.assertEqual(self.report(ir)['boundary'], 'not-identified')

    def test_list_valued_declaration_sequence_retains_cleanup(self):
        ir = fixture(); body = ir['profiles'][0]['functions'][1]['body']
        body['statements'][0] = [body['statements'][0]]
        self.assertEqual(self.report(ir)['boundary'], 'completed-result-throwing-return-cleanup')

    def test_full_expression_preserves_lexical_cleanup_but_not_argument_cleanup(self):
        ir = fixture(); body = ir['profiles'][0]['functions'][1]['body']
        local = body['statements'][0]
        local['invocation'] = node('record-argument', 'argument', cleanup=node(
            'destroy', 'temporary-cleanup', invocation=node('call', 'temporary-dtor', target='dtor')))
        body['statements'][0] = node('full-expression', 'declaration-boundary', body=[local])
        occurrence, = self.report(ir)['occurrences']
        cleanup, = occurrence['potentially_throwing_cleanup']
        self.assertEqual(cleanup['cleanup_node'], 'local-cleanup')
        self.assertEqual(cleanup['target_id'], 'dtor')

    def test_full_expression_does_not_export_an_exited_nested_scope(self):
        ir = fixture(); body = ir['profiles'][0]['functions'][1]['body']
        body['statements'][0] = node('full-expression', 'wrapper', body=node(
            'scope', 'exited', statements=[body['statements'][0]]))
        self.assertEqual(self.report(ir)['boundary'], 'not-identified')

    def test_unrelated_unreachable_factory_does_not_flag_scalar_entry(self):
        ir = fixture(); ir['profiles'][0]['functions'][0]['body'] = node('return', 'scalar')
        self.assertEqual(self.report(ir)['boundary'], 'not-identified')

    def test_names_and_supporting_definition_location_do_not_control_detection(self):
        ir = fixture(); profile = ir['profiles'][0]
        for function in profile['functions']:
            function['qualified_name'] = 'unrelated_name'
        profile['native_supporting_definitions'] = [profile['functions'].pop()]
        self.assertEqual(self.report(ir)['boundary'], 'completed-result-throwing-return-cleanup')

    def test_unproved_cleanup_is_not_silently_treated_as_nothrow(self):
        ir = fixture(); ir['profiles'][0]['functions'].pop()
        effect = self.report(ir)['occurrences'][0]['potentially_throwing_cleanup'][0]['effects'][0]
        self.assertEqual(effect['kind'], 'unproved-callee-effect')

    def test_by_value_parameter_retains_actual_formal_and_canonical_destructor(self):
        ir = fixture(); function = ir['profiles'][0]['functions'][1]
        function['body']['statements'].pop(0)
        function['parameters'] = [{'id': 'actual-formal', 'source': SOURCE,
                                   'type': {'kind': 'record', 'destructor': 'dtor'}}]
        cleanup, = self.report(ir)['occurrences'][0]['potentially_throwing_cleanup']
        self.assertEqual(cleanup['parameter_id'], 'actual-formal')
        self.assertEqual(cleanup['target_id'], 'dtor')

    def test_return_expression_temporary_cleanup_is_included(self):
        ir = fixture(); function = ir['profiles'][0]['functions'][1]
        local = function['body']['statements'].pop(0)
        function['body']['statements'][0]['initializer'] = node(
            'materialize-record', 'actual-temporary', cleanup=local['cleanup'])
        cleanup, = self.report(ir)['occurrences'][0]['potentially_throwing_cleanup']
        self.assertEqual(cleanup['kind'], 'return-expression-object')

    def test_throwing_helper_inside_destructor_keeps_call_chain(self):
        ir = fixture(); functions = ir['profiles'][0]['functions']
        functions[2]['body'] = node('scope', 'dtor-body', statements=[node('call', 'actual-helper-call', target='helper')])
        functions.append({'id': 'helper', 'noexcept': False, 'closure_status': 'extracted',
                          'body': node('throw', 'actual-helper-throw')})
        effect = self.report(ir)['occurrences'][0]['potentially_throwing_cleanup'][0]['effects'][0]
        self.assertEqual(effect['callee'], 'helper')
        self.assertEqual(effect['effects'][0]['node'], 'actual-helper-throw')

    def test_throwing_allocation_inside_destructor_keeps_source_effect(self):
        ir = fixture(); destructor = ir['profiles'][0]['functions'][2]
        destructor['body'] = node('scope', 'dtor-body', statements=[node(
            'allocate', 'actual-allocation', outcomes=['normal', 'std::bad_alloc'])])
        cleanup, = self.report(ir)['occurrences'][0]['potentially_throwing_cleanup']
        self.assertEqual(cleanup['effects'], [{'target_id': 'dtor', 'node': 'actual-allocation',
            'source': SOURCE, 'kind': 'allocation-effect', 'exception_type': 'std::bad_alloc'}])
        destructor['noexcept'] = True
        self.assertEqual(self.report(ir)['boundary'], 'not-identified')

    def test_changed_callee_body_changes_report_binding(self):
        ir = fixture(); before = self.report(ir)['fingerprint']
        ir['profiles'][0]['functions'][2]['body']['statements'][0]['id'] = 'other-source-throw'
        self.assertNotEqual(before, self.report(ir)['fingerprint'])

    def test_missing_selection_refuses(self):
        with self.assertRaises(ValueError):
            compiler_correspondence(fixture(), 'other-profile', 'entry')
        with self.assertRaises(ValueError):
            compiler_correspondence(fixture(), 'profile', 'other-target')
