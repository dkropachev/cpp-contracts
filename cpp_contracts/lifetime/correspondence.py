"""Source-effect boundaries for correspondence with an original C++ binary.

This is a conservative source inspection, not a compiler preservation proof or
a proof verdict. In particular it never changes the normative lifetime model.
"""
import copy

from cpp_contracts.ir.schema import walk_nodes
from cpp_contracts.inventory.extract import digest


def compiler_correspondence(report, profile_id, function_id):
    """Describe reachable returned-result cleanup requiring a compiler check.

    An escaping effect is conservatively possible when a destructor is not
    noexcept and its actual body contains a throw, throwing allocation or a
    possibly throwing call.
    Catch reachability is not proved here. No identified boundary is therefore
    not evidence that the original compiled binary is correct.
    """
    profile = next((p for p in report['profiles'] if p['id'] == profile_id), None)
    if profile is None:
        raise ValueError('compiler correspondence profile is absent')
    functions = {f['id']: f for kind in ('functions', 'supporting_definitions',
                                        'native_supporting_definitions')
                 for f in profile.get(kind, [])}
    if function_id not in functions:
        raise ValueError('compiler correspondence target is absent')
    effects = {}

    def escaping(identity, stack=()):
        if identity in effects:
            return effects[identity]
        function = functions.get(identity)
        if function is not None and function.get('noexcept') is True:
            return []  # A thrown exception terminates rather than escapes.
        if (function is None or function.get('body') is None
                or function.get('closure_status') != 'extracted'):
            return [{'target_id': identity, 'kind': 'unproved-callee-effect'}]
        if identity in stack:
            return [{'target_id': identity, 'kind': 'recursive-callee-effect'}]
        found = []
        for node in walk_nodes(function['body']):
            if node['op'] == 'throw':
                found.append({'target_id': identity, 'node': node['id'],
                              'source': node['source'], 'kind': 'source-throw'})
            elif node['op'] == 'allocate' and 'std::bad_alloc' in node['outcomes']:
                found.append({'target_id': identity, 'node': node['id'],
                              'source': node['source'], 'kind': 'allocation-effect',
                              'exception_type': 'std::bad_alloc'})
            elif node['op'] == 'call':
                children = escaping(node['target'], (*stack, identity))
                if children:
                    found.append({'target_id': identity, 'node': node['id'],
                                  'source': node['source'], 'kind': 'callee-effect',
                                  'callee': node['target'], 'effects': children})
        effects[identity] = found
        return found

    reachable, pending = set(), [function_id]
    while pending:
        identity = pending.pop()
        if identity in reachable:
            continue
        reachable.add(identity)
        function = functions.get(identity)
        if function and function.get('body'):
            pending.extend(n['target'] for n in walk_nodes(function['body'])
                           if n['op'] == 'call')
    boundaries = []

    def cleanup_fact(node, kind):
        invocation = node.get('invocation')
        if invocation is None:
            return None
        target = invocation['target']
        evidence = escaping(target)
        if not evidence:
            return None
        return {'kind': kind, 'cleanup_node': node['id'], 'source': node['source'],
                'target_id': target, 'effects': evidence}

    def declarations(node):
        if isinstance(node, list):
            for child in node:
                yield from declarations(child)
        elif isinstance(node, dict):
            if node.get('op') == 'construct':
                yield node['cleanup']
            elif node.get('op') == 'full-expression':
                # This boundary ends temporaries, not the lexical declaration.
                # A nested scope still owns and ends its own declarations.
                yield from declarations(node['body'])

    def inspect(node, active, identity):
        if isinstance(node, list):
            # Declarations persist only in this lexical sequence.
            active = list(active)
            def sequence(items):
                for child in items:
                    if isinstance(child, list):
                        yield from sequence(child)
                    else:
                        yield child
            for child in sequence(node):
                inspect(child, active, identity)
                active.extend(declarations(child))
            return
        if not isinstance(node, dict) or 'op' not in node:
            return
        if node['op'] == 'scope':
            inspect(node['statements'], active, identity)
            return
        if node['op'] in {'record-return', 'nrvo-return'}:
            cleanups = [cleanup_fact(n, 'automatic-object') for n in reversed(active)]
            for parameter in functions[identity].get('parameters', []):
                target = parameter['type'].get('destructor') if parameter['type']['kind'] == 'record' else None
                evidence = escaping(target) if target else []
                if evidence:
                    cleanups.append({'kind': 'by-value-parameter', 'parameter_id': parameter['id'],
                        'source': parameter['source'], 'target_id': target, 'effects': evidence,
                        'timing': 'callee destruction alternative; full-expression alternative remains distinct'})
            # Return-expression temporaries survive until the completed result
            # has been initialized. Earlier full expressions are not included.
            for item in walk_nodes(node.get('initializer', node.get('copy'))):
                if item['op'] in {'materialize-record', 'record-argument'}:
                    cleanups.append(cleanup_fact(item['cleanup'], 'return-expression-object'))
            cleanups = [c for c in cleanups if c is not None]
            if cleanups:
                boundaries.append({'function_id': identity, 'return_node': node['id'],
                    'return_source': node['source'], 'result_cleanup': copy.deepcopy(node['cleanup']),
                    'potentially_throwing_cleanup': cleanups,
                    'condition': 'result construction completes and return cleanup throws',
                    'reachability': 'conservative source effects; not a path-feasibility proof'})
            return
        for key, value in node.items():
            if key not in {'type', 'source', 'cleanup'}:
                if isinstance(value, (dict, list)):
                    inspect(value, active, identity)

    for identity in sorted(reachable):
        function = functions.get(identity)
        if function and function.get('body'):
            inspect(function['body'], [], identity)
    data = {'schema_version': 1, 'kind': 'original-cpp-compiler-correspondence',
        'profile_id': profile_id, 'target_id': function_id,
        'source_revision': report.get('source_revision'),
        'ir_fingerprint': functions[function_id].get('ir_fingerprint'),
        'status': 'unproved', 'native_binary_acceptance': False,
        'boundary': 'completed-result-throwing-return-cleanup' if boundaries else 'not-identified',
        'occurrences': boundaries,
        'meaning': 'Normative source and generated Rattle proofs do not prove original C++ code generation.',
        'no_boundary_meaning': 'No promotion: this inspection is not a compiler preservation theorem.',
        'standard': 'https://timsong-cpp.github.io/cppwp/std23/except.ctor#2',
        'compiler_issue': 'https://github.com/llvm/llvm-project/issues/12658',
        'historical_observation': 'Pinned fixture observation is separate evidence; a feature match alone is not an observed binary failure.'}
    return {**data, 'fingerprint': digest(data)}
