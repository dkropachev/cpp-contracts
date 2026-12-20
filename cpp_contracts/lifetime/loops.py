"""Exact source-loop admission and finite expansion, without proof verdicts."""
from .algebra import Unsupported, code, expr, lit, seq, serialize


def nodes(value):
    if isinstance(value, dict):
        if 'op' in value:
            yield value
        for child in value.values():
            yield from nodes(child)
    elif isinstance(value, list):
        for child in value:
            yield from nodes(child)


def admitted(root, bounds, predicates):
    """Restrict the first induction rule to a single lexical root loop.

    Pending cleanup wrappers are permitted. Branches, handlers and callee loops
    need separate entry-state correspondence rules.
    """
    loops = [node for node in nodes(root['body']) if node['op'] == 'while']
    if not loops:
        if predicates:
            raise Unsupported('loop invariant has no matching source while')
        return {}
    if len(loops) != 1:
        raise Unsupported('loop induction currently needs one lexical root while')
    loop = loops[0]
    def lexical(value):
        if value is loop:
            return True
        if isinstance(value, dict) and value.get('op') == 'scope':
            return any(lexical(child) for child in value['statements'])
        return False
    if not lexical(root['body']):
        raise Unsupported('conditional/callee loop entry needs another induction rule')
    stationary = {'scope', 'evaluate', 'if', 'nop', 'literal', 'variable', 'record-reference',
                  'field', 'deref', 'discard', 'load', 'address', 'convert', 'binary', 'unary',
                  'assign', 'conditional'}
    if any(node['op'] not in stationary for part in ('condition','body') for node in nodes(loop[part])):
        raise Unsupported('loop body needs a stationary scalar storage and call rule')
    bound = bounds.get(loop['id'])
    if type(bound) is not int or not 0 <= bound <= 8:
        raise Unsupported('source loop needs an explicit canonical-ID bound from zero through eight')
    policies = []
    for predicate in predicates:
        location = predicate.get('loop_source', {})
        begin = loop['source']['begin']
        if any(location.get(key) != begin.get(key) for key in ('file', 'line', 'column')):
            raise Unsupported('typed loop invariant does not join the original while location')
        policies.append(predicate)
    if not policies:
        raise Unsupported('source loop needs a typed source-linked invariant')
    return {loop['id']: {'node': loop, 'bound': bound, 'predicates': policies}}


def condition(node, current, entry):
    op = node['op']
    if op == 'literal' and isinstance(node['value'], (int, bool)) and node['value'] >= 0:
        return lit(int(node['value']))
    if op == 'symbol' and node['name'] in current:
        return current[node['name']]
    if op == 'old':
        return condition(node['value'], entry, entry)
    if op == 'to-math':
        return condition(node['value'], current, entry)
    if op == 'unary!':
        return expr('negate', condition(node['value'], current, entry))
    if 'left' in node and 'right' in node:
        left, right = (condition(node[key], current, entry) for key in ('left', 'right'))
        if op in {'>', '>='}:
            left, right = right, left
        names = {'==': 'equal', '!=': 'equal', '<': 'less', '>': 'less',
                 '<=': 'less_equal', '>=': 'less_equal', '&&': 'both', '||': 'either'}
        if op in names:
            value = expr(names[op], left, right)
            return expr('negate', value) if op == '!=' else value
    raise Unsupported('loop invariant needs a checked scalar predicate rule: ' + op)


def prefix(program, loop):
    """Retain completed prefix effects, excluding pending enclosing cleanup."""
    if program == loop:
        return code('skip')
    def contains(value):
        return value == loop or (isinstance(value, tuple) and any(contains(child) for child in value[1:]))
    op = program[0]
    if op == 'sequence':
        if contains(program[1]):
            return prefix(program[1], loop)
        if contains(program[2]):
            return seq(program[1], prefix(program[2], loop))
    if op in {'cleanup', 'nonthrowing'} and contains(program[1]):
        return prefix(program[1], loop)
    raise Unsupported('loop entry prefix needs a linear lexical context')


def declarations(model, ranges, hypotheses, precondition, proof_clauses):
    """Bind generic adequacy to the actual loop and its actual root prefix."""
    if not model.loops:
        return '', '', ()
    params = ['p' + str(i) for i in range(len(model.inputs))]
    binders = ' '.join('(' + p + ' : ℕ)' for p in params)
    environment = '0'
    for index, param in reversed(list(enumerate(params))):
        environment = f'cond (eqb index {index}) {param} ({environment})'
    inputs = '(λ index. ' + environment + ')'
    spec, obligations, names = '', '', []
    for index, loop in enumerate(model.loops):
        stem = 'loop_' + str(index)
        spec += '\nabbrev pub ' + stem + '_entry : ' + 'ℕ → '*len(params) + '(ℕ → ℕ)\n'
        spec += stem + '_entry ' + ' '.join(params) + ' = run ' + serialize(loop['prefix']) + ' ' + inputs + ' (λ _. 0)\n'
        entry = '(' + stem + '_entry ' + ' '.join(params) + ')'
        spec += 'abbrev pub ' + stem + '_result : ' + 'ℕ → '*len(params) + '(ℕ → ℕ)\n'
        spec += stem + '_result ' + ' '.join(params) + ' = run ' + serialize(loop['program']) + ' ' + inputs + ' ' + entry + '\n'
        reach = f'eqb ({entry} 0) 0 ≡ true'
        safe = f'not (eqb (({stem}_result ' + ' '.join(params) + ') 0) 7) ≡ true'
        name = stem + '_no_cutoff'
        obligations += name + ' : ' + binders + ' → ' + ' → '.join(ranges + [f'({precondition}) ≡ true', reach, safe]) + '\n'
        obligations += proof_clauses(name, model.inputs, hypotheses + ['reach']) + '\n'
        names.append('obligations.' + name)
        trace = 'Trace (loop_step ' + serialize(loop['pre']) + ' ' + serialize(loop['condition']) + ' ' + serialize(loop['body']) + ' ' + inputs + ')'
        trace += ' (test_condition ' + serialize(loop['pre']) + ' ' + serialize(loop['condition']) + ' ' + inputs + ' ' + entry + ')'
        trace += ' (' + stem + '_result ' + ' '.join(params) + ')'
        name = stem + '_trace'
        obligations += name + ' : ' + binders + ' → ' + ' → '.join(ranges + [f'({precondition}) ≡ true', reach, trace]) + '\n'
        arguments = ' '.join(params + hypotheses + ['reach'])
        obligations += name + ' ' + arguments + ' = unroll_adequate ' + str(loop['bound']) + ' ' + serialize(loop['pre']) + ' ' + serialize(loop['condition']) + ' ' + serialize(loop['body']) + ' ' + inputs + ' ' + entry + ' (' + stem + '_no_cutoff ' + arguments + ')\n'
        names.append('obligations.' + name)
    return spec, obligations, tuple(names)
