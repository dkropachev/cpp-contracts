"""Concrete failure obligations for the shared verification strategy protocol.

The argument is evidence only after the actual kernels check this statement and
full verification checks the independent executable correspondence. No tactic
failure, reference execution or guessed status is used to choose an outcome.
"""
import json
from pathlib import Path
from .algebra import Unsupported
from .components import IMPORTS, predicate


def generate(ir, profile_id, function_id, contract, contracts, project, arguments, antt_root):
    project = Path(project)
    encoding = json.loads((project / 'specification/inputs/encoding.json').read_text())
    if encoding.get('borrowed_entry'):
        raise Unsupported('borrowed counterevidence needs an explicit typed receiver-state witness')
    source_inputs = [item for item in encoding['inputs'] if item['kind'] == 'source-parameter']
    if not isinstance(arguments, (list, tuple)) or len(arguments) != len(source_inputs):
        raise Unsupported('counterexample arguments must match the original source parameters')
    values, ranges, entry = [], [], {}
    index = 0
    for item in encoding['inputs']:
        if item['kind'] == 'source-parameter':
            value = arguments[index]
            index += 1
            if type(value) is not int or not 0 <= value < 2 ** item['type']['bits']:
                raise Unsupported('counterexample source argument is outside its machine type')
            entry[item['name']] = str(value)
            ranges.append(f'ltb {value} {2 ** item["type"]["bits"]}')
        else:
            value = 0
        values.append(value)
    application = '(source ' + ' '.join(map(str, values)) + ')'
    current = {item['name']: f'({application} {encoding["root_bindings"][item["parameter"]]})'
               for item in source_inputs}
    predicates = contract['predicates']
    def conjunction(kind, symbols, result):
        return ' && '.join(predicate(p, symbols, entry, result) for p in predicates[kind]) or 'true'
    pre = conjunction('requires', entry, '0')
    post = conjunction('ensures', current, f'({application} 1)')
    clauses = predicates['throws']
    typed = [p for p in clauses if 'exception_type' in p]
    if typed:
        if len(clauses) != 1:
            raise Unsupported('counterexample needs the supported typed exceptional dispatch')
        clause = typed[0]
        tag = encoding['exception_types'].get(json.dumps(clause['exception_type'], sort_keys=True))
        payload = predicate(clause, {**current, 'exception': f'({application} 1)'}, entry, '0')
        throws = 'false' if tag is None else f'(eqb ({application} 3) {tag} && {payload})'
    else:
        if any(p['op'] != 'literal' or type(p['value']) is not bool for p in clauses):
            raise Unsupported('counterexample needs explicit exceptional predicates')
        throws = 'true' if clauses and all(p['value'] for p in clauses) else 'false'
    status = f'({application} 0)'
    live = ' || '.join(f'not (eqb ({application} {a + 3}) 0)' for a in encoding['allocations']) or 'false'
    failure = (f'eqb {status} 4 || eqb {status} 5 || eqb {status} 6'
               f' || (eqb {status} 1 && not ({post}))'
               f' || (eqb {status} 2 && not ({throws}))'
               f' || (not (eqb {status} 3) && ({live}))')
    # An exhausted induction expansion is unproved, never a source violation.
    if encoding.get('loops'):
        failure=f'(not (eqb {status} 7) && ({failure}))'
    claim = ' && '.join(ranges + [f'({pre})', f'({failure})'])
    root = project / 'counterexample'
    root.mkdir()
    (root / 'src').mkdir()
    mounts = json.loads((project / 'antt/antt-project.json').read_text())['mounts']
    mounts['cpp_contracts_checked'] = '../specification'
    (root / 'antt-project.json').write_text(json.dumps({'name': 'counterevidence', 'mounts': mounts,
                                                       'native-extensions': ['nat']}))
    (root / 'src/Lib.antt').write_text(IMPORTS + 'from cpp_contracts_checked use source\n\n'
        + 'checked_counterexample : (' + claim + ') ≡ true\nchecked_counterexample = refl\n')
    (root / 'arguments.json').write_text(json.dumps({'source_arguments': list(arguments),
        'environmental_choices': values[len(source_inputs):], 'claim': 'typed entry precondition and actual guard/invariant/footprint/exception/postcondition failure'}, indent=2))
    return root
