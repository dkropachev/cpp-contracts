"""Explicit ordinary-complete candidate and three-way unresolved entry analysis.

Declared source metadata never establishes a runtime caller. This module emits
no proof verdict and supplies no Boolean validity oracle to the source body.
"""
import copy
from pathlib import Path
import json

from cpp_contracts.ir.schema import IRError
from .boundary import extract, RUNTIME_REQUIREMENTS

SIDECAR = 'specification/inputs/entry-obligations.json'
REQUIRED_ROOTS = ('obligations.entry_representation', 'obligations.entry_case_coverage',
                  'obligations.entry_type_invariant', 'obligations.source_contract',
                  'obligations.safety', 'obligations.ownership_cleanup', 'obligations.external_footprint',
                  'obligations.borrowed_frame', 'cpp_contracts_checked.source_form',
                  'cpp_contracts_checked.source_frame_tail')


def analyze(function, layout, inputs):
    boundary = extract(function)
    constraints = []
    for index, item in enumerate(inputs):
        kind = item['kind']
        if kind == 'entry-state': constraints.append({'input': index, 'relation': 'equal', 'value': 2})
        elif kind in {'entry-lifetime', 'entry-storage'}:
            constraints.append({'input': index, 'relation': 'equal', 'value': 1})
        elif kind == 'entry-initialized' and any(o['kind'] == 'record' and o['path'] == item['path'] for o in layout['objects']):
            constraints.append({'input': index, 'relation': 'equal', 'value': 1})
    unresolved = []
    for parameter in function["parameters"]:
        record = parameter["type"].get("referent", {})
        view = record.get("borrowed_getter", record.get("borrowed_update"))
        if view:
            unresolved.append(dict(kind="complete-object-field-projection", parameter_id=parameter["id"],
                                   fingerprint=view["fingerprint"], status="unresolved"))
            if "conversion" in view:
                unresolved.append(dict(kind="nonvirtual-subobject-path", parameter_id=parameter["id"],
                                       conversion=copy.deepcopy(view["conversion"]), status="unresolved"))
    if boundary is None:
        unresolved.append({'kind': 'source-boundary', 'source': function['owner'], 'status': 'unresolved'})
    for parameter in layout and [layout['parameter_id']] or []:
        unresolved.extend({'kind': kind, 'parameter_id': parameter, 'status': 'unresolved'} for kind in RUNTIME_REQUIREMENTS)
    if boundary:
        for fact in boundary['declared_facts']:
            for key in (('const','volatile','mutable') if fact['path'] else ('const','volatile')):
                if fact[key] is None:
                    unresolved.append({'kind': 'declared-' + key, 'parameter_id': fact['parameter_id'],
                        'path': fact['path'], 'status': 'unresolved'})
    unresolved.extend({'kind': 'entry-phase-' + kind, 'status': 'unresolved'} for kind in ('constructing','destroying'))
    calls = []
    from cpp_contracts.ir.schema import walk_nodes
    for node in walk_nodes(function['body']):
        if node['op'] == 'call':
            calls.append({'root': 'obligations.caller_entry_' + str(len(calls)), 'target':node['target'],
                'node':node['id'], 'source':node['source'], 'status':'unresolved'})
    return {'version': 1, 'function_id':function['id'], 'source':function['owner'],
        'source_boundary_fingerprint': boundary['fingerprint'] if boundary else None,
        'raw_inputs':copy.deepcopy(inputs), 'raw_domain':'unchanged; all state/value/flag/selector/frame inputs',
        'ordinary_complete': {'kind':'numeric candidate only; not a language validity proof',
            'constraints':constraints, 'scalar_initialization':'both zero and one admitted',
            'runtime_world_status':'unresolved'},
        'language_entry_status':'unresolved', 'language_case_coverage':'unresolved',
        'diagnostic_decisions':['established','incompatible','unresolved'],
        'established_caller_route':'unimplemented; actual source-bound proof discharge required',
        'unresolved_obligations':unresolved, 'caller_obligations':calls,
        'required_roots': [{'root':root,'status':'unproved'} for root in REQUIRED_ROOTS] + calls,
        'source_acceptance':False, 'full_suite_acceptance':False,
        'user_requires':'unchanged; separate from language entry',
        'raw_correspondence':'unconditional; no entry relation inserted into source or emitted execution'}


def diagnose(report, values):
    """Classify a COMPLETE explicit raw assignment without certifying C++ validity."""
    inputs = report['raw_inputs']
    if type(values) not in {list, tuple} or len(values) != len(inputs):
        raise IRError('typed borrowed diagnostic requires every explicit original input')
    from .entry import machine_input
    for index, (item, value) in enumerate(zip(inputs, values)):
        if type(value) is not int or value < 0 or (machine_input(item) and value >= 2**item['type']['bits']):
            raise IRError('borrowed diagnostic input outside original typed domain: ' + str(index))
    root_state = next(values[i] for i,item in enumerate(inputs) if item['kind']=='entry-state' and not item['path'])
    if root_state in {0,4}:
        return {'decision':'incompatible', 'scope':'ordinary nonconstructor/nondestructor method entry',
            'reason':'absent or ended receiver in the declared lifetime model', 'checked_witness':False,
            'source_bug':False, 'source_acceptance':False}
    if root_state not in {1,2,3}:
        return {'decision':'incompatible', 'scope':'declared lifetime state enumeration',
            'reason':'record tag is outside modeled callable phases', 'checked_witness':False,
            'source_bug':False, 'source_acceptance':False}
    numeric = all(values[c['input']] == c['value'] for c in report['ordinary_complete']['constraints'])
    return {'decision':'unresolved', 'ordinary_complete_numeric_candidate':numeric,
        'reason':'runtime CV/provenance/alias/phase/caller evidence has not been established',
        'unresolved_obligations':copy.deepcopy(report['unresolved_obligations']),
        'checked_witness':False, 'source_bug':False, 'source_acceptance':False}


def source_relation(report, input_name=lambda index:'p'+str(index)):
    return ' && '.join('eqb '+input_name(c['input'])+' '+str(c['value'])
                       for c in report['ordinary_complete']['constraints']) or 'true'


def target_relation(report, input_name=lambda index:'p'+str(index)):
    # This spells the independently emitted source metadata relation, never V Code.
    parts=[]
    for c in report['ordinary_complete']['constraints']:
        item=report['raw_inputs'][c['input']];name=input_name(c['input'])
        parts.append(name if item['type']['kind']=='bool' else name+' == '+str(c['value'])+'u64')
    return ' && '.join('('+part+')' for part in parts) or 'true'


def retain(report, directory, *, getter_count=0):
    value=copy.deepcopy(report)
    value['required_roots'].extend({'root':'obligations.getter_'+str(i)+'_entry','status':'unproved'}for i in range(getter_count))
    path=Path(directory)/SIDECAR;path.parent.mkdir(parents=True,exist_ok=True)
    path.write_text(json.dumps(value,sort_keys=True,indent=2)+'\n')
    return value


def contract_obligations(report, contract, *, observations=(), functions=None):
    value=copy.deepcopy(report)
    value['user_entry']={key:copy.deepcopy(contract.get(key))for key in
        ('target_id','profile_id','status','models','proof','source','annotation_source','contract_fingerprint')}
    value['user_entry']['predicates']=copy.deepcopy(contract['predicates'])
    getters=[]
    def visit(node,entry=False):
        if isinstance(node,list):
            for child in node:visit(child,entry)
        elif isinstance(node,dict):
            if node.get('op')=='old':visit(node['value'],True);return
            if node.get('op')=='model-call':
                key=(node['dependency'],entry)
                if key not in [(g['target'],g['entry_snapshot'])for g in getters]:
                    target=(functions or {}).get(node['dependency'])
                    getters.append({'target':node['dependency'],'entry_snapshot':entry,
                        'source':node.get('source'), 'callee_source':target['owner']if target else None})
            for child in node.values():visit(child,entry)
    visit(contract['predicates'].get('requires',[]),True)
    visit(contract['predicates'].get('ensures',[]))
    for observation in observations:
        key=(observation['target'],observation['entry'])
        if key not in [(g['target'],g['entry_snapshot'])for g in getters]:
            getters.append({'target':observation['target'],'source':observation['expression_source'],
                'entry_snapshot':observation['entry']})
    for i,getter in enumerate(getters):
        item={'root':'obligations.getter_'+str(i)+'_entry',**getter,'status':'unresolved'}
        value['caller_obligations'].append(item);value['required_roots'].append(item)
    if contract.get('models') or contract['predicates'].get('ghost'):
        value['unresolved_obligations'].append({'kind':'user-owner/model-interpretation','status':'unresolved'})
    return value


def require_source_entry(model, contract, directory):
    """Mandatory production gate: a numeric candidate is not caller evidence.

    No branch accepting externally supplied Boolean flags/evidence strings is
    provided. Source-bound phase/CV/provenance discharge is a future increment.
    """
    if model.entry_analysis is None:return
    report=contract_obligations(model.entry_analysis,contract,functions=model.functions)
    report['entry_type_contracts']=[copy.deepcopy(model.type_contracts[key])for key in sorted(model.type_contracts)]
    retain(report,directory)
    from .algebra import Unsupported
    raise Unsupported('borrowed source entry remains unresolved; exact obligations retained at '+SIDECAR)
