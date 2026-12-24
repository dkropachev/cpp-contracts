"""Validated source-derived borrowed entry layouts and observation boundaries.

This module selects no class-specific semantics and emits no proof verdicts.
The source and imperative traversals import the descriptor independently.
"""
import copy

from .algebra import Unsupported

MACHINE_INPUT_KINDS = frozenset({'source-parameter', 'entry-value', 'entry-state', 'entry-lifetime', 'entry-initialized', 'entry-storage', 'frame-value'})


def machine_input(item):
    return item['kind'] in MACHINE_INPUT_KINDS


def describe(parameters):
    """Describe one borrowed root without inferring its state; overlaps need a rule.

    Reference syntax supplies no imported lifetime/storage invariant. All
    represented root/subobject states, values and metadata remain inputs.
    Pointer provenance, bases and unions are deliberately not invented here.
    """
    references = [p for p in parameters if p['type']['kind'] == 'reference']
    if len(references) > 1:
        raise Unsupported('multiple borrowed roots need an explicit overlap/alias entry relation')
    if not references:
        return None
    parameter = references[0]
    from .schema import validate_type
    validate_type(parameter['type'])
    root = parameter['type']['referent']
    fields, objects = [], []

    def visit(record, path):
        objects.append({'path':path,'kind':'record','type':copy.deepcopy(record)})
        for field in record['fields']:
            step = {'record_type_id': record['id'], 'record_usr': record['usr'],
                    'field_usr': field['usr'], 'name': field['name'], 'source': field['source']}
            selected = [*path, step]
            if field['type']['kind'] == 'record':
                visit(field['type'], selected)
            elif field['type']['kind'] == 'bool' or (field['type']['kind'] == 'integer'
                    and not field['type']['signed'] and field['type']['bits'] in {32, 64}):
                fields.append({'path': selected, 'type': copy.deepcopy(field['type'])})
                objects.append({'path':selected,'kind':'scalar','type':copy.deepcopy(field['type'])})
            else:
                raise Unsupported('borrowed field needs a supported scalar/provenance entry rule')
    visit(root, [])
    view = root.get("borrowed_getter", root.get("borrowed_update", {}))
    if "conversion" in view:
        from .conversion_path import objects as projected_objects
        objects.extend(projected_objects(view))
        fields.append(dict(path=objects[-1]["path"], type=objects[-1]["type"]))
    return {'schema_version': 1, 'parameter_id': parameter['id'], 'parameter_source': parameter['source'],
            'record_id': root['id'], 'record_usr': root['usr'], 'fields': fields, 'objects':objects,
            'lifetime': 'explicit root/subobject state, lifetime, initialization and storage inputs',
            'cleanup': 'caller-owned; no automatic destruction',
            'scalar_initialization': 'independent original-value and metadata inputs; no implied initialization'}


def field_binding(record, path):
    if record.projected and path and 'kind' in path[0]:
        if len(path) > len(record.projected) or record.projected[len(path) - 1].field_path != tuple(path):
            raise Unsupported("different borrowed conversion path")
        return record.projected[len(path) - 1]
    for step in path:
        if record.fields is None or record.type.get('kind')!='record':
            raise Unsupported('borrowed field path crosses a scalar object')
        if record.type['id'] != step['record_type_id'] or record.type['usr'] != step['record_usr']:
            raise Unsupported('borrowed path has a different canonical parent record')
        descriptor = next((f for f in record.type['fields'] if f['usr'] == step['field_usr']), None)
        if descriptor is None or descriptor['name'] != step['name'] or descriptor['source'] != step['source']:
            raise Unsupported('borrowed field path is not its actual source declaration')
        record = record.fields[descriptor['name']]
    return record


def static_store_bound(program, limit):
    """Validate locality, never assert its semantic/frame theorem has checked.

    Dynamic address accesses are refused in this increment. Thus the generic
    frame obligation can quantify arbitrary untouched memory, not assume it is
    zero. Both generated semantics still require actual kernel/MIR checks.
    """
    if not isinstance(program, tuple) or not program:
        raise Unsupported('frame relation needs actual algebra Code')
    def constant(value):
        if isinstance(value, tuple) and len(value) == 2 and value[0] == 'literal' and type(value[1]) is int:
            return value[1]
        if isinstance(value, tuple) and value[0] in {'add', 'subtract', 'multiply'}:
            modulus, left, right = value[1], constant(value[2]), constant(value[3])
            if left is not None and right is not None:
                return {'add':left+right, 'subtract':left+modulus-right, 'multiply':left*right}[value[0]] % modulus
        return None
    def address(value):
        selected = constant(value)
        if selected is None or not 0 <= selected < limit:
            raise Unsupported('borrowed frame needs a statically bounded original-store access')
    def visit(value):
        if not isinstance(value, tuple):
            return
        if value and value[0] in {'cell', 'write'}:
            address(value[1])
        if value and value[0] == 'invoke' and (type(value[2]) is not int or not 0 <= value[2] < limit):
            raise Unsupported('borrowed invocation destination escapes its finite access footprint')
        for child in value[1:]:
            visit(child)
    visit(program)
    return {'access_bound': limit, 'framed_store': 'arbitrary outside access bound',
            'status': 'locality validated; frame theorem unproved'}


def getter_expression(function, contract, receiver_type):
    """Validate a restricted original read-only getter body, not its contract.

    This first rule admits one actual expression return. It does not turn
    pending callees, const, a pure marker or the function's name into an axiom.
    """
    if (function['closure_status'] != 'extracted' or contract is None or not contract.get('pure')
            or contract['target_id'] != function['id']
            or any(contract[k] != function[k] for k in ('source_fingerprint', 'dependency_fingerprint'))):
        raise Unsupported('getter needs its complete original source closure and exact pure declaration')
    parameters = function['parameters']
    if len(parameters) != 1 or parameters[0]['type']['kind'] != 'reference':
        raise Unsupported('getter needs its exact sole source receiver alias')
    selected = parameters[0]['type']['referent']
    if selected != receiver_type:
        from .projected_update import contains_getter
        if not contains_getter(receiver_type, selected):
            raise Unsupported('getter needs its exact sole source receiver alias')
    body = function['body']
    while body['op'] in {'scope', 'full-expression', 'borrowed-entry-boundary'}:
        if body['op'] == 'scope':
            if len(body['statements']) != 1:
                raise Unsupported('getter requires one original expression return; effects need another rule')
            body = body['statements'][0]
        else:
            body = body['body']
    if body['op'] != 'return' or body['value'] is None:
        raise Unsupported('getter lacks its original value return')
    result = body['value']
    def receiver(node):
        if node['op'] == 'record-reference':
            if node['variable'] != parameters[0]['id'] or node['type'] != selected:
                raise Unsupported('getter receiver differs from its canonical alias')
        elif node['op'] == 'subobject-reference':
            receiver(node['receiver'])
        else:
            raise Unsupported('getter needs an original static receiver/subobject access')
    def read(node):
        op = node['op']
        if op == 'literal':
            return
        if op == 'borrowed-conversion-read':
            from .conversion_path import validate_node
            validate_node(node, function=function)
            return
        if op == 'load' and node['place']['op'] == 'field':
            receiver(node['place']['receiver'])
            return
        if op == 'unary' and node['operator'] == '!' and not node['requires']:
            read(node['operand']); return
        if op == 'convert' and node['rule'] in {'nonzero', 'congruent-modulo-destination-width'}:
            read(node['value']); return
        if op == 'binary' and node['operator'] in {'+', '-', '*', '==', '!=', '<', '<=', '>', '>='} and not node['requires']:
            read(node['left']); read(node['right']); return
        raise Unsupported('getter expression needs a source-derived read-only rule: ' + op)
    read(result)
    return result
