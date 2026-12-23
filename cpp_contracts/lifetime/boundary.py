"""Source-bound borrowed entry descriptors; no runtime caller evidence is invented."""
import copy

from cpp_contracts.inventory.extract import digest
from cpp_contracts.ir.schema import IRError, _source

OPERATION = 'borrowed-entry-boundary'
RUNTIME_REQUIREMENTS = ('runtime-object-cv', 'typed-storage-provenance',
                        'caller-reference-alias', 'caller-lifetime-phase')


def parameters_description(parameters):
    result = []
    for parameter in parameters:
        if parameter['type']['kind'] != 'reference':
            continue
        record = parameter['type']['referent']
        fields = []
        def visit(value, path):
            for field in value['fields']:
                step = {'record_id': value['id'], 'record_usr': value['usr'],
                        'field_usr': field['usr'], 'source': field['source']}
                selected = [*path, step]
                fields.append({'path': selected, 'type': field['type']})
                if field['type']['kind'] == 'record': visit(field['type'], selected)
        visit(record, [])
        result.append({'id': parameter['id'], 'source': parameter['source'],
            'reference_category': parameter['type']['category'], 'record_id': record['id'],
            'record_usr': record['usr'], 'fields': fields})
    return copy.deepcopy(result)


def describe(function_id, parameters, source, context, declared):
    """Only the lifetime lowerer supplies actual declared facts to this builder."""
    data = {'version': 1, 'function_id': function_id, 'source': copy.deepcopy(source),
        'parameters': parameters_description(parameters), 'source_context': copy.deepcopy(context),
        'declared_facts': copy.deepcopy(declared),
        'runtime_requirements': list(RUNTIME_REQUIREMENTS),
        'supported_language_case': 'ordinary-complete-conditional',
        'phase_coverage': {'constructing': 'unresolved', 'destroying': 'unresolved'},
        'external_caller': 'unresolved'}
    return {**data, 'fingerprint': digest(data)}


def validate_descriptor(value, *, function=None):
    keys = {'version', 'function_id', 'source', 'parameters', 'source_context', 'declared_facts',
            'runtime_requirements', 'supported_language_case', 'phase_coverage', 'external_caller', 'fingerprint'}
    if (not isinstance(value, dict) or set(value) != keys or type(value['version']) is not int
            or value['version'] != 1 or not isinstance(value['function_id'], str)
            or not value['function_id'] or value['runtime_requirements'] != list(RUNTIME_REQUIREMENTS)
            or value['supported_language_case'] != 'ordinary-complete-conditional'
            or value['phase_coverage'] != {'constructing': 'unresolved', 'destroying': 'unresolved'}
            or value['external_caller'] != 'unresolved'
            or not isinstance(value['source_context'], dict)
            or value['fingerprint'] != digest({k:v for k,v in value.items() if k != 'fingerprint'})):
        raise IRError('invalid or unbound borrowed entry descriptor')
    _source(value['source'])
    if not value['parameters'] or not isinstance(value['declared_facts'], list):
        raise IRError('entry boundary requires exact reference parameters and declared facts')
    expected = []
    for parameter in value['parameters']:
        if (not isinstance(parameter, dict) or set(parameter) != {'id','source','reference_category',
                'record_id','record_usr','fields'} or parameter['reference_category'] not in {'lvalue','rvalue'}
                or any(not isinstance(parameter[k], str) or not parameter[k] for k in ('id','record_id','record_usr'))):
            raise IRError('invalid borrowed parameter boundary')
        _source(parameter['source']); expected.append((parameter['id'], []))
        for field in parameter['fields']:
            if not isinstance(field,dict) or set(field) != {'path','type'} or not field['path']:
                raise IRError('borrowed declaration lacks a canonical field path')
            for step in field['path']:
                if (not isinstance(step,dict) or set(step) != {'record_id','record_usr','field_usr','source'}
                        or any(not isinstance(step[k],str) or not step[k] for k in ('record_id','record_usr','field_usr'))):
                    raise IRError('invalid canonical entry field path')
                _source(step['source'])
            expected.append((parameter['id'], field['path']))
    if len(value['declared_facts']) != len(expected):
        raise IRError('declared CV facts must retain every original object path')
    for fact, (identifier, path) in zip(value['declared_facts'], expected):
        if (not isinstance(fact,dict) or set(fact) != {'parameter_id','path','const','volatile','mutable','origin'}
                or fact['parameter_id'] != identifier or fact['path'] != path
                or fact['origin'] not in {'implicit-object-declaration','reference-pointee-declaration','field-declaration','unavailable'}
                or any(fact[k] is not None and type(fact[k]) is not bool for k in ('const','volatile','mutable'))):
            raise IRError('declared CV/mutable fact is incomplete or names another object')
    if function is not None:
        if (value['function_id'] != function['id'] or value['parameters'] != parameters_description(function['parameters'])):
            raise IRError('entry descriptor differs from its actual canonical source parameters')
    return value


def validate_node(node, *, function=None, **_):
    validate_descriptor(node['descriptor'], function=function)
    if (function is None or node is not function['body'] or node['source'] != node['descriptor']['source']):
        raise IRError('borrowed entry descriptor must wrap its own original function body')


def extract(function):
    body = function['body']
    if body is None or body['op'] != OPERATION:
        return None
    validate_node(body, function=function)
    return body['descriptor']


def declared_field(clang, field):
    """Observe actual FieldDecl qualifiers through libclang, never type spelling."""
    import ctypes as C
    from cpp_contracts.inventory.clang import Type, Cursor
    result = {}
    for key, name, argument, signature in (
            ('const','isConstQualifiedType',clang.getCursorType(field),Type),
            ('volatile','isVolatileQualifiedType',clang.getCursorType(field),Type),
            ('mutable','CXXField_isMutable',field,Cursor)):
        try:
            if not hasattr(clang,name): clang._bind(name,C.c_uint,signature)
            value=getattr(clang,name)(argument)
        except (AttributeError,OSError):
            value=None
        if value is not None and (type(value) not in {int,bool} or value not in {0,1}):
            raise IRError('declared field CAPI qualifier is not an actual Boolean fact')
        result[key]=None if value is None else bool(value)
    return result


def declared_reference(clang, formal):
    import ctypes as C
    from cpp_contracts.inventory.clang import Type
    pointer=clang.getCanonicalType(clang.getCursorType(formal))
    if pointer.kind not in {103,104}:
        return {'const':None,'volatile':None,'mutable':None}
    pointee=clang.getPointeeType(pointer);facts={'mutable':None}
    for key,name in (('const','isConstQualifiedType'),('volatile','isVolatileQualifiedType')):
        try:
            if not hasattr(clang,name):clang._bind(name,C.c_uint,Type)
            value=getattr(clang,name)(pointee)
        except (AttributeError,OSError):value=None
        if value is not None and (type(value)not in {int,bool}or value not in {0,1}):
            raise IRError('reference qualifier observation is not Boolean')
        facts[key]=None if value is None else bool(value)
    return facts


def wrap(lowerer, cursor, lowered):
    parameters, result_type, body = lowered
    c=lowerer.clang;kind=c.kind(cursor)
    if (kind not in {'FunctionDecl','CXXMethod','CXXConversion'} or result_type['kind']=='record'
            or body['op']=='nrvo-body' or not any(p['type']['kind']=='reference'for p in parameters)):
        return lowered
    facts=[]
    field_facts=getattr(lowerer,'entry_declared_fields',{})
    for parameter in parameters_description(parameters):
        implicit=parameter['id']==getattr(lowerer,'self_variable',{}).get('id') if getattr(lowerer,'self_variable',None) else False
        # Method constness is an actual declared source fact. There is no
        # authoritative volatile-this/runtime-CV observation in this API.
        cv={'const':lowerer.entry['qualifiers']['const']if implicit else None,'volatile':None,'mutable':None}
        origin='implicit-object-declaration'if implicit else 'unavailable'
        if not implicit:
            candidates=[child for child in c.children(cursor)if c.kind(child)=='ParmDecl'
                and lowerer.source.extent(c,child)==parameter['source']]
            if len(candidates)==1:
                cv=declared_reference(c,candidates[0]);origin='reference-pointee-declaration'
        facts.append({'parameter_id':parameter['id'],'path':[],**cv,'origin':origin})
        for field in parameter['fields']:
            step=field['path'][-1]
            observed=field_facts.get((step['record_id'],step['field_usr']))
            facts.append({'parameter_id':parameter['id'],'path':field['path'],
                **(observed or {'const':None,'volatile':None,'mutable':None}),
                'origin':'field-declaration'if observed else 'unavailable'})
    descriptor=describe(lowerer.entry['id'],parameters,lowerer.source.extent(c,cursor),
                        getattr(lowerer,'source_context',{}),facts)
    return parameters,result_type,lowerer.node(cursor,OPERATION,descriptor=descriptor,body=body)
