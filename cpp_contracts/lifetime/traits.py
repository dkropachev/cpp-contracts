"""Compiler-bound record facts; no name or template-pattern specialization."""

import ctypes as C

from cpp_contracts.inventory import canonical_identity, function_cursors, selected_definition_cursors
from cpp_contracts.inventory.clang import Cursor, Type
from cpp_contracts.contracts import canonical_record_identity, SourceError
from cpp_contracts.ir import capture_native_ast


FieldVisitor = C.CFUNCTYPE(C.c_uint, Cursor, C.c_void_p)


def fields(clang, type_):
    """Visit actual instantiated field cursors while their original TU is live."""
    clang._bind('Type_visitFields', C.c_uint, Type, FieldVisitor, C.c_void_p)
    result = []

    @FieldVisitor
    def visit(cursor, _):
        result.append(cursor)
        return 1

    clang.Type_visitFields(clang.getCanonicalType(type_), visit, None)
    return result


def record_fact(lowerer, type_, cursor):
    """Join an actual CAPI record to one complete native record declaration.

    A selected instantiated method joins through the shared canonical declaration
    map. A primary non-template declaration may instead use its exact source
    extent. Process-local JSON IDs never escape this observation. Compiler and
    buffer currentness are enforced by shared capture and the enclosing IR report.
    """
    c, source = lowerer.clang, lowerer.source
    declaration = c.getTypeDeclaration(c.getCanonicalType(type_))
    identity = canonical_record_identity(c, type_, source)
    capture = capture_native_ast(c, lowerer.tu, source, lowerer.source_context)
    joins = {item['json_id']:item['target_id'] for item in capture['declaration_joins']
             if item['status']=='joined'}
    declarations = {item["id"]:item for item in capture["declarations"]}
    methods = {}
    candidates = [item for item,_ in function_cursors(c,lowerer.tu,source)]
    candidates += [item for item,_ in selected_definition_cursors(c,lowerer.tu,source,
        tuple(lowerer.source_context.get('selected_definitions',[])))]
    for method in candidates:
        parent = c.getCursorSemanticParent(method)
        if c.kind(parent) not in {'StructDecl','ClassDecl'}:
            continue
        try:
            owner = canonical_record_identity(c,c.getCursorType(parent),source)
        except SourceError:
            continue
        if owner['id']==identity['id']:
            target=canonical_identity(c,method,source)[0]
            observed=declarations.get(target)
            if observed and observed.get('mangling'):
                methods[target] = (source.extent(c,method),observed['mangling'])
    locations = {(item['json_id'],item['kind']):item for item in capture['source_locations']}
    extent = source.extent(c,declaration)
    matched, primary_matches = {}, {}
    record_kinds = {'CXXRecordDecl','ClassTemplateSpecializationDecl'}

    def exact_extent(node):
        location=locations.get((node.get('id'),node.get('kind')),{}).get('range',{})
        begin,end=location.get('begin')or{},location.get('end')or{}
        b,e=begin.get('expansion'),end.get('expansion')
        last=node.get('range',{}).get('end',{});last=last.get('expansionLoc',last)
        return (b and e and begin.get('spelling')==b and end.get('spelling')==e
            and b['file']==extent['begin']['file'] and e['file']==extent['end']['file']
            and b['offset']==extent['begin']['offset']
            and e['offset']+last.get('tokLen',0)==extent['end']['offset'])

    primary = c.kind(c.getSpecializedCursorTemplate(declaration)) not in {'ClassTemplate','ClassTemplatePartialSpecialization'}

    def walk(node, owner=None):
        if not isinstance(node,dict):return
        if node.get('kind') in record_kinds and node.get('completeDefinition'):
            owner=node
            if primary and node['kind']=='CXXRecordDecl' and exact_extent(node):
                primary_matches[node['id']]=(node,{'kind':'primary-definition'})
        target=joins.get(node.get('id'))
        if target in methods and owner is not None and node.get('mangledName')==methods[target][1]:
            matched[owner['id']]=(owner,{'kind':'canonical-method-parent','target_id':target,
                                        'source':methods[target][0]})
        for child in node.get('inner',[]):walk(child,owner)

    walk(capture['ast'])
    if not matched:matched=primary_matches
    if len(matched)!=1:
        lowerer.fail(cursor,'record traits need a unique actual native canonical declaration join')
    node,binding=next(iter(matched.values()))
    data=node.get('definitionData',{})
    if node.get('tagUsed')=='union' or node.get('bases') or data.get('isPolymorphic'):
        lowerer.fail(cursor,'native bases/unions/virtual record traits require separate rules')
    actual_fields=fields(c,type_)
    native_fields=[child for child in node.get('inner',[])if child.get('kind')=='FieldDecl']
    if len(actual_fields)!=len(native_fields):
        lowerer.fail(cursor,'native and CAPI instantiated field layouts differ')
    for field,native in zip(actual_fields,native_fields):
        spelling=c.string(c.getTypeSpelling(c.getCanonicalType(c.getCursorType(field))))
        native_types={native.get('type',{}).get('qualType'),native.get('type',{}).get('desugaredQualType')}
        if (spelling not in native_types or c.string(c.getCursorSpelling(field))!=native.get('name')
                or native.get('isBitfield') or native.get('isMutable')):
            lowerer.fail(field,'native record field needs an exact concrete CAPI type/identity rule')
    return {'record_id':identity['id'],'record_usr':identity['usr'],'source':extent,'binding':binding,
            'aggregate':data.get('isAggregate') is True,
            'trivial_destructor':data.get('dtor',{}).get('trivial') is True,
            'trivial_copy':data.get('copyCtor',{}).get('trivial') is True,
            'trivial_move':data.get('moveCtor',{}).get('trivial') is True}
