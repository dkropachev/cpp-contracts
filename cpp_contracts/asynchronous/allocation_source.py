"""Selected default coroutine allocation roles, before frame-state compilation."""
from cpp_contracts.inventory import canonical_identity
from cpp_contracts.inventory.extract import digest
from cpp_contracts.ir import IRError
from .capture import coroutine_body
from .frame_source import _nodes, _one, _ROLES
from .intrinsics import CompilerBuiltins


def lower_frame_allocation(lowerer,cursor,native,factory):
    """Bind the actual implicit global allocation/deallocation and their operands.

    The selected AST role chooses the declaration. Name checks only classify the
    language operator after that selection; a source definition is never replaced
    with a standard allocator summary. Size remains a compiler operation, not a
    guessed concrete byte count. This evidence does not execute the allocation.
    """
    if (digest({k:v for k,v in native.items()if k!='fingerprint'})!=native.get('fingerprint')
            or digest({k:v for k,v in factory.items()if k!='fingerprint'})!=factory.get('fingerprint')
            or factory.get('native_capture')!=native.get('fingerprint')
            or factory.get('source_context')!=lowerer.source_context):
        raise IRError('frame allocation needs its exact source factory observation')
    if lowerer.allocation_replacements:
        raise IRError('replacement allocation/deallocation requires its actual source semantics')
    c,source=lowerer.clang,lowerer.source
    identifier=canonical_identity(c,cursor,source)[0]
    if identifier!=factory['function']:raise IRError('frame allocation belongs to another source coroutine')
    joins={row['json_id']:row['target_id']for row in native['declaration_joins']if row['status']=='joined'}
    function=_one([node for node in _nodes(native['ast'])if node.get('kind')=='FunctionDecl'
        and joins.get(node.get('id'))==identifier
        and any(child.get('kind')=='CoroutineBodyStmt'for child in node.get('inner',[]))],
        'frame allocation needs one native coroutine')
    body=_one([node for node in function['inner']if node.get('kind')=='CoroutineBodyStmt'],'ambiguous coroutine')
    roles=dict(zip(_ROLES,body['inner']))
    if roles['allocation_failure_return']:
        raise IRError('custom allocation-failure return requires its actual source path')
    globals_={node.get('id'):node for node in native['ast'].get('inner',[])if node.get('kind')=='FunctionDecl'}
    locations={(row['json_id'],row['kind']):row for row in native['source_locations']}
    live=coroutine_body(c,cursor)
    if live is None:raise IRError('frame allocation requires the original live coroutine')
    pending=[live];live_calls={}
    while pending:
        node=pending.pop();pending.extend(c.children(node))
        if c.kind(node)=='CallExpr':live_calls[lowerer.cursor_key(node)]=node

    def target(node):
        if node.get('kind')!='CallExpr':raise IRError('frame storage role must retain an actual call expression')
        callee=_one(node.get('inner',[])[:1],'frame storage call lacks a callee')
        while callee.get('kind')in{'ImplicitCastExpr','ParenExpr'}:
            callee=_one(callee.get('inner',[]),'frame storage callee wrapper is ambiguous')
        if callee.get('kind')!='DeclRefExpr':raise IRError('frame storage call must retain its selected function declaration')
        declaration=globals_.get(callee.get('referencedDecl',{}).get('id'))
        if declaration is None:raise IRError('frame storage declaration is not an actual global native function')
        return declaration

    def same_occurrence(node,actual):
        location=locations[node['id'],node['kind']]['range'];begin,end=location['begin'],location['end']
        if not begin or not end or begin['spelling']!=begin['expansion']or end['spelling']!=end['expansion']:return False
        b,e=begin['expansion'],end['expansion'];raw=node['range']['end'];raw=raw.get('expansionLoc',raw)
        extent=source.extent(c,actual)
        return (extent['begin']['file']==b['file']and extent['begin']['offset']==b['offset']
            and extent['end']['file']==e['file']and extent['end']['offset']==e['offset']+raw['tokLen'])

    def selected(node,operator):
        declaration=target(node)
        if (declaration.get('isImplicit')is not True or declaration.get('name')!=operator
                or not declaration.get('mangledName')
                or any(child.get('kind')=='CompoundStmt'for child in declaration.get('inner',[]))):
            raise IRError('frame storage needs its actual implicit default global operator declaration')
        matched=[]
        for actual in live_calls.values():
            callee=c.getCursorReferenced(actual)
            if (c.kind(callee)=='FunctionDecl'and c.kind(c.getCursorSemanticParent(callee))=='TranslationUnit'
                    and c.string(c.Cursor_getMangling(callee))==declaration['mangledName']
                    and c.string(c.getTypeSpelling(c.getCursorType(callee)))==declaration['type']['qualType']
                    and same_occurrence(node,actual)):
                if c.isCursorDefinition(callee):raise IRError('source-defined allocator cannot become a default operation')
                matched.append(actual)
        actual=_one(matched,'frame storage role lacks a unique actual live selected declaration')
        callee=c.getCursorReferenced(actual)
        result=c.getCanonicalType(c.getCursorResultType(callee))
        formals=[c.Cursor_getArgument(callee,index)for index in range(c.Cursor_getNumArguments(callee))]
        types=[c.getCanonicalType(c.getCursorType(formal))for formal in formals]
        void_pointer=lambda value:value.kind==101 and c.getCanonicalType(c.getPointeeType(value)).kind==2
        size=lambda value:value.kind in{9,10,11,12}and c.Type_getSizeOf(value)==8
        if operator=='operator new':
            valid=void_pointer(result)and len(types)==1 and size(types[0])
        else:
            valid=(result.kind==2 and len(types)in{1,2}and void_pointer(types[0])
                and(len(types)==1 or size(types[1])))
        if not valid or c.Cursor_getNumArguments(actual)!=len(types):
            raise IRError('default frame storage signature differs from its actual target ABI')
        usr=c.string(c.getCursorUSR(callee))
        if not usr:raise IRError('selected frame storage declaration lacks its original USR')
        return actual,{'target':canonical_identity(c,callee,source)[0],'usr':usr,
            'native_declaration':declaration['id'],'mangling':declaration['mangledName'],
            'signature':declaration['type']['qualType'],'source':source.extent(c,actual)}

    allocation,allocate=selected(roles['allocation'],'operator new')
    deallocation,deallocate=selected(roles['deallocation'],'operator delete')
    allocated=roles['allocation']['inner'][1:];released=roles['deallocation']['inner'][1:]
    if len(allocated)!=1 or len(released)not in{1,2}:
        raise IRError('default frame storage operands differ from compiler roles')
    compiler=CompilerBuiltins(c,lowerer.tu,source,native,evidence=getattr(lowerer,'frame_evidence',None))
    size_fact=compiler.classify(c.Cursor_getArgument(allocation,0),owner=cursor)
    free_call=c.Cursor_getArgument(deallocation,0);free_fact=compiler.classify(free_call,owner=cursor)
    frame_fact=compiler.classify(c.Cursor_getArgument(free_call,0),owner=cursor) if free_fact is not None else None
    if (size_fact is None or size_fact['operation']!='allocation-size'
            or free_fact is None or free_fact['operation']!='allocation-address'
            or frame_fact is None or frame_fact['operation']!='current-frame'):
        raise IRError('frame storage operands lack their actual compiler builtin bindings')
    if len(released)==2:
        repeated=compiler.classify(c.Cursor_getArgument(deallocation,1),owner=cursor)
        if (repeated!=size_fact or released[1].get('id')!=allocated[0].get('id')):
            raise IRError('sized frame release does not reuse its actual allocation size occurrence')
    value={'kind':'source-default-coroutine-storage','schema_version':1,'function':identifier,
        'factory':factory['fingerprint'],'native_capture':native['fingerprint'],
        'source_context':lowerer.source_context,'allocation':allocate,'deallocation':deallocate,
        'size':size_fact,'free':free_fact,'frame':frame_fact,'allocation_replacements':False,
        'failure':'std::bad_alloc; no custom allocation-failure result',
        'byte_size':'not inferred','proof_status':'unproved'}
    return {**value,'fingerprint':digest(value)}
