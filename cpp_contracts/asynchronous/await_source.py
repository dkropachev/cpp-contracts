"""Single-storage source await operations; persistent execution remains separate."""
from cpp_contracts.inventory import canonical_identity
from cpp_contracts.inventory.extract import digest
from cpp_contracts.ir import IRError
from .capture import coroutine_body
from .frame_source import _nodes, _one, _ROLES


def _member_call(node):
    while node.get('kind') in {'ExprWithCleanups','MaterializeTemporaryExpr','CXXBindTemporaryExpr','ImplicitCastExpr'}:
        node=_one(node.get('inner',[]),'await role wrapper is ambiguous')
    if node.get('kind')!='CXXMemberCallExpr':raise IRError('await role needs an actual native member call')
    member=_one([child for child in node.get('inner',[])if child.get('kind')=='MemberExpr'],
                'await role member selection is ambiguous')
    return node,member


def _live_call(clang,node):
    while clang.kind(node) in {'UnexposedExpr','ParenExpr'}:
        node=_one(clang.children(node),'live await role wrapper is ambiguous')
    if clang.kind(node)!='CallExpr':raise IRError('await role needs an actual live source call')
    return node


def _initializer(clang,node):
    while clang.kind(node)in{'UnexposedExpr','ParenExpr','CXXFunctionalCastExpr'}:
        node=_one([child for child in clang.children(node)
                   if clang.kind(child)not in{'NamespaceRef','TypeRef','TemplateRef'}],
                  'live await initializer wrapper is ambiguous')
    if clang.kind(node)not in{'CallExpr','InitListExpr'}:
        raise IRError('await initializer needs an actual call or aggregate expression')
    return node


def lower_source_await(lowerer,cursor,native,endpoints,factory,phase):
    """Preserve ordinary init/ready/suspend/resume calls and one awaiter storage.

    Repeated materialization/OpaqueValueExpr receivers alias the same actual
    constructed object. This partial source artifact never upgrades entry status.
    """
    user=(isinstance(phase,str)and phase.startswith('body/')and phase[5:].isdigit()
          and str(int(phase[5:]))==phase[5:])
    if phase not in {'initial','final'}and not user:raise IRError('invalid source await phase')
    if (factory.get('kind')!='typed-source-factory-initialization'
            or factory.get('native_capture')!=native.get('fingerprint')
            or factory.get('endpoints')!=endpoints.get('fingerprint')
            or factory.get('source_context')!=lowerer.source_context
            or digest({k:v for k,v in factory.items()if k!='fingerprint'})!=factory.get('fingerprint')):
        raise IRError('boundary await needs its exact typed source factory observation')
    c,source=lowerer.clang,lowerer.source
    identifier=canonical_identity(c,cursor,source)[0]
    if identifier!=factory['function']:raise IRError('boundary await belongs to another source coroutine')
    joins={row['json_id']:row['target_id']for row in native['declaration_joins']if row['status']=='joined'}
    function=_one([node for node in _nodes(native['ast'])if node.get('kind')=='FunctionDecl'
        and joins.get(node.get('id'))==identifier
        and any(child.get('kind')=='CoroutineBodyStmt'for child in node.get('inner',[]))],
        'boundary await needs one native source coroutine')
    body=_one([node for node in function['inner']if node.get('kind')=='CoroutineBodyStmt'],'ambiguous coroutine body')
    roles=dict(zip(_ROLES,body['inner']))
    if user:
        occurrences={node['id']:node for node in _nodes(roles['body'])if node.get('kind')=='CoawaitExpr'}
        if int(phase[5:])>=len(occurrences):raise IRError('user await source occurrence is absent')
        await_=list(occurrences.values())[int(phase[5:])]
    else:await_=roles[phase+'_suspend']
    while await_.get('kind')=='ExprWithCleanups':await_=_one(await_.get('inner',[]),'ambiguous boundary await wrapper')
    if await_.get('kind')!='CoawaitExpr' or len(await_.get('inner',[]))!=5:
        raise IRError('boundary await differs from pinned five-role compiler layout')
    original_initializer=await_['inner'][0];initializer=original_initializer
    while initializer.get('kind')in{'CXXBindTemporaryExpr','CXXFunctionalCastExpr','ImplicitCastExpr'}:
        initializer=_one(initializer.get('inner',[]),'native await initializer is ambiguous')
    target=None
    if initializer.get('kind')=='CXXMemberCallExpr':
        initializer,member=_member_call(initializer);target=joins.get(member.get('referencedMemberDecl'))
        if target is None:raise IRError('await initializer lacks its canonical member declaration')
    elif initializer.get('kind')in{'CXXConstructExpr','CXXTemporaryObjectExpr'}:
        selected=_one([row for row in endpoints['endpoints']if row['owner_id']==identifier
            and row['json_id']==initializer['id']and row['status']=='joined'],
            'user await constructor lacks its selected native canonical endpoint')
        target=selected['constructor']
    elif initializer.get('kind')!='InitListExpr':
        raise IRError('await initializer needs an actual selected call or aggregate')
    if initializer.get('valueCategory')!='prvalue':raise IRError('await initializer is not its actual prvalue')
    materialization=await_['inner'][1]
    if (materialization.get('kind')!='MaterializeTemporaryExpr'
            or _one(materialization.get('inner',[]),'ambiguous await materialization').get('id')!=original_initializer['id']):
        raise IRError('boundary await must materialize its initializer exactly once')
    live_body=coroutine_body(c,cursor)
    if live_body is None:raise IRError('boundary await has no original live CAPI coroutine')
    locations={(row['json_id'],row['kind']):row for row in native['source_locations']}
    def same_occurrence(node,actual):
        location=locations[node['id'],node['kind']]['range'];begin,end=location['begin'],location['end']
        if not begin or not end or begin['spelling']!=begin['expansion']or end['spelling']!=end['expansion']:return False
        b,e=begin['expansion'],end['expansion'];raw=node['range']['end'];raw=raw.get('expansionLoc',raw)
        extent=source.extent(c,actual)
        return (extent['begin']['file']==b['file']and extent['begin']['offset']==b['offset']
                and extent['end']['file']==e['file']and extent['end']['offset']==e['offset']+raw['tokLen'])
    pending,candidates=[live_body],{}
    while pending:
        node=pending.pop();children=c.children(node)
        if c.kind(node)=='UnexposedExpr' and len(children)==5:
            try:initial=_initializer(c,children[0])
            except IRError:initial=None
            matches=(same_occurrence(await_,node)if user else initial is not None and c.kind(initial)=='CallExpr'
                     and canonical_identity(c,c.getCursorReferenced(initial),source)[0]==target)
            if initial is not None and matches:
                candidates[lowerer.cursor_key(node)]=node
        pending.extend(children)
    live=_one(list(candidates.values()),'boundary await has no unique paired live compiler role')
    parts=c.children(live);actual_init=_initializer(c,parts[0]);type_=lowerer.type(c.getCursorType(actual_init),actual_init)
    if (target is not None and (c.kind(actual_init)!='CallExpr'
            or canonical_identity(c,c.getCursorReferenced(actual_init),source)[0]!=target)):
        raise IRError('await live initializer differs from its exact native selected declaration')
    if target is None and (c.kind(actual_init)!='InitListExpr'or not same_occurrence(initializer,actual_init)):
        raise IRError('await aggregate differs from its exact native initializer occurrence')
    if type_['kind']!='record':raise IRError('boundary await needs an actual record awaiter')
    variable={'id':identifier+'/frame/await/'+phase,'name':'awaiter','type':type_,'source':source.extent(c,actual_init)}
    receiver=lowerer.node(actual_init,'record-reference',type_=type_,variable=variable['id'])
    calls,aliases,prvalues={},{},{}
    for index,role in ((2,'ready'),(3,'suspend'),(4,'resume')):
        selected,selection=_member_call(await_['inner'][index]);selected_id=joins.get(selection.get('referencedMemberDecl'))
        actual=_live_call(c,parts[index])
        if selected_id is None or selected_id!=canonical_identity(c,c.getCursorReferenced(actual),source)[0]:
            raise IRError('await protocol call lacks its selected canonical source definition join')
        actual_member=c.children(actual)[0]
        actual_receiver=_one(c.children(actual_member),'ambiguous live await receiver')
        native_receiver=_one(selection.get('inner',[]),'ambiguous native await receiver')
        if materialization['id'] not in {node.get('id')for node in _nodes(native_receiver)}:
            raise IRError('await protocol receiver is not its exact single materialized awaiter')
        if lowerer.type(c.getCursorType(actual_receiver),actual_receiver)!=type_:
            raise IRError('await protocol receiver changes the actual record type')
        aliases[lowerer.cursor_key(actual_receiver)]=receiver;calls[role]=(actual,selected_id)
    # Only this exact await subtree authorizes hidden handle prvalues. It is not
    # a source-range/name match over unrelated compiler-generated expressions.
    native_calls={}
    for node in _nodes(await_):
        if node.get('kind')in{'CXXMemberCallExpr','CallExpr'} and node.get('valueCategory')=='prvalue':
            callee=_one(node.get('inner',[])[:1],'native prvalue call has no callee')
            while callee.get('kind')in{'ImplicitCastExpr','ParenExpr'}:
                callee=_one(callee.get('inner',[]),'native prvalue callee wrapper is ambiguous')
            reference=(callee.get('referencedMemberDecl')if callee.get('kind')=='MemberExpr'
                       else callee.get('referencedDecl',{}).get('id')if callee.get('kind')=='DeclRefExpr'else None)
            if joins.get(reference):native_calls.setdefault(joins[reference],{})[node['id']]=node
    pending=[live]
    while pending:
        node=pending.pop();pending.extend(c.children(node))
        if c.kind(node)!='CallExpr' or c.getCanonicalType(c.getCursorType(node)).kind!=105:continue
        callee=c.getCursorReferenced(node)
        if c.kind(callee)=='CXXConstructor':continue
        matching=list(native_calls.get(canonical_identity(c,callee,source)[0],{}).values())
        if len(matching)!=1:raise IRError('hidden handle prvalue lacks one selected native source-role occurrence')
        selected=matching[0];extent=source.extent(c,node)
        location=locations.get((selected['id'],selected['kind']),{}).get('range',{})
        begin,end=location.get('begin')or{},location.get('end')or{}
        b,e=begin.get('expansion'),end.get('expansion')
        raw=selected.get('range',{}).get('end',{});raw=raw.get('expansionLoc',raw)
        if (not b or not e or begin.get('spelling')!=b or end.get('spelling')!=e
                or {k:b[k]for k in('file','offset')}!={k:extent['begin'][k]for k in('file','offset')}
                or e['file']!=extent['end']['file']or e['offset']+raw.get('tokLen',0)!=extent['end']['offset']
                or c.string(c.getTypeSpelling(c.getCursorType(node)))not in{
                    selected.get('type',{}).get('qualType'),selected.get('type',{}).get('desugaredQualType')}):
            raise IRError('hidden handle prvalue differs from its exact native source/type occurrence')
        prvalues[lowerer.cursor_key(node)]={'native_kind':matching[0]['kind'],'value_category':'prvalue',
                                         'source':extent}
    old_aliases=getattr(lowerer,'_frame_receiver_aliases',{});old_prvalues=getattr(lowerer,'_frame_prvalue_facts',{})
    old_local_ids=getattr(lowerer,'local_ids',None)
    lowerer._frame_receiver_aliases={**old_aliases,**aliases};lowerer._frame_prvalue_facts={**old_prvalues,**prvalues}
    lowerer.local_ids=({node['id']for node in factory['parameters']}
        |{node['variable']['id']for node in factory['copies']}|{factory['promise_binding']})
    lowerer.full_expression_depth+=1
    try:
        initialization=lowerer.record_initializer(actual_init,receiver)
        cleanup=lowerer.record_cleanup(actual_init,lowerer.occurrence_copy(receiver))
        construct=lowerer.node(actual_init,'construct',variable=variable,invocation=initialization,
            cleanup=cleanup,partial_construction='recursive-completed-subobjects')
        typed={role:lowerer.ordinary_call(actual)for role,(actual,_)in calls.items()}
    finally:
        lowerer.full_expression_depth-=1
        lowerer._frame_receiver_aliases=old_aliases;lowerer._frame_prvalue_facts=old_prvalues
        if old_local_ids is None:del lowerer.local_ids
        else:lowerer.local_ids=old_local_ids
    if typed['ready']['type']!={'kind':'bool','bits':1,'signed':False}:
        raise IRError('await_ready needs an explicit contextual Boolean source conversion')
    if typed['suspend']['type']['kind']not in{'void','bool'}:
        raise IRError('symmetric handle transfer needs a checked source continuation rule')
    value={'kind':'typed-source-boundary-await','schema_version':1,'function':identifier,'phase':phase,
        'source':source.extent(c,live),
        'factory':factory['fingerprint'],'native_capture':native['fingerprint'],'endpoints':endpoints['fingerprint'],
        'construction':construct,'calls':typed,'cleanup':lowerer.occurrence_copy(cleanup),'storage':variable['id'],
        'source_context':lowerer.source_context,'proof_status':'unproved',
        'entry_status':'unsupported; PC, retention and exception interpretation pending'}
    return {**value,'fingerprint':digest(value)}


def lower_boundary_await(lowerer,cursor,native,endpoints,factory,phase):
    if phase not in{'initial','final'}:raise IRError('boundary await phase must be initial or final')
    return lower_source_await(lowerer,cursor,native,endpoints,factory,phase)


def lower_user_await(lowerer,cursor,native,endpoints,factory,index):
    if type(index)is not int or index<0:raise IRError('user await needs a source occurrence index')
    return lower_source_await(lowerer,cursor,native,endpoints,factory,'body/'+str(index))
