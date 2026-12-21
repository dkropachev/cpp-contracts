"""Source-linked coroutine regions awaiting persistent-frame interpretation.

This mapper preserves the actual lexical scope and ordinary typed source calls.
It does not import a replacement executor or change an entry's supported status.
"""
from cpp_contracts.inventory import canonical_identity
from cpp_contracts.inventory.extract import digest
from cpp_contracts.ir import IRError
from .await_source import lower_boundary_await, lower_user_await, _member_call
from .allocation_source import lower_frame_allocation
from .capture import coroutine_body
from .frame_source import _nodes, _one, _ROLES, bind_frame_parameters


def lower_source_regions(lowerer, cursor, native, endpoints, factory):
    """Join straight-line/nested lexical source regions and hidden promise calls.

    Branches containing suspension need a separate continuation graph rule and
    are rejected here. Ordinary suspension-free statements still use the shared
    source lowerer. The emitted regions remain an explicitly unproved plan.
    """
    c,source=lowerer.clang,lowerer.source
    parameter_bindings=bind_frame_parameters(lowerer,cursor,native,factory)
    identifier=canonical_identity(c,cursor,source)[0]
    joins={row['json_id']:row['target_id']for row in native['declaration_joins']if row['status']=='joined'}
    function=_one([node for node in _nodes(native['ast'])if node.get('kind')=='FunctionDecl'
        and joins.get(node.get('id'))==identifier
        and any(child.get('kind')=='CoroutineBodyStmt'for child in node.get('inner',[]))],
        'source regions need one original native coroutine')
    body=_one([node for node in function['inner']if node.get('kind')=='CoroutineBodyStmt'],'ambiguous original coroutine')
    roles=dict(zip(_ROLES,body['inner']))
    live=coroutine_body(c,cursor)
    if live is None:raise IRError('source regions need the original live coroutine')
    live_user=c.children(live)[0]
    locations={(row['json_id'],row['kind']):row for row in native['source_locations']}

    def same_occurrence(node,actual):
        location=locations[node['id'],node['kind']]['range'];begin,end=location['begin'],location['end']
        if not begin or not end or begin['spelling']!=begin['expansion']or end['spelling']!=end['expansion']:return False
        b,e=begin['expansion'],end['expansion'];raw=node['range']['end'];raw=raw.get('expansionLoc',raw)
        extent=source.extent(c,actual)
        return (extent['begin']['file']==b['file']and extent['begin']['offset']==b['offset']
            and extent['end']['file']==e['file']and extent['end']['offset']==e['offset']+raw['tokLen'])

    def promise_call(node,actual_subtree):
        selected,member=_member_call(node)
        target=joins.get(member.get('referencedMemberDecl'))
        promise=_one(roles['promise'].get('inner',[]),'source promise declaration is ambiguous')
        receiver=_one(member.get('inner',[]),'source promise receiver is ambiguous')
        if (receiver.get('kind')!='DeclRefExpr'or receiver.get('referencedDecl',{}).get('id')!=promise.get('id')
                or target is None or len(selected.get('inner',[]))!=1):
            raise IRError('hidden source call must use the exact promise and selected zero-argument member')
        pending=[actual_subtree];calls={}
        while pending:
            actual=pending.pop();pending.extend(c.children(actual))
            if c.kind(actual)=='CallExpr'and canonical_identity(c,c.getCursorReferenced(actual),source)[0]==target:
                if same_occurrence(selected,actual):calls[lowerer.cursor_key(actual)]=actual
        actual=_one(list(calls.values()),'hidden promise call lacks its exact live source occurrence')
        typed=lowerer.ordinary_call(actual)
        if (typed['target']!=target or typed['type']!={'kind':'void'}or len(typed['arguments'])!=1
                or typed['arguments'][0]['op']!='record-reference'
                or typed['arguments'][0]['variable']!=factory['promise_binding']):
            raise IRError('hidden source call lost its exact typed promise receiver')
        return typed

    original_local_ids=getattr(lowerer,'local_ids',None)
    lowerer.local_ids={row['variable']['id']for row in factory['copies']}|{factory['promise_binding']}
    await_index=0
    def region(node,actual):
        nonlocal await_index
        kind=node.get('kind')
        if kind=='CompoundStmt':
            children=node.get('inner',[]);actual_children=c.children(actual)
            if c.kind(actual)!='CompoundStmt'or len(children)!=len(actual_children):
                raise IRError('source lexical region differs from its original live compound statement')
            return {'kind':'scope','source':source.extent(c,actual),
                    'regions':[region(child,live_child)for child,live_child in zip(children,actual_children)],
                    'cleanup':'reverse-completed-source-declarations'}
        unwrapped=node
        while unwrapped.get('kind')=='ExprWithCleanups':
            unwrapped=_one(unwrapped.get('inner',[]),'source full-expression wrapper is ambiguous')
        if unwrapped.get('kind')=='CoawaitExpr':
            if not same_occurrence(unwrapped,actual):raise IRError('user await source region differs from its live occurrence')
            result=lower_user_await(lowerer,cursor,native,endpoints,factory,await_index);await_index+=1
            return {'kind':'await','source':source.extent(c,actual),'await':result,
                    'cleanup':'retain-full-expression-until-resume-or-frame-destruction'}
        if kind=='CoreturnStmt':
            children=node.get('inner',[])
            if len(children)!=2 or children[0] or not same_occurrence(node,actual):
                raise IRError('co_return needs its actual void operand and exact source occurrence')
            return {'kind':'co-return','source':source.extent(c,actual),'invocation':promise_call(children[1],actual)}
        if any(part.get('kind')in{'CoawaitExpr','CoyieldExpr','CoreturnStmt'}for part in _nodes(node)):
            raise IRError('suspension/control flow requires its source continuation graph rule')
        if not same_occurrence(node,actual):raise IRError('ordinary region differs from its original live source occurrence')
        return {'kind':'ordinary','source':source.extent(c,actual),'statement':lowerer.statement(actual)}
    try:
        user=region(roles['body'],live_user)
        initial=lower_boundary_await(lowerer,cursor,native,endpoints,factory,'initial')
        final=lower_boundary_await(lowerer,cursor,native,endpoints,factory,'final')
        handler=promise_call(roles['exception_handler'],live)
        fallthrough=roles['fallthrough'];children=fallthrough.get('inner',[])
        if fallthrough.get('kind')!='CoreturnStmt'or len(children)!=2 or children[0]:
            raise IRError('coroutine fallthrough needs its exact implicit void co_return')
        implicit_return=promise_call(children[1],live)
        allocation=lower_frame_allocation(lowerer,cursor,native,factory)
    finally:
        if original_local_ids is None:del lowerer.local_ids
        else:lowerer.local_ids=original_local_ids
    value={'kind':'typed-source-coroutine-regions','schema_version':1,'function':identifier,
        'factory':factory['fingerprint'],'native_capture':native['fingerprint'],'endpoints':endpoints['fingerprint'],
        'source_context':lowerer.source_context,'parameter_bindings':parameter_bindings,
        'body':user,'initial':initial,'final':final,'exception_handler':handler,'fallthrough':implicit_return,
        'allocation':allocation,
        'proof_status':'unproved','entry_status':'unsupported; persistent-frame interpretation pending'}
    return {**value,'fingerprint':digest(value)}
