"""Lower original hidden frame parameter copies and promise construction.

The pinned CoroutineBodyStmt child roles come from Clang22's StmtCXX.h at the
compiler revision, not source-token spellings. Complete coroutine lowering and
source/frame correspondence remain separate unfinished work.
"""

from cpp_contracts.inventory import canonical_identity, function_cursors
from cpp_contracts.inventory.extract import digest
from cpp_contracts.ir import IRError

CLANG_LAYOUT = 'ca7933e47d3a3451d81e72ac174dcb5aa28b59d1:CoroutineBodyStmt'
# https://github.com/llvm/llvm-project/blob/ca7933e47d3a3451d81e72ac174dcb5aa28b59d1/clang/include/clang/AST/StmtCXX.h
_ROLES = ('body','promise','initial_suspend','final_suspend','exception_handler','fallthrough',
          'allocation','deallocation','result_declaration','return_object','return_statement','allocation_failure_return')


def _nodes(value):
    if isinstance(value,dict):
        yield value
        for child in value.get('inner',[]):
            yield from _nodes(child)


def _one(values, reason):
    if len(values) != 1:
        raise IRError(reason)
    return values[0]


def lower_frame_prefix(lowerer, cursor, native, endpoints):
    """Emit common typed IR for actual frame copies and selected promise ctor.

    This returns partial source IR, not a supported coroutine entry. It cannot
    upgrade extraction/proof status. The same normal lifetime reifier can consume
    the returned declaration/construction nodes once a frame owner retains them.
    """
    from cpp_contracts.ir.identity import implementation_identity as core_identity
    from .native_endpoints import implementation_identity as endpoint_identity
    c, source, tu = lowerer.clang, lowerer.source, lowerer.tu
    identifier = canonical_identity(c,cursor,source)[0]
    if (native.get("kind") != "native-ast-capture" or native.get("implementation") != core_identity()
            or digest({k:v for k,v in native.items() if k!="fingerprint"}) != native.get("fingerprint")
            or endpoints.get("kind") != "async-native-endpoints" or endpoints.get("implementation") != endpoint_identity()
            or native['source_context'] != lowerer.source_context
            or endpoints['source_context'] != native['source_context']
            or endpoints['native_capture'] != native['fingerprint']
            or digest({k:v for k,v in endpoints.items() if k!='fingerprint'}) != endpoints['fingerprint']
            or '22.1.8' not in native['source_context']['toolchain']['libclang'].split()):
        raise IRError('hidden frame lowering needs the exact native endpoint/source observation')
    joins = {row['json_id']:row['target_id'] for row in native['declaration_joins'] if row['status']=='joined'}
    function = _one([node for node in _nodes(native['ast']) if node.get('kind')=='FunctionDecl'
                     and joins.get(node.get('id'))==identifier
                     and any(child.get('kind')=='CoroutineBodyStmt' for child in node.get('inner',[]))],
                    'hidden frame needs one actual source coroutine definition')
    body = _one([child for child in function['inner'] if child.get('kind')=='CoroutineBodyStmt'],
                'coroutine body role is ambiguous')
    children = body.get('inner',[])
    native_parameters = [node for node in function['inner'] if node.get('kind')=='ParmVarDecl']
    actual_parameters = [node for node in c.children(cursor) if c.kind(node)=='ParmDecl']
    if len(children) != len(_ROLES)+len(actual_parameters) or len(native_parameters)!=len(actual_parameters):
        raise IRError('pinned coroutine child/parameter-copy layout differs')
    roles = dict(zip(_ROLES,children))
    if roles['body'].get('kind')!='CompoundStmt' or roles['promise'].get('kind')!='DeclStmt':
        raise IRError('pinned coroutine body/promise roles differ')
    locations = {(row['json_id'],row['kind']):row for row in native['source_locations']}
    buffers = {}

    def point(location, extra=0):
        path,offset = location['file'],location['offset']+extra
        if path not in buffers:
            data = c.file_contents(tu.handle,str(source.absolute(path)))
            import hashlib
            if {'path':path,'sha256':hashlib.sha256(data).hexdigest()} not in native['source_context']['dependencies']:
                raise IRError('hidden frame source bytes differ from its observing snapshot')
            buffers[path]=data
        data=buffers[path]
        if not 0<=offset<=len(data):raise IRError('hidden frame source extent exceeds parsed bytes')
        return {'file':path,'offset':offset,'line':data[:offset].count(b'\n')+1,
                'column':offset-data.rfind(b'\n',0,offset)}

    def extent(node):
        location=locations[node['id'],node['kind']]['range']
        if any(value is None or value['spelling']!=value['expansion'] for value in location.values()):
            raise IRError('hidden frame source requires an exact nonmacro expansion/spelling range')
        return {'begin':point(location['begin']['spelling']),
                'end':point(location['end']['spelling'],node['range']['end']['tokLen'])}

    def node(origin,op,**values):
        result=lowerer.node(cursor,op,**values);result['source']=extent(origin);return result

    parameters, copies, substitutions = [], [], []
    for index,(actual,original,move) in enumerate(zip(actual_parameters,native_parameters,children[len(_ROLES):])):
        parameter=lowerer.variable(actual)
        if parameter['type']['kind'] not in {'integer','bool','pointer'}:
            raise IRError('frame record/reference parameter copy needs its selected special-member lifetime rule')
        native_decl=_one(move.get('inner',[]),'frame parameter move is not a single declaration')
        if (move.get('kind')!='DeclStmt' or native_decl.get('kind')!='VarDecl'
                or native_decl.get('isImplicit') is not True):
            raise IRError('frame parameter copy has no compiler-generated variable')
        expression=_one(native_decl.get('inner',[]),'frame parameter copy initializer is absent')
        while expression.get('kind') in {'ImplicitCastExpr','ParenExpr'}:
            if expression.get('kind')=='ImplicitCastExpr' and expression.get('castKind') not in {'LValueToRValue','NoOp'}:
                raise IRError('frame parameter copy has an unsupported conversion')
            expression=_one(expression.get('inner',[]),'frame copy conversion has no unique operand')
        if (expression.get('kind')!='DeclRefExpr' or expression.get('referencedDecl',{}).get('id')!=original['id']
                or native_decl['type']!=original['type']):
            raise IRError('frame copy is not bound to its exact original source parameter')
        variable={'id':identifier+'/frame/parameter/'+str(index),'name':parameter['name'],
                  'type':parameter['type'],'source':extent(native_decl)}
        place=node(expression,'variable',type_=parameter['type'],variable=parameter['id'])
        value=node(expression,'load',type_=parameter['type'],place=place,requires=['object-alive','initialized'])
        copies.append(node(native_decl,'declare',variable=variable,initializer=value))
        parameters.append(parameter)
        substitutions.append({'parameter':parameter['id'],'frame_copy':variable['id'],
                              'native_parameter':original['id'],'native_copy':native_decl['id']})
    promise=_one(roles['promise'].get('inner',[]),'promise declaration is not unique')
    construction=_one(promise.get('inner',[]),'promise constructor initializer is not unique')
    selected=_one([row for row in endpoints['endpoints'] if row['owner_id']==identifier and row['json_id']==construction.get('id')
                   and row['status']=='joined'],'promise constructor lacks an authoritative selected canonical endpoint')
    constructors={canonical_identity(c,value,source)[0]:value for value,_ in function_cursors(c,tu,source)}
    target=constructors.get(selected['constructor'])
    if target is None or c.kind(target)!='CXXConstructor' or c.CXXMethod_isDefaulted(target):
        raise IRError('promise needs an actual explicit selected constructor body')
    if construction.get('inner'):
        raise IRError('promise constructor arguments need typed native expression lowering')
    promise_type=c.getCursorType(c.getCursorSemanticParent(target))
    record=lowerer.record(promise_type,cursor)
    import ctypes as C
    from cpp_contracts.inventory.clang import Type
    c._bind('Type_getAlignOf',C.c_longlong,Type)
    alignment=int(c.Type_getAlignOf(promise_type))
    if alignment<1:raise IRError('actual selected promise object has no concrete target alignment')
    promise_layout={'type_id':record['id'],'alignment':alignment,'source':extent(promise),
                    'selected_constructor':selected['constructor']}

    variable={'id':identifier+'/frame/promise','name':promise.get('name',''),
              'type':record,'source':extent(promise)}
    receiver=lambda:node(promise,'record-reference',type_=record,variable=variable['id'])
    invocation=node(construction,'call',target=selected['constructor'],arguments=[receiver()],
                    outcomes=['normal','exception','terminate','undefined','incomplete'],evaluation='pure-arguments')
    cleanup_call=node(promise,'call',target=record['destructor'],arguments=[receiver()],
                      outcomes=['normal','exception','terminate','undefined','incomplete'],evaluation='pure-arguments')
    cleanup=node(promise,'destroy',receiver=receiver(),invocation=cleanup_call,
                 requires=['record-alive','destructor-not-already-started'])
    promise_node=node(promise,'construct',variable=variable,invocation=invocation,cleanup=cleanup,
                      partial_construction='recursive-completed-subobjects')
    value={'kind':'typed-source-frame-prefix','schema_version':1,'function':identifier,
           'native_capture':native['fingerprint'],'endpoints':endpoints['fingerprint'],'compiler_layout':CLANG_LAYOUT,
           'source_context':native['source_context'],'promise_layout':promise_layout,'parameters':parameters,'copies':copies,
           'parameter_substitutions':substitutions,'promise':promise_node,
           'roles':{name:part.get('id') for name,part in roles.items()},
           'copy_order':'indeterminately-sequenced scalar copies; no distinct-copy interaction',
           'proof_status':'unproved','entry_status':'unsupported; complete frame/return-object/awaiter/cleanup semantics pending'}
    return {**value,'fingerprint':digest(value)}


def lower_factory_initialization(lowerer, cursor, native, endpoints):
    """Lower factory copies, promise and return-object into ordinary typed IR.

    The record-return node denotes the compiler's result initialization, not its
    execution order. A coroutine reifier must execute its initializer before the
    initial await, and complete the caller return after that await suspends or
    completes. This partial result never marks the source coroutine supported.
    """
    import copy
    from .capture import coroutine_body

    if hasattr(lowerer, 'begin_function'):lowerer.begin_function(cursor)
    prefix = lower_frame_prefix(lowerer, cursor, native, endpoints)
    c, source = lowerer.clang, lowerer.source
    identifier = prefix['function']
    joins = {row['json_id']: row['target_id'] for row in native['declaration_joins']
             if row['status'] == 'joined'}
    function = _one([node for node in _nodes(native['ast']) if node.get('kind') == 'FunctionDecl'
        and joins.get(node.get('id')) == identifier
        and any(child.get('kind') == 'CoroutineBodyStmt' for child in node.get('inner', []))],
        'factory needs one actual native coroutine definition')
    expanded = _one([node for node in function['inner'] if node.get('kind') == 'CoroutineBodyStmt'],
                    'factory native coroutine body is ambiguous')
    roles = dict(zip(_ROLES, expanded['inner']))
    returned = roles['return_object']
    while returned.get('kind') in {'CXXBindTemporaryExpr', 'ExprWithCleanups'}:
        returned = _one(returned.get('inner', []), 'factory result wrapper is ambiguous')
    member = _one(returned.get('inner', []), 'factory result has no unique actual receiver')
    if returned.get('kind') != 'CXXMemberCallExpr' or member.get('kind') != 'MemberExpr':
        raise IRError('factory result requires its actual selected member call')
    target = joins.get(member.get('referencedMemberDecl'))
    if target is None:
        raise IRError('factory result callee has no original canonical declaration join')
    receiver = _one(member.get('inner', []), 'factory result receiver is ambiguous')
    promise_id = _one(roles['promise'].get('inner', []), 'factory promise is ambiguous')['id']
    if receiver.get('kind') != 'DeclRefExpr' or receiver.get('referencedDecl', {}).get('id') != promise_id:
        raise IRError('factory result must use its exact hidden promise object')
    final = _one(roles['return_statement'].get('inner', []), 'factory return statement is ambiguous')
    if roles['return_statement'].get('kind') != 'ReturnStmt' or final.get('id') != roles['return_object'].get('id'):
        raise IRError('factory return must reuse the same return-object occurrence')

    # Join the hidden live CAPI use to the independently captured native callee.
    # The protocol spelling never selects a target or a definition.
    body = coroutine_body(c, cursor)
    if body is None:
        raise IRError('factory needs the original live expanded CAPI coroutine')
    pending, calls, returns = [body], {}, []
    while pending:
        current = pending.pop()
        children = c.children(current)
        if c.kind(current) == 'CallExpr':
            declaration = c.getCursorReferenced(current)
            if c.kind(declaration) == 'CXXMethod' and canonical_identity(c, declaration, source)[0] == target:
                key = (current.kind, current.xdata, *current.data)
                calls[key] = current
        if c.kind(current) == 'ReturnStmt':
            returns.append(current)
        pending.extend(children)
    actual = _one(list(calls.values()), 'factory result call has no unique live canonical CAPI occurrence')
    actual_member = _one(c.children(actual), 'factory CAPI result call is ambiguous')
    actual_receiver = _one(c.children(actual_member), 'factory CAPI result receiver is ambiguous')
    declaration = c.getCursorReferenced(actual_receiver)
    if c.kind(actual_receiver) != 'DeclRefExpr' or c.kind(declaration) != 'VarDecl':
        raise IRError('factory CAPI result must refer to a hidden promise declaration')
    promise = lowerer.variable(declaration)
    if promise['type'] != prefix['promise']['variable']['type']:
        raise IRError('factory live promise type differs from its selected construction')
    result_type = lowerer.type(c.getCursorResultType(cursor), cursor)
    if result_type['kind'] != 'record' or lowerer.type(c.getCursorType(actual), actual) != result_type:
        raise IRError('factory result differs from its actual caller-owned record type')
    # Both source adapters expose this same implicit result occurrence. Do not
    # materialize a second Task or infer a copy/move constructor for it.
    final_return = _one(returns, 'factory CAPI return statement is not unique')
    if returned.get('valueCategory') != 'prvalue' or returned.get('isElidable'):
        raise IRError('factory result must be the actual non-NRVO record prvalue')
    old_local_ids = getattr(lowerer, 'local_ids', None)
    old_result_type = getattr(lowerer, 'result_type', None)
    lowerer.local_ids = {value['id'] for value in prefix['parameters']} | {promise['id']}
    lowerer.result_type = result_type
    try:
        # Implicit coroutine roles deliberately share the function-name range.
        # The ordinary source-range-only prvalue helper cannot distinguish the
        # hidden promise constructor from this result call. Here the authoritative
        # CoroutineBodyStmt role selects the exact native prvalue occurrence.
        destination = lowerer.node(final_return, 'record-result', type_=result_type)
        invocation = lowerer.ordinary_call(actual)
        initializer = lowerer.node(actual, 'record-initializer', receiver=destination,
            invocation=invocation, mode='prvalue-call', prvalue={
                'native_kind': 'CXXMemberCallExpr', 'value_category': 'prvalue',
                'elision': 'mandatory-same-record-prvalue', 'source': source.extent(c, actual)})
        return_statement = lowerer.node(final_return, 'record-return', initializer=initializer,
            cleanup=lowerer.record_cleanup(final_return,
                lowerer.node(final_return, 'record-result', type_=result_type)))
    finally:
        if old_local_ids is None:del lowerer.local_ids
        else:lowerer.local_ids = old_local_ids
        if old_result_type is None:del lowerer.result_type
        else:lowerer.result_type = old_result_type
    from cpp_contracts.ir.schema import walk_nodes
    returned_nodes = [node for node in walk_nodes(return_statement) if node['op'] == 'record-return']
    typed_return = _one(returned_nodes, 'factory result must retain one ordinary record-return initializer')
    invocation = typed_return['initializer']['invocation']
    if (typed_return['initializer']['mode'] != 'prvalue-call' or invocation['target'] != target
            or len(invocation['arguments']) != 1 or invocation['arguments'][0]['variable'] != promise['id']):
        raise IRError('factory result lost its exact promise receiver or canonical source call')
    construction = copy.deepcopy(prefix['promise'])
    previous_id = construction['variable']['id']
    construction['variable'] = promise
    for node in walk_nodes(construction):
        if node.get('variable') == previous_id:node['variable'] = promise['id']
    value = {'kind': 'typed-source-factory-initialization', 'schema_version': 1,
        'function': identifier, 'prefix': prefix['fingerprint'], 'source_context': prefix['source_context'],
        'native_capture': native['fingerprint'], 'endpoints': endpoints['fingerprint'],
        'promise_layout':prefix['promise_layout'], 'parameters': prefix['parameters'], 'copies': prefix['copies'],
        'parameter_substitutions': prefix['parameter_substitutions'], 'promise': construction,
        'return_statement': return_statement, 'result_type': result_type,
        'result_callee': target, 'promise_binding': promise['id'],
        'execution_order': ['allocate-frame', 'copy-parameters', 'construct-promise',
                            'initialize-caller-result', 'initial-await', 'complete-caller-return'],
        'retained_objects': [copy['variable']['id'] for copy in prefix['copies']] + [promise['id']],
        'proof_status': 'unproved',
        'entry_status': 'unsupported; initial await, persistent frame and cleanup interpretation pending'}
    return {**value, 'fingerprint': digest(value)}


def bind_frame_parameters(lowerer, cursor, native, factory):
    """Substitute retained frame copies for actual source parameter uses.

    Clang's user-body DeclRefExpr still names the original ParmVarDecl. The
    separately captured hidden-copy initializer supplies the exact original to
    copy relation. Match each use to that original declaration in both native
    JSON and live CAPI, then apply the coroutine parameter substitution. Native
    and CAPI identities stay local to their original observation/TU.
    """
    from .capture import coroutine_body
    if (digest({k:v for k,v in native.items()if k!='fingerprint'})!=native.get('fingerprint')
            or factory.get('native_capture')!=native.get('fingerprint')
            or factory.get('source_context')!=lowerer.source_context
            or digest({k:v for k,v in factory.items()if k!='fingerprint'})!=factory.get('fingerprint')):
        raise IRError('frame parameter uses need their exact source factory observation')
    c,source=lowerer.clang,lowerer.source
    identifier=canonical_identity(c,cursor,source)[0]
    if identifier!=factory['function']:raise IRError('frame copies belong to another source coroutine')
    joins={row['json_id']:row['target_id']for row in native['declaration_joins']if row['status']=='joined'}
    function=_one([node for node in _nodes(native['ast'])if node.get('kind')=='FunctionDecl'
        and joins.get(node.get('id'))==identifier
        and any(child.get('kind')=='CoroutineBodyStmt'for child in node.get('inner',[]))],
        'frame parameter uses need one original coroutine')
    body=_one([node for node in function['inner']if node.get('kind')=='CoroutineBodyStmt'],'ambiguous original coroutine')
    copies=body['inner'][len(_ROLES):]
    parameters=[node for node in function['inner']if node.get('kind')=='ParmVarDecl']
    actual_parameters=[node for node in c.children(cursor)if c.kind(node)=='ParmDecl']
    substitutions=factory['parameter_substitutions']
    if len({len(copies),len(factory['copies']),len(parameters),len(actual_parameters),len(substitutions)})!=1:
        raise IRError('frame hidden-copy/parameter count changed')
    locations={(row['json_id'],row['kind']):row for row in native['source_locations']}
    live_body=coroutine_body(c,cursor)
    if live_body is None:raise IRError('frame parameter binding needs the original live CAPI body')
    pending=[c.children(live_body)[0]];references=[]
    while pending:
        node=pending.pop();pending.extend(c.children(node))
        if c.kind(node)=='DeclRefExpr':references.append(node)
    bindings=[]
    for copy_node,typed,original,actual_parameter,substitution in zip(
            copies,factory['copies'],parameters,actual_parameters,substitutions):
        declaration=_one(copy_node.get('inner',[]),'hidden parameter copy is ambiguous')
        expected={'parameter':factory['parameters'][len(bindings)]['id'],
                  'frame_copy':typed['variable']['id'],'native_parameter':original['id'],
                  'native_copy':declaration['id']}
        if substitution!=expected:raise IRError('frame parameter substitution differs from its exact source copy')
        canonical=c.getCanonicalCursor(actual_parameter)
        original_key=(canonical.kind,canonical.xdata,*canonical.data)
        uses={node['id']:node for node in _nodes(body['inner'][0])if node.get('kind')=='DeclRefExpr'
              and node.get('referencedDecl',{}).get('id')==original['id']}
        targets={};bound_uses=[]
        for node in uses.values():
            location=locations[node['id'],node['kind']]['range'];b,e=location['begin'],location['end']
            if (b is None or e is None or b['spelling']!=b['expansion']or e['spelling']!=e['expansion']):
                raise IRError('frame parameter use needs an exact nonmacro native occurrence')
            begin,end=b['expansion'],e['expansion']
            raw=node['range']['end'];raw=raw.get('expansionLoc',raw)
            matched=[]
            for actual in references:
                extent=source.extent(c,actual)
                if (extent['begin']['file']==begin['file']and extent['begin']['offset']==begin['offset']
                        and extent['end']['file']==end['file']and extent['end']['offset']==end['offset']+raw['tokLen']):
                    target=c.getCursorReferenced(actual)
                    if c.kind(target)not in{'VarDecl','ParmDecl'}or lowerer.type(c.getCursorType(target),target)!=typed['variable']['type']:
                        raise IRError('frame parameter use changes its original scalar declaration/type')
                    canonical=c.getCanonicalCursor(target);key=(canonical.kind,canonical.xdata,*canonical.data)
                    if key!=original_key:
                        raise IRError('frame parameter use does not refer to its original live parameter')
                    targets[key]=target;matched.append(key)
            if not matched:raise IRError('native parameter use lacks an exact live CAPI occurrence')
            bound_uses.append({'source':{'begin':begin,'end':end},'native_reference':node['id']})
        if uses and len(targets)!=1:raise IRError('one hidden frame copy maps to ambiguous live declarations')
        for key in targets:lowerer.variables[key]=typed['variable']
        bindings.append({'frame_copy':typed['variable']['id'],'native_copy':declaration['id'],
                         'native_parameter':original['id'],
                         'bound_uses':bound_uses})
    value={'kind':'source-frame-parameter-bindings','schema_version':1,'function':identifier,
           'factory':factory['fingerprint'],'native_capture':native['fingerprint'],
           'bindings':bindings,'proof_status':'unproved'}
    return {**value,'fingerprint':digest(value)}
