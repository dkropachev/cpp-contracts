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
    record=lowerer.record(c.getCursorType(c.getCursorSemanticParent(target)),cursor)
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
           'source_context':native['source_context'],'parameters':parameters,'copies':copies,
           'parameter_substitutions':substitutions,'promise':promise_node,
           'roles':{name:part.get('id') for name,part in roles.items()},
           'copy_order':'indeterminately-sequenced scalar copies; no distinct-copy interaction',
           'proof_status':'unproved','entry_status':'unsupported; complete frame/return-object/awaiter/cleanup semantics pending'}
    return {**value,'fingerprint':digest(value)}
