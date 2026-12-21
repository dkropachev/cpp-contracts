"""Typed source frame nodes. Persistent-frame interpretation is still separate."""
from cpp_contracts.inventory.extract import digest
from cpp_contracts.ir import IRError
from cpp_contracts.lifetime.schema import NodeRule
from .evidence import native_binding, validate_binding
from .frame_source import CLANG_LAYOUT


def _fingerprint(value):
    return (isinstance(value,dict)and isinstance(value.get('fingerprint'),str)
            and digest({k:v for k,v in value.items()if k!='fingerprint'})==value['fingerprint'])


def validate_await(node,*,function,role):
    phase=node['phase'];record=node['construction']
    if (role!='statement'or node['type']!={'kind':'void'}or not isinstance(phase,str)
            or phase not in{'initial','final'}and not(phase.startswith('body/')and phase[5:].isdigit()
                and str(int(phase[5:]))==phase[5:])
            or record['op']!='construct'or record['variable']['id']!=node['storage']
            or node['cleanup']['op']!='destroy'or node['cleanup']['receiver'].get('variable')!=node['storage']
            or node['ready']['type']!={'kind':'bool','bits':1,'signed':False}
            or node['suspend']['type']['kind']not in{'void','bool'}
            or node['resume']['type']!={'kind':'void'}
            or any(call['op']!='call'or not call['arguments']
                   or call['arguments'][0].get('op')!='record-reference'
                   or call['arguments'][0].get('variable')!=node['storage']
                   or call['arguments'][0]['type']!=record['variable']['type']
                   for call in(node['ready'],node['suspend'],node['resume']))):
        raise IRError('source await node must retain one typed awaiter and its actual protocol calls')


def validate_return(node,*,function,role):
    call=node['invocation']
    if (role!='statement'or node['type']!={'kind':'void'}or call['op']!='call'
            or call['type']!={'kind':'void'}or len(call['arguments'])!=1
            or call['arguments'][0].get('op')!='record-reference'
            or call['arguments'][0].get('variable')!=node['promise']):
        raise IRError('source co_return must retain its actual void promise call')


def validate_frame(node,*,function,role):
    binding=node['binding'];allocation=node['allocation']
    if (role!='statement'or function is None or function['body']is not node
            or node['type']!={'kind':'void'}or not _fingerprint(binding)
            or set(binding)!={'kind','schema_version','function','factory','regions','native_input','endpoints','compiler_layout',
                'source_context','promise_layout','proof_status','fingerprint'}
            or binding['kind']!='source-coroutine-frame-binding'or binding['schema_version']!=3
            or binding['function']!=function['id']or binding['proof_status']!='unproved'
            or function['result_type']['kind']!='record'
            or node['caller_result']['op']!='record-return'
            or node['caller_result']['initializer']['receiver']['type']!=function['result_type']
            or node['promise']['op']!='construct'
            or [row['variable']['id']for row in node['copies']]!=[row['frame_copy']for row in node['substitutions']]
            or [row['parameter']for row in node['substitutions']]!=[row['id']for row in function['parameters']]
            or not _fingerprint(allocation)or allocation['kind']!='source-default-coroutine-storage'
            or allocation['function']!=function['id']or allocation['factory']!=binding['factory']
            or allocation['native_input']!=binding['native_input']
            or allocation['source_context']!=binding['source_context']
            or allocation['allocation_replacements']is not False or allocation['proof_status']!='unproved'):
        raise IRError('source frame node lost its exact factory/region/allocation binding')
    validate_binding(binding['native_input'])
    if binding['compiler_layout']!=CLANG_LAYOUT:
        raise IRError('source frame compiler role layout is stale')
    layout=binding['promise_layout']
    if (not isinstance(layout,dict)or set(layout)!={'type_id','alignment','source','selected_constructor'}
            or layout['type_id']!=node['promise']['variable']['type']['id']
            or layout['selected_constructor']!=node['promise']['invocation']['target']
            or layout['source']!=node['promise']['variable']['source']
            or type(layout['alignment'])is not int or layout['alignment']<1):
        raise IRError('source frame lost its actual selected promise type/alignment binding')
    promise=node['promise']['variable']['id']
    from cpp_contracts.ir.schema import walk_nodes
    phases=[]
    for part in(node['initial'],node['body'],node['final']):
        for child in walk_nodes(part):
            if child['op']=='coro-await':phases.append(child['phase'])
            if child['op']=='coro-return'and child['promise']!=promise:
                raise IRError('source co_return changes the frame promise')
    if phases[:1]!=['initial']or phases[-1:]!=['final']or len(set(phases))!=len(phases):
        raise IRError('source frame await phases must be unique and retain boundary order')
    for call in(node['exception_handler'],node['fallthrough']):
        if (call['op']!='call'or call['type']!={'kind':'void'}or len(call['arguments'])!=1
                or call['arguments'][0].get('op')!='record-reference'
                or call['arguments'][0].get('variable')!=promise):
            raise IRError('source frame hidden calls must retain the same promise')


FRAME_NODE_RULES=(
    NodeRule('coro-await',frozenset({'phase','storage','construction','ready','suspend','resume','cleanup'}),
        {'construction':'statement','ready':'expression','suspend':'expression','resume':'expression','cleanup':'expression'},
        frozenset({'statement'}),validate_await),
    NodeRule('coro-return',frozenset({'promise','invocation'}),{'invocation':'expression'},
        frozenset({'statement'}),validate_return),
    NodeRule('coro-frame',frozenset({'binding','allocation','substitutions','copies','promise','caller_result',
        'initial','body','final','exception_handler','fallthrough'}),
        {'copies':'statements','promise':'statement','caller_result':'statement','initial':'statement',
         'body':'statement','final':'statement','exception_handler':'expression','fallthrough':'expression'},
        frozenset({'statement'}),validate_frame))


def build_frame_node(lowerer,cursor,factory,regions,*,native,endpoints):
    """Build nodes only from the installed live source mappers' retained output.

    This does not enable complete coroutine entry extraction or verification.
    The language extension must install/check the persistent interpreter first.
    """
    if (not _fingerprint(factory)or not _fingerprint(regions)
            or regions.get('factory')!=factory['fingerprint']
            or regions.get('function')!=factory['function']
            or regions.get('source_context')!=lowerer.source_context
            or regions.get('native_capture')!=factory['native_capture']
            or regions.get('endpoints')!=factory['endpoints']):
        raise IRError('source frame nodes need their exact live factory and regions')
    def node(source,op,**fields):
        result=lowerer.node(cursor,op,**fields);result['source']=source;return result
    def await_node(value):
        actual=node(value['source'],'coro-await',phase=value['phase'],storage=value['storage'],
            construction=value['construction'],ready=value['calls']['ready'],suspend=value['calls']['suspend'],
            resume=value['calls']['resume'],cleanup=value['cleanup'])
        # The entire await is a full-expression. Shared schema checks must see
        # that boundary around its actual by-value protocol argument objects.
        return node(value['source'],'full-expression',body=actual)
    def body(value):
        if value['kind']=='ordinary':return value['statement']
        if value['kind']=='await':return await_node(value['await'])
        if value['kind']=='co-return':
            return node(value['source'],'coro-return',promise=factory['promise_binding'],invocation=value['invocation'])
        if value['kind']=='scope':
            return node(value['source'],'scope',statements=[body(child)for child in value['regions']],
                cleanup={'order':'reverse-completed-declarations',
                    'on':['fallthrough','return','break','continue','exception'],
                    'transition':'invoke-destructor-then-end-lifetime','partial':'completed-records-only'})
        raise IRError('unknown source coroutine region')
    parts={'copies':factory['copies'],'promise':factory['promise'],
        'caller_result':factory['return_statement'],'initial':await_node(regions['initial']),
        'body':body(regions['body']),'final':await_node(regions['final']),
        'exception_handler':regions['exception_handler'],'fallthrough':regions['fallthrough']}
    binding,allocation,substitutions=project_frame_binding(factory,regions,native,endpoints,parts)
    result=lowerer.node(cursor,'coro-frame',binding=binding,allocation=allocation,
        substitutions=substitutions,**parts)
    evidence=getattr(lowerer,'frame_evidence',None)
    if evidence is not None:evidence.record_frame(native,endpoints,factory,regions,result)
    return result


def project_frame_binding(factory,regions,native,endpoints,parts):
    """Explicit stable source-role projection; full originals remain sidecars."""
    from .native_endpoints import implementation_identity as endpoint_identity
    if (not _fingerprint(factory)or not _fingerprint(regions)or not _fingerprint(endpoints)
            or regions['factory']!=factory['fingerprint']
            or regions['function']!=factory['function']
            or regions['native_capture']!=native['fingerprint']
            or factory['native_capture']!=native['fingerprint']
            or factory['endpoints']!=endpoints['fingerprint']
            or regions['endpoints']!=endpoints['fingerprint']
            or endpoints['native_capture']!=native['fingerprint']
            or endpoints['implementation']!=endpoint_identity()
            or any(value['source_context']!=native['source_context']for value in(factory,regions,endpoints))):
        raise IRError('stable source frame projection requires its complete original observations')
    substitutions=[{key:row[key]for key in('parameter','frame_copy')}
                   for row in factory['parameter_substitutions']]
    factory_value={key:factory[key]for key in('function','parameters','copies','promise','return_statement',
        'result_type','result_callee','promise_binding','promise_layout','execution_order','retained_objects')}
    factory_value['parameter_substitutions']=substitutions
    selected=[]
    for row in endpoints['endpoints']:
        if row['owner_id']==factory['function']:
            if set(row)!={'owner_id','json_id','expression_kind','range','constructor','status','selected_declaration'}:
                raise IRError('unknown selected endpoint facts require an explicit semantic projection')
            selected.append({key:row[key]for key in('owner_id','expression_kind','range','constructor','status','selected_declaration')})
    endpoint_value={'implementation':endpoint_identity(), 'selected':sorted(selected,key=digest)}
    binding={'kind':'source-coroutine-frame-binding','schema_version':3,'function':factory['function'],
        'factory':digest(factory_value),'regions':digest(parts),'native_input':native_binding(native),
        'endpoints':endpoint_value,'compiler_layout':CLANG_LAYOUT,
        'source_context':native['source_context'],'promise_layout':factory['promise_layout'],'proof_status':'unproved'}
    binding={**binding,'fingerprint':digest(binding)}
    original=regions['allocation']
    if (not _fingerprint(original)or original['factory']!=factory['fingerprint']
            or original['function']!=factory['function']or original['native_capture']!=native['fingerprint']
            or original['source_context']!=native['source_context']):
        raise IRError('source frame allocation projection lost its original observation')
    allocation={key:original[key]for key in('kind','function','size','free','frame','allocation_replacements',
        'failure','byte_size','proof_status','source_context')}
    allocation.update(schema_version=2,factory=binding['factory'],native_input=binding['native_input'])
    for key in('allocation','deallocation'):
        if set(original[key])!={'target','usr','native_declaration','mangling','signature','source'}:
            raise IRError('unknown allocator facts require an explicit semantic projection')
        allocation[key]={name:original[key][name]for name in('target','usr','mangling','signature','source')}
    allocation={**allocation,'fingerprint':digest(allocation)}
    return binding,allocation,substitutions
