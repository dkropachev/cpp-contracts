"""Development source factory compiler; default coroutine admission stays gated.

The conservative allocation policy is a safety overapproximation. It is not a
checked exact C++ allocation/refinement relation or a progress certificate.
All calls and completed-object destruction come from the typed source closure.
"""
from cpp_contracts.ir.schema import walk_nodes
from cpp_contracts.inventory.extract import digest
from cpp_contracts.lifetime.algebra import Unsupported,both,cell,code,equal,expr,lit,seq,write
from .continuation import RetainedObject,SourceContinuation
from .exceptions import HandledBody
from .frame_code import FrameSlots
from .frame_runtime import FrameLayout


def event_count(node):
    if isinstance(node,list):return sum(event_count(child)for child in node)
    if node['op']=='scope':return 1+sum(event_count(child)for child in node['statements'])
    if node['op']=='full-expression'and node['body']['op']=='coro-await':return 2
    return 1


class DevelopmentFactory:
    """Compile one actual frame occurrence using common source callee semantics.

    This installed helper is deliberately not wired into the default lowerer.
    Its allocation policy must be explicitly bound by a development adapter.
    A source-bound allocation eligibility/refinement witness is still required
    before exact C++ coroutine entry admission.
    """
    def __init__(self,model,node,*,allocation_policy):
        if allocation_policy!='conservative-storage-overapproximation-v1':
            raise Unsupported('development frame factory requires its explicit allocation policy')
        if node['op']!='coro-frame'or not model.call_stack or model.call_stack[-1]!=node['binding']['function']:
            raise Unsupported('source frame factory must be compiled in its actual canonical callee')
        if model.result_destination is None or model.result_destination.type!=node['caller_result']['initializer']['receiver']['type']:
            raise Unsupported('source frame factory requires its exact caller-owned result object')
        if model.context.get('loop_bounds'):
            raise Unsupported('frame allocation in a repeated source context needs occurrence-generation semantics')
        self.model,self.node,self.policy=model,node,allocation_policy
        self.prefix_objects=[]

    def no_prefix_exception(self,nodes):
        """An explicit first-subset boundary, based on the whole actual closure.

        Throwing initial construction/suspension needs the completed hidden-result
        lifetime rule before admission. No requires clause assumes it away.
        """
        def executing(value):
            if isinstance(value,dict):
                if 'op'in value:yield value
                for key,child in value.items():
                    # This metadata destroys an already-complete return object
                    # only when another exit cleanup throws. Actual ordinary
                    # declaration/scope destructors remain traversed below.
                    if value.get('op')in{'record-return','nrvo-return'}and key=='cleanup':continue
                    yield from executing(child)
            elif isinstance(value,list):
                for child in value:yield from executing(child)
        pending=list(nodes);seen=set()
        while pending:
            for child in executing(pending.pop()):
                if child['op']in{'throw','allocate','coro-rethrow'}:
                    raise Unsupported('throwing factory/initial-suspend closure needs hidden-result exception semantics')
                if child['op']=='coro-primitive'and child['operation']in{'resume','destroy'}:
                    raise Unsupported('reentrant factory/initial-suspend callbacks need checked frame recursion semantics')
                if child['op']=='call'and child['target']not in seen:
                    seen.add(child['target']);function=self.model.functions.get(child['target'])
                    if not function or function['closure_status']!='extracted':
                        raise Unsupported('factory phase has no actual complete selected source callee')
                    pending.append(function['body'])

    @staticmethod
    def cells(binding,model):
        result=set(range(binding.address,binding.address+4))
        if binding.fields is not None:
            for field in model.members(binding):result.update(range(field.address,field.address+4))
        return result

    def retain_prefix(self,node):
        m=self.model;before=len(m.active);action=m.statement(node)
        if len(m.active)!=before+1:
            raise Unsupported('factory source object must retain one actual declaration cleanup')
        variable=node['variable'];binding=m.environment.get(variable['id'])
        if binding is None or binding.type!=variable['type']:
            raise Unsupported('factory source object lost its exact allocated binding')
        self.prefix_objects.append(RetainedObject(variable['id'],binding.address,
            variable['type']['kind']=='record',m.active[-1],node['source'],node['id'],
            node.get('cleanup',{}).get('id')))
        return action

    def final_await(self,source,continuation,auto_destroy):
        """Final suspension cannot be resumed; source calls still execute normally."""
        m=self.model;await_=source['body']
        if source['op']!='full-expression'or await_['op']!='coro-await'or await_['phase']!='final':
            raise Unsupported('final frame phase lost its actual source await expression')
        old_active,old_temporary=m.active,m.temporary_active;m.active=[];m.temporary_active=[]
        try:
            construction=m.statement(await_['construction'])
            if len(m.active)!=1:raise Unsupported('final await must construct exactly one actual source awaiter')
            awaiter=continuation._object(await_['construction']['variable'],m.active[0],await_['construction'])
            calls=(await_['ready'],await_['suspend'],await_['resume'])
            with m.capture_temporary_objects() as captured:
                ready_code,ready=m.expression(calls[0])
                suspend_code,suspend=m.expression(calls[1])
                resume_code,_=m.expression(calls[2])
                for item in captured.matched(calls,m.temporary_active):
                    continuation._object(item.node['variable'],item.destruction,item.node,
                        binding=item.binding,call_context=item.call_context)
        finally:m.active,m.temporary_active=old_active,old_temporary
        # Code links to destruction are closed after every final object is known.
        completed=seq(resume_code,auto_destroy())
        published=seq(write(self.slots.pc,lit(self.slots.final_pc)),write(self.slots.lifecycle,lit(4)),suspend_code)
        if await_['suspend']['type']['kind']=='bool':
            published=seq(published,code('branch',suspend,code('skip'),
                seq(write(self.slots.lifecycle,lit(3)),completed)))
        # Potentially throwing final expressions are already forbidden by the
        # original C++ frontend. A dynamic noexcept violation terminates.
        return code('nonthrowing',seq(construction,ready_code,code('branch',ready,completed,published)))

    def compile(self):
        m,n=self.model,self.node
        initial=n['initial']['body']
        self.no_prefix_exception([*n['copies'],n['promise'],n['caller_result']['initializer'],
            initial['construction'],initial['ready'],initial['suspend'],initial['resume']])
        self.no_prefix_exception([n['final']['body']['construction'],n['final']['body']['ready'],
            n['final']['body']['suspend'],n['final']['body']['resume']])
        previous_active,previous_frame=m.active,m.active_frame
        previous_cleanup=m.result_cleanup_node
        m.active=[]
        try:
            copies=seq(*(self.retain_prefix(node)for node in n['copies']))
            promise=self.retain_prefix(n['promise']);promise_binding=m.environment[n['promise']['variable']['id']]
            header=m.fresh({'kind':'integer','bits':64,'signed':False,'cpp':'unsigned long'},n)
            lifecycle,pc,heap,marker=(m.temporary(n)for _ in range(4))
            occurrence=n['id']+'/occurrence/'+digest({'functions':m.call_stack,'sites':m.call_sites,
                                                     'result':m.result_destination.address})
            self.slots=FrameSlots(n['binding']['function'],occurrence,header.address+3,lifecycle,pc,
                                  2+event_count(n['body']))
            persistent=set(range(header.address,header.address+4))
            for item in self.prefix_objects:
                persistent.update(self.cells(m.environment[item.variable],m))
            self.layout=FrameLayout(self.slots,header.address,promise_binding.address,promise_binding.address+1,
                                    n['binding']['promise_layout']['alignment'],heap,frozenset(persistent))
            m.frame_runtime.reserve(self.layout);m.active_frame=self.layout
            m.allocations.append(header.address)
            failure=m.choice('coroutine-frame-allocation-failure',n)
            omission=m.choice('coroutine-frame-allocation-omission-overapproximation',n)
            allocate=self.layout.allocate_default(failure=failure,elided=omission,
                bad_alloc_tag=m.type_tag({'kind':'external-exception','cpp':'std::bad_alloc'}))
            # This is the actual get_return_object call, with the caller's
            # destination and real parameter/full-expression cleanup rules.
            old_temporaries=m.temporary_active;m.temporary_active=[]
            try:
                initialize_result,_=m.expression(n['caller_result']['initializer'])
                initialize_result=code('cleanup',initialize_result,seq(*reversed(m.temporary_active)))
            finally:m.temporary_active=old_temporaries
            # Completed caller-result cleanup belongs to factory return handling,
            # not to a later resume of the retained source body.
            m.result_cleanup_node=None
            continuation=SourceContinuation(m,self.slots)
            continuation.await_expression(n['initial'],before_resume=write(marker,lit(1)))
            continuation.region(n['body'],fallthrough=n['fallthrough'])
            if continuation.next_pc!=self.slots.final_pc:
                raise Unsupported('source continuation event census differs from actual PC table')
            def completed_object_cleanup():
                return code('cleanup',continuation.destruction(),SourceContinuation.cleanup(self.prefix_objects))
            final_code=self.final_await(n['final'],continuation,
                lambda:seq(write(lifecycle,lit(5)),code('cleanup',
                    completed_object_cleanup(),
                    seq(self.layout.release_default(),write(lifecycle,lit(6))))))
            # final_await calls auto_destroy only after all final objects have
            # joined the retained table; no callback body is a placeholder.
            object_cleanup=completed_object_cleanup()
            ended=seq(write(lifecycle,lit(4)),write(pc,lit(self.slots.final_pc)),
                      code('finish',2,cell(1),cell(3)))
            if m.handled_exception is None:
                raise Unsupported('source promise handler needs the actual dynamic exception context')
            invocation={'op':'evaluate','id':n['exception_handler']['id'],
                        'source':n['exception_handler']['source'],'type':{'kind':'void'},
                        'expression':n['exception_handler']}
            handler=m.handled_exception.handler(invocation)
            handler=code('recover',seq(handler,write(pc,lit(self.slots.final_pc)),write(lifecycle,lit(3))),ended)
            unwind=code('recover',code('cleanup',code('finish',2,cell(1),cell(3)),continuation.destruction()),handler)
            activation=code('recover',continuation.encoded_program(),code('branch',cell(marker),unwind,
                code('cleanup',code('finish',2,cell(1),cell(3)),object_cleanup)))
            activation=seq(activation,code('branch',both(equal(cell(lifecycle),lit(3)),
                equal(cell(pc),lit(self.slots.final_pc))),final_code,code('skip')))
            for item in continuation.objects:
                binding=m.environment.get(item.variable)
                if binding is None:raise Unsupported('retained source object lost its persistent environment')
                persistent.update(self.cells(binding,m))
            instance=m.frame_runtime.complete(self.layout,continuation=activation,destruction=object_cleanup,
                release=self.layout.release_default(),object_cells=frozenset(persistent))
            if not hasattr(m,'frame_factories'):m.frame_factories=[]
            m.frame_factories.append({'function':self.slots.function,'node':n['id'],
                'allocation_policy':self.policy,'scope':'development safety overapproximation; exact source refinement pending',
                'slots':vars(self.slots),'objects':[{'variable':v.variable,'address':v.address,'source':v.source,
                    'node':v.node,'cleanup_node':v.cleanup_node,'call_context':v.call_context}
                                                  for v in [*self.prefix_objects,*continuation.objects]],
                'events':continuation.metadata,'source_binding':n['binding']['fingerprint']})
            return seq(allocate,write(marker,lit(0)),copies,promise,initialize_result,
                write(lifecycle,lit(3)),write(pc,lit(0)),activation,code('finish',1,lit(0),lit(0)))
        finally:
            m.active,m.active_frame=previous_active,previous_frame
            m.result_cleanup_node=previous_cleanup
