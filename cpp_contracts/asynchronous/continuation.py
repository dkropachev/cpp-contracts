"""Compile typed source regions into persistent PC events and real cleanup Code.

The factory compiler supplies actual source parameter/promise bindings and frame
slots. This component does not allocate a frame, admit a source entry, invent a
callee body or return a theorem verdict.
"""
from dataclasses import dataclass

from cpp_contracts.lifetime.algebra import Unsupported,both,cell,code,equal,expr,lit,seq,write
from .frame_code import FrameSlots


@dataclass(frozen=True)
class RetainedObject:
    """One actual ordinary source declaration and its shared-reifier cleanup."""
    variable: str
    address: int
    record: bool
    destruction: tuple
    source: dict
    node: str | None = None
    cleanup_node: str | None = None
    call_context: dict | None = None

    def cleanup(self):
        # The generic constructor's completion flag remains set after destruction.
        # Actual state/storage decide whether this object still needs cleanup.
        complete=equal(cell(self.address),lit(2))if self.record else equal(cell(self.address+1),lit(1))
        return code('branch',both(complete,equal(cell(self.address+3),lit(1))),self.destruction,code('skip'))


class SourceContinuation:
    """Finite, source-linear region graph; ordinary source calls keep their rules.

    Every event executes only at its saved PC while running. Scope exit and
    co_return have the actual reverse completed-declaration cleanup. Await start
    and resume share one source object; all late argument/full-expression objects
    are retained. A caller must compose initial/final/factory exception rules
    before treating this as a complete coroutine execution.
    """
    def __init__(self,model,slots,*,entry_pc=0):
        if type(slots)is not FrameSlots or type(entry_pc)is not int or entry_pc<0:
            raise Unsupported('source continuation requires actual typed frame slots and entry PC')
        self.model,self.slots=model,slots
        self.next_pc=entry_pc
        self.events=[]
        self.objects=[]
        self.scopes=[]
        self.metadata=[]

    @staticmethod
    def cleanup(objects):
        result=code('skip')
        for value in reversed(objects):result=code('cleanup',result,value.cleanup())
        return result

    def _object(self,variable,destruction,node,*,binding=None,call_context=None):
        actual=self.model.environment.get(variable['id'])
        if binding is None:binding=actual
        if binding is None or binding is not actual or binding.type!=variable['type']:
            raise Unsupported('persistent source declaration lost its exact reifier binding')
        result=RetainedObject(variable['id'],binding.address,variable['type']['kind']=='record',
                              destruction,node['source'],node['id'],
                              node.get('cleanup',{}).get('id'),call_context)
        self.objects.append(result)
        return result

    def _event(self,node,body,*,phase,next_pc=None):
        current=self.next_pc;self.next_pc+=1
        if current>=self.slots.final_pc:
            raise Unsupported('actual source PC events exceed the reserved continuation table')
        destination=self.next_pc if next_pc is None else next_pc
        self.events.append(self.slots.step(current,destination,body))
        self.metadata.append({'pc':current,'next':destination,'node':node['id'],'source':node['source'],
                              'phase':phase})
        return current

    def ordinary(self,node):
        m=self.model;previous=m.active;m.active=[]
        try:
            action=m.statement(node)
            retained=list(m.active)
        finally:m.active=previous
        if retained:
            declaration=node
            while declaration['op']=='full-expression':declaration=declaration['body']
            if declaration['op']not in{'declare','construct'}or len(retained)!=1 or not self.scopes:
                raise Unsupported('persistent cleanup needs its exact direct source declaration/scope')
            self.scopes[-1].append(self._object(declaration['variable'],retained[0],declaration))
        self._event(node,action,phase='ordinary')

    def await_expression(self,node,*,before_resume=None):
        if node['op']!='full-expression'or node['body']['op']!='coro-await':
            raise Unsupported('persistent await must retain its whole source full-expression')
        await_=node['body'];m=self.model
        previous_active,previous_temporary=m.active,m.temporary_active
        m.active=[];m.temporary_active=[]
        temporaries=[]
        try:
            construction=m.statement(await_['construction'])
            if len(m.active)!=1:
                raise Unsupported('actual await needs exactly one ordinary awaiter construction')
            awaiter=self._object(await_['construction']['variable'],m.active[0],await_['construction'])
            calls=(await_['ready'],await_['suspend'],await_['resume'])
            with m.capture_temporary_objects() as captured:
                ready_action,ready=m.expression(calls[0])
                suspend_action,suspend=m.expression(calls[1])
                resume_action,_=m.expression(calls[2])
                for item in captured.matched(calls,m.temporary_active):
                    temporaries.append(self._object(item.node['variable'],item.destruction,item.node,
                        binding=item.binding,call_context=item.call_context))
        finally:
            m.active,m.temporary_active=previous_active,previous_temporary
        resumed=self.next_pc+1
        suspend_result=m.temporary(await_['suspend'])if await_['suspend']['type']['kind']=='bool'else None
        invocation=suspend_action if suspend_result is None else seq(suspend_action,write(suspend_result,suspend))
        suspension=seq(self.slots.suspend(resumed),self.slots.await_suspend(invocation,
            result_cell=suspend_result,continuation=resumed))
        # ready=true skips the entire suspension invocation and argument effects.
        start=seq(construction,ready_action,code('branch',ready,write(self.slots.pc,lit(resumed)),suspension))
        self._event(node,start,phase=await_['phase']+'/start',next_pc=resumed)
        cleanup=self.cleanup([awaiter,*temporaries])
        resume=code('cleanup',seq(before_resume or code('skip'),resume_action),cleanup)
        self._event(node,resume,phase=await_['phase']+'/resume')

    def region(self,node,*,fallthrough=None):
        if isinstance(node,list):
            if fallthrough is not None:
                raise Unsupported('implicit co_return needs the actual lexical body scope')
            for child in node:self.region(child)
        elif node['op']=='scope':
            self.scopes.append([])
            try:
                for child in node['statements']:self.region(child)
                cleanup=self.cleanup(self.scopes[-1])
                if fallthrough is None:
                    self._event(node,cleanup,phase='scope-exit')
                else:
                    invocation,_=self.model.expression(fallthrough)
                    self._event(fallthrough,seq(invocation,cleanup,
                        write(self.slots.pc,lit(self.slots.final_pc))),phase='implicit-co-return',
                        next_pc=self.slots.final_pc)
            finally:self.scopes.pop()
        elif node['op']=='full-expression'and node['body']['op']=='coro-await':
            self.await_expression(node)
        elif node['op']=='coro-return':
            action,_=self.model.expression(node['invocation'])
            active=[value for scope in self.scopes for value in scope]
            self._event(node,seq(action,self.cleanup(active),write(self.slots.pc,lit(self.slots.final_pc))),
                        phase='co-return',next_pc=self.slots.final_pc)
        else:self.ordinary(node)

    def encoded_program(self):
        return seq(*self.events)

    def destruction(self):
        return self.cleanup(self.objects)
