"""Independent original-IR traversal to executable finite-store Rattle.

This module never reads the serialized Code tree. Store allocation receipts are
compared after generation; they are not an interpreter or executable template.
"""
from dataclasses import dataclass
import copy
import re
from .algebra import Unsupported

@dataclass
class Storage:
    address: int
    type: dict
    fields: dict | None = None
    parent_address: int | None = None
    root_address: int | None = None
    field_path: tuple = ()
    projected: tuple = ()

class Emit:
    def __init__(self, ir, profile_id, function_id, contracts, *, loop_bounds=None, loop_invariants=()):
        profile=next(p for p in ir['profiles'] if p['id']==profile_id)
        self.functions={f['id']:f for f in [*profile['functions'],*profile.get('supporting_definitions',[]),*profile.get('native_supporting_definitions',[])]}
        self.root=self.functions[function_id]
        self.profile_id=profile_id
        self.root_bindings={}
        self.observations=[]
        self.contracts={(c['profile_id'],c['target_id']):c for c in contracts.get('contracts',[])}
        self.types={t['type_id']:t for t in contracts.get('types',[]) if t['profile_id']==profile_id}
        self.address=8; self.serial=0; self.lines=[]; self.environment={}; self.scopes=[]
        self.records=[]; self.allocations=[]; self.origins=[]; self.inputs=[]
        self.stack=[];self.sites=[]
        self.temporary_scopes=None;self.result_destination=None
        self.result_cleanup_node=None
        self.nrvo=None;self.branch_context=[]
        from .loops import admitted
        self.loop_policies=admitted(self.root,loop_bounds or {},loop_invariants)
        from .entry import describe
        self.entry_layout=describe(self.root['parameters'])
        if self.entry_layout is not None and self.loop_policies:
            raise Unsupported('borrowed loop invariants need an external-entry snapshot rule')
        self.entry_bindings={};self.parameter_inputs={}
        arguments=[]
        for p in self.root['parameters']:
            if p['type']['kind']=='reference':
                storage=self.import_borrowed(p);self.entry_bindings[p['id']]=storage;arguments.append(storage)
            else:
                self.scalar(p['type']);i=len(self.inputs);self.parameter_inputs[p['id']]=i
                self.inputs.append({'kind':'source-parameter','parameter':p['id'],'name':p['name'],'type':p['type']})
                arguments.append(f'(p{i} as u64)'if p['type']['kind']!='bool'else f'(if p{i} {{1u64}} else {{0u64}})')
        self.entry_lines=list(self.lines)
        self.frame_input=None
        if self.entry_layout is not None:
            self.frame_input=len(self.inputs)
            self.inputs.append({'kind':'frame-value','name':'$frame',
                'type':{'kind':'integer','bits':64,'signed':False,'cpp':'unsigned long'}})
            self.observation_input=len(self.inputs)
            self.inputs.append({'kind':'proof-observation-selector','type':{'kind':'bool'}})
        self.function(function_id,arguments,None)
        self.entry_analysis=None
        if self.entry_layout is not None:
            from .admissibility import analyze, target_relation
            self.entry_analysis=analyze(self.root,self.entry_layout,self.inputs)
            self.ordinary_complete_relation=target_relation(self.entry_analysis)

    def import_borrowed(self,parameter):
        from .entry import field_binding
        from .conversion_path import allocate
        node = {'id':parameter['id'],'source':parameter['source']}
        storage = self.reserve_record(parameter['type']['referent'], node)
        allocate(storage, node, self.fresh)
        for origin in self.origins:
            if origin['root_address']==storage.address:
                origin['entry_parameter']={'id':parameter['id'],'source':parameter['source']}
        for descriptor in self.entry_layout['objects']:
            value=field_binding(storage,descriptor['path'])
            common={'parameter':parameter['id'],'path':descriptor['path']}
            value_type=({'kind':'integer','bits':32,'signed':False,'cpp':'unsigned int'}
                        if descriptor['kind']=='record'else descriptor['type'])
            kinds=['entry-state'if descriptor['kind']=='record'else 'entry-value',
                   'entry-lifetime','entry-initialized','entry-storage']
            for offset,kind in enumerate(kinds):
                i=len(self.inputs)
                type_=value_type if offset==0 else {'kind':'bool','bits':1,'signed':False}
                self.inputs.append({'kind':kind,**common,'type':type_})
                source=f'(if p{i} {{1u64}} else {{0u64}})'if type_['kind']=='bool'else f'(p{i} as u64)'
                self.write(value.address+offset,source)
        return storage

    def observe_getter(self,node,*,entry=False):
        from .entry import getter_expression
        base=node.get('self')
        if not base or base.get('op')!='symbol' or node['arguments']:
            raise Unsupported('Rattle getter needs an exact imported receiver')
        parameter=next((p for p in self.root['parameters']if p['name']==base['name']),None)
        if parameter is None or parameter['id']not in self.entry_bindings:
            raise Unsupported('Rattle getter receiver is not its original reference')
        receiver=self.entry_bindings[parameter['id']]
        if base['type'].get('id')!=receiver.type['id']:
            raise Unsupported('Rattle model receiver canonical type differs')
        target=self.functions.get(node['dependency'])
        if target is None:raise Unsupported('Rattle getter source body absent')
        self.scalar(target['result_type'])
        # Repeated postconditions can share a getter execution only after
        # checking each occurrence's receiver, arguments and result type.
        from cpp_contracts.contracts.expressions import same
        if base['type'].get('kind') != 'record' or not same(node['type'], target['result_type']):
            raise Unsupported('getter observation has a different receiver or result type')
        key=(node['dependency'],entry)
        existing=next((o for o in self.observations if o['key']==key),None)
        if existing is not None:return existing
        expression=getter_expression(target,self.contracts.get((self.profile_id,target['id'])),receiver.type)
        previous=self.environment;self.environment={target['parameters'][0]['id']:receiver}
        try:
            holder=[]
            guard=self.capture(lambda:holder.append(self.expression(expression)))
            value=holder[0]
        finally:self.environment=previous
        body=self.capture(lambda:self.function(target['id'],[receiver],None))
        observation={'key':key,'target':target['id'],'entry':entry,'guard':guard,'value':value,
                     'body':body,'receiver':receiver.address,'expression_source':expression['source']}
        self.observations.append(observation)
        return observation

    def observe_contract(self,contract):
        # Traverse actual typed source predicates, never the source encoder's
        # observation plan/Code. Semantic operand order matches spec evaluation.
        def visit(node,entry=False):
            op=node['op']
            if op=='old':visit(node['value'],True)
            elif op=='model-call':self.observe_getter(node,entry=entry)
            elif op in {'to-math','unary!'}:visit(node['value'],entry)
            elif op=='conditional':
                for field in ('condition','then','otherwise'):visit(node[field],entry)
            elif 'left'in node and 'right'in node:
                visit(node['left'],entry);visit(node['right'],entry)
            elif op not in {'literal','symbol','field'}:
                raise Unsupported('Rattle predicate observation lacks a source rule: '+op)
        for clause in contract['predicates']['requires']:visit(clause,True)
        for clause in contract['predicates']['ensures']:visit(clause)

    @staticmethod
    def scalar(t):
        if t['kind']=='bool' or (t['kind']=='integer' and not t['signed'] and t['bits']in{32,64}):return
        raise Unsupported('Rattle lifetime boundary needs unsigned32/64 or bool')

    def fresh(self,t,node,fields=False,*,parent=None,field=None, projection_step=None):
        path = ()
        if parent:
            step = projection_step or dict(record_type_id=parent.type['id'], record_usr=parent.type['usr'],
                                           field_usr=field['usr'], source=field['source'])
            path = parent.field_path + (step,)
        s=Storage(self.address,t,{} if fields else None,parent.address if parent else None,
                  parent.root_address if parent else self.address,path);self.address+=4
        self.origins.append({'address':s.address,'type':t,'node':node['id'] if node else None,
            'source':node['source'] if node else None,'call_context':{'functions':list(self.stack),'sites':list(self.sites)},
            'parent_address':s.parent_address,'root_address':s.root_address,'field_path':list(path)})
        if self.branch_context:self.origins[-1]['branch_context']=copy.deepcopy(self.branch_context)
        return s

    def reserve_record(self,t,node,*,parent=None,field=None):
        record=self.fresh(t,node,True,parent=parent,field=field);self.records.append(record)
        for descriptor in t['fields']:
            record.fields[descriptor['name']]=(self.reserve_record(descriptor['type'],node,parent=record,field=descriptor)
                if descriptor['type']['kind']=='record'else self.fresh(descriptor['type'],node,parent=record,field=descriptor))
        return record

    @staticmethod
    def members(record):
        for field in record.fields.values():
            yield field
            if field.fields is not None:yield from Emit.members(field)

    def temporary(self,node):return self.fresh({'kind':'integer','bits':64,'signed':False,'cpp':'unsigned long'},node).address
    def name(self):self.serial+=1;return 'saved'+str(self.serial)
    def line(self,s):self.lines.append(s)
    def capture(self,action):
        previous=self.lines;self.lines=[]
        try:action();return '\n'.join(self.lines)
        finally:self.lines=previous
    def guarded(self,text):
        if text:self.line('if m0 == 0u64 {\n'+text+'\n}')
    def write(self,address,value):
        if type(address)is int:self.guarded(f'm{address} = {value};')
        else:self.guarded('__WRITE('+address+'|'+value+')__')
    def read(self,address):
        return 'm'+str(address) if type(address)is int else '__READ('+address+')__'
    def require(self,condition,status=4):self.guarded(f'if !({condition}) {{m0 = {status}u64;}}')
    def branch(self,condition,yes,no=lambda:None):
        first=self.capture(yes);second=self.capture(no)
        self.guarded(f'if {condition} {{\n{first}\n}} else {{\n{second}\n}}')
    def reserve(self,s,*,alive=0,initialized=0,value='0u64'):
        for i,v in enumerate([value,f'{alive}u64',f'{initialized}u64','1u64']):self.write(s.address+i,v)
    def end(self,s):self.write(s.address+1,'0u64');self.write(s.address+3,'0u64')
    def finish(self,status,value='0u64',tag='0u64'):
        self.guarded(f'let value = {value}; let tag = {tag}; m0 = {status}u64; m1 = value; m3 = tag;')
    def cleanup(self,text):
        saved=self.name()
        self.line('if m0 <= 2u64 {\n'+f'let {saved} = (m0,m1,m2,m3); m0 = 0u64;\n'+text+'\n'+
            f'if m0 == 0u64 {{m0={saved}.0;m1={saved}.1;m2={saved}.2;m3={saved}.3;}} else if {saved}.0 == 2u64 && m0 == 2u64 {{m0=3u64;}}\n'+'}')
    def protect_return_cleanup(self,text):
        if self.result_cleanup_node is None:return text
        destroy=self.capture(lambda:self.expression(self.result_cleanup_node))
        def repair():
            self.finish(2,'m1','m3');self.cleanup(destroy)
        repaired=self.capture(repair)
        completed=f'm{self.result_destination.address} == 2u64'
        if self.nrvo and self.nrvo['alternative']=='elide':completed+=f' && m{self.nrvo["returned"]} != 0u64'
        return text+f'\nif m0 == 2u64 && {completed} {{\nm0=0u64;\n'+repaired+'\n}'
    def checked(self):self.guarded('__CHECKPOINT__')
    def access(self,address,initialized=True):
        def at(i):return self.read(address+i if type(address)is int else f'({address}).wrapping_add({i}u64)')
        self.require(f'{at(1)} != 0u64 && {at(3)} != 0u64'+(f' && {at(2)} != 0u64'if initialized else''))
    def pointer_value(self,value):
        storage=self.read(f'({value}).wrapping_add(3u64)')
        self.require(f'{value} == 0u64 || {storage} != 0u64',6)
    def record(self,n,*,unstarted=False):
        if n['op']=='record-result':r=self.result_destination
        elif n['op']=='builtin-record-alias':r=self.record(n['argument'])
        elif n['op']=='record-alias-call':
            invocation=n['invocation'];r=self.record(invocation['arguments'][0]);destination=self.temporary(n)
            body=self.capture(lambda:self.function(invocation['target'],[r],invocation))
            self.guarded(body+f'\nif m0 == 1u64 {{m0=0u64;m{destination}=m1;}} else if m0 == 0u64 {{m{destination}=0u64;}}')
            self.require(f'm{destination} == {r.address}u64')
        elif n['op']in{'materialize-record','record-argument'}:
            if self.temporary_scopes is None:raise Unsupported('Rattle temporary lacks full-expression cleanup')
            previous=self.scopes;self.scopes=self.temporary_scopes
            try:
                self.statement({'op':'construct','id':n['id'],'source':n['source'],
                    'variable':n['variable'],'invocation':n['initializer'],'cleanup':n['cleanup']})
                r=self.environment[n['variable']['id']]
                if n['op']=='record-argument':
                    r.parameter=n['parameter'];r.parameter_variable=n['variable']['id'];r.parameter_cleanup=n['cleanup']
                    r.parameter_late=self.choice('parameter-destruction-at-full-expression',n)
                    r.parameter_entered=self.temporary(n);self.write(r.parameter_entered,'0u64')
                    cleanup=self.temporary_scopes[-1]
                    self.temporary_scopes[-1]=self.capture(lambda:self.branch(
                        f'{r.parameter_late} != 0u64 || m{r.parameter_entered} == 0u64',lambda:self.guarded(cleanup)))
            finally:self.scopes=previous
        elif n['op']=='subobject-reference':r=self.record(n['receiver']).fields[n['name']]
        elif n['op']=='record-reference':r=self.environment[n['variable']]
        else:raise Unsupported('Rattle receiver needs a static source record')
        if r.fields is None:raise Unsupported('Rattle receiver lacks record storage')
        state='true'if unstarted else f'(m{r.address} == 1u64 || m{r.address} == 2u64 || m{r.address} == 3u64)'
        self.require(f'{state} && m{r.address+3} != 0u64')
        return r
    def place(self,n):
        if n['op']=='variable':return self.environment[n['variable']].address
        if n['op']=='field':return self.record(n['receiver']).fields[n['name']].address
        if n['op']=='deref':
            p=self.expression(n['pointer']);self.require(f'{p} != 0u64 && {self.read(f"({p}).wrapping_add(3u64)")} != 0u64');return p
        raise Unsupported('Rattle place rule missing: '+n['op'])
    def choice(self,kind,n):
        i=len(self.inputs);self.inputs.append({'kind':kind,'node':n['id'],'source':n['source'],'type':{'kind':'bool'},'call_context':{'functions':list(self.stack),'sites':list(self.sites)}})
        if self.branch_context:self.inputs[-1]['branch_context']=copy.deepcopy(self.branch_context)
        return f'p{i}'
    def tag(self,t):
        import json
        key=json.dumps(t,sort_keys=True)
        if not hasattr(self,'tags'):self.tags={}
        if key not in self.tags:self.tags[key]=len(self.tags)+1
        return self.tags[key]
    def expression(self,n):
        op=n['op']
        if op == "borrowed-conversion-read":
            root = self.environment[n["variable"]]
            for record in (root, *root.projected[:-1]):
                addr = record.address
                self.require(f"m{addr} == 2u64")
                self.access(addr)
            address = root.projected[-1].address
            self.access(address)
            return self.read(address)
        if op in{'materialize-record','record-argument','record-alias-call','builtin-record-alias'}:return str(self.record(n).address)+'u64'
        if op=='aggregate-initialize':
            r=self.record(n['receiver'],unstarted=True);self.require(f'm{r.address} == 1u64');return '0u64'
        if op=='trivial-copy':
            destination=self.record(n['receiver'],unstarted=True);source=self.record(n['value'])
            self.require(f'm{destination.address} == 1u64')
            for name,field in destination.fields.items():
                other=source.fields[name];self.access(other.address)
                self.write(field.address,self.read(other.address));self.write(field.address+1,'1u64');self.write(field.address+2,'1u64')
            return '0u64'
        if op=='record-initializer':
            r=self.record(n['receiver'],unstarted=True);self.require(f'm{r.address} == 1u64')
            invocation=n['invocation']
            if n['mode'] in {'constructor','aggregate','trivial-copy'}:
                self.expression(invocation)
                self.write(r.address,'2u64');self.write(r.address+1,'1u64');self.write(r.address+2,'1u64');self.checked()
            else:
                args=[]
                for argument in invocation['arguments']:
                    if argument['type']['kind']=='record':args.append(self.record(argument))
                    else:
                        v=self.expression(argument);a=self.temporary(argument);self.write(a,v);args.append(self.read(a))
                a=self.temporary(invocation)
                body=self.capture(lambda:self.function(invocation['target'],args,invocation,result_destination=r))
                self.guarded(body+f'\nif m0 == 1u64 {{m0=0u64;m{a}=m1;}} else if m0 == 0u64 {{m{a}=0u64;}}')
                self.require(f'm{r.address} == 2u64')
            return '0u64'
        if op=='literal':
            if n['value'] is not None and (not isinstance(n['value'],int) or n['value']<0):raise Unsupported('Rattle negative/nonintegral literal')
            return str(int(n['value'] or 0))+'u64'
        if op=='discard':
            if n['place'] is not None:self.place(n['place'])
            else:self.expression(n['expression'])
            return '0u64'
        if op=='load':a=self.place(n['place']);self.access(a);return self.read(a)
        if op=='address':
            a=self.place(n['place']);return str(a)+'u64'if type(a)is int else a
        if op=='convert':
            v=self.expression(n['value']);rule=n['rule']
            if rule in {'nonnull','nonzero'}:
                if rule=='nonnull':self.pointer_value(v)
                return f'(if {v} != 0u64 {{1u64}} else {{0u64}})'
            if rule=='null-pointer':return '0u64'
            if rule=='congruent-modulo-destination-width':
                self.scalar(n['type']);bits=n['type']['bits'];return v if bits==64 else f'(({v}) & {2**bits-1}u64)'
            raise Unsupported('Rattle conversion needs a checked rule')
        if op=='binary':
            if n['requires']:raise Unsupported('Rattle guarded arithmetic needs another rule')
            left=self.expression(n['left']);operator=n['operator']
            if operator in {'&&','||'}:
                # Allocate in the same source evaluation order as the V reifier.
                previous=self.lines;self.lines=[]
                try:right=self.expression(n['right']);right_lines='\n'.join(self.lines)
                finally:self.lines=previous
                a=self.temporary(n)
                condition=f'{left} != 0u64'if operator=='&&'else f'{left} == 0u64'
                yes=right_lines+'\n'+self.capture(lambda:self.write(a,f'(if {right} != 0u64 {{1u64}} else {{0u64}})'))
                no=self.capture(lambda:self.write(a,'0u64'if operator=='&&'else'1u64'))
                self.guarded(f'if {condition} {{\n{yes}\n}} else {{\n{no}\n}}');return self.read(a)
            right=self.expression(n['right'])
            if operator==',':return right
            for node,value in [(n['left'],left),(n['right'],right)]:
                if node['type']['kind']in{'pointer','null'}:self.pointer_value(value)
            if operator in {'+','-','*'}:
                self.scalar(n['type']);value=f'({left}).'+{'+':'wrapping_add','-':'wrapping_sub','*':'wrapping_mul'}[operator]+f'({right})'
                return value if n['type']['bits']==64 else f'(({value}) & {2**n["type"]["bits"]-1}u64)'
            if operator in {'==','!=','<','<=','>','>='}:return f'(if {left} {operator} {right} {{1u64}} else {{0u64}})'
            raise Unsupported('Rattle binary rule missing')
        if op=='unary'and n['operator']=='!'and not n['requires']:
            v=self.expression(n['operand']);return f'(if {v} == 0u64 {{1u64}} else {{0u64}})'
        if op=='assign':
            if n['operator']!='=':raise Unsupported('Rattle compound assignment needs promotions')
            v=self.expression(n['value']);a=self.temporary(n);self.write(a,v);p=self.place(n['place']);self.access(p,False);self.write(p,self.read(a));self.write(p+2 if type(p)is int else f'({p}).wrapping_add(2u64)','1u64');return self.read(a)
        if op=='conditional':
            c=self.expression(n['condition']);previous=self.lines;self.lines=[]
            try:t=self.expression(n['then']);tl='\n'.join(self.lines);self.lines=[];e=self.expression(n['else']);el='\n'.join(self.lines)
            finally:self.lines=previous
            a=self.temporary(n);yes=tl+'\n'+self.capture(lambda:self.write(a,t));no=el+'\n'+self.capture(lambda:self.write(a,e));self.guarded(f'if {c} != 0u64 {{\n{yes}\n}} else {{\n{no}\n}}');return self.read(a)
        if op=='call':
            if n['type']['kind']=='record':raise Unsupported('Rattle record call requires caller-owned result destination')
            args=[]
            for argument in n['arguments']:
                if argument['type']['kind']=='record':args.append(self.record(argument))
                else:
                    v=self.expression(argument);a=self.temporary(argument);self.write(a,v);args.append(self.read(a))
            a=self.temporary(n);body=self.capture(lambda:self.function(n['target'],args,n))
            self.guarded(body+f'\nif m0 == 1u64 {{m0=0u64;m{a}=m1;}} else if m0 == 0u64 {{m{a}=0u64;}}')
            return self.read(a)
        if op=='allocate':
            if n['initializer']is None:raise Unsupported('uninitialized allocation has no Rattle rule')
            self.scalar(n['allocated_type']);s=self.fresh(n['allocated_type'],n);self.allocations.append(s.address);a=self.temporary(n);failure=self.choice('allocation-failure',n)
            previous=self.lines;self.lines=[]
            try:v=self.expression(n['initializer']);self.write(s.address,v);self.write(s.address+1,'1u64');self.write(s.address+2,'1u64');self.write(a,str(s.address)+'u64');init='\n'.join(self.lines)
            finally:self.lines=previous
            def success():
                self.reserve(s);self.guarded(init);self.cleanup(self.capture(lambda:self.branch(f'm{s.address+1} == 0u64',lambda:self.write(s.address+3,'0u64'))))
            # Exception tag assignment follows source expression traversal order.
            tag=self.tag({'kind':'external-exception','cpp':'std::bad_alloc'})
            self.branch(f'{failure} != 0u64',lambda:self.finish(2,tag=str(tag)+'u64'),success);return self.read(a)
        if op=='deallocate':
            p=self.expression(n['pointer'])
            def release():
                self.guarded('__ALLOCATED('+p+')__');self.access(p,False);self.write(f'({p}).wrapping_add(1u64)','0u64');self.write(f'({p}).wrapping_add(3u64)','0u64')
            self.branch(f'{p} != 0u64',release);return '0u64'
        if op=='throw':
            v=self.expression(n['value']);failure=self.choice('exception-storage-failure',n);tag=self.tag(n['exception_type'])
            self.branch(f'{failure} != 0u64',lambda:self.finish(3),lambda:self.finish(2,v,str(tag)+'u64'));return '0u64'
        if op=='destroy':
            r=self.record(n['receiver']);previous=self.lines;self.lines=[]
            try:
                if n['invocation'] is not None:self.expression(n['invocation'])
                invocation='\n'.join(self.lines)
            finally:self.lines=previous
            self.require(f'm{r.address} == 2u64');self.write(r.address,'3u64');self.write(r.address+1,'0u64');self.guarded(invocation)
            def end():
                for field in reversed(list(r.fields.values())):self.write(field.address+1,'0u64')
                self.write(r.address,'4u64')
            self.cleanup(self.capture(end));return '0u64'
        from .subobjects import SUBOBJECT_OPS, emit_expression as emit_subobject_expr
        if op in SUBOBJECT_OPS:
            return emit_subobject_expr(self, n)
        from .intrusive import INTRUSIVE_OPS, emit_expression as emit_intrusive_expr
        if op in INTRUSIVE_OPS:
            return emit_intrusive_expr(self, n)
        from .dispatch import DISPATCH_OPS, emit_expression as emit_dispatch_expr
        if op in DISPATCH_OPS:
            return emit_dispatch_expr(self, n)
        raise Unsupported('Rattle expression rule missing: '+op)

    def statement(self,n):
        if n is None:return
        if isinstance(n,list):
            for child in n:self.statement(child)
            return
        op=n['op']
        if op in{'defaulted-body','nrvo-body','native-lifecycle-body','borrowed-entry-boundary','template-specialization-boundary','unwinding-boundary'}:self.statement(n['body'])
        elif op=='nrvo-return':
            if self.nrvo is None:raise Unsupported('Rattle NRVO return lacks its alternative context')
            r=self.result_destination
            if self.nrvo['alternative']=='elide':
                if self.environment[n['candidate']]is not r:raise Unsupported('Rattle NRVO candidate differs from caller storage')
                self.require(f'm{r.address} == 2u64');self.write(self.nrvo['returned'],'1u64')
            else:
                self.expression(n['copy']);self.write(r.address,'2u64');self.write(r.address+1,'1u64');self.write(r.address+2,'1u64')
            self.checked();self.finish(1,'0u64')
        elif op=='full-expression':
            previous=self.temporary_scopes;self.temporary_scopes=[]
            try:
                self.statement(n['body'])
                for cleanup in reversed(self.temporary_scopes):self.cleanup(self.protect_return_cleanup(cleanup))
            finally:self.temporary_scopes=previous
        elif op=='record-return':
            if self.result_destination is None:raise Unsupported('Rattle record return lacks caller destination')
            self.expression(n['initializer']);self.checked();self.finish(1,'0u64')
        elif op=='scope':
            previous=self.scopes;self.scopes=[]
            for s in n['statements']:self.guarded(self.capture(lambda s=s:self.statement(s)))
            destructors=self.scopes;self.scopes=previous
            for destructor in reversed(destructors):self.cleanup(self.protect_return_cleanup(destructor))
        elif op=='declare':
            v=n['variable']
            if v['type']['kind']!='pointer':self.scalar(v['type'])
            s=self.fresh(v['type'],n);self.environment[v['id']]=s
            previous=self.lines;self.lines=[]
            try:
                if n['initializer']is None:raise Unsupported('uninitialized Rattle local needs wider semantics')
                value=self.expression(n['initializer']);pre='\n'.join(self.lines)
            finally:self.lines=previous
            self.scopes.append(self.capture(lambda:self.end(s)));self.reserve(s);self.guarded(pre);self.write(s.address,value);self.write(s.address+1,'1u64');self.write(s.address+2,'1u64')
        elif op=='construct':
            v=n['variable'];elided=self.nrvo and self.nrvo['alternative']=='elide'and self.nrvo['candidate']==v['id']
            r=self.result_destination if elided else self.reserve_record(v['type'],n);self.environment[v['id']]=r
            invocation=self.capture(lambda:self.expression(n['invocation']));destructor=self.capture(lambda:self.expression(n['cleanup']))
            def release():
                for f in self.members(r):self.write(f.address+3,'0u64')
                self.write(r.address+3,'0u64')
            releases=''if elided else self.capture(release)
            def cleanup():
                def destroy():self.guarded(destructor);self.cleanup(releases)
                self.branch(f'm{r.address+2} == 1u64',destroy)
            cleanup_text=self.capture(cleanup)
            if elided:
                candidate_cleanup=cleanup_text
                cleanup_text=self.capture(lambda:self.branch(f'm{self.nrvo["returned"]} == 0u64',lambda:self.guarded(candidate_cleanup)))
            self.scopes.append(cleanup_text)
            if elided:self.require(f'm{r.address} == 1u64')
            else:
                self.reserve(r,value='1u64')
                for f in self.members(r):self.reserve(f)
            if n['invocation']['op']=='record-initializer':
                success=self.temporary(n);self.write(success,'0u64')
                self.guarded(invocation);self.write(r.address,'2u64');self.write(r.address+1,'1u64');self.write(r.address+2,'1u64');self.write(success,'1u64');self.checked()
                def failed_result():
                    self.branch(f'm{r.address} == 2u64',lambda:self.guarded(destructor))
                    def release_failed():
                        for field in self.members(r):
                            self.write(field.address+1,'0u64')
                            if not elided:self.write(field.address+3,'0u64')
                        if not elided:self.write(r.address+3,'0u64')
                        self.write(r.address,'4u64');self.write(r.address+2,'0u64')
                    self.cleanup(self.capture(release_failed))
                self.cleanup(self.capture(lambda:self.branch(f'm{success} == 0u64',failed_result)))
                return
            self.guarded(invocation);self.write(r.address,'2u64');self.write(r.address+1,'1u64');self.write(r.address+2,'1u64');self.checked()
            def failed():
                for f in self.members(r):
                    self.write(f.address+1,'0u64')
                    if not elided:self.write(f.address+3,'0u64')
                if not elided:self.write(r.address+3,'0u64')
                self.write(r.address,'4u64')
            self.cleanup(self.capture(lambda:self.branch(f'm{r.address} != 2u64',failed)))
        elif op=='construct-subobject':
            r=self.record(n['receiver'],unstarted=True)
            invocation=self.capture(lambda:self.expression(n['invocation']))
            self.require(f'm{r.address} == 0u64');self.write(r.address,'1u64');self.guarded(invocation)
            self.write(r.address,'2u64');self.write(r.address+1,'1u64');self.write(r.address+2,'1u64');self.checked()
            def failed():
                for field in self.members(r):self.write(field.address+1,'0u64')
                self.write(r.address,'4u64')
            self.cleanup(self.capture(lambda:self.branch(f'm{r.address} != 2u64',failed)))
        elif op in {'constructor-body','destructor-body'}:
            body=self.capture(lambda:self.statement(n['body']))
            def cleanups():
                for destruction in n['cleanups']:
                    def selected(destruction=destruction):
                        if op=='constructor-body':
                            r=self.record(destruction['receiver'],unstarted=True)
                            self.branch(f'm{r.address+2} == 1u64',lambda:self.expression(destruction))
                        else:self.expression(destruction)
                    self.cleanup(self.capture(selected))
            cleanup=self.capture(cleanups)
            if op=='destructor-body':self.guarded(body);self.cleanup(cleanup)
            else:
                result=self.temporary(n);success=self.temporary(n)
                self.write(success,'0u64')
                self.guarded(body+f'\nif m0 == 1u64 {{m0=0u64;m{result}=m1;}} else if m0 == 0u64 {{m{result}=0u64;}}')
                self.write(success,'1u64')
                self.cleanup(self.capture(lambda:self.branch(f'm{success} == 0u64',lambda:self.guarded(cleanup))))
        elif op=='initialize-field':
            if n['value']is None:raise Unsupported('uninitialized Rattle field needs wider semantics')
            a=self.place(n['field']);value=self.expression(n['value']);self.write(a,value);self.write(a+1,'1u64');self.write(a+2,'1u64')
        elif op=='evaluate':self.expression(n['expression'])
        elif op=='return':
            value=self.expression(n['value'])if n['value']is not None else'0u64';self.checked();self.finish(1,value)
        elif op=='record-reference-return':
            r=self.record(n['receiver']);self.checked();self.finish(1,f'{r.address}u64')
        elif op=='if':
            value=self.expression(n['condition']);self.branch(f'{value} != 0u64',lambda:self.statement(n['then']),lambda:self.statement(n['else']))
        elif op=='while':
            if len(self.stack)!=1 or n['id']not in self.loop_policies:
                raise Unsupported('Rattle callee loop needs another entry-state induction rule')
            policy=self.loop_policies[n['id']];condition=[]
            def header():
                for invariant in policy['predicates']:
                    self.require(f'{self.scalar_policy(invariant)} != 0u64',status=5)
                condition.append(self.expression(n['condition']))
            pre=self.capture(header);body=self.capture(lambda:self.statement(n['body']))
            def expand(bound):
                iteration='m0 = 7u64;' if bound==0 else body+'\nif m0 == 0u64 {\n'+expand(bound-1)+'\n}'
                return pre+'\nif m0 == 0u64 {\nif '+condition[0]+' != 0u64 {\n'+iteration+'\n}\n}'
            self.guarded(expand(policy['bound']))
        elif op=='try':
            self.statement(n['body']);clauses=[]
            for clause in reversed(n['handlers']):
                previous=dict(self.environment)
                def handler():
                    var=clause['variable']
                    if var is not None:
                        self.scalar(var['type']);s=self.fresh(var['type'],clause);self.environment[var['id']]=s;self.reserve(s,alive=1,initialized=1);self.write(s.address,'m1')
                    self.statement(clause['body'])
                    if var is not None:self.cleanup(self.capture(lambda:self.end(s)))
                body=self.capture(handler);self.environment=previous
                tag=None if clause['exception_type']is None else self.tag(clause['exception_type']);clauses.append((tag,body))
            handler='m0=2u64;'
            for tag,body in clauses:
                handler=body if tag is None else f'if m3 == {tag}u64 {{\n{body}\n}} else {{\n{handler}\n}}'
            self.line('if m0 == 2u64 {\nm0=0u64;\n'+handler+'\n}')
        elif op!='nop':
            from .subobjects import SUBOBJECT_OPS, emit_statement as emit_subobject_stmt
            if op in SUBOBJECT_OPS:
                emit_subobject_stmt(self, n)
                return
            from .intrusive import INTRUSIVE_OPS, emit_statement as emit_intrusive_stmt
            if op in INTRUSIVE_OPS:
                emit_intrusive_stmt(self, n)
                return
            raise Unsupported('Rattle statement rule missing: '+op)

    def function(self,identity,arguments,node,*,result_destination=None,nrvo_alternative=None):
        f=self.functions[identity]
        if f['closure_status']!='extracted' or identity in self.stack:raise Unsupported('Rattle callee closure incomplete/recursive')
        if len(arguments)!=len(f['parameters']):raise Unsupported('Rattle callee arguments differ')
        if f['body']['op']=='nrvo-body'and nrvo_alternative is None:
            self.stack.append(identity);self.sites.append(node['id']if node else None)
            try:choice=self.choice('optional-nrvo-elision',f['body'])
            finally:self.stack.pop();self.sites.pop()
            previous_branch=self.branch_context
            def alternative(kind):
                self.branch_context=previous_branch+[{'kind':'nrvo','function_id':identity,'node':f['body']['id'],'alternative':kind}]
                try:self.function(identity,arguments,node,result_destination=result_destination,nrvo_alternative=kind)
                finally:self.branch_context=previous_branch
            self.branch(f'{choice} != 0u64',lambda:alternative('elide'),lambda:alternative('copy'))
            return
        self.stack.append(identity);self.sites.append(node['id']if node else None)
        previous_result=self.result_destination;self.result_destination=result_destination
        previous_cleanup=self.result_cleanup_node;self.result_cleanup_node=None
        previous_nrvo=self.nrvo;self.nrvo=None
        previous_subobject_slots=self.__dict__.get('_subobject_slots')
        previous_intrusive_state=self.__dict__.get('_intrusive_state')
        self._subobject_slots={}
        self._intrusive_state={'lists':{},'hooks':{}}
        if f['result_type']['kind']=='record'and(result_destination is None or result_destination.type!=f['result_type']):
            raise Unsupported('Rattle record callee requires an exact caller-owned result destination')
        if result_destination is not None:
            from cpp_contracts.ir.schema import walk_nodes
            returns=[item for item in walk_nodes(f['body'])if item['op']in{'record-return','nrvo-return'}]
            if len(returns)!=1:raise Unsupported('Rattle record callee needs one source-bound return cleanup')
            self.result_cleanup_node=returns[0]['cleanup']
        previous,scopes=self.environment,self.scopes;self.environment={};self.scopes=[];parameters=[]
        try:
            if nrvo_alternative is not None:
                self.nrvo={'alternative':nrvo_alternative,'candidate':f['body']['candidate']['id'],
                           'returned':self.temporary(f['body'])}
                self.write(self.nrvo['returned'],'0u64')
            for index,(p,v)in enumerate(zip(f['parameters'],arguments)):
                if p['type']['kind']=='record':
                    if (not isinstance(v,Storage) or getattr(v,'parameter',None)!={
                            'function_id':identity,'index':index,'source':p['source']}or v.type!=p['type']):
                        raise Unsupported('Rattle by-value parameter lacks its constructed argument object')
                    self.environment[p['id']]=v;self.environment[v.parameter_variable]=v
                    self.write(v.parameter_entered,'1u64')
                    destructor=self.capture(lambda:self.expression(v.parameter_cleanup))
                    def release(v=v):
                        for field in self.members(v):self.write(field.address+3,'0u64')
                        self.write(v.address+3,'0u64')
                    releases=self.capture(release)
                    early=destructor+'\n'+self.capture(lambda:self.cleanup(releases))
                    protected=self.protect_return_cleanup(early)
                    parameters.append(self.capture(lambda:self.branch(f'{v.parameter_late} == 0u64',lambda:self.guarded(protected))))
                elif p['type']['kind']=='reference':
                    if not isinstance(v,Storage):raise Unsupported('Rattle record argument lacks storage')
                    self.environment[p['id']]=v
                else:
                    if p['type']['kind']!='pointer':self.scalar(p['type'])
                    s=self.fresh(p['type'],node);self.origins[-1]['parameter']={'function_id':identity,'parameter_id':p['id'],'index':index,'source':p['source']};self.environment[p['id']]=s;self.reserve(s,alive=1,initialized=1,value=v);parameters.append(s)
            if identity==self.root['id']:self.root_bindings=dict(self.environment)
            from .subobjects import preallocate_placement_emit
            preallocate_placement_emit(self,f['body'])
            self.statement(f['body'])
            if f['result_type']['kind']!='void':self.require('false')
            def exit():
                self.checked()
                for s in reversed(parameters):
                    if isinstance(s,str):self.cleanup(s)
                    else:self.end(s)
            self.cleanup(self.capture(exit))
            if f['noexcept']:self.line('if m0 == 2u64 {m0=3u64;}')
        finally:
            self.environment,self.scopes=previous,scopes;self.result_destination=previous_result;self.result_cleanup_node=previous_cleanup;self.nrvo=previous_nrvo
            if previous_subobject_slots is None:self.__dict__.pop('_subobject_slots',None)
            else:self._subobject_slots=previous_subobject_slots
            if previous_intrusive_state is None:self.__dict__.pop('_intrusive_state',None)
            else:self._intrusive_state=previous_intrusive_state
            self.stack.pop();self.sites.pop()

    def scalar_policy(self,n,*,entry=False):
        op=n['op']
        if op=='literal'and isinstance(n['value'],(int,bool))and n['value']>=0:return str(int(n['value']))+'u64'
        if op=='symbol':
            for index,parameter in enumerate(self.root['parameters']):
                if parameter['name']==n['name']:
                    if entry:return f'(if p{index} {{1u64}} else {{0u64}})' if parameter['type']['kind']=='bool' else f'(p{index} as u64)'
                    return self.read(self.environment[parameter['id']].address)
        if op=='old':return self.scalar_policy(n['value'],entry=True)
        if op=='to-math':return self.scalar_policy(n['value'],entry=entry)
        if op=='unary!':return f'(if {self.scalar_policy(n["value"],entry=entry)} == 0u64 {{1u64}} else {{0u64}})'
        if 'left'in n and'right'in n:
            left=self.scalar_policy(n['left'],entry=entry);right=self.scalar_policy(n['right'],entry=entry)
            if op in {'==','!=','<','>','<=','>='}:test=f'{left} {op} {right}'
            elif op in {'&&','||'}:test=f'({left} != 0u64) {op} ({right} != 0u64)'
            else:raise Unsupported('Rattle scalar invariant needs a checked predicate rule')
            return f'(if {test} {{1u64}} else {{0u64}})'
        raise Unsupported('Rattle loop invariant needs a checked scalar rule: '+op)

    def policy(self,n,r):
        op=n['op']
        if op=='literal'and isinstance(n['value'],(int,bool))and n['value']>=0:return str(int(n['value']))+'u64'
        if op=='to-math':return self.policy(n['value'],r)
        if op=='field'and n['base'].get('name')=='self'and n['base']['type']['id']==r.type['id']:
            return self.read(r.fields[n['name']].address)
        if op=='unary!':return f'(if {self.policy(n["value"],r)} == 0u64 {{1u64}} else {{0u64}})'
        if 'left'in n and'right'in n:
            l=self.policy(n['left'],r);v=self.policy(n['right'],r)
            if op in {'==','!=','<','>','<=','>='}:condition=f'{l} {op} {v}'
            elif op in {'&&','||'}:condition=f'({l} != 0u64) {op} ({v} != 0u64)'
            else:raise Unsupported('Rattle type predicate needs arithmetic rule')
            return f'(if {condition} {{1u64}} else {{0u64}})'
        raise Unsupported('Rattle type predicate needs a source rule: '+op)

    def checkpoint(self):
        conditions=[];owners=[]
        for r in self.records:
            policy=self.types.get(r.type['id'])
            if policy is None:continue
            if policy['usr']!=r.type['usr']:raise Unsupported('Rattle type policy canonical mismatch')
            active=f'm{r.address} == 2u64'
            for n in policy['predicates']['invariant']:
                conditions.append(f'!({active}) || ({self.policy(n,r)} != 0u64)')
                def fields(n):
                    if isinstance(n,dict):
                        if n.get('op')=='field':yield n['name']
                        for v in n.values():yield from fields(v)
                    elif isinstance(n,list):
                        for v in n:yield from fields(v)
                for name in set(fields(n)):
                    a=r.fields[name].address;conditions.append(f'!({active}) || (m{a+1} != 0u64 && m{a+2} != 0u64 && m{a+3} != 0u64)')
            for n in policy['predicates']['ghost']:
                if n['op']!='owns'or len(n['arguments'])!=1:raise Unsupported('Rattle ownership policy needs a scalar pointer field')
                field=n['arguments'][0]
                if field.get('op')!='field'or field['type']['kind']!='pointer'or field['base'].get('name')!='self'or field['base']['type']['id']!=r.type['id']:raise Unsupported('Rattle ownership field mismatch')
                a=r.fields[field['name']].address;p=f'm{a}';valid=' || '.join(f'{p} == {v}u64'for v in self.allocations)or'false'
                conditions.append(f'!({active}) || (m{a+1} != 0u64 && m{a+2} != 0u64 && m{a+3} != 0u64)')
                conditions.append(f'!({active}) || ({p} == 0u64 || (({valid}) && {self.read(f"({p}).wrapping_add(1u64)")} != 0u64 && {self.read(f"({p}).wrapping_add(3u64)")} != 0u64))')
                owners.append((active,p))
        for i,(a,p)in enumerate(owners):
            for b,q in owners[i+1:]:conditions.append(f'!(({a}) && ({b}) && {p} != 0u64 && {p} == {q})')
        return 'if !('+(' && '.join(f'({c})'for c in conditions)or'true')+') {m0=5u64;}'

    def render(self):
        body='\n'.join(self.lines)
        if self.observations:
            main_lines=list(self.lines)
            for index in reversed(range(len(self.observations))):
                observation=self.observations[index]
                self.lines=list(self.entry_lines if observation['entry']else main_lines)
                self.cleanup(observation['body'])
                branch='\n'.join(self.lines)
                body=f'if p{self.observation_input} == {index+1}u64 {{\n'+branch+'\n} else {\n'+body+'\n}'
            self.lines=main_lines
        body=body.replace('__CHECKPOINT__',self.checkpoint())
        # Resolve dynamic access after the independently traversed source layout is complete.
        def reads(text):
            pattern=r'__READ\(((?:(?!__READ\().)*?)\)__'
            while '__READ('in text:
                changed=False
                def replace(match):
                    nonlocal changed
                    changed=True;address=match[1];return '(if '+ ' else if '.join(f'{address} == {i}u64 {{m{i}}}'for i in range(self.address))+' else {0u64})'
                text=re.sub(pattern,replace,text,flags=re.S)
                if not changed:raise Unsupported('unresolved Rattle dynamic read')
            return text
        body=reads(body)
        def write(match):
            address,value=match[1],match[2];name=self.name()
            return f'let {name} = {value};\n'+ ' else '.join(f'if {address} == {i}u64 {{m{i}={name};}}'for i in range(self.address))
        body=re.sub(r'__WRITE\((.*?)\|(.*?)\)__',write,body,flags=re.S)
        def allocated(match):
            p=match[1];return 'if !('+(' || '.join(f'{p} == {a}u64'for a in self.allocations)or'false')+') {m0=4u64;}'
        body=re.sub(r'__ALLOCATED\((.*?)\)__',allocated,body,flags=re.S)
        args=[];spec=[]
        for i,data in enumerate(self.inputs):
            from .entry import machine_input
            t=data['type'];type_='bool'if t['kind']=='bool'and machine_input(data)else'u'+str(t['bits'])if machine_input(data)else'u64'
            args.append(f'p{i}: {type_}');spec.append(f'(specs.bit p{i})'if type_=='bool'else f'p{i}')
        args.append('cell_index: u64');spec.append('cell_index')
        tail='0u64'if self.frame_input is None else f'p{self.frame_input}'
        result='(if '+' else if '.join(f'cell_index == {i}u64 {{m{i}}}'for i in range(self.address))+' else {'+tail+'})'
        return '#![targets("x86_64-linux")]\n\n#[total]\npub fn verified('+', '.join(args)+') -> u64\n ensures { result ≡ specs.source '+' '.join(spec)+' }\n{\n'+'\n'.join(f'let mut m{i} = 0u64;'for i in range(self.address))+'\n'+body+'\n'+result+'\n}\n\n#[total]\nfn main() {}\n'


def generate(ir, profile_id, function_id, contract, contracts, directory, rattle_root, antt_root, *, outcome_cases=None, loop_bounds=None, source_adapter=None):
    """Independent executable traversal plus the exact existing V specification.

    An emitted contract is an obligation. Only the shared actual proof pipeline
    may determine whether its universal MIR relation was proved.
    """
    import json
    from pathlib import Path
    from .components import generate_component
    if source_adapter is not None:
        from .adapters import installed_adapter, BASE_OPERATIONS
        from .algebra import Reify
        source_adapter = installed_adapter(source_adapter)
        if (source_adapter.Reifier is not Reify or source_adapter.operations != BASE_OPERATIONS
                or Path(source_adapter.algebra_source).absolute() != Path(__file__).with_name('Lifetime.antt').absolute()
                or Path(source_adapter.algebra_source).is_symlink()
                or source_adapter.algebra_dependencies or source_adapter.configuration
                or source_adapter.algebra_files() != {'Lifetime.antt':Path(__file__).with_name('Lifetime.antt').read_bytes()}):
            raise Unsupported('independent lifetime emitter requires the exact installed base algebra and reifier')
    from cpp_contracts.verification.backend import RATTLE_BUILD_FILE, rattle_module_file
    paths, theorems = generate_component(ir, profile_id, function_id, contract, contracts,
        directory, antt_root, outcome_cases=outcome_cases,loop_bounds=loop_bounds,adapter=source_adapter)
    root = Path(directory)
    encoding = json.loads((root/'specification/inputs/encoding.json').read_text())
    emitter = Emit(ir, profile_id, function_id, contracts,loop_bounds=loop_bounds,
                   loop_invariants=contract['predicates']['loop-invariant'])
    borrowed=encoding.get('borrowed_entry')
    if borrowed:
        emitter.observe_contract(contract)
        source_observations=[(o['target'],o['entry'],o['receiver'],o['expression_source'])for o in borrowed['observations']]
        target_observations=[(o['target'],o['entry'],o['receiver'],o['expression_source'])for o in emitter.observations]
        if emitter.entry_analysis!=borrowed['entry_admissibility']:
            raise Unsupported('independent entry boundary/obligation associations differ')
        if (emitter.entry_layout!=borrowed['layout'] or emitter.frame_input!=borrowed['frame_input']
                or emitter.observation_input!=borrowed['observation_input'] or source_observations!=target_observations):
            raise Unsupported('independent borrowed source/target entry association differs')
    if (emitter.origins != encoding['origins'] or emitter.inputs != encoding['inputs']
            or getattr(emitter,'tags',{}) != encoding['exception_types']):
        raise Unsupported('independent executable/source allocation or input association differs')
    from .target import simplified_program
    from .fullstate import generate as full_store_proof, PROOF_IMPORTS
    original = emitter.render()
    from .entry import machine_input
    choices = {'p'+str(i) for i,item in enumerate(emitter.inputs) if not machine_input(item)}
    executable = simplified_program(original, choices, emitter.address)
    proof, mirror = full_store_proof(original, emitter.inputs, emitter.address)
    specification = root/'specification/src/Lib.antt'
    augmented = PROOF_IMPORTS+specification.read_text()+proof
    files = {'src/main.rt':executable, 'proofs/Lib.antt':mirror,
        'specification/src/Lib.antt':augmented,
        'specification/inputs/imperative.rt':original,
        'BUILD.bazel':RATTLE_BUILD_FILE,'MODULE.bazel':rattle_module_file(rattle_root)}
    for source in sorted((root/'specification/src').glob('*.antt')):
        text = augmented if source.name=='Lib.antt' else source.read_text()
        files['specs/'+source.name] = text.replace('cpp_contracts_checked.', 'Rattle.checked.specs.')
    files['specs/Lib.antt'] = 'pub from Rattle.checked.specs.Lifetime use bit\n'+files['specs/Lib.antt']
    files['specification/inputs/executable-layout.json'] = json.dumps({'inputs':emitter.inputs,
        'origins':emitter.origins,'cells':emitter.address,
        'entry_admissibility':emitter.entry_analysis,'ordinary_complete_candidate':getattr(emitter,'ordinary_complete_relation',None),
        'runtime_selector_type':'u64', 'runtime_cell_type':'u64',
        'virtual_store_lifting':('run the machine selector below 2^64; zero above that domain; source_zero_tail proves zero outside the finite cell layout'if not borrowed else 'all u64 selectors with the represented framed cell; borrowed_frame separately quantifies arbitrary Nat-valued untouched stores'),
        'initial_store':('closed scalar source boundary, all cells zero'if not borrowed else 'borrowed record import with explicit lifetime/storage/value metadata inputs; arbitrary framed cell input'),
        'relation':'all original machine inputs and all u64 final store selectors, including status, payload, exception tag, lifetime, initialization and storage; source_form and '+('source_frame_tail'if borrowed else 'source_zero_tail')+' separately cover unbounded Nat selectors',
        'source':'original canonical IR closure; executable does not read encoding.program or encoding.encoded'},indent=2)
    for name, content in files.items():
        path=root/name;path.parent.mkdir(parents=True,exist_ok=True);path.write_text(content)
    return tuple(dict.fromkeys((*paths,*files))), (*theorems,
        'cpp_contracts_checked.source_form','cpp_contracts_checked.source_frame_tail'if borrowed else 'cpp_contracts_checked.source_zero_tail')
