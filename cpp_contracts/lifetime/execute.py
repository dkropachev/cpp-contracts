"""Concrete record transitions; differential evidence only, never a proof verdict."""

from cpp_contracts.ir.execute import Machine, Completion, Pointer, _json
from cpp_contracts.ir.schema import IRError


class LifetimeMachine(Machine):
    def __init__(self, *arguments, **options):
        super().__init__(*arguments, **options)
        self.record_cleanups = {}
        self.result_destination = None
        self.result_cleanup_node = None
        self.temporary_scopes = []
        self.parameter_arguments = {}
        self.parameter_destruction_at_full_expression = False
        self.nrvo_policy='copy';self.nrvo=None

    def call(self, identity, arguments, node=None, *, result_destination=None):
        function=self.functions.get(identity)
        if not function or function['closure_status']!='extracted':
            return super().call(identity,arguments,node)
        previous = self.result_destination
        previous_cleanup = self.result_cleanup_node
        previous_nrvo=self.nrvo;self.nrvo=None
        previous_subobject_slots = self.__dict__.get("_subobject_slots")
        previous_intrusive_state = self.__dict__.get("_intrusive_state")
        self._subobject_slots = {}
        self._intrusive_state = {"lists": {}, "hooks": {}}
        body=self.functions[identity]['body']
        from .subobjects import preallocate_placement_execute
        preallocate_placement_execute(self, body)
        if body and body['op']=='nrvo-body':
            self.nrvo={'candidate':body['candidate']['id'],'alternative':self.nrvo_policy,'returned':False}
        self.result_destination = result_destination
        self.result_cleanup_node = None
        if result_destination is not None:
            from cpp_contracts.ir.schema import walk_nodes
            returns = [item for item in walk_nodes(self.functions[identity]['body']) if item['op']in{'record-return','nrvo-return'}]
            if len(returns)!=1:
                raise Completion('incomplete',node=node,reason='record callee needs one source-bound return cleanup')
            self.result_cleanup_node = returns[0]['cleanup']
        try:
            function=self.functions.get(identity)
            if function and any(parameter['type']['kind']=='record'for parameter in function['parameters']):
                return self.call_with_record_parameters(function,arguments,node)
            return super().call(identity, arguments, node)
        finally:
            self.result_destination = previous
            self.result_cleanup_node = previous_cleanup
            self.nrvo=previous_nrvo
            if previous_subobject_slots is None:
                self.__dict__.pop("_subobject_slots", None)
            else:
                self._subobject_slots = previous_subobject_slots
            if previous_intrusive_state is None:
                self.__dict__.pop("_intrusive_state", None)
            else:
                self._intrusive_state = previous_intrusive_state

    def call_with_record_parameters(self,function,arguments,node):
        if function['closure_status']!='extracted' or len(arguments)!=len(function['parameters']):
            raise Completion('incomplete',node=node,reason='record callee closure/arguments unavailable')
        previous_env,previous_scopes=self.env,self.scopes
        self.env,self.scopes={},[[]]
        self.event('call',node,target=function['id'])
        try:
            for index,(variable,value)in enumerate(zip(function['parameters'],arguments)):
                if variable['type']['kind']=='record':
                    metadata=self.parameter_arguments.get(value.object) if isinstance(value,Pointer) else None
                    if not metadata or metadata['parameter']!={'function_id':function['id'],'index':index,'source':variable['source']}:
                        raise Completion('incomplete',node=node,reason='record parameter lacks its constructed argument')
                    self.env[variable['id']]=value;self.env[metadata['variable']]=value
                    if not self.parameter_destruction_at_full_expression:self.scopes[0].append((variable['id'],value))
                else:
                    pointer=self.fresh(variable['type'],value,True,'parameter',node)
                    self.env[variable['id']]=pointer;self.scopes[0].append((variable['id'],pointer))
            active=None
            try:self.statement(function['body'])
            except Completion as completion:active=completion
            active=self.cleanup_scope(self.scopes[0],node,active)
            if active is not None:
                if active.kind=='return':self.event('return',active.node,value=active.value);return active.value
                if active.kind=='exception'and function['noexcept']:
                    raise Completion('terminate',node=active.node,reason='record parameter cleanup escaped noexcept function')
                raise active
            if function['result_type']['kind']!='void':self.undefined(function['body'],'non-void function reached end without returning')
            return None
        finally:self.env,self.scopes=previous_env,previous_scopes

    def load(self, pointer, node):
        obj = self.object(pointer, node, node["type"])
        if self.dialect == "c++26" and obj["storage"] == "record-field" and not obj["initialized"]:
            raise Completion("erroneous", node=node, reason="read of erroneous uninitialized automatic record field")
        return super().load(pointer, node)

    def record_pointer(self, node):
        pointer = self.env.get(node["variable"])
        if pointer is None:
            self.undefined(node, "record reference before storage reservation")
        obj = self.heap[pointer.object]
        if obj["type"]["kind"] == "reference":
            pointer = self.load(pointer, {**node, "type": obj["type"]})
            obj = self.heap[pointer.object]
        if obj.get("record_state") not in {"constructing", "alive", "destroying"}:
            self.undefined(node, "access outside record lifetime")
        return pointer

    def subobject_pointer(self, node, *, unstarted=False):
        parent = self.expression(node['receiver'])
        pointer = self.heap[parent.object]['fields'][node['name']]
        record = self.heap[pointer.object]
        if not record['storage_alive'] or (not unstarted and record.get('record_state') not in {'constructing','alive','destroying'}):
            self.undefined(node, 'record subobject is outside its lifetime')
        return pointer

    def reserve_record(self, type_, storage, node):
        pointer = self.reserve(type_, storage, node)
        record = self.heap[pointer.object]
        record.update(record_state='unstarted', fields={})
        for field in type_['fields']:
            record['fields'][field['name']] = (self.reserve_record(field['type'],'record-field',node)
                if field['type']['kind']=='record' else self.reserve(field['type'],'record-field',node))
        return pointer

    def record_members(self, pointer):
        for field in self.heap[pointer.object]['fields'].values():
            yield field
            if self.heap[field.object]['type']['kind']=='record':
                yield from self.record_members(field)

    def cleanup_members(self, cleanups, node, active, *, completed_only=False):
        if active is not None and active.kind not in {'return','exception'}:
            return active
        for cleanup in cleanups:
            pointer = self.subobject_pointer(cleanup['receiver'], unstarted=True)
            if completed_only and not self.heap[pointer.object]['initialized']:
                continue
            try:
                self.expression(cleanup)
            except Completion as abrupt:
                if active is not None and active.kind=='exception' and abrupt.kind=='exception':
                    return Completion('terminate',node=abrupt.node,reason='member destructor threw during exception unwinding')
                active=abrupt
                if abrupt.kind not in {'return','exception'}:
                    return abrupt
        return active

    def field_pointer(self, node):
        receiver = self.expression(node["receiver"])
        obj = self.heap[receiver.object]
        if obj.get("record_state") not in {"constructing", "alive", "destroying"}:
            self.undefined(node, "field access outside record lifetime")
        return obj["fields"][node["name"]]

    def place(self, node):
        if node["op"] == "field":
            self.tick(node)
            pointer = self.field_pointer(node)
            self.object(pointer, node, node["type"], require_lifetime=False)
            return pointer
        return super().place(node)

    def expression(self, node):
        if node['op']=='builtin-record-alias':
            value=self.expression(node['argument'])
            self.event('compiler-builtin-alias',node,builtin=998,object=value.object)
            return value
        if node['op']=='record-alias-call':
            invocation=node['invocation'];argument=self.expression(invocation['arguments'][0])
            result=self.call(invocation['target'],[argument],invocation)
            if result!=argument:self.undefined(node,'record reference helper returned a different object')
            obj=self.heap[argument.object]
            if not obj['storage_alive']or obj.get('record_state')not in{'constructing','alive','destroying'}:
                self.undefined(node,'record reference helper returned outside object lifetime')
            return result
        if node['op'] == 'record-result':
            if self.result_destination is None:
                self.undefined(node, 'record return has no caller-owned result destination')
            return self.result_destination
        if node['op'] in {'materialize-record','record-argument'}:
            if not self.temporary_scopes:
                raise Completion('incomplete', node=node, reason='temporary lacks full-expression cleanup')
            self.statement({'op':'construct','id':node['id'],'source':node['source'],
                'variable':node['variable'],'invocation':node['initializer'],'cleanup':node['cleanup']})
            variable, pointer = self.scopes[-1].pop()
            self.temporary_scopes[-1].append((variable,pointer))
            if node['op']=='record-argument':
                self.parameter_arguments[pointer.object]={'parameter':node['parameter'],'variable':variable}
            return pointer
        if node['op']=='trivial-copy':
            destination=self.expression(node['receiver']);source=self.expression(node['value'])
            if self.heap[destination.object]['record_state']!='constructing':
                self.undefined(node,'trivial copy needs an uninitialized destination')
            for field in node['receiver']['type']['fields']:
                old=self.heap[source.object]['fields'][field['name']]
                new=self.heap[destination.object]['fields'][field['name']]
                self.begin(new,self.load(old,{**node,'type':field['type']}),True,node)
            return None
        if node['op']=='aggregate-initialize':
            pointer=self.expression(node['receiver'])
            if self.heap[pointer.object].get('record_state')!='constructing':
                self.undefined(node,'empty aggregate requires its reserved destination')
            return None
        if node['op'] == 'record-initializer':
            pointer = self.expression(node['receiver'])
            record = self.heap[pointer.object]
            if record.get('record_state') != 'constructing':
                self.undefined(node, 'result initialization requires reserved uninitialized destination')
            invocation = node['invocation']
            if node['mode'] in {'constructor','aggregate','trivial-copy'}:
                self.expression(invocation)
                record.update(record_state='alive',alive=True,initialized=True)
                self.event('constructor-complete',node,object=pointer.object)
            else:
                arguments = [self.expression(argument) for argument in invocation['arguments']]
                self.call(invocation['target'],arguments,invocation,result_destination=pointer)
                if record['record_state'] != 'alive':
                    self.undefined(node, 'callee did not construct its result object')
            return None
        if node["op"] == "record-reference":
            self.tick(node)
            return self.record_pointer(node)
        if node['op']=='subobject-reference':
            self.tick(node)
            return self.subobject_pointer(node)
        if node["op"] == "destroy":
            self.tick(node)
            pointer = self.expression(node["receiver"])
            record = self.heap[pointer.object]
            if record.get("record_state") != "alive":
                self.undefined(node, "destructor requires a live completed object")
            record.update(record_state="destroying", alive=False)
            self.event("destructor-begin", node, object=pointer.object)
            try:
                if node['invocation'] is not None:self.expression(node["invocation"])
            finally:
                # Record member destructor calls occur in the source-derived
                # destructor-body wrapper; these are lifetime-end transitions.
                for field in reversed(list(record["fields"].values())):
                    if self.heap[field.object]["alive"]:
                        self.end(field, node)
                record["record_state"] = "dead"
                self.event("destructor-end", node, object=pointer.object)
            return None
        from .subobjects import SUBOBJECT_OPS, execute_expression as exec_subobject_expr
        if node["op"] in SUBOBJECT_OPS:
            self.tick(node)
            return exec_subobject_expr(self, node)
        from .intrusive import INTRUSIVE_OPS, execute_expression as exec_intrusive_expr
        if node["op"] in INTRUSIVE_OPS:
            self.tick(node)
            return exec_intrusive_expr(self, node)
        from .dispatch import DISPATCH_OPS, execute_expression as exec_dispatch_expr
        if node["op"] in DISPATCH_OPS:
            self.tick(node)
            return exec_dispatch_expr(self, node)
        return super().expression(node)

    def cleanup_scope(self, objects, node, active):
        if active is not None and active.kind not in {"return", "break", "continue", "exception"}:
            return active
        for variable, pointer in reversed(objects):
            try:
                cleanup = self.record_cleanups.pop(pointer.object, None)
                if cleanup is None:
                    self.end(pointer, node)
                    self.release(pointer, node)
                else:
                    self.expression(cleanup)
            except Completion as abrupt:
                if (abrupt.kind == 'exception' and self.result_cleanup_node is not None
                        and (not self.nrvo or self.nrvo['alternative']!='elide' or self.nrvo['returned'])
                        and self.heap[self.result_destination.object]['record_state']=='alive'):
                    try:
                        self.expression(self.result_cleanup_node)
                    except Completion as result_failure:
                        if result_failure.kind == 'exception':
                            return Completion('terminate',node=result_failure.node,
                                reason='returned object destructor threw during exception unwinding')
                        return result_failure
                if active is not None and active.kind == "exception" and abrupt.kind == "exception":
                    return Completion("terminate", node=abrupt.node, reason="destructor threw during exception unwinding")
                active = abrupt
                if abrupt.kind not in {"exception", "return", "break", "continue"}:
                    return abrupt
            finally:
                if cleanup is not None and (active is None or active.kind in {"return", "break", "continue", "exception"}):
                    elided=self.nrvo and self.nrvo['alternative']=='elide'and self.nrvo['candidate']==variable
                    for field in self.record_members(pointer):
                        if not elided:self.release(field, node)
                    if not elided:self.release(pointer, node)
                self.env.pop(variable, None)
        return active

    def statement(self, node):
        if isinstance(node,dict)and node['op']=='record-reference-return':
            raise Completion('return',node=node,value=self.expression(node['receiver']))
        if isinstance(node,dict) and node['op']=='nrvo-body':return self.statement(node['body'])
        if isinstance(node,dict) and node['op']=='nrvo-return':
            if self.nrvo is None:raise Completion('incomplete',node=node,reason='NRVO alternative context absent')
            pointer=self.result_destination
            if self.nrvo['alternative']=='elide':
                if self.env[node['candidate']]!=pointer:self.undefined(node,'NRVO candidate differs from caller result')
                for scope in self.scopes:scope[:]=[(v,p)for v,p in scope if p!=pointer]
                self.record_cleanups.pop(pointer.object,None)
                self.nrvo['returned']=True
            else:
                self.expression(node['copy'])
                self.heap[pointer.object].update(record_state='alive',alive=True,initialized=True)
            raise Completion('return',node=node)
        # Internal calls already bind the receiver to caller storage. The validated
        # boundary is metadata. execute_with_machine still rejects external aliases.
        if isinstance(node,dict) and node['op'] in {'defaulted-body','native-lifecycle-body','borrowed-entry-boundary','template-specialization-boundary','unwinding-boundary'}:
            return self.statement(node['body'])
        if isinstance(node,dict) and node['op'] == 'full-expression':
            self.temporary_scopes.append([])
            active = None
            try:
                self.statement(node['body'])
            except Completion as completion:
                active = completion
            active = self.cleanup_scope(self.temporary_scopes.pop(),node,active)
            if active is not None:
                raise active
            return
        if isinstance(node,dict) and node['op'] == 'record-return':
            self.expression(node['initializer'])
            raise Completion('return',node=node)
        if isinstance(node,dict) and node['op'] in {'constructor-body','destructor-body'}:
            self.tick(node)
            active=None
            try:
                self.statement(node['body'])
            except Completion as completion:
                active=completion
            if node['op']=='constructor-body':
                if active is None or active.kind=='return':
                    return
                active=self.cleanup_members(node['cleanups'],node,active,completed_only=True)
            else:
                active=self.cleanup_members(node['cleanups'],node,active)
            if active is not None:
                raise active
            return
        if isinstance(node,dict) and node['op']=='construct-subobject':
            self.tick(node)
            pointer=self.subobject_pointer(node['receiver'],unstarted=True)
            record=self.heap[pointer.object]
            if record['record_state']!='unstarted':
                self.undefined(node,'subobject construction requires unused storage')
            record['record_state']='constructing'
            self.event('constructor-begin',node,object=pointer.object)
            try:
                self.expression(node['invocation'])
            except Completion as completion:
                if completion.kind=='exception':
                    for field in self.record_members(pointer):
                        if self.heap[field.object]['alive']:self.end(field,node)
                    record['record_state']='failed-construction'
                    self.event('constructor-failed',node,object=pointer.object)
                raise
            record.update(record_state='alive',alive=True,initialized=True)
            self.event('constructor-complete',node,object=pointer.object)
            return
        if isinstance(node, dict) and node["op"] == "scope":
            self.tick(node)
            self.scopes.append([])
            active = None
            try:
                for statement in node["statements"]:
                    self.statement(statement)
            except Completion as completion:
                active = completion
            objects = self.scopes.pop()
            active = self.cleanup_scope(objects, node, active)
            if active is not None:
                raise active
            return
        if isinstance(node, dict) and node["op"] == "initialize-field":
            self.tick(node)
            pointer = self.field_pointer(node["field"])
            value = self.expression(node["value"]) if node["value"] is not None else None
            self.begin(pointer, value, node["value"] is not None, node)
            return
        if isinstance(node, dict) and node["op"] == "construct":
            self.tick(node)
            variable = node["variable"]
            elided=self.nrvo and self.nrvo['alternative']=='elide'and self.nrvo['candidate']==variable['id']
            pointer = self.result_destination if elided else self.reserve_record(variable["type"], "automatic-record", node)
            record = self.heap[pointer.object]
            record.update(record_state="constructing")
            self.env[variable["id"]] = pointer
            self.event("constructor-begin", node, object=pointer.object)
            try:
                self.expression(node["invocation"])
            except Completion as completion:
                if completion.kind == "exception":
                    if node['invocation']['op'] == 'record-initializer' and record['record_state'] == 'alive':
                        try:
                            self.expression(node['cleanup'])
                        except Completion as destructor_completion:
                            if destructor_completion.kind == 'exception':
                                raise Completion('terminate',node=destructor_completion.node,
                                    reason='completed result destructor threw during return unwinding')
                            raise
                    for field in reversed(list(self.record_members(pointer))):
                        if self.heap[field.object]["alive"]:
                            self.end(field, node)
                        if not elided:self.release(field, node)
                    if not elided:self.release(pointer, node)
                    record["record_state"] = "failed-construction"
                    self.event("constructor-failed", node, object=pointer.object)
                self.env.pop(variable["id"], None)
                raise
            record.update(record_state="alive", alive=True, initialized=True)
            self.record_cleanups[pointer.object] = node["cleanup"]
            self.scopes[-1].append((variable["id"], pointer))
            self.event("constructor-complete", node, object=pointer.object)
            return
        if isinstance(node, dict):
            from .subobjects import SUBOBJECT_OPS, execute_statement as exec_subobject_stmt
            if node["op"] in SUBOBJECT_OPS:
                self.tick(node)
                exec_subobject_stmt(self, node)
                return
            from .intrusive import INTRUSIVE_OPS, execute_statement as exec_intrusive_stmt
            if node["op"] in INTRUSIVE_OPS:
                self.tick(node)
                exec_intrusive_stmt(self, node)
                return
        return super().statement(node)


def execute_with_machine(report, profile_id, function_id, arguments, *, machine_class=LifetimeMachine,
                         validator=None, implementation=None, step_limit=10000, allocation_failure_at=None,
                         parameter_destruction='callee',nrvo='copy'):
    from .schema import validate
    from . import current_implementation
    (validator or validate)(report)
    from .builtin import report_targets
    implementation = implementation or (lambda:current_implementation(selected_definitions=tuple(report.get('selected_definitions',[])),native_lifecycle_owners=tuple(report.get('native_lifecycle_owners',[])),builtin_targets=report_targets(report)))
    if report["implementation"]["fingerprint"] != implementation()["fingerprint"]:
        raise IRError("lifetime implementation changed; re-extract before execution")
    if step_limit <= 0 or (allocation_failure_at is not None and allocation_failure_at < 1):
        raise IRError("invalid execution bound or allocation failure index")
    if parameter_destruction not in {'callee','full-expression'}:
        raise IRError('unknown concrete record parameter destruction point')
    if nrvo not in{'copy','elide'}:raise IRError('unknown concrete NRVO alternative')
    profile = next((p for p in report["profiles"] if p["id"] == profile_id), None)
    if profile is None or profile["status"] != "extracted":
        raise IRError("profile was not extracted")
    machine = machine_class([*profile["functions"],*profile.get('supporting_definitions',[]),*profile.get('native_supporting_definitions',[])], step_limit, allocation_failure_at, profile_id.rsplit("-", 1)[0])
    machine.parameter_destruction_at_full_expression = parameter_destruction=='full-expression'
    machine.nrvo_policy=nrvo
    function = machine.functions.get(function_id)
    if function is None:
        raise IRError("unknown canonical function identity")
    if function["extraction_status"] == "extracted":
        if len(arguments) != len(function["parameters"]):
            raise IRError("incorrect argument count")
        for parameter, value in zip(function["parameters"], arguments):
            type_ = parameter["type"]
            if type_["kind"] in {"integer", "bool"}:
                if not isinstance(value, int) or machine.integral(value, type_, None) != value:
                    raise IRError("entry argument outside its machine domain")
            else:
                raise IRError("entry aliases/records require an explicit external-memory model")
    try:
        value = machine.call(function_id, arguments)
        outcome = {"kind": "normal", "value": _json(value)}
    except Completion as completion:
        outcome = {"kind": completion.kind, "value": _json(completion.value), "reason": completion.reason,
                   "exception_type": completion.exception_type, "node": completion.node["id"] if completion.node else None,
                   "source": completion.node["source"] if completion.node else None}
    except RecursionError:
        outcome = {"kind": "unproved", "reason": "reference executor stack bound exhausted"}
    heap = {}
    for key, value in machine.heap.items():
        heap[key] = {k: _json(v) for k, v in value.items() if k != "fields"}
        if "fields" in value:
            heap[key]["fields"] = {name: _json(ptr) for name, ptr in value["fields"].items()}
    return {"kind": "reference-trace", "proof_status": "unproved", "profile": profile_id,
            "function": function_id, "source_revision": report["source_revision"],
            "ir_fingerprint": function["ir_fingerprint"], "outcome": outcome, "trace": machine.trace, "heap": heap,
            "live_resources": [key for key, obj in machine.heap.items() if obj["storage"] == "scalar-new" and obj["alive"]]}


def execute(report, profile_id, function_id, arguments, **options):
    return execute_with_machine(report, profile_id, function_id, arguments, **options)
