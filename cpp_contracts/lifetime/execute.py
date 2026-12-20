"""Concrete record transitions; differential evidence only, never a proof verdict."""

from cpp_contracts.ir.execute import Machine, Completion, Pointer, _json
from cpp_contracts.ir.schema import IRError


class LifetimeMachine(Machine):
    def __init__(self, *arguments, **options):
        super().__init__(*arguments, **options)
        self.record_cleanups = {}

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
                self.expression(node["invocation"])
            finally:
                # Record member destructor calls occur in the source-derived
                # destructor-body wrapper; these are lifetime-end transitions.
                for field in reversed(list(record["fields"].values())):
                    if self.heap[field.object]["alive"]:
                        self.end(field, node)
                record["record_state"] = "dead"
                self.event("destructor-end", node, object=pointer.object)
            return None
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
                if active is not None and active.kind == "exception" and abrupt.kind == "exception":
                    return Completion("terminate", node=abrupt.node, reason="destructor threw during exception unwinding")
                active = abrupt
                if abrupt.kind not in {"exception", "return", "break", "continue"}:
                    return abrupt
            finally:
                if cleanup is not None and (active is None or active.kind in {"return", "break", "continue", "exception"}):
                    for field in self.record_members(pointer):
                        self.release(field, node)
                    self.release(pointer, node)
                self.env.pop(variable, None)
        return active

    def statement(self, node):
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
            pointer = self.reserve_record(variable["type"], "automatic-record", node)
            record = self.heap[pointer.object]
            record.update(record_state="constructing")
            self.env[variable["id"]] = pointer
            self.event("constructor-begin", node, object=pointer.object)
            try:
                self.expression(node["invocation"])
            except Completion as completion:
                if completion.kind == "exception":
                    for field in reversed(list(self.record_members(pointer))):
                        if self.heap[field.object]["alive"]:
                            self.end(field, node)
                        self.release(field, node)
                    self.release(pointer, node)
                    record["record_state"] = "failed-construction"
                    self.event("constructor-failed", node, object=pointer.object)
                self.env.pop(variable["id"], None)
                raise
            record.update(record_state="alive", alive=True, initialized=True)
            self.record_cleanups[pointer.object] = node["cleanup"]
            self.scopes[-1].append((variable["id"], pointer))
            self.event("constructor-complete", node, object=pointer.object)
            return
        return super().statement(node)


def execute_with_machine(report, profile_id, function_id, arguments, *, machine_class=LifetimeMachine,
                         validator=None, implementation=None, step_limit=10000, allocation_failure_at=None):
    from .schema import validate
    from . import current_implementation
    (validator or validate)(report)
    if report["implementation"]["fingerprint"] != (implementation or current_implementation)()["fingerprint"]:
        raise IRError("lifetime implementation changed; re-extract before execution")
    if step_limit <= 0 or (allocation_failure_at is not None and allocation_failure_at < 1):
        raise IRError("invalid execution bound or allocation failure index")
    profile = next((p for p in report["profiles"] if p["id"] == profile_id), None)
    if profile is None or profile["status"] != "extracted":
        raise IRError("profile was not extracted")
    machine = machine_class(profile["functions"], step_limit, allocation_failure_at, profile_id.rsplit("-", 1)[0])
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
