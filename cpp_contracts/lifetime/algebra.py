"""Reify actual finite source IR closures into the declared lifetime algebra.

This is not a proof verdict. No internal body is replaced by a contract/axiom.
A separate Rattle emitter/correspondence theorem is required for acceptance.
"""

import json
import copy
from dataclasses import dataclass

from cpp_contracts.ir.schema import IRError


class Unsupported(ValueError):
    pass


def expr(op, *args):
    return (op, *args)


def lit(value):
    return expr("literal", value)


def cell(address):
    return expr("cell", lit(address) if isinstance(address, int) else address)


def code(op, *args):
    return (op, *args)


def seq(*statements):
    statements = [s for s in statements if s != ("skip",)]
    if not statements:
        return code("skip")
    result = statements[-1]
    for statement in reversed(statements[:-1]):
        result = code("sequence", statement, result)
    return result


def write(address, value):
    return code("write", lit(address) if isinstance(address, int) else address, value)


def equal(left, right):
    return expr("equal", left, right)


def both(*values):
    result = lit(1)
    for value in values:
        result = expr("both", result, value)
    return result


def offset(pointer, amount):
    return expr("add", 2**64, pointer, lit(amount))


def block(address, *, alive=0, initialized=0, storage=1, value=0):
    return seq(write(address, lit(value)), write(address + 1, lit(alive)),
               write(address + 2, lit(initialized)), write(address + 3, lit(storage)))


@dataclass
class Binding:
    address: int
    type: dict
    fields: dict | None = None
    parent_address: int | None = None
    root_address: int | None = None
    field_path: tuple = ()
    projected: tuple = ()


class Reify:
    def __init__(self, report, profile_id, function_id, contracts_report=None, *, validator=None, implementation=None, context=None):
        from .schema import validate
        from . import current_implementation
        if (validator is None) != (implementation is None):
            raise Unsupported("source adapter requires both validation and implementation callbacks")
        validator = validate if validator is None else validator
        from .builtin import report_targets
        implementation = (lambda:current_implementation(selected_definitions=tuple(report.get('selected_definitions',[])),native_lifecycle_owners=tuple(report.get('native_lifecycle_owners',[])),builtin_targets=report_targets(report))) if implementation is None else implementation
        if not callable(validator) or not callable(implementation):
            raise Unsupported("source adapter callbacks must be installed callables")
        validator(report)
        if report["implementation"] != implementation():
            raise IRError("lifetime extractor implementation changed")
        self.context = copy.deepcopy(context or {})
        profile = next((p for p in report["profiles"] if p["id"] == profile_id), None)
        if not profile or profile["status"] != "extracted":
            raise Unsupported("profile was not extracted")
        self.functions = {f["id"]: f for f in [*profile["functions"],*profile.get('supporting_definitions',[]),*profile.get('native_supporting_definitions',[])]}
        self.root = self.functions[function_id]
        if self.root['closure_status']!='extracted':
            raise Unsupported('source root has no complete extracted dependency closure: '+str(self.root.get('unsupported',[])))
        self.scalar(self.root["result_type"])
        self.profile_id = profile_id
        self.root_bindings = {}
        self.contracts = {(c['profile_id'], c['target_id']): c for c in (contracts_report or {}).get('contracts', [])}
        self.observations = []
        self.type_contracts = {t["type_id"]: t for t in (contracts_report or {}).get("types", []) if t["profile_id"] == profile_id}
        for type_contract in self.type_contracts.values():
            if type_contract["models"] or type_contract.get("proof"):
                raise Unsupported("type model/handwritten proof needs an explicit correspondence adapter")
        self.next_address = 8
        self.environment = {}
        self.active = []
        self.temporary_active = None
        self.result_destination = None
        self.result_cleanup_node = None
        self.nrvo = None
        self.branch_context = []
        self.allocations = []
        self.records = []
        self.origins = []
        self.call_stack = []
        self.call_sites = []
        self.call_bindings = []
        self.exception_types = {}
        self.inputs = []
        from .loops import admitted
        self.loop_policies = admitted(self.root, self.context.get('loop_bounds', {}),
                                      self.context.get('loop_invariants', []))
        self.loops = []
        from .entry import describe
        self.entry_layout = describe(self.root['parameters'])
        if self.entry_layout is not None and self.loop_policies:
            raise Unsupported('borrowed loop invariants need an external-entry snapshot rule')
        self.entry_program = code('skip')
        self.entry_bindings = {}
        self.parameter_inputs = {}
        self.root_arguments = []
        for parameter in self.root['parameters']:
            if parameter['type']['kind'] == 'reference':
                binding, imported = self.import_borrowed(parameter)
                self.entry_bindings[parameter['id']] = binding
                self.entry_program = seq(self.entry_program, imported)
                self.root_arguments.append(binding)
            else:
                self.scalar(parameter['type'])
                index = len(self.inputs)
                self.parameter_inputs[parameter['id']] = index
                self.inputs.append({'kind':'source-parameter', 'parameter':parameter['id'],
                                    'name':parameter['name'], 'type':parameter['type']})
                self.root_arguments.append(expr('input', index))
        self.frame_input = None
        if self.entry_layout is not None:
            self.frame_input = len(self.inputs)
            self.inputs.append({'kind':'frame-value', 'name':'$frame',
                                'type':{'kind':'integer','bits':64,'signed':False,'cpp':'unsigned long'}})
            self.observation_input=len(self.inputs)
            self.inputs.append({'kind':'proof-observation-selector','type':{'kind':'bool'}})
        self.program = seq(self.entry_program, self.function(function_id, self.root_arguments, None))
        self.program = self.resolve_allocated(self.program)
        self.entry_analysis=None
        if self.entry_layout is not None:
            from .admissibility import analyze, source_relation
            self.entry_analysis=analyze(self.root,self.entry_layout,self.inputs)
            self.ordinary_complete_relation=source_relation(self.entry_analysis)
        if self.entry_layout is not None:
            from .entry import static_store_bound
            self.frame = static_store_bound(self.program, self.next_address)
        if self.loops:
            from .loops import prefix
            for loop in self.loops:
                for key in ('program', 'pre', 'condition', 'body'):
                    loop[key] = self.resolve_allocated(loop[key])
                loop['prefix'] = prefix(self.program, loop['program'])

    def import_borrowed(self, parameter):
        from .entry import field_binding
        node = {'id':parameter['id'], 'source':parameter['source']}
        record = self.reserve_record(parameter['type']['referent'], node)
        from .conversion_path import allocate
        allocate(record, node, self.fresh)
        for origin in self.origins:
            if origin['root_address'] == record.address:
                origin['entry_parameter'] = {'id':parameter['id'], 'source':parameter['source']}
        imported = []
        for descriptor in self.entry_layout['objects']:
            binding = field_binding(record, descriptor['path'])
            common = {'parameter':parameter['id'], 'path':descriptor['path']}
            state_type = {'kind':'integer','bits':32,'signed':False,'cpp':'unsigned int'}
            value_type = state_type if descriptor['kind']=='record' else descriptor['type']
            kinds = ['entry-state' if descriptor['kind']=='record' else 'entry-value',
                     'entry-lifetime','entry-initialized','entry-storage']
            for offset,kind in enumerate(kinds):
                index = len(self.inputs)
                type_ = value_type if offset==0 else {'kind':'bool','bits':1,'signed':False}
                self.inputs.append({'kind':kind, **common, 'type':type_})
                imported.append(write(binding.address+offset,expr('input',index)))
        return record, seq(*imported)

    def observe_getter(self, node, *, entry=False):
        from .entry import getter_expression, static_store_bound
        if self.entry_layout is None:
            raise Unsupported('model-call requires a represented borrowed receiver')
        base = node.get('self')
        if (not base or base.get('op') != 'symbol' or node['arguments']):
            raise Unsupported('getter observation needs its exact sole borrowed receiver')
        parameter = next((p for p in self.root['parameters'] if p['name'] == base['name']), None)
        if parameter is None or parameter['id'] not in self.entry_bindings:
            raise Unsupported('getter receiver is not the imported source reference')
        receiver = self.entry_bindings[parameter['id']]
        if base['type'].get('id') != receiver.type['id']:
            raise Unsupported('model getter receiver canonical type differs')
        target = self.functions.get(node['dependency'])
        if target is None:
            raise Unsupported('getter canonical source body is absent')
        self.scalar(target['result_type'])
        # Repeated postconditions can share a getter execution only after
        # checking each occurrence's receiver, arguments and result type.
        from cpp_contracts.contracts.expressions import same
        if base['type'].get('kind') != 'record' or not same(node['type'], target['result_type']):
            raise Unsupported('getter observation has a different receiver or result type')
        key = (node['dependency'], entry)
        existing = next((o for o in self.observations if o['key'] == key), None)
        if existing is not None:
            return existing
        expression = getter_expression(target, self.contracts.get((self.profile_id,target['id'])), receiver.type)
        previous = self.environment
        self.environment = {target['parameters'][0]['id']:receiver}
        try:
            guard, value = self.expression(expression)
        finally:
            self.environment = previous
        body = self.resolve_allocated(self.function(target['id'],[receiver],None))
        static_store_bound(body,self.next_address)
        observation = {'key':key,'target':target['id'],'entry':entry,'guard':guard,'value':value,
                       'program':body,'receiver':receiver.address,'expression_source':expression['source']}
        self.observations.append(observation)
        return observation

    @staticmethod
    def scalar(type_):
        if type_["kind"] == "bool":
            return
        if type_["kind"] == "integer" and not type_["signed"] and type_["bits"] in {32, 64}:
            return
        raise Unsupported("proof algebra supports unsigned32/64 and bool source values")

    def fresh(self, type_, node, fields=False, *, parent=None, field=None, projection_step=None):
        address = self.next_address
        self.next_address += 4
        path = ()
        if parent:
            step = projection_step or dict(record_type_id=parent.type['id'], record_usr=parent.type['usr'],
                                           field_usr=field['usr'], source=field['source'])
            path = parent.field_path + (step,)
        binding = Binding(address, type_, {} if fields else None, parent.address if parent else None,
                          parent.root_address if parent else address, path)
        self.origins.append({"address": address, "type": type_, "node": node["id"] if node else None,
                             "source": node["source"] if node else None,
                             "call_context": {"functions": list(self.call_stack), "sites": list(self.call_sites)},
                             'parent_address':binding.parent_address, 'root_address':binding.root_address,
                             'field_path':list(path)})
        if self.branch_context:self.origins[-1]['branch_context']=copy.deepcopy(self.branch_context)
        return binding

    def reserve_record(self, type_, node, *, parent=None, field=None):
        record = self.fresh(type_, node, fields=True, parent=parent, field=field)
        self.records.append(record)
        for descriptor in type_['fields']:
            record.fields[descriptor['name']] = (self.reserve_record(descriptor['type'], node, parent=record, field=descriptor)
                if descriptor['type']['kind'] == 'record' else self.fresh(descriptor['type'], node, parent=record, field=descriptor))
        return record

    @staticmethod
    def members(record):
        for field in record.fields.values():
            yield field
            if field.fields is not None:
                yield from Reify.members(field)

    def record_layout(self):
        origins = {origin['address']: origin for origin in self.origins}
        layouts = []
        for record in self.records:
            defining_fields = {field['name']: field for field in record.type['fields']}
            origin = origins[record.address]
            layouts.append({'address':record.address,'type_id':record.type['id'],'usr':record.type['usr'],
                'node':origin['node'],'source':origin['source'],'call_context':origin['call_context'],
                'parent_address':record.parent_address, 'root_address':record.root_address, 'field_path':list(record.field_path),
                'fields':{name:{'address':field.address,'usr':defining_fields[name]['usr'],'type':field.type,'source':defining_fields[name]['source']}
                          for name,field in record.fields.items()}})
            if 'branch_context'in origin:layouts[-1]['branch_context']=copy.deepcopy(origin['branch_context'])
        return layouts

    def temporary(self, node):
        return self.fresh({"kind": "integer", "bits": 64, "signed": False, "cpp": "unsigned long"}, node).address

    def type_tag(self, type_):
        key = json.dumps(type_, sort_keys=True)
        if key not in self.exception_types:
            self.exception_types[key] = len(self.exception_types) + 1
        return self.exception_types[key]

    def choice(self, kind, node):
        index = len(self.inputs)
        self.inputs.append({"kind": kind, "node": node["id"], "source": node["source"], "type": {"kind": "bool"},
                            "call_context": {"functions": list(self.call_stack), "sites": list(self.call_sites)}})
        if self.branch_context:self.inputs[-1]['branch_context']=copy.deepcopy(self.branch_context)
        return expr("input", index)

    def record(self, node, *, unstarted=False):
        pre = code('skip')
        if node['op'] == 'record-result':
            binding = self.result_destination
        elif node['op']=='builtin-record-alias':
            pre,binding=self.record(node['argument'])
        elif node['op']=='record-alias-call':
            invocation=node['invocation']
            pre,binding=self.record(invocation['arguments'][0])
            destination=self.temporary(node)
            pre=seq(pre,code('invoke',self.function(invocation['target'],[binding],invocation),destination),
                code('require',equal(cell(destination),lit(binding.address))))
        elif node['op'] in {'materialize-record','record-argument'}:
            if self.temporary_active is None:
                raise Unsupported('record temporary lacks a full-expression cleanup boundary')
            previous = self.active
            self.active = self.temporary_active
            try:
                pre = self.statement({'op':'construct', 'id':node['id'], 'source':node['source'],
                    'variable':node['variable'], 'invocation':node['initializer'], 'cleanup':node['cleanup']})
                binding = self.environment[node['variable']['id']]
                if node['op']=='record-argument':
                    # [expr.call] permits destruction at function exit or at
                    # the enclosing full-expression. Check both choices.
                    binding.parameter = node['parameter']
                    binding.parameter_variable = node['variable']['id']
                    binding.parameter_cleanup = node['cleanup']
                    binding.parameter_late = self.choice('parameter-destruction-at-full-expression',node)
                    binding.parameter_entered = self.temporary(node)
                    pre=seq(pre,write(binding.parameter_entered,lit(0)))
                    defer=expr('either',binding.parameter_late,expr('negate',cell(binding.parameter_entered)))
                    self.temporary_active[-1]=code('branch',defer,self.temporary_active[-1],code('skip'))
            finally:
                self.active = previous
        elif node['op'] == 'subobject-reference':
            pre, parent = self.record(node['receiver'])
            binding = parent.fields[node['name']]
        elif node["op"] == "record-reference":
            binding = self.environment.get(node["variable"])
        else:
            raise Unsupported("proof receiver must have a statically identified source record")
        if binding is None or binding.fields is None:
            raise Unsupported("record receiver has no complete source allocation")
        guard = expr("either", equal(cell(binding.address), lit(1)),
                     expr("either", equal(cell(binding.address), lit(2)), equal(cell(binding.address), lit(3))))
        return seq(pre, code("require", both(lit(1) if unstarted else guard, cell(binding.address + 3)))), binding

    def place(self, node):
        op = node["op"]
        if op == "variable":
            binding = self.environment.get(node["variable"])
            if binding is None:
                raise Unsupported("place references missing source variable")
            return code("skip"), lit(binding.address)
        if op == "field":
            pre, binding = self.record(node["receiver"])
            if node["name"] not in binding.fields:
                raise Unsupported("source field absent from specialized receiver")
            return pre, lit(binding.fields[node["name"]].address)
        if op == "deref":
            pre, pointer = self.expression(node["pointer"])
            return seq(pre,code("require",both(pointer,cell(offset(pointer,3))))),pointer
        raise Unsupported("no lifetime algebra place rule for " + op)

    def access(self, pointer, *, initialized=True):
        return code("require", both(cell(offset(pointer, 1)), cell(offset(pointer, 3)),
                                    cell(offset(pointer, 2)) if initialized else lit(1)))

    def expression(self, node):
        op = node["op"]
        if op == "borrowed-conversion-read":
            root = self.environment[node["variable"]]
            records = (root, *root.projected[:-1])
            checks = [code("require", both(equal(cell(r.address), lit(2)), cell(r.address + 1),
                                            cell(r.address + 2), cell(r.address + 3))) for r in records]
            address = root.projected[-1].address
            return seq(*checks, self.access(lit(address))), cell(address)
        if op in {'materialize-record','record-argument','record-alias-call','builtin-record-alias'}:
            pre, record = self.record(node)
            return pre, lit(record.address)
        if op == "discard":
            # A discarded glvalue identifies storage without reading its value.
            # Value expressions still perform their original effects/guards.
            pre, _ = (self.place(node["place"]) if node["place"] is not None
                      else self.expression(node["expression"]))
            return pre, lit(0)
        if op == "literal":
            value = node["value"]
            if value is None:
                return code("skip"), lit(0)
            if not isinstance(value, int) or value < 0:
                raise Unsupported("negative/nonintegral literal")
            return code("skip"), lit(value)
        if op == "load":
            pre, address = self.place(node["place"])
            return seq(pre, self.access(address)), cell(address)
        if op == "address":
            return self.place(node["place"])
        if op == "convert":
            pre, value = self.expression(node["value"])
            if node["rule"] in {"nonzero", "nonnull"}:
                if node["rule"] == "nonnull":
                    pre = seq(pre,code("pointer_guard",expr("either",expr("negate",value),cell(offset(value,3)))))
                return pre, expr("nonzero", value)
            if node["rule"] == "null-pointer":
                return pre, lit(0)
            if node["rule"] == "congruent-modulo-destination-width":
                self.scalar(node["type"])
                return pre, expr("convert", 2**node["type"]["bits"], value)
            raise Unsupported("unrecognized conversion")
        if op == "binary":
            if node["requires"]:
                raise Unsupported("arithmetic guards require an extended proof rule")
            lp, left = self.expression(node["left"])
            rp, right = self.expression(node["right"])
            operator = node["operator"]
            if operator in {"&&", "||"}:
                address = self.temporary(node)
                condition = left if operator == "&&" else expr("negate", left)
                return seq(lp, code("branch", condition, seq(rp, write(address, expr("nonzero", right))),
                    write(address, lit(0 if operator == "&&" else 1)))), cell(address)
            if operator == ",":
                return seq(lp, rp), right
            pre = seq(lp, rp)
            for operand,value in ((node["left"],left),(node["right"],right)):
                if operand["type"]["kind"] in {"pointer","null"}:
                    pre = seq(pre,code("pointer_guard",expr("either",expr("negate",value),cell(offset(value,3)))))
            if operator in {"+", "-", "*"}:
                self.scalar(node["type"])
                return pre, expr({"+": "add", "-": "subtract", "*": "multiply"}[operator], 2**node["type"]["bits"], left, right)
            if operator in {"==", "!=", "<", "<=", ">", ">="}:
                if operator in {">", ">="}:
                    left, right = right, left
                result = expr({"==": "equal", "!=": "equal", "<": "less", ">": "less", "<=": "less_equal", ">=": "less_equal"}[operator], left, right)
                return pre, expr("negate", result) if operator == "!=" else result
            raise Unsupported("binary operation needs another algebra rule")
        if op == "unary" and node["operator"] == "!" and not node["requires"]:
            pre, value = self.expression(node["operand"])
            return pre, expr("negate", value)
        if op == "assign":
            if node["operator"] != "=":
                raise Unsupported("compound assignments require explicit promotions/guards")
            pre, value = self.expression(node["value"])
            # Preserve RHS evaluation before target-side operations.
            temporary = self.temporary(node)
            pp, address = self.place(node["place"])
            return seq(pre, write(temporary, value), pp, self.access(address, initialized=False),
                       write(address, cell(temporary)), write(offset(address, 2), lit(1))), cell(temporary)
        if op == "conditional":
            cp, condition = self.expression(node["condition"])
            tp, consequent = self.expression(node["then"])
            ep, alternative = self.expression(node["else"])
            temporary = self.temporary(node)
            return seq(cp, code("branch", condition, seq(tp, write(temporary, consequent)), seq(ep, write(temporary, alternative)))), cell(temporary)
        if op=='aggregate-initialize':
            pre,record=self.record(node['receiver'])
            return seq(pre,code('require',equal(cell(record.address),lit(1)))),lit(0)
        if op=='trivial-copy':
            rp,destination=self.record(node['receiver'],unstarted=True)
            sp,source=self.record(node['value'])
            copies=[]
            for name,field in destination.fields.items():
                other=source.fields[name]
                copies.extend([self.access(lit(other.address)),write(field.address,cell(other.address)),
                    write(field.address+1,lit(1)),write(field.address+2,lit(1))])
            return seq(rp,sp,code('require',equal(cell(destination.address),lit(1))),*copies),lit(0)
        if op == 'record-initializer':
            pre, record = self.record(node['receiver'], unstarted=True)
            invocation = node['invocation']
            if node['mode'] in {'constructor','aggregate','trivial-copy'}:
                action, _ = self.expression(invocation)
                action = seq(action, write(record.address,lit(2)), write(record.address+1,lit(1)),
                             write(record.address+2,lit(1)), code('checkpoint'))
            else:
                arguments, preparation = [], []
                for argument in invocation['arguments']:
                    if argument['type']['kind'] == 'record':
                        ap, binding = self.record(argument)
                        preparation.append(ap); arguments.append(binding)
                    else:
                        ap, value = self.expression(argument)
                        temporary = self.temporary(argument)
                        preparation.extend([ap,write(temporary,value)]); arguments.append(cell(temporary))
                destination = self.temporary(invocation)
                action = seq(*preparation, code('invoke',self.function(invocation['target'],arguments,invocation,
                    result_destination=record),destination), code('require',equal(cell(record.address),lit(2))))
            return seq(pre,code('require',equal(cell(record.address),lit(1))),action), lit(0)
        if op == "call":
            if node['type']['kind'] == 'record':
                raise Unsupported('record call requires an explicit caller-owned result destination')
            arguments, pre = [], []
            for argument in node["arguments"]:
                if argument["type"]["kind"] == "record":
                    ap, binding = self.record(argument)
                    pre.append(ap)
                    arguments.append(binding)
                else:
                    ap, value = self.expression(argument)
                    temporary = self.temporary(argument)
                    pre.extend([ap, write(temporary, value)])
                    arguments.append(cell(temporary))
            destination = self.temporary(node)
            return seq(*pre, code("invoke", self.function(node["target"], arguments, node), destination)), cell(destination)
        if op == "allocate":
            if node["initializer"] is None:
                raise Unsupported("indeterminate dynamic initialization requires extra obligations")
            self.scalar(node["allocated_type"])
            binding = self.fresh(node["allocated_type"], node)
            self.allocations.append(binding.address)
            destination = self.temporary(node)
            failure = self.choice("allocation-failure", node)
            pre, value = self.expression(node["initializer"])
            initialization = seq(pre, write(binding.address,value), write(binding.address+1,lit(1)),
                                 write(binding.address+2,lit(1)), write(destination,lit(binding.address)))
            release_failed = code("branch",equal(cell(binding.address+1),lit(0)),write(binding.address+3,lit(0)),code("skip"))
            success = seq(block(binding.address),code("cleanup",initialization,release_failed))
            allocation = code("branch", failure, code("finish", 2, lit(0), lit(self.type_tag({"kind": "external-exception", "cpp": "std::bad_alloc"}))), success)
            return allocation, cell(destination)
        if op == "deallocate":
            pre, pointer = self.expression(node["pointer"])
            release = seq(self.access(pointer, initialized=False), write(offset(pointer,1), lit(0)), write(offset(pointer,3), lit(0)))
            # Only scalar-new block identities can be released by scalar delete.
            allocated = expr("allocated", pointer)
            release = seq(code("require", allocated), release)
            return seq(pre, code("branch", pointer, release, code("skip"))), lit(0)
        if op == "throw":
            pre, value = self.expression(node["value"])
            failure = self.choice("exception-storage-failure", node)
            return seq(pre, code("branch", failure, code("finish",3,lit(0),lit(0)),
                code("finish",2,value,lit(self.type_tag(node["exception_type"]))))), lit(0)
        if op == "destroy":
            pre, record = self.record(node["receiver"])
            invocation, _ = self.expression(node["invocation"]) if node['invocation'] is not None else (code('skip'),lit(0))
            end_fields = seq(*(write(field.address+1,lit(0)) for field in reversed(list(record.fields.values()))), write(record.address,lit(4)))
            return seq(pre, code("require", equal(cell(record.address),lit(2))), write(record.address,lit(3)),
                       write(record.address+1,lit(0)),
                       code("cleanup", invocation, end_fields)), lit(0)
        from .subobjects import SUBOBJECT_OPS, reify_expression as reify_subobject_expr
        if op in SUBOBJECT_OPS:
            return reify_subobject_expr(self, node)
        from .intrusive import INTRUSIVE_OPS, reify_expression as reify_intrusive_expr
        if op in INTRUSIVE_OPS:
            return reify_intrusive_expr(self, node)
        from .dispatch import DISPATCH_OPS, reify_expression as reify_dispatch_expr
        if op in DISPATCH_OPS:
            return reify_dispatch_expr(self, node)
        raise Unsupported("no lifetime algebra expression rule for " + op)

    def statement(self, node):
        if node is None:
            return code("skip")
        if isinstance(node, list):
            return seq(*(self.statement(child) for child in node))
        op = node["op"]
        if op=='nrvo-body':return self.statement(node['body'])
        if op=='nrvo-return':
            if self.nrvo is None:raise Unsupported('NRVO return lacks its actual alternative context')
            if self.nrvo['alternative']=='elide':
                candidate=self.environment[node['candidate']]
                if candidate is not self.result_destination:raise Unsupported('NRVO candidate must alias caller result')
                return seq(code('require',equal(cell(candidate.address),lit(2))),
                    write(self.nrvo['returned'],lit(1)),code('checkpoint'),code('finish',1,lit(0),lit(0)))
            action,_=self.expression(node['copy']);record=self.result_destination
            return seq(action,write(record.address,lit(2)),write(record.address+1,lit(1)),
                write(record.address+2,lit(1)),code('checkpoint'),code('finish',1,lit(0),lit(0)))
        if op in {'defaulted-body','native-lifecycle-body','borrowed-entry-boundary','template-specialization-boundary','unwinding-boundary'}:return self.statement(node['body'])
        if op == 'full-expression':
            previous = self.temporary_active
            self.temporary_active = []
            try:
                body = self.statement(node['body'])
                cleanup = code('skip')
                for destructor in reversed(self.temporary_active):
                    cleanup = code('cleanup',cleanup,self.protect_return_cleanup(destructor))
                return code('cleanup',body,cleanup)
            finally:
                self.temporary_active = previous
        if op == 'record-return':
            if self.result_destination is None:
                raise Unsupported('record-return has no caller-owned result allocation')
            pre, _ = self.expression(node['initializer'])
            return seq(pre,code('checkpoint'),code('finish',1,lit(0),lit(0)))
        if op == "scope":
            previous = self.active
            self.active = []
            body = seq(*(self.statement(child) for child in node["statements"]))
            cleanup = code("skip")
            # cleanup(body, destructor) also runs destructor on body's exception.
            for destructor in reversed(self.active):
                cleanup = code("cleanup", cleanup, self.protect_return_cleanup(destructor))
            self.active = previous
            return code("cleanup", body, cleanup)
        if op == "declare":
            variable = node["variable"]
            if variable["type"]["kind"] != "pointer":
                self.scalar(variable["type"])
            binding = self.fresh(variable["type"], node)
            self.environment[variable["id"]] = binding
            pre, value = self.expression(node["initializer"]) if node["initializer"] is not None else (code("skip"), lit(0))
            if node["initializer"] is None:
                raise Unsupported("uninitialized locals need a wider source rule")
            self.active.append(seq(write(binding.address+1,lit(0)),write(binding.address+3,lit(0))))
            return seq(block(binding.address), pre, write(binding.address,value), write(binding.address+1,lit(1)),write(binding.address+2,lit(1)))
        if op == "construct":
            variable = node["variable"]
            elided=self.nrvo and self.nrvo['alternative']=='elide'and self.nrvo['candidate']==variable['id']
            record = self.result_destination if elided else self.reserve_record(variable["type"], node)
            self.environment[variable["id"]] = record
            reserve_fields = []
            for binding in self.members(record):
                reserve_fields.append(block(binding.address))
            invocation, _ = self.expression(node["invocation"])
            destructor, _ = self.expression(node["cleanup"])
            releases = code('skip') if elided else seq(*(write(field.address+3,lit(0)) for field in self.members(record)),write(record.address+3,lit(0)))
            cleanup=code("branch", equal(cell(record.address+2),lit(1)), code("cleanup", destructor,releases),code("skip"))
            if elided:cleanup=code('branch',cell(self.nrvo['returned']),code('skip'),cleanup)
            self.active.append(cleanup)
            reserve_prefix=([code('require',equal(cell(record.address),lit(1)))] if elided
                            else [block(record.address,value=1),*reserve_fields])
            failed_fields = seq(*(seq(write(f.address+1,lit(0)),
                                      code('skip') if elided else write(f.address+3,lit(0)))
                                  for f in self.members(record)),
                                code('skip') if elided else write(record.address+3,lit(0)),
                                write(record.address,lit(4)))
            if node['invocation']['op'] == 'record-initializer':
                # A return object may be complete before a callee-local
                # destructor throws. That completed result must be destroyed
                # while the original exception is active, then released.
                success = self.temporary(node)
                failed = code('cleanup',code('branch',equal(cell(record.address),lit(2)),destructor,code('skip')),
                    seq(failed_fields,write(record.address+2,lit(0))))
                return seq(*reserve_prefix,write(success,lit(0)),
                    code('cleanup',seq(invocation,write(record.address,lit(2)),write(record.address+1,lit(1)),
                        write(record.address+2,lit(1)),write(success,lit(1)),code('checkpoint')),
                        code('branch',cell(success),code('skip'),failed)))
            return seq(*reserve_prefix,
                code("cleanup", seq(invocation,write(record.address,lit(2)),write(record.address+1,lit(1)),
                                    write(record.address+2,lit(1)),code("checkpoint")),
                     code("branch",equal(cell(record.address),lit(2)),code("skip"),failed_fields)))
        if op == 'construct-subobject':
            pre, record = self.record(node['receiver'], unstarted=True)
            invocation, _ = self.expression(node['invocation'])
            failed = seq(*(write(field.address+1,lit(0)) for field in self.members(record)),write(record.address,lit(4)))
            return seq(pre, code('require', equal(cell(record.address),lit(0))), write(record.address,lit(1)),
                code('cleanup',seq(invocation,write(record.address,lit(2)),write(record.address+1,lit(1)),
                                   write(record.address+2,lit(1)),code('checkpoint')),
                    code('branch',equal(cell(record.address),lit(2)),code('skip'),failed)))
        if op in {'constructor-body','destructor-body'}:
            body = self.statement(node['body'])
            cleanup = code('skip')
            for destruction in node['cleanups']:
                # Metadata is checked by the dialect validator; calls retain the
                # real destructor bodies and normal/exceptional cleanup algebra.
                pre, record = self.record(destruction['receiver'], unstarted=True)
                destroy, _ = self.expression(destruction)
                selected = (seq(pre,code('branch',equal(cell(record.address+2),lit(1)),destroy,code('skip')))
                            if op == 'constructor-body' else destroy)
                cleanup = code('cleanup',cleanup,selected)
            if op == 'destructor-body':
                return code('cleanup',body,cleanup)
            result = self.temporary(node)
            success = self.temporary(node)
            return seq(write(success,lit(0)), code('cleanup',seq(code('invoke',body,result),write(success,lit(1))),
                code('branch',equal(cell(success),lit(0)),cleanup,code('skip'))))
        if op == "initialize-field":
            if node["value"] is None:
                raise Unsupported("uninitialized record fields require additional erroneous/indeterminate rules")
            pre, pointer = self.place(node["field"])
            vp, value = self.expression(node["value"]) if node["value"] is not None else (code("skip"),lit(0))
            return seq(pre,vp,write(pointer,value),write(offset(pointer,1),lit(1)),write(offset(pointer,2),lit(int(node["value"] is not None))))
        if op == "evaluate":
            return self.expression(node["expression"])[0]
        if op == "return":
            pre,value = self.expression(node["value"]) if node["value"] is not None else (code("skip"),lit(0))
            return seq(pre,code("checkpoint"),code("finish",1,value,lit(0)))
        if op=='record-reference-return':
            pre,binding=self.record(node['receiver'])
            return seq(pre,code('checkpoint'),code('finish',1,lit(binding.address),lit(0)))
        if op == "if":
            pre,condition=self.expression(node["condition"])
            return seq(pre,code("branch",condition,self.statement(node["then"]),self.statement(node["else"])))
        if op == 'while':
            from .loops import condition as invariant
            if len(self.call_stack) != 1 or node['id'] not in self.loop_policies:
                raise Unsupported('callee loop needs its own entry-state induction rule')
            policy = self.loop_policies[node['id']]
            current = {parameter['name']: cell(self.root_bindings[parameter['id']].address)
                       for parameter in self.root['parameters']}
            entry = {parameter['name']: self.root_arguments[index]
                     for index, parameter in enumerate(self.root['parameters'])}
            pre, test = self.expression(node['condition'])
            pre = seq(*(code('assertion', invariant(item, current, entry))
                        for item in policy['predicates']), pre)
            body = self.statement(node['body'])
            program = code('unroll', policy['bound'], pre, test, body)
            self.loops.append({'node': node['id'], 'source': node['source'], 'bound': policy['bound'],
                               'program': program, 'pre': pre, 'condition': test, 'body': body})
            return program
        if op == "try":
            body=self.statement(node["body"])
            handler=code("finish",2,cell(1),cell(3))
            for clause in reversed(node["handlers"]):
                prefix=[];previous=dict(self.environment)
                if clause["variable"] is not None:
                    variable=clause["variable"];self.scalar(variable["type"])
                    binding=self.fresh(variable["type"],clause);self.environment[variable["id"]]=binding
                    prefix=[block(binding.address,alive=1,initialized=1),write(binding.address,cell(1))]
                selected=seq(*prefix,self.statement(clause["body"]))
                if clause["variable"] is not None:
                    selected=code("cleanup",selected,seq(write(binding.address+1,lit(0)),write(binding.address+3,lit(0))))
                self.environment=previous
                condition=lit(1) if clause["exception_type"] is None else equal(cell(3),lit(self.type_tag(clause["exception_type"])))
                handler=code("branch",condition,selected,handler)
            return code("recover",body,handler)
        from .subobjects import SUBOBJECT_OPS, reify_statement as reify_subobject_stmt
        if op in SUBOBJECT_OPS:
            return reify_subobject_stmt(self, node)
        from .intrusive import INTRUSIVE_OPS, reify_statement as reify_intrusive_stmt
        if op in INTRUSIVE_OPS:
            return reify_intrusive_stmt(self, node)
        if op == "nop":
            return code("skip")
        raise Unsupported("no finite lifetime algebra statement rule for " + op)

    def protect_return_cleanup(self, destructor):
        if self.result_cleanup_node is None:
            return destructor
        destroy, _ = self.expression(self.result_cleanup_node)
        exceptional = code('finish',2,cell(1),cell(3))
        # [except.ctor]: destroy the returned object immediately when a return
        # temporary/local destructor throws, before unwinding earlier locals.
        completed=equal(cell(self.result_destination.address),lit(2))
        if self.nrvo and self.nrvo['alternative']=='elide':
            completed=expr('both',completed,cell(self.nrvo['returned']))
        return code('recover',destructor,code('branch',completed,
            code('cleanup',exceptional,destroy),exceptional))

    def function(self, identity, arguments, node, *, result_destination=None, nrvo_alternative=None):
        function=self.functions.get(identity)
        if not function or function["closure_status"]!="extracted":
            raise Unsupported("internal function has no complete source closure")
        if identity in self.call_stack:
            raise Unsupported("recursive lifetime proof requires induction")
        if len(arguments)!=len(function["parameters"]):
            raise Unsupported("source argument count differs from complete callee")
        if function['body']['op']=='nrvo-body'and nrvo_alternative is None:
            self.call_stack.append(identity);self.call_sites.append(node['id']if node else None)
            try:choice=self.choice('optional-nrvo-elision',function['body'])
            finally:self.call_stack.pop();self.call_sites.pop()
            previous_branch=self.branch_context
            alternatives=[]
            try:
                for alternative in ('elide','copy'):
                    self.branch_context=previous_branch+[{'kind':'nrvo','function_id':identity,
                        'node':function['body']['id'],'alternative':alternative}]
                    alternatives.append(self.function(identity,arguments,node,result_destination=result_destination,
                        nrvo_alternative=alternative))
            finally:self.branch_context=previous_branch
            return code('branch',choice,*alternatives)
        self.call_stack.append(identity)
        self.call_sites.append(node["id"] if node else None)
        previous_environment,previous_active=self.environment,self.active
        previous_result=self.result_destination
        previous_result_cleanup=self.result_cleanup_node
        previous_nrvo=self.nrvo
        previous_subobject_slots=self.__dict__.get('_subobject_slots')
        previous_intrusive_state=self.__dict__.get('_intrusive_state')
        self.nrvo=None
        self.result_destination=result_destination
        self.result_cleanup_node=None
        self._subobject_slots={}
        self._intrusive_state={'lists':{},'hooks':{}}
        if function['result_type']['kind']=='record' and (result_destination is None or result_destination.type!=function['result_type']):
            raise Unsupported('record callee requires an exact caller-owned result destination')
        if result_destination is not None:
            from cpp_contracts.ir.schema import walk_nodes
            returns=[item for item in walk_nodes(function['body']) if item['op']in{'record-return','nrvo-return'}]
            if len(returns)!=1:
                raise Unsupported('record callee needs one source-bound return cleanup occurrence')
            self.result_cleanup_node=returns[0]['cleanup']
        self.environment,self.active={},[]
        prefix=[]
        if nrvo_alternative is not None:
            self.nrvo={'alternative':nrvo_alternative,'candidate':function['body']['candidate']['id'],
                       'returned':self.temporary(function['body'])}
            prefix.append(write(self.nrvo['returned'],lit(0)))
        parameter_cleanup=[]
        try:
            for index,(parameter,value) in enumerate(zip(function["parameters"],arguments)):
                if parameter['type']['kind']=='record':
                    if (not isinstance(value,Binding) or getattr(value,'parameter',None)!={
                            'function_id':identity,'index':index,'source':parameter['source']}
                            or value.type!=parameter['type']):
                        raise Unsupported('by-value record parameter requires its actual constructed argument object')
                    self.environment[parameter['id']]=value
                    self.environment[value.parameter_variable]=value
                    prefix.append(write(value.parameter_entered,lit(1)))
                    destructor,_=self.expression(value.parameter_cleanup)
                    releases=seq(*(write(field.address+3,lit(0))for field in self.members(value)),write(value.address+3,lit(0)))
                    early=code('cleanup',destructor,releases)
                    parameter_cleanup.append(code('branch',value.parameter_late,code('skip'),self.protect_return_cleanup(early)))
                elif parameter["type"]["kind"]=="reference":
                    if not isinstance(value,Binding):raise Unsupported("record alias argument missing")
                    self.environment[parameter["id"]]=value
                else:
                    if isinstance(value,Binding):raise Unsupported("record passed to scalar parameter")
                    if parameter["type"]["kind"]!="pointer":self.scalar(parameter["type"])
                    binding=self.fresh(parameter["type"],node)
                    self.origins[-1]['parameter']={'function_id':identity,'parameter_id':parameter['id'],
                        'index':index,'source':parameter['source']}
                    self.environment[parameter["id"]]=binding
                    prefix += [block(binding.address,alive=1,initialized=1),write(binding.address,value)]
                    parameter_cleanup.append(seq(write(binding.address+1,lit(0)),write(binding.address+3,lit(0))))
            self.call_bindings.append({'function_id':identity,
                'call_context':{'functions':list(self.call_stack),'sites':list(self.call_sites)},
                'parameters':[{'id':parameter['id'],'index':index,'address':self.environment[parameter['id']].address,
                    'alias':parameter['type']['kind']=='reference'} for index,parameter in enumerate(function['parameters'])]})
            if self.branch_context:self.call_bindings[-1]['branch_context']=copy.deepcopy(self.branch_context)
            if result_destination is not None:
                self.call_bindings[-1]['result_destination']={'address':result_destination.address,
                    'type_id':result_destination.type['id'],'call_node':node['id']}
            if identity == self.root["id"]:
                self.root_bindings = dict(self.environment)
            from .subobjects import preallocate_placement_reify
            placement_init=preallocate_placement_reify(self,function["body"])
            if placement_init != code("skip"):
                prefix.append(placement_init)
            body=self.statement(function["body"])
            if function["result_type"]["kind"] != "void":
                body=seq(body,code("require",lit(0)))
            result=seq(*prefix,code("cleanup",body,seq(code("checkpoint"),*reversed(parameter_cleanup))))
            return code("nonthrowing",result) if function["noexcept"] else result
        finally:
            self.environment,self.active=previous_environment,previous_active
            self.result_destination=previous_result
            self.result_cleanup_node=previous_result_cleanup
            self.nrvo=previous_nrvo
            if previous_subobject_slots is None:
                self.__dict__.pop('_subobject_slots',None)
            else:
                self._subobject_slots=previous_subobject_slots
            if previous_intrusive_state is None:
                self.__dict__.pop('_intrusive_state',None)
            else:
                self._intrusive_state=previous_intrusive_state
            self.call_stack.pop()
            self.call_sites.pop()

    def resolve_allocated(self, value):
        if not isinstance(value, tuple):
            return value
        if value[0] == "checkpoint":
            return self.checkpoint()
        if value[0] == "allocated":
            pointer = self.resolve_allocated(value[1])
            result = lit(0)
            for address in self.allocations:
                result = expr("either", result, equal(pointer,lit(address)))
            return result
        return tuple(self.resolve_allocated(part) for part in value)

    def type_expression(self, node, record):
        op = node["op"]
        if op == "literal" and isinstance(node["value"], (int,bool)) and node["value"] >= 0:
            return lit(int(node["value"]))
        if op in {"to-math", "old"}:
            if op == "old":raise Unsupported("entry snapshots in type invariants need another rule")
            return self.type_expression(node["value"],record)
        if op == "field" and node["base"].get("op") == "symbol" and node["base"]["name"] == "self":
            if node["base"]["type"]["id"] != record.type["id"] or node["name"] not in record.fields:
                raise Unsupported("type invariant field does not bind exact source record")
            if record.fields[node["name"]].type["kind"] not in {"integer","bool"}:
                raise Unsupported("pointer-valued type invariant needs pointer-value semantics")
            return cell(record.fields[node["name"]].address)
        if op == "unary!":return expr("negate",self.type_expression(node["value"],record))
        if "left" in node and "right" in node:
            left,right=self.type_expression(node["left"],record),self.type_expression(node["right"],record)
            if op in {">",">="}:left,right=right,left
            name={"==":"equal","!=":"equal","<":"less",">":"less","<=":"less_equal",">=":"less_equal","&&":"both","||":"either"}.get(op)
            if name:
                result=expr(name,left,right)
                return expr("negate",result) if op=="!=" else result
        raise Unsupported("type invariant needs a checked field/arithmetic rule: "+op)

    def checkpoint(self):
        conditions=[];owners=[]
        for record in self.records:
            policy=self.type_contracts.get(record.type["id"])
            if policy is None:continue
            if policy["usr"]!=record.type["usr"]:raise Unsupported("type contract canonical USR differs")
            active=equal(cell(record.address),lit(2))
            invariants=both(*(self.type_expression(p,record) for p in policy["predicates"]["invariant"]))
            def referenced_fields(node):
                if isinstance(node,dict):
                    if node.get("op")=="field":yield node["name"]
                    for child in node.values():yield from referenced_fields(child)
                elif isinstance(node,list):
                    for child in node:yield from referenced_fields(child)
            for name in set(referenced_fields(policy["predicates"]["invariant"])):
                field_binding=record.fields[name]
                invariants=both(invariants,cell(field_binding.address+1),cell(field_binding.address+2),cell(field_binding.address+3))
            conditions.append(expr("either",expr("negate",active),invariants))
            for ghost in policy["predicates"]["ghost"]:
                if ghost["op"]!="owns" or len(ghost["arguments"])!=1:
                    raise Unsupported("only owned scalar pointer fields have a separation rule")
                field=ghost["arguments"][0]
                if field.get("op")!="field" or field["type"]["kind"]!="pointer":
                    raise Unsupported("ownership needs an exact scalar-pointer field")
                if field["base"].get("op")!="symbol" or field["base"]["name"]!="self" or field["base"]["type"]["id"]!=record.type["id"] or field["name"] not in record.fields:
                    raise Unsupported("ownership field does not bind exact source record")
                field_binding=record.fields[field["name"]]
                conditions.append(expr("either",expr("negate",active),both(cell(field_binding.address+1),cell(field_binding.address+2),cell(field_binding.address+3))))
                pointer=cell(field_binding.address)
                valid=lit(0)
                for address in self.allocations:valid=expr("either",valid,equal(pointer,lit(address)))
                valid=both(valid,cell(offset(pointer,1)),cell(offset(pointer,3)))
                conditions.append(expr("either",expr("negate",active),expr("either",expr("negate",pointer),valid)))
                owners.append((active,pointer))
        for i,(active,pointer) in enumerate(owners):
            for other_active,other_pointer in owners[i+1:]:
                conditions.append(expr("negate",both(active,other_active,pointer,equal(pointer,other_pointer))))
        return code("assertion",both(*conditions)) if conditions else code("skip")

    def encoded(self):
        return serialize(self.program)


def serialize(value):
    if isinstance(value,int):return str(value)
    return "("+" ".join(serialize(part) if not isinstance(part,str) else part for part in value)+")"
