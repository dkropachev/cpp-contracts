"""Independent finite actual-AST call interpretation, never inferred from V."""

import copy

from .generate import Unsupported, unsigned
from .state import AstState, action, followed, number, read, save, source_type, term, may_fallthrough


class AstClosure(AstState):
    """Inline original captured definitions under explicit source call contexts."""

    def __init__(self, observation):
        self.definitions = observation.get("definitions", {})
        self.record_definitions = observation.get("records", {})
        self.environment, self.active = {}, []
        self.objects, self.allocations, self.inputs, self.exception_types = [], [], [], {}
        self.next_address = 2048
        self.functions, self.sites = [], []
        self.calls = []
        parameters = [n for n in observation["tree"]["children"] if n["kind"] == "ParmDecl"]
        if not unsigned(observation["result_type"]) or any(not unsigned(n["type"]) for n in parameters):
            raise Unsupported("source closure root requires unsigned32/64 by-value inputs/result")
        for parameter in parameters:
            self.inputs.append({"kind": "source-parameter", "type": source_type(parameter["type"]),
                                "name": parameter["declaration_name"]})
        arguments = [term("argument_value", i) for i in range(len(parameters))]
        self.program = self.resolve(self.function(observation, arguments, None))

    def context(self):
        return {"functions": list(self.functions), "sites": copy.deepcopy(self.sites)}

    def object(self, node, kind, **extra):
        return super().object(node, kind, call_context=self.context(), **extra)

    def choice(self, kind, node):
        value = super().choice(kind, node)
        self.inputs[-1]["call_context"] = self.context()
        return value

    def function(self, observation, arguments, site, receiver=None):
        identity, tree = observation["target_id"], observation["tree"]
        if identity in self.functions:
            raise Unsupported("recursive source closure needs a checked induction rule")
        if observation["is_lambda"] or not self.callable_kind(tree["kind"], receiver):
            raise Unsupported("source closure currently needs ordinary explicit free function bodies")
        parameters = [n for n in tree["children"] if n["kind"] == "ParmDecl"]
        bodies = [n for n in tree["children"] if n["kind"] == "CompoundStmt"]
        extras = [node for node in tree["children"] if node["kind"] not in {"ParmDecl", "CompoundStmt"}]
        if len(bodies) != 1 or len(parameters) != len(arguments):
            raise Unsupported("source callable attributes/default arguments/body shape need another rule")
        result_type = observation["result_type"]
        if not self.callable_result(result_type):
            raise Unsupported("source callee result needs unsigned32/64 or void")
        if result_type["clang_kind"] != 2 and may_fallthrough(bodies[0]):
            raise Unsupported("non-void source function may fall through without a returned value")
        previous = self.environment, self.active, getattr(self, "result_type", None), getattr(self, "receiver", None)
        self.environment, self.active, self.result_type = {}, [], result_type
        self.receiver = receiver
        self.functions.append(identity)
        self.sites.append(site)
        self.calls.append(self.context())
        prefix, cleanup = [], []
        try:
            for index, (parameter, value) in enumerate(zip(parameters, arguments)):
                if any(child["kind"] != "TypeRef" for child in parameter["children"]):
                    raise Unsupported("source callee default/attribute parameters need another rule")
                if isinstance(value, dict):
                    self.bind_record_parameter(parameter, value)
                    continue
                source_type(parameter["type"])
                root = len(self.functions) == 1
                binding = self.object(parameter, "parameter" if root else "callee-parameter", parameter=index + int(receiver is not None))
                self.bind(parameter, binding)
                prefix.extend([self.reserve(binding, alive=1, initialized=1), save(binding["address"], value)])
                cleanup.append(self.end(binding))
            body = self.callable_body(observation, extras, bodies[0], receiver)
            result = followed(*prefix, action("finally_do", body, followed(*reversed(cleanup))))
            return action("noexcept_body", result) if observation["noexcept"] else result
        finally:
            self.functions.pop()
            self.sites.pop()
            self.environment, self.active, self.result_type, self.receiver = previous

    @staticmethod
    def callable_kind(kind, receiver):
        return kind == "FunctionDecl" and receiver is None

    @staticmethod
    def callable_result(result_type):
        return result_type["clang_kind"] == 2 or unsigned(result_type)

    @staticmethod
    def callable_prefix(observation, extras, receiver):
        if extras:
            raise Unsupported("source callable attributes/initializer shape needs another rule")
        return action("nothing")

    def callable_body(self, observation, extras, body, receiver):
        return followed(self.callable_prefix(observation, extras, receiver), self.statement(body))

    def bind_record_parameter(self, parameter, binding):
        raise Unsupported("source record reference parameters need an independent record rule")

    @staticmethod
    def pure_argument(node):
        if node["kind"] in {"CallExpr", "CXXNewExpr", "CXXDeleteExpr", "CXXThrowExpr", "CompoundAssignOperator"}:
            return False
        if node.get("operator") in {"=", "++", "--"}:
            return False
        return all(AstClosure.pure_argument(child) for child in node["children"])

    def expression(self, node):
        if node["kind"] != "CallExpr":
            return super().expression(node)
        identity = node.get("callee")
        arguments = node.get("arguments")
        if identity not in self.definitions or arguments is None:
            raise Unsupported("actual source call has no independently captured definition/arguments")
        if len(arguments) > 1 and not all(self.pure_argument(n) for n in arguments):
            raise Unsupported("multiple effectful source arguments need all permitted evaluation orders")
        prefix, values = [], []
        for argument in arguments:
            pre, value = self.expression(argument)
            temporary = self.fresh_address()
            prefix.extend([pre, save(temporary, value)])
            values.append(read(temporary))
        destination = self.fresh_address()
        body = self.function(self.definitions[identity], values, node["source"])
        return followed(*prefix, action("call_function", body, destination)), read(destination)

    def statement(self, node):
        if node["kind"] == "ReturnStmt" and not node["children"]:
            if self.result_type["clang_kind"] != 2:
                raise Unsupported("empty return in nonvoid source callable")
            return action("exit_with", 1, number(0), number(0))
        return super().statement(node)


def ir_context(context, target):
    """Join original source call sites to actual IR IDs, never reify from V."""
    from cpp_contracts.ir.schema import walk_nodes
    functions, sites = context["functions"], context["sites"]
    if not functions or functions[0] != target.root["id"] or len(functions) != len(sites) or sites[0] is not None:
        raise Unsupported("source call context lacks the actual root")
    translated = [None]
    for index in range(1, len(functions)):
        parent = target.functions.get(functions[index - 1])
        site = sites[index]
        if isinstance(site, dict) and "implicit_field_cleanup" in site:
            descriptor = site["implicit_field_cleanup"]
            candidates = []
            if parent and descriptor["parent_function_id"] == parent["id"]:
                for wrapper in walk_nodes(parent["body"]):
                    if wrapper["op"] not in {"constructor-body", "destructor-body"}:
                        continue
                    for cleanup, origin in zip(wrapper["cleanups"], wrapper["cleanup_origins"]):
                        invocation = cleanup["invocation"]
                        if (origin["parent_function_id"] == parent["id"]
                                and origin["field_usr"] == descriptor["field_usr"]
                                and origin["field_source"] == descriptor["field_source"]
                                and origin["cleanup_node_id"] == cleanup["id"]
                                and origin["invocation_node_id"] == invocation["id"]
                                and cleanup["receiver"]["field_usr"] == descriptor["field_usr"]
                                and invocation["target"] == functions[index]):
                            candidates.append(invocation)
        else:
            candidates = [node for node in walk_nodes(parent["body"]) if node["op"] == "call"
                          and node["target"] == functions[index] and node["source"] == site] if parent else []
        if len(candidates) != 1:
            raise Unsupported("original canonical call/site has no unique actual IR call")
        translated.append(candidates[0]["id"])
    return {"functions": list(functions), "sites": translated}


def closure_objects(source, target):
    """Complete finite scalar object bijection under canonical source contexts."""
    from cpp_contracts.ir.schema import walk_nodes
    functions = target.functions
    for context in source.calls:
        ir_context(context, target)  # Also check empty callees with no storage.
    layouts = target.record_layout()
    source_records = {obj["address"]: obj for obj in source.objects if obj["kind"] == "record"}
    joined_records = {}
    for address, obj in source_records.items():
        context = ir_context(obj["call_context"], target)
        candidates = [layout for layout in layouts if layout["call_context"] == context
                      and layout["source"] == obj["source"] and layout["type_id"] == obj["type"]["id"]
                      and layout["usr"] == obj["type"]["usr"] and layout["field_path"] == obj["field_path"]]
        if len(candidates) != 1:
            raise Unsupported("source original record has no unique canonical IR construction/layout")
        parent = obj["parent_address"]
        expected_parent = joined_records[parent]["address"] if parent is not None and parent in joined_records else None
        if (parent is not None and parent not in joined_records or candidates[0]["parent_address"] != expected_parent
                or candidates[0]["root_address"] != (joined_records[obj["root_address"]]["address"] if parent is not None else candidates[0]["address"])):
            raise Unsupported("source canonical subobject parent/root differs from actual IR layout")
        joined_records[address] = candidates[0]
    pairs = []
    for obj in source.objects:
        context = ir_context(obj["call_context"], target)
        function = functions[context["functions"][-1]]
        origins = [origin for origin in target.origins if origin["call_context"] == context]
        if obj["kind"] == "record":
            layout = joined_records[obj["address"]]
            candidates = [origin for origin in origins if origin["address"] == layout["address"]]
        elif obj["kind"] == "field":
            layout = joined_records[obj["record"]]
            field = layout["fields"].get(obj["field_name"])
            if field is None or field["source"] != obj["source"] or field["usr"] != obj["field_usr"]:
                raise Unsupported("source original FieldDecl differs from canonical IR record field")
            candidates = [origin for origin in origins if origin["address"] == field["address"]
                          and origin["field_path"] == obj["field_path"] and origin["parent_address"] == layout["address"]
                          and origin["root_address"] == joined_records[obj["root_address"]]["address"]]
        elif obj["kind"] in {"parameter", "callee-parameter"}:
            index = obj["parameter"]
            if index >= len(function["parameters"]):
                raise Unsupported("source callable parameter count differs from actual IR")
            parameter = function["parameters"][index]
            if parameter["source"] != obj["source"]:
                raise Unsupported("source callable parameter declaration differs from actual IR")
            candidates = [origin for origin in origins if origin.get("parameter") == {
                "function_id": function["id"], "parameter_id": parameter["id"], "index": index,
                "source": obj["source"]}]
        elif obj["kind"] == "allocation":
            candidates = [origin for origin in origins if origin["address"] in target.allocations
                          and origin["source"] == obj["source"]]
        else:
            declarations = [node for node in walk_nodes(function["body"])
                            if node["op"] in {"declare", "catch"} and node["variable"] is not None
                            and node["variable"]["source"] == obj["source"]]
            if len(declarations) != 1:
                raise Unsupported("source local has no unique declaration in its canonical IR callable")
            candidates = [origin for origin in origins if origin["node"] == declarations[0]["id"]]
        if len(candidates) != 1 or candidates[0]["type"] != obj["type"]:
            raise Unsupported("source object lacks a unique same-machine-type IR origin")
        pairs.append({"ast": obj["address"], "ir": candidates[0]["address"], "kind": obj["kind"],
                      "type": obj["type"], "source": obj["source"], "call_context": context})
    expected = set()
    for layout in layouts:
        expected.add(layout["address"])
        expected.update(field["address"] for field in layout["fields"].values())
    for origin in target.origins:
        function = functions[origin["call_context"]["functions"][-1]]
        nodes = {node["id"]: node for node in walk_nodes(function["body"])}
        node = nodes.get(origin["node"])
        if ("parameter" in origin or origin["address"] in target.allocations
                or node and node["op"] in {"declare", "catch"} and node["variable"] is not None):
            expected.add(origin["address"])
    addresses = [pair["ir"] for pair in pairs]
    if len(set(addresses)) != len(addresses) or set(addresses) != expected:
        raise Unsupported("source call/object relation is not a complete injective IR object cover")
    return pairs
