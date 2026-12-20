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

    def function(self, observation, arguments, site):
        identity, tree = observation["target_id"], observation["tree"]
        if identity in self.functions:
            raise Unsupported("recursive source closure needs a checked induction rule")
        if observation["is_lambda"] or tree["kind"] != "FunctionDecl":
            raise Unsupported("source closure currently needs ordinary explicit free function bodies")
        parameters = [n for n in tree["children"] if n["kind"] == "ParmDecl"]
        bodies = [n for n in tree["children"] if n["kind"] == "CompoundStmt"]
        if len(bodies) != 1 or len(tree["children"]) != len(parameters) + 1 or len(parameters) != len(arguments):
            raise Unsupported("source callable attributes/default arguments/body shape need another rule")
        result_type = observation["result_type"]
        if result_type["clang_kind"] != 2 and not unsigned(result_type):
            raise Unsupported("source callee result needs unsigned32/64 or void")
        if result_type["clang_kind"] != 2 and may_fallthrough(bodies[0]):
            raise Unsupported("non-void source function may fall through without a returned value")
        previous = self.environment, self.active, getattr(self, "result_type", None)
        self.environment, self.active, self.result_type = {}, [], result_type
        self.functions.append(identity)
        self.sites.append(site)
        prefix, cleanup = [], []
        try:
            for index, (parameter, value) in enumerate(zip(parameters, arguments)):
                if parameter["children"]:
                    raise Unsupported("source callee default/attribute parameters need another rule")
                source_type(parameter["type"])
                root = len(self.functions) == 1
                binding = self.object(parameter, "parameter" if root else "callee-parameter", parameter=index)
                self.bind(parameter, binding)
                prefix.extend([self.reserve(binding, alive=1, initialized=1), save(binding["address"], value)])
                cleanup.append(self.end(binding))
            body = self.statement(bodies[0])
            result = followed(*prefix, action("finally_do", body, followed(*reversed(cleanup))))
            return action("noexcept_body", result) if observation["noexcept"] else result
        finally:
            self.functions.pop()
            self.sites.pop()
            self.environment, self.active, self.result_type = previous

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
