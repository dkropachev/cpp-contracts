"""Bounded reference transitions for scalar IR; this is never a proof backend.

Traces can be compared with the original compiled C++. A normal concrete trace
does not discharge source correspondence, safety for all inputs, or progress.
"""

from dataclasses import dataclass, asdict

from .schema import IRError, validate


@dataclass(frozen=True)
class Pointer:
    object: str


class Completion(Exception):
    def __init__(self, kind, value=None, exception_type=None, node=None, reason=None):
        self.kind, self.value, self.exception_type = kind, value, exception_type
        self.node, self.reason = node, reason
        super().__init__(kind)


def _json(value):
    if isinstance(value, Pointer):
        return asdict(value)
    return value


def _compatible(left, right):
    if left["kind"] != right["kind"]:
        return False
    if left["kind"] == "integer":
        return (left["bits"], left["signed"], left["cpp"].removeprefix("const ")) == (
            right["bits"], right["signed"], right["cpp"].removeprefix("const "))
    return left == right


class Machine:
    def __init__(self, functions, step_limit, allocation_failure_at, dialect):
        self.functions = {function["id"]: function for function in functions}
        self.remaining = step_limit
        self.heap = {}
        self.trace = []
        self.allocations = 0
        self.allocation_failure_at = allocation_failure_at
        self.env = {}
        self.scopes = []
        self.dialect = dialect

    def event(self, event, node, **values):
        self.trace.append({"event": event, "node": node["id"] if node else None,
                           **{key: _json(value) for key, value in values.items()}})

    def tick(self, node):
        self.remaining -= 1
        if self.remaining < 0:
            raise Completion("unproved", node=node, reason="reference execution step bound exhausted")

    def undefined(self, node, reason):
        raise Completion("undefined", node=node, reason=reason)

    def reserve(self, type_, storage, node):
        identifier = "o" + str(len(self.heap))
        self.heap[identifier] = {"type": type_, "value": None, "initialized": False,
                                 "alive": False, "storage_alive": True, "storage": storage}
        self.event("reserve-storage", node, object=identifier, storage=storage)
        return Pointer(identifier)

    def begin(self, pointer, value, initialized, node):
        self.heap[pointer.object].update(alive=True, value=value, initialized=initialized)
        self.event("begin-lifetime", node, object=pointer.object, value=value)

    def fresh(self, type_, value, initialized, storage, node):
        pointer = self.reserve(type_, storage, node)
        self.begin(pointer, value, initialized, node)
        return pointer

    def end(self, pointer, node):
        self.heap[pointer.object]["alive"] = False
        self.event("end-lifetime", node, object=pointer.object)

    def release(self, pointer, node):
        self.heap[pointer.object]["storage_alive"] = False
        self.event("release-storage", node, object=pointer.object)

    def pointer_value(self, value, node):
        if isinstance(value, Pointer) and not self.heap[value.object]["storage_alive"]:
            raise Completion("incomplete", node=node, reason="invalid pointer value use is implementation-defined")
        return value

    def truth(self, value, node):
        return bool(self.pointer_value(value, node))

    def object(self, pointer, node, type_=None, *, require_lifetime=True):
        if not isinstance(pointer, Pointer) or pointer.object not in self.heap:
            self.undefined(node, "null or invalid pointer")
        obj = self.heap[pointer.object]
        if not obj["storage_alive"] or (require_lifetime and not obj["alive"]):
            self.undefined(node, "access outside object lifetime")
        if type_ is not None and not _compatible(obj["type"], type_):
            self.undefined(node, "type-incompatible object access")
        return obj

    def load(self, pointer, node):
        obj = self.object(pointer, node, node["type"])
        if not obj["initialized"]:
            if self.dialect == "c++26" and obj["storage"] == "automatic":
                raise Completion("erroneous", node=node, reason="read of erroneous uninitialized automatic scalar")
            self.undefined(node, "read of indeterminate scalar")
        self.event("load", node, object=pointer.object, value=obj["value"])
        return obj["value"]

    def store(self, pointer, value, node, type_):
        obj = self.object(pointer, node, type_)
        obj.update(value=value, initialized=True)
        self.event("store", node, object=pointer.object, value=value)

    def integral(self, value, type_, node, overflow=False):
        if type_["kind"] == "bool":
            return int(bool(value))
        bits, signed = type_["bits"], type_["signed"]
        minimum, maximum = (-(1 << (bits - 1)), (1 << (bits - 1)) - 1) if signed else (0, (1 << bits) - 1)
        if overflow and signed and not minimum <= value <= maximum:
            self.undefined(node, "signed arithmetic overflow")
        value %= 1 << bits
        return value - (1 << bits) if signed and value >= (1 << (bits - 1)) else value

    def binary(self, operator, left, right, type_, node):
        if operator in {"==", "!=", "<", "<=", ">", ">="}:
            for value in (left, right):
                self.pointer_value(value, node)
            if operator == "==":
                return int(left == right)
            if operator == "!=":
                return int(left != right)
            if operator == "<":
                return int(left < right)
            if operator == "<=":
                return int(left <= right)
            if operator == ">":
                return int(left > right)
            if operator == ">=":
                return int(left >= right)
        if operator in {"/", "%"}:
            if right == 0:
                self.undefined(node, "division by zero")
            if type_.get("signed") and left == -(1 << (type_["bits"] - 1)) and right == -1:
                self.undefined(node, "signed minimum divided by minus one")
            quotient = (abs(left) // abs(right)) * (-1 if (left < 0) != (right < 0) else 1)
            value = quotient if operator == "/" else left - quotient * right
        elif operator in {"<<", ">>"}:
            if right < 0 or right >= type_["bits"]:
                self.undefined(node, "shift count outside promoted left width")
            value = left << right if operator == "<<" else left >> right
        elif operator == "+":
            value = left + right
        elif operator == "-":
            value = left - right
        elif operator == "*":
            value = left * right
        elif operator == "&":
            value = left & right
        elif operator == "|":
            value = left | right
        elif operator == "^":
            value = left ^ right
        else:
            raise KeyError(operator)
        return self.integral(value, type_, node, overflow=operator in {"+", "-", "*"})

    def place(self, node):
        self.tick(node)
        if node["op"] == "variable":
            if node["variable"] not in self.env:
                self.undefined(node, "reference before declaration lifetime")
            return self.env[node["variable"]]
        if node["op"] == "deref":
            pointer = self.expression(node["pointer"])
            self.object(pointer, node, node["type"], require_lifetime=False)
            return pointer
        raise IRError("invalid place node")

    def expression(self, node):
        self.tick(node)
        op = node["op"]
        if op == "literal":
            return node["value"]
        if op == "load":
            return self.load(self.place(node["place"]), node)
        if op == "address":
            return self.place(node["place"])
        if op == "discard":
            if node["place"] is not None:
                self.place(node["place"])
            else:
                self.expression(node["expression"])
            return None
        if op == "convert":
            value = self.expression(node["value"])
            if node["rule"] in {"nonzero", "nonnull"}:
                return int(self.truth(value, node))
            if node["rule"] == "null-pointer":
                return None
            return self.integral(value, node["type"], node)
        if op == "unary":
            value = self.expression(node["operand"])
            operator = node["operator"]
            if operator == "!":
                return int(not self.truth(value, node))
            if operator == "+":
                if node["type"]["kind"] == "pointer":
                    return self.pointer_value(value, node)
            elif operator == "-":
                value = -value
            elif operator == "~":
                value = ~value
            else:
                raise KeyError(operator)
            return self.integral(value, node["type"], node, overflow=operator == "-")
        if op == "binary":
            left = self.expression(node["left"])
            operator = node["operator"]
            if operator == "&&" and not self.truth(left, node):
                return 0
            if operator == "||" and self.truth(left, node):
                return 1
            right = self.expression(node["right"])
            if operator in {"&&", "||"}:
                return int(self.truth(right, node))
            if operator == ",":
                return right
            return self.binary(operator, left, right, node["left"]["type"], node)
        if op == "assign":
            value = self.expression(node["value"])
            pointer = self.place(node["place"])
            if node["operator"] != "=":
                value = self.binary(node["operator"][:-1], self.load(pointer, node), value, node["place"]["type"], node)
            self.store(pointer, value, node, node["place"]["type"])
            return value
        if op == "conditional":
            return self.expression(node["then"] if self.truth(self.expression(node["condition"]), node) else node["else"])
        if op == "call":
            arguments = [self.expression(argument) for argument in node["arguments"]]
            return self.call(node["target"], arguments, node)
        if op == "allocate":
            self.allocations += 1
            if self.allocations == self.allocation_failure_at:
                raise Completion("exception", exception_type={"kind": "external-exception", "cpp": "std::bad_alloc"}, node=node)
            pointer = self.reserve(node["allocated_type"], "scalar-new", node)
            # Allocation precedes initialization; a throwing initializer releases
            # the storage before propagating its exception.
            try:
                value = self.expression(node["initializer"]) if node["initializer"] is not None else None
            except Completion as completion:
                if completion.kind == "exception":
                    self.release(pointer, node)
                    self.event("deallocate", node, object=pointer.object)
                raise
            self.begin(pointer, value, node["initializer"] is not None, node)
            return pointer
        if op == "deallocate":
            pointer = self.expression(node["pointer"])
            if pointer is not None:
                obj = self.object(pointer, node)
                if obj["storage"] != "scalar-new":
                    self.undefined(node, "delete of non-new object")
                self.end(pointer, node)
                self.release(pointer, node)
                self.event("deallocate", node, object=pointer.object)
            return None
        if op == "throw":
            value = self.expression(node["value"])
            self.event("throw", node, value=value)
            raise Completion("exception", value=value, exception_type=node["exception_type"], node=node)
        raise IRError("invalid expression node: " + op)

    def statement(self, node):
        if node is None:
            return
        if isinstance(node, list):
            for child in node:
                self.statement(child)
            return
        self.tick(node)
        op = node["op"]
        if op == "scope":
            self.scopes.append([])
            cleanup = True
            try:
                for child in node["statements"]:
                    self.statement(child)
            except Completion as completion:
                cleanup = completion.kind in {"return", "break", "continue", "exception"}
                raise
            finally:
                objects = self.scopes.pop()
                if cleanup:
                    for variable, pointer in reversed(objects):
                        self.end(pointer, node)
                        self.release(pointer, node)
                        del self.env[variable]
        elif op == "declare":
            variable = node["variable"]
            # Storage exists during initialization. Lifetime starts only after
            # initialization completes; a throwing initializer never begins it.
            pointer = self.reserve(variable["type"], "automatic", node)
            self.env[variable["id"]] = pointer
            try:
                value = self.expression(node["initializer"]) if node["initializer"] is not None else None
            except Completion as completion:
                if completion.kind == "exception":
                    self.release(pointer, node)
                del self.env[variable["id"]]
                raise
            self.begin(pointer, value, node["initializer"] is not None, node)
            self.scopes[-1].append((variable["id"], pointer))
        elif op == "evaluate":
            self.expression(node["expression"])
        elif op == "if":
            self.statement(node["then"] if self.truth(self.expression(node["condition"]), node) else node["else"])
        elif op == "while":
            while self.truth(self.expression(node["condition"]), node):
                try:
                    self.statement(node["body"])
                except Completion as completion:
                    if completion.kind == "break":
                        break
                    if completion.kind != "continue":
                        raise
        elif op == "return":
            value = self.expression(node["value"]) if node["value"] is not None else None
            raise Completion("return", value=value, node=node)
        elif op in {"break", "continue"}:
            raise Completion(op, node=node)
        elif op == "try":
            try:
                self.statement(node["body"])
            except Completion as completion:
                if completion.kind != "exception":
                    raise
                for handler in node["handlers"]:
                    if handler["exception_type"] is None or _compatible(handler["exception_type"], completion.exception_type):
                        variable = handler["variable"]
                        if variable:
                            pointer = self.fresh(variable["type"], completion.value, True, "exception-parameter", handler)
                            self.env[variable["id"]] = pointer
                        cleanup = True
                        try:
                            self.event("catch", handler, value=completion.value)
                            self.statement(handler["body"])
                        except Completion as abrupt:
                            cleanup = abrupt.kind in {"return", "break", "continue", "exception"}
                            raise
                        finally:
                            if variable and cleanup:
                                self.end(pointer, handler)
                                self.release(pointer, handler)
                                del self.env[variable["id"]]
                        break
                else:
                    raise
        elif op != "nop":
            raise IRError("invalid statement node: " + op)

    def call(self, identity, arguments, node=None):
        function = self.functions.get(identity)
        if not function or function["closure_status"] != "extracted" or function["extraction_status"] != "extracted":
            raise Completion("incomplete", node=node, reason="callee has no complete extracted dependency closure")
        if len(arguments) != len(function["parameters"]):
            raise IRError("incorrect argument count")
        previous_env, previous_scopes = self.env, self.scopes
        self.env, self.scopes = {}, [[]]
        self.event("call", node, target=identity)
        cleanup = True
        try:
            for variable, value in zip(function["parameters"], arguments):
                pointer = self.fresh(variable["type"], value, True, "parameter", node)
                self.env[variable["id"]] = pointer
                self.scopes[0].append((variable["id"], pointer))
            try:
                self.statement(function["body"])
            except Completion as completion:
                if completion.kind == "return":
                    self.event("return", completion.node, value=completion.value)
                    return completion.value
                if completion.kind == "exception" and function["noexcept"]:
                    raise Completion("terminate", node=completion.node, reason="exception escaped noexcept function")
                raise
            if function["result_type"]["kind"] != "void":
                self.undefined(function["body"], "non-void function reached end without returning")
            return None
        except Completion as completion:
            cleanup = completion.kind in {"return", "exception"}
            raise
        finally:
            if cleanup:
                for _, pointer in reversed(self.scopes[0]):
                    self.end(pointer, node)
                    self.release(pointer, node)
            self.env, self.scopes = previous_env, previous_scopes


def execute(report, profile_id, function_id, arguments, *, step_limit=10000, allocation_failure_at=None):
    """Produce one concrete, bounded trace. No external-function axioms accepted.

    Entry scalar arguments must already be in their machine domains. Pointer
    entry arguments currently support only null; internal calls preserve concrete
    object identities and lifetimes. Allocation failure can be injected explicitly.
    """
    validate(report)
    from .extract import current_implementation
    if report["implementation"]["fingerprint"] != current_implementation(
            selected_definitions=tuple(report.get("selected_definitions", [])),
            native_lifecycle_owners=tuple(report.get("native_lifecycle_owners", [])))["fingerprint"]:
        raise IRError("IR extractor/semantics implementation changed; re-extract before execution")
    if (type(step_limit) is not int or step_limit <= 0
            or (allocation_failure_at is not None and (type(allocation_failure_at) is not int or allocation_failure_at < 1))):
        raise IRError("invalid execution bound or allocation failure index")
    profile = next((profile for profile in report["profiles"] if profile["id"] == profile_id), None)
    if profile is None or profile["status"] != "extracted":
        raise IRError("profile was not extracted")
    machine = Machine([*profile["functions"], *profile.get("supporting_definitions", []),
                       *profile.get("native_supporting_definitions", [])],
                      step_limit, allocation_failure_at, profile_id.rsplit("-", 1)[0])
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
            elif type_["kind"] == "pointer" and value is not None:
                raise IRError("entry pointers require an explicit external-memory model")
            elif type_["kind"] == "null" and value is not None:
                raise IRError("entry argument outside the nullptr domain")
    try:
        value = machine.call(function_id, arguments)
        outcome = {"kind": "normal", "value": _json(value)}
    except Completion as completion:
        outcome = {"kind": completion.kind, "value": _json(completion.value), "reason": completion.reason,
                   "exception_type": completion.exception_type,
                   "node": completion.node["id"] if completion.node else None,
                   "source": completion.node["source"] if completion.node else None}
    except RecursionError:
        outcome = {"kind": "unproved", "reason": "reference executor stack bound exhausted"}
    return {"kind": "reference-trace", "proof_status": "unproved", "profile": profile_id,
            "function": function_id, "source_revision": report["source_revision"],
            "ir_fingerprint": function["ir_fingerprint"], "outcome": outcome, "trace": machine.trace,
            "heap": {key: {**value, "value": _json(value["value"])} for key, value in machine.heap.items()}}
