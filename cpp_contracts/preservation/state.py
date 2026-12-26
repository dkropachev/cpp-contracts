"""Independent actual-AST state/heap/exception model and relation obligations.

The AST reifier never reads verification IR, its Lowerer or lifetime Reify.
The relation generator separately uses Reify on the actual V side only.
"""

import json
from pathlib import Path

from .generate import Unsupported, position, unsigned

SEMANTICS = "cpp-contracts.ast-state.v5"


def source_ranges(inputs):
    return [f"p{i} < {2 ** data['type']['bits']}" for i, data in enumerate(inputs) if data["kind"] == "source-parameter"]


def source_proof_clauses(name, inputs, extra=()):
    """Exact public V domain: zero succeeds, every successor fails.

    Every environmental Nat is covered, including every u64 MIR argument.
    No boolean-bound premise or stronger source precondition is added.
    """
    params = ["p" + str(i) for i in range(len(inputs))]
    hypotheses = ["h" + str(i) for i, data in enumerate(inputs) if data["kind"] == "source-parameter"] + list(extra)
    choices = [i for i, data in enumerate(inputs) if data["kind"] != "source-parameter"]
    clauses = []
    def descend(offset, patterns, nonzero):
        if offset == len(choices):
            lemmas = ["equal_self", *("ast_failure_nonzero failure" + str(i) for i in nonzero)]
            tactic = "grind only (" + ", ".join(hypotheses) + ")" if hypotheses else "grind"
            clauses.append(name + " " + " ".join(patterns + hypotheses)
                           + " = simplify_reflexivity (λ witness. simp (" + ", ".join(lemmas) + ") (" + tactic + "))")
            return
        index = choices[offset]
        zero = list(patterns); zero[index] = "zero"
        descend(offset + 1, zero, nonzero)
        successor = list(patterns); successor[index] = "(suc failure" + str(index) + ")"
        descend(offset + 1, successor, [*nonzero, index])
    descend(0, params, [])
    return "\n".join(clauses) + "\n"


def term(name, *args):
    return (name, *args)


def number(value):
    return term("number", value)


def read(address):
    return term("memory_value", number(address) if isinstance(address, int) else address)


def action(name, *args):
    return (name, *args)


def followed(*actions):
    actions = [a for a in actions if a != ("nothing",)]
    if not actions:
        return action("nothing")
    result = actions[-1]
    for first in reversed(actions[:-1]):
        result = action("followed_by", first, result)
    return result


def save(address, value):
    return action("save_value", number(address) if isinstance(address, int) else address, value)


def same(left, right):
    return term("same", left, right)


def conjunction(*terms):
    result = number(1)
    for value in terms:
        result = term("conjunction", result, value)
    return result


def plus_address(pointer, amount):
    return term("unsigned_sum", 2**64, pointer, number(amount))


def render(value):
    if isinstance(value, int):
        return str(value)
    return "(" + " ".join(part if isinstance(part, str) else render(part) for part in value) + ")"


def source_type(value):
    """Interpret only canonical Clang machine types admitted by this model."""
    if value["volatile"]:
        raise Unsupported("volatile source needs another state semantics")
    if unsigned(value):
        return {"kind": "integer", "signed": False, "bits": value["bytes"] * 8, "cpp": value["spelling"]}
    if value["clang_kind"] == 3:
        return {"kind": "bool", "bits": 1, "signed": False}
    if value["clang_kind"] == 101 and value["bytes"] == 8:
        pointee = source_type(value["pointee"])
        if pointee["kind"] not in {"integer", "bool"}:
            raise Unsupported("only scalar pointer source objects have state rules")
        return {"kind": "pointer", "bits": 64, "pointee": pointee}
    if value["clang_kind"] == 24:
        return {"kind": "null"}
    raise Unsupported("source state type lacks rules: " + value["spelling"])


def may_fallthrough(node):
    """Conservative source control analysis, independent of the IR evaluator.

    Only unsigned ordinary functions are admitted, so hosted-main implicit
    return and coroutine special rules never apply. Unknown control is rejected
    conservatively; source preconditions are not strengthened to exclude paths.
    """
    kind, children = node["kind"], node["children"]
    if kind in {"ReturnStmt", "CXXThrowExpr"}:
        return False
    if kind == "CompoundStmt":
        completes = True
        for child in children:
            if completes:
                completes = may_fallthrough(child)
        return completes
    if kind == "IfStmt" and len(children) == 3:
        return may_fallthrough(children[1]) or may_fallthrough(children[2])
    if kind == "CXXCatchStmt" and children:
        return may_fallthrough(children[-1])
    if kind == "CXXTryStmt" and children:
        return any(may_fallthrough(child) for child in children)
    return True


def pure_expression(node):
    """Conservative purity check for unsequenced C++ subexpressions."""
    if node["kind"] in {"CallExpr", "CXXNewExpr", "CXXDeleteExpr", "CXXThrowExpr", "CompoundAssignOperator"}:
        return False
    if node.get("operator") in {"=", "++", "--"}:
        return False
    return all(pure_expression(child) for child in node["children"])


class AstState:
    """Finite scalar-object source model. Addresses are independent of V."""

    def __init__(self, observation):
        tree = observation["tree"]
        if observation["is_lambda"] or tree["kind"] != "FunctionDecl" or not unsigned(observation["result_type"]):
            raise Unsupported("state model requires ordinary unsigned scalar-result free functions")
        parameters = [n for n in tree["children"] if n["kind"] == "ParmDecl"]
        bodies = [n for n in tree["children"] if n["kind"] == "CompoundStmt"]
        if len(bodies) != 1 or len(tree["children"]) != len(parameters) + 1:
            raise Unsupported("attributes/templates/function declarations need another AST rule")
        if may_fallthrough(bodies[0]):
            raise Unsupported("non-void source function may fall through without a returned value")
        self.result_type = observation["result_type"]
        self.environment, self.active = {}, []
        self.objects, self.allocations, self.inputs, self.exception_types = [], [], [], {}
        self.next_address = 2048
        prefix, cleanup = [], []
        for index, parameter in enumerate(parameters):
            if not unsigned(parameter["type"]) or parameter["children"]:
                raise Unsupported("state source parameters require unsigned32/64 by value without defaults/attributes")
            self.inputs.append({"kind": "source-parameter", "type": source_type(parameter["type"]), "name": parameter["tokens"][-1]})
            binding = self.object(parameter, "parameter", parameter=index)
            self.bind(parameter, binding)
            prefix.extend([self.reserve(binding, alive=1, initialized=1), save(binding["address"], term("argument_value", index))])
            cleanup.append(self.end(binding))
        body = self.statement(bodies[0])
        program = followed(*prefix, action("finally_do", body, followed(*reversed(cleanup))))
        if observation["noexcept"]:
            program = action("noexcept_body", program)
        self.program = self.resolve(program)

    def fresh_address(self):
        address = self.next_address
        self.next_address += 4
        return address

    def object(self, node, kind, **extra):
        type_ = source_type(node["type"])
        if kind == "allocation":
            type_ = type_["pointee"]
        result = {"address": self.fresh_address(), "kind": kind, "source": node["source"], "type": type_, **extra}
        self.objects.append(result)
        if kind == "allocation":
            self.allocations.append(result)
        return result

    def bind(self, node, binding):
        key = position(node["declaration"])
        if key in self.environment:
            raise Unsupported("ambiguous/repeated source declaration expansion location")
        self.environment[key] = binding

    @staticmethod
    def reserve(binding, alive=0, initialized=0):
        address = binding["address"]
        return followed(save(address, number(0)), save(address + 1, number(alive)),
                        save(address + 2, number(initialized)), save(address + 3, number(1)))

    @staticmethod
    def end(binding):
        return followed(save(binding["address"] + 1, number(0)), save(binding["address"] + 3, number(0)))

    @staticmethod
    def access(pointer, initialized=True):
        return action("defined_when", conjunction(read(plus_address(pointer, 1)), read(plus_address(pointer, 3)),
                                                 read(plus_address(pointer, 2)) if initialized else number(1)))

    def choice(self, kind, node):
        index = len(self.inputs)
        self.inputs.append({"kind": kind, "source": node["source"]})
        return term("argument_value", index)

    def tag(self, type_):
        key = json.dumps(type_, sort_keys=True)
        if key not in self.exception_types:
            self.exception_types[key] = len(self.exception_types) + 1
        return self.exception_types[key]

    @staticmethod
    def convert(value, source, destination):
        if source.get("volatile") or destination.get("volatile"):
            raise Unsupported("volatile source needs another state semantics")
        if source == destination:
            return value
        if destination["clang_kind"] == 3:
            source_type(source)
            return term("to_boolean", value)
        if unsigned(destination):
            if source["clang_kind"] != 17:
                source_type(source)
            return term("unsigned_value", 2 ** (8 * destination["bytes"]), value)
        if source["clang_kind"] == 24 and destination["clang_kind"] == 101:
            return number(0)
        if source["clang_kind"] == destination["clang_kind"] == 101 and source_type(source) == source_type(destination):
            return value  # Top-level pointer qualification changes no address.
        raise Unsupported("source state conversion needs another semantic rule")

    def place(self, node):
        kind, children = node["kind"], node["children"]
        if kind == "ParenExpr" and len(children) == 1:
            return self.place(children[0])
        if kind == "DeclRefExpr" and not children:
            binding = self.environment.get(position(node["declaration"]))
            if binding is None:
                raise Unsupported("source reference has no bound local object")
            return action("nothing"), number(binding["address"])
        if kind == "UnaryOperator" and node["operator"] == "*" and len(children) == 1:
            pre, pointer = self.expression(children[0])
            return followed(pre, action("defined_when", conjunction(pointer, read(plus_address(pointer, 3))))), pointer
        raise Unsupported("AST place rule unavailable for " + kind)

    def expression(self, node):
        kind, children, type_ = node["kind"], node["children"], node["type"]
        if (kind in {"IntegerLiteral", "CXXBoolLiteralExpr"} and not children
                and not type_["volatile"] and isinstance(node.get("literal"), int) and int(node["literal"]) >= 0):
            if type_["clang_kind"] != 17:
                source_type(type_)
            return action("nothing"), number(int(node["literal"]))
        if kind == "CXXNullPtrLiteralExpr" and not children:
            return action("nothing"), number(0)
        if kind in {"UnexposedExpr", "ParenExpr", "CXXStaticCastExpr", "CStyleCastExpr"} and len(children) == 1:
            pre, value = self.expression(children[0])
            return pre, self.convert(value, children[0]["type"], type_)
        if kind == "DeclRefExpr" or (kind == "UnaryOperator" and node["operator"] == "*"):
            source_type(type_)
            pre, pointer = self.place(node)
            return followed(pre, self.access(pointer)), read(pointer)
        if kind == "UnaryOperator" and len(children) == 1 and node["operator"] == "&":
            source_type(type_)
            return self.place(children[0])
        if kind == "UnaryOperator" and len(children) == 1 and node["operator"] == "!":
            pre, value = self.expression(children[0])
            return pre, term("logical_inverse", value)
        if kind == "ConditionalOperator" and len(children) == 3:
            pre, condition = self.expression(children[0])
            left_pre, left = self.expression(children[1])
            right_pre, right = self.expression(children[2])
            destination = self.fresh_address()
            return followed(pre, action("choose_action", condition,
                followed(left_pre, save(destination, self.convert(left, children[1]["type"], type_))),
                followed(right_pre, save(destination, self.convert(right, children[2]["type"], type_))))), read(destination)
        if kind == "BinaryOperator" and len(children) == 2:
            operator = node["operator"]
            if operator == "=":
                if source_type(children[0]["type"])["kind"] == "null":
                    raise Unsupported("assignment target needs a scalar or pointer object type")
                pre, value = self.expression(children[1])
                value = self.convert(value, children[1]["type"], children[0]["type"])
                temporary = self.fresh_address()
                target_pre, pointer = self.place(children[0])
                return followed(pre, save(temporary, value), target_pre, self.access(pointer, initialized=False),
                                save(pointer, read(temporary)), save(plus_address(pointer, 2), number(1))), read(temporary)
            lp, left = self.expression(children[0])
            rp, right = self.expression(children[1])
            if operator in {"&&", "||"}:
                temporary = self.fresh_address()
                condition = left if operator == "&&" else term("logical_inverse", left)
                return followed(lp, action("choose_action", condition, followed(rp, save(temporary, term("to_boolean", right))),
                    save(temporary, number(0 if operator == "&&" else 1)))), read(temporary)
            if not (pure_expression(children[0]) and pure_expression(children[1])):
                raise Unsupported("effectful binary operands need all permitted evaluation orders")
            pre = followed(lp, rp)
            if operator in {"+", "-", "*"} and unsigned(type_):
                if any(child["type"] != type_ for child in children):
                    raise Unsupported("arithmetic promotion is not explicit in captured AST")
                return pre, term({"+": "unsigned_sum", "-": "unsigned_difference", "*": "unsigned_product"}[operator],
                                 2 ** (8 * type_["bytes"]), left, right)
            if operator in {"==", "!=", "<", "<=", ">", ">="}:
                comparable = unsigned(children[0]["type"])
                if operator in {"==", "!="} and children[0]["type"]["clang_kind"] == 101:
                    source_type(children[0]["type"])
                    comparable = True
                if children[0]["type"] != children[1]["type"] or not comparable:
                    raise Unsupported("comparison needs one unsigned scalar or exact equality-only pointer domain")
                if operator in {">", ">="}:
                    left, right = right, left
                value = term({"==": "same", "!=": "same", "<": "earlier", ">": "earlier", "<=": "no_later", ">=": "no_later"}[operator], left, right)
                return pre, term("logical_inverse", value) if operator == "!=" else value
            raise Unsupported("AST binary state rule unavailable: " + operator)
        if kind == "CXXNewExpr":
            tokens = node["tokens"]
            if len(children) != 1 or not tokens or tokens[0] != "new" or tokens[1:2] == ["("] or "[" in tokens or "{" in tokens:
                raise Unsupported("only initialized scalar-new has AST state rules")
            binding = self.object(node, "allocation")
            destination = self.fresh_address()
            failure = self.choice("allocation-failure", node)
            pre, value = self.expression(children[0])
            value = self.convert(value, children[0]["type"], type_["pointee"])
            initialized = followed(pre, save(binding["address"], value), save(binding["address"] + 1, number(1)),
                                   save(binding["address"] + 2, number(1)), save(destination, number(binding["address"])))
            failed_initialization = action("choose_action", same(read(binding["address"] + 1), number(0)),
                                           save(binding["address"] + 3, number(0)), action("nothing"))
            success = followed(self.reserve(binding), action("finally_do", initialized, failed_initialization))
            allocation_tag = self.tag({"kind": "external-exception", "cpp": "std::bad_alloc"})
            return action("choose_action", failure, action("exit_with", 2, number(0), number(allocation_tag)), success), read(destination)
        if kind == "CXXDeleteExpr" and len(children) == 1 and "[" not in node["tokens"]:
            pre, pointer = self.expression(children[0])
            release = followed(action("defined_when", term("heap_identity", pointer)), self.access(pointer, initialized=False),
                               save(plus_address(pointer, 1), number(0)), save(plus_address(pointer, 3), number(0)))
            return followed(pre, action("choose_action", pointer, release, action("nothing"))), number(0)
        if kind == "CXXThrowExpr" and len(children) == 1:
            pre, value = self.expression(children[0])
            failure = self.choice("exception-storage-failure", node)
            tag = self.tag(source_type(children[0]["type"]))
            return followed(pre, action("choose_action", failure, action("exit_with", 3, number(0), number(0)),
                                        action("exit_with", 2, value, number(tag)))), number(0)
        raise Unsupported("AST state expression rule unavailable for " + kind)

    def statement(self, node):
        kind, children = node["kind"], node["children"]
        if kind == "CompoundStmt":
            enclosing = self.active
            self.active = []
            body = followed(*(self.statement(child) for child in children))
            cleanup = followed(*(self.end(binding) for binding in reversed(self.active)))
            self.active = enclosing
            return action("finally_do", body, cleanup)
        if kind == "DeclStmt":
            return followed(*(self.statement(child) for child in children))
        if kind == "VarDecl":
            if node.get("storage_class", 0) not in {0, 1} or node.get("tls_kind", 0):
                raise Unsupported("source scalar/pointer local storage must be automatic")
            if len(children) != 1:
                raise Unsupported("initialized scalar/pointer local without attributes required")
            binding = self.object(node, "local")
            self.bind(node, binding)
            pre, value = self.expression(children[0])
            value = self.convert(value, children[0]["type"], node["type"])
            self.active.append(binding)
            return followed(self.reserve(binding), pre, save(binding["address"], value),
                            save(binding["address"] + 1, number(1)), save(binding["address"] + 2, number(1)))
        if kind == "ReturnStmt" and len(children) == 1:
            pre, value = self.expression(children[0])
            return followed(pre, action("exit_with", 1, self.convert(value, children[0]["type"], self.result_type), number(0)))
        if kind == "IfStmt" and len(children) in {2, 3}:
            pre, condition = self.expression(children[0])
            return followed(pre, action("choose_action", condition, self.statement(children[1]),
                                       self.statement(children[2]) if len(children) == 3 else action("nothing")))
        if kind == "CXXTryStmt" and children and all(n["kind"] == "CXXCatchStmt" for n in children[1:]):
            body = self.statement(children[0])
            handler = action("exit_with", 2, read(1), read(3))
            for clause in reversed(children[1:]):
                parts = clause["children"]
                if len(parts) not in {1, 2} or parts[-1]["kind"] != "CompoundStmt":
                    raise Unsupported("exception handler AST shape needs another rule")
                if len(parts) == 2:
                    variable = parts[0]
                    if (variable["kind"] != "VarDecl" or variable["children"]
                            or variable.get("storage_class", 0) not in {0, 1} or variable.get("tls_kind", 0)):
                        raise Unsupported("only automatic scalar catch by-value has AST state rules")
                    binding = self.object(variable, "local")
                    self.bind(variable, binding)
                    selected = followed(self.reserve(binding, alive=1, initialized=1), save(binding["address"], read(1)),
                                        self.statement(parts[-1]))
                    selected = action("finally_do", selected, self.end(binding))
                    condition = same(read(3), number(self.tag(source_type(variable["type"]))))
                else:
                    selected, condition = self.statement(parts[-1]), number(1)
                handler = action("choose_action", condition, selected, handler)
            return action("handle_exception", body, handler)
        if kind == "NullStmt":
            return action("nothing")
        return self.expression(node)[0]

    def resolve(self, value):
        if not isinstance(value, tuple):
            return value
        if value[0] == "heap_identity":
            pointer = self.resolve(value[1])
            result = number(0)
            for binding in self.allocations:
                result = term("disjunction", result, same(pointer, number(binding["address"])))
            return result
        return tuple(self.resolve(part) for part in value)


def related_objects(source, ir_model):
    """Join independently reified objects by actual source declarations/sites."""
    from cpp_contracts.ir.schema import walk_nodes
    if hasattr(source, "definitions"):
        from .closure import closure_objects
        return closure_objects(source, ir_model)
    nodes = list(walk_nodes(ir_model.root["body"]))
    pairs = []
    for obj in source.objects:
        if obj["kind"] == "parameter":
            index = obj["parameter"]
            if index >= len(ir_model.root["parameters"]):
                raise Unsupported("AST parameter count differs from actual IR")
            parameter = ir_model.root["parameters"][index]
            if parameter["source"] != obj["source"]:
                raise Unsupported("AST parameter declaration differs from actual IR")
            binding = ir_model.root_bindings[parameter["id"]]
            address, type_ = binding.address, binding.type
        elif obj["kind"] == "allocation":
            candidates = [o for o in ir_model.origins if o["address"] in ir_model.allocations and o["source"] == obj["source"]]
            if len(candidates) != 1:
                raise Unsupported("AST allocation site has no unique actual IR allocation object")
            address, type_ = candidates[0]["address"], candidates[0]["type"]
        else:
            declarations = [n for n in nodes if n["op"] in {"declare", "catch"} and n["variable"] is not None
                            and n["variable"]["source"] == obj["source"]]
            if len(declarations) != 1:
                raise Unsupported("AST local declaration has no unique actual IR declaration")
            candidates = [o for o in ir_model.origins if o["node"] == declarations[0]["id"]]
            if len(candidates) != 1:
                raise Unsupported("actual IR declaration has ambiguous storage objects")
            address, type_ = candidates[0]["address"], candidates[0]["type"]
        if type_ != obj["type"]:
            raise Unsupported("AST/IR object machine types differ")
        pairs.append({"ast": obj["address"], "ir": address, "kind": obj["kind"], "type": type_, "source": obj["source"]})
    if len({p["ir"] for p in pairs}) != len(pairs):
        raise Unsupported("source object relation is not injective")
    expected = len(ir_model.root["parameters"]) + len(ir_model.allocations) + sum(
        n["op"] in {"declare", "catch"} and n["variable"] is not None for n in nodes)
    if len(pairs) != expected or {p["ir"] for p in pairs if p["kind"] == "allocation"} != set(ir_model.allocations):
        raise Unsupported("source object/heap relation does not cover every actual IR object")
    return pairs


def state_relation(source, ir_model, pairs, ast_state, ir_state):
    """Observable outcome, payload/type and complete source-object/heap relation."""
    claims = [f"eqb ({ast_state} 0) ({ir_state} 0)"]
    claims.append(f"((not (eqb ({ast_state} 0) 1 || eqb ({ast_state} 0) 2)) || eqb ({ast_state} 1) ({ir_state} 1))")
    tags = [f"(eqb ({ast_state} 3) {tag} && eqb ({ir_state} 3) {ir_model.exception_types[key]})"
            for key, tag in source.exception_types.items() if key in ir_model.exception_types]
    claims.append(f"((not (eqb ({ast_state} 0) 2)) || ({' || '.join(tags) or 'false'}))")
    for pair in pairs:
        a, b = pair["ast"], pair["ir"]
        claims.extend(f"eqb ({ast_state} {a + offset}) ({ir_state} {b + offset})" for offset in (1, 2, 3))
        if pair["type"]["kind"] == "pointer":
            values = [f"(eqb ({ast_state} {a}) 0 && eqb ({ir_state} {b}) 0)"]
            values.extend(f"(eqb ({ast_state} {a}) {target['ast']} && eqb ({ir_state} {b}) {target['ir']})" for target in pairs)
            relation = " || ".join(values)
        elif pair["type"]["kind"] == "record":
            phases = [(0, 0), (source.constructing, 1), (source.alive, 2), (source.destroying, 3), (source.dead, 4)]
            relation = " || ".join(f"(eqb ({ast_state} {a}) {left} && eqb ({ir_state} {b}) {right})" for left, right in phases)
        else:
            relation = f"eqb ({ast_state} {a}) ({ir_state} {b})"
        valid = f"(not (eqb ({ast_state} {a + 1}) 0) && not (eqb ({ast_state} {a + 2}) 0) && not (eqb ({ast_state} {a + 3}) 0))"
        # Root parameters remain observable in the installed contract model's
        # postconditions, even after their source lifetime/storage has ended.
        claims.append(f"({relation})" if pair["kind"] in {"parameter", "record"} else f"((not {valid}) || ({relation}))")
    return "(" + " && ".join(claims) + ")"


def related_inputs(source, target):
    """Bijection over source parameters and all actual environmental sites."""
    if len(source.inputs) != len(target.inputs):
        raise Unsupported("source/IR environmental choice coverage differs")
    input_map = []
    for index, entry in enumerate(source.inputs):
        if entry["kind"] == "source-parameter":
            candidates = [index] if target.inputs[index]["kind"] == "source-parameter" and target.inputs[index]["type"] == entry["type"] else []
        else:
            context = None
            if "call_context" in entry:
                from .closure import ir_context
                context = ir_context(entry["call_context"], target)
            candidates = [i for i, data in enumerate(target.inputs) if data["kind"] == entry["kind"] and data["source"] == entry["source"]
                          and (context is None or data["call_context"] == context)]
        if len(candidates) != 1:
            raise Unsupported("source/IR input or environmental site relation is ambiguous")
        input_map.append(candidates[0])
    if len(set(input_map)) != len(input_map):
        raise Unsupported("source/IR environmental choice relation is not bijective")
    return input_map


def generate_state(observation, ir, profile, function, contract, contracts, directory, antt_root):
    """Write an obligation, never a verdict; both source and V remain inspectable."""
    from cpp_contracts.lifetime.algebra import Reify, Unsupported as IRUnsupported
    from cpp_contracts.lifetime.components import OPERATIONS
    if observation["target_id"] != function["id"] or contract["target_id"] != function["id"]:
        raise ValueError("canonical state relation target differs")
    if function["closure_status"] != "extracted":
        raise Unsupported("actual IR source closure is incomplete")
    from .builtin import source_model
    source = source_model(observation)  # Does not consult ir, function or contracts.
    try:
        target = Reify(ir, profile["id"], function["id"], contracts)
    except IRUnsupported as error:
        raise Unsupported(str(error)) from error
    return write_state_project(observation, ir, profile, function, contract, contracts, source, target, directory, antt_root)


def write_state_project(observation, ir, profile, function, contract, contracts, source, target, directory, antt_root):
    """Emit already independently constructed interpretations, never a verdict."""
    from cpp_contracts.lifetime.components import OPERATIONS
    pairs = related_objects(source, target)
    input_map = related_inputs(source, target)
    from .builtin import related_calls
    builtin_pairs = related_calls(source, target)
    params = ["p" + str(i) for i in range(len(target.inputs))]
    def environment(mapping):
        result = "0"
        for index, argument in reversed(list(enumerate(mapping))):
            result = f"cond (eqb index {index}) {params[argument]} ({result})"
        return result
    header = '''pub mod AstState
pub mod Lifetime
pub mod ProofLemmas
from preservation.ProofLemmas use equal_self, simplify_reflexivity
from Prim.Native.Nat use ℕ, zero, suc, ◌<◌
from native.Bool use eqb
from std.Bool use Bool, true, false, cond, not, ◌&&◌, ◌||◌
from std.Path use ◌≡◌, refl
from preservation.AstState use ast_failure_nonzero, Term, number, argument_value, memory_value, unsigned_sum, unsigned_difference, unsigned_product, same, earlier, no_later, conjunction, disjunction, logical_inverse, to_boolean, unsigned_value, choose_value, Action, nothing, followed_by, save_value, defined_when, choose_action, exit_with, finally_do, handle_exception, noexcept_body, call_function, constructor_body, execute
from preservation.Lifetime use ''' + OPERATIONS + '\n\n'
    text = header + f"abbrev pub actual_ast : Action\nactual_ast = {render(source.program)}\n\n"
    text += f"abbrev pub actual_ir : Code\nactual_ir = {target.encoded()}\n\n"
    function_type = "ℕ → " * len(params) + "(ℕ → ℕ)"
    arguments = " ".join(params)
    text += f"abbrev pub ast_result : {function_type}\nast_result {arguments} = execute actual_ast (λ index. {environment(input_map)}) (λ _. 0)\n\n"
    text += f"abbrev pub ir_result : {function_type}\nir_result {arguments} = run actual_ir (λ index. {environment(list(range(len(params))))}) (λ _. 0)\n\n"
    claim = state_relation(source, target, pairs, "(ast_result " + arguments + ")", "(ir_result " + arguments + ")")
    ranges = source_ranges(target.inputs)
    binders = " ".join(f"({p} : ℕ) →" for p in params)
    text += "ast_to_ir : " + binders + " " + " → ".join(ranges + [claim + " ≡ true"]) + "\n"
    text += source_proof_clauses("ast_to_ir", target.inputs)
    directory = Path(directory)
    directory.mkdir(parents=True, exist_ok=False)
    (directory / "src").mkdir()
    (directory / "src/Lib.antt").write_text(text)
    (directory / "src/AstState.antt").write_bytes(Path(__file__).with_name("AstState.antt").read_bytes())
    import cpp_contracts.lifetime as lifetime
    (directory / "src/Lifetime.antt").write_bytes(Path(lifetime.__file__).with_name("Lifetime.antt").read_bytes())
    (directory / "src/ProofLemmas.antt").write_bytes(Path(lifetime.__file__).with_name("ProofLemmas.antt").read_bytes())
    (directory / "antt-project.json").write_text(json.dumps({"name": "preservation", "mounts": {
        "std": str(Path(antt_root).resolve() / "lib"), "native": str(Path(antt_root).resolve() / "lib/native")}, "native-extensions": ["nat"]}))
    assumptions = ["standard-scalar-allocation-v1", "cxx-scalar-exception-unwinding-v1",
                   "restricted-cpp-ast-state-model-v5"]
    if getattr(source, "builtin_targets", ()):
        from .builtin import ASSUMPTION
        assumptions.append(ASSUMPTION)
    for extra in function.get("assumptions", ()):
        if extra not in assumptions:
            assumptions.append(extra)
    (directory / "inputs.json").write_text(json.dumps({"ast_observation": observation, "ir": ir, "source_contract": contract,
        "source_ast_program": source.program, "source_objects": source.objects, "source_choices": source.inputs, "source_calls": getattr(source, "calls", []),
        "ir_program": target.program, "ir_origins": target.origins, "ir_records": target.record_layout(), "ir_choices": target.inputs,
        "object_relation": pairs, "input_relation": input_map, "source_exception_types": source.exception_types,
        "source_builtin_calls": getattr(source, "builtin_calls", []), "builtin_relation": builtin_pairs,
        "ir_exception_types": target.exception_types, "relation": SEMANTICS,
        "trust": ["Clang/AST capture", "restricted stateful AST model adequacy", "IR reification and declared lifetime semantics", "AnTT/checkers/driver"],
        "external_assumptions": assumptions,
        "coverage": {"canonical_target": function["id"], "scope": "this captured target and its finite actual source closure",
                     "record_objects": sum(obj["kind"] == "record" for obj in source.objects),
                     "nested_record_subobjects": sum(obj["kind"] == "record" and bool(obj["field_path"]) for obj in source.objects),
                     "canonical_call_contexts": len(getattr(source, "calls", ())), "source_while_loops": len(getattr(source, "loops", ()))},
        "pending": ["AST-model adequacy beyond declared trust", "actual IR-to-Rattle MIR correspondence", "backend/executable composition"]}, indent=2))
    return directory
