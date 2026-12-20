"""Independent original-AST while interpretation and invariant reification."""
from .generate import Unsupported, position
from .records import AstRecords
from .state import action, followed, number, read, save, term


def unroll(bound, pre, condition, body):
    result = followed(pre, action("choose_action", condition, save(0, number(7)), action("nothing")))
    for _ in range(bound):
        result = followed(pre, action("choose_action", condition, followed(body, result), action("nothing")))
    return result


def prefix(program, loop):
    if program == loop:
        return action("nothing")
    def contains(value):
        return value == loop or isinstance(value, tuple) and any(contains(child) for child in value[1:])
    if program[0] == "followed_by":
        if contains(program[1]):
            return prefix(program[1], loop)
        if contains(program[2]):
            return followed(program[1], prefix(program[2], loop))
    if program[0] in {"finally_do", "noexcept_body"} and contains(program[1]):
        return prefix(program[1], loop)
    raise Unsupported("source while needs a linear lexical entry before enclosing cleanup")


class AstLoop(AstRecords):
    def __init__(self, observation, *, bound, invariants):
        if type(bound) is not int or not 0 <= bound <= 8:
            raise Unsupported("source expansion bound must be an integer from zero through eight")
        self.bound, self.invariants, self.loops = bound, invariants, []
        self.root_parameters = [node for node in observation["tree"]["children"] if node["kind"] == "ParmDecl"]
        super().__init__(observation)
        if self.invariants and not self.loops:
            raise Unsupported("typed invariant has no independently captured source while")
        for loop in self.loops:
            loop["prefix"] = prefix(self.program, loop["program"])

    def invariant(self, node, *, entry=False):
        op = node["op"]
        if op == "literal" and isinstance(node["value"], (int, bool)) and node["value"] >= 0:
            return number(int(node["value"]))
        if op == "symbol":
            matches = [(index, parameter) for index, parameter in enumerate(self.root_parameters)
                       if parameter["declaration_name"] == node["name"]]
            if len(matches) != 1:
                raise Unsupported("source invariant symbol has no unique original parameter declaration")
            index, parameter = matches[0]
            return term("argument_value", index) if entry else read(self.environment[position(parameter["declaration"])]["address"])
        if op == "old":
            return self.invariant(node["value"], entry=True)
        if op == "to-math":
            return self.invariant(node["value"], entry=entry)
        if op == "unary!":
            return term("logical_inverse", self.invariant(node["value"], entry=entry))
        if "left" in node and "right" in node:
            left, right = (self.invariant(node[key], entry=entry) for key in ("left", "right"))
            if op in {">", ">="}:
                left, right = right, left
            names = {"==": "same", "!=": "same", "<": "earlier", ">": "earlier", "<=": "no_later", ">=": "no_later", "&&": "conjunction", "||": "disjunction"}
            if op in names:
                value = term(names[op], left, right)
                return term("logical_inverse", value) if op == "!=" else value
        raise Unsupported("source invariant needs a declared scalar predicate rule: " + op)

    def statement(self, node):
        if node["kind"] != "WhileStmt":
            return super().statement(node)
        if self.loops or len(self.functions) != 1 or len(node["children"]) != 2:
            raise Unsupported("source loop rule needs one lexical root while")
        allowed = {"CompoundStmt", "IfStmt", "NullStmt", "IntegerLiteral", "CXXBoolLiteralExpr", "DeclRefExpr", "UnexposedExpr", "ParenExpr", "BinaryOperator", "UnaryOperator", "CXXStaticCastExpr", "CStyleCastExpr", "ConditionalOperator"}
        def nodes(value):
            yield value
            for child in value["children"]:
                yield from nodes(child)
        if any(child["kind"] not in allowed for part in node["children"] for child in nodes(part)):
            raise Unsupported("source loop needs stationary scalar storage without calls or abrupt control")
        policies = []
        for predicate in self.invariants:
            location = predicate.get("loop_source", {})
            if any(location.get(key) != node["source"]["begin"].get(key) for key in ("file", "line", "column")):
                raise Unsupported("typed invariant does not join the original AST while location")
            policies.append(self.invariant(predicate))
        if not policies:
            raise Unsupported("source while requires its actual typed source invariant")
        pre, condition = self.expression(node["children"][0])
        body = self.statement(node["children"][1])
        program = unroll(self.bound, pre, condition, body)
        self.loops.append({"source": node["source"], "call_context": self.context(), "bound": self.bound,
                           "pre": pre, "condition": condition, "body": body, "invariants": policies,
                           "typed_invariants": self.invariants, "program": program})
        return program
