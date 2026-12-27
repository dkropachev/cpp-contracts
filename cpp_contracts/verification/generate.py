"""Two independent traversals: an IR semantics value and a Rattle program.

The semantics value is an input to the generic checked evaluator, never a
handwritten equivalent function. Rattle's MIR proof must relate the generated
program to that evaluator for every input in the original target types.
"""

import hashlib
import json
from pathlib import Path

from .backend import RATTLE_BUILD_FILE, rattle_module_file

_SOURCE_SHA256 = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()


class Unsupported(ValueError):
    """A source or contract construct without a checked lowering rule."""


def unsigned(type_):
    return type_.get("kind") == "integer" and type_.get("signed") is False and type_.get("bits") in {32, 64}


def rattle_type(type_):
    if unsigned(type_):
        return "u" + str(type_["bits"])
    if type_.get("kind") == "bool":
        return "bool"
    raise Unsupported("backend supports unsigned 32/64-bit values and boolean expressions")


def check_function(function, contract):
    if function["closure_status"] != "extracted":
        raise Unsupported("IR dependency closure is " + function["closure_status"])
    if function["dependencies"]:
        raise Unsupported("internal/external calls need checked callee correspondence; no axioms are introduced")
    if function["assumptions"]:
        raise Unsupported("external assumptions have no validated boundary in this backend")
    if not unsigned(function["result_type"]) or any(not unsigned(p["type"]) for p in function["parameters"]):
        raise Unsupported("function boundary needs unsigned 32/64-bit values")
    if contract["status"] != "ready":
        raise Unsupported("contract is pending")
    if any(not p["name"] for p in function["parameters"]):
        raise Unsupported("unnamed parameters need an explicit contract-symbol binding")
    predicates = contract["predicates"]
    if predicates["loop-invariant"] or predicates["ghost"] or contract["models"]:
        raise Unsupported("loop/ghost/model obligations need an extended semantics")
    if any(p["op"] != "empty-footprint" for p in predicates["modifies"]):
        raise Unsupported("nonempty modification footprint needs a checked state model")
    if not predicates["throws"] or any(p.get("op") != "literal" or p.get("value") is not False for p in predicates["throws"]):
        raise Unsupported("only explicit throws false is supported for this nonthrowing subset")


class Serialize:
    """Serialize the exact accepted IR into the generic AnTT transition algebra."""

    def __init__(self, function):
        self.parameters = {p["id"]: i for i, p in enumerate(function["parameters"])}

    def expr(self, node):
        op, type_ = node["op"], node["type"]
        if op == "literal":
            if type_["kind"] not in {"integer", "bool"} or not isinstance(node["value"], int) or node["value"] < 0:
                raise Unsupported("negative/nonintegral source literal")
            return f"(literal {int(node['value'])})"
        rattle_type(type_)
        if op == "load" and node["place"]["op"] == "variable":
            identifier = node["place"]["variable"]
            if identifier not in self.parameters or node["requires"] != ["object-alive", "initialized"]:
                raise Unsupported("load needs an initialized live scalar parameter")
            return f"(parameter {self.parameters[identifier]})"
        if op == "convert":
            value = self.expr(node["value"])
            if node["rule"] == "nonzero" and type_["kind"] == "bool":
                return f"(nonzero {value})"
            if node["rule"] == "congruent-modulo-destination-width" and unsigned(type_):
                return f"(convert {2 ** type_['bits']} {value})"
            raise Unsupported("conversion needs an additional checked rule")
        if op == "binary":
            if node["requires"]:
                raise Unsupported("source arithmetic guard is not discharged by this subset")
            operator = node["operator"]
            left, right = self.expr(node["left"]), self.expr(node["right"])
            arithmetic = {"+": "add", "-": "subtract", "*": "multiply"}
            relation = {"==": "equal", "<": "less", "<=": "less_equal", "&&": "both", "||": "either"}
            if operator in arithmetic and unsigned(type_):
                domain = node["domain"]
                if domain != {"arithmetic": "machine", "type": type_, "overflow": "modulo-2^bits"}:
                    raise Unsupported("unrecognized unsigned arithmetic semantics")
                return f"({arithmetic[operator]} {2 ** type_['bits']} {left} {right})"
            if operator in relation:
                return f"({relation[operator]} {left} {right})"
            if operator == "!=":
                return f"(negate (equal {left} {right}))"
            if operator in {">", ">="}:
                return f"({'less' if operator == '>' else 'less_equal'} {right} {left})"
        if op == "unary" and node["operator"] == "!" and not node["requires"]:
            return f"(negate {self.expr(node['operand'])})"
        if op == "conditional":
            return f"(select {self.expr(node['condition'])} {self.expr(node['then'])} {self.expr(node['else'])})"
        raise Unsupported("no checked expression rule for " + op)

    def code(self, node):
        if isinstance(node, list):
            raise Unsupported("declaration groups need checked local/lifetime semantics")
        op = node["op"]
        if op == "scope":
            if len(node["statements"]) != 1 or node["cleanup"] != {
                "order": "reverse-completed-declarations", "on": ["fallthrough", "return", "break", "continue", "exception"],
                "transition": "end-scalar-lifetime", "nontrivial_destructors": "unsupported"}:
                raise Unsupported("scope needs a single terminal return/branch and scalar cleanup")
            return f"(scope {self.code(node['statements'][0])})"
        if op == "return" and node["value"] is not None:
            return f"(returns {self.expr(node['value'])})"
        if op == "if" and node["else"] is not None:
            return f"(branch {self.expr(node['condition'])} {self.code(node['then'])} {self.code(node['else'])})"
        raise Unsupported("no checked terminal control rule for " + op)


class Emit:
    """Emit executable Rattle directly from IR, independently of Serialize."""

    def __init__(self, function):
        self.parameters = {p["id"]: "p" + str(i) for i, p in enumerate(function["parameters"])}

    def expr(self, node):
        op = node["op"]
        if op == "literal":
            return ("true" if node["value"] else "false") if node["type"]["kind"] == "bool" else str(node["value"]) + rattle_type(node["type"])
        if op == "load":
            return self.parameters[node["place"]["variable"]]
        if op == "convert":
            # Convert nonnegative signed literals without introducing an
            # unsupported signed runtime value into the generated program.
            if node["value"]["op"] == "literal":
                if node["type"]["kind"] == "bool":
                    return "true" if node["value"]["value"] else "false"
                return str(node["value"]["value"] % (2 ** node["type"]["bits"])) + rattle_type(node["type"])
            value = self.expr(node["value"])
            if node["type"]["kind"] == "bool":
                return f"({value} != 0)"
            # Rattle's public cast is checked, while C++ unsigned narrowing
            # reduces modulo the destination width on the full source domain.
            source_type = node["value"]["type"]
            if source_type["bits"] > node["type"]["bits"]:
                value = f"({value} % {2 ** node['type']['bits']}{rattle_type(source_type)})"
            return f"({value} as {rattle_type(node['type'])})"
        if op == "binary":
            left, right, operator = self.expr(node["left"]), self.expr(node["right"]), node["operator"]
            methods = {"+": "wrapping_add", "-": "wrapping_sub", "*": "wrapping_mul"}
            if operator in methods:
                return f"({left}).{methods[operator]}({right})"
            return f"({left} {operator} {right})"
        if op == "unary":
            value = self.expr(node["operand"])
            return f"(!{value})" if node["operand"]["type"]["kind"] == "bool" else f"({value} == 0)"
        if op == "conditional":
            return f"(if {self.expr(node['condition'])} {{ {self.expr(node['then'])} }} else {{ {self.expr(node['else'])} }})"
        raise Unsupported("no executable expression rule for " + op)

    def code(self, node):
        op = node["op"]
        if op == "scope":
            return "{\n" + self.code(node["statements"][0]) + "\n}"
        if op == "return":
            return "return " + self.expr(node["value"]) + ";"
        if op == "if":
            return "if " + self.expr(node["condition"]) + " " + self.code(node["then"]) + " else " + self.code(node["else"])
        raise Unsupported("no executable statement rule for " + op)


def contract_expression(node, names, result):
    """Boolean specification expressions; mathematical subtraction is refused.

    The supported mathematical terms are nonnegative; truncated natural
    subtraction must never masquerade as mathematical integer subtraction.
    """
    op = node["op"]
    if op == "literal":
        return ("true" if node["value"] else "false") if node["type"]["kind"] == "bool" else str(node["value"])
    if op == "symbol":
        if node["name"] == "result":
            return result
        if node["name"] not in names:
            raise Unsupported("unknown source parameter in contract")
        return names[node["name"]]
    if op in {"to-math", "old"}:
        # No stores/aliases/calls exist; parameters retain their entry value.
        return contract_expression(node["value"], names, result)
    if op == "conditional":
        return "(cond " + " ".join(contract_expression(node[key], names, result) for key in ("condition", "then", "otherwise")) + ")"
    if op == "unary!":
        return f"(not {contract_expression(node['value'], names, result)})"
    if "left" in node and "right" in node:
        left, right = (contract_expression(node[key], names, result) for key in ("left", "right"))
        if op in {"+", "*"}:
            value = f"({left} {op} {right})"
            if node.get("domain") == "machine":
                if not unsigned(node["type"]):
                    raise Unsupported("signed machine contract arithmetic needs overflow obligations")
                value = f"({value} % {2 ** node['type']['bits']})"
            return value
        if op in {"==", "!=", "<", "<=", ">", ">="}:
            if node["left"]["type"]["kind"] == "bool":
                if op not in {"==", "!="}:
                    raise Unsupported("boolean ordering")
                value = f"(beq {left} {right})"
            else:
                name = {"==": "eqb", "!=": "eqb", "<": "ltb", "<=": "leb", ">": "ltb", ">=": "leb"}[op]
                if op in {">", ">="}:
                    left, right = right, left
                value = f"({name} {left} {right})"
            return f"(not {value})" if op == "!=" else value
        if op in {"&&", "||"}:
            return f"({left} {op} {right})"
        if op == "==>":
            return f"((not {left}) || {right})"
    raise Unsupported("contract expression needs a checked rule: " + op)


def generate(function, contract, directory, rattle_root, antt_root, *, validate_scalar=None):
    """Write a fresh generated project via the shared scalar interface.

    This function itself issues no verdict.
    """
    from cpp_contracts.shared.cpp_adapter import adapt_cpp_function
    from cpp_contracts.shared.scalar import SharedUnsupported, generate_from_unit
    check_function(function, contract)
    # Keep direct independent checks aligned with the shared scalar interface.
    try:
        unit = adapt_cpp_function(function, contract, strict=True)
        return generate_from_unit(unit, directory, rattle_root, antt_root, validate_scalar=validate_scalar)
    except SharedUnsupported as error:
        raise Unsupported(str(error)) from error


def generate_counterexample(function, contract, project, arguments, antt_root):
    """A concrete witness is a conjecture until both AnTT kernels check it."""
    from cpp_contracts.shared.cpp_adapter import adapt_cpp_function
    from cpp_contracts.shared.scalar import SharedUnsupported, generate_counterexample_from_unit
    if len(arguments) != len(function["parameters"]) or any(type(v) is not int or v < 0 or v >= 2 ** p["type"]["bits"] for v, p in zip(arguments, function["parameters"])):
        raise ValueError("counterexample arguments must inhabit the original unsigned parameter types")
    try:
        unit = adapt_cpp_function(function, contract, strict=False)
        return generate_counterexample_from_unit(unit, project, arguments, antt_root)
    except SharedUnsupported as error:
        raise Unsupported(str(error)) from error
