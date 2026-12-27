"""Shared scalar proof generator consuming language-agnostic VerificationUnits.

Both the C++ frontend adapter and the Rust MIR frontend lower their supported
scalar functions into validated VerificationUnits. This module runs two
independent traversals over each unit's body:

1. SharedSerialize -> Scalar.antt Expr/Code value (checked by AnTT)
2. SharedEmit -> executable Rattle program (checked by Rattle MIR proof)
"""

import hashlib
import json
from pathlib import Path

from .schema import (
    ABNORMAL_OUTCOMES,
    SCHEMA_VERSION,
    SEMANTICS,
    SharedSchemaError,
    canonical_digest,
    validate_unit,
)

_SOURCE_SHA256 = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
SCALAR_ANTT_PATH = Path(__file__).resolve().parents[1] / "verification/Scalar.antt"


class SharedUnsupported(ValueError):
    """A construct, arithmetic overflow mode, or contract feature outside the shared scalar proof subset."""


def is_machine_scalar(type_):
    return type_.get("kind") == "integer" and type_.get("bits") in {8, 16, 32, 64, 128}


def is_unsigned_scalar(type_):
    return is_machine_scalar(type_) and type_["signed"] is False


def machine_bits(value, ty):
    """Encode the exact signed or unsigned value, rejecting out-of-range witnesses."""
    if ty["kind"] == "bool":
        if type(value) is not bool:
            raise ValueError("expected a boolean witness")
        return int(value)
    limit = 1 << (ty["bits"] - int(ty["signed"]))
    if type(value) is not int or not (-(limit if ty["signed"] else 0) <= value < limit):
        raise ValueError("value outside the source machine type")
    return value % (1 << ty["bits"])


def rattle_type(type_):
    # Rattle receives the bit pattern, even for signed Rust values.
    if is_machine_scalar(type_):
        return "u" + str(type_["bits"])
    if type_.get("kind") == "bool":
        return "bool"
    raise SharedUnsupported("shared scalar backend supports 8/16/32/64/128-bit values and boolean expressions")


def _boundary_type(ty):
    # Booleans are represented by bits in the interpreter. Use byte arguments
    # with explicit normalization in Rattle so the model equality is total.
    return "u8" if ty["kind"] in ("bool", "unit") else rattle_type(ty)


def shared_scalar_identity():
    directory = Path(__file__).parent
    files = {
        "shared/schema.py": hashlib.sha256((directory / "schema.py").read_bytes()).hexdigest(),
        "shared/scalar.py": hashlib.sha256((directory / "scalar.py").read_bytes()).hexdigest(),
        "verification/Scalar.antt": hashlib.sha256(SCALAR_ANTT_PATH.read_bytes()).hexdigest(),
    }
    value = {
        "generator": "cpp_contracts.shared.scalar",
        "semantics": SEMANTICS,
        "schema_version": SCHEMA_VERSION,
        "files": files,
    }
    return {**value, "fingerprint": canonical_digest(value)}


def _check_scalar_boundary(unit, callee_proofs=None):
    """Check the definition independently of contract readiness."""
    try:
        validate_unit(unit)
    except SharedSchemaError as error:
        raise SharedUnsupported("invalid shared unit: " + str(error)) from error
    if unit["extraction_status"] != "extracted":
        raise SharedUnsupported(unit["unsupported_reason"] or "function body was not extracted")
    if unit["closure_status"] != "extracted":
        raise SharedUnsupported("dependency closure is " + unit["closure_status"])
    if unit["dependencies"] and not callee_proofs:
        names = ", ".join(dep["qualified_name"] for dep in unit["dependencies"])
        raise SharedUnsupported("calls/dependencies need checked callee correspondence; no axioms introduced: " + names)
    for dep in unit["dependencies"]:
        proof = callee_proofs.get(dep["target_id"])
        if (unit["language"] != "rust" or dep["kind"] != "internal" or dep["status"] != "extracted"
                or not proof or proof["unit_fingerprint"] != dep.get("dependency_fingerprint")):
            raise SharedUnsupported("missing checked local call dependency")
    if unit["assumptions"]:
        raise SharedUnsupported("external assumptions have no validated boundary in this scalar backend")
    def supported(ty):
        if unit["language"] == "rust":
            return is_machine_scalar(ty) or ty["kind"] == "bool"
        return is_unsigned_scalar(ty)

    state_only = (unit["language"] == "rust" and unit["result_type"]["kind"] == "unit"
                  and bool(_mutable_inputs(unit)))
    if (not state_only and not supported(unit["result_type"])) or any(not supported(p["type"]) for p in unit["parameters"]):
        raise SharedUnsupported("function boundary requires supported 8-, 16-, 32-, 64- or 128-bit values")
    if any(not p["name"] for p in unit["parameters"]):
        raise SharedUnsupported("unnamed parameters need an explicit contract-symbol binding")


def _mutable_inputs(unit):
    mutable = unit["source_receipt"].get("mutable_parameters", [])
    return [p for p in unit["parameters"] if p["id"] in mutable]


def check_scalar_body(unit):
    """Exercise both lowering paths without inventing a contract for pending bodies."""
    _check_scalar_boundary(unit)
    for output in [None, *_mutable_inputs(unit)]:
        SharedSerialize(unit, output).code(unit["body"])
        SharedEmit(unit, output).function_body(unit["body"])


def check_unit_supported(unit, *, callee_proofs=None):
    """Fail closed if the unit falls outside the checked wrapping scalar subset."""
    _check_scalar_boundary(unit, callee_proofs)
    contract = unit["contract"]
    if contract["status"] != "ready":
        raise SharedUnsupported("contract is pending")
    event = unit["source_receipt"].get("atomic_event")
    if event:
        from .schema import ATOMIC_ORDERS
        if (set(contract["models"]) != {"atomic_ordering"}
                or contract["models"]["atomic_ordering"] not in ATOMIC_ORDERS):
            raise SharedUnsupported("single atomic operation needs an explicit ordering clause")
    elif contract["models"]:
        raise SharedUnsupported("model/ghost obligations require an extended semantics")
    mutable = _mutable_inputs(unit)
    if mutable:
        declared = contract["modifies"]
        footprint = "atomic-input" if event else "exclusive-input"
        if (any(item.get("op") != footprint for item in declared)
                or sorted(item["name"] for item in declared) != sorted(p["name"] for p in mutable)):
            raise SharedUnsupported("modifies must name exactly the updated inputs")
    elif any(item.get("op") != "empty-footprint" for item in contract["modifies"]):
        raise SharedUnsupported("nonempty modification footprint requires a checked state model")
    outcomes = contract["outcomes"]
    if outcomes["panics"] != "forbidden":
        raise SharedUnsupported("shared scalar subset requires explicit non-panicking outcome contract")
    throws = outcomes["throws"]
    if not throws or any(item.get("op") != "literal" or item.get("value") is not False for item in throws):
        raise SharedUnsupported("only explicit throws false is supported for this nonthrowing scalar subset")


def _sign_extension_shift(node):
    count = node["right"]
    return count["op"] == "literal" and count["value"] == node["type"]["bits"] - 1


class SharedSerialize:
    """Serialize a validated shared scalar body into Scalar.antt Expr/Code."""

    def __init__(self, unit, output=None):
        self.output = output
        self.parameters = {p["id"]: i for i, p in enumerate(unit["parameters"])}
        self.nonzero = []
        self.division_safe = []

    def expr(self, node):
        op, type_ = node["op"], node["type"]
        if op == "literal":
            if type_["kind"] == "bool":
                return f"(literal {1 if node['value'] else 0})"
            if not is_machine_scalar(type_):
                raise SharedUnsupported("nonintegral source literal")
            try:
                return f"(literal {machine_bits(node['value'], type_)})"
            except ValueError as error:
                raise SharedUnsupported(str(error)) from error
        rattle_type(type_)
        if op == "parameter":
            identifier = node["parameter"]
            if identifier not in self.parameters or node["requires"] != ["object-alive", "initialized"]:
                raise SharedUnsupported("parameter read requires an initialized live scalar parameter")
            value = f"(parameter {self.parameters[identifier]})"
            return f"(nonzero {value})" if type_["kind"] == "bool" else value
        if op == "convert":
            if node["requires"] or any(item in ABNORMAL_OUTCOMES for item in node["outcomes"]):
                raise SharedUnsupported("checked or abnormal conversion is outside the wrapping scalar subset")
            value = self.expr(node["value"])
            if node["rule"] == "nonzero" and type_["kind"] == "bool":
                return f"(nonzero {value})"
            if node["rule"] == "congruent-modulo-destination-width" and is_machine_scalar(type_):
                src = node["value"]["type"]
                # Both interpreters already carry width-bounded bit patterns.
                # A change of signedness alone leaves those bits untouched.
                if src["kind"] == "integer" and src["bits"] == type_["bits"]:
                    return value
                if src.get("signed") and src["bits"] < type_["bits"]:
                    return f"(extend {1 << src['bits']} {1 << type_['bits']} {value})"
                return f"(convert {2 ** type_['bits']} {value})"
            raise SharedUnsupported("conversion requires an additional checked rule: " + node["rule"])
        if op == "fits":
            left, right = self.expr(node["left"]), self.expr(node["right"])
            if node["machine"]["signed"]:
                test = {"+": "signed_add_ok", "-": "signed_sub_ok", "*": "signed_mul_ok"}[node["operator"]]
                return f"({test} {1 << node['machine']['bits']} {left} {right})"
            if node["operator"] == "-":
                return f"(less_equal {right} {left})"
            test = "fits_add" if node["operator"] == "+" else "fits_mul"
            return f"({test} {2 ** node['machine']['bits']} {left} {right})"
        if op == "binary":
            if node["operator"] in {"/", "%"}:
                left, right = self.expr(node["left"]), self.expr(node["right"])
                if (node["requires"] != ["nonzero-divisor"] or node["outcomes"] != ["normal"]
                        or not is_machine_scalar(type_) or right not in self.nonzero):
                    raise SharedUnsupported("division requires a dominating nonzero assertion")
                if type_["signed"]:
                    if (left, right, type_["bits"]) not in self.division_safe:
                        raise SharedUnsupported("signed division requires a dominating MIN / -1 assertion")
                    name = "signed_div" if node["operator"] == "/" else "signed_rem"
                    return f"({name} {1 << type_['bits']} {left} {right})"
                name = "divide" if node["operator"] == "/" else "modulo"
                return f"({name} {left} {right})"
            if node["requires"] or any(item in ABNORMAL_OUTCOMES for item in node["outcomes"]):
                raise SharedUnsupported(
                    f"overflow-checked or guarded operator {node['operator']!r} "
                    f"(overflow={node['domain']['overflow']!r}) is not discharged by the wrapping scalar subset"
                )
            operator = node["operator"]
            left, right = self.expr(node["left"]), self.expr(node["right"])
            arithmetic = {"+": "add", "-": "subtract", "*": "multiply"}
            relation = {"==": "equal", "<": "less", "<=": "less_equal", "&&": "both", "||": "either"}
            if operator in arithmetic and is_machine_scalar(type_):
                domain = node["domain"]
                if domain["arithmetic"] != "machine" or domain["overflow"] != "modulo-2^bits":
                    raise SharedUnsupported(
                        f"operator {operator!r} requires explicit wrapping modulo-2^bits arithmetic, got {domain['overflow']!r}"
                    )
                return f"({arithmetic[operator]} {2 ** type_['bits']} {left} {right})"
            if operator in {"<<", ">>"}:
                name = "shift_left" if operator == "<<" else "shift_right"
                if operator == ">>" and type_["signed"]:
                    # A full sign extension is the negation of the unsigned
                    # top bit in the same machine width.
                    if _sign_extension_shift(node):
                        return f"(subtract {1 << type_['bits']} (literal 0) (shift_right {type_['bits']} {left} {right}))"
                    name = "arithmetic_right"
                return f"({name} {type_['bits']} {left} {right})"
            if operator in {"&", "|", "^"}:
                name = {"&": "mask", "|": "union_bits", "^": "xor_bits"}[operator]
                return f"({name} {left} {right})"
            if operator in {"<", "<=", ">", ">="} and node["left"]["type"].get("signed"):
                sign = 1 << (node["left"]["type"]["bits"] - 1)
                left, right = (f"(xor_bits {x} (literal {sign}))" for x in (left, right))
            if operator in relation:
                return f"({relation[operator]} {left} {right})"
            if operator == "!=":
                return f"(negate (equal {left} {right}))"
            if operator in {">", ">="}:
                return f"({'less' if operator == '>' else 'less_equal'} {right} {left})"
            raise SharedUnsupported("unsupported binary operator " + operator)
        if op == "unary":
            if (node["operator"] == "-" and type_.get("signed") and node["operand"]["type"] == type_
                    and node["domain"] == {"type": type_, "arithmetic": "machine", "overflow": "modulo-2^bits"}
                    and not node["requires"] and node["outcomes"] == ["normal"]):
                return f"(subtract {1 << type_['bits']} (literal 0) {self.expr(node['operand'])})"
            if node["operator"] == "!" and not node["requires"] and node["outcomes"] == ["normal"]:
                return f"(negate {self.expr(node['operand'])})"
            raise SharedUnsupported("unsupported unary operator " + node["operator"])
        if op == "conditional":
            return f"(select {self.expr(node['condition'])} {self.expr(node['then'])} {self.expr(node['else'])})"
        raise SharedUnsupported("no checked expression rule for " + op)

    def code(self, node):
        op = node["op"]
        if op == "scope":
            if len(node["statements"]) != 1:
                raise SharedUnsupported("scope requires a single terminal return or branch")
            return f"(scope {self.code(node['statements'][0])})"
        if op == "return":
            expr = node["value"] if self.output is None else node["state"][self.output["id"]]
            return f"(returns {self.expr(expr)})"
        if op == "assert":
            condition = self.expr(node["condition"])
            test = node["condition"]
            # rustc emits assert(!(divisor == 0)). Only that assertion's
            # successful continuation may use the same symbolic divisor.
            match test:
                case {"op": "unary", "operator": "!", "operand": {
                    "op": "binary", "operator": "==", "left": divisor,
                    "right": {"op": "literal", "value": 0}
                }} if is_machine_scalar(divisor["type"]):
                    self.nonzero.append(self.expr(divisor))
                    try:
                        body = self.code(node["then"])
                    finally:
                        self.nonzero.pop()
                case {"op": "unary", "operator": "!", "operand": {
                    "op": "binary", "operator": "&&",
                    "left": {"operator": "==", "left": rhs, "right": {"op": "literal", "value": -1}},
                    "right": {"operator": "==", "left": lhs, "right": {"op": "literal", "value": minimum}}
                }} if lhs["type"].get("signed") and minimum == -(1 << (lhs["type"]["bits"] - 1)):
                    self.division_safe.append((self.expr(lhs), self.expr(rhs), lhs["type"]["bits"]))
                    try:
                        body = self.code(node["then"])
                    finally:
                        self.division_safe.pop()
                case _:
                    body = self.code(node["then"])
            return f"(guard {condition} {body})"
        if op == "if":
            return f"(branch {self.expr(node['condition'])} {self.code(node['then'])} {self.code(node['else'])})"
        raise SharedUnsupported("no checked terminal control rule for " + op)


def _signed_operation(operator, left, right, ty):
    """Rattle operations on two's complement bit patterns."""
    suffix = rattle_type(ty)
    high = 1 << (ty["bits"] - 1)
    sign = f"{high}{suffix}"
    same = f"(({left} < {sign}) == ({right} < {sign}))"
    if operator in {"+", "-"}:
        method = "wrapping_add" if operator == "+" else "wrapping_sub"
        result = f"({left}).{method}({right})"
        allowed = f"(!{same})" if operator == "+" else same
        return f"({allowed} || (({left} < {sign}) == ({result} < {sign})))"

    def magnitude(value):
        return f"(if {value} < {sign} {{ {value} }} else {{ 0{suffix}.wrapping_sub({value}) }})"

    a, b = magnitude(left), magnitude(right)
    if operator == "*":
        bound = f"(if {same} {{ {high - 1}{suffix} }} else {{ {sign} }})"
        return f"(({b} == 0) || ({a} <= ({bound} / {b})))"
    positive = same if operator == "/" else f"({left} < {sign})"
    value = f"({a} {operator} {b})"
    return f"(if {positive} {{ {value} }} else {{ 0{suffix}.wrapping_sub({value}) }})"


class SharedEmit:
    """Emit executable Rattle directly from a shared scalar unit, independently of SharedSerialize."""

    def __init__(self, unit, output=None):
        self.output = output
        self.parameters = {p["id"]: "p" + str(i) for i, p in enumerate(unit["parameters"])}
        self.shifts = {}

    def function_body(self, body):
        # Reuse a single case split when a signed shift feeds several MIR
        # expressions. Only a total, constant-count shift of an immutable
        # input is eligible. Guards still execute in the original order.
        stmt = body["statements"][0] if body["op"] == "scope" else body
        code = self.code(stmt)
        declarations = "".join(f"let {name} = {expr};\n" for expr, name in self.shifts.items())
        return "{\n" + declarations + code + "\n}"

    def expr(self, node):
        op = node["op"]
        if op == "literal":
            if node["type"]["kind"] == "bool":
                return "true" if node["value"] else "false"
            return str(machine_bits(node["value"], node["type"])) + rattle_type(node["type"])
        if op == "parameter":
            value = self.parameters[node["parameter"]]
            return f"({value} != 0u8)" if node["type"]["kind"] == "bool" else value
        if op == "convert":
            if node["requires"] or any(item in ABNORMAL_OUTCOMES for item in node["outcomes"]):
                raise SharedUnsupported("checked or abnormal conversion has no executable lowering rule")
            if node["value"]["op"] == "literal":
                if node["type"]["kind"] == "bool":
                    return "true" if node["value"]["value"] else "false"
                return str(node["value"]["value"] % (2 ** node["type"]["bits"])) + rattle_type(node["type"])
            value = self.expr(node["value"])
            if node["type"]["kind"] == "bool":
                return f"({value} != 0)"
            source_type = node["value"]["type"]
            if source_type.get("signed") and source_type["bits"] < node["type"]["bits"]:
                sign = 1 << (source_type["bits"] - 1)
                target = rattle_type(node["type"])
                extension = (1 << node["type"]["bits"]) - 2 * sign
                return (f"(if {value} < {sign}{rattle_type(source_type)} {{ {value} as {target} }} "
                        f"else {{ ({value} as {target}) | {extension}{target} }})")
            if source_type["bits"] == node["type"]["bits"]:
                return value
            if source_type["bits"] > node["type"]["bits"]:
                value = f"({value} % {2 ** node['type']['bits']}{rattle_type(source_type)})"
            return f"({value} as {rattle_type(node['type'])})"
        if op == "fits":
            left, right = self.expr(node["left"]), self.expr(node["right"])
            ty = node["machine"]
            if ty["signed"]:
                return _signed_operation(node["operator"], left, right, ty)
            maximum = f"{2 ** ty['bits'] - 1}{rattle_type(ty)}"
            if node["operator"] == "+":
                return f"({left} <= ({maximum} - {right}))"
            if node["operator"] == "-":
                return f"({right} <= {left})"
            return f"(({right} == 0) || ({left} <= ({maximum} / {right})))"
        if op == "binary":
            if node["operator"] in {"/", "%"} and node["requires"] == ["nonzero-divisor"]:
                if node["type"]["signed"]:
                    return _signed_operation(node["operator"], self.expr(node["left"]),
                                             self.expr(node["right"]), node["type"])
                return f"({self.expr(node['left'])} {node['operator']} {self.expr(node['right'])})"
            if node["requires"] or any(item in ABNORMAL_OUTCOMES for item in node["outcomes"]):
                raise SharedUnsupported(
                    f"overflow-checked operator {node['operator']!r} has no wrapping executable rule"
                )
            left, right, operator = self.expr(node["left"]), self.expr(node["right"]), node["operator"]
            methods = {"+": "wrapping_add", "-": "wrapping_sub", "*": "wrapping_mul"}
            if operator in methods:
                if node["domain"]["overflow"] != "modulo-2^bits":
                    raise SharedUnsupported("non-wrapping arithmetic has no wrapping executable rule")
                return f"({left}).{methods[operator]}({right})"
            if operator in {"<<", ">>"}:
                width = node["type"]["bits"]
                if node["right"]["op"] == "literal":
                    count = str(node["right"]["value"] % width)
                else:
                    count = f"({right} % {width}{rattle_type(node['right']['type'])})"
                if operator == ">>" and node["type"]["signed"]:
                    suffix = rattle_type(node["type"])
                    if _sign_extension_shift(node):
                        return f"0{suffix}.wrapping_sub(({left} >> {count}))"
                    mask = f"{(1 << width) - 1}{suffix}"
                    sign = f"{1 << (width - 1)}{suffix}"
                    shift = (f"(if {left} < {sign} {{ {left} >> {count} }} "
                             f"else {{ {mask} ^ (({mask} ^ {left}) >> {count}) }})")
                    if node["left"]["op"] == "parameter" and node["right"]["op"] == "literal":
                        return self.shifts.setdefault(shift, f"shift_{len(self.shifts)}")
                    return shift
                return f"({left} {operator} {count})"
            if operator in {"<", "<=", ">", ">="} and node["left"]["type"].get("signed"):
                ty = node["left"]["type"]
                sign = f"{1 << (ty['bits'] - 1)}{rattle_type(ty)}"
                left, right = (f"({x} ^ {sign})" for x in (left, right))
            if operator in {"==", "!=", "<", "<=", ">", ">=", "&&", "||", "&", "|", "^"}:
                return f"({left} {operator} {right})"
            raise SharedUnsupported("no executable binary rule for " + operator)
        if op == "unary":
            if node["operator"] == "-" and node["type"].get("signed"):
                return f"0{rattle_type(node['type'])}.wrapping_sub({self.expr(node['operand'])})"
            if node["operator"] != "!" or node["requires"] or node["outcomes"] != ["normal"]:
                raise SharedUnsupported("no executable unary rule for " + node["operator"])
            value = self.expr(node["operand"])
            return f"(!{value})" if node["operand"]["type"]["kind"] == "bool" else f"({value} == 0)"
        if op == "conditional":
            return f"(if {self.expr(node['condition'])} {{ {self.expr(node['then'])} }} else {{ {self.expr(node['else'])} }})"
        raise SharedUnsupported("no executable expression rule for " + op)

    def code(self, node):
        op = node["op"]
        if op == "scope":
            return "{\n" + self.code(node["statements"][0]) + "\n}"
        if op == "return":
            expr = node["value"] if self.output is None else node["state"][self.output["id"]]
            value = self.expr(expr)
            if (self.output or node)["type"]["kind"] == "bool":
                value = f"if {value} {{ 1u8 }} else {{ 0u8 }}"
            return "return " + value + ";"
        if op == "assert":
            return ("if " + self.expr(node["condition"]) + " {\n" + self.code(node["then"])
                    + "\n} else { return 0" + _boundary_type((self.output or node)["type"]) + "; }")
        if op == "if":
            then_code = self.code(node["then"])
            else_code = self.code(node["else"])
            if node["then"]["op"] != "scope":
                then_code = "{\n" + then_code + "\n}"
            if node["else"]["op"] != "scope":
                else_code = "{\n" + else_code + "\n}"
            return "if " + self.expr(node["condition"]) + " " + then_code + " else " + else_code
        raise SharedUnsupported("no executable statement rule for " + op)


def _integer_parts(node, names, result):
    """Represent an exact mathematical integer as a difference of naturals."""
    op = node["op"]
    if op in {"old", "to-math"}:
        return _integer_parts(node["value"], names, result)
    if op == "literal":
        value = node["value"]
        return str(max(value, 0)), str(max(-value, 0))
    if node["type"]["kind"] == "mathematical-integer":
        if op == "conditional":
            test = shared_contract_expression(node["condition"], names, result)
            yes = _integer_parts(node["then"], names, result)
            no = _integer_parts(node["otherwise"], names, result)
            return tuple(f"(cond {test} {a} {b})" for a, b in zip(yes, no))
        if op not in {"+", "-", "*", "/", "%"}:
            raise SharedUnsupported("unsupported mathematical expression " + op)
        a, b = _integer_parts(node["left"], names, result)
        c, d = _integer_parts(node["right"], names, result)
        if b == d == "0" and op != "-":
            return f"({a} {op} {c})", "0"
        if op == "+":
            return f"({a} + {c})", f"({b} + {d})"
        if op == "-":
            return f"({a} + {d})", f"({b} + {c})"
        if op == "*":
            return f"(({a} * {c}) + ({b} * {d}))", f"(({a} * {d}) + ({b} * {c}))"
        # Divide magnitudes, then restore the quotient sign. A remainder
        # takes the dividend sign, including when the divisor is negative.
        dividend = f"(({a} - {b}) + ({b} - {a}))"
        divisor = f"(({c} - {d}) + ({d} - {c}))"
        magnitude = f"({dividend} {op} {divisor})"
        negative = f"(ltb {a} {b})"
        if op == "/":
            negative = f"(not (beq {negative} (ltb {c} {d})))"
        return f"(cond {negative} 0 {magnitude})", f"(cond {negative} {magnitude} 0)"
    value = shared_contract_expression(node, names, result)
    ty = node["type"]
    if ty.get("signed"):
        sign = 1 << (ty["bits"] - 1)
        return value, f"(cond (ltb {value} {sign}) 0 {sign * 2})"
    return value, "0"


def shared_contract_expression(node, names, result):
    """Translate a shared typed contract term to AnTT boolean/Nat syntax."""
    op = node["op"]
    if op == "literal":
        if node["type"]["kind"] == "bool":
            return "true" if node["value"] else "false"
        if is_machine_scalar(node["type"]):
            return str(machine_bits(node["value"], node["type"]))
        if node["value"] < 0:
            raise SharedUnsupported("negative contract literal requires signed mathematical integers")
        return str(node["value"])
    if op == "symbol":
        if node["name"] != "result" and node["name"] not in names:
            raise SharedUnsupported("unknown source parameter in contract: " + node["name"])
        value = result if node["name"] == "result" else names[node["name"]]
        return f"(not (eqb {value} 0))" if node["type"]["kind"] == "bool" else value
    if op == "cast-unsigned":
        # Machine values already denote the compiler-width bit pattern.
        return shared_contract_expression(node["value"], names, result)
    if op in {"to-math", "old"}:
        # Entry snapshots have already been bound by _contract_boolean.
        return shared_contract_expression(node["value"], names, result)
    if op == "conditional":
        return "(cond " + " ".join(
            shared_contract_expression(node[key], names, result) for key in ("condition", "then", "otherwise")
        ) + ")"
    if op == "unary!":
        return f"(not {shared_contract_expression(node['value'], names, result)})"
    if "left" in node and "right" in node:
        if op in {"==", "!=", "<", "<=", ">", ">="} and node["left"]["type"]["kind"] != "bool":
            a, b = _integer_parts(node["left"], names, result)
            c, d = _integer_parts(node["right"], names, result)
            left = a if d == "0" else f"({a} + {d})"
            right = c if b == "0" else f"({c} + {b})"
        else:
            left = shared_contract_expression(node["left"], names, result)
            right = shared_contract_expression(node["right"], names, result)
        if op in {"<<", ">>"}:
            width = node["type"]["bits"]
            scale = f"(2 ^ ({right} % {width}))"
            if op == ">>" and node["type"]["signed"]:
                mask = (1 << width) - 1
                return (f"(cond (ltb {left} {1 << (width - 1)}) ({left} / {scale}) "
                        f"(bit_xor {mask} ((bit_xor {mask} {left}) / {scale})))")
            return f"(({left} * {scale}) % {2 ** width})" if op == "<<" else f"({left} / {scale})"
        if op in {"/", "%"}:
            if node["right"]["type"].get("signed") or node["left"]["type"].get("signed"):
                raise SharedUnsupported("signed division needs truncation toward zero")
            return f"({left} {op} {right})"
        if op in {"&", "|", "^"}:
            name = {"&": "bit_and", "|": "bit_or", "^": "bit_xor"}[op]
            return f"({name} {left} {right})"
        if op in {"+", "*"}:
            value = f"({left} {op} {right})"
            if node.get("domain") == "machine":
                if not is_machine_scalar(node["type"]) or node.get("overflow") != "modulo-2^bits":
                    raise SharedUnsupported("machine contract arithmetic requires modulo-2^bits wrapping")
                value = f"({value} % {2 ** node['type']['bits']})"
            return value
        if op == "-":
            if node.get("domain") == "machine":
                if not is_machine_scalar(node["type"]) or node.get("overflow") != "modulo-2^bits":
                    raise SharedUnsupported("machine contract subtraction requires modulo-2^bits wrapping")
                modulus = 2 ** node["type"]["bits"]
                return f"((({left} + {modulus}) - {right}) % {modulus})"
            raise SharedUnsupported("mathematical subtraction requires signed integers, not truncated Nat subtraction")
        if op in {"==", "!=", "<", "<=", ">", ">="}:
            if node["left"]["type"]["kind"] == "bool":
                if op not in {"==", "!="}:
                    raise SharedUnsupported("boolean ordering is unsupported")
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
    raise SharedUnsupported("contract expression needs a checked rule: " + op)


def _entry_symbols(node, entry=False):
    """Resolve old() before translating mathematical or machine terms."""
    if not isinstance(node, dict) or "op" not in node:
        return node
    if node["op"] == "old":
        return _entry_symbols(node["value"], True)
    if entry and node["op"] == "symbol":
        return {**node, "name": "@entry." + node["name"]}
    return {k: _entry_symbols(v, entry) for k, v in node.items()}


def _contract_boolean(unit, kind, names, result, *, post_state=None):
    contract = unit["contract"]
    if kind == "ensures":
        arguments = " ".join(names.values())
        names = {**names, **{"@entry." + key: value for key, value in names.items()}}
        for i, parameter in enumerate(_mutable_inputs(unit)):
            names[parameter["name"]] = f"(state_{i} {arguments})"
        if post_state is not None:
            names.update(post_state)
    # Division in an assertion must be defined. Never let a partial
    # precondition silently shrink the domain of a proof.
    clauses = []
    event = unit["source_receipt"].get("atomic_event")
    if kind == "ensures" and event:
        from .schema import ATOMIC_ORDERS
        actual = ATOMIC_ORDERS.index(event["ordering"])
        required = ATOMIC_ORDERS.index(contract["models"]["atomic_ordering"])
        clauses.append(f"(eqb {actual} {required})")
    observations = {}
    for projection in unit["source_receipt"].get("parameter_projections", []):
        bindings = projection["bindings"]
        for index, byte in zip(projection["slice_offsets"] or [], bindings[1:]):
            observations[byte["name"]] = f"(ltb {index} {names[bindings[0]['name']]})"
        for variant in projection["variants"]:
            index = variant["payload_index"]
            if index is not None:
                name = bindings[index]["name"]
                observations[name] = f"(eqb {names[bindings[0]['name']]} {variant['tag']})"

    def require_defined(test, path):
        for condition in reversed(path):
            test = f"((not {condition}) || {test})"
        clauses.append(test)

    def visit(node, path=()):
        op = node["op"]
        if op == "symbol" and node["name"].removeprefix("@entry.") in observations:
            if kind == "requires":
                raise SharedUnsupported("slice or variant access in requires needs a separate validity proof")
            require_defined(observations[node["name"].removeprefix("@entry.")], path)
        if op in {"/", "%"}:
            divisor = node["right"]
            if divisor["op"] != "literal" or divisor["value"] <= 0:
                if kind == "requires":
                    raise SharedUnsupported("division in a precondition requires a positive constant divisor")
                a, b = _integer_parts(divisor, names, result)
                require_defined(f"(not (eqb {a} {b}))", path)
        if op == "conditional":
            visit(node["condition"], path)
            test = shared_contract_expression(node["condition"], names, result)
            visit(node["then"], (*path, test))
            visit(node["otherwise"], (*path, f"(not {test})"))
        elif op in {"&&", "||", "==>"}:
            visit(node["left"], path)
            test = shared_contract_expression(node["left"], names, result)
            visit(node["right"], (*path, f"(not {test})" if op == "||" else test))
        else:
            for child in node.values():
                if isinstance(child, dict) and "op" in child:
                    visit(child, path)

    for clause in contract[kind]:
        clause = _entry_symbols(clause)
        visit(clause)
        clauses.append(shared_contract_expression(clause, names, result))
    return " && ".join(clauses) or "true"


def _nonzero_parameters(unit):
    return {field["parameter"] for item in unit.get("source_receipt", {}).get("parameter_projections", [])
            for field in item["bindings"] if field.get("nonzero")}


def _parameter_limits(unit):
    # A discriminant is a logical variant index. No assumption about byte
    # layout or niche encoding is needed for a typed MIR switch.
    limits = {p["id"]: 1 << p["type"]["bits"] for p in unit["parameters"]}
    if unit["language"] == "rust":
        if unit["source_receipt"].get("cursor_split"):
            limits[unit["parameters"][1]["id"]] //= 2
        for item in unit["source_receipt"].get("parameter_projections", []):
            if item["slice_offsets"] is not None:
                # A valid byte slice cannot span more than isize::MAX bytes.
                limits[item["bindings"][0]["parameter"]] //= 2
            if item["variants"]:
                limits[item["bindings"][0]["parameter"]] = len(item["variants"])
    return [limits[p["id"]] for p in unit["parameters"]]


# An inhabitant is a finite derivation of the actual loop result, with
# the overflow check discharged at each increment. The invariant connects
# the entry value plus remaining iterations to the final scalar result.
_COUNT_INDUCTION = """data Count (m n : ℕ) : ℕ → ℕ → Type 0 where
  finish : {i out : ℕ} → n < suc i → i ≡ out → Count m n i out
  tick : {i out : ℕ} → i < n → suc i < m → Count m n (suc i) out → Count m n i out

induction : (fuel m n i out : ℕ) → n < m → i < m → fuel ≡ n - i → out ≡ i + fuel → Count m n i out
induction zero m n i out hn hi h e = finish omega omega
induction (suc k) m n i out hn hi h e = tick omega omega (induction k m n (suc i) out hn omega omega omega)

"""


def _counted_proof(unit, args, application):
    loop = unit.get("source_receipt", {}).get("induction")
    if not loop:
        return None
    start = loop["initial"]
    i = args[start["parameter"]] if "parameter" in start else str(start["literal"])
    n = args[loop["bound"]]
    modulus = 1 << unit["result_type"]["bits"]
    return (f"Count {modulus} {n} {i} ({application})",
            f"induction ({n} - {i}) {modulus} {n} {i} ({application}) omega omega omega grind")


SCALAR_IMPORTS = """from Prim.Native.Nat use ℕ, bit_and, bit_or, bit_xor, ◌+◌, ◌-◌, ◌*◌, ◌%◌, ◌/◌, ◌^◌, ◌<◌
from native.Bool use eqb, leb, ltb
from std.Bool use Bool, true, false, cond, not, beq, ◌&&◌, ◌||◌
from std.Path use ◌≡◌
"""
SCALAR_RULES = "from Scalar use Expr, literal, parameter, convert, extend, nonzero, add, subtract, multiply, shift_left, shift_right, arithmetic_right, divide, modulo, signed_div, signed_rem, signed_add_ok, signed_sub_ok, signed_mul_ok, mask, union_bits, xor_bits, fits_add, fits_mul, equal, less, less_equal, negate, both, either, select, Code, scope, returns, branch, guard, run, succeeds\n\n"


def generate_from_unit(unit, directory, rattle_root, antt_root, *, callee_proofs=None, validate_scalar=None):
    """Write a fresh Rattle + AnTT project for a validated shared VerificationUnit."""
    check_unit_supported(unit, callee_proofs=callee_proofs)
    serialized = SharedSerialize(unit).code(unit["body"])
    executable = SharedEmit(unit).function_body(unit["body"])
    names = {p["name"]: "p" + str(i) for i, p in enumerate(unit["parameters"])}
    parameters = list(names.values())
    arguments = " ".join(parameters)
    binders = " ".join(f"({name} : ℕ)" for name in parameters)
    environment = "0"
    for i, name in reversed(list(enumerate(parameters))):
        environment = f"cond (eqb index {i}) {name} ({environment})"
    application = "source " + arguments if arguments else "source"

    def boolean(kind, result):
        return _contract_boolean(unit, kind, names, result)

    pre = boolean("requires", "0")
    post = boolean("ensures", "result")
    ranges = [f"{name} < {limit}" for name, limit in zip(parameters, _parameter_limits(unit))]
    nonzero = _nonzero_parameters(unit)
    ranges.extend(f"0 < {name}" for name, p in zip(parameters, unit["parameters"]) if p["id"] in nonzero)
    assumptions = " → ".join(ranges + [f"({pre}) ≡ true"])
    hypotheses = " ".join("h" + str(i) for i in range(len(ranges) + 1))
    imports = SCALAR_IMPORTS
    specs = imports + SCALAR_RULES
    specs += f"abbrev pub program : Code\nprogram = {serialized}\n\nabbrev pub source : {'ℕ → ' * len(parameters)}ℕ\nsource"
    if arguments:
        specs += f" {arguments}"
    specs += f" = run program (λ index. {environment})\n"
    specs += f"abbrev pub safe : {'ℕ → ' * len(parameters)}Bool\nsafe"
    if arguments:
        specs += f" {arguments}"
    specs += f" = succeeds program (λ index. {environment})\n"
    safety = "safe " + arguments if arguments else "safe"
    states = []
    for i, parameter in enumerate(_mutable_inputs(unit)):
        state = SharedSerialize(unit, parameter).code(unit["body"])
        states.append((parameter, SharedEmit(unit, parameter).function_body(unit["body"])))
        specs += f"abbrev pub state_program_{i} : Code\nstate_program_{i} = {state}\n"
        specs += f"abbrev pub state_{i} : {'ℕ → ' * len(parameters)}ℕ\n"
        specs += f"state_{i} {arguments} = run state_program_{i} (λ index. {environment})\n"
        serialized += state
    needs_bit_laws = any(token in serialized for token in ("(mask ", "(union_bits ", "(xor_bits ", "(arithmetic_right "))
    needs_bit_laws |= "bit_" in pre or "bit_" in post
    absorption = "(bit_and (bit_or " in post or ("(union_bits " in serialized and "(bit_and (state_" in post)
    clearing = "(mask (union_bits " in serialized and "(xor_bits " in serialized
    obligations = imports
    if absorption or clearing:
        obligations += "from native.Bits use eq_of_test_bit-eq, digit_laws\n"
    if needs_bit_laws:
        obligations += "from native.Bits use bit_laws\n"
    outputs = "".join(f", state_{i}" for i in range(len(states)))
    obligations += f"from cpp_contracts_checked use source, safe{outputs}\n\n"
    if absorption:
        obligations += """absorption : (x y : ℕ) → bit_and (bit_or x y) y ≡ y
absorption x y = eq_of_test_bit-eq _ _ λ i. simp digit_laws grind_qf

"""
    if clearing:
        obligations += """clear_flags : (x y m : ℕ) → bit_and (bit_or x y) (bit_xor y m) ≡
  bit_or (bit_xor (bit_and x m) (bit_and (bit_and x y) m)) (bit_xor y (bit_and y m))
clear_flags x y m = eq_of_test_bit-eq _ _ λ i. simp digit_laws grind_qf

"""
    quantification = binders + " → " if binders else ""
    conclusion = f"(let result : ℕ = {application} in ({safety}) && ({post})) ≡ true"
    count = _counted_proof(unit, parameters, application)
    if count:
        obligations = "from Prim.Native.Nat use zero, suc\n" + obligations + _COUNT_INDUCTION
        conclusion = f"{count[0]} × ({conclusion})"
    obligations += f"source_contract : {quantification}{assumptions} → {conclusion}\n"
    lhs = f"source_contract {arguments} {hypotheses}".strip()
    tactic = "grind bit_laws" if needs_bit_laws else "grind"
    if absorption or clearing:
        laws = ["bit_laws"] + (["absorption"] if absorption else []) + (["clear_flags"] if clearing else [])
        tactic = "grind (" + ", ".join(laws) + ")"
    if count:
        tactic = f"({count[1]}, {tactic})"
    obligations += f"{lhs} = {tactic}\n"

    params_rt = ", ".join(name + ": " + _boundary_type(p["type"]) for name, p in zip(parameters, unit["parameters"]))
    program = '#![targets("x86_64-linux")]\n\n#[total]\npub fn verified(' + params_rt + ") -> " + _boundary_type(unit["result_type"]) + "\n"
    program += f"    ensures {{ result ≡ specs.{application} }}\n{executable}\n\n"
    for i, (parameter, body) in enumerate(states):
        program += f"#[total]\npub fn verified_state_{i}({params_rt}) -> {_boundary_type(parameter['type'])}\n"
        program += f"    ensures {{ result ≡ specs.state_{i} {arguments} }}\n{body}\n\n"
    program += "#[total]\nfn main() {}\n"

    from cpp_contracts.verification.backend import RATTLE_BUILD_FILE, rattle_module_file
    # AnTT rejects carriage returns, including CRLF in an installed source file.
    scalar_antt = SCALAR_ANTT_PATH.read_bytes()
    if validate_scalar is not None:
        validate_scalar(scalar_antt)
    scalar_antt = scalar_antt.decode("utf-8").replace("\r\n", "\n").replace("\r", "\n")
    files = {
        "src/main.rt": program,
        "specs/Lib.antt": "pub mod Scalar\n" + specs.replace("from Scalar use", "from Rattle.checked.specs.Scalar use"),
        "specs/Scalar.antt": scalar_antt,
        "proofs/Lib.antt": "pub from Rattle.core.specs.Lemmas.Auto use auto as default_tactic\n",
        "BUILD.bazel": RATTLE_BUILD_FILE,
        "MODULE.bazel": rattle_module_file(rattle_root),
        "antt/antt-project.json": json.dumps({
            "name": "obligations",
            "mounts": {
                "std": str(Path(antt_root).resolve() / "lib"),
                "native": str(Path(antt_root).resolve() / "lib/native"),
                "cpp_contracts_checked": "../specification",
            },
            "native-extensions": ["nat"],
        }),
        "antt/src/Lib.antt": obligations,
        "specification/antt-project.json": json.dumps({
            "name": "cpp_contracts_checked",
            "mounts": {
                "std": str(Path(antt_root).resolve() / "lib"),
                "native": str(Path(antt_root).resolve() / "lib/native"),
            },
            "native-extensions": ["nat"],
        }),
        "specification/src/Lib.antt": "pub mod Scalar\n" + specs.replace("from Scalar use", "from cpp_contracts_checked.Scalar use"),
        "specification/src/Scalar.antt": scalar_antt,
    }
    directory = Path(directory)
    if directory.exists():
        raise ValueError("generated directory must be fresh")
    for name, content in files.items():
        path = directory / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(content, encoding="utf-8", newline="")
    return sorted(files)


def generate_counterexample_from_unit(unit, project, arguments, antt_root):
    """Generate a concrete AnTT counterexample obligation for a shared VerificationUnit."""
    if len(arguments) != len(unit["parameters"]):
        raise ValueError("counterexample arity must match the source parameters")
    arguments = [machine_bits(v, p["type"]) for v, p in zip(arguments, unit["parameters"])]
    names = {p["name"]: str(value) for p, value in zip(unit["parameters"], arguments)}

    def boolean(kind):
        return _contract_boolean(unit, kind, names, "result")

    source = "source" + (" " + " ".join(map(str, arguments)) if arguments else "")
    safety = "safe" + (" " + " ".join(map(str, arguments)) if arguments else "")
    limits = _parameter_limits(unit)
    if any(value >= limit for value, limit in zip(arguments, limits)):
        raise ValueError("counterexample does not inhabit the original enum or slice type")
    nonzero = _nonzero_parameters(unit)
    if any(value == 0 and param["id"] in nonzero for param, value in zip(unit["parameters"], arguments)):
        raise ValueError("zero does not inhabit a NonZero field")
    facts = [f"{value} < {limit}" for value, limit in zip(arguments, limits)]
    facts.extend(f"0 < {v}" for p, v in zip(unit["parameters"], arguments) if p["id"] in nonzero)
    facts += [f"({boolean('requires')}) ≡ true", f"(let result : ℕ = {source} in ({safety}) && ({boolean('ensures')})) ≡ false"]
    proofs = ["grind"] * len(facts)
    count = _counted_proof(unit, list(names.values()), source)
    if count:
        facts.append(count[0])
        proofs.append(count[1])
    statement = "checked_counterexample : " + " × ".join("(" + fact + ")" for fact in facts) + "\n"
    statement += "checked_counterexample = (" + ", ".join(proofs) + ")\n"
    imports = """from Prim.Native.Nat use ℕ, bit_and, bit_or, bit_xor, ◌+◌, ◌-◌, ◌*◌, ◌%◌, ◌/◌, ◌^◌, ◌<◌
from native.Bool use eqb, leb, ltb
from std.Bool use true, false, cond, not, beq, ◌&&◌, ◌||◌
from std.Path use ◌≡◌
from cpp_contracts_checked use source, safe"""
    imports += "".join(f", state_{i}" for i in range(len(_mutable_inputs(unit)))) + "\n\n"
    if count:
        imports = "from Prim.Native.Nat use zero, suc\n" + imports + _COUNT_INDUCTION
    directory = Path(project) / "counterexample"
    if directory.exists():
        raise ValueError("counterexample project must be fresh")
    (directory / "src").mkdir(parents=True)
    (directory / "src/Lib.antt").write_text(imports + statement)
    (directory / "antt-project.json").write_text(json.dumps({
        "name": "counterevidence",
        "mounts": {
            "std": str(Path(antt_root).resolve() / "lib"),
            "native": str(Path(antt_root).resolve() / "lib/native"),
            "cpp_contracts_checked": "../specification",
        },
        "native-extensions": ["nat"],
    }))
    return directory
