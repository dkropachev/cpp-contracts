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

SCALAR_ANTT_PATH = Path(__file__).resolve().parents[1] / "verification/Scalar.antt"


class SharedUnsupported(ValueError):
    """A construct, arithmetic overflow mode, or contract feature outside the shared scalar proof subset."""


def is_unsigned_scalar(type_):
    return type_.get("kind") == "integer" and type_.get("signed") is False and type_.get("bits") in {8, 16, 32, 64, 128}


def rattle_type(type_):
    if is_unsigned_scalar(type_):
        return "u" + str(type_["bits"])
    if type_.get("kind") == "bool":
        return "bool"
    raise SharedUnsupported("shared scalar backend supports unsigned 8/16/32/64/128-bit values and boolean expressions")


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


def _check_scalar_boundary(unit):
    """Check the definition independently of contract readiness."""
    try:
        validate_unit(unit)
    except SharedSchemaError as error:
        raise SharedUnsupported("invalid shared unit: " + str(error)) from error
    if unit["extraction_status"] != "extracted":
        raise SharedUnsupported(unit["unsupported_reason"] or "function body was not extracted")
    if unit["closure_status"] != "extracted":
        raise SharedUnsupported("dependency closure is " + unit["closure_status"])
    if unit["dependencies"]:
        names = ", ".join(dep["qualified_name"] for dep in unit["dependencies"])
        raise SharedUnsupported("calls/dependencies need checked callee correspondence; no axioms introduced: " + names)
    if unit["assumptions"]:
        raise SharedUnsupported("external assumptions have no validated boundary in this scalar backend")
    if not is_unsigned_scalar(unit["result_type"]) or any(
        not is_unsigned_scalar(p["type"]) for p in unit["parameters"]
    ):
        raise SharedUnsupported("function boundary requires unsigned 8-, 16-, 32-, 64- or 128-bit values")
    if any(not p["name"] for p in unit["parameters"]):
        raise SharedUnsupported("unnamed parameters need an explicit contract-symbol binding")


def check_scalar_body(unit):
    """Exercise both lowering paths without inventing a contract for pending bodies."""
    _check_scalar_boundary(unit)
    SharedSerialize(unit).code(unit["body"])
    SharedEmit(unit).code(unit["body"])


def check_unit_supported(unit):
    """Fail closed if the unit falls outside the checked wrapping scalar subset."""
    _check_scalar_boundary(unit)
    contract = unit["contract"]
    if contract["status"] != "ready":
        raise SharedUnsupported("contract is pending")
    if contract["models"]:
        raise SharedUnsupported("model/ghost obligations require an extended semantics")
    if any(item.get("op") != "empty-footprint" for item in contract["modifies"]):
        raise SharedUnsupported("nonempty modification footprint requires a checked state model")
    outcomes = contract["outcomes"]
    if outcomes["panics"] != "forbidden":
        raise SharedUnsupported("shared scalar subset requires explicit non-panicking outcome contract")
    throws = outcomes["throws"]
    if not throws or any(item.get("op") != "literal" or item.get("value") is not False for item in throws):
        raise SharedUnsupported("only explicit throws false is supported for this nonthrowing scalar subset")


class SharedSerialize:
    """Serialize a validated shared scalar body into Scalar.antt Expr/Code."""

    def __init__(self, unit):
        self.parameters = {p["id"]: i for i, p in enumerate(unit["parameters"])}
        self.nonzero = []

    def expr(self, node):
        op, type_ = node["op"], node["type"]
        if op == "literal":
            if type_["kind"] == "bool":
                return f"(literal {1 if node['value'] else 0})"
            if type_["kind"] == "integer" and isinstance(node["value"], int) and node["value"] >= 0:
                return f"(literal {int(node['value'])})"
            raise SharedUnsupported("negative or nonintegral source literal")
        rattle_type(type_)
        if op == "parameter":
            identifier = node["parameter"]
            if identifier not in self.parameters or node["requires"] != ["object-alive", "initialized"]:
                raise SharedUnsupported("parameter read requires an initialized live scalar parameter")
            return f"(parameter {self.parameters[identifier]})"
        if op == "convert":
            if node["requires"] or any(item in ABNORMAL_OUTCOMES for item in node["outcomes"]):
                raise SharedUnsupported("checked or abnormal conversion is outside the wrapping scalar subset")
            value = self.expr(node["value"])
            if node["rule"] == "nonzero" and type_["kind"] == "bool":
                return f"(nonzero {value})"
            if node["rule"] == "congruent-modulo-destination-width" and is_unsigned_scalar(type_):
                return f"(convert {2 ** type_['bits']} {value})"
            raise SharedUnsupported("conversion requires an additional checked rule: " + node["rule"])
        if op == "fits":
            left, right = self.expr(node["left"]), self.expr(node["right"])
            if node["operator"] == "-":
                return f"(less_equal {right} {left})"
            test = "fits_add" if node["operator"] == "+" else "fits_mul"
            return f"({test} {2 ** node['machine']['bits']} {left} {right})"
        if op == "binary":
            if node["operator"] in {"/", "%"}:
                left, right = self.expr(node["left"]), self.expr(node["right"])
                if (node["requires"] != ["nonzero-divisor"] or node["outcomes"] != ["normal"]
                        or not is_unsigned_scalar(type_) or right not in self.nonzero):
                    raise SharedUnsupported("division requires a dominating nonzero assertion")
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
            if operator in arithmetic and is_unsigned_scalar(type_):
                domain = node["domain"]
                if domain["arithmetic"] != "machine" or domain["overflow"] != "modulo-2^bits":
                    raise SharedUnsupported(
                        f"operator {operator!r} requires explicit wrapping modulo-2^bits arithmetic, got {domain['overflow']!r}"
                    )
                return f"({arithmetic[operator]} {2 ** type_['bits']} {left} {right})"
            if operator in {"<<", ">>"}:
                name = "shift_left" if operator == "<<" else "shift_right"
                return f"({name} {type_['bits']} {left} {right})"
            if operator in {"&", "|", "^"}:
                name = {"&": "mask", "|": "union_bits", "^": "xor_bits"}[operator]
                return f"({name} {left} {right})"
            if operator in relation:
                return f"({relation[operator]} {left} {right})"
            if operator == "!=":
                return f"(negate (equal {left} {right}))"
            if operator in {">", ">="}:
                return f"({'less' if operator == '>' else 'less_equal'} {right} {left})"
            raise SharedUnsupported("unsupported binary operator " + operator)
        if op == "unary":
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
            return f"(returns {self.expr(node['value'])})"
        if op == "assert":
            condition = self.expr(node["condition"])
            test = node["condition"]
            # rustc emits assert(!(divisor == 0)). Only that assertion's
            # successful continuation may use the same symbolic divisor.
            match test:
                case {"op": "unary", "operator": "!", "operand": {
                    "op": "binary", "operator": "==", "left": divisor,
                    "right": {"op": "literal", "value": 0}
                }} if is_unsigned_scalar(divisor["type"]):
                    self.nonzero.append(self.expr(divisor))
                    try:
                        body = self.code(node["then"])
                    finally:
                        self.nonzero.pop()
                case _:
                    body = self.code(node["then"])
            return f"(guard {condition} {body})"
        if op == "if":
            return f"(branch {self.expr(node['condition'])} {self.code(node['then'])} {self.code(node['else'])})"
        raise SharedUnsupported("no checked terminal control rule for " + op)


class SharedEmit:
    """Emit executable Rattle directly from a shared scalar unit, independently of SharedSerialize."""

    def __init__(self, unit):
        self.parameters = {p["id"]: "p" + str(i) for i, p in enumerate(unit["parameters"])}

    def expr(self, node):
        op = node["op"]
        if op == "literal":
            if node["type"]["kind"] == "bool":
                return "true" if node["value"] else "false"
            if node["type"].get("signed") and node["value"] >= 0:
                return f"{node['value']}u{node['type']['bits']}"
            return str(node["value"]) + rattle_type(node["type"])
        if op == "parameter":
            return self.parameters[node["parameter"]]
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
            if source_type["bits"] > node["type"]["bits"]:
                value = f"({value} % {2 ** node['type']['bits']}{rattle_type(source_type)})"
            return f"({value} as {rattle_type(node['type'])})"
        if op == "fits":
            left, right = self.expr(node["left"]), self.expr(node["right"])
            ty = node["machine"]
            maximum = f"{2 ** ty['bits'] - 1}{rattle_type(ty)}"
            if node["operator"] == "+":
                return f"({left} <= ({maximum} - {right}))"
            if node["operator"] == "-":
                return f"({right} <= {left})"
            return f"(({right} == 0) || ({left} <= ({maximum} / {right})))"
        if op == "binary":
            if node["operator"] in {"/", "%"} and node["requires"] == ["nonzero-divisor"]:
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
                return f"({left} {operator} {count})"
            if operator in {"==", "!=", "<", "<=", ">", ">=", "&&", "||", "&", "|", "^"}:
                return f"({left} {operator} {right})"
            raise SharedUnsupported("no executable binary rule for " + operator)
        if op == "unary":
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
            return "return " + self.expr(node["value"]) + ";"
        if op == "assert":
            return ("if " + self.expr(node["condition"]) + " {\n" + self.code(node["then"])
                    + "\n} else { return 0" + rattle_type(node["type"]) + "; }")
        if op == "if":
            then_code = self.code(node["then"])
            else_code = self.code(node["else"])
            if node["then"]["op"] != "scope":
                then_code = "{\n" + then_code + "\n}"
            if node["else"]["op"] != "scope":
                else_code = "{\n" + else_code + "\n}"
            return "if " + self.expr(node["condition"]) + " " + then_code + " else " + else_code
        raise SharedUnsupported("no executable statement rule for " + op)


def shared_contract_expression(node, names, result):
    """Translate a shared typed contract term to AnTT boolean/Nat syntax."""
    op = node["op"]
    if op == "literal":
        if node["type"]["kind"] == "bool":
            return "true" if node["value"] else "false"
        if node["value"] < 0:
            raise SharedUnsupported("negative contract literal requires signed mathematical integers")
        return str(node["value"])
    if op == "symbol":
        if node["name"] == "result":
            return result
        if node["name"] not in names:
            raise SharedUnsupported("unknown source parameter in contract: " + node["name"])
        return names[node["name"]]
    if op in {"to-math", "old"}:
        # Pure scalar subset has no stores/aliases/calls; parameters retain entry values.
        return shared_contract_expression(node["value"], names, result)
    if op == "conditional":
        return "(cond " + " ".join(
            shared_contract_expression(node[key], names, result) for key in ("condition", "then", "otherwise")
        ) + ")"
    if op == "unary!":
        return f"(not {shared_contract_expression(node['value'], names, result)})"
    if "left" in node and "right" in node:
        left = shared_contract_expression(node["left"], names, result)
        right = shared_contract_expression(node["right"], names, result)
        if op in {"<<", ">>"}:
            width = node["type"]["bits"]
            scale = f"(2 ^ ({right} % {width}))"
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
                if not is_unsigned_scalar(node["type"]) or node.get("overflow") != "modulo-2^bits":
                    raise SharedUnsupported("machine contract arithmetic requires unsigned modulo-2^bits wrapping")
                value = f"({value} % {2 ** node['type']['bits']})"
            return value
        if op == "-":
            if node.get("domain") == "machine":
                if not is_unsigned_scalar(node["type"]) or node.get("overflow") != "modulo-2^bits":
                    raise SharedUnsupported("machine contract subtraction requires unsigned modulo-2^bits wrapping")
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


def _contract_boolean(contract, kind, names, result):
    # Division in an assertion must be defined. Never let a partial
    # precondition silently shrink the domain of a proof.
    clauses = []

    def visit(node, path=()):
        op = node["op"]
        if op in {"/", "%"}:
            divisor = node["right"]
            if divisor["op"] != "literal" or divisor["value"] <= 0:
                if kind == "requires":
                    raise SharedUnsupported("division in a precondition requires a positive constant divisor")
                value = shared_contract_expression(divisor, names, result)
                check = f"(not (eqb {value} 0))"
                for condition in reversed(path):
                    check = f"((not {condition}) || {check})"
                clauses.append(check)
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
        visit(clause)
        clauses.append(shared_contract_expression(clause, names, result))
    return " && ".join(clauses) or "true"


def generate_from_unit(unit, directory, rattle_root, antt_root):
    """Write a fresh Rattle + AnTT project for a validated shared VerificationUnit."""
    check_unit_supported(unit)
    serialized = SharedSerialize(unit).code(unit["body"])
    executable = SharedEmit(unit).code(unit["body"])
    names = {p["name"]: "p" + str(i) for i, p in enumerate(unit["parameters"])}
    parameters = list(names.values())
    arguments = " ".join(parameters)
    binders = " ".join(f"({name} : ℕ)" for name in parameters)
    environment = "0"
    for i, name in reversed(list(enumerate(parameters))):
        environment = f"cond (eqb index {i}) {name} ({environment})"
    application = "source " + arguments if arguments else "source"
    contract = unit["contract"]

    def boolean(kind, result):
        return _contract_boolean(contract, kind, names, result)

    pre = boolean("requires", "0")
    post = boolean("ensures", "result")
    ranges = [f"{name} < {2 ** p['type']['bits']}" for name, p in zip(parameters, unit["parameters"])]
    assumptions = " → ".join(ranges + [f"({pre}) ≡ true"])
    hypotheses = " ".join("h" + str(i) for i in range(len(ranges) + 1))
    imports = """from Prim.Native.Nat use ℕ, bit_and, bit_or, bit_xor, ◌+◌, ◌-◌, ◌*◌, ◌%◌, ◌/◌, ◌^◌, ◌<◌
from native.Bool use eqb, leb, ltb
from std.Bool use Bool, true, false, cond, not, beq, ◌&&◌, ◌||◌
from std.Path use ◌≡◌
"""
    specs = (
        imports
        + "from Scalar use Expr, literal, parameter, convert, nonzero, add, subtract, multiply, shift_left, shift_right, divide, modulo, mask, union_bits, xor_bits, fits_add, fits_mul, equal, less, less_equal, negate, both, either, select, Code, scope, returns, branch, guard, run, succeeds\n\n"
    )
    specs += f"abbrev pub program : Code\nprogram = {serialized}\n\nabbrev pub source : {'ℕ → ' * len(parameters)}ℕ\nsource"
    if arguments:
        specs += f" {arguments}"
    specs += f" = run program (λ index. {environment})\n"
    specs += f"abbrev pub safe : {'ℕ → ' * len(parameters)}Bool\nsafe"
    if arguments:
        specs += f" {arguments}"
    specs += f" = succeeds program (λ index. {environment})\n"
    safety = "safe " + arguments if arguments else "safe"
    obligations = imports + "from cpp_contracts_checked use source, safe\n\n"
    quantification = binders + " → " if binders else ""
    obligations += f"source_contract : {quantification}{assumptions} → (let result : ℕ = {application} in ({safety}) && ({post})) ≡ true\n"
    lhs = f"source_contract {arguments} {hypotheses}".strip()
    obligations += f"{lhs} = grind\n"

    params_rt = ", ".join(name + ": " + rattle_type(p["type"]) for name, p in zip(parameters, unit["parameters"]))
    program = '#![targets("x86_64-linux")]\n\n#[total]\npub fn verified(' + params_rt + ") -> " + rattle_type(unit["result_type"]) + "\n"
    program += f"    ensures {{ result ≡ specs.{application} }}\n{executable}\n\n#[total]\nfn main() {{}}\n"

    from cpp_contracts.verification.backend import RATTLE_BUILD_FILE, rattle_module_file
    scalar_antt = SCALAR_ANTT_PATH.read_text()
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
        path.write_text(content)
    return sorted(files)


def generate_counterexample_from_unit(unit, project, arguments, antt_root):
    """Generate a concrete AnTT counterexample obligation for a shared VerificationUnit."""
    if len(arguments) != len(unit["parameters"]) or any(
        type(v) is not int or v < 0 or v >= 2 ** p["type"]["bits"]
        for v, p in zip(arguments, unit["parameters"])
    ):
        raise ValueError("counterexample arguments must inhabit the original unsigned parameter types")
    names = {p["name"]: str(value) for p, value in zip(unit["parameters"], arguments)}
    contract = unit["contract"]

    def boolean(kind):
        return _contract_boolean(contract, kind, names, "result")

    source = "source" + (" " + " ".join(map(str, arguments)) if arguments else "")
    safety = "safe" + (" " + " ".join(map(str, arguments)) if arguments else "")
    facts = [f"{value} < {2 ** parameter['type']['bits']}" for value, parameter in zip(arguments, unit["parameters"])]
    facts += [f"({boolean('requires')}) ≡ true", f"(let result : ℕ = {source} in ({safety}) && ({boolean('ensures')})) ≡ false"]
    statement = "checked_counterexample : " + " × ".join("(" + fact + ")" for fact in facts) + "\n"
    statement += "checked_counterexample = (" + ", ".join("grind" for _ in facts) + ")\n"
    imports = """from Prim.Native.Nat use ℕ, bit_and, bit_or, bit_xor, ◌+◌, ◌-◌, ◌*◌, ◌%◌, ◌/◌, ◌^◌, ◌<◌
from native.Bool use eqb, leb, ltb
from std.Bool use true, false, cond, not, beq, ◌&&◌, ◌||◌
from std.Path use ◌≡◌
from cpp_contracts_checked use source, safe

"""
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
