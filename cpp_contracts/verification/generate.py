"""Two independent traversals: an IR semantics value and a Rattle program.

The semantics value is an input to the generic checked evaluator, never a
handwritten equivalent function. Rattle's MIR proof must relate the generated
program to that evaluator for every input in the original target types.
"""

import json
from pathlib import Path

from .backend import RATTLE_BUILD_FILE, rattle_module_file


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


def generate(function, contract, directory, rattle_root, antt_root):
    """Write a fresh generated project. This function itself issues no verdict."""
    check_function(function, contract)
    serialized = Serialize(function).code(function["body"])
    executable = Emit(function).code(function["body"])
    names = {p["name"]: "p" + str(i) for i, p in enumerate(function["parameters"])}
    parameters = list(names.values())
    arguments = " ".join(parameters)
    binders = " ".join(f"({name} : ℕ)" for name in parameters)
    environment = "0"
    for i, name in reversed(list(enumerate(parameters))):
        environment = f"cond (eqb index {i}) {name} ({environment})"
    application = "source " + arguments
    def boolean(kind, result):
        return " && ".join(contract_expression(node, names, result) for node in contract["predicates"][kind]) or "true"
    pre = boolean("requires", "0")
    post = boolean("ensures", "result")
    # Translate and check all predicates before writing any partial project.
    ranges = [f"{name} < {2 ** p['type']['bits']}" for name, p in zip(parameters, function["parameters"])]
    assumptions = " → ".join(ranges + [f"({pre}) ≡ true"])
    hypotheses = " ".join("h" + str(i) for i in range(len(ranges) + 1))
    imports = """from Prim.Native.Nat use ℕ, ◌+◌, ◌*◌, ◌%◌, ◌<◌
from native.Bool use eqb, leb, ltb
from std.Bool use Bool, true, false, cond, not, beq, ◌&&◌, ◌||◌
from std.Path use ◌≡◌
"""
    specs = imports + "from Scalar use Expr, literal, parameter, convert, nonzero, add, subtract, multiply, equal, less, less_equal, negate, both, either, select, Code, scope, returns, branch, run\n\n"
    specs += f"abbrev pub program : Code\nprogram = {serialized}\n\nabbrev pub source : {'ℕ → ' * len(parameters)}ℕ\nsource {arguments} = run program (λ index. {environment})\n"
    obligations = imports + "from cpp_contracts_checked use source\n\n"
    quantification = binders + " → " if binders else ""
    obligations += f"source_contract : {quantification}{assumptions} → (let result : ℕ = {application} in {post}) ≡ true\n"
    obligations += f"source_contract {arguments} {hypotheses} = grind\n"
    # Both checks are necessary: the standalone theorem proves the source IR
    # contract; the Rattle MIR theorem proves semantic correspondence to it.
    params_rt = ", ".join(name + ": " + rattle_type(p["type"]) for name, p in zip(parameters, function["parameters"]))
    program = '#![targets("x86_64-linux")]\n\n#[total]\npub fn verified(' + params_rt + ") -> " + rattle_type(function["result_type"]) + "\n"
    program += f"    ensures {{ result ≡ specs.{application} }}\n{executable}\n\n#[total]\nfn main() {{}}\n"
    files = {
        "src/main.rt": program, "specs/Lib.antt": specs,
        "specs/Scalar.antt": Path(__file__).with_name("Scalar.antt").read_text(),
        "proofs/Lib.antt": "pub from Rattle.core.specs.Lemmas.Auto use auto as default_tactic\n",
        "BUILD.bazel": RATTLE_BUILD_FILE,
        "MODULE.bazel": rattle_module_file(rattle_root),
        "antt/antt-project.json": json.dumps({"name": "obligations", "mounts": {"std": str(Path(antt_root).resolve() / "lib"), "native": str(Path(antt_root).resolve() / "lib/native"), "cpp_contracts_checked": "../specification"}, "native-extensions": ["nat"]}),
        "antt/src/Lib.antt": obligations,
        "specification/antt-project.json": json.dumps({"name": "cpp_contracts_checked", "mounts": {"std": str(Path(antt_root).resolve() / "lib"), "native": str(Path(antt_root).resolve() / "lib/native")}, "native-extensions": ["nat"]}),
        "specification/src/Lib.antt": "pub mod Scalar\n" + specs.replace("from Scalar use", "from cpp_contracts_checked.Scalar use"),
        "specification/src/Scalar.antt": Path(__file__).with_name("Scalar.antt").read_text(),
    }
    # Rattle specs child modules must also appear in their parent's header.
    files["specs/Lib.antt"] = "pub mod Scalar\n" + files["specs/Lib.antt"].replace("from Scalar use", "from Rattle.checked.specs.Scalar use")
    directory = Path(directory)
    if directory.exists():
        raise ValueError("generated directory must be fresh")
    for name, content in files.items():
        path = directory / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(content)
    return sorted(files)


def generate_counterexample(function, contract, project, arguments, antt_root):
    """A concrete witness is a conjecture until both AnTT kernels check it."""
    if len(arguments) != len(function["parameters"]) or any(type(v) is not int or v < 0 or v >= 2 ** p["type"]["bits"] for v, p in zip(arguments, function["parameters"])):
        raise ValueError("counterexample arguments must inhabit the original unsigned parameter types")
    names = {p["name"]: str(value) for p, value in zip(function["parameters"], arguments)}
    def boolean(kind):
        return " && ".join(contract_expression(node, names, "result") for node in contract["predicates"][kind]) or "true"
    source = "source " + " ".join(map(str, arguments))
    facts = [f"{value} < {2 ** parameter['type']['bits']}" for value, parameter in zip(arguments, function["parameters"])]
    facts += [f"({boolean('requires')}) ≡ true", f"(let result : ℕ = {source} in {boolean('ensures')}) ≡ false"]
    statement = "checked_counterexample : " + " × ".join("(" + fact + ")" for fact in facts) + "\n"
    statement += "checked_counterexample = (" + ", ".join("grind" for _ in facts) + ")\n"
    imports = """from Prim.Native.Nat use ℕ, ◌+◌, ◌*◌, ◌%◌, ◌<◌
from native.Bool use eqb, leb, ltb
from std.Bool use true, false, cond, not, beq, ◌&&◌, ◌||◌
from std.Path use ◌≡◌
from cpp_contracts_checked use source

"""
    directory = Path(project) / "counterexample"
    if directory.exists():
        raise ValueError("counterexample project must be fresh")
    (directory / "src").mkdir(parents=True)
    (directory / "src/Lib.antt").write_text(imports + statement)
    (directory / "antt-project.json").write_text(json.dumps({"name": "counterevidence", "mounts": {
        "std": str(Path(antt_root).resolve() / "lib"), "native": str(Path(antt_root).resolve() / "lib/native"),
        "cpp_contracts_checked": "../specification"}, "native-extensions": ["nat"]}))
    return directory
