"""Generate a universal AST-model/IR relation from independent actual inputs."""

import json
from pathlib import Path

from cpp_contracts.verification.generate import Serialize, Unsupported as IRUnsupported


class Unsupported(ValueError):
    """No semantic rule for this actual source construct or dependency."""


def unsigned(type_):
    return not type_["volatile"] and type_["clang_kind"] in {9, 10, 11} and type_["bytes"] in {4, 8}


def scalar(type_):
    return unsigned(type_) or (not type_["volatile"] and type_["clang_kind"] == 3)


def position(location):
    return location["file"], location["offset"]


class AstModel:
    """Reify captured AST; does not inspect verification IR or its encoding."""

    def __init__(self, observation):
        tree = observation["tree"]
        if observation["is_lambda"] or tree["kind"] != "FunctionDecl":
            raise Unsupported("only ordinary free function definitions have AST rules")
        self.result = observation["result_type"]
        self.parameters = [node for node in tree["children"] if node["kind"] == "ParmDecl"]
        if not unsigned(self.result) or any(not unsigned(node["type"]) or node["children"] for node in self.parameters):
            raise Unsupported("AST boundary requires unqualified unsigned32/64 by-value parameters/results without attributes/defaults")
        self.arguments = {position(node["declaration"]): i for i, node in enumerate(self.parameters)}
        if len(self.arguments) != len(self.parameters):
            raise Unsupported("parameter expansion locations do not uniquely identify arguments")
        bodies = [node for node in tree["children"] if node["kind"] == "CompoundStmt"]
        if len(bodies) != 1 or len(tree["children"]) != len(self.parameters) + 1:
            raise Unsupported("function attributes/templates/other declarations lack AST rules")
        self.body = bodies[0]

    @staticmethod
    def convert(term, source, destination):
        if source.get("volatile") or destination.get("volatile"):
            raise Unsupported("volatile AST conversion needs a checked semantic rule")
        if source == destination:
            return term
        if destination["clang_kind"] == 3 and scalar(source):
            return f"(boolean_cast {term})"
        if unsigned(destination) and (scalar(source) or source["clang_kind"] == 17):
            # Signed values are accepted only for literal subtrees below; all
            # signed arithmetic and signed parameter boundaries are refused.
            return f"(unsigned_cast {2 ** (8 * destination['bytes'])} {term})"
        raise Unsupported("AST conversion needs a checked semantic rule")

    def expression(self, node):
        kind, children, type_ = node["kind"], node["children"], node["type"]
        if kind in {"IntegerLiteral", "CXXBoolLiteralExpr"}:
            if children or not isinstance(node.get("literal"), int) or int(node["literal"]) < 0 or type_["volatile"]:
                raise Unsupported("nonnegative integral literal required")
            if not scalar(type_) and type_["clang_kind"] != 17:
                raise Unsupported("literal target type lacks AST rules")
            return f"(constant {int(node['literal'])})"
        if kind == "DeclRefExpr":
            if children or not scalar(type_) or node["declaration_kind"] != "ParmDecl":
                raise Unsupported("only pure initialized scalar parameter reads have AST rules")
            key = position(node["declaration"])
            if key not in self.arguments:
                raise Unsupported("reference is not to a parameter of this definition")
            return f"(argument {self.arguments[key]})"
        if kind in {"ParenExpr", "UnexposedExpr", "CXXStaticCastExpr", "CStyleCastExpr"}:
            if len(children) != 1:
                raise Unsupported("AST expression wrapper must have one operand")
            return self.convert(self.expression(children[0]), children[0]["type"], type_)
        if not scalar(type_):
            raise Unsupported("nonliteral expression needs unsigned or bool type")
        if kind == "BinaryOperator" and len(children) == 2:
            left, right = (self.expression(child) for child in children)
            operator = node["operator"]
            if operator in {"+", "-", "*"} and unsigned(type_):
                if any(child["type"] != type_ for child in children):
                    raise Unsupported("usual arithmetic conversions are not explicit in AST")
                name = {"+": "sum", "-": "difference", "*": "product"}[operator]
                return f"({name} {2 ** (8 * type_['bytes'])} {left} {right})"
            if operator in {"==", "!=", "<", "<=", ">", ">="}:
                if children[0]["type"] != children[1]["type"] or not scalar(children[0]["type"]):
                    raise Unsupported("comparison operands need one explicit scalar domain")
                if operator in {">", ">="}:
                    left, right = right, left
                name = {"==": "equals", "!=": "equals", "<": "before", ">": "before", "<=": "at_most", ">=": "at_most"}[operator]
                term = f"({name} {left} {right})"
                return f"(logical_not {term})" if operator == "!=" else term
            if operator in {"&&", "||"}:
                return f"({'logical_and' if operator == '&&' else 'logical_or'} {left} {right})"
        if kind == "UnaryOperator" and node["operator"] == "!" and len(children) == 1:
            return f"(logical_not {self.expression(children[0])})"
        if kind == "ConditionalOperator" and len(children) == 3:
            condition = self.expression(children[0])
            consequent = self.convert(self.expression(children[1]), children[1]["type"], type_)
            alternative = self.convert(self.expression(children[2]), children[2]["type"], type_)
            return f"(choice {condition} {consequent} {alternative})"
        raise Unsupported("no pure total AST expression rule for " + kind)

    def statement(self, node):
        kind, children = node["kind"], node["children"]
        if kind == "CompoundStmt" and len(children) == 1:
            return f"(compound {self.statement(children[0])})"
        if kind == "ReturnStmt" and len(children) == 1:
            expression = self.convert(self.expression(children[0]), children[0]["type"], self.result)
            return f"(return_value {expression})"
        if kind == "IfStmt" and len(children) == 3:
            return f"(if_else {self.expression(children[0])} {self.statement(children[1])} {self.statement(children[2])})"
        raise Unsupported("no total terminal AST control rule for " + kind)


def generate(observation, function, contract, directory, antt_root):
    """Write fresh independent trees and their relation; never issues a verdict.

    Callers must match this observation to a fresh inventory/profile and check
    EVERY observing context before composing a source claim. An arbitrary
    supplied tree or a standalone checked relation is not source assurance.
    """
    if observation["target_id"] != function["id"] or contract["target_id"] != function["id"]:
        raise ValueError("canonical target mismatch")
    if function["closure_status"] != "extracted" or function["dependencies"] or function["assumptions"]:
        raise Unsupported("incomplete/unsupported bodies, calls and assumptions need checked semantic extensions")
    model = AstModel(observation)
    if len(model.parameters) != len(function["parameters"]):
        raise ValueError("AST/IR parameter count mismatch")
    for actual, ir in zip(model.parameters, function["parameters"]):
        if ir["type"].get("signed") is not False or ir["type"].get("bits") != actual["type"]["bytes"] * 8:
            raise ValueError("AST/IR parameter machine type mismatch")
    if function["result_type"].get("signed") is not False or function["result_type"].get("bits") != model.result["bytes"] * 8:
        raise ValueError("AST/IR result machine type mismatch")
    ast_term = model.statement(model.body)
    try:
        ir_term = Serialize(function).code(function["body"])
    except IRUnsupported as error:
        raise Unsupported(str(error)) from error
    names = ["p" + str(i) for i in range(len(model.parameters))]
    env = "0"
    for i, name in reversed(list(enumerate(names))):
        env = f"cond (eqb index {i}) {name} ({env})"
    imports = """pub mod AstScalar
pub mod Scalar
from Prim.Native.Nat use ℕ, ◌<◌
from native.Bool use eqb
from std.Bool use cond
from std.Path use ◌≡◌, refl
from preservation.AstScalar use Statement, compound, return_value, if_else, constant, argument, unsigned_cast, boolean_cast, sum, difference, product, equals, before, at_most, logical_not, logical_and, logical_or, choice, execute
from preservation.Scalar use Code, scope, returns, branch, literal, parameter, convert, nonzero, add, subtract, multiply, equal, less, less_equal, negate, both, either, select, run

"""
    text = imports + f"abbrev pub source_ast : Statement\nsource_ast = {ast_term}\n\nabbrev pub verification_ir : Code\nverification_ir = {ir_term}\n\n"
    binders = " ".join(f"({name} : ℕ) →" for name in names)
    ranges = " ".join(f"{name} < {2 ** (8 * node['type']['bytes'])} →" for name, node in zip(names, model.parameters))
    text += f"ast_to_ir : {binders} {ranges} execute source_ast (λ index. {env}) ≡ run verification_ir (λ index. {env})\n"
    text += f"ast_to_ir {' '.join(names)} {' '.join('h' + str(i) for i in range(len(names)))} = refl\n"
    directory = Path(directory)
    directory.mkdir(parents=True, exist_ok=False)
    (directory / "src").mkdir()
    (directory / "src/Lib.antt").write_text(text)
    (directory / "src/AstScalar.antt").write_bytes(Path(__file__).with_name("AstScalar.antt").read_bytes())
    (directory / "src/Scalar.antt").write_bytes(Path(__file__).parents[1].joinpath("verification/Scalar.antt").read_bytes())
    (directory / "antt-project.json").write_text(json.dumps({"name": "preservation", "mounts": {
        "std": str(Path(antt_root).resolve() / "lib"), "native": str(Path(antt_root).resolve() / "lib/native")}, "native-extensions": ["nat"]}, indent=2))
    (directory / "inputs.json").write_text(json.dumps({"ast_observation": observation, "function_ir": function,
        "source_contract": contract, "relation": "ast-scalar-v1-to-verification-scalar-v1",
        "trusted_bridges": ["Clang parsing/type checking and AST capture", "AST-model adequacy for restricted C++", "IR reification and declared semantics", "AnTT elaborator/kernels/native Nat"],
        "missing_required_relations": ["IR interpreter to actual Rattle MIR", "heap/lifetime/exception preservation", "compiler backend and executable composition"]}, indent=2))
    return directory
