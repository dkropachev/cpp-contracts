"""Versioned frontend-to-backend schema for shared C++ and Rust scalar proofs.

This schema defines the explicit boundary between language-specific compiler
frontends (Clang for C++, rustc/Cargo for Rust) and the shared Rattle/AnTT
scalar proof backend. Source provenance, compiler identity, profile settings,
overflow semantics, and abnormal outcomes remain explicit and never collapse
into ambiguous arithmetic or silent axioms.
"""

import hashlib
import json
from pathlib import Path
import re

_SOURCE_SHA256 = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()

SCHEMA_VERSION = 1
SEMANTICS = "cpp-contracts.shared-scalar.v1"
INPUT_KIND = "shared-verification-input"
REPORT_KIND = "shared-verification-report"

LANGUAGES = frozenset({"cpp", "rust"})
OUTCOMES = ("proved", "conditional", "violated", "unproved", "unsupported", "tool-error")
PROFILE_STATUSES = frozenset({"extracted", "unexamined", "unsupported", "tool-error"})
EXTRACTION_STATUSES = frozenset({"extracted", "incomplete", "unsupported"})
ANNOTATION_STATUSES = frozenset({"pending", "ready"})
OVERFLOW_MODES = frozenset({
    "modulo-2^bits",
    "panic-on-overflow",
    "trap",
    "undefined",
    "not-applicable",
})
SUPPORTED_PROOF_OVERFLOW = frozenset({"modulo-2^bits", "not-applicable"})
ABNORMAL_OUTCOMES = frozenset({"panic", "overflow-trap", "exception", "abort", "unwind", "ub"})
ALL_OUTCOMES = frozenset({"normal"}) | ABNORMAL_OUTCOMES

HEX64 = re.compile(r"[0-9a-f]{64}")
TARGET_ID_PATTERNS = {
    "cpp": re.compile(r"clang:[0-9a-f]{64}"),
    "rust": re.compile(r"rustc:[0-9a-f]{64}"),
}

ARITHMETIC_OPERATORS = frozenset({"+", "-", "*", "/", "%"})
COMPARISON_OPERATORS = frozenset({"==", "!=", "<", "<=", ">", ">="})
LOGICAL_OPERATORS = frozenset({"&&", "||"})
SHIFT_OPERATORS = frozenset({"<<", ">>"})
BITWISE_OPERATORS = frozenset({"&", "|", "^"})
BINARY_OPERATORS = SHIFT_OPERATORS | ARITHMETIC_OPERATORS | BITWISE_OPERATORS | COMPARISON_OPERATORS | LOGICAL_OPERATORS
UNARY_OPERATORS = frozenset({"!", "-", "+", "~"})
CONVERT_RULES = frozenset({
    "nonzero",
    "congruent-modulo-destination-width",
    "checked-cast",
    "saturating-cast",
})

BODY_STATEMENTS = frozenset({"scope", "if", "return", "assert"})
BODY_EXPRESSIONS = frozenset({"fits", "literal", "parameter", "convert", "binary", "unary", "conditional"})

LEGACY_COMPATIBLE_RECORDS = {
    "verification-ir": {1, 2, 4, 5, 6},
    "checked-verification": {1},
    "source-contract-assessment": {1},
    "source-inventory": {1},
    "contract-lint": {1},
    "annotation-coverage": {1},
    INPUT_KIND: {SCHEMA_VERSION},
    REPORT_KIND: {SCHEMA_VERSION},
}


class SharedSchemaError(ValueError):
    """Malformed, ambiguous, or unsupported shared interface record."""


def canonical_digest(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def _require_nonempty_str(value, label):
    if type(value) is not str or not value:
        raise SharedSchemaError(f"{label} must be a nonempty string")
    return value


def _require_hex64(value, label):
    if type(value) is not str or HEX64.fullmatch(value) is None:
        raise SharedSchemaError(f"{label} must be a 64-character lowercase SHA-256 hex digest")
    return value


def _require_bool(value, label):
    if type(value) is not bool:
        raise SharedSchemaError(f"{label} must be a boolean")
    return value


def _validate_location(value, label):
    if type(value) is not dict or set(value) != {"file", "line", "column", "offset"}:
        raise SharedSchemaError(f"{label} must have exact keys file, line, column, offset")
    _require_nonempty_str(value["file"], f"{label}.file")
    for field in ("line", "column", "offset"):
        if type(value[field]) is not int or value[field] < 0:
            raise SharedSchemaError(f"{label}.{field} must be a nonnegative integer")


def validate_span(value, label="source"):
    if type(value) is not dict or set(value) != {"begin", "end"}:
        raise SharedSchemaError(f"{label} must be a span with begin and end locations")
    _validate_location(value["begin"], f"{label}.begin")
    _validate_location(value["end"], f"{label}.end")


def validate_machine_type(value, *, allow_math=False, label="type"):
    if type(value) is not dict or type(value.get("kind")) is not str:
        raise SharedSchemaError(f"{label} must be a typed descriptor object")
    kind = value["kind"]
    if kind == "mathematical-integer":
        if not allow_math:
            raise SharedSchemaError(f"{label} cannot use mathematical-integer in source machine IR")
        if set(value) != {"kind"}:
            raise SharedSchemaError(f"{label} mathematical-integer must have only kind")
        return
    if kind == "bool":
        if set(value) != {"kind", "bits", "signed"} or value["bits"] != 1 or value["signed"] is not False:
            raise SharedSchemaError(f"{label} bool must have bits=1 and signed=False")
        return
    if kind == "integer":
        required = {"kind", "bits", "signed"}
        optional = {"source_type"}
        if not required <= set(value) or set(value) - (required | optional):
            raise SharedSchemaError(f"{label} integer has invalid fields")
        if type(value["bits"]) is not int or value["bits"] not in {8, 16, 32, 64, 128}:
            raise SharedSchemaError(f"{label} integer has unsupported bit width")
        _require_bool(value["signed"], f"{label}.signed")
        if "source_type" in value:
            _require_nonempty_str(value["source_type"], f"{label}.source_type")
        return
    if kind in {"void", "unit", "pointer", "reference", "record", "opaque"}:
        if "source_type" in value:
            _require_nonempty_str(value["source_type"], f"{label}.source_type")
        return
    raise SharedSchemaError(f"{label} has unknown type kind {kind!r}")


def _validate_bitwise(node, label):
    ty = node["type"]
    if (ty["kind"] != "integer"
            or any(node[side]["type"] != ty for side in ("left", "right"))):
        raise SharedSchemaError(f"{label} bitwise operands require the same machine type")


def _validate_shift(node, label):
    if (node["type"]["kind"] != "integer"
            or node["left"]["type"] != node["type"]
            or node["right"]["type"]["kind"] != "integer"):
        raise SharedSchemaError(f"{label} shift needs an integer value and integer count")


def _validate_domain(domain, *, operator, result_type, requires, outcomes, label):
    if type(domain) is not dict or set(domain) != {"arithmetic", "type", "overflow"}:
        raise SharedSchemaError(f"{label}.domain must specify arithmetic, type, and overflow explicitly")
    arithmetic = domain["arithmetic"]
    overflow = domain["overflow"]
    if arithmetic not in {"machine", "non-arithmetic"}:
        raise SharedSchemaError(f"{label}.domain.arithmetic must be 'machine' or 'non-arithmetic'")
    if operator in SHIFT_OPERATORS:
        if (arithmetic != "machine" or overflow != "masked-shift" or domain["type"] != result_type
                or requires or outcomes != ["normal"]):
            raise SharedSchemaError(f"{label} invalid shift semantics")
        return
    if operator in {"/", "%"} and overflow == "not-applicable":
        if (arithmetic != "machine" or domain["type"] != result_type or result_type.get("kind") != "integer"
                or requires != ["nonzero-divisor"] or outcomes != ["normal"]):
            raise SharedSchemaError(f"{label} invalid guarded division semantics")
        return
    if overflow not in OVERFLOW_MODES:
        raise SharedSchemaError(f"{label}.domain.overflow has unrecognized mode {overflow!r}")
    validate_machine_type(domain["type"], allow_math=False, label=f"{label}.domain.type")
    if operator in ARITHMETIC_OPERATORS:
        if arithmetic != "machine":
            raise SharedSchemaError(f"{label} arithmetic operator {operator!r} requires explicit machine arithmetic domain")
        if overflow == "not-applicable":
            raise SharedSchemaError(f"{label} arithmetic operator {operator!r} cannot omit overflow semantics")
        if domain["type"].get("kind") != "integer" or result_type.get("kind") != "integer":
            raise SharedSchemaError(f"{label} arithmetic operator {operator!r} requires integer machine types")
        if domain["type"]["bits"] != result_type["bits"] or domain["type"]["signed"] != result_type["signed"]:
            raise SharedSchemaError(f"{label} arithmetic domain type must match result type")
        if overflow == "modulo-2^bits":
            if operator in {"+", "-", "*"} and outcomes != ["normal"]:
                raise SharedSchemaError(f"{label} explicit wrapping {operator!r} must have normal-only outcomes")
        else:
            # Overflow-checked or undefined arithmetic MUST keep overflow visibility explicit.
            has_abnormal = any(item in ABNORMAL_OUTCOMES for item in outcomes)
            if not has_abnormal and not requires:
                raise SharedSchemaError(
                    f"{label} non-wrapping arithmetic ({overflow}) must declare an abnormal outcome or guard"
                )
    elif operator in BITWISE_OPERATORS:
        if (arithmetic != "machine" or overflow != "not-applicable" or domain["type"] != result_type
                or requires or outcomes != ["normal"]):
            raise SharedSchemaError(f"{label} bitwise operator has invalid domain or outcomes")
    elif operator in COMPARISON_OPERATORS | LOGICAL_OPERATORS:
        if arithmetic != "non-arithmetic" or overflow != "not-applicable":
            raise SharedSchemaError(f"{label} non-arithmetic operator {operator!r} must use non-arithmetic/not-applicable")


def _validate_outcomes_and_guards(node, label):
    requires = node.get("requires")
    if type(requires) is not list or any(type(item) is not str or not item for item in requires):
        raise SharedSchemaError(f"{label}.requires must be a list of nonempty guard strings")
    outcomes = node.get("outcomes")
    if (type(outcomes) is not list or not outcomes
            or any(type(item) is not str or item not in ALL_OUTCOMES for item in outcomes)
            or len(set(outcomes)) != len(outcomes)):
        raise SharedSchemaError(f"{label}.outcomes must be a nonempty list of distinct valid outcome kinds")
    return requires, outcomes


def _validate_body_node(node, seen, param_ids, role="statement", label="body"):
    if type(node) is not dict or type(node.get("op")) is not str:
        raise SharedSchemaError(f"{label} must be an IR node with an op discriminator")
    op = node["op"]
    node_id = _require_nonempty_str(node.get("id"), f"{label}.id")
    if node_id in seen:
        raise SharedSchemaError(f"duplicate IR node id {node_id!r}")
    seen.add(node_id)
    validate_span(node.get("source"), f"{label}.source")
    validate_machine_type(node.get("type"), allow_math=False, label=f"{label}.type")

    if role == "statement":
        if op not in BODY_STATEMENTS:
            raise SharedSchemaError(f"{label} has unsupported statement op {op!r}")
        if op == "scope":
            if set(node) != {"id", "op", "source", "type", "statements", "cleanup"}:
                raise SharedSchemaError(f"{label} scope has invalid fields")
            if node["cleanup"] != {
                "order": "reverse-completed-declarations",
                "transition": "end-scalar-lifetime",
            }:
                raise SharedSchemaError(f"{label} scope has unsupported cleanup descriptor")
            statements = node["statements"]
            if type(statements) is not list or not statements:
                raise SharedSchemaError(f"{label} scope requires at least one statement")
            for idx, stmt in enumerate(statements):
                _validate_body_node(stmt, seen, param_ids, role="statement", label=f"{label}.statements[{idx}]")
            return
        if op == "assert":
            if set(node) != {"id", "op", "source", "type", "condition", "failure", "then"} or node["failure"] != "panic":
                raise SharedSchemaError(f"{label} invalid assertion")
            _validate_body_node(node["condition"], seen, param_ids, role="expression", label=f"{label}.condition")
            if node["condition"]["type"]["kind"] != "bool":
                raise SharedSchemaError(f"{label} assertion requires a boolean condition")
            _validate_body_node(node["then"], seen, param_ids, role="statement", label=f"{label}.then")
            return
        if op == "return":
            fields = {"id", "op", "source", "type", "value"}
            if set(node) not in (fields, fields | {"state"}):
                raise SharedSchemaError(f"{label} return has invalid fields")
            state = node.get("state", {})
            if type(state) is not dict or not state.keys() <= param_ids:
                raise SharedSchemaError(f"{label} invalid returned state")
            for pid, value in state.items():
                _validate_body_node(value, seen, param_ids, role="expression", label=f"{label}.state.{pid}")
            if node["value"] is None:
                raise SharedSchemaError(f"{label} return requires a value in the scalar subset")
            _validate_body_node(node["value"], seen, param_ids, role="expression", label=f"{label}.value")
            return
        if op == "if":
            if set(node) != {"id", "op", "source", "type", "condition", "then", "else"}:
                raise SharedSchemaError(f"{label} if has invalid fields")
            if node["else"] is None:
                raise SharedSchemaError(f"{label} if statement requires an explicit else branch")
            _validate_body_node(node["condition"], seen, param_ids, role="expression", label=f"{label}.condition")
            _validate_body_node(node["then"], seen, param_ids, role="statement", label=f"{label}.then")
            _validate_body_node(node["else"], seen, param_ids, role="statement", label=f"{label}.else")
            return

    if role == "expression":
        if op not in BODY_EXPRESSIONS:
            raise SharedSchemaError(f"{label} has unsupported expression op {op!r}")
        if op == "fits":
            if set(node) != {"id", "op", "source", "type", "machine", "operator", "left", "right"}:
                raise SharedSchemaError(f"{label} invalid overflow test")
            validate_machine_type(node["machine"], label=f"{label}.machine")
            ty = node["machine"]
            if (node["operator"] not in {"+", "-", "*"} or node["type"]["kind"] != "bool"
                    or ty["kind"] != "integer"):
                raise SharedSchemaError(f"{label} invalid integer overflow test")
            for side in ("left", "right"):
                _validate_body_node(node[side], seen, param_ids, role="expression", label=f"{label}.{side}")
                if node[side]["type"] != ty:
                    raise SharedSchemaError(f"{label} expected matching integer operands")
            return
        if op == "literal":
            if set(node) != {"id", "op", "source", "type", "value"}:
                raise SharedSchemaError(f"{label} literal has invalid fields")
            t = node["type"]
            val = node["value"]
            if t["kind"] == "bool":
                if type(val) is not bool and val not in {0, 1}:
                    raise SharedSchemaError(f"{label} bool literal must be bool or 0/1")
            elif t["kind"] == "integer":
                if type(val) is not int or type(val) is bool:
                    raise SharedSchemaError(f"{label} integer literal must be an integer")
            else:
                raise SharedSchemaError(f"{label} literal must have integer or bool type")
            return
        if op == "parameter":
            if set(node) != {"id", "op", "source", "type", "parameter", "requires"}:
                raise SharedSchemaError(f"{label} parameter has invalid fields")
            ref = _require_nonempty_str(node["parameter"], f"{label}.parameter")
            if ref not in param_ids:
                raise SharedSchemaError(f"{label} references unknown parameter {ref!r}")
            if type(node["requires"]) is not list or any(type(item) is not str for item in node["requires"]):
                raise SharedSchemaError(f"{label}.requires must be a list of strings")
            return
        if op == "convert":
            if set(node) != {"id", "op", "source", "type", "value", "rule", "requires", "outcomes"}:
                raise SharedSchemaError(f"{label} convert has invalid fields")
            if node["rule"] not in CONVERT_RULES:
                raise SharedSchemaError(f"{label} convert has unknown rule {node['rule']!r}")
            _validate_outcomes_and_guards(node, label)
            _validate_body_node(node["value"], seen, param_ids, role="expression", label=f"{label}.value")
            return
        if op == "binary":
            if set(node) != {"id", "op", "source", "type", "operator", "left", "right", "domain", "requires", "outcomes"}:
                raise SharedSchemaError(f"{label} binary has invalid fields")
            operator = node["operator"]
            if operator not in BINARY_OPERATORS:
                raise SharedSchemaError(f"{label} binary has unsupported operator {operator!r}")
            requires, outcomes = _validate_outcomes_and_guards(node, label)
            _validate_domain(
                node["domain"],
                operator=operator,
                result_type=node["type"],
                requires=requires,
                outcomes=outcomes,
                label=label,
            )
            _validate_body_node(node["left"], seen, param_ids, role="expression", label=f"{label}.left")
            _validate_body_node(node["right"], seen, param_ids, role="expression", label=f"{label}.right")
            if operator in BITWISE_OPERATORS:
                _validate_bitwise(node, label)
            if operator in SHIFT_OPERATORS:
                _validate_shift(node, label)
            if operator in {"/", "%"} and requires == ["nonzero-divisor"]:
                if node["type"]["kind"] != "integer" or any(node[k]["type"] != node["type"] for k in ("left", "right")):
                    raise SharedSchemaError(f"{label} division needs matching integer operands")
            return
        if op == "unary":
            if set(node) != {"id", "op", "source", "type", "operator", "operand", "domain", "requires", "outcomes"}:
                raise SharedSchemaError(f"{label} unary has invalid fields")
            operator = node["operator"]
            if operator not in UNARY_OPERATORS:
                raise SharedSchemaError(f"{label} unary has unsupported operator {operator!r}")
            requires, outcomes = _validate_outcomes_and_guards(node, label)
            if operator == "!":
                if node["domain"] != {
                    "arithmetic": "non-arithmetic",
                    "type": node["type"],
                    "overflow": "not-applicable",
                }:
                    raise SharedSchemaError(f"{label} logical not must have non-arithmetic domain")
            else:
                if type(node["domain"]) is not dict or set(node["domain"]) != {"arithmetic", "type", "overflow"}:
                    raise SharedSchemaError(f"{label} unary arithmetic requires explicit domain")
                if node["domain"]["overflow"] not in OVERFLOW_MODES:
                    raise SharedSchemaError(f"{label} unary has unknown overflow mode")
            _validate_body_node(node["operand"], seen, param_ids, role="expression", label=f"{label}.operand")
            return
        if op == "conditional":
            if set(node) != {"id", "op", "source", "type", "condition", "then", "else"}:
                raise SharedSchemaError(f"{label} conditional has invalid fields")
            _validate_body_node(node["condition"], seen, param_ids, role="expression", label=f"{label}.condition")
            _validate_body_node(node["then"], seen, param_ids, role="expression", label=f"{label}.then")
            _validate_body_node(node["else"], seen, param_ids, role="expression", label=f"{label}.else")
            return
    raise SharedSchemaError(f"{label} unexpected role {role!r}")


def validate_contract_expression(node, param_names, *, phase="ensures", in_old=False, label="contract_expr"):
    """Validate a shared typed contract term with explicit mathematical vs machine domains."""
    if type(node) is not dict or type(node.get("op")) is not str:
        raise SharedSchemaError(f"{label} must be a typed contract expression")
    op = node["op"]
    validate_machine_type(node.get("type"), allow_math=True, label=f"{label}.type")
    if op == "literal":
        t = node["type"]
        val = node.get("value")
        if t["kind"] == "bool":
            if type(val) is not bool:
                raise SharedSchemaError(f"{label} boolean literal must be bool")
        elif t["kind"] in {"integer", "mathematical-integer"}:
            if type(val) is not int or type(val) is bool:
                raise SharedSchemaError(f"{label} integer literal must be int")
        else:
            raise SharedSchemaError(f"{label} literal has unsupported type")
        return
    if op == "symbol":
        name = _require_nonempty_str(node.get("name"), f"{label}.name")
        if name == "result":
            if phase != "ensures" or in_old:
                raise SharedSchemaError(f"{label} result is only valid in ensures outside old()")
        elif name not in param_names:
            raise SharedSchemaError(f"{label} references unknown parameter symbol {name!r}")
        return
    if op == "cast-unsigned":
        validate_contract_expression(node.get("value"), param_names, phase=phase, in_old=in_old, label=f"{label}.value")
        src, dest = node["value"]["type"], node["type"]
        if (src["kind"] != "integer" or dest["kind"] != "integer" or not src["signed"]
                or dest["signed"] or src["bits"] != dest["bits"]):
            raise SharedSchemaError(f"{label} cast_unsigned must preserve a signed integer's width")
        return
    if op == "to-math":
        if node["type"]["kind"] != "mathematical-integer":
            raise SharedSchemaError(f"{label} to-math must have mathematical-integer type")
        validate_contract_expression(node.get("value"), param_names, phase=phase, in_old=in_old, label=f"{label}.value")
        return
    if op == "old":
        if phase != "ensures" or in_old:
            raise SharedSchemaError(f"{label} old() is only valid once inside ensures")
        validate_contract_expression(node.get("value"), param_names, phase=phase, in_old=True, label=f"{label}.value")
        return
    if op == "unary!":
        if node["type"]["kind"] != "bool":
            raise SharedSchemaError(f"{label} unary! must have bool type")
        validate_contract_expression(node.get("value"), param_names, phase=phase, in_old=in_old, label=f"{label}.value")
        return
    if op == "conditional":
        validate_contract_expression(node.get("condition"), param_names, phase=phase, in_old=in_old, label=f"{label}.condition")
        validate_contract_expression(node.get("then"), param_names, phase=phase, in_old=in_old, label=f"{label}.then")
        validate_contract_expression(node.get("otherwise"), param_names, phase=phase, in_old=in_old, label=f"{label}.otherwise")
        return
    if op in SHIFT_OPERATORS:
        if node.get("domain") != "machine" or node.get("overflow") != "masked-shift":
            raise SharedSchemaError(f"{label} invalid shift contract")
        for side in ("left", "right"):
            validate_contract_expression(node.get(side), param_names, phase=phase, in_old=in_old, label=f"{label}.{side}")
        _validate_shift(node, label)
        return
    if op in BITWISE_OPERATORS:
        if node.get("domain") != "machine" or node.get("overflow") != "not-applicable":
            raise SharedSchemaError(f"{label} bitwise contract must specify machine semantics")
        for side in ("left", "right"):
            validate_contract_expression(node.get(side), param_names, phase=phase, in_old=in_old, label=f"{label}.{side}")
        _validate_bitwise(node, label)
        return
    if op in ARITHMETIC_OPERATORS:
        domain = node.get("domain")
        if domain not in {"mathematical", "machine"}:
            raise SharedSchemaError(f"{label} arithmetic {op!r} must explicitly specify domain 'mathematical' or 'machine'")
        if domain == "mathematical":
            if node["type"]["kind"] != "mathematical-integer":
                raise SharedSchemaError(f"{label} mathematical arithmetic must have mathematical-integer type")
        else:
            if node["type"]["kind"] != "integer":
                raise SharedSchemaError(f"{label} machine arithmetic must have integer machine type")
            overflow = node.get("overflow")
            if overflow not in OVERFLOW_MODES - {"not-applicable"}:
                raise SharedSchemaError(f"{label} machine contract arithmetic must declare explicit overflow mode")
        validate_contract_expression(node.get("left"), param_names, phase=phase, in_old=in_old, label=f"{label}.left")
        validate_contract_expression(node.get("right"), param_names, phase=phase, in_old=in_old, label=f"{label}.right")
        return
    if op in COMPARISON_OPERATORS | LOGICAL_OPERATORS | {"==>"}:
        if node["type"]["kind"] != "bool":
            raise SharedSchemaError(f"{label} {op!r} must have bool type")
        validate_contract_expression(node.get("left"), param_names, phase=phase, in_old=in_old, label=f"{label}.left")
        validate_contract_expression(node.get("right"), param_names, phase=phase, in_old=in_old, label=f"{label}.right")
        return
    raise SharedSchemaError(f"{label} unsupported contract expression op {op!r}")


def _validate_contract(contract, param_names, label="contract"):
    required = {
        "status",
        "requires",
        "ensures",
        "outcomes",
        "modifies",
        "models",
        "proof",
        "annotation_source",
        "contract_fingerprint",
    }
    if type(contract) is not dict or not required <= set(contract) or set(contract) - (required | {"raw_clauses", "metadata_version"}):
        raise SharedSchemaError(f"{label} has missing or unknown fields")
    if contract["status"] not in ANNOTATION_STATUSES:
        raise SharedSchemaError(f"{label}.status must be pending or ready")
    _require_hex64(contract["contract_fingerprint"], f"{label}.contract_fingerprint")
    if type(contract["annotation_source"]) is not dict or not contract["annotation_source"].get("file"):
        raise SharedSchemaError(f"{label}.annotation_source must record file provenance")
    if type(contract["models"]) is not dict:
        raise SharedSchemaError(f"{label}.models must be a mapping")
    outcomes = contract["outcomes"]
    if type(outcomes) is not dict or set(outcomes) != {"throws", "panics"}:
        raise SharedSchemaError(f"{label}.outcomes must specify throws and panics explicitly")
    if outcomes["panics"] not in {"forbidden", "allowed", "unspecified"}:
        raise SharedSchemaError(f"{label}.outcomes.panics must be forbidden, allowed, or unspecified")
    if type(outcomes["throws"]) is not list:
        raise SharedSchemaError(f"{label}.outcomes.throws must be a list")
    if type(contract["modifies"]) is not list:
        raise SharedSchemaError(f"{label}.modifies must be a list")
    for kind in ("requires", "ensures"):
        clauses = contract[kind]
        if type(clauses) is not list:
            raise SharedSchemaError(f"{label}.{kind} must be a list")
        for idx, clause in enumerate(clauses):
            validate_contract_expression(clause, param_names, phase=kind, label=f"{label}.{kind}[{idx}]")
            if clause["type"]["kind"] != "bool":
                raise SharedSchemaError(f"{label}.{kind}[{idx}] must have bool type")


def _validate_parameter(param, label="parameter"):
    if type(param) is not dict or set(param) != {"id", "name", "type", "source"}:
        raise SharedSchemaError(f"{label} must have exact keys id, name, type, source")
    _require_nonempty_str(param["id"], f"{label}.id")
    if type(param["name"]) is not str:
        raise SharedSchemaError(f"{label}.name must be a string")
    validate_machine_type(param["type"], allow_math=False, label=f"{label}.type")
    validate_span(param["source"], f"{label}.source")


def _validate_dependency(dep, label="dependency"):
    required = {"target_id", "qualified_name", "kind", "status", "used_as_axiom"}
    if type(dep) is not dict or not required <= set(dep) or set(dep) - (required | {"source", "dependency_fingerprint"}):
        raise SharedSchemaError(f"{label} has invalid fields")
    _require_nonempty_str(dep["target_id"], f"{label}.target_id")
    _require_nonempty_str(dep["qualified_name"], f"{label}.qualified_name")
    if dep["kind"] not in {"internal", "external", "intrinsic", "unresolved"}:
        raise SharedSchemaError(f"{label}.kind must be internal, external, intrinsic, or unresolved")
    if dep["status"] not in {"extracted", "incomplete", "unsupported", "unproved", "proved"}:
        raise SharedSchemaError(f"{label}.status is invalid")
    if dep["used_as_axiom"] is not False:
        raise SharedSchemaError(f"{label} cannot mark an internal/external dependency as an unchecked axiom")


def unit_fingerprint(unit):
    """Deterministic fingerprint for a verification unit excluding unit_fingerprint itself."""
    payload = {k: v for k, v in unit.items() if k != "unit_fingerprint"}
    return canonical_digest(payload)


def _validate_return_state(node, expected, label):
    if node["op"] == "return":
        state = node.get("state", {})
        if {pid: expr["type"] for pid, expr in state.items()} != expected:
            raise SharedSchemaError(f"{label} final state must match all exclusive inputs")
    elif node["op"] == "scope":
        for stmt in node["statements"]:
            _validate_return_state(stmt, expected, label)
    else:
        _validate_return_state(node["then"], expected, label)
        if node["op"] == "if":
            _validate_return_state(node["else"], expected, label)


def _validate_projections(receipt, params, label):
    projections = receipt.get("parameter_projections", [])
    if not isinstance(projections, list):
        raise SharedSchemaError(f"{label} projection receipt must be a list")
    parameters = {p["id"]: p for p in params}
    seen = set()
    for projection in projections:
        if not isinstance(projection, dict) or set(projection) != {
            "argument", "source_type", "shared", "exclusive", "record", "bindings", "variants", "slice_offsets",
        }:
            raise SharedSchemaError(f"{label} invalid parameter projection")
        index = projection["argument"]
        if type(index) is not int or index < 0 or index in seen:
            raise SharedSchemaError(f"{label} invalid original argument index")
        seen.add(index)
        _require_nonempty_str(projection["source_type"], f"{label} projection type")
        _require_bool(projection["shared"], f"{label} projection borrow")
        _require_bool(projection["exclusive"], f"{label} exclusive projection")
        if projection["exclusive"] and (projection["shared"] or not projection["record"]):
            raise SharedSchemaError(f"{label} only a scalar record supports exclusive field bindings")
        _require_bool(projection["record"], f"{label} projection record")
        bindings = projection["bindings"]
        if type(bindings) is not list or not bindings:
            raise SharedSchemaError(f"{label} projection requires scalar bindings")
        for i, binding in enumerate(bindings):
            pid = f"p{index}_{i}"
            param = parameters.get(pid)
            if not isinstance(binding, dict):
                raise SharedSchemaError(f"{label} field binding must be a mapping")
            nonzero = binding.get("nonzero")
            _require_bool(nonzero, f"{label} NonZero field")
            if nonzero and (not projection["shared"] or not projection["record"] or not param
                            or param["type"]["kind"] != "integer" or param["type"]["signed"]):
                raise SharedSchemaError(f"{label} expected shared unsigned NonZero field")
            if not param or binding != {"parameter": pid, "name": param["name"], "index": i,
                                       "type": param["type"], "nonzero": nonzero}:
                raise SharedSchemaError(f"{label} field binding differs from parameter")
        if any((b["parameter"] in receipt.get("mutable_parameters", [])) != projection["exclusive"]
               for b in bindings):
            raise SharedSchemaError(f"{label} exclusive projection must return every field")
        offsets = projection["slice_offsets"]
        if offsets is not None:
            length = bindings[0]
            if (not projection["shared"] or projection["record"] or projection["variants"]
                    or length["type"].get("source_type") != "usize" or not length["name"].endswith(".len")
                    or not isinstance(offsets, list) or len(bindings) != len(offsets) + 1
                    or any(type(i) is not int or i < 0 for i in offsets) or sorted(set(offsets)) != offsets):
                raise SharedSchemaError(f"{label} invalid slice observations")
            for offset, binding in zip(offsets, bindings[1:]):
                if (binding["type"].get("source_type") != "u8"
                        or binding["name"] != f"{length['name'][:-4]}[{offset}]"):
                    raise SharedSchemaError(f"{label} invalid byte binding")
        variants = projection["variants"]
        if not isinstance(variants, list):
            raise SharedSchemaError(f"{label} invalid variant list")
        if not variants:
            continue
        tag = bindings[0]
        ty = tag["type"]
        if (projection["record"] or not tag["name"].endswith(".tag")
                or ty["kind"] != "integer" or len(variants) > 1 << (ty["bits"] - int(ty["signed"]))):
            raise SharedSchemaError(f"{label} invalid enum discriminant")
        next_payload = 1
        for i, variant in enumerate(variants):
            if (not isinstance(variant, dict) or set(variant) != {"tag", "name", "payload_index"}
                    or type(variant["tag"]) is not int or variant["tag"] != i):
                raise SharedSchemaError(f"{label} invalid enum variant tag")
            _require_nonempty_str(variant["name"], f"{label} variant name")
            payload = variant["payload_index"]
            if payload is not None:
                if (projection["shared"] or type(payload) is not int or payload != next_payload or payload >= len(bindings)
                        or bindings[payload]["name"] != tag["name"][:-3] + variant["name"]):
                    raise SharedSchemaError(f"{label} invalid enum payload")
                next_payload += 1
        if next_payload != len(bindings):
            raise SharedSchemaError(f"{label} unmatched enum payload")


ATOMIC_ORDERS = ("Relaxed", "Acquire", "Release", "AcqRel", "SeqCst")


def _validate_cursor(unit, receipt, label):
    split = receipt["cursor_split"]
    params = unit["parameters"]
    if (unit["language"] != "rust" or unit["dependencies"] or unit["result_type"]["kind"] != "bool"
            or len(params) != 2 or params[0]["type"] != params[1]["type"]
            or params[0]["type"].get("source_type") != "usize"
            or params[0]["type"]["bits"] != receipt.get("pointer_width")
            or not params[1]["name"].endswith(".len") or receipt.get("mutable_parameters") != [params[1]["id"]]
            or type(split) is not dict or set(split) != {"comparison", "source", "then", "else"}
            or split["comparison"] not in ("<", "<=")):
        raise SharedSchemaError(f"{label} inconsistent slice cursor")
    validate_span(split["source"], f"{label}.cursor_split.source")
    for key in ("then", "else"):
        path = split[key]
        if (type(path) is not dict or set(path) != {"prefix", "split", "consumed", "source"}
                or any(type(path[k]) is not bool for k in ("prefix", "consumed", "split"))
                or ((path["prefix"] or path["consumed"]) and not path["split"])):
            raise SharedSchemaError(f"{label} invalid prefix or suffix origin")
        validate_span(path["source"], f"{label}.cursor_split.{key}.source")


def _validate_atomic_event(unit, event, label):
    if type(event) is not dict or set(event) != {"operation", "parameter", "ordering", "source", "def_hash"}:
        raise SharedSchemaError(f"{label} invalid atomic receipt")
    _require_nonempty_str(event["def_hash"], f"{label}.atomic_event.def_hash")
    validate_span(event["source"], f"{label}.atomic_event.source")
    load = event["operation"] == "load"
    params = unit["parameters"]
    if (unit["language"] != "rust" or unit["dependencies"]
            or event["operation"] not in ("load", "fetch_or", "fetch_and", "fetch_xor")
            or event["ordering"] not in ATOMIC_ORDERS
            or (load and event["ordering"] in ("Release", "AcqRel"))
            or len(params) != (1 if load else 2) or event["parameter"] != params[0]["id"]
            or unit["source_receipt"]["mutable_parameters"] != ([] if load else [event["parameter"]])
            or unit["result_type"]["kind"] != "integer" or unit["result_type"]["signed"]
            or any(p["type"] != unit["result_type"] for p in params)):
        raise SharedSchemaError(f"{label} inconsistent atomic operation")
    body = unit["body"]
    if not body or body["op"] != "scope" or len(body["statements"]) != 1:
        raise SharedSchemaError(f"{label} atomic operation requires a single return")
    ret = body["statements"][0]

    def reads(expr, index):
        return (expr.get("op") == "parameter" and expr["parameter"] == params[index]["id"]
                and expr["type"] == params[index]["type"])

    if ret["op"] != "return" or not reads(ret["value"], 0):
        raise SharedSchemaError(f"{label} atomic return must be the observed value")
    if not load:
        state = ret.get("state", {}).get(event["parameter"], {})
        op = {"fetch_or": "|", "fetch_and": "&", "fetch_xor": "^"}[event["operation"]]
        if (state.get("op") != "binary" or state["operator"] != op
                or not reads(state["left"], 0) or not reads(state["right"], 1)):
            raise SharedSchemaError(f"{label} atomic update differs from the observed operation")


def _validate_expanded_calls(receipt, deps, label):
    # An extracted call graph alone has no expansion proof. Such a graph
    # can drive affected-unit selection but cannot authorize code emission.
    if "expanded_calls" not in receipt and not any("dependency_fingerprint" in dep for dep in deps):
        return
    calls = receipt.get("expanded_calls", [])
    if type(calls) is not list:
        raise SharedSchemaError(f"{label} invalid Rust call receipts")
    expected = {}
    for dep in deps:
        if dep["status"] == "extracted":
            _require_hex64(dep.get("dependency_fingerprint"), f"{label}.dependency_fingerprint")
            if dep["kind"] != "internal" or dep["target_id"] in expected:
                raise SharedSchemaError(f"{label} invalid expanded dependency")
            expected[dep["target_id"]] = dep["dependency_fingerprint"]
    seen = {}
    for call in calls:
        if type(call) is not dict or set(call) != {
            "target_id", "unit_fingerprint", "contract_fingerprint", "arguments", "source"
        }:
            raise SharedSchemaError(f"{label} invalid expanded call")
        target = call["target_id"]
        _require_nonempty_str(target, f"{label}.expanded_calls.target_id")
        for key in ("unit_fingerprint", "contract_fingerprint", "arguments"):
            _require_hex64(call[key], f"{label}.expanded_calls.{key}")
        validate_span(call["source"], f"{label}.expanded_calls.source")
        if (expected.get(target) != call["unit_fingerprint"]
                or seen.setdefault(target, call["contract_fingerprint"]) != call["contract_fingerprint"]):
            raise SharedSchemaError(f"{label} inconsistent expanded call")
    if seen.keys() != expected.keys() or (calls and len(expected) != len(deps)):
        raise SharedSchemaError(f"{label} incomplete expanded call receipts")


def validate_unit(unit, *, expected_language=None, expected_profile=None, label="unit"):
    required = {
        "target_id",
        "qualified_name",
        "language",
        "profile_id",
        "source",
        "extraction_status",
        "closure_status",
        "unsupported_reason",
        "parameters",
        "result_type",
        "body",
        "dependencies",
        "assumptions",
        "contract",
        "freshness",
        "source_receipt",
        "unit_fingerprint",
    }
    if type(unit) is not dict or set(unit) != required:
        raise SharedSchemaError(f"{label} must contain the exact version-1 shared unit fields")
    language = unit["language"]
    if language not in LANGUAGES:
        raise SharedSchemaError(f"{label}.language must be one of {sorted(LANGUAGES)}")
    if expected_language is not None and language != expected_language:
        raise SharedSchemaError(f"{label}.language {language!r} differs from bundle language {expected_language!r}")
    target_id = _require_nonempty_str(unit["target_id"], f"{label}.target_id")
    if TARGET_ID_PATTERNS[language].fullmatch(target_id) is None:
        raise SharedSchemaError(f"{label}.target_id {target_id!r} does not match canonical {language} identity")
    _require_nonempty_str(unit["qualified_name"], f"{label}.qualified_name")
    profile_id = _require_nonempty_str(unit["profile_id"], f"{label}.profile_id")
    if expected_profile is not None and profile_id != expected_profile:
        raise SharedSchemaError(f"{label}.profile_id {profile_id!r} differs from profile {expected_profile!r}")
    validate_span(unit["source"], f"{label}.source")
    if unit["extraction_status"] not in EXTRACTION_STATUSES:
        raise SharedSchemaError(f"{label}.extraction_status is invalid")
    if unit["closure_status"] not in EXTRACTION_STATUSES:
        raise SharedSchemaError(f"{label}.closure_status is invalid")
    if unit["closure_status"] == "extracted" and unit["extraction_status"] != "extracted":
        raise SharedSchemaError(f"{label} extracted closure requires extracted body")
    if unit["extraction_status"] != "extracted":
        if unit["body"] is not None:
            raise SharedSchemaError(f"{label} partial unsupported body must not escape extraction")
        _require_nonempty_str(unit["unsupported_reason"], f"{label}.unsupported_reason")
    elif unit["unsupported_reason"] is not None:
        _require_nonempty_str(unit["unsupported_reason"], f"{label}.unsupported_reason")

    params = unit["parameters"]
    if type(params) is not list:
        raise SharedSchemaError(f"{label}.parameters must be a list")
    param_ids = set()
    param_names = set()
    for idx, param in enumerate(params):
        _validate_parameter(param, f"{label}.parameters[{idx}]")
        if param["id"] in param_ids:
            raise SharedSchemaError(f"{label} duplicate parameter id {param['id']!r}")
        param_ids.add(param["id"])
        if param["name"]:
            if param["name"] in param_names:
                raise SharedSchemaError(f"{label} duplicate parameter name {param['name']!r}")
            param_names.add(param["name"])
    validate_machine_type(unit["result_type"], allow_math=False, label=f"{label}.result_type")

    if unit["extraction_status"] == "extracted":
        if unit["body"] is None:
            raise SharedSchemaError(f"{label} extracted unit requires a body")
        _validate_body_node(unit["body"], set(), param_ids, role="statement", label=f"{label}.body")

    deps = unit["dependencies"]
    if type(deps) is not list:
        raise SharedSchemaError(f"{label}.dependencies must be a list")
    for idx, dep in enumerate(deps):
        _validate_dependency(dep, f"{label}.dependencies[{idx}]")

    assumptions = unit["assumptions"]
    if type(assumptions) is not list or any(type(item) is not str or not item for item in assumptions):
        raise SharedSchemaError(f"{label}.assumptions must be a list of nonempty strings")

    _validate_contract(unit["contract"], param_names, f"{label}.contract")

    freshness = unit["freshness"]
    fresh_keys = {
        "source_fingerprint",
        "dependency_fingerprint",
        "ir_fingerprint",
        "contract_fingerprint",
        "profile_input_fingerprint",
        "compiler_fingerprint",
        "frontend_fingerprint",
    }
    if type(freshness) is not dict or set(freshness) != fresh_keys:
        raise SharedSchemaError(f"{label}.freshness must carry all seven freshness digests")
    for key in fresh_keys:
        _require_hex64(freshness[key], f"{label}.freshness.{key}")
    if freshness["contract_fingerprint"] != unit["contract"]["contract_fingerprint"]:
        raise SharedSchemaError(f"{label}.freshness.contract_fingerprint differs from contract")

    receipt = unit["source_receipt"]
    if type(receipt) is not dict or receipt.get("language") != language:
        raise SharedSchemaError(f"{label}.source_receipt must be a dict matching language {language!r}")
    if language == "cpp":
        if not receipt.get("canonical_signature") or not receipt.get("sidecar_file"):
            raise SharedSchemaError(f"{label}.source_receipt for cpp requires canonical_signature and sidecar_file")
    elif language == "rust":
        _validate_projections(receipt, params, label)
        _validate_expanded_calls(receipt, deps, label)
        for key in ("crate_name", "def_path", "mir_stage", "target_triple", "profile_name", "macro_version"):
            _require_nonempty_str(receipt.get(key), f"{label}.source_receipt.{key}")

    mutable = receipt.get("mutable_parameters", [])
    if (type(mutable) is not list or any(type(pid) is not str or pid not in param_ids for pid in mutable)
            or len(set(mutable)) != len(mutable) or (mutable and language != "rust")):
        raise SharedSchemaError(f"{label} invalid exclusive input receipt")
    if receipt.get("cursor_split") is not None:
        _validate_cursor(unit, receipt, label)
    if receipt.get("atomic_event") is not None:
        _validate_atomic_event(unit, receipt["atomic_event"], label)
    if unit["extraction_status"] == "extracted":
        _validate_return_state(unit["body"], {p["id"]: p["type"] for p in params if p["id"] in mutable}, label)
    expected_fp = unit_fingerprint(unit)
    if unit["unit_fingerprint"] != expected_fp:
        raise SharedSchemaError(f"{label}.unit_fingerprint does not match canonical unit digest")
    return unit


def validate_shared_input(bundle):
    """Validate a complete frontend-produced shared-verification-input bundle."""
    required = {
        "schema_version",
        "kind",
        "semantics",
        "language",
        "frontend",
        "source_root",
        "source_revision",
        "source_dirty",
        "toolchain",
        "trusted_components",
        "profiles",
    }
    if type(bundle) is not dict:
        raise SharedSchemaError("shared verification input must be a JSON object")
    if type(bundle.get("schema_version")) is not int or bundle.get("schema_version") != SCHEMA_VERSION:
        raise SharedSchemaError(
            f"unsupported shared-verification-input schema_version {bundle.get('schema_version')!r}; expected {SCHEMA_VERSION}"
        )
    if bundle.get("kind") != INPUT_KIND or bundle.get("semantics") != SEMANTICS:
        raise SharedSchemaError("shared verification input has wrong kind or semantics identifier")
    if not required <= set(bundle) or set(bundle) - (required | {"selection", "metadata"}):
        raise SharedSchemaError("shared verification input has missing or unknown top-level fields")
    language = bundle["language"]
    if language not in LANGUAGES:
        raise SharedSchemaError(f"unsupported language {language!r}")
    frontend = bundle["frontend"]
    if type(frontend) is not dict:
        raise SharedSchemaError("frontend descriptor must be a dict")
    for key in ("name", "version", "stage"):
        _require_nonempty_str(frontend.get(key), f"frontend.{key}")
    _require_hex64(frontend.get("implementation_fingerprint"), "frontend.implementation_fingerprint")
    if type(frontend.get("compiler_identity")) is not dict or not frontend["compiler_identity"]:
        raise SharedSchemaError("frontend.compiler_identity must be a nonempty object")
    _require_nonempty_str(bundle["source_root"], "source_root")
    if bundle["source_revision"] is not None:
        _require_nonempty_str(bundle["source_revision"], "source_revision")
    if bundle["source_dirty"] is not None:
        _require_bool(bundle["source_dirty"], "source_dirty")
    if type(bundle["toolchain"]) is not dict or not bundle["toolchain"]:
        raise SharedSchemaError("toolchain evidence must be a nonempty object")
    trusted = bundle["trusted_components"]
    if type(trusted) is not list or not trusted or any(type(item) is not str or not item for item in trusted):
        raise SharedSchemaError("trusted_components must be a nonempty list of strings")

    profiles = bundle["profiles"]
    if type(profiles) is not list or not profiles:
        raise SharedSchemaError("profiles must be a nonempty list")
    seen_profiles = set()
    for idx, profile in enumerate(profiles):
        if type(profile) is not dict:
            raise SharedSchemaError(f"profiles[{idx}] must be an object")
        p_required = {"id", "status", "reason", "input_fingerprint", "configuration", "units"}
        if set(profile) != p_required:
            raise SharedSchemaError(f"profiles[{idx}] must have exact keys {sorted(p_required)}")
        pid = _require_nonempty_str(profile["id"], f"profiles[{idx}].id")
        if pid in seen_profiles:
            raise SharedSchemaError(f"duplicate profile id {pid!r}")
        seen_profiles.add(pid)
        if profile["status"] not in PROFILE_STATUSES:
            raise SharedSchemaError(f"profiles[{idx}].status is invalid")
        if profile["reason"] is not None:
            _require_nonempty_str(profile["reason"], f"profiles[{idx}].reason")
        if profile["status"] == "extracted":
            _require_hex64(profile["input_fingerprint"], f"profiles[{idx}].input_fingerprint")
        elif profile["input_fingerprint"] is not None:
            _require_hex64(profile["input_fingerprint"], f"profiles[{idx}].input_fingerprint")
        if type(profile["configuration"]) is not dict:
            raise SharedSchemaError(f"profiles[{idx}].configuration must be an object")
        units = profile["units"]
        if type(units) is not list:
            raise SharedSchemaError(f"profiles[{idx}].units must be a list")
        seen_units = set()
        for uidx, unit in enumerate(units):
            validate_unit(
                unit,
                expected_language=language,
                expected_profile=pid,
                label=f"profiles[{idx}].units[{uidx}]",
            )
            if unit["target_id"] in seen_units:
                raise SharedSchemaError(f"duplicate target_id {unit['target_id']!r} in profile {pid!r}")
            seen_units.add(unit["target_id"])
    return bundle


def validate_shared_report(report):
    """Validate a composed shared verification report."""
    required = {
        "schema_version",
        "kind",
        "semantics",
        "language",
        "status",
        "proof_scope",
        "guarantee_level",
        "source_to_model",
        "trusted_components",
        "external_assumptions",
        "progress",
        "inputs_fingerprint",
        "backend",
        "profiles",
    }
    if type(report) is not dict:
        raise SharedSchemaError("shared report must be a dict")
    if report.get("schema_version") != SCHEMA_VERSION or report.get("kind") != REPORT_KIND:
        raise SharedSchemaError("unsupported shared report kind or schema version")
    if report.get("semantics") != SEMANTICS or report.get("language") not in LANGUAGES:
        raise SharedSchemaError("shared report has invalid semantics or language")
    if not required <= set(report):
        raise SharedSchemaError("shared report is missing required fields: " + ", ".join(sorted(required - set(report))))
    if report["status"] not in {"proved", "conditional", "incomplete", "unproved", "tool-error"}:
        raise SharedSchemaError("shared report has invalid top-level status")
    if report["proof_scope"] not in {"full", "source-contracts"}:
        raise SharedSchemaError("shared report has invalid proof_scope")
    if report["guarantee_level"] != "source-level-only":
        raise SharedSchemaError("shared scalar reports must state guarantee_level='source-level-only'")
    s2m = report["source_to_model"]
    if type(s2m) is not dict or not {"language", "frontend", "status", "trusted_extraction_assumptions"} <= set(s2m):
        raise SharedSchemaError("shared report must record source_to_model boundary independently")
    if s2m["language"] != report["language"]:
        raise SharedSchemaError("source_to_model language differs from report language")
    _require_hex64(report["inputs_fingerprint"], "inputs_fingerprint")
    profiles = report["profiles"]
    if type(profiles) is not list or not profiles:
        raise SharedSchemaError("shared report requires profiles")
    for profile in profiles:
        if type(profile) is not dict or profile.get("status") not in {"checked", "unexamined", "unsupported", "tool-error"}:
            raise SharedSchemaError("shared report profile has invalid status")
        for fn in profile.get("functions", []):
            if fn.get("outcome") not in OUTCOMES or fn.get("annotation_status") not in ANNOTATION_STATUSES:
                raise SharedSchemaError("shared report function has invalid outcome or annotation_status")
            if type(fn.get("evidence_stages")) is not dict or set(fn["evidence_stages"]) != {
                "source_to_model",
                "source_contract",
                "ir_to_rattle_mir",
            }:
                raise SharedSchemaError("shared report function must separate source_to_model, source_contract, and ir_to_rattle_mir evidence")
    return report


def check_record_compatibility(record):
    """Check versioned compatibility of shared and existing C++ records."""
    if type(record) is not dict:
        raise SharedSchemaError("record must be a JSON object")
    kind = record.get("kind")
    version = record.get("schema_version")
    if type(kind) is not str or not kind:
        raise SharedSchemaError("record is missing a string kind discriminator")
    if type(version) is not int:
        raise SharedSchemaError(f"record {kind!r} is missing an integer schema_version")
    supported = LEGACY_COMPATIBLE_RECORDS.get(kind)
    if supported is None:
        raise SharedSchemaError(f"unsupported record kind {kind!r}")
    if version not in supported:
        raise SharedSchemaError(
            f"unsupported schema_version {version} for {kind!r}; supported versions: {sorted(supported)}"
        )
    if kind == INPUT_KIND:
        validate_shared_input(record)
    elif kind == REPORT_KIND:
        validate_shared_report(record)
    return {"kind": kind, "schema_version": version, "compatible": True}
