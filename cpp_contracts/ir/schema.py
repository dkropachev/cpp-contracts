"""Versioned, JSON-compatible verification IR and its structural validator.

This schema is an extraction format, not a proof certificate. See docs/ir/v1.md
for transition rules and the source correspondence obligations.
"""

SCHEMA_VERSION = 1
SEMANTICS = "cpp-contracts.scalar-cpp23.v1"

# Every field here is required. Optional constructs have an explicit null value.
NODE_FIELDS = {
    "scope": {"statements", "cleanup"},
    "declare": {"variable", "initializer"},
    "evaluate": {"expression"},
    "if": {"condition", "then", "else"},
    "while": {"condition", "body"},
    "return": {"value"},
    "break": set(), "continue": set(), "nop": set(),
    "try": {"body", "handlers"},
    "catch": {"variable", "exception_type", "body"},
    "throw": {"value", "exception_type", "outcomes", "lifetime"},
    "literal": {"value"},
    "load": {"place", "requires"},
    "variable": {"variable"},
    "deref": {"pointer", "requires"},
    "address": {"place"},
    "discard": {"place", "expression"},
    "convert": {"value", "rule"},
    "binary": {"operator", "left", "right", "domain", "requires", "evaluation"},
    "unary": {"operator", "operand", "domain", "requires"},
    "assign": {"place", "value", "operator", "domain", "requires", "evaluation"},
    "conditional": {"condition", "then", "else"},
    "call": {"target", "arguments", "outcomes", "evaluation"},
    "allocate": {"initializer", "allocated_type", "outcomes", "allocation_kind"},
    "deallocate": {"pointer", "requires", "allocation_kind"},
}


class IRError(ValueError):
    """Malformed IR or unsupported extraction request."""


def walk_nodes(value):
    if isinstance(value, dict):
        if "op" in value:
            yield value
        for child in value.values():
            yield from walk_nodes(child)
    elif isinstance(value, list):
        for child in value:
            yield from walk_nodes(child)


STATEMENTS = {"scope", "declare", "evaluate", "if", "while", "return", "break", "continue", "try", "nop"}
PLACES = {"variable", "deref"}
EXPRESSIONS = set(NODE_FIELDS) - STATEMENTS - PLACES - {"catch"}
CHILD_FIELDS = {
    "scope": {"statements": "statements"}, "declare": {"initializer": "expression?"},
    "evaluate": {"expression": "expression"},
    "if": {"condition": "expression", "then": "statement", "else": "statement?"},
    "while": {"condition": "expression", "body": "statement"}, "return": {"value": "expression?"},
    "try": {"body": "statement", "handlers": "handlers"}, "catch": {"body": "statement"},
    "throw": {"value": "expression"}, "load": {"place": "place"}, "deref": {"pointer": "expression"},
    "address": {"place": "place"}, "convert": {"value": "expression"},
    "discard": {"place": "place?", "expression": "expression?"},
    "binary": {"left": "expression", "right": "expression"}, "unary": {"operand": "expression"},
    "assign": {"place": "place", "value": "expression"},
    "conditional": {"condition": "expression", "then": "expression", "else": "expression"},
    "call": {"arguments": "expressions"}, "allocate": {"initializer": "expression?"},
    "deallocate": {"pointer": "expression"},
}


def _type(value):
    if not isinstance(value, dict) or not isinstance(value.get("kind"), str) or value["kind"] not in {"integer", "bool", "pointer", "void", "null"}:
        raise IRError("invalid IR type")
    kind = value["kind"]
    fields = {"kind"} | ({"bits", "signed", "cpp"} if kind == "integer" else {"bits", "signed"} if kind == "bool"
                        else {"bits", "pointee"} if kind == "pointer" else set())
    if set(value) != fields:
        raise IRError("invalid fields for IR type")
    if kind in {"integer", "pointer"} and (type(value["bits"]) is not int or value["bits"] not in {8, 16, 32, 64}):
        raise IRError("invalid machine width")
    if kind == "integer" and (type(value["signed"]) is not bool or not isinstance(value["cpp"], str) or not value["cpp"]):
        raise IRError("invalid integer domain")
    if kind == "bool" and (type(value["bits"]) is not int or value["bits"] != 1 or value["signed"] is not False):
        raise IRError("invalid bool domain")
    if kind == "pointer":
        _type(value["pointee"])


validate_type = _type


def _source(value):
    if not isinstance(value, dict) or set(value) != {"begin", "end"}:
        raise IRError("invalid node source extent")
    for location in value.values():
        if not isinstance(location, dict) or set(location) != {"file", "line", "column", "offset"}:
            raise IRError("invalid source location")
        if not isinstance(location["file"], str) or not location["file"]:
            raise IRError("node missing source location")
        if any(type(location[field]) is not int or location[field] < 0 for field in ("line", "column", "offset")):
            raise IRError("invalid source position")


def _variable(value, type_validator=_type):
    if not isinstance(value, dict) or set(value) != {"id", "name", "type", "source"}:
        raise IRError("invalid variable descriptor")
    if not isinstance(value["id"], str) or not value["id"] or not isinstance(value["name"], str):
        raise IRError("invalid variable identity")
    type_validator(value["type"])
    _source(value["source"])


def validate_node_descriptors(value, *, type_validator=_type):
    """Check non-node fields before consumers index or dispatch on them."""
    op = value["op"]
    for field in ("allocated_type", "exception_type"):
        if field in value and not (op == "catch" and value[field] is None):
            type_validator(value[field])
    if op == "call" and (not isinstance(value["target"], str) or not value["target"]):
        raise IRError("invalid call target")
    if op == "discard" and ((value["place"] is None) == (value["expression"] is None)
                            or value["type"] != {"kind": "void"}):
        raise IRError("discard requires exactly one place or expression and a void result")
    if "domain" in value:
        domain = value["domain"]
        if not isinstance(domain, dict) or set(domain) != {"arithmetic", "type", "overflow"}:
            raise IRError("invalid arithmetic domain descriptor")
        type_validator(domain["type"])
        if domain["arithmetic"] not in ("machine", "non-arithmetic") or domain["overflow"] not in ("undefined", "modulo-2^bits", "not-applicable"):
            raise IRError("invalid arithmetic domain")
    if "outcomes" in value and (not isinstance(value["outcomes"], list) or not value["outcomes"]
                               or any(not isinstance(item, str) or not item for item in value["outcomes"])):
        raise IRError("invalid outcome descriptor")
    evaluations = {"binary": {"short-circuit", "left-before-right", "pure-operands"},
                   "assign": {"right-before-left"}, "call": {"pure-arguments"}}
    if op in evaluations and (not isinstance(value["evaluation"], str) or value["evaluation"] not in evaluations[op]):
        raise IRError("invalid evaluation order")
    if op in {"allocate", "deallocate"} and value["allocation_kind"] != "scalar-new":
        raise IRError("invalid scalar allocation kind")
    if op == "scope" and value["cleanup"] != {
            "order": "reverse-completed-declarations", "on": ["fallthrough", "return", "break", "continue", "exception"],
            "transition": "end-scalar-lifetime", "nontrivial_destructors": "unsupported"}:
        raise IRError("invalid scalar cleanup descriptor")
    if op == "throw" and value["lifetime"] != {
            "begin": "after-payload-evaluation", "end": "after-last-handler", "representation": "scalar-payload"}:
        raise IRError("invalid exception lifetime descriptor")


def _node(value, seen, node_fields, role="statement", type_validator=_type, node_descriptor_validator=validate_node_descriptors):
    if role.endswith("?"):
        if value is None:
            return
        role = role[:-1]
    if role in {"statements", "expressions", "handlers"}:
        if not isinstance(value, list):
            raise IRError("expected IR node list")
        child_role = {"statements": "statement", "expressions": "expression", "handlers": "handler"}[role]
        for child in value:
            _node(child, seen, node_fields, child_role, type_validator, node_descriptor_validator)
        return
    if role == "statement" and isinstance(value, list):
        for child in value:
            _node(child, seen, node_fields, role, type_validator, node_descriptor_validator)
        return
    if not isinstance(value, dict) or not isinstance(value.get("op"), str):
        raise IRError("IR node missing operation discriminator")
    op = value["op"]
    expected = node_fields.get(op)
    if expected is None or set(value) != expected | {"id", "op", "source", "type"}:
        raise IRError("invalid fields for IR node " + op)
    allowed = {"statement": STATEMENTS, "expression": EXPRESSIONS, "place": PLACES, "handler": {"catch"}}
    if op in NODE_FIELDS and op not in allowed.get(role, set(NODE_FIELDS)):
        raise IRError("invalid operation for IR " + role)
    if not isinstance(value["id"], str) or not value["id"] or value["id"] in seen:
        raise IRError("invalid or duplicate node identity")
    seen.add(value["id"])
    type_validator(value["type"])
    _source(value["source"])
    if "requires" in value and (not isinstance(value["requires"], list) or any(not isinstance(item, str) for item in value["requires"])):
        raise IRError("invalid defined-behavior guards")
    if op == "declare" or (op == "catch" and value["variable"] is not None):
        _variable(value["variable"], type_validator)
    if op == "variable" and not isinstance(value["variable"], str):
        raise IRError("invalid variable reference")
    if op == "literal" and (value["type"]["kind"] not in {"integer", "bool", "null"}
                            or (value["type"]["kind"] == "null" and value["value"] is not None)
                            or (value["type"]["kind"] != "null" and type(value["value"]) is not int)):
        raise IRError("invalid scalar literal")
    operators = {"unary": {"+", "-", "~", "!"},
                 "binary": {"+", "-", "*", "/", "%", "<<", ">>", "&", "|", "^", "==", "!=", "<", "<=", ">", ">=", "&&", "||", ","},
                 "assign": {"=", "+=", "-=", "*=", "/=", "%=", "<<=", ">>=", "&=", "|=", "^="}}
    if op in operators and (not isinstance(value["operator"], str) or value["operator"] not in operators[op]):
        raise IRError("invalid IR operator")
    if op == "convert" and (not isinstance(value["rule"], str) or value["rule"] not in {"nonzero", "nonnull", "null-pointer", "congruent-modulo-destination-width"}):
        raise IRError("invalid conversion rule")
    if op in NODE_FIELDS:
        node_descriptor_validator(value, type_validator=type_validator)
    for field, child_role in CHILD_FIELDS.get(op, {}).items():
        _node(value[field], seen, node_fields, child_role, type_validator, node_descriptor_validator)
    if op not in NODE_FIELDS:
        # An opt-in extension supplies its own field semantics. Validate every
        # explicitly tagged child too; its validator owns untagged descriptors.
        for child in value.values():
            for nested in walk_nodes(child):
                if nested["id"] not in seen:
                    _node(nested, seen, node_fields, "extension", type_validator, node_descriptor_validator)


def validate(report, *, semantics=SEMANTICS, schema_version=SCHEMA_VERSION, node_fields=NODE_FIELDS,
             type_validator=_type, node_descriptor_validator=validate_node_descriptors):
    """Reject structural/schema drift; type correspondence still needs checking.

    Explicit extension callers can select their registered semantics and node
    fields. The default validator always rejects unknown semantics/operations.
    """
    if not isinstance(report, dict) or type(report.get("schema_version")) is not int or report.get("schema_version") != schema_version or report.get("semantics") != semantics:
        raise IRError("unsupported IR schema or semantics version")
    if report.get("kind") != "verification-ir":
        raise IRError("expected verification-ir")
    if not isinstance(report.get("implementation"), dict) or not isinstance(report["implementation"].get("fingerprint"), str) or not report["implementation"]["fingerprint"]:
        raise IRError("missing extractor/semantics implementation identity")
    if "source_revision" not in report:
        raise IRError("missing source revision state")
    if not isinstance(report.get("profiles"), list):
        raise IRError("invalid IR profiles")
    for profile in report["profiles"]:
        if (not isinstance(profile, dict) or not isinstance(profile.get("functions"), list)
                or not isinstance(profile.get("id"), str) or not isinstance(profile.get("status"), str)
                or profile["status"] not in {"extracted", "unexamined", "unsupported", "tool-error"}):
            raise IRError("invalid IR profile")
        supporting = profile.get("supporting_definitions", [])
        if not isinstance(supporting, list):
            raise IRError("invalid supporting definition list")
        selected = report.get("selected_definitions", [])
        if (not isinstance(selected, list) or any(not isinstance(item, str) for item in selected)
                or len(set(selected)) != len(selected)
                or (profile["status"] == "extracted" and {item.get("id") for item in supporting
                    if isinstance(item, dict)} != set(selected))):
            raise IRError("supporting definitions differ from the explicit selection")
        for function in supporting:
            record = function.get("selected_definition") if isinstance(function, dict) else None
            if (not isinstance(record, dict) or record.get("id") != function.get("id")
                    or type(record.get("is_definition")) is not bool or not record.get("selected_usr")
                    or not record.get("annotation_exclusion") or record.get("usr") != function.get("usr")):
                raise IRError("supporting definition has no native selection evidence")
            fields = {"id", "usr", "kind", "selected_usr", "canonical_selected_usr", "specialized_template_usr",
                      "signature", "canonical_signature", "location", "spelling_location", "extent",
                      "annotation_exclusion", "is_definition", "defaulted", "deleted", "definition_buffer"}
            if (set(record) != fields or any(not isinstance(record[key], str) or not record[key] for key in (
                    "id", "usr", "kind", "selected_usr", "canonical_selected_usr", "signature",
                    "canonical_signature", "annotation_exclusion"))
                    or not isinstance(record["specialized_template_usr"], str)
                    or type(record["defaulted"]) is not bool or type(record["deleted"]) is not bool
                    or (not record["is_definition"] and not (record["defaulted"] and not record["deleted"]))):
                raise IRError("invalid supporting native definition facts")
            _source(record["extent"])
            _source({"begin": record["location"], "end": record["spelling_location"]})
            buffer = record["definition_buffer"]
            if (not isinstance(buffer, dict) or set(buffer) != {"path", "sha256"}
                    or buffer["path"] != record["location"]["file"] or not isinstance(buffer["sha256"], str)
                    or len(buffer["sha256"]) != 64 or any(c not in "0123456789abcdef" for c in buffer["sha256"])):
                raise IRError("invalid supporting parsed definition buffer")
        native_supporting = profile.get("native_supporting_definitions", [])
        native_owners = report.get("native_lifecycle_owners", [])
        if (not isinstance(native_supporting, list) or not isinstance(native_owners, list)
                or any(not isinstance(item, str) for item in native_owners)
                or len(native_owners) != len(set(native_owners)) or not set(native_owners) <= set(selected)):
            raise IRError("invalid native lifecycle definition selection")
        if native_supporting:
            from .native_lifecycle import validate_lifecycle_descriptor
            for function in native_supporting:
                definition = function.get("native_lifecycle_definition") if isinstance(function, dict) else None
                validate_lifecycle_descriptor(definition)
                if (definition["id"] != function.get("id") or definition["source_usr"] != function.get("usr")
                        or definition["owner"]["selected_method_id"] not in native_owners
                        or definition["source_context"]["profile_id"] != profile["id"]
                        or definition["producer"] != report.get("implementation", {}).get("native_lifecycle_producer")):
                    raise IRError("native lifecycle definition differs from selected function/context")
        if profile["status"] == "extracted" and {item["native_lifecycle_definition"]["owner"]["selected_method_id"]
                for item in native_supporting} != set(native_owners):
            raise IRError("native lifecycle definitions differ from the complete explicit selection")
        if native_owners and profile["status"] == "extracted":
            bindings = [{"id": item["id"], "fingerprint": item["native_lifecycle_definition"]["fingerprint"]}
                        for item in native_supporting]
            for function in [*profile["functions"], *supporting]:
                if function.get("observing_contexts") and function.get("native_lifecycle_inputs") != bindings:
                    raise IRError("ordinary extraction differs from its installed native lifecycle inputs")
        identities = set()
        for function in [*profile["functions"], *supporting, *native_supporting]:
            if not isinstance(function, dict) or not isinstance(function.get("id"), str) or not function["id"]:
                raise IRError("invalid function identity")
            if (not isinstance(function.get("closure_status"), str)
                    or function["closure_status"] not in {"extracted", "incomplete", "unsupported"}
                    or type(function.get("noexcept")) is not bool or not isinstance(function.get("ir_fingerprint"), str)):
                raise IRError("missing function execution state")
            if function["id"] in identities:
                raise IRError("duplicate canonical function identity")
            identities.add(function["id"])
            seen = set()
            if not isinstance(function.get("extraction_status"), str) or function["extraction_status"] not in {"extracted", "incomplete", "unsupported"} or "body" not in function:
                raise IRError("invalid function extraction state")
            if function["extraction_status"] != "extracted" and function["body"] is not None:
                raise IRError("partial unsupported bodies must not escape extraction")
            if function["closure_status"] == "extracted" and function["extraction_status"] != "extracted":
                raise IRError("extracted dependency closure requires an extracted function body")
            if function["extraction_status"] == "extracted":
                if not isinstance(function.get("parameters"), list):
                    raise IRError("invalid function parameters")
                for parameter in function["parameters"]:
                    _variable(parameter, type_validator)
                type_validator(function.get("result_type"))
                _node(function["body"], seen, node_fields, type_validator=type_validator,
                      node_descriptor_validator=node_descriptor_validator)
                # A descriptor declares an object once; references use its ID.
                declarations = list(function["parameters"]) + [
                    node["variable"] for node in walk_nodes(function["body"])
                    if node["op"] in {"declare", "catch"} and node["variable"] is not None]
                variable_ids = [variable["id"] for variable in declarations]
                if len(variable_ids) != len(set(variable_ids)):
                    raise IRError("duplicate variable declaration identity")
    return report
