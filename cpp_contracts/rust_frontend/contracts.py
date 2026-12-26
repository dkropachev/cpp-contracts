"""Decode inert HIR contract metadata and type-check Rust contract clauses."""

import base64
import json
import re

from cpp_contracts.shared.schema import canonical_digest

METADATA_PREFIX = "cpp-contracts:v1:"
GENERIC_PREFIX = "cpp-contracts:"
SUPPORTED_METADATA_SCHEMA = 1

BOOL = {"kind": "bool", "bits": 1, "signed": False}
MATH = {"kind": "mathematical-integer"}

TOKEN_RE = re.compile(
    r"\s*(?:"
    r"(0[xX][0-9a-fA-F_]+(?:u8|u16|u32|u64|u128|usize|i8|i16|i32|i64|i128|isize)?|"
    r"[0-9][0-9_]*(?:u8|u16|u32|u64|u128|usize|i8|i16|i32|i64|i128|isize)?)"
    r"|([A-Za-z_][A-Za-z0-9_]*)"
    r"|(==>|&&|\|\||==|!=|<=|>=|<<|>>|[\[\]()\{\}.,+*/%&|^<!>\-])"
    r")"
)

PRECEDENCE = {
    "==>": (1, True),
    "||": (2, False),
    "&&": (3, False),
    "==": (4, False),
    "!=": (4, False),
    "<": (5, False),
    "<=": (5, False),
    ">": (5, False),
    ">=": (5, False),
    "|": (6, False),
    "^": (7, False),
    "&": (8, False),
    "<<": (9, False),
    ">>": (9, False),
    "+": (10, False),
    "-": (10, False),
    "*": (11, False),
    "/": (11, False),
    "%": (11, False),
}

INT_SUFFIX_TYPES = {
    "u8": {"kind": "integer", "bits": 8, "signed": False, "source_type": "u8"},
    "u16": {"kind": "integer", "bits": 16, "signed": False, "source_type": "u16"},
    "u32": {"kind": "integer", "bits": 32, "signed": False, "source_type": "u32"},
    "u64": {"kind": "integer", "bits": 64, "signed": False, "source_type": "u64"},
    "u128": {"kind": "integer", "bits": 128, "signed": False, "source_type": "u128"},
    "i8": {"kind": "integer", "bits": 8, "signed": True, "source_type": "i8"},
    "i16": {"kind": "integer", "bits": 16, "signed": True, "source_type": "i16"},
    "i32": {"kind": "integer", "bits": 32, "signed": True, "source_type": "i32"},
    "i64": {"kind": "integer", "bits": 64, "signed": True, "source_type": "i64"},
    "i128": {"kind": "integer", "bits": 128, "signed": True, "source_type": "i128"},
}


class RustContractError(ValueError):
    """Malformed, unsupported, or ill-typed Rust inline contract metadata."""


def decode_contract_metadata(doc_strings):
    """Decode and validate versioned `cpp-contracts:v1:...` doc attributes."""
    contract_docs = [s for s in doc_strings if isinstance(s, str) and s.startswith(GENERIC_PREFIX)]
    if not contract_docs:
        return None
    if len(contract_docs) > 1:
        raise RustContractError("duplicate cpp-contracts metadata attributes on the same function")
    raw = contract_docs[0]
    if not raw.startswith(METADATA_PREFIX):
        version_part = raw[len(GENERIC_PREFIX):].split(":", 1)[0]
        raise RustContractError(
            f"unsupported Rust contract metadata version {version_part!r}; expected 'v1'"
        )
    encoded = raw[len(METADATA_PREFIX):]
    try:
        decoded_bytes = base64.b64decode(encoded.encode("ascii"), validate=True)
        payload = json.loads(decoded_bytes.decode("utf-8"))
    except Exception as error:
        raise RustContractError("malformed base64/JSON in Rust contract metadata: " + str(error)) from error
    if type(payload) is not dict:
        raise RustContractError("Rust contract metadata payload must be a JSON object")
    if payload.get("schema_version") != SUPPORTED_METADATA_SCHEMA:
        raise RustContractError(
            f"unsupported contract metadata schema_version {payload.get('schema_version')!r}; "
            f"expected {SUPPORTED_METADATA_SCHEMA}"
        )
    macro_version = payload.get("macro_version")
    if type(macro_version) is not str or not macro_version:
        raise RustContractError("Rust contract metadata missing macro_version")
    for field in ("requires", "ensures"):
        clauses = payload.get(field)
        if type(clauses) is not list or any(type(c) is not str or not c.strip() for c in clauses):
            raise RustContractError(f"Rust contract metadata field {field!r} must be a list of nonempty strings")
    ordering = payload.get("ordering")
    if ordering is not None and ordering not in ("Relaxed", "Release", "Acquire", "AcqRel", "SeqCst"):
        raise RustContractError("invalid atomic ordering")
    modifies = payload.get("modifies", [])
    if (type(modifies) is not list or any(type(s) is not str or not s for s in modifies)
            or len(set(modifies)) != len(modifies)):
        raise RustContractError("modifies requires distinct parameter names")
    if not payload["requires"] and not payload["ensures"]:
        raise RustContractError("Rust contract metadata must include at least one requires or ensures clause")
    return {
        "schema_version": payload["schema_version"],
        "macro_version": macro_version,
        "requires": list(payload["requires"]),
        "ensures": list(payload["ensures"]),
        "modifies": modifies,
        "ordering": ordering,
        "raw_metadata": raw,
        "metadata_sha256": canonical_digest(raw),
    }


def _same_type(left, right):
    def norm(t):
        return {k: v for k, v in t.items() if k != "source_type"}
    return norm(left) == norm(right)


def _parse_int_literal(token, pointer_width):
    types = dict(INT_SUFFIX_TYPES)
    for name in ("usize", "isize"):
        if token.endswith(name):
            if pointer_width not in (16, 32, 64):
                raise RustContractError(f"{name} requires a compiler-selected target pointer width")
            types[name] = {"kind": "integer", "bits": pointer_width, "signed": name == "isize", "source_type": name}
    for suffix, ty in types.items():
        if token.endswith(suffix):
            body = token[: -len(suffix)].replace("_", "")
            val = int(body, 16) if body.lower().startswith("0x") else int(body, 10)
            if val >= 1 << ty["bits"]:
                raise RustContractError("literal exceeds its machine integer width")
            return val, ty
    body = token.replace("_", "")
    val = int(body, 16) if body.lower().startswith("0x") else int(body, 10)
    return val, MATH


class _RustExprParser:
    def __init__(self, text, symbols, *, phase="ensures", domain="mathematical", pointer_width=None):
        self.text = text
        self.pointer_width = pointer_width
        self.symbols = symbols
        self.phase = phase
        self.domain = domain
        self.in_old = False
        self.tokens = []
        offset = 0
        while offset < len(text):
            if not text[offset:].strip():
                break
            match = TOKEN_RE.match(text, offset)
            if not match:
                raise RustContractError(f"invalid contract expression token at column {offset + 1}: {text[offset:]!r}")
            num, ident, op = match.groups()
            if num is not None:
                self.tokens.append(("NUM", num))
            elif ident is not None:
                self.tokens.append(("IDENT", ident))
            else:
                self.tokens.append(("OP", op))
            offset = match.end()
        self.tokens.append(("EOF", ""))
        self.pos = 0

    def peek(self):
        return self.tokens[self.pos]

    def take(self, expected_kind=None, expected_val=None):
        kind, val = self.peek()
        if expected_kind is not None and kind != expected_kind:
            raise RustContractError(f"expected {expected_kind}, got {kind} ({val!r})")
        if expected_val is not None and val != expected_val:
            raise RustContractError(f"expected {expected_val!r}, got {val!r}")
        if kind == "EOF":
            raise RustContractError("unexpected end of contract expression")
        self.pos += 1
        return kind, val

    def _to_number(self, node):
        if node["type"]["kind"] not in {"integer", "mathematical-integer"}:
            raise RustContractError("arithmetic/ordering requires integer operands")
        if self.domain == "mathematical" and node["type"]["kind"] == "integer":
            return {"op": "to-math", "type": MATH, "value": node}
        return node

    def _machine_pair(self, left, right):
        for a, b in ((left, right), (right, left)):
            if a["op"] == "literal" and a["type"] == MATH and b["type"]["kind"] == "integer":
                bits, signed = b["type"]["bits"], b["type"]["signed"]
                if not (-(1 << (bits - 1)) if signed else 0) <= a["value"] < 2 ** (bits - int(signed)):
                    raise RustContractError("literal is outside machine integer range")
                a["type"] = b["type"]
        if left["type"]["kind"] != "integer" or right["type"]["kind"] != "integer":
            raise RustContractError("machine arithmetic requires machine integer operands")
        if not _same_type(left["type"], right["type"]):
            raise RustContractError("mixed machine integer widths require explicit conversion")
        return left, right

    def parse(self):
        node = self.parse_expr(0)
        if self.peek()[0] != "EOF":
            raise RustContractError(f"unexpected trailing token {self.peek()[1]!r}")
        self._validate_literals(node)
        return node

    def _validate_literals(self, node):
        if node["op"] == "literal" and node["type"]["kind"] == "integer":
            ty = node["type"]
            limit = 1 << (ty["bits"] - int(ty["signed"]))
            if not -(limit if ty["signed"] else 0) <= node["value"] < limit:
                raise RustContractError("literal is outside machine integer range")
        for child in node.values():
            if isinstance(child, dict) and "op" in child:
                self._validate_literals(child)

    def parse_expr(self, min_prec):
        left = self.parse_prefix()
        while self.peek()[0] == "OP" and self.peek()[1] in PRECEDENCE:
            op = self.peek()[1]
            prec, right_assoc = PRECEDENCE[op]
            if prec < min_prec:
                break
            self.take("OP", op)
            right = self.parse_expr(prec if right_assoc else prec + 1)
            if op in {"&&", "||", "==>"}:
                if left["type"]["kind"] != "bool" or right["type"]["kind"] != "bool":
                    raise RustContractError(f"logical operator {op!r} requires boolean operands")
                left = {"op": op, "type": BOOL, "left": left, "right": right}
            elif op in {"<<", ">>"}:
                if right["op"] == "literal" and right["type"] == MATH:
                    right["type"] = INT_SUFFIX_TYPES["u32"]
                if (left["type"]["kind"] != "integer"
                        or right["type"]["kind"] != "integer" or right["type"]["signed"]):
                    raise RustContractError("shift requires an integer and an unsigned count")
                left = {"op": op, "type": left["type"], "domain": "machine",
                        "overflow": "masked-shift", "left": left, "right": right}
            elif op in {"&", "|", "^"}:
                left, right = self._machine_pair(left, right)
                left = {"op": op, "type": left["type"], "domain": "machine",
                        "overflow": "not-applicable", "left": left, "right": right}
            elif op in {"==", "!=", "<", "<=", ">", ">="}:
                if left["type"]["kind"] in {"integer", "mathematical-integer"} or right["type"]["kind"] in {
                    "integer",
                    "mathematical-integer",
                }:
                    left, right = self._to_number(left), self._to_number(right)
                if not _same_type(left["type"], right["type"]):
                    raise RustContractError(f"comparison {op!r} has incompatible types")
                if op not in {"==", "!="} and left["type"]["kind"] not in {"integer", "mathematical-integer"}:
                    raise RustContractError(f"ordering {op!r} requires integer operands")
                left = {"op": op, "type": BOOL, "left": left, "right": right}
            else:
                left, right = self._to_number(left), self._to_number(right)
                if self.domain == "machine":
                    left, right = self._machine_pair(left, right)
                    overflow = "undefined" if left["type"]["signed"] else "modulo-2^bits"
                    left = {
                        "op": op,
                        "type": left["type"],
                        "domain": "machine",
                        "overflow": overflow,
                        "left": left,
                        "right": right,
                    }
                else:
                    if not _same_type(left["type"], right["type"]):
                        raise RustContractError("mixed arithmetic domains require math() or machine()")
                    left = {
                        "op": op,
                        "type": MATH,
                        "domain": "mathematical",
                        "left": left,
                        "right": right,
                    }
        return left

    def parse_prefix(self):
        kind, val = self.peek()
        if kind == "OP" and val in {"!", "-", "+"}:
            self.take("OP", val)
            operand = self.parse_prefix()
            if val == "!":
                if operand["type"]["kind"] != "bool":
                    raise RustContractError("logical `!` requires a boolean operand")
                node = {"op": "unary!", "type": BOOL, "value": operand}
            elif val == "+":
                node = self._to_number(operand)
            else:
                if operand["op"] == "literal" and operand["type"]["kind"] in {"integer", "mathematical-integer"}:
                    node = {"op": "literal", "type": operand["type"], "value": -operand["value"]}
                else:
                    raise RustContractError("unary negation in unsigned scalar contracts is unsupported")
        elif kind == "OP" and val == "(":
            self.take("OP", "(")
            node = self.parse_expr(0)
            self.take("OP", ")")
        elif kind == "NUM":
            self.take("NUM")
            int_val, int_ty = _parse_int_literal(val, self.pointer_width)
            node = {"op": "literal", "type": int_ty, "value": int_val}
        elif kind == "IDENT" and val in {"true", "false"}:
            self.take("IDENT")
            node = {"op": "literal", "type": BOOL, "value": val == "true"}
        elif kind == "IDENT" and val == "if":
            self.take("IDENT", "if")
            cond = self.parse_expr(0)
            if cond["type"]["kind"] != "bool":
                raise RustContractError("`if` condition in contract must have boolean type")
            self.take("OP", "{")
            then_expr = self.parse_expr(0)
            self.take("OP", "}")
            self.take("IDENT", "else")
            self.take("OP", "{")
            else_expr = self.parse_expr(0)
            self.take("OP", "}")
            if then_expr["type"]["kind"] in {"integer", "mathematical-integer"}:
                then_expr, else_expr = self._to_number(then_expr), self._to_number(else_expr)
                if self.domain == "machine":
                    then_expr, else_expr = self._machine_pair(then_expr, else_expr)
            if not _same_type(then_expr["type"], else_expr["type"]):
                raise RustContractError("`if` branches in contract have incompatible types")
            node = {
                "op": "conditional",
                "type": then_expr["type"],
                "condition": cond,
                "then": then_expr,
                "otherwise": else_expr,
            }
        elif kind == "IDENT":
            self.take("IDENT")
            if self.peek() == ("OP", "("):
                node = self.parse_special_call(val)
            else:
                if val == "result" and (self.phase != "ensures" or self.in_old):
                    raise RustContractError("`result` exists only in ensures outside old()")
                if self.peek() == ("OP", "["):
                    self.take("OP", "[")
                    _, index = self.take("NUM")
                    self.take("OP", "]")
                    val += f"[{index}]"
                elif self.peek() == ("OP", ".") and self.tokens[self.pos + 1][0] == "IDENT" and self.tokens[self.pos + 2] != ("OP", "("):
                    self.take("OP", ".")
                    val += "." + self.take("IDENT")[1]
                if val not in self.symbols:
                    raise RustContractError(f"unknown symbol {val!r} in Rust contract clause")
                node = {"op": "symbol", "type": self.symbols[val], "name": val}
        else:
            raise RustContractError(f"unexpected token {val!r} in contract expression")

        # Postfix `.wrapping_add(rhs)` / `.wrapping_sub(rhs)` / `.wrapping_mul(rhs)`
        while self.peek() == ("OP", "."):
            self.take("OP", ".")
            _, method = self.take("IDENT")
            if method == "cast_unsigned":
                self.take("OP", "(")
                self.take("OP", ")")
                ty = node["type"]
                if ty["kind"] != "integer" or not ty["signed"]:
                    raise RustContractError("cast_unsigned requires a signed machine integer")
                unsigned = {**ty, "signed": False, "source_type": "u" + ty["source_type"][1:]}
                node = {"op": "cast-unsigned", "type": unsigned, "value": node}
                continue
            op_map = {"wrapping_add": "+", "wrapping_sub": "-", "wrapping_mul": "*"}
            if method not in op_map:
                raise RustContractError(f"unsupported method `.{method}(...)` in contract expression")
            self.take("OP", "(")
            prev_domain = self.domain
            self.domain = "machine"
            try:
                rhs = self.parse_expr(0)
            finally:
                self.domain = prev_domain
            self.take("OP", ")")
            lhs, rhs = self._machine_pair(node, rhs)
            node = {
                "op": op_map[method],
                "type": lhs["type"],
                "domain": "machine",
                "overflow": "modulo-2^bits",
                "left": lhs,
                "right": rhs,
            }

        return node

    def parse_special_call(self, name):
        if name not in {"old", "math", "machine"}:
            raise RustContractError(f"unsupported call `{name}(...)` in Rust scalar contract")
        self.take("OP", "(")
        prev_domain, prev_old = self.domain, self.in_old
        if name == "old":
            if self.phase != "ensures" or self.in_old:
                raise RustContractError("`old(...)` is only allowed once inside ensures")
            self.in_old = True
        elif name == "math":
            self.domain = "mathematical"
        elif name == "machine":
            self.domain = "machine"
        try:
            inner = self.parse_expr(0)
        finally:
            self.domain, self.in_old = prev_domain, prev_old
        self.take("OP", ")")
        if name == "old":
            return {"op": "old", "type": inner["type"], "value": inner}
        if name == "math":
            if inner["type"]["kind"] not in {"integer", "mathematical-integer"}:
                raise RustContractError("`math(...)` requires an integer expression")
            return {"op": "to-math", "type": MATH, "value": inner}
        if inner["type"]["kind"] != "integer":
            raise RustContractError("`machine(...)` requires a machine integer expression")
        return inner


def parse_rust_contract_expr(text, symbols, *, phase="ensures", pointer_width=None):
    return _RustExprParser(text, symbols, phase=phase, pointer_width=pointer_width).parse()


def typecheck_rust_contract(decoded_meta, parameters, result_type, source_span, *, pointer_width=None, atomic_event=None, cursor_split=None, projections=()):
    """Type-check decoded inline contract clauses against the compiler-resolved Rust signature."""
    symbols = {p["name"]: p["type"] for p in parameters if p["name"]}
    if result_type["kind"] != "unit":
        symbols["result"] = result_type

    req_clauses = decoded_meta["requires"] or ["true"]
    ens_clauses = decoded_meta["ensures"]
    if not ens_clauses:
        raise RustContractError("ready Rust contract requires at least one ensures(...) clause")

    typed_requires = []
    for clause in req_clauses:
        expr = parse_rust_contract_expr(clause, {k: v for k, v in symbols.items() if k != "result"}, phase="requires", pointer_width=pointer_width)
        if expr["type"]["kind"] != "bool":
            raise RustContractError(f"requires clause must have boolean type: {clause!r}")
        typed_requires.append(expr)

    typed_ensures = []
    for clause in ens_clauses:
        expr = parse_rust_contract_expr(clause, symbols, phase="ensures", pointer_width=pointer_width)
        if expr["type"]["kind"] != "bool":
            raise RustContractError(f"ensures clause must have boolean type: {clause!r}")
        typed_ensures.append(expr)

    order = decoded_meta.get("ordering")
    models = {"atomic_ordering": order} if order else {}
    footprint = "atomic-input" if atomic_event else "exclusive-input"

    records = {p["bindings"][0]["name"].split(".")[0]: [b["name"] for b in p["bindings"]]
               for p in projections if p["exclusive"]}
    updates = [field for name in decoded_meta.get("modifies", [])
               for field in records.get(name, [name + ".len" if cursor_split else name])]

    return {
        "status": "ready",
        "requires": typed_requires,
        "ensures": typed_ensures,
        "outcomes": {
            "throws": [{"op": "literal", "type": BOOL, "value": False}],
            "panics": "forbidden",
        },
        "modifies": [{"op": footprint, "name": field} for field in updates]
                    or [{"op": "empty-footprint"}],
        "models": models,
        "proof": None,
        "annotation_source": source_span["begin"],
        "contract_fingerprint": canonical_digest({
            "schema_version": decoded_meta["schema_version"],
            "macro_version": decoded_meta["macro_version"],
            **models,
            "modifies": decoded_meta.get("modifies", []),
            "requires": decoded_meta["requires"],
            "ensures": decoded_meta["ensures"],
        }),
        "raw_clauses": {
            **models,
            "modifies": decoded_meta.get("modifies", []),
            "requires": decoded_meta["requires"],
            "ensures": decoded_meta["ensures"],
        },
        "metadata_version": decoded_meta["schema_version"],
    }
