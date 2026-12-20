"""Restricted, typed specification expressions. Never execute annotation text."""

import re


BOOL = {"kind": "bool", "bits": 1, "signed": False}
MATH = {"kind": "mathematical-integer"}
RESOURCE = {"kind": "ownership-resource"}
TOKEN = re.compile(r"\s*(?:(\d+)|([A-Za-z_]\w*(?:::[A-Za-z_]\w*)*)|(==>|&&|\|\||==|!=|<=|>=|->|[().,\[\]?:+*/%<!>\-]))")
PRECEDENCE = {"==>": 1, "||": 2, "&&": 3, "==": 4, "!=": 4,
              "<": 5, "<=": 5, ">": 5, ">=": 5, "+": 6, "-": 6,
              "*": 7, "/": 7, "%": 7}


class ExpressionError(ValueError):
    pass


def same(left, right):
    """Preserve symbolic identity; concrete types use record IDs and machine width."""
    if left.get("kind") == "symbolic" or right.get("kind") == "symbolic":
        return left == right
    return {k: v for k, v in left.items() if k != "cpp"} == {k: v for k, v in right.items() if k != "cpp"}


class Parser:
    def __init__(self, text, symbols, records, models=None, *, phase="ensures", domain="mathematical", location=None, readonly_types=(), result_category="rvalue"):
        self.text, self.symbols, self.records = text, symbols, records
        self.models, self.phase, self.domain = models or {}, phase, domain
        self.location = location or {}
        self.readonly_types = frozenset(readonly_types)
        self.result_category = result_category
        self.tokens, offset = [], 0
        while offset < len(text):
            if not text[offset:].strip():
                break
            match = TOKEN.match(text, offset)
            if not match:
                raise ExpressionError(f"invalid expression token at column {offset + 1}")
            self.tokens.append((next(x for x in match.groups() if x is not None), match.start(), match.end()))
            offset = match.end()
        self.tokens.append(("<end>", len(text), len(text)))
        self.index, self.snapshot = 0, False

    def peek(self):
        return self.tokens[self.index][0]

    def take(self, token=None):
        value = self.peek()
        if token and value != token:
            raise ExpressionError(f"expected {token!r}, got {value!r}")
        if value == "<end>":
            raise ExpressionError("incomplete expression")
        self.index += 1
        return value

    def node(self, op, type_, **data):
        return {"op": op, "type": type_, "source": self.location, **data}

    def readonly(self, type_):
        return type_.get("cpp") in self.readonly_types

    def require(self, node, kind):
        if node["type"]["kind"] != kind:
            raise ExpressionError(f"expected {kind}, got {node['type']['kind']}")

    def number(self, node):
        if node["type"]["kind"] not in {"integer", "mathematical-integer"}:
            raise ExpressionError("arithmetic requires integers")
        if self.domain == "mathematical" and node["type"]["kind"] == "integer":
            return self.node("to-math", MATH, value=node, obligation="exact machine value embedded in mathematical integers")
        return node

    def parse(self):
        expression = self.expression()
        if self.peek() != "<end>":
            raise ExpressionError(f"unexpected {self.peek()!r}")
        return expression

    def expression(self, minimum=0):
        left = self.prefix()
        while self.peek() in PRECEDENCE and PRECEDENCE[self.peek()] >= minimum:
            operator = self.take()
            right = self.expression(PRECEDENCE[operator] + (operator != "==>"))
            if operator in {"&&", "||", "==>"}:
                self.require(left, "bool")
                self.require(right, "bool")
                left = self.node(operator, BOOL, left=left, right=right)
            elif operator in {"==", "!=", "<", "<=", ">", ">="}:
                if left["type"]["kind"] in {"integer", "mathematical-integer"}:
                    left, right = self.number(left), self.number(right)
                if not same(left["type"], right["type"]):
                    raise ExpressionError("comparison has incompatible types")
                if operator not in {"==", "!="} and left["type"]["kind"] not in {"integer", "mathematical-integer"}:
                    raise ExpressionError("ordering requires integers")
                left = self.node(operator, BOOL, left=left, right=right)
            else:
                left, right = self.number(left), self.number(right)
                if self.domain == "machine":
                    left, right = self.machine_pair(left, right)
                if not same(left["type"], right["type"]):
                    raise ExpressionError("mixed arithmetic domains require math() conversion")
                guards = []
                if operator in {"/", "%"}:
                    guards.append({"kind": "nonzero-divisor", "value": right, "status": "unproved"})
                if self.domain == "machine":
                    guards.append({"kind": "machine-defined-behavior", "operator": operator,
                                   "overflow": "undefined" if left["type"]["signed"] else "modulo-2^bits",
                                   "status": "unproved"})
                left = self.node(operator, left["type"], left=left, right=right,
                                 domain=self.domain, obligations=guards)
        if minimum == 0 and self.peek() == "?":
            self.require(left, "bool")
            self.take()
            yes = self.expression()
            self.take(":")
            no = self.expression()
            if yes["type"]["kind"] in {"integer", "mathematical-integer"}:
                yes, no = self.number(yes), self.number(no)
                if self.domain == "machine":
                    yes, no = self.machine_pair(yes, no)
            if not same(yes["type"], no["type"]):
                raise ExpressionError("conditional branches have incompatible types")
            left = self.node("conditional", yes["type"], condition=left, then=yes, otherwise=no,
                             lvalue=bool(yes.get("lvalue")) and bool(no.get("lvalue")),
                             readonly=bool(yes.get("readonly")) or bool(no.get("readonly")))
        return left

    def machine_pair(self, left, right):
        # A mathematical literal can acquire the other operand's exact type.
        # Other mixed domains must be written explicitly.
        for a, b in ((left, right), (right, left)):
            if a["op"] == "literal" and a["type"] == MATH and b["type"]["kind"] == "integer":
                bits, signed = b["type"]["bits"], b["type"]["signed"]
                if not 0 <= a["value"] < 2 ** (bits - signed):
                    raise ExpressionError("literal is outside machine type range")
                a["type"] = b["type"]
        if left["type"]["kind"] != "integer" or right["type"]["kind"] != "integer":
            raise ExpressionError("machine arithmetic needs an original machine integer")
        # Deliberately reject implicit usual-arithmetic conversions: their
        # implementation belongs to C++ IR; spec authors choose one domain.
        return left, right

    def prefix(self):
        token = self.take()
        if token in {"!", "-", "+"}:
            value = self.prefix()
            if token == "!":
                self.require(value, "bool")
            else:
                value = self.number(value)
            node = self.node("unary" + token, BOOL if token == "!" else value["type"], value=value)
            if token == "-" and self.domain == "machine":
                node["obligations"] = [{"kind": "machine-negation-defined", "status": "unproved"}]
        elif token == "(":
            node = self.expression()
            self.take(")")
        elif token.isdecimal():
            node = self.node("literal", MATH, value=int(token))
        elif token in {"true", "false"}:
            node = self.node("literal", BOOL, value=token == "true")
        elif self.peek() == "(":
            node = self.call(token)
        elif token in self.symbols:
            if token == "result" and (self.phase not in {"ensures"} or self.snapshot):
                raise ExpressionError("result exists only in a normal postcondition outside old()")
            if token == "exception" and self.snapshot:
                raise ExpressionError("exception does not exist in the entry snapshot")
            node = self.node("symbol", self.symbols[token], name=token, lvalue=token != "result" or self.result_category == "lvalue",
                             readonly=self.readonly(self.symbols[token]))
        else:
            raise ExpressionError(f"unknown symbol {token!r}")
        while self.peek() in {".", "->", "["}:
            operator = self.take()
            if operator == "[":
                index = self.number(self.expression())
                self.take("]")
                if node["type"]["kind"] not in {"array", "pointer"}:
                    raise ExpressionError("indexing requires an array or pointer")
                node = self.node("index", node["type"]["pointee"], base=node, index=index, lvalue=True,
                                 readonly=self.readonly(node["type"]["pointee"]) or
                                 (node["type"]["kind"] == "array" and bool(node.get("readonly"))),
                                 obligations=[{"kind": "valid-index-and-lifetime", "status": "unproved"}])
            else:
                type_ = node["type"]
                if operator == "->":
                    if type_["kind"] != "pointer":
                        raise ExpressionError("-> requires pointer")
                    type_ = type_["pointee"]
                    node = self.node("dereference", type_, value=node, lvalue=True,
                                     readonly=self.readonly(type_),
                                     obligations=[{"kind": "valid-pointer-and-lifetime", "status": "unproved"}])
                record = self.records.get(type_.get("id"))
                if record is None:
                    raise ExpressionError("field access requires a known original record type")
                name = self.take()
                if self.peek() == "(":
                    node = self.member_call(node, record, name)
                else:
                    if name not in record["fields"]:
                        raise ExpressionError(f"unknown field {name!r}")
                    node = self.node("field", record["fields"][name], base=node, name=name, lvalue=bool(node.get("lvalue")),
                                     readonly=bool(node.get("readonly")) or self.readonly(record["fields"][name]))
        return node

    def arguments(self):
        self.take("(")
        args = []
        if self.peek() != ")":
            args.append(self.expression())
            while self.peek() == ",":
                self.take()
                args.append(self.expression())
        self.take(")")
        return args

    def call(self, name):
        if name in {"old", "math", "machine"}:
            self.take("(")
            previous_domain, previous_snapshot = self.domain, self.snapshot
            if name == "old":
                if self.phase not in {"ensures", "throws"} or self.snapshot:
                    raise ExpressionError("old() is a single entry snapshot in postconditions")
                self.snapshot = True
            elif name == "machine":
                self.domain = "machine"
            value = self.expression()
            self.take(")")
            self.domain, self.snapshot = previous_domain, previous_snapshot
            if name == "old":
                return self.node("old", value["type"], value=value, snapshot="function-entry",
                                 lvalue=bool(value.get("lvalue")), readonly=bool(value.get("readonly")),
                                 obligations=[{"kind": "snapshot-value-and-reachable-heap", "status": "unproved"}])
            if name == "math":
                if value["type"]["kind"] not in {"integer", "mathematical-integer"}:
                    raise ExpressionError("math() requires an integer")
                return self.node("to-math", MATH, value=value)
            if value["type"]["kind"] != "integer":
                raise ExpressionError("machine() requires an original machine integer")
            return value
        args = self.arguments()
        if name in {"owns", "borrowed"}:
            if len(args) != 1 or not args[0].get("lvalue"):
                raise ExpressionError("ownership resource requires an addressable object")
            return self.node(name, RESOURCE, arguments=args, obligations=[{"kind": "ownership-resource", "status": "unproved"}])
        model = self.models.get(name)
        if not model:
            raise ExpressionError(f"unknown pure model or AnTT predicate {name!r}")
        return self.model_call(name, model, args)

    def model_call(self, name, model, args):
        if len(args) != len(model["parameters"]) or any(not same(a["type"], b) for a, b in zip(args, model["parameters"])):
            raise ExpressionError(f"model {name!r} argument types do not match")
        return self.node("antt-predicate" if model.get("antt") else "model-call", model["result"],
                         name=name, arguments=args, dependency=model.get("target_id"),
                         lvalue=model.get("result_category") == "lvalue", readonly=self.readonly(model["result"]),
                         trust="unproved", obligations=[{"kind": "model-correspondence", "status": "unproved"}])

    def member_call(self, base, record, name):
        args = self.arguments()
        readonly, lvalue = bool(base.get("readonly")), bool(base.get("lvalue"))
        candidates = [m for m in record["methods"].get(name, []) if
                      (not readonly or m["qualifiers"]["const"]) and
                      (m["qualifiers"]["ref"] != "&&" or not lvalue) and
                      (m["qualifiers"]["ref"] != "&" or lvalue or m["qualifiers"]["const"]) and
                      len(args) == len(m["parameters"]) and all(same(a["type"], b) for a, b in zip(args, m["parameters"]))]
        if not readonly and any(not m["qualifiers"]["const"] for m in candidates):
            candidates = [m for m in candidates if not m["qualifiers"]["const"]]
        if not lvalue and any(m["qualifiers"]["ref"] == "&&" for m in candidates):
            candidates = [m for m in candidates if m["qualifiers"]["ref"] == "&&"]
        if len(candidates) != 1 or not candidates[0].get("pure"):
            raise ExpressionError(f"member {name!r} needs one explicitly declared pure source model")
        return self.model_call(name, candidates[0], args) | {"self": base}


def parse_expression(text, symbols, records, models=None, **options):
    try:
        return Parser(text, symbols, records, models, **options).parse()
    except ExpressionError as exception:
        exception.source = options.get("location")
        raise
    except RecursionError as exception:
        error = ExpressionError("expression nesting exceeds supported limit")
        error.source = options.get("location")
        raise error from exception
