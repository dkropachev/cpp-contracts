"""Replay typed, call-free transfers from a selected Cargo coverage profile."""

from ..shared.schema import canonical_digest
from .extract import RustExtractionError


CONSTRUCTORS = {"Ctor(Struct, Fn)", "Ctor(Variant, Fn)"}


def _require(condition, message):
    if not condition:
        raise RustExtractionError(message)


def _constructor(row, body):
    declared = body["declared"]
    enum = row["kind"] == "Ctor(Variant, Fn)"
    name = body["owner"] + ("::" + declared["name"] if enum else "")
    output = row["unit"].split("-")[0] + "::" + body["return_type"]
    _require(row["stage"] == "mir_for_ctfe" and row["name"] == name and not row["uses"]
             and body["exit"] == "return" and (output == body["owner"] or output.startswith(body["owner"] + "<"))
             and (declared["tag"] is not None) == enum, "wrong constructor declaration or exit")
    _require(declared == body["aggregate"] and type(declared["index"]) is int
             and (type(declared["tag"]) is int if enum else declared["index"] == 0),
             "wrong aggregate variant")
    _require(body["moves"] == list(range(1, len(body["fields"]) + 1)), "wrong field move order")
    return dict(kind="constructor", declared=declared, fields=body["fields"],
                actual=body["aggregate"], moves=body["moves"])


def _variants(variants):
    table = {v["name"]: v for v in variants}
    _require(len(table) == len({v["tag"] for v in variants}) == len(variants) > 0,
             "duplicate or missing enum variant")
    return table


def _constant(row, body, law):
    _require(row["kind"].startswith(("Const ", "AssocConst ")), "expected constant")
    if row["stage"] == "trivial_const":
        _require(law["kind"] == "integer" and body["type"] == law["type"], "wrong integer type")
        bits = body["bits"]
    else:
        graph = body["graph"]
        block, = graph["blocks"]
        assignment, = block["statements"]
        value = assignment["value"]
        _require(row["stage"] == "mir_for_ctfe" and graph["types"] == [law["type"]]
                 and graph["arguments"] == 0 and not graph["closures"] and block["block"] == 0
                 and not block["cleanup"] and block["kind"] == "return" and block["successors"] == []
                 and assignment["dest"] == [0] and value["type"] == law["type"]
                 and value["variant"] == law["variant"], "wrong constant constructor or exit")
        if law["kind"] == "discriminant":
            variant = _variants(body["variants"])[value["variant"]]
            _require(not value["fields"] and not variant["fields"], "unexpected variant fields")
            bits = variant["tag"]
        else:
            field, = value["fields"]
            _require(law["kind"] == "field" and field["type"] == law["field"], "wrong constant field type")
            bits = field["bits"]
    _require(bits == law["bits"], "wrong constant bits")
    return {**law, "actual": bits}


def _field(variant, name):
    index, = [i for i, f in enumerate(variant["fields"]) if f["name"] == name]
    return index, variant["fields"][index]["type"]


class _Path:
    """The only places are whole locals and fields of the active input variant."""

    def __init__(self, body, variant):
        self.body = body
        self.variant = variant
        self.types = body["graph"]["types"]
        self.locals = {}
        self.consumed = False

    def operand(self, value):
        (mode, place), = value.items()
        _require(mode in {"ref", "copy", "move"}, "unsupported operand")
        local, *path = place
        if local == 1:
            _require(not self.consumed, "use after move")
            if self.body["shared"]:
                _require(mode == "ref" and path[0] == "*", "expected shared field borrow")
                path = path[1:]
            else:
                _require(mode in {"move", "copy"}, "unexpected borrow")
            active, field = path
            _require(active == self.variant["name"], "downcast of inactive variant")
            index, ty = _field(self.variant, str(field).removeprefix("."))
            self.consumed = mode == "move"
            if mode == "ref":
                ty = "&" + ty
            return ty, ["borrow" if mode == "ref" else "payload", self.variant["tag"], index]
        _require(local in self.locals and local > 1, "uninitialized local")
        ty, expr = self.locals[local]
        if path == ["*"]:
            _require(expr[0] == "borrow" and ty.startswith("&") and mode != "move",
                     "unexpected dereference")
            if mode == "copy":
                return ty[1:], ["payload", *expr[1:]]
        else:
            _require(not path and mode != "ref", "unsupported place projection")
        if mode == "move":
            del self.locals[local]
        return ty, expr

    def aggregate(self, value):
        body = self.body
        ty, name = value["type"], value["variant"]
        fields = [self.operand(op) for op in value["fields"]]
        if ty == "std::option::Option":
            expected = {"None": [], "Some": [body["some"]]}[name]
            ty = f"{ty}<{body['some']}>"
        elif ty == "std::result::Result":
            expected = {"Ok": [body["ok"]], "Err": [body["error"]]}[name]
            ty = f"{ty}<{body['ok']}, {body['error']}>"
        else:
            _require(ty == body["ok"], "unexpected nested type")
            variant = _variants(body["success_variants"])[name]
            expected = [f["type"] for f in variant["fields"]]
        _require([t for t, _ in fields] == expected, "wrong aggregate field type")
        return ty, [name, *(v for _, v in fields)]

    def step(self, statement):
        if "clear" in statement:
            slot = statement["clear"]
            _require(1 < slot < len(self.types), "unexpected storage change")
            self.locals.pop(slot, None)
            return
        slot, = statement["dest"]
        _require(0 <= slot < len(self.types) and slot != 1, "invalid local assignment")
        value = statement["value"]
        if type(value) is bool:
            # Drop flags are not read in this call-free and drop-free fragment.
            _require(slot > 1 and self.types[slot] == "bool" and slot not in self.locals,
                     "unexpected boolean assignment")
            return
        _require(slot not in self.locals, "overwrite of live local")
        ty, expr = self.aggregate(value) if "fields" in value else self.operand(value)
        _require(ty == self.types[slot], "wrong assignment type")
        self.locals[slot] = ty, expr

    def run(self, blocks, target, seen):
        visited = {0}
        while True:
            _require(0 <= target < len(blocks) and target not in visited, "invalid edge or cycle")
            visited.add(target)
            block = blocks[target]
            for stmt in block["statements"]:
                self.step(stmt)
            if block["kind"] == "return":
                _require(not block["successors"] and 0 in self.locals, "missing result")
                seen.update(visited)
                return self.locals[0][1]
            _require(block["kind"] == "goto", "unexpected exit")
            target, = block["successors"]


def _expected(body, law, variant):
    name, tag = variant["name"], variant["tag"]
    kind = law["kind"]
    if kind == "project":
        _require(body["shared"] and "some" in body, "expected shared Option projection")
        if name != law["variant"]:
            return ["None"]
        index, _ = _field(variant, law["field"])
        return ["Some", ["borrow" if law["borrow"] else "payload", tag, index]]
    _require(not body["shared"], "expected owned enum")
    payload = ["payload", tag, 0]
    if kind == "unwrap":
        _require(len(variant["fields"]) == 1, "expected unary variant")
        return payload
    _require(kind == "separate" and body["ok"] == law["success"], "expected Result conversion")
    if name == law["error"]:
        _require(len(variant["fields"]) == 1, "expected error payload")
        return ["Err", payload]
    _require(len(variant["fields"]) <= 1, "unsupported success payload")
    return ["Ok", [name, payload] if variant["fields"] else [name]]


def _match(row, body, law):
    graph = body["graph"]
    blocks = graph["blocks"]
    first = blocks[0]
    _require(row["stage"] == "mir_drops_elaborated_and_const_checked"
             and not row["unsafe"] and not row["async"] and not row["uses"]
             and graph["arguments"] == 1 and not graph["closures"] and body["input"] == law["input"]
             and all(b["block"] == i and not b["cleanup"] and "on_panic" not in b
                     for i, b in enumerate(blocks)), "unexpected match signature, dependency or cleanup")
    local_type = law["input"].removeprefix(row["unit"].split("-")[0] + "::")
    _require(graph["types"][1] == ("&" if body["shared"] else "") + local_type, "wrong input type")
    variants = _variants(body["variants"])
    if law["kind"] == "project":
        _require(law["variant"] in variants, "missing selected variant")
    if law["kind"] == "separate":
        _require(law["error"] in variants, "missing error variant")
    tags = [{"name": v["name"], "tag": v["tag"]} for v in variants.values()]
    slot, = first["discr"]["move"]
    _require(first["kind"] == "switch" and not first["boolean"] and slot > 1
             and graph["types"][slot] == "isize" and first["statements"][-1] ==
             {"dest": [slot], "value": {"tag": [1, "*"] if body["shared"] else [1], "variants": tags}},
             "wrong discriminant origin or type")
    cases = {c["value"]: c["target"] for c in first["cases"]}
    other = first["otherwise"]
    _require(len(cases) == len(first["cases"]) and cases.keys() <= {v["tag"] for v in tags}
             and first["successors"] == [*cases.values(), other] and 0 <= other < len(blocks),
             "wrong switch targets")
    seen, arms = set(), []
    for variant in variants.values():
        path = _Path(body, variant)
        for stmt in first["statements"][:-1]:
            _require("clear" in stmt or type(stmt["value"]) is bool, "unexpected switch prelude")
            path.step(stmt)
        target = cases.get(variant["tag"], other)
        actual = path.run(blocks, target, seen)
        expected = _expected(body, law, variant)
        _require(actual == expected, f"wrong result for {variant['name']}")
        arms.append(dict(tag=variant["tag"], target=target, actual=actual, expected=expected))
    if other not in seen:
        block = blocks[other]
        _require(block["kind"] == "unreachable" and not block["statements"] and not block["successors"],
                 "unaccounted default branch")
        seen.add(other)
    _require(seen == set(range(len(blocks))), "unaccounted blocks")
    return dict(kind=law["kind"], arms=arms, cases=first["cases"], otherwise=other,
                success_tags={v["name"]: v["tag"] for v in body.get("success_variants", ())})


def obligation(key, row, law):
    """Reject a missing body, unsupported shape, or mismatch at its definition."""
    try:
        receipt = row["structured"]
        _require(receipt and receipt["id"] == key, "missing or mismatched structured MIR")
        body = receipt["body"]
        if row["kind"] in CONSTRUCTORS:
            _require(law == {"kind": "constructor"}, "wrong constructor law")
            return _constructor(row, body)
        if law["kind"] in {"integer", "field", "discriminant"}:
            return _constant(row, body, law)
        return _match(row, body, law)
    except (ValueError, KeyError, IndexError, TypeError, AttributeError) as exc:
        raise RustExtractionError(f"{row['name']} ({key}): {exc}") from exc


def transfer_claim(key, row, law):
    return dict(name=row["name"], unit=row["unit"], source=row["source"], stage=row["stage"],
                definition=canonical_digest(row), law=law, proof=obligation(key, row, law))


def structured_plan(profile, laws):
    """Select every callable constructor and exactly one body per additional law."""
    result, selected = {}, set()
    for key, row in sorted(profile["definitions"].items()):
        name = row["name"]
        if row["kind"] in CONSTRUCTORS:
            law = {"kind": "constructor"}
        elif name in laws:
            _require(name not in selected, f"ambiguous law: {name}")
            selected.add(name)
            law = laws[name]
        else:
            continue
        result[key] = transfer_claim(key, row, law)
    _require(result and selected == laws.keys(), f"missing structured laws: {sorted(laws.keys() - selected)}")
    return dict(profile=profile["id"], invocations=canonical_digest(profile["invocations"]), claims=result)
