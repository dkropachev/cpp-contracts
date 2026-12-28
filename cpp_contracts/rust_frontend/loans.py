"""Check accesses to initialized Rust arguments before control leaves a MIR block."""

from ..shared.schema import canonical_digest


class Unsupported(ValueError):
    """A sound stopping point before the next operation."""


class Conflict(ValueError):
    """The prefix needs a shorter loan duration or two-phase borrowing."""


def _require(condition, reason):
    if not condition:
        raise ValueError(reason)


def _dimension(n):
    _require(type(n) is int and n >= 0, "invalid layout dimension")
    return n


def _fields(layout):
    size, align = _dimension(layout["size"]), _dimension(layout["align"])
    _require(align and not align & (align - 1) and size % align == 0, "invalid record alignment")
    fields = {}
    for item in layout["fields"]:
        key = item["field"]
        start, width, required = map(_dimension, (item["offset"], item["size"], item["align"]))
        _require(type(key) in (str, int) and key not in fields and required
                 and not required & (required - 1) and width % required == 0
                 and start + width <= size, "invalid field offset or size")
        for other in fields.values():
            _require(not width or not other["size"] or start + width <= other["offset"]
                     or other["offset"] + other["size"] <= start, "overlapping field offsets")
        fields[key] = item
    return fields


def projection(arguments, path, action):
    """Translate a declaration path into an allocation-relative typed interval."""
    root, *steps = path
    if type(root) is not int or not 1 <= root <= len(arguments):
        raise Unsupported("projection is not rooted at an argument")
    arg = arguments[root - 1]
    layout, mode = arg["layout"], arg["mode"]
    if layout is None:
        raise Unsupported("no fixed argument layout")
    _require(mode in {"shared", "unique", "owned"}, "unknown argument permission")
    if mode != "owned":
        if not steps or steps.pop(0) != "*":
            raise Unsupported("access to reference local")
    if action in ("write", "mut", "move"):
        _require(mode != "shared", "mutable access through shared argument")
    if action == "move" and mode != "owned":
        raise Unsupported("move through reference")
    if any(type(k) not in (str, int) or k == "*" for k in steps):
        raise Unsupported("index or second indirection")
    offset = 0
    siblings = []
    item = layout
    for i, key in enumerate(steps):
        if i:
            nested = item.get("nested")
            if not nested:
                raise Unsupported("no nested field layout")
            _require(all(nested[k] == item[k] for k in ("type", "align", "size")),
                     "different nested field layout")
            layout = nested
        fields = _fields(layout)
        if key not in fields:
            raise Unsupported("not a struct field")
        if action == "write":
            siblings.extend([offset + f["offset"], f["size"]] for k, f in fields.items() if k != key)
        item = fields[key]
        if layout["align"] % item["align"] or item["offset"] % item["align"]:
            raise Unsupported("packed or misaligned field")
        offset += item["offset"]
    if not steps:
        _fields(layout)
    event = dict(argument=root, fields=steps, action=action, mode=mode, offset=offset,
                 size=item["size"], extent=arg["layout"]["size"], type=item["type"])
    if action == "write":
        event["siblings"] = siblings
    return event


def _overlaps(a, b):
    # A zero-sized field still cannot be moved twice.
    n = min(len(a["fields"]), len(b["fields"]))
    return a["argument"] == b["argument"] and a["fields"][:n] == b["fields"][:n]


class _Prefix:
    def __init__(self, arguments):
        self.arguments = arguments
        self.accesses = []
        self.locals = {}
        self.expired = set()

    def access(self, path, action):
        event = projection(self.arguments, path, action)
        for prior in self.accesses:
            if not _overlaps(prior, event):
                continue
            _require(prior["action"] != "move", "read after move")
            # A disappeared local need not end every copy of its loan. Keep
            # all restrictions until the end of this straight-line prefix.
            if prior["action"] == "mut" or (
                    prior["action"] == "ref" and action in ("move", "write", "mut")):
                raise Conflict("overlapping mutable access")
        self.accesses.append(event)
        return event

    def value(self, expr):
        if type(expr) is bool or expr == "unit":
            return expr
        if not isinstance(expr, dict):
            raise Unsupported("opaque value")
        if expr.keys() == {"tuple"}:
            return {"tuple": [self.value(field) for field in expr["tuple"]]}
        if expr.get("type") == "std::option::Option" and expr.get("variant") == "Some":
            inner, = expr["fields"]
            return {"Some": self.value(inner)}
        if expr == {"type": "std::ops::RangeFull", "variant": "RangeFull", "fields": []}:
            return "full"
        if len(expr) != 1 or not expr.keys() <= {"copy", "move", "ref", "mut"}:
            raise Unsupported("unmodelled rvalue")
        (kind, path), = expr.items()
        local, *tail = path
        _require(local not in self.expired, "expired loan or storage")
        if 1 <= local <= len(self.arguments):
            if not tail and kind in ("move", "copy"):
                if self.arguments[local - 1]["mode"] != "owned":
                    raise Unsupported("reference transfer")
                self.access(path, kind)
                return {"argument": local}
            event = self.access(path, kind)
            return {kind: event}
        if local not in self.locals:
            raise Unsupported("missing local origin")
        value = self.locals[local]
        if tail == ["*"] and kind == "ref" and isinstance(value, dict) and "ref" in value:
            return value
        if tail == ["*"] and kind == "mut" and isinstance(value, dict) and "mut" in value:
            # Transfer this permission once. Using the parent again would
            # require proving the end of the child's lifetime.
            self.expired.add(local)
            return value
        if tail or kind not in ("move", "copy"):
            raise Unsupported("indirect reborrow or local projection")
        if kind == "copy" and isinstance(value, dict):
            raise Unsupported("copy of a temporary with untracked permissions")
        if kind == "move":
            self.expired.add(local)
        return value

    def statement(self, stmt):
        if "live" in stmt or "dead" in stmt:
            (kind, local), = stmt.items()
            _require(local > len(self.arguments), "expired argument")
            self.locals.pop(local, None)
            if kind == "dead":
                self.expired.add(local)
            else:
                self.expired.discard(local)
            return
        dest = stmt["dest"]
        if len(dest) != 1:
            value = self.value(stmt["value"])
            event = self.access(dest, "write")
            event["value"] = value
            return
        local, = dest
        if 1 <= local <= len(self.arguments):
            raise Unsupported("reassigned argument")
        _require(local not in self.expired, "expired local")
        self.locals[local] = self.value(stmt["value"])


def check_prefix(key, row):
    w = row["loans"]
    if not w:
        raise Unsupported("no entry assignments")
    _require(w["definition"] == key and row["stage"] == "mir_drops_elaborated_and_const_checked",
             "different MIR identity or stage")
    state = _Prefix(w["arguments"])
    stop = "return" if w["end"] == "return" else "terminator or unsupported statement"
    count = 0
    for stmt in w["entry"]:
        prior = len(state.accesses)
        try:
            state.statement(stmt)
        except Unsupported as error:
            del state.accesses[prior:]
            stop = str(error)
            break
        count += 1
    else:
        end = w["end"]
        if isinstance(end, dict) and "drop" in end and end["return"]:
            # A normal replacing drop leaves a hole. Require immediate
            # initialization at that very place before any further access.
            first, *tail = end["return"]
            if first.get("dest") == end["drop"] and len(end["drop"]) > 1:
                _require(all(e["argument"] != end["drop"][0]
                             for e in state.accesses), "live loan across replacing drop")
                value = first.get("value")
                if isinstance(value, dict) and value.keys() == {"move"} and len(value["move"]) == 1:
                    local, = value["move"]
                    if local in state.locals and local not in state.expired:
                        state.statement(first)
                        state.accesses[-1]["replaces"] = True
                        for stmt in tail:
                            state.statement(stmt)
                        stop = "normal return after drop"
    if stop in ("return", "normal return after drop") and 0 not in state.locals:
        stop = "no returned value"
    if not any(event["fields"] or event["mode"] != "owned" for event in state.accesses):
        raise Unsupported("no checked projection before " + stop)
    return dict(definition=canonical_digest(row), steps=count, accesses=state.accesses, stop=stop,
                result=state.locals.get(0) if stop in ("return", "normal return after drop") else None)


def copy_implementations(profile):
    """Require the Clone method to consist of exactly return = copy (*self)."""
    methods = {}
    for key, row in profile["definitions"].items():
        w = row["loans"]
        if not (w and row["implements"] and w["clone_method"]
                and len(w["arguments"]) == 1 and w["end"] == "return" and not row["uses"]
                and w["entry"] == [{"dest": [0], "value": {"copy": [1, "*"]}}]):
            continue
        arg = w["arguments"][0]
        layout = arg["layout"]
        if layout and arg["mode"] == "shared" and layout["adt"] and layout["adt"] == w["result_adt"]:
            identity = (row["unit"], layout["adt"])
            _require(identity not in methods, "ambiguous Clone implementation")
            methods[identity] = key
    return methods


def check_delegate(key, row, field, target, *, clone=False, full=False):
    """Verify the complete one-call normal path of a wrapper over a shared field."""
    prefix = check_prefix(key, row)
    w = row["loans"]
    end = w["end"]
    _require(len(w["arguments"]) == 1 and w["arguments"][0]["mode"] == "shared"
             and prefix["steps"] == len(w["entry"]) and isinstance(end, dict) and "call" in end,
             "missing single delegated call")
    calls = row["boundaries"]["calls"]
    _require(len(calls) == 1 and calls[0]["body"] == 1 and calls[0]["block"] == 0
             and calls[0]["target"] == end["call"] and calls[0]["crate"] == "core"
             and not calls[0]["unsafe"] and not row["boundaries"]["raw_uses"]
             and (end["target"]["crate"], end["target"]["name"]) == target
             and end["target"]["def_hash"], "different delegated implementation")
    state = _Prefix(w["arguments"])
    for stmt in w["entry"]:
        state.statement(stmt)
    expected = projection(w["arguments"], [1, "*", field], "ref")
    args = [state.value(expr) for expr in end["args"]]
    _require(args == [{"ref": expected}] + (["full"] if full else []), "different borrowed input")
    dest = end["dest"]
    _require(dest > 1 and dest not in state.expired and dest not in state.locals,
             "wrong delegated result location")
    returned = "cloned" if clone else {"ref": "view"}
    state.locals[dest] = returned
    for stmt in end["return"]:
        if clone and stmt.get("dest") == [0]:
            value = stmt["value"]
            layout = w["arguments"][0]["layout"]
            _require(w["clone_method"] and layout["adt"] and w["result_adt"] == layout["adt"]
                     and len(layout["fields"]) == 1
                     and value["type"] == layout["type"] and value["variant"] == layout["type"].split("::")[-1]
                     and value["fields"] == [{"move": [dest]}], "changed wrapper construction")
            stmt = dict(dest=[0], value=value["fields"][0])
        state.statement(stmt)
    _require(state.locals.get(0) == returned and state.accesses == [expected]
             and (clone or w["result"] == "&[u8]"), "changed delegated result or extra access")
    return dict(target=end["target"], argument=expected, result=returned)
