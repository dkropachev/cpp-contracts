"""Recover symbolic argument origins on acyclic normal Rust MIR paths.

References denote places, never heap values. Calls produce fresh symbols
and writes remain explicit events. This records data flow, without assigning
semantics to external code, destructors or synchronization primitives.
"""

from ..shared.schema import canonical_digest


_INTEGERS = frozenset(f"{sign}{width}" for sign in "iu" for width in (8, 16, 32, 64, 128, "size"))


def _integer_branches(kind, cases, otherwise):
    """Keep each integer pattern and the complement as distinct conditions."""
    ty, width = kind["type"], kind["width"]
    if ty not in _INTEGERS or width not in (8, 16, 32, 64, 128) or ty[1:] not in (str(width), "size"):
        raise ValueError("invalid switch width")
    modulus = 1 << width
    labels = []
    for value, target in cases.items():
        if type(value) is not int or not 0 <= value < modulus:
            raise ValueError("out-of-range switch pattern")
        if ty.startswith("i") and value >= modulus // 2:
            value -= modulus
        labels.append(value)
        yield target, (ty, value)
    if len(labels) < modulus:
        yield otherwise, ("otherwise", ty, tuple(sorted(labels)))


def at(value, *fields):
    """Project an origin through dereferences, downcasts and named or numbered fields."""
    for field in fields:
        value = ("at", value, field)
    return value


def result(index):
    """Refer to the result of the call at a zero-based event index."""
    return ("result", index)


def _live_inputs(blocks):
    """Compute locals read before replacement, including nested backedges."""
    def address(path):
        return {path[0]} | {i["index"] for i in path[1:] if isinstance(i, dict) and "index" in i}

    def inputs(expr):
        if not isinstance(expr, dict):
            return set()
        for key in ("ref", "mut", "copy", "move", "tag", "metadata"):
            if key in expr:
                return address(expr[key])
        if "repeat" in expr:
            return inputs(expr["repeat"])
        if "cast" in expr:
            return inputs(expr["operand"])
        for key in ("fields", "tuple", "array", "captures", "args"):
            if key in expr:
                return set().union(*(inputs(e) for e in expr[key]))
        if expr.keys() & {"opaque", "function", "promoted"} or expr.keys() & _INTEGERS:
            return set()
        raise ValueError("unknown expression")

    live = [set() for _ in blocks]
    changed = True
    while changed:
        changed = False
        for b in reversed(blocks):
            if b["cleanup"]:
                continue
            i = b["block"]
            needed = set().union(*(live[j] for j in b["successors"] if not blocks[j]["cleanup"]))
            if "dest" in b:
                needed.discard(b["dest"])
                for arg in b["args"]:
                    needed.update(inputs(arg))
            elif "discr" in b:
                needed.update(inputs(b["discr"]))
            elif "place" in b:
                needed.update(address(b["place"]))
            elif "condition" in b:
                needed.update(inputs(b["condition"]))
            elif b["kind"] == "return":
                needed.add(0)
            for stmt in reversed(b["statements"]):
                if "clear" in stmt:
                    needed.discard(stmt["clear"])
                    continue
                dest = stmt["dest"]
                if len(dest) == 1:
                    needed.discard(dest[0])
                else:
                    needed.update(address(dest))
                needed.update(inputs(stmt["value"]))
            if needed != live[i]:
                live[i] = needed
                changed = True
    return live


def trace_effects(graph, *, budget=4096, stop_at_backedge=False):
    """Return all structural paths, or no paths at all on unsupported input.

    With stop_at_backedge, include the event index at the loop header and
    all changes to origins used on reentry. This does not unroll the loop
    or establish an invariant for the caller.
    """
    result = {"status": "unsupported", "graph_fingerprint": canonical_digest(graph), "paths": []}
    if not graph:
        return result
    paths = []
    blocks = graph["blocks"]
    pending = [(0, {i: ("arg", i) for i in range(1, graph["arguments"] + 1)}, (), (), {}, {})]

    def place(p):
        value = locals_[p[0]]
        for field in p[1:]:
            if isinstance(field, dict) and "offset" in field:
                value = ("offset", value, field["offset"], field["minimum"])
            elif isinstance(field, dict):
                value = ("index", value, locals_[field["index"]])
            elif field == "*" and isinstance(value, tuple) and value[0] in ("mut", "ref"):
                value = value[1]
            elif isinstance(value, tuple) and value[0] == "tuple" and type(field) is int:
                value = value[1 + field]
            else:
                value = ("at", value, field)
        return value

    def read(expr):
        if not isinstance(expr, dict):
            return expr
        if "promoted" in expr:
            return ("promoted", *expr["promoted"])
        if "opaque" in expr:
            return ("opaque", *expr["opaque"])
        if "coroutine" in expr:
            return ("coroutine", expr["coroutine"], *(read(a) for a in expr["captures"]))
        if "function" in expr:
            return ("function", expr["function"])
        if len(expr) == 1 and expr.keys() & _INTEGERS:
            return next(iter(expr.items()))
        if "repeat" in expr:
            return ("repeat", read(expr["repeat"]), expr["length"])
        if "operation" in expr:
            args = tuple(read(a) for a in expr["args"])
            if "type" in expr:
                return (expr["operation"], expr["type"], *args)
            return (expr["operation"], *args)
        if "cast" in expr:
            return ("cast", expr["cast"], expr["type"], read(expr["operand"]))
        if "closure" in expr:
            return ("closure", expr["closure"], *(read(a) for a in expr["captures"]))
        if "array" in expr:
            return ("array", *(read(a) for a in expr["array"]))
        if "variant" in expr:
            return ("construct", expr["type"], expr["variant"], *(read(f) for f in expr["fields"]))
        if "tuple" in expr:
            return ("tuple", *(read(f) for f in expr["tuple"]))
        if "tag" in expr:
            return ("tag", place(expr["tag"]), tuple((v["tag"], v["name"]) for v in expr["variants"]))
        (kind, p), = expr.items()
        origin = place(p)
        if kind in ("copy", "move"):
            return origin
        if kind not in ("ref", "mut", "metadata"):
            raise ValueError("unknown MIR operand")
        return (kind, origin)

    try:
        live = _live_inputs(blocks) if stop_at_backedge else None
        while pending:
            index, locals_, events, prefix, tags, entries = pending.pop()
            budget -= 1
            if stop_at_backedge and index in prefix:
                position, entry = entries[index]
                changes = tuple((entry[k], locals_[k]) for k in sorted(live[index]) if entry[k] != locals_[k])
                paths.append({"blocks": list(prefix), "events": events, "returned": False,
                              "backedge": index, "restart": position, "changed": changes})
                continue
            if budget < 0 or index in prefix or not 0 <= index < len(blocks):
                return result
            block = blocks[index]
            if block["cleanup"] or block["block"] != index:
                return result
            if stop_at_backedge:
                entries = {**entries, index: (len(events), {k: locals_.get(k) for k in live[index]})}
            prefix += (index,)
            for stmt in block["statements"]:
                if "clear" in stmt:
                    locals_.pop(stmt["clear"], None)
                    continue
                dest = stmt["dest"]
                value = read(stmt["value"])
                if isinstance(value, tuple) and value[0] == "repeat":
                    origin = ("buffer", len(events))
                    events += (("initialize", origin, value),)
                    value = origin
                elif isinstance(value, tuple) and value[0] == "buffer" and "copy" in stmt["value"]:
                    # A by-value array snapshot must not be conflated with
                    # a later read of the same array after a projected write.
                    events += (("snapshot", value),)
                    value = ("snapshot", len(events) - 1)
                if len(dest) == 1:
                    locals_[dest[0]] = value
                else:
                    events += (("write", place(dest), value),)
                    tags = {}

            kind = block["kind"]
            if kind in ("call", "poll"):
                symbol = ("result", len(events))
                events += (("call", block["crate"], block["callee"], *(read(a) for a in block["args"])),)
                locals_[block["dest"]] = symbol
                tags = {}
                target = block["normal"]
            elif kind == "assert":
                events += (("assert", read(block["condition"]), block["expected"]),)
                target = block["normal"]
            elif kind == "drop":
                events += (("drop", place(block["place"])),)
                target = block["normal"]
                tags = {}
            elif kind == "goto":
                target, = block["successors"]
            elif kind == "switch":
                cases = {c["value"]: c["target"] for c in block["cases"]}
                test = read(block["discr"])
                if block["boolean"]:
                    options = [(test, test)] if type(test) is bool else [(0, False), (1, True)]
                elif test[0] == "tag":
                    _, test, options = test
                elif block.get("integer") is not None:
                    # Branching on a numeric discriminant is distinct from
                    # matching an enum. Retain the complement even if it
                    # leads to the same block as another pattern.
                    if len(cases) != len(block["cases"]):
                        return result
                    for target, label in _integer_branches(block["integer"], cases, block["otherwise"]):
                        branch = events + (("branch", test, label),)
                        pending.append((target, locals_.copy(), branch, prefix, tags, entries))
                    continue
                else:
                    return result
                for value, name in options:
                    known = type(test) is bool or test in tags
                    if test in tags and tags[test] != name:
                        continue
                    branch = events if known else events + (("branch", test, name),)
                    next_tags = tags if block["boolean"] else {**tags, test: name}
                    pending.append((cases.get(value, block["otherwise"]), locals_.copy(), branch, prefix, next_tags, entries))
                continue
            elif kind == "promoted-drop":
                events += (("drop-site", block["local"], block["drop_type"]),)
                target = block["normal"]
                tags = {}
            elif kind == "suspend":
                events += (("suspend", index),)
                target = None
            elif kind == "return":
                events += (("return", locals_[0]),)
                target = None
            else:
                return result
            if target is None:
                paths.append({"blocks": list(prefix), "events": events, "returned": kind == "return"})
            else:
                pending.append((target, locals_, events, prefix, tags, entries))
    except (KeyError, IndexError, TypeError, ValueError):
        return result
    return dict(result, status="observed", paths=paths) if paths else result
