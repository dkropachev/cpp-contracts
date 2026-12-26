"""Recover symbolic argument origins on acyclic normal Rust MIR paths.

References denote places, never heap values. Calls produce fresh symbols
and writes remain explicit events. This records data flow, without assigning
semantics to external code, destructors or synchronization primitives.
"""

from ..shared.schema import canonical_digest


def at(value, *fields):
    """Project an origin through dereferences, downcasts and named or numbered fields."""
    for field in fields:
        value = ("at", value, field)
    return value


def result(index):
    """Refer to the result of the call at a zero-based event index."""
    return ("result", index)


def trace_effects(graph, *, budget=4096):
    """Return all structural paths, or no paths at all on unsupported input."""
    result = {"status": "unsupported", "graph_fingerprint": canonical_digest(graph), "paths": []}
    if not graph:
        return result
    paths = []
    blocks = graph["blocks"]
    pending = [(0, {i: ("arg", i) for i in range(1, graph["arguments"] + 1)}, (), (), {})]

    def place(p):
        value = locals_[p[0]]
        for field in p[1:]:
            if field == "*" and isinstance(value, tuple) and value[0] in ("mut", "ref"):
                value = value[1]
            elif isinstance(value, tuple) and value[0] == "tuple" and type(field) is int:
                value = value[1 + field]
            else:
                value = ("at", value, field)
        return value

    def read(expr):
        if not isinstance(expr, dict):
            return expr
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
        if kind not in ("ref", "mut"):
            raise ValueError("unknown MIR operand")
        return (kind, origin)

    try:
        while pending:
            index, locals_, events, prefix, tags = pending.pop()
            budget -= 1
            if budget < 0 or index in prefix or not 0 <= index < len(blocks):
                return result
            block = blocks[index]
            if block["cleanup"] or block["block"] != index:
                return result
            prefix += (index,)
            for stmt in block["statements"]:
                if "clear" in stmt:
                    locals_.pop(stmt["clear"], None)
                    continue
                dest = stmt["dest"]
                value = read(stmt["value"])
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
                else:
                    if test[0] != "tag":
                        return result
                    _, test, options = test
                for value, name in options:
                    known = type(test) is bool or test in tags
                    if test in tags and tags[test] != name:
                        continue
                    branch = events if known else events + (("branch", test, name),)
                    next_tags = tags if block["boolean"] else {**tags, test: name}
                    pending.append((cases.get(value, block["otherwise"]), locals_.copy(), branch, prefix, next_tags))
                continue
            elif kind == "return":
                events += (("return", locals_[0]),)
                target = None
            else:
                return result
            if target is None:
                paths.append({"blocks": list(prefix), "events": events, "returned": kind == "return"})
            else:
                pending.append((target, locals_, events, prefix, tags))
    except (KeyError, IndexError, TypeError, ValueError):
        return result
    return dict(result, status="observed", paths=paths) if paths else result
