"""Select kernel print requests from the pinned runtime producer's InterfaceJSON.

The caller supplies independently reviewed public bindings and ordered field
names. This checks metadata only. It cannot establish a kernel or process result.
"""

from .actions import BackendError


def _require(condition, message):
    if not condition:
        raise BackendError(message)


def _module_roots(module, interface, expected, fields):
    symbols = interface["globals"]
    _require(len({item["name"] for item in symbols}) == len(symbols), "duplicate runtime global")
    public = {}
    for export in interface["exports"]:
        index = export["global"]
        _require(type(index) is int and 0 <= index < len(symbols), "invalid runtime global index")
        _require(type(export["pub"]) is bool, "invalid export visibility")
        if export["pub"]:
            name = export["spelling"]
            _require(name not in public and symbols[index]["name"] == name
                     and symbols[index]["private"] is False, "ambiguous runtime export")
            public[name] = index
    _require(isinstance(expected, dict) and set(expected.values()) <= {"def", "sealed", "record"},
             "invalid expected runtime declaration kind")
    _require(set(public) == set(expected) and expected.get("module.@generated") == "def",
             "runtime export set differs")
    _require(isinstance(fields, dict)
             and set(fields) == {name for name, kind in expected.items() if kind == "record"},
             "runtime record set differs")
    projections = {}
    for record, names in fields.items():
        _require(isinstance(names, list) and len(names) == len(set(names))
                 and all(isinstance(n, str) and n and "." not in n for n in names),
                 "repeated or invalid expected runtime field")
        for ordinal, name in enumerate(names):
            projections[record + "." + name] = (public[record], ordinal, name)
    roots = []
    for item in symbols:
        name, kind, kernel = item["name"], item["kind"], item["kernel"]
        _require(type(item["private"]) is bool and item["axiom"] is False and len(kernel) == 1,
                 "admitted or unbound runtime global")
        binding, = kernel
        _require(kernel[binding] == module + "." + name, "different runtime binding")
        if name in projections:
            parent, ordinal, short = projections.pop(name)
            _require(binding == "fieldfn" and item["private"] is False and item["scope_name"] == short
                     and isinstance(kind, dict) and kind.get("pub") is True
                     and type(kind.get("field")) is int and kind["field"] == parent
                     and type(kind.get("index")) is int and kind["index"] == ordinal,
                     "different runtime record projection")
        elif name in fields:
            _require(kind == binding == "record", "invalid runtime record")
        else:
            _require(kind == "def" and binding in {"def", "sealed"}, "unknown runtime declaration")
        if name in public:
            _require(expected[name] == binding, "different runtime declaration kind")
    _require(not projections, "missing runtime record projection")
    for name in public:
        if expected[name] == "sealed":
            roots.append(module + "." + name)
    return roots


def runtime_roots(interfaces, expected):
    """Return all public sealed names in producer order, including repeated local names."""
    try:
        _require(isinstance(interfaces, list) and isinstance(expected, dict),
                 "runtime interfaces and expectations must be list and dict")
        roots, seen = [], set()
        for view in interfaces:
            module = view["module"]
            _require(module in expected and module not in seen, "unknown or duplicate runtime module")
            seen.add(module)
            spec = expected[module]
            roots.extend(_module_roots(module, view["all_actual_InterfaceJSON"],
                                       spec["public"], spec["fields"]))
        _require(seen == set(expected) and roots and len(set(roots)) == len(roots),
                 "incomplete or ambiguous runtime request")
        return roots
    except (KeyError, TypeError, IndexError, AttributeError) as exc:
        raise BackendError("malformed runtime interface metadata") from exc
