"""Match individual MIR callback observations to coalesced compiler obligations."""

from collections import defaultdict

from .extract import RustExtractionError


def _check(condition, reason):
    if not condition:
        raise RustExtractionError(reason)


def callback_obligations(profile):
    """Key by compiler definition or (owner, use kind, detail).

    Include declarations and definitions without public witnesses. Neither
    local overrides nor the list of observed registrations closes dispatch.
    """
    definitions = profile["definitions"]
    overrides = defaultdict(list)
    captured = defaultdict(list)
    for owner, row in definitions.items():
        if row["implements"]:
            overrides[row["implements"]].append(owner)
        nested = {e["target"] for e in row["uses"] if e["kind"] == "nested-body"}
        for site in row["boundaries"]["captures"]:
            target = site["target"]
            _check(target in nested and len(site["borrows"]) == len(site["fields"]),
                   f"{owner}: inconsistent capture {target}")
            captured[target].append(dict(owner=owner, **site))
        _check(nested == {s["target"] for s in row["boundaries"]["captures"]},
               f"{owner}: missing environment construction")

    def method(target):
        definition = definitions.get(target)
        default = target if definition and definition["stage"] != "declaration" else None
        return dict(method=target, default=default, overrides=sorted(overrides.get(target, ())),
                    gap="Receiver or substitution and contracts of all admissible implementations.")

    obligations = {}
    for owner, row in definitions.items():
        if row["kind"] == "Closure":
            obligations[owner] = dict(environments=captured.get(owner, []),
                                      gap="Environment validity, invocation and body effects.")
        elif row["stage"] == "declaration" and row["kind"] in {"Fn", "AssocFn"}:
            obligations[owner] = method(owner)
        calls = defaultdict(list)
        seen = set()
        for site in row["boundaries"]["calls"]:
            location = site["body"], site["block"]
            _check(location not in seen, f"{owner}: duplicate call {location}")
            seen.add(location)
            if "dispatch" in site:
                _check("receiver" in site and site["dispatch"].startswith(site["name"] + " "),
                       f"{owner}: missing dispatch metadata {location}")
                calls["trait-dispatch", site["dispatch"]].append(site)
            elif "indirect" in site:
                _check(site["pointer"]["type"] == site["indirect"],
                       f"{owner}: inconsistent function pointer {location}")
                calls["indirect-call", site["indirect"]].append(site)
        for edge in row["uses"]:
            kind, detail = edge["kind"], edge["detail"]
            if kind not in ("trait-dispatch", "declaration", "indirect-call"):
                continue
            sites = calls.pop((kind, detail), [])
            if kind == "indirect-call":
                _check(sites, f"{owner}: missing indirect call to {detail}")
                metadata = dict(gap="Pointer origins and target contracts.")
            elif detail == row["name"]:
                _check(not sites, f"{owner}: ambiguous declaration {detail}")
                metadata = (method(owner) if row["kind"] in {"Fn", "AssocFn"} else
                            dict(gap="Non-callable declaration. Resolve its constructor, constant or expansion.",
                                 declaration_kind=row["kind"]))
            else:
                targets = {site["target"] for site in sites}
                _check(len(targets) == 1, f"{owner}: missing or ambiguous dispatch to {detail}")
                metadata = method(targets.pop())
            obligations[owner, kind, detail] = dict(sites=sites, **metadata)
        _check(not calls, f"{owner}: missing callback obligation {list(calls)}")
    return obligations


def callback_result(row):
    """Project a straight-line callback into a returned term and at most one call.

    Interpret copies, moves and storage ends. Only enum constructors applied
    to arguments, projections and the call result can flow to the return.
    Keep even an unused call observable. Intrinsic type validity and the
    absence of invalid moves rely on rustc's MIR and borrow checks.
    """
    graph = row["boundaries"]["callback"]
    _check(graph is not None, f"{row['name']}: unsupported callback body")
    values = {i: ("argument", i) for i, _ in enumerate(graph["arguments"], 1)}

    def read(op):
        if set(op) == {"type", "variant", "fields"}:
            return ("construct", op["type"], op["variant"], *(read(v) for v in op["fields"]))
        _check(set(op) in ({"move"}, {"copy"}), f"{row['name']}: unsupported callback operand")
        local, *path = next(iter(op.values()))
        _check(local in values and all(type(x) is int or x == "*" for x in path),
               f"{row['name']}: unsupported callback place")
        term = values[local]
        if "move" in op:
            _check(not path, f"{row['name']}: projected move")
            del values[local]
        return ("project", term, *path) if path else term

    invocation = None
    for stmt in graph["program"]:
        if "clear" in stmt:
            values.pop(stmt["clear"], None)
        elif "call" in stmt:
            _check(invocation is None, f"{row['name']}: multiple callback invocations")
            invocation = (stmt["block"], read(stmt["call"]), tuple(read(op) for op in stmt["args"]))
            values[stmt["dest"]] = ("result",)
        else:
            values[stmt["dest"]] = read(stmt["value"])
    _check(0 in values, f"{row['name']}: no callback result")
    return tuple(graph["arguments"]), invocation, values[0]


def callback_contract(observation):
    """Describe the premises of Callback.transfer, never infer satisfiability."""
    if "declaration_kind" in observation:
        return None
    if "method" in observation:
        targets = sorted(set(observation["overrides"]) | ({observation["default"]} - {None}))
    elif "sites" in observation:
        targets = sorted({s["reified"]["id"] for s in observation["sites"] if s["reified"]})
    else:
        targets = sorted({s["target"] for s in observation["environments"]})
    return dict(rule="all_targets", local_candidates=targets, provider="unproved",
                admissibility="unproved", laws="unproved")
