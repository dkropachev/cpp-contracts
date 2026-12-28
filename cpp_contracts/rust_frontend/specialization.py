"""Bind a copy to a rustc declaration or a concrete forwarding shim.

This relation uses authentic compiler observations. A retained plan cannot
authenticate the compiler that produced it. Replay the complete coverage
build before importing a source result.
"""

from collections import defaultdict

from ..shared.schema import canonical_digest
from .coverage import DependencyGraph
from .extract import RustExtractionError


def _check(test, key, message):
    if not test:
        raise RustExtractionError(f"{key}: {message}")


def _identity(row):
    return {field: row[field] for field in ("definition", "args", "symbol")}


def _key(unit, symbol):
    return unit + ":" + canonical_digest(symbol)


def copy_claim(key, row, definition):
    data = row["specialization"]
    generic = definition["parameters"]
    _check(data and generic and data["schema"] == generic["schema"]
           and data["kinds"] == generic["kinds"]
           and len(data["bounds"]) == len(generic["bounds"]), key, "changed generic schema")
    _check(data["concrete"] is True and data["instantiable"] is True, key, "unsatisfied substitution")
    entry = dict(definition=row["definition"], substitution=data["substitution"],
                 bounds=data["bounds"], schema=data["schema"])
    if data["selected"] is None:
        return dict(entry, open="unresolved definition")
    _check(data["selected"] == _identity(row), key, "wrong specialization")
    signature = data["signature"]
    if signature is None:
        return dict(entry, open="unmodelled receiver or signature")
    _check(signature["body"] == row["definition"] and signature["equal"] is True
           and signature["declaration"] and signature["declaration"] == signature["mir"],
           key, "different declaration and MIR inputs or result")
    return dict(entry, rule="specialize", signature=signature["mir"])


def shim_claim(key, row, instances):
    data = row["specialization"]
    kind = data["kind"]
    call = data.get("call")
    if call is None:
        return dict(kind=kind, open="unsupported adapter or unknown call target")
    _check(kind in {"once", "pointer", "reify", "vtable"} and call["actual"] == call["expected"],
           key, "wrong shim target")
    expected = call["expected"]
    target = _key(row["unit"], expected["symbol"])
    if target in instances:
        _check(target in row["uses"] and _identity(instances[target]) == expected,
               key, "missing emitted shim target")
    positions = call["positions"]
    _check(all(type(i) is int for i in positions) and positions == list(range(len(positions)))
           and (kind != "once" or len(positions) == 2), key, "wrong shim arguments")
    _check(call["cleanup"] == ("drop-receiver" if kind == "once" else "propagate"),
           key, "wrong shim cleanup")
    return dict(kind=kind, rule="forward", target=expected, emitted=target if target in instances else None,
                result=call["result"], positions=positions, cleanup=call["cleanup"])


def specialization_plan(profile, *, expected=None):
    """Keep every copy, including private and importing-unit specializations.

    Bind the entire graph once. A changed callee invalidates the certificate
    used by all its callers, including callers in dependency cycles.
    """
    definitions = profile["definitions"]
    instances = profile["instances"]
    graph = DependencyGraph(profile)
    callers = defaultdict(list)
    for caller in sorted(graph.edges):
        for target in graph.edges[caller]:
            callers[target].append(caller)
    generics, copies, shims = {}, {}, {}
    for key, row in sorted(definitions.items()):
        if row["kind"] in {"Fn", "AssocFn"} and row["parameters"]["kinds"]:
            generics[key] = dict(unit=row["unit"], parameters=row["parameters"], copies=[])
    for key, row in sorted(instances.items()):
        _check(_key(row["unit"], row["symbol"]) == key and row["unit"] in profile["invocations"],
               key, "wrong emitting unit or symbol")
        definition = row["definition"]
        if row["kind"] == "function" and definition in definitions:
            claim = copies[key] = copy_claim(key, row, definitions[definition])
            if definition in generics:
                generics[definition]["copies"].append(key)
        elif row["kind"] == "shim":
            claim = shims[key] = shim_claim(key, row, instances)
        else:
            continue
        claim.update(unit=row["unit"], source=canonical_digest(row), callers=callers[key])
    plan = dict(profile=profile["id"], compiler=canonical_digest(profile), generics=generics,
                copies=copies, shims=shims)
    if expected is not None and plan != expected:
        raise RustExtractionError("specialization plan differs from replay, including callers")
    return plan
