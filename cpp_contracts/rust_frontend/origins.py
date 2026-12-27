"""Join public names and expanded items to their providers in one rustc profile."""

from collections import defaultdict

from ..shared.schema import canonical_digest
from .extract import RustExtractionError


def _require(condition, message):
    if not condition:
        raise RustExtractionError(message)


def public_name(export):
    """Types, values and macros can share even a fully qualified spelling."""
    return export["namespace"] + ":" + export["module"].removesuffix("::") + "::" + export["alias"]


def _aliases(profile, aliases, contracts):
    units = profile["invocations"]
    items = profile["definitions"] | profile["declarations"]
    names = defaultdict(list)
    for key, row in items.items():
        names[row["name"], row["kind"], units[row["unit"]]["crate_hash"]].append(key)
    result = {}
    for export in profile["reexports"]:
        alias = public_name(export)
        _require(alias not in result and alias in aliases and export["chain"]
                 and export["module"].split("::")[0] == units[export["unit"]]["crate_name"],
                 "unexpected or duplicate public alias " + alias)
        # Resolve the promised defining path in the provider's own inventory.
        # The consumer's preferred spelling can itself be another reexport.
        promised, kind = aliases[alias]
        candidates = names[promised, kind, export["provider_hash"]]
        target = export["target"]
        _require(len(candidates) == 1 and target == candidates[0], "wrong public target " + alias)
        row = items[target]
        _require(row["kind"] == export["kind"] or
                 (export["kind"].startswith("Macro(") and row["kind"] == "Fn"),
                 "wrong public kind " + alias)
        result[alias] = dict(binding=export, target=target, expected=candidates[0], path=promised,
                             provider=canonical_digest(row), unit=row["unit"], contract=contracts.get(target))
    _require(result.keys() == aliases.keys(), "missing public alias")
    return result


def _expression(expr):
    """A nonnegative i32 subtraction chain. Every intermediate must fit."""
    _require(expr["type"] == "i32", "unexpected arithmetic type")
    if set(expr) == {"literal", "type"}:
        value = expr["literal"]
        _require(type(value) is int and 0 <= value < 2**31, "out of range literal")
        return value
    _require(set(expr) == {"binary", "left", "right", "type"} and expr["binary"] == "-",
             "unexpected arithmetic")
    result = _expression(expr["left"]) - _expression(expr["right"])
    _require(result >= 0, "negative intermediate")
    return result


def method_claim(row, law):
    observed = row.get("generated")
    _require(observed and row["kind"] == "AssocFn" and row["implements"]
             and not (row["unsafe"] or row["async"] or row["foreign"]) and row["abi"] == "Rust"
             and row["expansion"] and row["expansion"][0]["kind"] == law["macro"],
             "expected a generated trait method " + row["name"])
    if law["kind"] == "variant":
        variants = observed["variants"]
        _require(observed["enum"] == law["enum"] and len(set(variants.values())) == len(variants)
                 and observed["selected"] == variants[law["variant"]], "wrong generated variant")
        return dict(kind="variant", selected=observed["selected"], expected=variants[law["variant"]])
    _require(law["kind"] == "empty" and observed["arity"] == law["arity"]
             and type(observed["arity"]) is int and observed["arity"] >= 0, "wrong receiver arity")
    source = observed["source"]
    body = source["body"]
    _require(len(source["parameters"]) == 1 and set(body) == {"statements", "tail", "type"}
             and body["type"] == "bool" and not body["statements"], "unexpected generated statements")
    expr = body["tail"]
    if set(expr) == {"literal", "type"}:
        _require(expr["type"] == "bool" and expr["literal"] is (observed["arity"] == 0),
                 "wrong generated constant")
    else:
        _require(set(expr) == {"binary", "left", "right", "type"} and expr["binary"] == "=="
                 and expr["type"] == "bool" and _expression(expr["left"]) == observed["arity"]
                 and _expression(expr["right"]) == 0, "wrong generated comparison")
    return dict(kind="empty", expression=expr, arity=observed["arity"])


def origin_plan(profile, aliases, laws, *, contracts, providers, expected=None):
    """Collect every ordered expansion frame. Leave unresolved contexts explicit."""
    units, defs = profile["invocations"], profile["definitions"]
    _require(contracts.keys() <= defs.keys() | profile["declarations"].keys(), "unknown contract target")
    bindings = {k: canonical_digest(value) for k, value in contracts.items()}
    exports = _aliases(profile, aliases, bindings)
    expansions, methods, macros, sites = {}, {}, {}, {}

    def record(provider):
        target = defs[provider]
        if provider not in macros:
            macros[provider] = dict(name=target["name"], unit=target["unit"],
                                    definition=canonical_digest(target), contract=bindings.get(provider))

    for key, row in sorted(defs.items()):
        if row["kind"].startswith("Macro("):
            record(key)
        if not row["expansion"]:
            _require("owner" not in row or key in macros, "omitted expansion " + key)
            continue
        _require(row["owner"]["hir"] and row["owner"]["id"], "missing expanded HIR " + key)
        stack = []
        for frame in row["expansion"]:
            site = frame["site"]
            provider = frame["macro"]
            _require(site and site not in stack and frame["call"]["begin"] and frame["call"]["end"]
                     and sites.setdefault(site, frame) == frame, "inconsistent expansion site " + key)
            stack.append(site)
            if frame["kind"] in providers:
                _require(provider in defs and defs[provider]["name"] == providers[frame["kind"]],
                         "wrong macro provider " + key)
            if provider in defs:
                _require(units[defs[provider]["unit"]]["crate_hash"] == frame["provider_hash"],
                         "wrong macro build " + key)
                record(provider)
        expansions[key] = dict(unit=row["unit"], owner=row["owner"], stack=stack,
                               name=row["name"], definition=canonical_digest(row),
                               contract=bindings.get(key), trait_contract=bindings.get(row["implements"]))
        if row["name"] in laws:
            law = laws[row["name"]]
            if "chain" in law:
                chain = [defs.get(f["macro"], {}).get("name") for f in row["expansion"]]
                _require(chain == law["chain"], "wrong provider chain " + key)
            methods[key] = dict(name=row["name"], law=law, proof=method_claim(row, law))
    _require({m["name"] for m in methods.values()} == laws.keys() and len(methods) == len(laws),
             "missing or ambiguous generated method")
    _require({s["kind"] for s in sites.values()} >= providers.keys(), "missing required provider")
    _require(len(expansions) == sum(unit["expanded"] for unit in profile["counts"].values()),
             "incomplete expansion inventory")
    plan = dict(profile=profile["id"], invocations=canonical_digest(units), aliases=exports, macros=macros,
                expansions=expansions, sites=sites, methods=methods)
    if expected is not None:
        _require(canonical_digest(plan) == canonical_digest(expected), "provider plan differs from replay")
    return plan
