"""External function identities and scoped, total, effect-free provider assumptions."""

from collections import defaultdict
import re

from ..shared.schema import canonical_digest
from .extract import RustExtractionError


def _require(ok, reason):
    if not ok:
        raise RustExtractionError(reason)


def external_index(profile):
    """Keep every occurrence, including address-taking and emitted copies.

    The handoff graph coalesces edges with equal display names. A boundary
    can only be checked if all of its original uses have compatible proofs.
    """
    definitions = profile["definitions"]
    groups, uses = {}, defaultdict(list)
    providers = profile["providers"]
    fingerprints = {(unit, key): canonical_digest(provider) for unit, records in providers.items()
                    for key, provider in records.items()}

    def add(owner, unit, kind, name, target, identity, position):
        key = identity["provider"]
        _require(int(target.split("-")[0], 16) == int(key, 16) and key in providers[unit],
                 "different provider for " + name)
        group = dict(profile=profile["id"], unit=unit, target=target, name=name,
                     artifact=fingerprints[unit, key], **identity)
        # A generic parameter index only has meaning in its defining body.
        if "#" in identity["substitution"] or "signature" not in identity:
            group["context"] = owner
        digest = canonical_digest(group)
        groups[digest] = group
        uses[owner, kind, name].append(dict(group=digest, position=position))

    for owner, row in definitions.items():
        unit = row["unit"]
        expected = {(u["kind"], u["detail"], u["target"]) for u in row["uses"]
                    if u["kind"] in {"call", "function-item"} and u["target"] not in definitions}
        seen, sites = set(), set()
        for i, call in enumerate(row["boundaries"]["calls"]):
            if "target" not in call or call["target"] in definitions:
                continue
            site = call["body"], call["block"]
            _require(site not in sites, "duplicate call block " + owner)
            sites.add(site)
            external = call["external"]
            for kind in ("call", "function-item") if external["literal"] else ("call",):
                add(owner, unit, kind, call["name"], call["target"], external["identity"], i)
                seen.add((kind, call["name"], call["target"]))
        for i, item in enumerate(row["boundaries"]["references"]):
            if item["target"] in definitions:
                continue
            # A negative position addresses the separate references array.
            add(owner, unit, "function-item", item["name"], item["target"], item["identity"], -1 - i)
            seen.add(("function-item", item["name"], item["target"]))
        _require(seen == expected, "missing external occurrence " + owner)

    for owner, row in profile["instances"].items():
        if row["kind"] == "function" and row["definition"] not in definitions:
            _require(row["args"] == row["external"]["substitution"], "different emitted substitution")
            add(owner, row["unit"], "function", row["name"], row["definition"], row["external"], None)
    return groups, dict(uses)


def _scope(providers, contract):
    scope = contract["scope"]
    matches = [(key, record) for key, record in providers.items()
               if all(record.get(k) == v for k, v in scope.items())]
    _require({"crate", "package_id", "features"} <= scope.keys() and scope["package_id"]
             and ("rust_sources" in scope or "crate_hash" in scope) and len(matches) == 1,
             "missing or substituted provider " + scope["crate"])
    key, provider = matches[0]
    _require(provider["files"] and all(re.fullmatch("[0-9a-f]{64}", v) for v in provider["files"].values()),
             "missing provider artifact")
    return dict(provider=key, artifact=canonical_digest(provider))


def _instantiate(providers, summaries, name, args, active, premises):
    """Expand a finite call tree of trusted equations, checking every intermediate sort."""
    _require(name in summaries and name not in active, "missing or recursive external premise " + name)
    law = summaries[name]
    _require(law["progress"] == "finite" and law["writes"] == [] and law["errors"] == []
             and law["panic"] is False and law["unwind"] is False,
             "insufficient external guarantee " + name)
    _require([a["type"] for a in args] == law["inputs"], "wrong external arguments " + name)
    premises[name] = dict(**_scope(providers, law), contract=canonical_digest(law))

    def value(term):
        if type(term) is int:
            _require(0 <= term < len(args), "missing argument")
            return args[term]
        values = [value(child) for child in term["args"]]
        if "call" in term:
            return _instantiate(providers, summaries, term["call"], values, active | {name}, premises)
        _require(term["op"] and term["type"], "missing result constructor")
        return dict(type=term["type"], op=term["op"], args=values)

    output = value(law["expression"])
    _require(output["type"] == law["result"], "wrong external result " + name)
    return output


def check_site(profile, owner, index, requirement, summaries):
    """The antecedent is a reached, well-typed invocation with valid operands."""
    row = profile["definitions"][owner]
    call = row["boundaries"]["calls"][index]
    external = call["external"]
    identity = external["identity"]
    unit = row["unit"]
    name = requirement["summary"]
    _require(name in summaries, "missing external premise " + name)
    law = summaries[name]
    _require(call["name"] == law["name"] and call["target"] not in profile["definitions"]
             and call["crate"] == law["scope"]["crate"] and call["abi"] == "Rust"
             and not any(call[k] for k in ("unsafe", "ffi", "foreign"))
             and identity["signature"] == law["signature"] and identity["substitution"] == law["substitution"]
             and law["targets"].get(call["target"]) == identity["type_id"] and identity["type_id"]
             and external["literal"] and not external.get("tail")
             and external["result"] == law["result"], "different external signature or target " + name)
    _require(type(external["normal"]) is int and external["normal"] >= 0
             and re.fullmatch(r"_[0-9]+", external["destination"])
             and re.fullmatch(r"Continue|Unreachable|Cleanup\(bb[0-9]+\)", external["unwind"]),
             "unsupported destination or continuation " + name)
    args = []
    for i, operand in enumerate(external["inputs"]):
        _require(re.fullmatch(r"(move|copy) _[0-9]+|const [0-9]+_u64", operand["value"]),
                 "unmodelled argument " + name)
        if operand["value"].startswith("const "):
            _require(operand["type"] == "u64" and int(operand["value"][6:-4]) < 1 << 64,
                     "invalid constant operand " + name)
        args.append(dict(type=operand["type"], arg=i))
    premises = {}
    result = _instantiate(profile["providers"][unit], summaries, name, args, set(), premises)
    _require(premises[name]["provider"] == identity["provider"]
             and int(call["target"].split("-")[0], 16) == int(identity["provider"], 16),
             "substituted external target " + name)
    _require(sorted(premises) == requirement["premises"], "different provider closure " + name)
    _require(result == requirement["result"], "different caller postcondition " + name)
    return dict(unit=unit, definition=canonical_digest(row), site=call, summary=name, premises=premises,
                result=result, expected=requirement["result"])


def external_plan(profile, requirements, summaries):
    """Every selected use must satisfy its independent caller requirement."""
    claims, found = {}, set()
    for owner, row in profile["definitions"].items():
        for i, call in enumerate(row["boundaries"]["calls"]):
            if call.get("target") and call["target"] not in profile["definitions"]:
                key = call["name"], call["external"]["identity"]["substitution"]
                if key in requirements:
                    claims[f"{owner}:{i}"] = check_site(profile, owner, i, requirements[key], summaries)
                    found.add(key)
    _require(found and found == requirements.keys(), "missing selected external call")
    return dict(profile=profile["id"], invocations=canonical_digest(profile["invocations"]),
                claims=claims, assumptions=summaries)
