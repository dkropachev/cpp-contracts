"""Bind item contracts to concrete calls in a fresh rustc inventory.

No input can specify a target set. The unit of selection is an item, including
all calls to that item across the selected libraries in both Cargo profiles.
"""

from collections import defaultdict
from copy import deepcopy

from ..shared.scalar import check_unit_supported, machine_bits
from ..shared.schema import canonical_digest, unit_fingerprint
from .contracts import typecheck_rust_contract
from .coverage import inventory_workspace, validate_coverage
from .extract import RustExtractionError


def _contract(law, call, width):
    if (type(law) is not dict or set(law) - {"requires", "ensures", "witness"}
            or any(type(clauses) is not list or any(type(c) is not str for c in clauses)
                   for clauses in (law.get("requires", []), law.get("ensures")))):
        raise RustExtractionError("expected a scalar contract with ensures clauses")
    signature = call.get("signature")
    if not signature:
        raise RustExtractionError("unsupported call signature")
    contract = typecheck_rust_contract(
        {"schema_version": 1, "macro_version": "dispatch-1", "requires": law.get("requires", []),
         "ensures": law["ensures"]},
        **signature, source_span=call["source"], pointer_width=width,
    )
    # Require a concrete inhabitant when the domain is restricted. Its
    # membership is a separate checked proposition in the certificate.
    parameters = signature["parameters"]
    witness = law.get("witness", [])
    arity = len(parameters) if law.get("requires") else 0
    if type(witness) is not list or len(witness) != arity:
        raise RustExtractionError("provide one witness per scalar argument for a restricted contract")
    return contract, [machine_bits(value, p["type"]) for value, p in zip(witness, parameters)]


def _target(coverage, profile, unit, call, contract, target):
    symbol = target.get("symbol")
    row = profile["dispatch"][unit].get(symbol)
    definition = profile["definitions"].get(target["definition"])
    if (not row or not definition or definition["unit"] != unit
            or row["definition"] != target["definition"] or row["args"] != target["args"]
            or (definition["implements"] or row["definition"]) != call["item"]):
        raise RustExtractionError("target lacks a matching local implementation")
    if "model" not in row:
        raise RustExtractionError(row["unsupported"])
    if row["calls"]:
        raise RustExtractionError("nested calls need their own checked correspondence")
    if any(row["model"][k] != v for k, v in call["signature"].items()):
        raise RustExtractionError("dispatch target signature mismatch")
    invocation = profile["invocations"][unit]
    model = {
        **row["model"], "target_id": "rustc:" + canonical_digest([unit, symbol]),
        "qualified_name": row["name"], "language": "rust", "profile_id": profile["id"],
        "source": definition["source"], "extraction_status": "extracted",
        "closure_status": "extracted", "unsupported_reason": None, "dependencies": [],
        "assumptions": [], "contract": contract,
        "source_receipt": {
            "language": "rust", "crate_name": invocation["crate_name"], "def_path": row["name"],
            "mir_stage": definition["stage"], "target_triple": invocation["target_triple"],
            "profile_name": profile["id"], "macro_version": "dispatch-1",
            "expansion": definition["expansion"], "symbol": symbol, "args": row["args"],
            "bounds": row["bounds"], "emitted": row["emitted"],
        },
        "freshness": {
            "source_fingerprint": canonical_digest(invocation["inputs"]),
            "dependency_fingerprint": coverage["fingerprint"],
            "ir_fingerprint": canonical_digest(row),
            "contract_fingerprint": contract["contract_fingerprint"],
            "profile_input_fingerprint": canonical_digest(invocation),
            "compiler_fingerprint": canonical_digest(coverage["compiler"]),
            "frontend_fingerprint": coverage["frontend"]["fingerprint"],
        },
    }
    model["parameters"] = [{**p, "source": definition["source"]} for p in model["parameters"]]
    model["unit_fingerprint"] = unit_fingerprint(model)
    check_unit_supported(model)
    return model


def _site(coverage, profile, unit, caller, row, call, law, external):
    key = canonical_digest([coverage["fingerprint"], profile["id"], unit, caller, call, law])
    site = {
        "id": key, "profile": profile["id"], "unit": unit, "caller": caller,
        "caller_name": row["name"], "args": row["args"], "bounds": row["bounds"],
        "call": call, "models": [], "blockers": [],
    }
    if call["kind"] == "open":
        assumption = external.get(key)
        if (type(assumption) is not dict or set(assumption) != {"provider", "contract"}
                or type(assumption["provider"]) is not str or not assumption["provider"].strip()
                or assumption["contract"] != law):
            site["blockers"].append("open dispatch needs an explicit provider contract")
        else:
            site["external"] = assumption
    elif call["kind"] not in {"vtable", "static"} or not call["targets"]:
        site["blockers"].append("unresolved or empty target set")
    try:
        contract, site["witness"] = _contract(law, call, profile["invocations"][unit]["pointer_width"])
        site["contract"] = contract
        for target in call["targets"]:
            site["models"].append(_target(coverage, profile, unit, call, contract, target))
    except ValueError as error:
        site["blockers"].append(str(error))
    return site


def _potential_callers(profile, contracts, found):
    """Find callers transitively, before specialization or inlining."""
    selected = set().union(*found.values())
    reverse = defaultdict(set)
    for key, definition in profile["definitions"].items():
        if definition["name"] in contracts:
            selected.add(key)
        if definition["implements"]:
            # A call to a trait item can reach an override's body.
            reverse[key].add(definition["implements"])
        for edge in definition["uses"]:
            if edge["kind"] in {"call", "function-item", "nested-body"}:
                reverse[edge["target"]].add(key)
                if edge["detail"] in contracts:
                    selected.add(edge["target"])
    selected.update(key for key, row in profile["definitions"].items() if row["implements"] in selected)
    pending = list(selected)
    callers = set()
    while pending:
        new = reverse[pending.pop()] - callers
        callers.update(new)
        pending.extend(new)
    return callers


def _missing_bodies(profile):
    """Cross-check actual emissions and pre-inline callees against captured MIR.

    A workspace generic may be defined in one crate but instantiated in
    another. Neither a matching definition nor a different monomorphization
    is a substitute for the body at the concrete substitution.
    """
    tables = profile["dispatch"]
    expected = {}
    for row in profile["instances"].values():
        if row["kind"] == "function" and row["definition"] in profile["definitions"]:
            expected[row["unit"], row["symbol"]] = row
    for unit, instances in tables.items():
        for symbol, row in instances.items():
            expected.setdefault((unit, symbol), row)
            for call in row.get("calls", []):
                for target in call["targets"]:
                    if "symbol" in target and target["definition"] in profile["definitions"]:
                        expected.setdefault((unit, target["symbol"]), target)

    # A nested body or reified function can disappear entirely during
    # optimization. Keep its unresolved source edge even without a symbol.
    known = {row["definition"] for row in expected.values()}
    for unit, instances in tables.items():
        for definition in sorted({row["definition"] for row in instances.values()}):
            source = profile["definitions"].get(definition)
            if not source:
                continue
            called = {e["target"] for e in source["uses"] if e["kind"] == "call"}
            for edge in source["uses"]:
                key = edge["target"]
                if (edge["kind"] in {"nested-body", "function-item"} and key not in called
                        and key not in known and key in profile["definitions"]):
                    target = profile["definitions"][key]
                    yield unit, key, {"definition": key, "name": target["name"], "args": ""}, (
                        f"unmaterialized {edge['kind']} from {source['name']}")

    for (unit, symbol), instance in sorted(expected.items()):
        row = tables[unit].get(symbol)
        if row and all(instance[key] == row[key] for key in ("definition", "args")):
            if "calls" in row:
                continue
            reason = row["unsupported"]
        else:
            reason = "missing specialized MIR"
        yield unit, symbol, instance, reason


def derive_dispatch(manifest_path, *, contracts, external=None, **selection):
    """Capture source evidence without assigning any proof outcomes."""
    if type(contracts) is not dict or not contracts:
        raise RustExtractionError("select at least one item contract")
    if any(type(name) is not str or not name for name in contracts):
        raise RustExtractionError("expected qualified item names")
    if external is not None and type(external) is not dict:
        raise RustExtractionError("expected external contracts indexed by site")
    coverage = inventory_workspace(manifest_path, dispatch=True, **selection)
    validate_coverage(coverage)
    sites, blockers, unexamined = [], [], []
    external = {} if external is None else external
    for profile in coverage["profiles"]:
        found = defaultdict(set)
        for unit, instances in sorted(profile["dispatch"].items()):
            for symbol, row in sorted(instances.items()):
                for call in row.get("calls", []):
                    name = call.get("name")
                    if name not in contracts:
                        if call["kind"] in {"indirect", "unresolved", "open"}:
                            unexamined.append([profile["id"], unit, symbol, call["block"], call["kind"]])
                        continue
                    found[name].add(call["item"])
                    sites.append(_site(coverage, profile, unit, symbol, row, call, contracts[name], external))
        callers = _potential_callers(profile, contracts, found)
        for unit, symbol, instance, reason in _missing_bodies(profile):
            unexamined.append([profile["id"], unit, symbol, reason])
            if instance["definition"] in callers:
                blockers.append(f"{profile['id']}: {reason} for possible caller "
                                f"{instance['name']}{instance['args']} in {unit} ({symbol})")
        for name in contracts:
            if len(found[name]) != 1:
                blockers.append(f"{profile['id']}: missing or ambiguous calls to {name}")
    if set(external) - {s["id"] for s in sites if "external" in s}:
        blockers.append("stale, mismatched or unused external contract")
    return {
        "coverage": coverage, "contracts": deepcopy(contracts), "external": deepcopy(external),
        "sites": sites, "blockers": blockers, "unexamined": unexamined,
    }
