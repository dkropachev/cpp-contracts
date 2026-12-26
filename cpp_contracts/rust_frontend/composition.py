"""Expand pure, local MIR calls without introducing an axiom for a callee."""

from copy import deepcopy

from cpp_contracts.shared.schema import canonical_digest, unit_fingerprint


class _Unresolved(ValueError):
    pass


def _replace(node, parameters, results):
    if isinstance(node, list):
        return [_replace(n, parameters, results) for n in node]
    if not isinstance(node, dict):
        return node
    if node.get("op") == "parameter" and parameters is not None:
        return deepcopy(parameters[node["parameter"]])
    if node.get("op") == "call-result":
        if node["slot"] not in results:
            raise _Unresolved("call result has no dominating call")
        return deepcopy(results[node["slot"]])
    return {k: _replace(v, parameters, results) for k, v in node.items()}


def _check_leaf(unit):
    if (unit["dependencies"] or unit["assumptions"] or unit["extraction_status"] != "extracted"
            or unit["contract"]["status"] != "ready"):
        raise _Unresolved("callee requires an extracted, annotated leaf definition")
    if (unit["source_receipt"]["mutable_parameters"] or unit["source_receipt"]["parameter_projections"]
            or unit["contract"]["modifies"] != [{"op": "empty-footprint"}]
            or any(p["type"]["kind"] not in ("integer", "bool") for p in unit["parameters"])
            or unit["result_type"]["kind"] not in ("integer", "bool")):
        raise _Unresolved("callee needs a checked effect or projection model")
    if any(n["op"] != "literal" or n["value"] is not True for n in unit["contract"]["requires"]):
        raise _Unresolved("callee precondition requires a call-site proof")


def _expand(unit, definitions):
    calls = []
    referenced = set()
    result_type = unit["result_type"]
    budget = 4096

    def visit(node, results, continuation=None):
        nonlocal budget
        budget -= 1
        if budget < 0:
            raise _Unresolved("call expansion exceeds the scalar statement budget")
        op = node["op"]
        if op == "invoke":
            leaf = definitions.get(node["callee"])
            if leaf is None or continuation is not None:
                raise _Unresolved("missing local leaf definition")
            _check_leaf(leaf)
            args = _replace(node["arguments"], None, results)
            if (node["type"] != leaf["result_type"]
                    or [a["type"] for a in args] != [p["type"] for p in leaf["parameters"]]):
                raise _Unresolved("callee signature does not match the MIR call")
            referenced.add(leaf["target_id"])
            calls.append({
                "target_id": leaf["target_id"],
                "unit_fingerprint": leaf["unit_fingerprint"],
                "contract_fingerprint": leaf["freshness"]["contract_fingerprint"],
                "arguments": canonical_digest(args),
                "source": node["source"],
            })
            params = {p["id"]: arg for p, arg in zip(leaf["parameters"], args)}
            body = _replace(leaf["body"], params, {})
            # Each return continues with the value on that path. A discarded
            # value still has to pass every guard on its way to the return.
            return visit(body, results, node)
        if op == "return":
            value = _replace(node["value"], None, results)
            if continuation is not None:
                nested = {**results, continuation["slot"]: value}
                return visit(continuation["then"], nested)
            return _replace(node, None, results)
        if op == "scope":
            stmt, = node["statements"]
            body = visit(stmt, results, continuation)
            if continuation is not None:
                return body
            return {**node, "statements": [body]}
        if op not in ("if", "assert"):
            raise _Unresolved("unsupported control flow at call site")
        expanded = {**node, "type": result_type, "condition": _replace(node["condition"], None, results)}
        for key in ("then", "else"):
            if key in node:
                expanded[key] = visit(node[key], results, continuation)
        return expanded

    body = visit(unit["body"], {})
    if ({dep["target_id"] for dep in unit["dependencies"]} != referenced
            or any(dep["kind"] != "internal" for dep in unit["dependencies"])):
        raise _Unresolved("the compiled call graph does not match the expanded calls")
    # Inlining and argument substitution can duplicate any number of nodes.
    ids = 0

    def number_nodes(node):
        nonlocal ids
        if isinstance(node, dict):
            if "op" in node and "id" in node:
                node["id"] = f"m{ids}"
                ids += 1
            for value in node.values():
                number_nodes(value)
        if isinstance(node, list):
            for value in node:
                number_nodes(value)

    number_nodes(body)
    return body, calls


def expand_local_calls(units):
    definitions = {u["source_receipt"]["def_hash"]: u for u in units}
    for unit in units:
        if unit["extraction_status"] != "extracted" or not unit["dependencies"]:
            continue
        try:
            body, calls = _expand(unit, definitions)
        except _Unresolved as error:
            unit.update(extraction_status="unsupported", closure_status="unsupported",
                        body=None, unsupported_reason=str(error))
        else:
            unit.update(body=body, closure_status="extracted", unsupported_reason=None)
            unit["source_receipt"]["expanded_calls"] = calls
            for dep in unit["dependencies"]:
                dep["status"] = "extracted"
                dep["dependency_fingerprint"] = next(
                    c["unit_fingerprint"] for c in calls if c["target_id"] == dep["target_id"])
            unit["freshness"]["dependency_fingerprint"] = canonical_digest({
                "dependencies": unit["freshness"]["dependency_fingerprint"], "calls": calls,
            })
        unit["freshness"]["ir_fingerprint"] = canonical_digest({
            "raw_mir": unit["freshness"]["ir_fingerprint"], "expanded": unit["body"],
        })
        unit["unit_fingerprint"] = unit_fingerprint(unit)
