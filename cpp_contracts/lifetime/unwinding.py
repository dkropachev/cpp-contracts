"""Exception-unwinding and noexcept boundary edges in lifetime IR.

Builds, validates, and checks explicit control-flow / unwinding edges so
destructor cleanup, intrusive-hook cleanup, partial-construction rollback,
handler exception-type matching, double-exception termination, and noexcept
boundaries on throwing paths are checked directly against source contracts.
"""

import copy

from cpp_contracts.inventory import canonical_identity
from cpp_contracts.inventory.extract import digest
from cpp_contracts.ir.schema import IRError, _source

from .schema import NodeRule

OPERATION = "unwinding-boundary"
EDGE_KINDS = frozenset({
    "normal",
    "unwind",
    "cleanup-unwind",
    "partial-construct-rollback",
    "double-exception-terminate",
    "noexcept-terminate",
    "catch-handle",
})

# Matches CXCursor_ExceptionSpecificationKind in clang-c/Index.h (Clang 22.1.8).
EXCEPTION_SPEC_KINDS = {
    0: "none",
    1: "dynamic-none",
    2: "dynamic",
    3: "ms-any",
    4: "basic-noexcept",
    5: "computed-noexcept",
    6: "unevaluated",
    7: "uninstantiated",
    8: "unparsed",
    9: "nothrow",
}


def _callee_may_throw(target_id, functions_by_id):
    fn = (functions_by_id or {}).get(target_id)
    if fn is None:
        return True  # Conservative: unknown/unproved callee may throw.
    if fn.get("noexcept") is True:
        return False
    return True


def _node_throwing_info(node, functions_by_id):
    """Return `(reason, thrown_type)` if node may throw, else `None`.

    `thrown_type` is an exact IR type dict for `throw`/`allocate`, or `None`
    when the exception type is unknown/polymorphic (calls and dispatches).
    """
    op = node.get("op")
    if op == "throw":
        return "source-throw", copy.deepcopy(node.get("exception_type"))
    if op == "allocate" and "std::bad_alloc" in node.get("outcomes", []):
        return "allocation-bad-alloc", {"kind": "external-exception", "cpp": "std::bad_alloc"}
    if op == "call":
        if _callee_may_throw(node["target"], functions_by_id):
            return "callee-may-throw", None
    if op in {"virtual-dispatch-call", "callback-dispatch-call"}:
        contract = node.get("contract")
        if contract is None or not contract.get("noexcept", False):
            return "dispatch-may-throw", None
    return None


def _cleanup_may_throw(cleanup_node, functions_by_id):
    if cleanup_node is None:
        return False
    op = cleanup_node.get("op")
    if op == "destroy":
        inv = cleanup_node.get("invocation")
        if inv is None:
            return False  # Authoritative trivial destructor cannot throw.
        return _callee_may_throw(inv["target"], functions_by_id)
    if op == "intrusive-hook-destroy":
        return False
    return False


def _cleanup_descriptor(cleanup_node, kind, owner_id):
    return {
        "cleanup_node": cleanup_node["id"],
        "kind": kind,
        "owner": owner_id,
        "op": cleanup_node["op"],
        "source": copy.deepcopy(cleanup_node["source"]),
    }


def extract_unwinding_graph(function, *, functions_by_id=None):
    """Derive the complete exception-unwinding and noexcept boundary edge graph from lifetime IR."""
    body = function.get("body")
    if body is None:
        raise IRError("cannot extract unwinding graph from function without body")
    functions_by_id = functions_by_id or {}
    noexcept_fn = bool(function.get("noexcept", False))
    edges = []
    seen_edge_keys = set()
    throwing_sites_by_id = {}
    throwing_site_order = []
    required_cleanups_by_site = {}
    edge_counter = [0]
    hook_modes = {}

    def add_edge(kind, src, dst, *, source=None, reason=None, cleanup=None):
        key = (kind, src, dst)
        if key in seen_edge_keys:
            return None
        seen_edge_keys.add(key)
        edge_counter[0] += 1
        edge = {
            "id": f"{function['id']}/edge/{edge_counter[0]}",
            "kind": kind,
            "from": src,
            "to": dst,
            "source": copy.deepcopy(source) if source is not None else None,
            "reason": reason,
            "cleanup": copy.deepcopy(cleanup) if cleanup is not None else None,
        }
        edges.append(edge)
        return edge

    def emit_unwind_chain(throw_node_id, throw_source, reason, thrown_type, scope_stack, handler_stack, linked_hooks):
        safe_linked = sorted(h for h in linked_hooks if hook_modes.get(h, "safe-link") == "safe-link")
        if throw_node_id in throwing_sites_by_id:
            existing = throwing_sites_by_id[throw_node_id]
            merged = sorted(set(existing["linked_safe_hooks"]) | set(safe_linked))
            existing["linked_safe_hooks"] = merged
        else:
            site = {
                "node": throw_node_id,
                "reason": reason,
                "thrown_type": copy.deepcopy(thrown_type),
                "source": copy.deepcopy(throw_source),
                "linked_safe_hooks": safe_linked,
            }
            throwing_sites_by_id[throw_node_id] = site
            throwing_site_order.append(throw_node_id)

        current = throw_node_id
        emitted_depth = len(scope_stack)
        required_cleanups = []

        def unwind_down_to(target_depth):
            nonlocal current, emitted_depth
            while emitted_depth > target_depth:
                emitted_depth -= 1
                frame = scope_stack[emitted_depth]
                for entry in reversed(frame["cleanups"]):
                    desc = entry["descriptor"]
                    required_cleanups.append(desc)
                    edge_kind = ("partial-construct-rollback" if entry["kind"] == "constructor-subobject"
                                 else "cleanup-unwind")
                    add_edge(edge_kind, current, desc["cleanup_node"],
                             source=desc["source"], reason=reason, cleanup=desc)
                    if _cleanup_may_throw(entry["node"], functions_by_id):
                        add_edge("double-exception-terminate", desc["cleanup_node"], "exit:terminate",
                                 source=desc["source"], reason="throwing-cleanup-during-unwinding", cleanup=desc)
                    current = desc["cleanup_node"]

        definitely_caught = False
        for try_entry in reversed(handler_stack):
            unwind_down_to(try_entry["scope_depth"])
            for handler in try_entry["handlers"]:
                h_type = handler["exception_type"]
                if h_type is None:
                    # catch(...) definitely catches any exception.
                    add_edge("catch-handle", current, handler["id"],
                             source=handler["source"], reason=reason)
                    try_entry["thrown_hooks"].update(linked_hooks)
                    definitely_caught = True
                    break
                if thrown_type is not None:
                    if h_type == thrown_type:
                        add_edge("catch-handle", current, handler["id"],
                                 source=handler["source"], reason=reason)
                        try_entry["thrown_hooks"].update(linked_hooks)
                        definitely_caught = True
                        break
                    # Known thrown type does not match this typed handler; try next handler.
                    continue
                # Unknown/polymorphic thrown type: handler may catch, but cannot definitely stop unwinding.
                add_edge("catch-handle", current, handler["id"],
                         source=handler["source"], reason=reason)
                try_entry["thrown_hooks"].update(linked_hooks)
            if definitely_caught:
                break

        if not definitely_caught:
            unwind_down_to(0)
            if noexcept_fn:
                add_edge("noexcept-terminate", current, "exit:terminate",
                         source=throw_source, reason="uncaught-exception-at-noexcept-boundary")
            else:
                add_edge("unwind", current, "exit:exception",
                         source=throw_source, reason=reason)

        if throw_node_id not in required_cleanups_by_site:
            required_cleanups_by_site[throw_node_id] = required_cleanups

    def scan_expression(node, scope_stack, handler_stack, linked_hooks):
        if not isinstance(node, dict) or "op" not in node:
            return
        op = node["op"]
        for key, value in node.items():
            if key in {"source", "type", "cleanup", "contract", "unresolved_assumptions", "receipt", "descriptor"}:
                continue
            if isinstance(value, dict) and "op" in value:
                scan_expression(value, scope_stack, handler_stack, linked_hooks)
            elif isinstance(value, list):
                for item in value:
                    if isinstance(item, dict) and "op" in item:
                        scan_expression(item, scope_stack, handler_stack, linked_hooks)
        info = _node_throwing_info(node, functions_by_id)
        if info is not None:
            reason, thrown_type = info
            emit_unwind_chain(node["id"], node["source"], reason, thrown_type,
                              scope_stack, handler_stack, linked_hooks)
        if op == "materialize-record" and scope_stack:
            desc = _cleanup_descriptor(node["cleanup"], "temporary", node["variable"]["id"])
            scope_stack[-1]["cleanups"].append({"kind": "temporary", "node": node["cleanup"], "descriptor": desc})

    def scan_statement(node, scope_stack, handler_stack, linked_hooks):
        if node is None:
            return
        if isinstance(node, list):
            for child in node:
                scan_statement(child, scope_stack, handler_stack, linked_hooks)
            return
        op = node["op"]
        if op in {"defaulted-body", "nrvo-body", "native-lifecycle-body",
                  "borrowed-entry-boundary", "template-specialization-boundary", OPERATION}:
            scan_statement(node["body"], scope_stack, handler_stack, linked_hooks)
            return
        if op == "constructor-body":
            frame = {"kind": "constructor", "cleanups": []}
            scope_stack.append(frame)
            cleanups_by_usr = {orig["field_usr"]: cl for cl, orig in zip(node["cleanups"], node["cleanup_origins"])}
            body_stmts = node["body"]["statements"] if node["body"]["op"] == "scope" else [node["body"]]
            for stmt in body_stmts:
                if isinstance(stmt, dict) and stmt["op"] == "construct-subobject":
                    scan_expression(stmt["invocation"], scope_stack, handler_stack, linked_hooks)
                    fusr = stmt["receiver"]["field_usr"]
                    cl = cleanups_by_usr.get(fusr)
                    if cl is not None:
                        desc = _cleanup_descriptor(cl, "constructor-subobject", fusr)
                        frame["cleanups"].append({"kind": "constructor-subobject", "node": cl, "descriptor": desc})
                else:
                    scan_statement(stmt, scope_stack, handler_stack, linked_hooks)
            scope_stack.pop()
            return
        if op == "destructor-body":
            frame = {"kind": "destructor", "cleanups": []}
            for cl, orig in zip(reversed(node["cleanups"]), reversed(node["cleanup_origins"])):
                desc = _cleanup_descriptor(cl, "destructor-subobject", orig["field_usr"])
                frame["cleanups"].append({"kind": "destructor-subobject", "node": cl, "descriptor": desc})
            scope_stack.append(frame)
            scan_statement(node["body"], scope_stack, handler_stack, linked_hooks)
            scope_stack.pop()
            return
        if op == "scope":
            frame = {"kind": "scope", "cleanups": []}
            scope_stack.append(frame)
            for stmt in node["statements"]:
                scan_statement(stmt, scope_stack, handler_stack, linked_hooks)
            scope_stack.pop()
            return
        if op == "full-expression":
            frame = {"kind": "full-expression", "cleanups": []}
            scope_stack.append(frame)
            scan_statement(node["body"], scope_stack, handler_stack, linked_hooks)
            scope_stack.pop()
            return
        if op == "try":
            handlers = node.get("handlers", [])
            entry_hooks = set(linked_hooks)
            try_entry = None
            if handlers:
                try_entry = {
                    "handlers": [
                        {"id": h["id"], "exception_type": copy.deepcopy(h.get("exception_type")),
                         "source": h["source"]}
                        for h in handlers
                    ],
                    "scope_depth": len(scope_stack),
                    "thrown_hooks": set(),
                }
                handler_stack.append(try_entry)
            try:
                body_hooks = set(entry_hooks)
                scan_statement(node["body"], scope_stack, handler_stack, body_hooks)
            finally:
                if handlers:
                    handler_stack.pop()
            merged_hooks = set(body_hooks)
            # Handlers may be entered from any throwing point inside the try body (including hooks
            # linked before a throw and unlinked later on the normal path).
            thrown_hooks = try_entry["thrown_hooks"] if try_entry is not None else set()
            handler_entry = entry_hooks | body_hooks | thrown_hooks
            for handler in handlers:
                h_hooks = set(handler_entry)
                scan_statement(handler["body"], scope_stack, handler_stack, h_hooks)
                merged_hooks |= h_hooks
            linked_hooks.clear()
            linked_hooks.update(merged_hooks)
            return
        if op == "if":
            scan_expression(node["condition"], scope_stack, handler_stack, linked_hooks)
            then_hooks = set(linked_hooks)
            scan_statement(node["then"], scope_stack, handler_stack, then_hooks)
            else_hooks = set(linked_hooks)
            if node.get("else") is not None:
                scan_statement(node["else"], scope_stack, handler_stack, else_hooks)
            # Conservative union of may-linked hooks across branches.
            linked_hooks.clear()
            linked_hooks.update(then_hooks | else_hooks)
            return
        if op == "while":
            # True monotone fixed point over may-linked hooks across arbitrary loop iterations.
            while True:
                before = set(linked_hooks)
                scan_expression(node["condition"], scope_stack, handler_stack, linked_hooks)
                iter_hooks = set(linked_hooks)
                loop_frame = {"kind": "loop-iteration", "cleanups": []}
                scope_stack.append(loop_frame)
                try:
                    scan_statement(node["body"], scope_stack, handler_stack, iter_hooks)
                finally:
                    scope_stack.pop()
                linked_hooks.update(iter_hooks)
                if linked_hooks == before:
                    break
            return
        if op == "construct":
            scan_expression(node["invocation"], scope_stack, handler_stack, linked_hooks)
            if scope_stack:
                desc = _cleanup_descriptor(node["cleanup"], "automatic-record", node["variable"]["id"])
                scope_stack[-1]["cleanups"].append({"kind": "automatic-record", "node": node["cleanup"], "descriptor": desc})
            return
        if op == "declare":
            if node.get("initializer") is not None:
                scan_expression(node["initializer"], scope_stack, handler_stack, linked_hooks)
            return
        if op == "initialize-field":
            if node.get("value") is not None:
                scan_expression(node["value"], scope_stack, handler_stack, linked_hooks)
            return
        if op == "evaluate":
            scan_expression(node["expression"], scope_stack, handler_stack, linked_hooks)
            return
        if op == "return":
            if node.get("value") is not None:
                scan_expression(node["value"], scope_stack, handler_stack, linked_hooks)
            add_edge("normal", node["id"], "exit:normal", source=node["source"], reason="return")
            return
        if op in {"record-return", "nrvo-return"}:
            init = node.get("initializer", node.get("copy"))
            if init is not None:
                scan_expression(init, scope_stack, handler_stack, linked_hooks)
            add_edge("normal", node["id"], "exit:normal", source=node["source"], reason=op)
            return
        if op == "intrusive-hook-init":
            hook_modes[node["hook"]] = node["link_mode"]
            return
        if op == "intrusive-link":
            linked_hooks.add(node["hook"])
            return
        if op == "intrusive-unlink":
            linked_hooks.discard(node["hook"])
            return
        if op == "intrusive-hook-move":
            if node["src"] in linked_hooks:
                linked_hooks.discard(node["src"])
                linked_hooks.add(node["dst"])
            return
        if op == "intrusive-hook-destroy":
            linked_hooks.discard(node["hook"])
            return
        for key in ("initializer", "value"):
            child = node.get(key)
            if isinstance(child, dict) and "op" in child:
                scan_expression(child, scope_stack, handler_stack, linked_hooks)

    scan_statement(body, [], [], set())
    if not any(e["kind"] == "normal" for e in edges):
        add_edge("normal", body["id"], "exit:normal", source=body["source"], reason="fallthrough")

    throwing_sites = [throwing_sites_by_id[nid] for nid in throwing_site_order]
    graph = {
        "schema_version": 1,
        "kind": "lifetime-unwinding-graph",
        "function_id": function["id"],
        "noexcept": noexcept_fn,
        "throwing_sites": throwing_sites,
        "required_cleanups_by_site": required_cleanups_by_site,
        "edges": edges,
    }
    return {**graph, "fingerprint": digest(graph)}


def validate_unwinding_graph(graph, *, function=None):
    """Structurally validate an unwinding graph and its noexcept boundary consistency."""
    keys = {
        "schema_version", "kind", "function_id", "noexcept",
        "throwing_sites", "required_cleanups_by_site", "edges", "fingerprint",
    }
    if (not isinstance(graph, dict) or set(graph) != keys
            or type(graph["schema_version"]) is not int or graph["schema_version"] != 1
            or graph["kind"] != "lifetime-unwinding-graph"
            or not isinstance(graph["function_id"], str) or not graph["function_id"]
            or type(graph["noexcept"]) is not bool
            or not isinstance(graph["throwing_sites"], list)
            or not isinstance(graph["required_cleanups_by_site"], dict)
            or not isinstance(graph["edges"], list)):
        raise IRError("invalid lifetime unwinding graph envelope")
    expected_fp = digest({k: v for k, v in graph.items() if k != "fingerprint"})
    if graph["fingerprint"] != expected_fp:
        raise IRError("lifetime unwinding graph fingerprint mismatch")
    if function is not None:
        if graph["function_id"] != function["id"] or graph["noexcept"] != bool(function.get("noexcept", False)):
            raise IRError("unwinding graph differs from owning function identity or noexcept specification")
    seen_ids = set()
    for edge in graph["edges"]:
        if (not isinstance(edge, dict)
                or set(edge) != {"id", "kind", "from", "to", "source", "reason", "cleanup"}
                or not isinstance(edge["id"], str) or not edge["id"] or edge["id"] in seen_ids
                or edge["kind"] not in EDGE_KINDS
                or not isinstance(edge["from"], str) or not edge["from"]
                or not isinstance(edge["to"], str) or not edge["to"]):
            raise IRError("invalid unwinding edge descriptor")
        seen_ids.add(edge["id"])
        if edge["source"] is not None:
            _source(edge["source"])
        if graph["noexcept"] and edge["kind"] == "unwind" and edge["to"] == "exit:exception":
            raise IRError("noexcept function cannot have an escaping unwind edge to exit:exception")
    return graph


def check_unwinding_obligations(function, *, functions_by_id=None, graph=None, contract=None):
    """Verify destructor cleanup, intrusive hooks, and all unwinding/noexcept edges along every throwing path.

    Compares the supplied (or extracted) unwinding graph against the authoritative
    source-derived unwinding graph so any dropped cleanup edge, missing rollback,
    dropped double-exception-terminate / noexcept-terminate / catch-handle /
    escaping unwind edge, dangling intrusive hook, or violated noexcept contract
    fails closed.
    """
    expected = extract_unwinding_graph(function, functions_by_id=functions_by_id)
    actual = expected if graph is None else validate_unwinding_graph(graph, function=function)
    violations = []

    actual_edge_keys = {(edge["kind"], edge["from"], edge["to"]) for edge in actual["edges"]}
    expected_edge_keys = {(edge["kind"], edge["from"], edge["to"]) for edge in expected["edges"]}

    # 1. Verify every throwing site's required cleanup chain edge-by-edge (without greedy traversal
    #    that could cross into a different throwing site's outer cleanup chain).
    for site in expected["throwing_sites"]:
        site_id = site["node"]
        required_cleanups = expected["required_cleanups_by_site"].get(site_id, [])
        observed_cleanups = []
        missing_cleanups = []
        prev = site_id
        for cleanup in required_cleanups:
            exp_kind = ("partial-construct-rollback" if cleanup["kind"] == "constructor-subobject"
                        else "cleanup-unwind")
            cid = cleanup["cleanup_node"]
            if (exp_kind, prev, cid) in actual_edge_keys:
                observed_cleanups.append(cid)
            else:
                missing_cleanups.append(cid)
            prev = cid
        expected_ids = [c["cleanup_node"] for c in required_cleanups]
        if missing_cleanups:
            violations.append({
                "kind": "dropped-cleanup-on-unwind",
                "throwing_node": site_id,
                "source": site["source"],
                "expected_cleanups": expected_ids,
                "observed_cleanups": observed_cleanups,
                "missing_cleanups": missing_cleanups,
                "reason": "required destructor/rollback cleanup missing or reordered on throwing path",
            })

        # 2. Check dangling safe-link intrusive hooks on throwing path without cleanup.
        if site["linked_safe_hooks"]:
            cleaned_owners = {c["owner"] for c in required_cleanups if c["cleanup_node"] in observed_cleanups}
            uncleaned_hooks = [h for h in site["linked_safe_hooks"] if h not in cleaned_owners]
            if uncleaned_hooks:
                violations.append({
                    "kind": "dangling-intrusive-hook-on-unwind",
                    "throwing_node": site_id,
                    "source": site["source"],
                    "hooks": uncleaned_hooks,
                    "reason": "linked safe-link intrusive hook lacks unlink cleanup along throwing path",
                })

    # Reject any unexpected/spurious cleanup edges in actual not present in expected.
    for edge in actual["edges"]:
        if edge["kind"] in {"cleanup-unwind", "partial-construct-rollback"}:
            key = (edge["kind"], edge["from"], edge["to"])
            if key not in expected_edge_keys:
                violations.append({
                    "kind": "unexpected-cleanup-on-unwind",
                    "edge": edge["id"],
                    "from": edge["from"],
                    "to": edge["to"],
                    "source": edge["source"],
                    "reason": "unexpected or reordered cleanup edge in unwinding graph",
                })

    # 3. Verify EVERY required non-normal unwinding/termination/handler edge in expected exists in actual.
    edge_violation_kinds = {
        "double-exception-terminate": ("dropped-double-exception-terminate-edge",
                                       "required double-exception-terminate edge missing from unwinding graph"),
        "noexcept-terminate": ("missing-noexcept-terminate-boundary",
                               "required noexcept-terminate boundary edge missing from unwinding graph"),
        "catch-handle": ("dropped-catch-handle-edge",
                         "required catch-handle edge missing from unwinding graph"),
        "unwind": ("dropped-escaping-unwind-edge",
                   "required escaping unwind edge missing from unwinding graph"),
    }
    for exp_edge in expected["edges"]:
        kind = exp_edge["kind"]
        if kind not in edge_violation_kinds:
            continue
        key = (kind, exp_edge["from"], exp_edge["to"])
        if key not in actual_edge_keys:
            vkind, vreason = edge_violation_kinds[kind]
            violations.append({
                "kind": vkind,
                "expected_edge": exp_edge["id"],
                "from": exp_edge["from"],
                "to": exp_edge["to"],
                "source": exp_edge["source"],
                "reason": vreason,
            })

    # 4. Check source contract constraints on noexcept termination / throwing.
    noexcept_terminates = [e for e in actual["edges"] if e["kind"] == "noexcept-terminate"]
    double_terminates = [e for e in actual["edges"] if e["kind"] == "double-exception-terminate"]
    escaping_unwinds = [e for e in actual["edges"] if e["kind"] == "unwind" and e["to"] == "exit:exception"]

    if contract:
        if contract.get("no_terminate") is True and (noexcept_terminates or double_terminates):
            violations.append({
                "kind": "noexcept-terminate-contract-violation",
                "edges": [e["id"] for e in (*noexcept_terminates, *double_terminates)],
                "reason": "contract forbids termination, but throwing path reaches noexcept or double-exception terminate edge",
            })
        if contract.get("throws") is False and escaping_unwinds:
            violations.append({
                "kind": "throws-false-contract-violation",
                "edges": [e["id"] for e in escaping_unwinds],
                "reason": "contract declares throws=False, but unwinding edge escapes function",
            })

    status = "violated" if violations else "checked"
    result = {
        "schema_version": 1,
        "kind": "unwinding-obligation-check",
        "function_id": function["id"],
        "noexcept": actual["noexcept"],
        "status": status,
        "throwing_site_count": len(expected["throwing_sites"]),
        "noexcept_terminate_edges": [e["id"] for e in noexcept_terminates],
        "double_exception_terminate_edges": [e["id"] for e in double_terminates],
        "escaping_unwind_edges": [e["id"] for e in escaping_unwinds],
        "violations": violations,
        "graph_fingerprint": actual["fingerprint"],
    }
    return {**result, "fingerprint": digest(result)}


def validate_node(node, *, function=None, **_):
    validate_unwinding_graph(node["graph"], function=function)


UNWINDING_NODE_RULE = NodeRule(
    OPERATION,
    frozenset({"body", "graph"}),
    {"body": "statement"},
    frozenset({"statement"}),
    validate_node,
)


# ---- Real Clang AST capture for exception specifications and throwing/try-catch constructs ----

def capture_exception_boundaries(clang, tu, source):
    """Capture noexcept specifications, throw sites, and try/catch blocks from a live Clang TU."""
    functions = []

    def scan_throws(cursor, throws, tries):
        kind = clang.kind(cursor)
        if kind == "CXXThrowExpr":
            throws.append({"source": source.extent(clang, cursor), "rethrow": len(clang.children(cursor)) == 0})
        elif kind == "CXXTryStmt":
            tries.append({"source": source.extent(clang, cursor),
                          "handlers": sum(1 for ch in clang.children(cursor) if clang.kind(ch) == "CXXCatchStmt")})
        for ch in clang.children(cursor):
            scan_throws(ch, throws, tries)

    def visit(cursor):
        kind = clang.kind(cursor)
        loc = source.location(clang.location(clang.getCursorLocation(cursor)))
        in_scope = bool(loc["file"]) and not source.exclusion(loc["file"])
        if in_scope and kind in {"FunctionDecl", "CXXMethod", "CXXConstructor", "CXXDestructor", "CXXConversion"}:
            if clang.isCursorDefinition(cursor):
                spec_code = int(clang.getCursorExceptionSpecificationType(cursor))
                spec_name = EXCEPTION_SPEC_KINDS.get(spec_code, "unknown")
                raw_spelling = clang.string(clang.getTypeSpelling(clang.getCursorType(cursor)))
                type_spelling = clang.string(clang.getTypeSpelling(clang.getCanonicalType(clang.getCursorType(cursor))))
                is_noexcept = spec_code in {1, 4, 9} or (
                    spec_code == 5 and (raw_spelling.endswith(" noexcept(true)") or type_spelling.endswith(" noexcept")))
                throws, tries = [], []
                for ch in clang.children(cursor):
                    if clang.kind(ch) == "CompoundStmt":
                        scan_throws(ch, throws, tries)
                functions.append({
                    "id": canonical_identity(clang, cursor, source)[0],
                    "usr": clang.string(clang.getCursorUSR(cursor)),
                    "name": clang.string(clang.getCursorSpelling(cursor)),
                    "kind": kind,
                    "exception_specification": spec_name,
                    "exception_specification_code": spec_code,
                    "noexcept": is_noexcept,
                    "throw_sites": throws,
                    "try_blocks": tries,
                    "source": source.extent(clang, cursor),
                })
        for ch in clang.children(cursor):
            visit(ch)

    visit(clang.getTranslationUnitCursor(tu.handle))
    payload = {
        "schema_version": 1,
        "kind": "exception-boundary-capture",
        "functions": sorted(functions, key=lambda f: f["id"]),
    }
    return {**payload, "fingerprint": digest(payload)}
