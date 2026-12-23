"""Source paths for coroutine language operations, before semantic lowering.

This module recognizes the pinned Clang expansion's protocol roles. It neither
executes them nor treats repeated references to an awaiter as constructions.
The shared proof emitter must install the frame algebra before these operations
can acquire a checked interpretation.
"""

from cpp_contracts.ir.schema import IRError


def descend(node, path=()):
    yield path, node
    for index, child in enumerate(node["children"]):
        yield from descend(child, (*path, index))


def at(tree, path):
    for index in path:
        tree = tree["children"][index]
    return tree


def protocol_calls(tree, path, spelling):
    return [(list(location), node) for location, node in descend(at(tree, path), tuple(path))
            if node["kind"] == "CallExpr" and node["spelling"] == spelling]


def frame_plan(evidence):
    """Map actual compiler-expanded await roles and live storage to source AST.

    Names below are the C++ coroutine protocol method names, never runtime class
    names. Ambiguous/unavailable expansion shapes remain explicit blockers.
    No internal function body is replaced by a specification or an axiom.
    """
    tree = evidence["ast"]
    if tree["kind"] != "UnexposedStmt" or not tree["children"] or tree["children"][0]["kind"] != "CompoundStmt":
        raise IRError("coroutine plan needs the captured compiler-expanded body")
    definitions = {item["id"]: item for item in evidence["callees"]}
    awaits, blockers = [], []
    for path, node in descend(tree):
        children = node["children"]
        if node["kind"] != "UnexposedExpr" or len(children) != 5:
            continue
        roles = {}
        for index, name in ((2, "await_ready"), (3, "await_suspend"), (4, "await_resume")):
            calls = protocol_calls(tree, (*path, index), name)
            if len(calls) != 1 or calls[0][1].get("callee") not in definitions:
                break
            location, call = calls[0]
            roles[name] = {"path": location, "callee": call["callee"], "result_type": call["type"],
                           "definition_status": definitions[call["callee"]]["status"]}
        if len(roles) != 3:
            continue
        phase = "body"
        for method, candidate in (("initial_suspend", "initial"), ("final_suspend", "final")):
            if path and path[0] != 0 and protocol_calls(tree, (*path, 0), method):
                phase = candidate
        # Child zero initializes the awaiter exactly once. Child one and the
        # protocol receivers refer to it, despite repeated libclang subtrees.
        initializers = [(list(location), item) for location, item in descend(children[0], (*path, 0))
                        if item["kind"] == "CallExpr" and "record" in item]
        storage = None
        if initializers:
            location, initializer = initializers[0]
            storage = {"initializer_path": location, "record": initializer["record"],
                       "retained_while_suspended": True,
                       "cleanup_on": ["full-expression-completion", "exception", "suspended-frame-destruction"]}
        else:
            blockers.append({"path": list(path), "reason": "awaiter storage construction/trivial lifetime rule is not installed"})
        if roles["await_ready"]["result_type"] != "bool":
            blockers.append({"path": list(path), "reason": "await_ready contextual bool conversion is not lowered"})
        suspend_type = roles["await_suspend"]["result_type"]
        continuation = {"void": "suspend", "bool": "suspend-if-true"}.get(suspend_type, "symmetric-transfer-needs-typed-handle-rule")
        awaits.append({"path": list(path), "phase": phase, "source": node["source"],
                       "initialize_path": [*path, 0], "awaiter_reference_path": [*path, 1],
                       "calls": roles, "storage": storage, "suspend_transition": continuation,
                       "ready_transition": "skip-suspend-call-if-true",
                       "resume_transition": "invoke-await-resume-then-complete-full-expression"})
    for phase in ("initial", "final"):
        if sum(item["phase"] == phase for item in awaits) != 1:
            blockers.append({"path": [], "reason": "no unique actual " + phase + " suspension operation"})
    locals_ = [{"path": list(path), "source": node["source"], "record": node["record"],
                "cleanup": "reverse-completed-declarations-at-scope-exit-or-frame-destruction"}
               for path, node in descend(tree["children"][0], (0,)) if node["kind"] == "VarDecl" and "record" in node]
    operations = {}
    for role, name in (("return_object", "get_return_object"), ("exception_handler", "unhandled_exception"),
                       ("allocation", "operator new"), ("deallocation", "operator delete"),
                       ("co_return_void", "return_void"), ("co_return_value", "return_value")):
        operations[role] = [{"path": path, "callee": node.get("callee"), "source": node["source"]}
                            for path, node in protocol_calls(tree, (), name)]
    blockers.extend([{"path": [], "reason": reason} for reason in (
        "parameter-copy and hidden promise construction/storage are not exposed by this libclang expansion",
        "frame lifecycle/PC and retained lexical/temporary cleanup stack have no installed algebra rule",
        "canonical promise/awaiter calls, exception routing and handle builtins need checked generic semantics",
        "independent source/IR/Rattle frame-state correspondence is not checked")])
    return {"schema_version": 1, "status": "unproved-operation-map", "function": evidence["function"],
            "body_path": [0], "awaits": awaits, "lexical_records": locals_, "operations": operations,
            "blockers": blockers, "progress": {"status": "unproved", "inferred_from_safety": False}}
