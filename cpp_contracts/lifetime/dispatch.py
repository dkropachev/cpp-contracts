"""Virtual dispatch and type-erased callback behavioral contract boundaries.

Enforces #191 and #217:
- Virtual dispatch (`task::run_and_dispose`, `continuation_base`, `io_completion`)
  and type-erased/user callbacks (`noncopyable_function`, template functors)
  dispatch ONLY through explicit interface/caller-supplied behavioral contracts.
- No class-name intrinsics and no silent internal axioms.
- Missing/withdrawn contracts fail closed.
- Open override sets and arbitrary user callbacks always record explicit
  unresolved assumptions (`used_as_axiom=False`, `discharged_by_safety=False`)
  and enforce reentrancy and caller-frame aliasing obligations.
"""

import copy
import ctypes as C

from cpp_contracts.contracts import canonical_record_identity
from cpp_contracts.inventory import canonical_identity
from cpp_contracts.inventory.clang import Cursor
from cpp_contracts.inventory.extract import digest
from cpp_contracts.ir.schema import IRError, _source, walk_nodes

from .algebra import Unsupported, both, cell, code, equal, expr, lit, seq, write
from .schema import NodeRule

CONTRACT_SCHEMA_VERSION = 1
CONTRACT_KINDS = frozenset({"virtual-interface-contract", "type-erased-callback-contract"})
REENTRANCY_MODES = frozenset({"non-reentrant", "bounded-reentrant", "arbitrary"})
ALIASING_MODES = frozenset({"disjoint-from-caller-frame", "may-alias-caller-frame"})
TERMINATION_MODES = frozenset({"checked-implementation", "caller-assumed-terminating", "unbounded"})
CALLER_FRAME_GUARDS = frozenset({"frame-released", "frame-borrowed"})


def _is_nonempty_str(value):
    return isinstance(value, str) and bool(value)


def _is_sha256(value):
    return isinstance(value, str) and len(value) == 64 and all(c in "0123456789abcdef" for c in value)


def build_virtual_contract(*, target_id, target_usr, source, preconditions=(), postconditions=(),
                           modifies=(), noexcept=False, reentrancy="non-reentrant",
                           frame_aliasing="disjoint-from-caller-frame",
                           termination="caller-assumed-terminating",
                           override_set_closed=False, verified_overrides=()):
    """Build and seal an explicit virtual-interface behavioral contract."""
    payload = {
        "schema_version": CONTRACT_SCHEMA_VERSION,
        "kind": "virtual-interface-contract",
        "target_id": target_id,
        "target_usr": target_usr,
        "source": copy.deepcopy(source),
        "preconditions": list(preconditions),
        "postconditions": list(postconditions),
        "modifies": list(modifies),
        "noexcept": bool(noexcept),
        "reentrancy": reentrancy,
        "frame_aliasing": frame_aliasing,
        "termination": termination,
        "override_set_closed": bool(override_set_closed),
        "verified_overrides": copy.deepcopy(list(verified_overrides)),
    }
    contract = {**payload, "fingerprint": digest(payload)}
    validate_dispatch_contract(contract)
    return contract


def build_callback_contract(*, target_id, target_usr, source, preconditions=(), postconditions=(),
                            modifies=(), noexcept=False, reentrancy="non-reentrant",
                            frame_aliasing="disjoint-from-caller-frame",
                            termination="caller-assumed-terminating",
                            verified_implementation=None):
    """Build and seal an explicit caller-supplied callback behavioral contract."""
    payload = {
        "schema_version": CONTRACT_SCHEMA_VERSION,
        "kind": "type-erased-callback-contract",
        "target_id": target_id,
        "target_usr": target_usr,
        "source": copy.deepcopy(source),
        "preconditions": list(preconditions),
        "postconditions": list(postconditions),
        "modifies": list(modifies),
        "noexcept": bool(noexcept),
        "reentrancy": reentrancy,
        "frame_aliasing": frame_aliasing,
        "termination": termination,
        "verified_implementation": copy.deepcopy(verified_implementation),
    }
    contract = {**payload, "fingerprint": digest(payload)}
    validate_dispatch_contract(contract)
    return contract


def _validate_verified_binding(binding):
    keys = {"target_id", "usr", "ir_fingerprint", "proof_status"}
    if (not isinstance(binding, dict) or set(binding) != keys
            or not _is_nonempty_str(binding["target_id"])
            or not _is_nonempty_str(binding["usr"])
            or not _is_sha256(binding["ir_fingerprint"])
            or binding["proof_status"] not in {"proved", "conditional", "unproved", "violated", "unsupported"}):
        raise IRError("invalid verified implementation/override binding")


def validate_dispatch_contract(contract):
    if not isinstance(contract, dict) or contract.get("kind") not in CONTRACT_KINDS:
        raise IRError("invalid dispatch behavioral contract kind")
    kind = contract["kind"]
    common = {
        "schema_version", "kind", "target_id", "target_usr", "source",
        "preconditions", "postconditions", "modifies", "noexcept",
        "reentrancy", "frame_aliasing", "termination", "fingerprint",
    }
    extra = ({"override_set_closed", "verified_overrides"} if kind == "virtual-interface-contract"
             else {"verified_implementation"})
    if set(contract) != common | extra:
        raise IRError("dispatch behavioral contract has unexpected or missing fields")
    if (type(contract["schema_version"]) is not int or contract["schema_version"] != CONTRACT_SCHEMA_VERSION
            or not _is_nonempty_str(contract["target_id"]) or not _is_nonempty_str(contract["target_usr"])
            or type(contract["noexcept"]) is not bool
            or contract["reentrancy"] not in REENTRANCY_MODES
            or contract["frame_aliasing"] not in ALIASING_MODES
            or contract["termination"] not in TERMINATION_MODES):
        raise IRError("invalid dispatch behavioral contract metadata")
    _source(contract["source"])
    for list_field in ("preconditions", "postconditions", "modifies"):
        val = contract[list_field]
        if not isinstance(val, list) or any(not _is_nonempty_str(item) for item in val):
            raise IRError(f"invalid dispatch contract {list_field}")
    if kind == "virtual-interface-contract":
        if type(contract["override_set_closed"]) is not bool or not isinstance(contract["verified_overrides"], list):
            raise IRError("invalid virtual override binding list")
        for item in contract["verified_overrides"]:
            _validate_verified_binding(item)
        if contract["termination"] == "checked-implementation" and (
                not contract["override_set_closed"]
                or not contract["verified_overrides"]
                or any(o["proof_status"] != "proved" for o in contract["verified_overrides"])):
            raise IRError("checked-implementation termination requires closed proved override set")
    else:
        impl = contract["verified_implementation"]
        if impl is not None:
            _validate_verified_binding(impl)
        if contract["termination"] == "checked-implementation" and (
                impl is None or impl["proof_status"] != "proved"):
            raise IRError("checked-implementation termination requires a proved callback implementation binding")
    expected_fp = digest({k: v for k, v in contract.items() if k != "fingerprint"})
    if not _is_sha256(contract["fingerprint"]) or contract["fingerprint"] != expected_fp:
        raise IRError("dispatch behavioral contract fingerprint mismatch")
    return contract


def required_assumptions_for_dispatch(node):
    """Derive exact mandatory unresolved assumptions for a virtual/callback dispatch node.

    Never turns unverified overrides or callbacks into silent axioms.
    """
    op = node["op"]
    contract = node["contract"]
    assumptions = []
    base = {
        "call_node": node["id"],
        "target_usr": node["target_usr"],
        "source": node["source"],
        "used_as_axiom": False,
        "discharged_by_safety": False,
        "status": "unresolved",
    }
    if contract is None:
        assumptions.append({
            **base,
            "kind": "missing-virtual-contract" if op == "virtual-dispatch-call" else "missing-callback-contract",
            "reason": "unspecified or withdrawn behavioral contract fails closed and cannot be assumed",
        })
        return assumptions

    if op == "virtual-dispatch-call":
        closed_proved = (contract["override_set_closed"]
                         and bool(contract["verified_overrides"])
                         and all(o["proof_status"] == "proved" for o in contract["verified_overrides"]))
        if closed_proved:
            assumptions.append({
                **base,
                "kind": "virtual-closed-world-and-precondition-assumption",
                "contract_fingerprint": contract["fingerprint"],
                "reason": "contract-abstracted virtual dispatch relies on unverified closed-world hierarchy completeness, call-site precondition discharge, and override body refinement",
            })
        else:
            assumptions.append({
                **base,
                "kind": "virtual-override-contract-assumption",
                "contract_fingerprint": contract["fingerprint"],
                "reason": "virtual override set is open or contains unproved overrides; caller/override contract remains an explicit assumption",
            })
    else:
        impl = contract["verified_implementation"]
        proved_impl = impl is not None and impl["proof_status"] == "proved"
        if proved_impl:
            assumptions.append({
                **base,
                "kind": "callback-binding-and-precondition-assumption",
                "contract_fingerprint": contract["fingerprint"],
                "reason": "contract-abstracted callback dispatch relies on unverified runtime callable binding and call-site precondition discharge",
            })
        else:
            assumptions.append({
                **base,
                "kind": "callback-contract-assumption",
                "contract_fingerprint": contract["fingerprint"],
                "reason": "arbitrary/type-erased callback has no proved concrete implementation; caller-supplied contract remains an explicit assumption (#217)",
            })

    if contract["termination"] != "checked-implementation":
        assumptions.append({
            **base,
            "kind": "callback-termination-assumption" if contract["termination"] == "caller-assumed-terminating"
                    else "callback-nontermination-boundary",
            "contract_fingerprint": contract["fingerprint"],
            "reason": ("termination relies on caller-supplied assumption"
                       if contract["termination"] == "caller-assumed-terminating"
                       else "unbounded callback/policy cannot be universally proved terminating (#217)"),
        })
    return assumptions


def _check_frame_reentrancy(contract, caller_frame_guard):
    if caller_frame_guard == "frame-borrowed":
        if contract["reentrancy"] != "non-reentrant" or contract["frame_aliasing"] != "disjoint-from-caller-frame":
            return False
    return True


def _validate_assumptions_list(node):
    assumptions = node.get("unresolved_assumptions")
    if not isinstance(assumptions, list):
        raise IRError("dispatch node requires explicit unresolved_assumptions list")
    for item in assumptions:
        if not isinstance(item, dict) or item.get("used_as_axiom") is not False or item.get("discharged_by_safety") is not False:
            raise IRError("dispatch assumption must set used_as_axiom=False and discharged_by_safety=False")
    required = required_assumptions_for_dispatch(node)
    req_kinds = {item["kind"] for item in required}
    actual_kinds = {item.get("kind") for item in assumptions}
    if not req_kinds <= actual_kinds:
        raise IRError("dispatch node omits mandatory unresolved assumptions: " + ", ".join(sorted(req_kinds - actual_kinds)))


def _validate_virtual_dispatch(node, **_):
    if (not _is_nonempty_str(node["target_id"]) or not _is_nonempty_str(node["target_usr"])
            or node["caller_frame_guard"] not in CALLER_FRAME_GUARDS
            or not isinstance(node["outcomes"], list) or not node["outcomes"]):
        raise IRError("invalid virtual-dispatch-call node fields")
    contract = node["contract"]
    if contract is not None:
        validate_dispatch_contract(contract)
        if contract["kind"] != "virtual-interface-contract":
            raise IRError("virtual-dispatch-call requires a virtual-interface-contract")
        if contract["target_id"] != node["target_id"] or contract["target_usr"] != node["target_usr"]:
            raise IRError("virtual-dispatch-call contract target differs from call site target")
    _validate_assumptions_list(node)


def _validate_callback_dispatch(node, **_):
    if (not _is_nonempty_str(node["callback_slot"]) or not _is_nonempty_str(node["target_usr"])
            or node["caller_frame_guard"] not in CALLER_FRAME_GUARDS
            or type(node["nullable"]) is not bool
            or not isinstance(node["outcomes"], list) or not node["outcomes"]):
        raise IRError("invalid callback-dispatch-call node fields")
    contract = node["contract"]
    if contract is not None:
        validate_dispatch_contract(contract)
        if contract["kind"] != "type-erased-callback-contract":
            raise IRError("callback-dispatch-call requires a type-erased-callback-contract")
        if contract["target_usr"] != node["target_usr"]:
            raise IRError("callback-dispatch-call contract target_usr differs from call site")
    _validate_assumptions_list(node)


DISPATCH_NODE_RULES = (
    NodeRule(
        "virtual-dispatch-call",
        frozenset({"target_id", "target_usr", "receiver", "arguments", "contract",
                   "caller_frame_guard", "unresolved_assumptions", "outcomes"}),
        {"receiver": "expression", "arguments": "expressions"},
        frozenset({"expression"}),
        _validate_virtual_dispatch,
    ),
    NodeRule(
        "callback-dispatch-call",
        frozenset({"callback_slot", "target_usr", "target_callable", "arguments", "contract",
                   "caller_frame_guard", "nullable", "unresolved_assumptions", "outcomes"}),
        {"target_callable": "expression", "arguments": "expressions"},
        frozenset({"expression"}),
        _validate_callback_dispatch,
    ),
)

DISPATCH_OPS = frozenset(rule.operation for rule in DISPATCH_NODE_RULES)


def assess_dispatch_obligations(function):
    """Audit every virtual/callback dispatch in a function without introducing silent axioms.

    Returns an inspectable report distinguishing:
    - `no-dispatch`: function contains no contract-abstracted virtual/callback dispatch.
    - `conditional`: every dispatch has a valid contract and satisfies frame/reentrancy guards,
      but relies on explicit unresolved assumptions (`used_as_axiom=False`).
    - `rejected`: a contract is missing/withdrawn, has a nonempty modifies footprint, or
      reentrancy/frame-aliasing fails closed.
    """
    body = function.get("body")
    dispatches = [node for node in walk_nodes(body) if node["op"] in DISPATCH_OPS] if body else []
    assumptions = []
    violations = []
    termination_proved = True

    for node in dispatches:
        contract = node["contract"]
        node_assumptions = required_assumptions_for_dispatch(node)
        assumptions.extend(node_assumptions)
        # Contract-abstracted dispatch never proves termination without inlining verified bodies.
        termination_proved = False
        if contract is None:
            violations.append({
                "kind": "missing-dispatch-contract",
                "node": node["id"],
                "op": node["op"],
                "target_usr": node["target_usr"],
                "source": node["source"],
                "reason": "missing or withdrawn virtual/callback behavioral contract fails closed",
            })
            continue
        if contract["modifies"]:
            violations.append({
                "kind": "unsupported-dispatch-modifies-footprint",
                "node": node["id"],
                "op": node["op"],
                "target_usr": node["target_usr"],
                "modifies": list(contract["modifies"]),
                "source": node["source"],
                "reason": "nonempty dispatch modifies footprint requires explicit memory-havoc rules",
            })
        if not _check_frame_reentrancy(contract, node["caller_frame_guard"]):
            violations.append({
                "kind": "reentrancy-frame-aliasing-violation",
                "node": node["id"],
                "op": node["op"],
                "target_usr": node["target_usr"],
                "caller_frame_guard": node["caller_frame_guard"],
                "reentrancy": contract["reentrancy"],
                "frame_aliasing": contract["frame_aliasing"],
                "source": node["source"],
                "reason": "callback/override may reenter or alias a borrowed caller frame",
            })

    if violations:
        status = "rejected"
        proof_ceiling = "unproved"
        unconditional = False
    elif dispatches:
        status = "conditional"
        proof_ceiling = "conditional"
        unconditional = False
    else:
        status = "no-dispatch"
        proof_ceiling = "proved"
        unconditional = True

    report = {
        "schema_version": 1,
        "kind": "dispatch-obligation-assessment",
        "function_id": function["id"],
        "dispatch_count": len(dispatches),
        "status": status,
        "proof_ceiling": proof_ceiling,
        "unconditional_proof_allowed": unconditional,
        "termination_proved": termination_proved,
        "discharged_by_safety": False,
        "used_as_axiom": False,
        "violations": violations,
        "unresolved_assumptions": assumptions,
    }
    return {**report, "fingerprint": digest(report)}


# ---- Algebra (Lifetime.antt Code) lowering ----

def reify_expression(reifier, node):
    op = node["op"]
    contract = node["contract"]
    if contract is None:
        raise Unsupported(f"{op} lacks an explicit behavioral contract; refusing silent axiom")
    validate_dispatch_contract(contract)
    if contract["modifies"]:
        raise Unsupported(f"{op} nonempty modifies footprint requires explicit memory-havoc rules")
    if node["type"]["kind"] != "void":
        reifier.scalar(node["type"])

    target_expr = node["receiver"] if op == "virtual-dispatch-call" else node["target_callable"]
    t_pre, t_val = reifier.expression(target_expr)
    arg_pres = []
    for arg in node["arguments"]:
        ap, _ = reifier.expression(arg)
        arg_pres.append(ap)

    # Non-null receiver/callable target check -> status 4 (UB) if null.
    nonnull_guard = code("require", expr("nonzero", t_val))
    # Reentrancy / frame-aliasing check -> status 5 (invariant/ownership failure) if violated.
    reentrancy_ok = _check_frame_reentrancy(contract, node["caller_frame_guard"])
    frame_guard = code("assertion", lit(1 if reentrancy_ok else 0))

    # Track unresolved assumptions on the reifier so callers cannot overlook them.
    reifier.__dict__.setdefault("dispatch_assumptions", []).extend(required_assumptions_for_dispatch(node))

    dest = reifier.temporary(node)
    throws_choice = None if contract["noexcept"] else reifier.choice("dispatch-exception", node)
    tag = None if contract["noexcept"] else reifier.type_tag({"kind": "external-exception", "cpp": "dispatch-contract-exception"})
    # Normal return value is bounded by contract domain via an explicit typed environmental slot (or 0 for void).
    if node["type"]["kind"] == "void":
        normal_effect = write(dest, lit(0))
    else:
        idx = len(reifier.inputs)
        reifier.inputs.append({
            "kind": "dispatch-result", "node": node["id"], "source": node["source"],
            "type": copy.deepcopy(node["type"]),
            "call_context": {"functions": list(reifier.call_stack), "sites": list(reifier.call_sites)},
        })
        if reifier.branch_context:
            reifier.inputs[-1]["branch_context"] = copy.deepcopy(reifier.branch_context)
        val_input = expr("input", idx)
        if node["type"]["kind"] == "bool":
            normal_effect = write(dest, expr("nonzero", val_input))
        else:
            normal_effect = write(dest, expr("convert", 2 ** node["type"]["bits"], val_input))

    if contract["noexcept"]:
        effect = normal_effect
    else:
        effect = code("branch", throws_choice,
                      code("finish", 2, lit(0), lit(tag)),
                      normal_effect)
    return seq(t_pre, *arg_pres, nonnull_guard, frame_guard, effect), cell(dest)


# ---- Independent Rattle lowering ----

def emit_expression(emitter, node):
    op = node["op"]
    contract = node["contract"]
    if contract is None:
        raise Unsupported(f"Rattle {op} lacks an explicit behavioral contract; refusing silent axiom")
    validate_dispatch_contract(contract)
    if contract["modifies"]:
        raise Unsupported(f"Rattle {op} nonempty modifies footprint requires explicit memory-havoc rules")
    if node["type"]["kind"] != "void":
        emitter.scalar(node["type"])

    target_expr = node["receiver"] if op == "virtual-dispatch-call" else node["target_callable"]
    t_val = emitter.expression(target_expr)
    for arg in node["arguments"]:
        emitter.expression(arg)

    emitter.require(f"{t_val} != 0u64")
    reentrancy_ok = _check_frame_reentrancy(contract, node["caller_frame_guard"])
    emitter.require("1u64 != 0u64" if reentrancy_ok else "0u64 != 0u64", status=5)

    emitter.__dict__.setdefault("dispatch_assumptions", []).extend(required_assumptions_for_dispatch(node))

    dest = emitter.temporary(node)
    throws_choice = None if contract["noexcept"] else emitter.choice("dispatch-exception", node)
    tag = None if contract["noexcept"] else emitter.tag({"kind": "external-exception", "cpp": "dispatch-contract-exception"})
    val_expr = None
    if node["type"]["kind"] != "void":
        idx = len(emitter.inputs)
        emitter.inputs.append({
            "kind": "dispatch-result", "node": node["id"], "source": node["source"],
            "type": copy.deepcopy(node["type"]),
            "call_context": {"functions": list(emitter.stack), "sites": list(emitter.sites)},
        })
        if emitter.branch_context:
            emitter.inputs[-1]["branch_context"] = copy.deepcopy(emitter.branch_context)
        if node["type"]["kind"] == "bool":
            val_expr = f"(if p{idx} != 0u64 {{1u64}} else {{0u64}})"
        elif node["type"]["bits"] == 32:
            val_expr = f"(p{idx} & 4294967295u64)"
        else:
            val_expr = f"p{idx}"

    def normal_branch():
        emitter.write(dest, "0u64" if val_expr is None else val_expr)

    if contract["noexcept"]:
        normal_branch()
    else:
        emitter.branch(f"{throws_choice} != 0u64",
                       lambda: emitter.finish(2, "0u64", f"{tag}u64"),
                       normal_branch)
    return emitter.read(dest)


# ---- Concrete reference executor support ----

def execute_expression(machine, node):
    from cpp_contracts.ir.execute import Completion
    op = node["op"]
    contract = node["contract"]
    if contract is None:
        raise Completion("incomplete", node=node, reason=f"{op} lacks explicit behavioral contract")
    validate_dispatch_contract(contract)
    if contract["modifies"]:
        raise Completion("incomplete", node=node, reason=f"{op} nonempty modifies footprint requires explicit memory-havoc rules")
    target_expr = node["receiver"] if op == "virtual-dispatch-call" else node["target_callable"]
    t_val = machine.expression(target_expr)
    for arg in node["arguments"]:
        machine.expression(arg)
    if t_val == 0 or t_val is None:
        machine.undefined(node, f"null target in {op}")
    if not _check_frame_reentrancy(contract, node["caller_frame_guard"]):
        raise Completion("invariant-failure", node=node, reason="reentrant or frame-aliasing dispatch violation")
    machine.event("dispatch-contract-call", node, op=op, target_usr=node["target_usr"],
                  contract=contract["fingerprint"], assumptions=len(required_assumptions_for_dispatch(node)))
    if not contract["noexcept"] and machine.failures.get(node["id"] + ":throw"):
        raise Completion("exception", node=node, value=0,
                         exception_type={"kind": "external-exception", "cpp": "dispatch-contract-exception"})
    if node["type"]["kind"] == "void":
        return None
    return int(machine.failures.get(node["id"] + ":result", 0))


# ---- Real Clang AST capture for virtual dispatch & callback sites ----

def _bind_dispatch_api(clang):
    for name, restype, argtypes in (
        ("CXXMethod_isVirtual", C.c_uint, (Cursor,)),
        ("CXXMethod_isPureVirtual", C.c_uint, (Cursor,)),
        ("CXXRecord_isAbstract", C.c_uint, (Cursor,)),
        ("getOverriddenCursors", None, (Cursor, C.POINTER(C.POINTER(Cursor)), C.POINTER(C.c_uint))),
        ("disposeOverriddenCursors", None, (C.POINTER(Cursor),)),
    ):
        if not hasattr(clang, name):
            clang._bind(name, restype, *argtypes)


def _overridden_usrs(clang, cursor):
    out = C.POINTER(Cursor)()
    count = C.c_uint(0)
    clang.getOverriddenCursors(cursor, C.byref(out), C.byref(count))
    try:
        return [clang.string(clang.getCursorUSR(out[i])) for i in range(count.value)]
    finally:
        if out:
            clang.disposeOverriddenCursors(out)


def capture_dispatch_sites(clang, tu, source):
    """Capture virtual dispatch call sites, virtual interfaces, and callback call sites from Clang AST."""
    _bind_dispatch_api(clang)
    virtual_interfaces = {}
    virtual_calls = []
    callback_calls = []

    def visit(cursor, enclosing_id=None):
        kind = clang.kind(cursor)
        loc = source.location(clang.location(clang.getCursorLocation(cursor)))
        in_scope = bool(loc["file"]) and not source.exclusion(loc["file"])

        if in_scope and kind in {"FunctionDecl", "CXXMethod", "CXXConstructor", "CXXDestructor", "CXXConversion"}:
            if clang.isCursorDefinition(cursor):
                enclosing_id = canonical_identity(clang, cursor, source)[0]

        if in_scope and kind in {"CXXMethod", "CXXDestructor"} and clang.CXXMethod_isVirtual(cursor):
            usr = clang.string(clang.getCursorUSR(cursor))
            parent = clang.getCursorSemanticParent(cursor)
            owner = canonical_record_identity(clang, clang.getCursorType(parent), source)
            exc_spec = clang.getCursorExceptionSpecificationType(cursor)
            virtual_interfaces[usr] = {
                "target_id": canonical_identity(clang, cursor, source)[0],
                "target_usr": usr,
                "name": clang.string(clang.getCursorSpelling(cursor)),
                "owner": owner,
                "pure_virtual": bool(clang.CXXMethod_isPureVirtual(cursor)),
                "abstract_owner": bool(clang.CXXRecord_isAbstract(parent)),
                "overridden_usrs": _overridden_usrs(clang, cursor),
                "noexcept": exc_spec in {1, 4, 9},
                "source": source.extent(clang, cursor),
            }

        if in_scope and kind == "CallExpr":
            ref = clang.getCursorReferenced(cursor)
            rkind = clang.kind(ref)
            if rkind in {"CXXMethod", "CXXDestructor"} and clang.CXXMethod_isVirtual(ref):
                rusr = clang.string(clang.getCursorUSR(ref))
                virtual_calls.append({
                    "kind": "virtual-dispatch",
                    "enclosing_function": enclosing_id,
                    "target_id": canonical_identity(clang, ref, source)[0],
                    "target_usr": rusr,
                    "method_name": clang.string(clang.getCursorSpelling(ref)),
                    "pure_virtual": bool(clang.CXXMethod_isPureVirtual(ref)),
                    "noexcept": clang.getCursorExceptionSpecificationType(ref) in {1, 4, 9},
                    "source": source.extent(clang, cursor),
                })
            elif rkind == "CXXMethod" and clang.string(clang.getCursorSpelling(ref)) == "operator()":
                parent = clang.getCursorSemanticParent(ref)
                parent_type = clang.getCanonicalType(clang.getCursorType(parent))
                rusr = clang.string(clang.getCursorUSR(ref))
                callback_calls.append({
                    "kind": "functor-or-type-erased-callback",
                    "enclosing_function": enclosing_id,
                    "target_usr": rusr,
                    "callable_type": clang.string(clang.getTypeSpelling(parent_type)),
                    "noexcept": clang.getCursorExceptionSpecificationType(ref) in {1, 4, 9},
                    "source": source.extent(clang, cursor),
                })
            elif rkind in {"NoDeclFound", "InvalidFile", ""} or rkind in {"ParmDecl", "VarDecl", "FieldDecl"}:
                # Indirect call through function pointer or dependent callable parameter
                children = clang.children(cursor)
                callee_type = (clang.string(clang.getTypeSpelling(clang.getCanonicalType(clang.getCursorType(children[0]))))
                               if children else "unknown")
                callback_calls.append({
                    "kind": "indirect-function-pointer",
                    "enclosing_function": enclosing_id,
                    "target_usr": clang.string(clang.getCursorUSR(ref)) if rkind in {"ParmDecl", "VarDecl", "FieldDecl"} else "indirect:fnptr",
                    "callable_type": callee_type,
                    "noexcept": False,
                    "source": source.extent(clang, cursor),
                })

        for child in clang.children(cursor):
            visit(child, enclosing_id)

    visit(clang.getTranslationUnitCursor(tu.handle))
    payload = {
        "schema_version": 1,
        "kind": "dispatch-capture",
        "virtual_interfaces": sorted(virtual_interfaces.values(), key=lambda x: x["target_usr"]),
        "virtual_calls": virtual_calls,
        "callback_calls": callback_calls,
    }
    return {**payload, "fingerprint": digest(payload)}
