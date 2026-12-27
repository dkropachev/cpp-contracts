"""Intrusive list ownership (waiter and subscription queues).

Models:
- Link/unlink hook state (`owner_list_id == 0` unlinked vs nonzero `list_id`).
- Single-list membership (double-linking or cross-list linking fails closed).
- Non-dangling unlink on destruction and move (`safe-link` vs `auto-unlink`
  modes; destroying a linked safe-link hook or a nonempty list fails closed).
- Real Clang AST structural capture for intrusive hooks, lists, and queue ops.
- Exact lifetime algebra (Lifetime.antt Code), independent Rattle emission,
  and concrete reference execution.
"""

from cpp_contracts.contracts import canonical_record_identity
from cpp_contracts.inventory import canonical_identity
from cpp_contracts.inventory.extract import digest
from cpp_contracts.ir.schema import IRError

from .algebra import Unsupported, both, cell, code, equal, expr, lit, seq, write
from .schema import NodeRule

LINK_MODES = frozenset({"safe-link", "auto-unlink"})


def _is_nonempty_str(value):
    return isinstance(value, str) and bool(value)


def _validate_list_init(node, **_):
    if not _is_nonempty_str(node["list"]):
        raise IRError("intrusive-list-init requires canonical list identifier")


def _validate_hook_init(node, **_):
    if not _is_nonempty_str(node["hook"]) or node["link_mode"] not in LINK_MODES:
        raise IRError("intrusive-hook-init requires canonical hook identifier and valid link_mode")


def _validate_link(node, **_):
    if (not _is_nonempty_str(node["list"]) or not _is_nonempty_str(node["hook"])
            or node["requires"] != ["list-alive", "hook-alive", "hook-unlinked"]):
        raise IRError("intrusive-link requires list, hook, and single-list membership guards")


def _validate_unlink(node, **_):
    if (not _is_nonempty_str(node["list"]) or not _is_nonempty_str(node["hook"])
            or node["requires"] != ["list-alive", "hook-alive", "hook-linked-to-list"]):
        raise IRError("intrusive-unlink requires list, hook, and matching-owner guards")


def _validate_hook_move(node, **_):
    if (not _is_nonempty_str(node["dst"]) or not _is_nonempty_str(node["src"])
            or node["dst"] == node["src"]
            or node["requires"] != ["src-alive", "dst-alive", "dst-unlinked"]):
        raise IRError("intrusive-hook-move requires distinct dst/src hooks and non-dangling guards")


def _validate_hook_destroy(node, **_):
    if not _is_nonempty_str(node["hook"]) or node["link_mode"] not in LINK_MODES:
        raise IRError("intrusive-hook-destroy requires hook and valid link_mode")
    expected_req = (["hook-alive", "hook-unlinked"] if node["link_mode"] == "safe-link"
                    else ["hook-alive", "owner-list-alive-if-linked"])
    if node["requires"] != expected_req:
        raise IRError("intrusive-hook-destroy requires mode-specific non-dangling guards")


def _validate_list_destroy(node, **_):
    if (not _is_nonempty_str(node["list"])
            or node["requires"] != ["list-alive", "list-empty"]):
        raise IRError("intrusive-list-destroy requires list and empty-queue guard")


def _validate_hook_is_linked(node, **_):
    if not _is_nonempty_str(node["hook"]) or node["type"] != {"kind": "bool", "bits": 1, "signed": False}:
        raise IRError("intrusive-hook-is-linked requires hook and bool type")


def _validate_list_empty(node, **_):
    if not _is_nonempty_str(node["list"]) or node["type"] != {"kind": "bool", "bits": 1, "signed": False}:
        raise IRError("intrusive-list-empty requires list and bool type")


INTRUSIVE_NODE_RULES = (
    NodeRule("intrusive-list-init", frozenset({"list"}), {}, frozenset({"statement"}), _validate_list_init),
    NodeRule("intrusive-hook-init", frozenset({"hook", "link_mode"}), {}, frozenset({"statement"}), _validate_hook_init),
    NodeRule("intrusive-link", frozenset({"list", "hook", "requires"}), {}, frozenset({"statement"}), _validate_link),
    NodeRule("intrusive-unlink", frozenset({"list", "hook", "requires"}), {}, frozenset({"statement"}), _validate_unlink),
    NodeRule("intrusive-hook-move", frozenset({"dst", "src", "requires"}), {}, frozenset({"statement"}), _validate_hook_move),
    NodeRule("intrusive-hook-destroy", frozenset({"hook", "link_mode", "requires"}), {}, frozenset({"statement"}), _validate_hook_destroy),
    NodeRule("intrusive-list-destroy", frozenset({"list", "requires"}), {}, frozenset({"statement"}), _validate_list_destroy),
    NodeRule("intrusive-hook-is-linked", frozenset({"hook"}), {}, frozenset({"expression"}), _validate_hook_is_linked),
    NodeRule("intrusive-list-empty", frozenset({"list"}), {}, frozenset({"expression"}), _validate_list_empty),
)

INTRUSIVE_OPS = frozenset(rule.operation for rule in INTRUSIVE_NODE_RULES)
_U64 = {"kind": "integer", "bits": 64, "signed": False, "cpp": "unsigned long"}


def _state(owner):
    return owner.__dict__.setdefault("_intrusive_state", {"lists": {}, "hooks": {}})


def _next_list_id(owner):
    counter = owner.__dict__.setdefault("_intrusive_next_list_id", [1])
    val = counter[0]
    counter[0] += 1
    return val


# ---- Algebra (Lifetime.antt Code) lowering ----

def reify_statement(reifier, node):
    op = node["op"]
    st = _state(reifier)
    if op == "intrusive-list-init":
        name = node["list"]
        list_id = _next_list_id(reifier)
        blk = reifier.fresh(_U64, node)
        st["lists"][name] = {"id": list_id, "block": blk}
        return seq(write(blk.address, lit(0)), write(blk.address + 1, lit(1)),
                   write(blk.address + 2, lit(1)), write(blk.address + 3, lit(1)))
    if op == "intrusive-hook-init":
        name = node["hook"]
        blk = reifier.fresh(_U64, node)
        st["hooks"][name] = {"block": blk, "link_mode": node["link_mode"]}
        return seq(write(blk.address, lit(0)), write(blk.address + 1, lit(1)),
                   write(blk.address + 2, lit(1)), write(blk.address + 3, lit(1)))
    if op == "intrusive-link":
        lst = st["lists"].get(node["list"])
        hook = st["hooks"].get(node["hook"])
        if not lst or not hook:
            raise Unsupported("intrusive-link references uninitialized list or hook")
        lb, hb = lst["block"], hook["block"]
        # Enforce list alive, hook alive, AND single-list membership (owner == 0).
        return seq(
            code("require", both(cell(lb.address + 1), cell(lb.address + 3),
                                 cell(hb.address + 1), cell(hb.address + 3))),
            code("assertion", equal(cell(hb.address), lit(0))),
            write(hb.address, lit(lst["id"])),
            write(lb.address, expr("add", 2**64, cell(lb.address), lit(1))),
        )
    if op == "intrusive-unlink":
        lst = st["lists"].get(node["list"])
        hook = st["hooks"].get(node["hook"])
        if not lst or not hook:
            raise Unsupported("intrusive-unlink references uninitialized list or hook")
        lb, hb = lst["block"], hook["block"]
        return seq(
            code("require", both(cell(lb.address + 1), cell(lb.address + 3),
                                 cell(hb.address + 1), cell(hb.address + 3))),
            code("assertion", both(equal(cell(hb.address), lit(lst["id"])),
                                   expr("nonzero", cell(lb.address)))),
            write(hb.address, lit(0)),
            write(lb.address, expr("subtract", 2**64, cell(lb.address), lit(1))),
        )
    if op == "intrusive-hook-move":
        dst = st["hooks"].get(node["dst"])
        src = st["hooks"].get(node["src"])
        if not dst or not src:
            raise Unsupported("intrusive-hook-move references uninitialized hook")
        db, sb = dst["block"], src["block"]
        tmp = reifier.temporary(node)
        return seq(
            code("require", both(cell(sb.address + 1), cell(sb.address + 3),
                                 cell(db.address + 1), cell(db.address + 3))),
            code("assertion", equal(cell(db.address), lit(0))),
            write(tmp, cell(sb.address)),
            write(db.address, cell(tmp)),
            write(sb.address, lit(0)),
        )
    if op == "intrusive-hook-destroy":
        hook = st["hooks"].get(node["hook"])
        if not hook:
            raise Unsupported("intrusive-hook-destroy references uninitialized hook")
        if hook["link_mode"] != node["link_mode"]:
            raise Unsupported("intrusive-hook-destroy link_mode differs from hook declaration")
        hb = hook["block"]
        if node["link_mode"] == "safe-link":
            return seq(
                code("require", both(cell(hb.address + 1), cell(hb.address + 3))),
                code("assertion", equal(cell(hb.address), lit(0))),
                write(hb.address + 1, lit(0)),
                write(hb.address + 2, lit(0)),
            )
        # auto-unlink: if linked to any known list, that list MUST be alive; decrement its count & unlink.
        unlink_steps = code("assertion", equal(cell(hb.address), lit(0)))
        for lst in reversed(list(st["lists"].values())):
            lb = lst["block"]
            matched = seq(
                code("assertion", both(cell(lb.address + 1), expr("nonzero", cell(lb.address)))),
                write(lb.address, expr("subtract", 2**64, cell(lb.address), lit(1))),
                write(hb.address, lit(0)),
            )
            unlink_steps = code("branch", equal(cell(hb.address), lit(lst["id"])), matched, unlink_steps)
        return seq(
            code("require", both(cell(hb.address + 1), cell(hb.address + 3))),
            unlink_steps,
            write(hb.address + 1, lit(0)),
            write(hb.address + 2, lit(0)),
        )
    if op == "intrusive-list-destroy":
        lst = st["lists"].get(node["list"])
        if not lst:
            raise Unsupported("intrusive-list-destroy references uninitialized list")
        lb = lst["block"]
        return seq(
            code("require", both(cell(lb.address + 1), cell(lb.address + 3))),
            code("assertion", equal(cell(lb.address), lit(0))),
            write(lb.address + 1, lit(0)),
            write(lb.address + 2, lit(0)),
        )
    raise Unsupported("unsupported intrusive statement: " + op)


def reify_expression(reifier, node):
    op = node["op"]
    st = _state(reifier)
    if op == "intrusive-hook-is-linked":
        hook = st["hooks"].get(node["hook"])
        if not hook:
            raise Unsupported("intrusive-hook-is-linked references uninitialized hook")
        hb = hook["block"]
        return code("require", both(cell(hb.address + 1), cell(hb.address + 3))), expr("nonzero", cell(hb.address))
    if op == "intrusive-list-empty":
        lst = st["lists"].get(node["list"])
        if not lst:
            raise Unsupported("intrusive-list-empty references uninitialized list")
        lb = lst["block"]
        return code("require", both(cell(lb.address + 1), cell(lb.address + 3))), equal(cell(lb.address), lit(0))
    raise Unsupported("unsupported intrusive expression: " + op)


# ---- Independent Rattle lowering ----

def emit_statement(emitter, node):
    op = node["op"]
    st = _state(emitter)
    if op == "intrusive-list-init":
        name = node["list"]
        list_id = _next_list_id(emitter)
        blk = emitter.fresh(_U64, node)
        st["lists"][name] = {"id": list_id, "block": blk}
        emitter.write(blk.address, "0u64")
        emitter.write(blk.address + 1, "1u64")
        emitter.write(blk.address + 2, "1u64")
        emitter.write(blk.address + 3, "1u64")
        return
    if op == "intrusive-hook-init":
        name = node["hook"]
        blk = emitter.fresh(_U64, node)
        st["hooks"][name] = {"block": blk, "link_mode": node["link_mode"]}
        emitter.write(blk.address, "0u64")
        emitter.write(blk.address + 1, "1u64")
        emitter.write(blk.address + 2, "1u64")
        emitter.write(blk.address + 3, "1u64")
        return
    if op == "intrusive-link":
        lst = st["lists"].get(node["list"])
        hook = st["hooks"].get(node["hook"])
        if not lst or not hook:
            raise Unsupported("Rattle intrusive-link references uninitialized list or hook")
        lb, hb = lst["block"], hook["block"]
        emitter.require(f"m{lb.address + 1} != 0u64 && m{lb.address + 3} != 0u64 && m{hb.address + 1} != 0u64 && m{hb.address + 3} != 0u64")
        emitter.require(f"m{hb.address} == 0u64", status=5)
        emitter.write(hb.address, f"{lst['id']}u64")
        emitter.write(lb.address, f"(m{lb.address}).wrapping_add(1u64)")
        return
    if op == "intrusive-unlink":
        lst = st["lists"].get(node["list"])
        hook = st["hooks"].get(node["hook"])
        if not lst or not hook:
            raise Unsupported("Rattle intrusive-unlink references uninitialized list or hook")
        lb, hb = lst["block"], hook["block"]
        emitter.require(f"m{lb.address + 1} != 0u64 && m{lb.address + 3} != 0u64 && m{hb.address + 1} != 0u64 && m{hb.address + 3} != 0u64")
        emitter.require(f"m{hb.address} == {lst['id']}u64 && m{lb.address} != 0u64", status=5)
        emitter.write(hb.address, "0u64")
        emitter.write(lb.address, f"(m{lb.address}).wrapping_sub(1u64)")
        return
    if op == "intrusive-hook-move":
        dst = st["hooks"].get(node["dst"])
        src = st["hooks"].get(node["src"])
        if not dst or not src:
            raise Unsupported("Rattle intrusive-hook-move references uninitialized hook")
        db, sb = dst["block"], src["block"]
        tmp = emitter.temporary(node)
        emitter.require(f"m{sb.address + 1} != 0u64 && m{sb.address + 3} != 0u64 && m{db.address + 1} != 0u64 && m{db.address + 3} != 0u64")
        emitter.require(f"m{db.address} == 0u64", status=5)
        emitter.write(tmp, emitter.read(sb.address))
        emitter.write(db.address, emitter.read(tmp))
        emitter.write(sb.address, "0u64")
        return
    if op == "intrusive-hook-destroy":
        hook = st["hooks"].get(node["hook"])
        if not hook:
            raise Unsupported("Rattle intrusive-hook-destroy references uninitialized hook")
        if hook["link_mode"] != node["link_mode"]:
            raise Unsupported("Rattle intrusive-hook-destroy link_mode mismatch")
        hb = hook["block"]
        emitter.require(f"m{hb.address + 1} != 0u64 && m{hb.address + 3} != 0u64")
        if node["link_mode"] == "safe-link":
            emitter.require(f"m{hb.address} == 0u64", status=5)
        else:
            lists = list(st["lists"].values())
            def build_chain(idx):
                if idx >= len(lists):
                    emitter.require(f"m{hb.address} == 0u64", status=5)
                    return
                lst = lists[idx]
                lb = lst["block"]
                def matched():
                    emitter.require(f"m{lb.address + 1} != 0u64 && m{lb.address} != 0u64", status=5)
                    emitter.write(lb.address, f"(m{lb.address}).wrapping_sub(1u64)")
                    emitter.write(hb.address, "0u64")
                emitter.branch(f"m{hb.address} == {lst['id']}u64", matched, lambda: build_chain(idx + 1))
            build_chain(0)
        emitter.write(hb.address + 1, "0u64")
        emitter.write(hb.address + 2, "0u64")
        return
    if op == "intrusive-list-destroy":
        lst = st["lists"].get(node["list"])
        if not lst:
            raise Unsupported("Rattle intrusive-list-destroy references uninitialized list")
        lb = lst["block"]
        emitter.require(f"m{lb.address + 1} != 0u64 && m{lb.address + 3} != 0u64")
        emitter.require(f"m{lb.address} == 0u64", status=5)
        emitter.write(lb.address + 1, "0u64")
        emitter.write(lb.address + 2, "0u64")
        return
    raise Unsupported("Rattle intrusive statement missing: " + op)


def emit_expression(emitter, node):
    op = node["op"]
    st = _state(emitter)
    if op == "intrusive-hook-is-linked":
        hook = st["hooks"].get(node["hook"])
        if not hook:
            raise Unsupported("Rattle intrusive-hook-is-linked references uninitialized hook")
        hb = hook["block"]
        emitter.require(f"m{hb.address + 1} != 0u64 && m{hb.address + 3} != 0u64")
        return f"(if m{hb.address} != 0u64 {{1u64}} else {{0u64}})"
    if op == "intrusive-list-empty":
        lst = st["lists"].get(node["list"])
        if not lst:
            raise Unsupported("Rattle intrusive-list-empty references uninitialized list")
        lb = lst["block"]
        emitter.require(f"m{lb.address + 1} != 0u64 && m{lb.address + 3} != 0u64")
        return f"(if m{lb.address} == 0u64 {{1u64}} else {{0u64}})"
    raise Unsupported("Rattle intrusive expression missing: " + op)


# ---- Concrete reference executor support ----

def execute_statement(machine, node):
    from cpp_contracts.ir.execute import Completion
    op = node["op"]
    st = _state(machine)
    if op == "intrusive-list-init":
        list_id = _next_list_id(machine)
        st["lists"][node["list"]] = {"id": list_id, "count": 0, "alive": True}
        return
    if op == "intrusive-hook-init":
        st["hooks"][node["hook"]] = {"owner_list_id": 0, "alive": True, "link_mode": node["link_mode"]}
        return
    if op == "intrusive-link":
        lst = st["lists"].get(node["list"])
        hook = st["hooks"].get(node["hook"])
        if not lst or not hook or not lst["alive"] or not hook["alive"]:
            machine.undefined(node, "intrusive-link on dead list or hook")
        if hook["owner_list_id"] != 0:
            raise Completion("invariant-failure", node=node, reason="intrusive hook violates single-list membership")
        hook["owner_list_id"] = lst["id"]
        lst["count"] += 1
        return
    if op == "intrusive-unlink":
        lst = st["lists"].get(node["list"])
        hook = st["hooks"].get(node["hook"])
        if not lst or not hook or not lst["alive"] or not hook["alive"]:
            machine.undefined(node, "intrusive-unlink on dead list or hook")
        if hook["owner_list_id"] != lst["id"] or lst["count"] <= 0:
            raise Completion("invariant-failure", node=node, reason="intrusive hook is not linked to target list")
        hook["owner_list_id"] = 0
        lst["count"] -= 1
        return
    if op == "intrusive-hook-move":
        dst = st["hooks"].get(node["dst"])
        src = st["hooks"].get(node["src"])
        if not dst or not src or not dst["alive"] or not src["alive"]:
            machine.undefined(node, "intrusive-hook-move on dead hook")
        if dst["owner_list_id"] != 0:
            raise Completion("invariant-failure", node=node, reason="intrusive move overwrites already-linked destination hook")
        dst["owner_list_id"] = src["owner_list_id"]
        src["owner_list_id"] = 0
        return
    if op == "intrusive-hook-destroy":
        hook = st["hooks"].get(node["hook"])
        if not hook or not hook["alive"]:
            machine.undefined(node, "intrusive-hook-destroy on dead hook")
        if hook["link_mode"] != node["link_mode"]:
            machine.undefined(node, "intrusive-hook-destroy link_mode differs from hook declaration")
        if hook["owner_list_id"] != 0:
            if node["link_mode"] == "safe-link":
                raise Completion("invariant-failure", node=node, reason="dangling safe-link intrusive hook on destruction")
            owner = next((l for l in st["lists"].values() if l["id"] == hook["owner_list_id"]), None)
            if not owner or not owner["alive"] or owner["count"] <= 0:
                raise Completion("invariant-failure", node=node, reason="auto-unlink hook references destroyed list")
            owner["count"] -= 1
            hook["owner_list_id"] = 0
        hook["alive"] = False
        return
    if op == "intrusive-list-destroy":
        lst = st["lists"].get(node["list"])
        if not lst or not lst["alive"]:
            machine.undefined(node, "intrusive-list-destroy on dead list")
        if lst["count"] != 0:
            raise Completion("invariant-failure", node=node, reason="intrusive list destroyed while hooks remain linked")
        lst["alive"] = False
        return
    machine.undefined(node, "unsupported intrusive statement: " + op)


def execute_expression(machine, node):
    op = node["op"]
    st = _state(machine)
    if op == "intrusive-hook-is-linked":
        hook = st["hooks"].get(node["hook"])
        if not hook or not hook["alive"]:
            machine.undefined(node, "intrusive-hook-is-linked on dead hook")
        return 1 if hook["owner_list_id"] != 0 else 0
    if op == "intrusive-list-empty":
        lst = st["lists"].get(node["list"])
        if not lst or not lst["alive"]:
            machine.undefined(node, "intrusive-list-empty on dead list")
        return 1 if lst["count"] == 0 else 0
    machine.undefined(node, "unsupported intrusive expression: " + op)


# ---- Real Clang AST structural capture for intrusive hooks & lists ----

def capture_intrusive_ownership(clang, tu, source, record_cursor):
    """Capture structural intrusive hook bases/members and destructor/move cleanup calls from Clang AST.

    Does NOT rely on class-name intrinsics: binds canonical Clang base/field
    declarations, method USRs, and source extents directly from the AST.
    Uses `traits.fields` (`Type_visitFields`) so instantiated class templates
    (whose direct CIndex children are empty) preserve their hook members.
    """
    from .traits import fields as instantiated_fields
    if clang.kind(record_cursor) not in {"StructDecl", "ClassDecl"}:
        raise IRError("intrusive ownership capture requires a class or struct declaration")
    record_type = clang.getCursorType(record_cursor)
    identity = canonical_record_identity(clang, record_type, source)
    hook_bases = []
    hook_members = []
    seen_member_usrs = set()
    destructor = None
    move_operations = []

    def collect_calls(cursor, out):
        if clang.kind(cursor) == "CallExpr":
            ref = clang.getCursorReferenced(cursor)
            rkind = clang.kind(ref)
            if rkind in {"CXXMethod", "FunctionDecl", "CXXConstructor", "CXXDestructor"}:
                out.append({
                    "name": clang.string(clang.getCursorSpelling(ref)),
                    "usr": clang.string(clang.getCursorUSR(ref)),
                    "source": source.extent(clang, cursor),
                })
        for ch in clang.children(cursor):
            collect_calls(ch, out)

    def looks_like_hook_record(decl, decl_type=None):
        defn = clang.getCursorDefinition(decl)
        if clang.kind(defn) not in {"InvalidFile", "NoDeclFound"}:
            decl = defn
        if clang.kind(decl) not in {"StructDecl", "ClassDecl"}:
            return False
        children = clang.children(decl)
        if not children:
            tmpl = clang.getSpecializedCursorTemplate(decl)
            if clang.kind(tmpl) in {"ClassTemplate", "ClassTemplatePartialSpecialization"}:
                children = clang.children(tmpl)
        method_names = {clang.string(clang.getCursorSpelling(ch)) for ch in children
                        if clang.kind(ch) == "CXXMethod"}
        fields_to_check = (instantiated_fields(clang, decl_type) if decl_type is not None else []) or [
            ch for ch in children if clang.kind(ch) == "FieldDecl"
        ]
        field_ptrs = [ch for ch in fields_to_check
                      if clang.getCanonicalType(clang.getCursorType(ch)).kind == 101]
        # Structural check: intrusive node hook has self-referential/node pointer(s) or unlink/is_linked methods.
        return bool(method_names & {"unlink", "is_linked"}) or len(field_ptrs) >= 2

    def check_field(field_cursor):
        ft = clang.getCanonicalType(clang.getCursorType(field_cursor))
        if ft.kind == 105:
            fusr = clang.string(clang.getCursorUSR(field_cursor))
            if fusr in seen_member_usrs:
                return
            fdecl = clang.getTypeDeclaration(ft)
            if looks_like_hook_record(fdecl, ft):
                seen_member_usrs.add(fusr)
                hook_members.append({
                    "name": clang.string(clang.getCursorSpelling(field_cursor)),
                    "usr": fusr,
                    "type": canonical_record_identity(clang, ft, source),
                    "source": source.extent(clang, field_cursor),
                })

    for field in instantiated_fields(clang, record_type):
        check_field(field)

    direct_children = clang.children(record_cursor)
    if not direct_children:
        tmpl = clang.getSpecializedCursorTemplate(record_cursor)
        if clang.kind(tmpl) in {"ClassTemplate", "ClassTemplatePartialSpecialization"}:
            direct_children = clang.children(tmpl)

    for child in direct_children:
        ckind = clang.kind(child)
        if ckind == "C++ base class specifier":
            base_type = clang.getCanonicalType(clang.getCursorType(child))
            base_decl = clang.getTypeDeclaration(base_type)
            if looks_like_hook_record(base_decl, base_type):
                base_id = canonical_record_identity(clang, base_type, source)
                hook_bases.append({
                    "base": base_id,
                    "source": source.extent(clang, child),
                })
        elif ckind == "FieldDecl":
            check_field(child)
        elif ckind == "CXXDestructor":
            calls = []
            collect_calls(child, calls)
            destructor = {
                "id": canonical_identity(clang, child, source)[0],
                "usr": clang.string(clang.getCursorUSR(child)),
                "is_definition": bool(clang.isCursorDefinition(child)),
                "defaulted": bool(clang.CXXMethod_isDefaulted(child)),
                "calls": calls,
                "source": source.extent(clang, child),
            }
        elif ckind == "CXXConstructor":
            if not hasattr(clang, "CXXConstructor_isMoveConstructor"):
                import ctypes as C
                from cpp_contracts.inventory.clang import Cursor
                clang._bind("CXXConstructor_isMoveConstructor", C.c_uint, Cursor)
            if clang.CXXConstructor_isMoveConstructor(child):
                calls = []
                collect_calls(child, calls)
                move_operations.append({
                    "id": canonical_identity(clang, child, source)[0],
                    "usr": clang.string(clang.getCursorUSR(child)),
                    "calls": calls,
                    "source": source.extent(clang, child),
                })

    has_hooks = bool(hook_bases or hook_members)
    unlink_in_dtor = bool(destructor and any(c["name"] in {"unlink", "erase", "remove"} for c in destructor["calls"]))
    payload = {
        "schema_version": 1,
        "kind": "intrusive-ownership-summary",
        "record": identity,
        "hook_bases": hook_bases,
        "hook_members": hook_members,
        "destructor": destructor,
        "move_operations": move_operations,
        "has_explicit_unlink_on_destroy": unlink_in_dtor,
        "requires_unlink_before_destroy": has_hooks and not unlink_in_dtor,
        "source": source.extent(clang, record_cursor),
    }
    return {**payload, "fingerprint": digest(payload)}
