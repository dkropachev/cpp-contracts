"""Record subobject lifetimes: optional, placement new/destroy, union payload tags, and default initializers.

Provides:
- Real Clang AST capture for unions, placement construction/destruction,
  optional storage patterns, and FieldDecl default member initializers.
- Strict IR NodeRules and validators (inactive union tag, unengaged optional,
  double placement construction, and double destruction fail closed).
- Exact lifetime algebra (Lifetime.antt Code) lowering, independent Rattle
  lowering, and concrete reference execution.
"""

import ctypes as C

from cpp_contracts.contracts import canonical_record_identity
from cpp_contracts.inventory.clang import Cursor, Type
from cpp_contracts.inventory.extract import digest
from cpp_contracts.ir.schema import IRError, _source, validate_type as scalar_type, walk_nodes

from .algebra import Binding, Unsupported, both, cell, code, equal, expr, lit, seq, write
from .schema import NodeRule, validate_type


def _is_nonempty_str(value):
    return isinstance(value, str) and bool(value)


def _validate_tag_map(tag_map, inactive_tag=0):
    if (not isinstance(tag_map, dict) or not tag_map
            or type(inactive_tag) is not int or inactive_tag < 0):
        raise IRError("union requires a nonempty tag_map and nonnegative inactive_tag")
    seen_values = set()
    for name, value in tag_map.items():
        if not _is_nonempty_str(name) or type(value) is not int or value < 0 or value in seen_values:
            raise IRError("union tag_map requires distinct nonnegative integer tags")
        seen_values.add(value)
    if inactive_tag not in seen_values:
        raise IRError("union inactive_tag must appear in tag_map")


def _validate_optional_init(node, **_):
    if (not _is_nonempty_str(node["slot"])
            or not _is_nonempty_str(node["storage_kind"])
            or node["storage_kind"] not in {"std::optional", "optimized_optional"}):
        raise IRError("optional-init requires canonical slot and storage_kind")
    validate_type(node["value_type"])
    if node["value_type"]["kind"] not in {"integer", "bool"}:
        raise IRError("optional payload currently requires a supported scalar type")
    if node["initializer"] is not None and node["initializer"]["type"] != node["value_type"]:
        raise IRError("optional-init initializer type differs from declared value_type")


def _validate_optional_emplace(node, **_):
    if not _is_nonempty_str(node["slot"]):
        raise IRError("optional-emplace requires canonical slot")


def _validate_optional_reset(node, **_):
    if not _is_nonempty_str(node["slot"]):
        raise IRError("optional-reset requires canonical slot")


def _validate_optional_access(node, **_):
    if not _is_nonempty_str(node["slot"]):
        raise IRError("optional-access requires canonical slot")
    if node["requires"] != ["optional-engaged", "payload-alive", "payload-initialized"]:
        raise IRError("optional-access requires explicit engagement and lifetime guards")


def _validate_optional_is_engaged(node, **_):
    if not _is_nonempty_str(node["slot"]) or node["type"] != {"kind": "bool", "bits": 1, "signed": False}:
        raise IRError("optional-is-engaged requires slot and bool result")


def _validate_placement_construct(node, **_):
    if (not _is_nonempty_str(node["slot"])
            or node["construct_kind"] not in {"placement-new", "construct_at"}
            or node["requires"] != ["storage-valid", "object-not-alive"]):
        raise IRError("placement-construct requires slot, construct_kind, and storage/non-alive guards")
    validate_type(node["value_type"])
    if node["value_type"]["kind"] not in {"integer", "bool"}:
        raise IRError("placement-construct currently requires a supported scalar type")
    if node["initializer"]["type"] != node["value_type"]:
        raise IRError("placement-construct initializer type differs from declared value_type")


def _validate_placement_destroy(node, **_):
    if (not _is_nonempty_str(node["slot"])
            or node["destroy_kind"] not in {"explicit-destructor", "destroy_at"}
            or node["requires"] != ["storage-valid", "object-alive"]):
        raise IRError("placement-destroy requires slot, destroy_kind, and storage/alive guards")


def _validate_union_init(node, **_):
    if not _is_nonempty_str(node["slot"]):
        raise IRError("union-init requires canonical slot")
    _validate_tag_map(node["tag_map"], node["inactive_tag"])
    variants = node["variants"]
    if not isinstance(variants, dict) or not variants:
        raise IRError("union-init requires explicit variant descriptors")
    for field_name, desc in variants.items():
        if (not _is_nonempty_str(field_name) or not isinstance(desc, dict)
                or set(desc) != {"tag", "type", "usr"}
                or desc["tag"] not in node["tag_map"]
                or node["tag_map"][desc["tag"]] == node["inactive_tag"]
                or not _is_nonempty_str(desc["usr"])):
            raise IRError("invalid union variant descriptor: " + str(field_name))
        validate_type(desc["type"])
        if desc["type"]["kind"] not in {"integer", "bool"}:
            raise IRError("union variant payload currently requires a supported scalar type")


def _validate_union_activate(node, **_):
    if (not _is_nonempty_str(node["slot"]) or not _is_nonempty_str(node["variant"])
            or type(node["target_tag"]) is not int or node["target_tag"] <= 0
            or node["requires"] != ["union-storage-valid", "union-inactive"]):
        raise IRError("union-activate requires slot, variant, positive target_tag, and inactive guard")


def _validate_union_deactivate(node, **_):
    if (not _is_nonempty_str(node["slot"]) or not _is_nonempty_str(node["variant"])
            or type(node["expected_tag"]) is not int or node["expected_tag"] <= 0
            or node["requires"] != ["union-storage-valid", "union-tag-active", "variant-alive"]):
        raise IRError("union-deactivate requires slot, variant, positive expected_tag, and active guards")


def _validate_union_read(node, **_):
    if (not _is_nonempty_str(node["slot"]) or not _is_nonempty_str(node["variant"])
            or type(node["expected_tag"]) is not int or node["expected_tag"] <= 0
            or node["requires"] != ["union-storage-valid", "union-tag-active", "variant-alive", "variant-initialized"]):
        raise IRError("union-read requires slot, variant, positive expected_tag, and active payload guards")


def _validate_union_tag(node, **_):
    if not _is_nonempty_str(node["slot"]) or node["type"]["kind"] != "integer":
        raise IRError("union-tag requires slot and integer result")


SUBOBJECT_NODE_RULES = (
    NodeRule("optional-init", frozenset({"slot", "storage_kind", "value_type", "initializer"}),
             {"initializer": "expression?"}, frozenset({"statement"}), _validate_optional_init),
    NodeRule("optional-emplace", frozenset({"slot", "initializer"}),
             {"initializer": "expression"}, frozenset({"statement"}), _validate_optional_emplace),
    NodeRule("optional-reset", frozenset({"slot"}), {}, frozenset({"statement"}), _validate_optional_reset),
    NodeRule("optional-access", frozenset({"slot", "requires"}), {}, frozenset({"expression"}), _validate_optional_access),
    NodeRule("optional-is-engaged", frozenset({"slot"}), {}, frozenset({"expression"}), _validate_optional_is_engaged),
    NodeRule("placement-construct", frozenset({"slot", "construct_kind", "value_type", "initializer", "requires"}),
             {"initializer": "expression"}, frozenset({"statement"}), _validate_placement_construct),
    NodeRule("placement-destroy", frozenset({"slot", "destroy_kind", "requires"}),
             {}, frozenset({"statement"}), _validate_placement_destroy),
    NodeRule("union-init", frozenset({"slot", "tag_map", "inactive_tag", "variants"}),
             {}, frozenset({"statement"}), _validate_union_init),
    NodeRule("union-activate", frozenset({"slot", "variant", "target_tag", "initializer", "requires"}),
             {"initializer": "expression"}, frozenset({"statement"}), _validate_union_activate),
    NodeRule("union-deactivate", frozenset({"slot", "variant", "expected_tag", "requires"}),
             {}, frozenset({"statement"}), _validate_union_deactivate),
    NodeRule("union-read", frozenset({"slot", "variant", "expected_tag", "requires"}),
             {}, frozenset({"expression"}), _validate_union_read),
    NodeRule("union-tag", frozenset({"slot"}), {}, frozenset({"expression"}), _validate_union_tag),
)

SUBOBJECT_OPS = frozenset(rule.operation for rule in SUBOBJECT_NODE_RULES)


def validate_function_subobjects(body):
    """Enforce payload/initializer/result IR type and tag consistency across a function body."""
    if body is None:
        return
    declared = {}
    for node in walk_nodes(body):
        op = node.get("op")
        if op == "optional-init":
            slot = node["slot"]
            prev = declared.get(slot)
            if prev is not None and (prev["kind"] != "optional" or prev["value_type"] != node["value_type"]):
                raise IRError("conflicting optional-init slot declaration: " + slot)
            declared[slot] = {"kind": "optional", "value_type": node["value_type"]}
        elif op == "placement-construct":
            slot = node["slot"]
            prev = declared.get(slot)
            if prev is not None and (prev["kind"] != "placement" or prev["value_type"] != node["value_type"]):
                raise IRError("conflicting placement-construct value_type for slot: " + slot)
            declared[slot] = {"kind": "placement", "value_type": node["value_type"]}
        elif op == "union-init":
            slot = node["slot"]
            spec = {"kind": "union", "tag_map": node["tag_map"], "inactive_tag": node["inactive_tag"],
                    "variants": node["variants"]}
            prev = declared.get(slot)
            if prev is not None and prev != spec:
                raise IRError("conflicting union-init slot declaration: " + slot)
            declared[slot] = spec

    for node in walk_nodes(body):
        op = node.get("op")
        if op == "optional-emplace":
            entry = declared.get(node["slot"])
            if not entry or entry["kind"] != "optional":
                raise IRError("optional-emplace targets undeclared optional slot: " + node["slot"])
            if node["initializer"]["type"] != entry["value_type"]:
                raise IRError("optional-emplace initializer type differs from optional value_type")
        elif op == "optional-access":
            entry = declared.get(node["slot"])
            if not entry or entry["kind"] != "optional":
                raise IRError("optional-access targets undeclared optional slot: " + node["slot"])
            if node["type"] != entry["value_type"]:
                raise IRError("optional-access result type differs from optional value_type")
        elif op in {"optional-reset", "optional-is-engaged"}:
            entry = declared.get(node["slot"])
            if not entry or entry["kind"] != "optional":
                raise IRError(f"{op} targets undeclared optional slot: {node['slot']}")
        elif op == "placement-destroy":
            entry = declared.get(node["slot"])
            if not entry or entry["kind"] != "placement":
                raise IRError("placement-destroy targets undeclared placement slot: " + node["slot"])
        elif op == "union-activate":
            entry = declared.get(node["slot"])
            if not entry or entry["kind"] != "union" or node["variant"] not in entry["variants"]:
                raise IRError("union-activate targets undeclared union or variant: " + node["slot"])
            var = entry["variants"][node["variant"]]
            if entry["tag_map"][var["tag"]] != node["target_tag"]:
                raise IRError("union-activate target_tag differs from union tag_map")
            if node["initializer"]["type"] != var["type"]:
                raise IRError("union-activate initializer type differs from variant payload type")
        elif op == "union-deactivate":
            entry = declared.get(node["slot"])
            if not entry or entry["kind"] != "union" or node["variant"] not in entry["variants"]:
                raise IRError("union-deactivate targets undeclared union or variant: " + node["slot"])
            var = entry["variants"][node["variant"]]
            if entry["tag_map"][var["tag"]] != node["expected_tag"]:
                raise IRError("union-deactivate expected_tag differs from union tag_map")
        elif op == "union-read":
            entry = declared.get(node["slot"])
            if not entry or entry["kind"] != "union" or node["variant"] not in entry["variants"]:
                raise IRError("union-read targets undeclared union or variant: " + node["slot"])
            var = entry["variants"][node["variant"]]
            if entry["tag_map"][var["tag"]] != node["expected_tag"]:
                raise IRError("union-read expected_tag differs from union tag_map")
            if node["type"] != var["type"]:
                raise IRError("union-read result type differs from variant payload type")
        elif op == "union-tag":
            entry = declared.get(node["slot"])
            if not entry or entry["kind"] != "union":
                raise IRError("union-tag targets undeclared union slot: " + node["slot"])


def _placement_declarations(body):
    """Collect distinct placement-construct slots in deterministic AST order."""
    seen = {}
    if body is None:
        return []
    ordered = []
    for node in walk_nodes(body):
        if node.get("op") == "placement-construct":
            slot = node["slot"]
            if slot not in seen:
                seen[slot] = node["value_type"]
                ordered.append(node)
            elif seen[slot] != node["value_type"]:
                raise Unsupported("conflicting placement-construct value_type for slot: " + slot)
    return ordered


def preallocate_placement_reify(reifier, body):
    """Reserve placement storage blocks once at function entry so branched paths share valid storage."""
    slots = reifier.__dict__.setdefault("_subobject_slots", {})
    inits = []
    for node in _placement_declarations(body):
        slot = node["slot"]
        reifier.scalar(node["value_type"])
        blk = reifier.fresh(node["value_type"], node)
        slots[slot] = {"kind": "placement", "block": blk, "value_type": node["value_type"]}
        inits.extend([
            write(blk.address, lit(0)), write(blk.address + 1, lit(0)),
            write(blk.address + 2, lit(0)), write(blk.address + 3, lit(1)),
        ])
    return seq(*inits)


def preallocate_placement_emit(emitter, body):
    """Independently reserve placement storage blocks once at function entry in Rattle."""
    slots = emitter.__dict__.setdefault("_subobject_slots", {})
    for node in _placement_declarations(body):
        slot = node["slot"]
        emitter.scalar(node["value_type"])
        blk = emitter.fresh(node["value_type"], node)
        slots[slot] = {"kind": "placement", "block": blk, "value_type": node["value_type"]}
        emitter.write(blk.address, "0u64")
        emitter.write(blk.address + 1, "0u64")
        emitter.write(blk.address + 2, "0u64")
        emitter.write(blk.address + 3, "1u64")


def preallocate_placement_execute(machine, body):
    """Reserve placement storage slots once at function entry in concrete executor."""
    slots = machine.__dict__.setdefault("_subobject_slots", {})
    for node in _placement_declarations(body):
        slots[node["slot"]] = {
            "kind": "placement", "alive": False, "value": None, "storage": True,
            "value_type": node["value_type"],
        }


# ---- Algebra (Lifetime.antt Code) lowering ----

def reify_statement(reifier, node):
    op = node["op"]
    slots = reifier.__dict__.setdefault("_subobject_slots", {})
    if op == "optional-init":
        slot = node["slot"]
        reifier.scalar(node["value_type"])
        flag = reifier.fresh({"kind": "bool", "bits": 1, "signed": False}, node)
        payload = reifier.fresh(node["value_type"], node)
        slots[slot] = {"kind": "optional", "flag": flag, "payload": payload, "storage_kind": node["storage_kind"]}
        init_blocks = seq(
            write(flag.address, lit(0)), write(flag.address + 1, lit(1)),
            write(flag.address + 2, lit(1)), write(flag.address + 3, lit(1)),
            write(payload.address, lit(0)), write(payload.address + 1, lit(0)),
            write(payload.address + 2, lit(0)), write(payload.address + 3, lit(1)),
        )
        if node["initializer"] is None:
            return init_blocks
        pre, val = reifier.expression(node["initializer"])
        tmp = reifier.temporary(node)
        return seq(init_blocks, pre, write(tmp, val),
                   write(payload.address, cell(tmp)), write(payload.address + 1, lit(1)),
                   write(payload.address + 2, lit(1)), write(flag.address, lit(1)))
    if op == "optional-emplace":
        entry = slots.get(node["slot"])
        if not entry or entry["kind"] != "optional":
            raise Unsupported("optional-emplace targets uninitialized optional slot: " + node["slot"])
        flag, payload = entry["flag"], entry["payload"]
        pre, val = reifier.expression(node["initializer"])
        tmp = reifier.temporary(node)
        destroy_old = code("branch", cell(flag.address),
                           seq(write(payload.address + 1, lit(0)), write(payload.address + 2, lit(0)),
                               write(flag.address, lit(0))),
                           code("skip"))
        return seq(code("require", cell(flag.address + 3)),
                   pre, write(tmp, val), destroy_old,
                   write(payload.address, cell(tmp)), write(payload.address + 1, lit(1)),
                   write(payload.address + 2, lit(1)), write(flag.address, lit(1)))
    if op == "optional-reset":
        entry = slots.get(node["slot"])
        if not entry or entry["kind"] != "optional":
            raise Unsupported("optional-reset targets uninitialized optional slot: " + node["slot"])
        flag, payload = entry["flag"], entry["payload"]
        return seq(code("require", cell(flag.address + 3)),
                   code("branch", cell(flag.address),
                        seq(write(payload.address + 1, lit(0)), write(payload.address + 2, lit(0)),
                            write(flag.address, lit(0))),
                        code("skip")))
    if op == "placement-construct":
        slot = node["slot"]
        reifier.scalar(node["value_type"])
        entry = slots.get(slot)
        if entry is None:
            blk = reifier.fresh(node["value_type"], node)
            entry = {"kind": "placement", "block": blk, "value_type": node["value_type"]}
            slots[slot] = entry
            reserve = seq(write(blk.address, lit(0)), write(blk.address + 1, lit(0)),
                          write(blk.address + 2, lit(0)), write(blk.address + 3, lit(1)))
        else:
            if entry["kind"] != "placement" or entry["value_type"] != node["value_type"]:
                raise Unsupported("placement-construct slot kind or type mismatch: " + slot)
            blk = entry["block"]
            reserve = code("skip")
        pre, val = reifier.expression(node["initializer"])
        tmp = reifier.temporary(node)
        guard = both(cell(blk.address + 3), equal(cell(blk.address + 1), lit(0)))
        return seq(reserve, code("require", guard), pre, write(tmp, val),
                   write(blk.address, cell(tmp)), write(blk.address + 1, lit(1)),
                   write(blk.address + 2, lit(1)))
    if op == "placement-destroy":
        entry = slots.get(node["slot"])
        if not entry or entry["kind"] != "placement":
            raise Unsupported("placement-destroy targets unallocated placement slot: " + node["slot"])
        blk = entry["block"]
        guard = both(cell(blk.address + 3), equal(cell(blk.address + 1), lit(1)))
        return seq(code("require", guard),
                   write(blk.address + 1, lit(0)), write(blk.address + 2, lit(0)))
    if op == "union-init":
        slot = node["slot"]
        tag = reifier.fresh({"kind": "integer", "bits": 32, "signed": False, "cpp": "unsigned int"}, node)
        variants = {}
        inits = [
            write(tag.address, lit(node["inactive_tag"])), write(tag.address + 1, lit(1)),
            write(tag.address + 2, lit(1)), write(tag.address + 3, lit(1)),
        ]
        for vname in sorted(node["variants"]):
            vdesc = node["variants"][vname]
            reifier.scalar(vdesc["type"])
            blk = reifier.fresh(vdesc["type"], node)
            variants[vname] = {"block": blk, "tag_value": node["tag_map"][vdesc["tag"]], "tag_name": vdesc["tag"]}
            inits.extend([
                write(blk.address, lit(0)), write(blk.address + 1, lit(0)),
                write(blk.address + 2, lit(0)), write(blk.address + 3, lit(1)),
            ])
        slots[slot] = {"kind": "union", "tag": tag, "inactive_tag": node["inactive_tag"], "variants": variants}
        return seq(*inits)
    if op == "union-activate":
        entry = slots.get(node["slot"])
        if not entry or entry["kind"] != "union" or node["variant"] not in entry["variants"]:
            raise Unsupported("union-activate targets unknown union or variant: " + node["slot"])
        v = entry["variants"][node["variant"]]
        if v["tag_value"] != node["target_tag"]:
            raise Unsupported("union-activate tag value differs from variant descriptor")
        tag, blk = entry["tag"], v["block"]
        pre, val = reifier.expression(node["initializer"])
        tmp = reifier.temporary(node)
        guard = both(cell(tag.address + 3), equal(cell(tag.address), lit(entry["inactive_tag"])),
                     equal(cell(blk.address + 1), lit(0)))
        return seq(code("require", guard), pre, write(tmp, val),
                   write(blk.address, cell(tmp)), write(blk.address + 1, lit(1)),
                   write(blk.address + 2, lit(1)), write(tag.address, lit(node["target_tag"])))
    if op == "union-deactivate":
        entry = slots.get(node["slot"])
        if not entry or entry["kind"] != "union" or node["variant"] not in entry["variants"]:
            raise Unsupported("union-deactivate targets unknown union or variant: " + node["slot"])
        v = entry["variants"][node["variant"]]
        if v["tag_value"] != node["expected_tag"]:
            raise Unsupported("union-deactivate tag value differs from variant descriptor")
        tag, blk = entry["tag"], v["block"]
        guard = both(cell(tag.address + 3), equal(cell(tag.address), lit(node["expected_tag"])),
                     equal(cell(blk.address + 1), lit(1)))
        return seq(code("require", guard),
                   write(blk.address + 1, lit(0)), write(blk.address + 2, lit(0)),
                   write(tag.address, lit(entry["inactive_tag"])))
    raise Unsupported("unsupported subobject statement: " + op)


def reify_expression(reifier, node):
    op = node["op"]
    slots = reifier.__dict__.setdefault("_subobject_slots", {})
    if op == "optional-access":
        entry = slots.get(node["slot"])
        if not entry or entry["kind"] != "optional":
            raise Unsupported("optional-access targets uninitialized optional slot: " + node["slot"])
        flag, payload = entry["flag"], entry["payload"]
        guard = both(cell(flag.address + 3), equal(cell(flag.address), lit(1)),
                     cell(payload.address + 1), cell(payload.address + 2), cell(payload.address + 3))
        return code("require", guard), cell(payload.address)
    if op == "optional-is-engaged":
        entry = slots.get(node["slot"])
        if not entry or entry["kind"] != "optional":
            raise Unsupported("optional-is-engaged targets uninitialized optional slot: " + node["slot"])
        flag = entry["flag"]
        return code("require", both(cell(flag.address + 1), cell(flag.address + 3))), expr("nonzero", cell(flag.address))
    if op == "union-read":
        entry = slots.get(node["slot"])
        if not entry or entry["kind"] != "union" or node["variant"] not in entry["variants"]:
            raise Unsupported("union-read targets unknown union or variant: " + node["slot"])
        v = entry["variants"][node["variant"]]
        if v["tag_value"] != node["expected_tag"]:
            raise Unsupported("union-read tag value differs from variant descriptor")
        tag, blk = entry["tag"], v["block"]
        guard = both(cell(tag.address + 3), equal(cell(tag.address), lit(node["expected_tag"])),
                     cell(blk.address + 1), cell(blk.address + 2), cell(blk.address + 3))
        return code("require", guard), cell(blk.address)
    if op == "union-tag":
        entry = slots.get(node["slot"])
        if not entry or entry["kind"] != "union":
            raise Unsupported("union-tag targets unknown union: " + node["slot"])
        tag = entry["tag"]
        return code("require", both(cell(tag.address + 1), cell(tag.address + 3))), cell(tag.address)
    raise Unsupported("unsupported subobject expression: " + op)


# ---- Independent Rattle lowering ----

def emit_statement(emitter, node):
    op = node["op"]
    slots = emitter.__dict__.setdefault("_subobject_slots", {})
    if op == "optional-init":
        slot = node["slot"]
        emitter.scalar(node["value_type"])
        flag = emitter.fresh({"kind": "bool", "bits": 1, "signed": False}, node)
        payload = emitter.fresh(node["value_type"], node)
        slots[slot] = {"kind": "optional", "flag": flag, "payload": payload, "storage_kind": node["storage_kind"]}
        emitter.write(flag.address, "0u64")
        emitter.write(flag.address + 1, "1u64")
        emitter.write(flag.address + 2, "1u64")
        emitter.write(flag.address + 3, "1u64")
        emitter.write(payload.address, "0u64")
        emitter.write(payload.address + 1, "0u64")
        emitter.write(payload.address + 2, "0u64")
        emitter.write(payload.address + 3, "1u64")
        if node["initializer"] is not None:
            val = emitter.expression(node["initializer"])
            tmp = emitter.temporary(node)
            emitter.write(tmp, val)
            emitter.write(payload.address, emitter.read(tmp))
            emitter.write(payload.address + 1, "1u64")
            emitter.write(payload.address + 2, "1u64")
            emitter.write(flag.address, "1u64")
        return
    if op == "optional-emplace":
        entry = slots.get(node["slot"])
        if not entry or entry["kind"] != "optional":
            raise Unsupported("Rattle optional-emplace targets unknown slot: " + node["slot"])
        flag, payload = entry["flag"], entry["payload"]
        emitter.require(f"m{flag.address + 3} != 0u64")
        val = emitter.expression(node["initializer"])
        tmp = emitter.temporary(node)
        emitter.write(tmp, val)
        emitter.branch(f"m{flag.address} != 0u64", lambda: (
            emitter.write(payload.address + 1, "0u64"),
            emitter.write(payload.address + 2, "0u64"),
            emitter.write(flag.address, "0u64"),
        ))
        emitter.write(payload.address, emitter.read(tmp))
        emitter.write(payload.address + 1, "1u64")
        emitter.write(payload.address + 2, "1u64")
        emitter.write(flag.address, "1u64")
        return
    if op == "optional-reset":
        entry = slots.get(node["slot"])
        if not entry or entry["kind"] != "optional":
            raise Unsupported("Rattle optional-reset targets unknown slot: " + node["slot"])
        flag, payload = entry["flag"], entry["payload"]
        emitter.require(f"m{flag.address + 3} != 0u64")
        emitter.branch(f"m{flag.address} != 0u64", lambda: (
            emitter.write(payload.address + 1, "0u64"),
            emitter.write(payload.address + 2, "0u64"),
            emitter.write(flag.address, "0u64"),
        ))
        return
    if op == "placement-construct":
        slot = node["slot"]
        emitter.scalar(node["value_type"])
        entry = slots.get(slot)
        if entry is None:
            blk = emitter.fresh(node["value_type"], node)
            entry = {"kind": "placement", "block": blk, "value_type": node["value_type"]}
            slots[slot] = entry
            emitter.write(blk.address, "0u64")
            emitter.write(blk.address + 1, "0u64")
            emitter.write(blk.address + 2, "0u64")
            emitter.write(blk.address + 3, "1u64")
        else:
            if entry["kind"] != "placement" or entry["value_type"] != node["value_type"]:
                raise Unsupported("Rattle placement-construct slot kind or type mismatch: " + slot)
            blk = entry["block"]
        emitter.require(f"m{blk.address + 3} != 0u64 && m{blk.address + 1} == 0u64")
        val = emitter.expression(node["initializer"])
        tmp = emitter.temporary(node)
        emitter.write(tmp, val)
        emitter.write(blk.address, emitter.read(tmp))
        emitter.write(blk.address + 1, "1u64")
        emitter.write(blk.address + 2, "1u64")
        return
    if op == "placement-destroy":
        entry = slots.get(node["slot"])
        if not entry or entry["kind"] != "placement":
            raise Unsupported("Rattle placement-destroy targets unknown slot: " + node["slot"])
        blk = entry["block"]
        emitter.require(f"m{blk.address + 3} != 0u64 && m{blk.address + 1} == 1u64")
        emitter.write(blk.address + 1, "0u64")
        emitter.write(blk.address + 2, "0u64")
        return
    if op == "union-init":
        slot = node["slot"]
        tag = emitter.fresh({"kind": "integer", "bits": 32, "signed": False, "cpp": "unsigned int"}, node)
        emitter.write(tag.address, f"{node['inactive_tag']}u64")
        emitter.write(tag.address + 1, "1u64")
        emitter.write(tag.address + 2, "1u64")
        emitter.write(tag.address + 3, "1u64")
        variants = {}
        for vname in sorted(node["variants"]):
            vdesc = node["variants"][vname]
            emitter.scalar(vdesc["type"])
            blk = emitter.fresh(vdesc["type"], node)
            variants[vname] = {"block": blk, "tag_value": node["tag_map"][vdesc["tag"]], "tag_name": vdesc["tag"]}
            emitter.write(blk.address, "0u64")
            emitter.write(blk.address + 1, "0u64")
            emitter.write(blk.address + 2, "0u64")
            emitter.write(blk.address + 3, "1u64")
        slots[slot] = {"kind": "union", "tag": tag, "inactive_tag": node["inactive_tag"], "variants": variants}
        return
    if op == "union-activate":
        entry = slots.get(node["slot"])
        if not entry or entry["kind"] != "union" or node["variant"] not in entry["variants"]:
            raise Unsupported("Rattle union-activate targets unknown union/variant: " + node["slot"])
        v = entry["variants"][node["variant"]]
        if v["tag_value"] != node["target_tag"]:
            raise Unsupported("Rattle union-activate tag mismatch")
        tag, blk = entry["tag"], v["block"]
        emitter.require(f"m{tag.address + 3} != 0u64 && m{tag.address} == {entry['inactive_tag']}u64 && m{blk.address + 1} == 0u64")
        val = emitter.expression(node["initializer"])
        tmp = emitter.temporary(node)
        emitter.write(tmp, val)
        emitter.write(blk.address, emitter.read(tmp))
        emitter.write(blk.address + 1, "1u64")
        emitter.write(blk.address + 2, "1u64")
        emitter.write(tag.address, f"{node['target_tag']}u64")
        return
    if op == "union-deactivate":
        entry = slots.get(node["slot"])
        if not entry or entry["kind"] != "union" or node["variant"] not in entry["variants"]:
            raise Unsupported("Rattle union-deactivate targets unknown union/variant: " + node["slot"])
        v = entry["variants"][node["variant"]]
        if v["tag_value"] != node["expected_tag"]:
            raise Unsupported("Rattle union-deactivate tag mismatch")
        tag, blk = entry["tag"], v["block"]
        emitter.require(f"m{tag.address + 3} != 0u64 && m{tag.address} == {node['expected_tag']}u64 && m{blk.address + 1} == 1u64")
        emitter.write(blk.address + 1, "0u64")
        emitter.write(blk.address + 2, "0u64")
        emitter.write(tag.address, f"{entry['inactive_tag']}u64")
        return
    raise Unsupported("Rattle subobject statement missing: " + op)


def emit_expression(emitter, node):
    op = node["op"]
    slots = emitter.__dict__.setdefault("_subobject_slots", {})
    if op == "optional-access":
        entry = slots.get(node["slot"])
        if not entry or entry["kind"] != "optional":
            raise Unsupported("Rattle optional-access targets unknown slot: " + node["slot"])
        flag, payload = entry["flag"], entry["payload"]
        emitter.require(f"m{flag.address + 3} != 0u64 && m{flag.address} == 1u64 && m{payload.address + 1} != 0u64 && m{payload.address + 2} != 0u64 && m{payload.address + 3} != 0u64")
        return emitter.read(payload.address)
    if op == "optional-is-engaged":
        entry = slots.get(node["slot"])
        if not entry or entry["kind"] != "optional":
            raise Unsupported("Rattle optional-is-engaged targets unknown slot: " + node["slot"])
        flag = entry["flag"]
        emitter.require(f"m{flag.address + 1} != 0u64 && m{flag.address + 3} != 0u64")
        return f"(if m{flag.address} != 0u64 {{1u64}} else {{0u64}})"
    if op == "union-read":
        entry = slots.get(node["slot"])
        if not entry or entry["kind"] != "union" or node["variant"] not in entry["variants"]:
            raise Unsupported("Rattle union-read targets unknown union/variant: " + node["slot"])
        v = entry["variants"][node["variant"]]
        if v["tag_value"] != node["expected_tag"]:
            raise Unsupported("Rattle union-read tag mismatch")
        tag, blk = entry["tag"], v["block"]
        emitter.require(f"m{tag.address + 3} != 0u64 && m{tag.address} == {node['expected_tag']}u64 && m{blk.address + 1} != 0u64 && m{blk.address + 2} != 0u64 && m{blk.address + 3} != 0u64")
        return emitter.read(blk.address)
    if op == "union-tag":
        entry = slots.get(node["slot"])
        if not entry or entry["kind"] != "union":
            raise Unsupported("Rattle union-tag targets unknown union: " + node["slot"])
        tag = entry["tag"]
        emitter.require(f"m{tag.address + 1} != 0u64 && m{tag.address + 3} != 0u64")
        return emitter.read(tag.address)
    raise Unsupported("Rattle subobject expression missing: " + op)


# ---- Concrete reference executor support ----

def execute_statement(machine, node):
    op = node["op"]
    slots = machine.__dict__.setdefault("_subobject_slots", {})
    if op == "optional-init":
        val = machine.expression(node["initializer"]) if node["initializer"] is not None else None
        slots[node["slot"]] = {"kind": "optional", "engaged": val is not None, "value": val,
                               "alive": val is not None, "storage": True}
        return
    if op == "optional-emplace":
        entry = slots.get(node["slot"])
        if not entry or entry["kind"] != "optional" or not entry["storage"]:
            machine.undefined(node, "optional-emplace on invalid storage")
        val = machine.expression(node["initializer"])
        entry.update(engaged=True, value=val, alive=True)
        return
    if op == "optional-reset":
        entry = slots.get(node["slot"])
        if not entry or entry["kind"] != "optional" or not entry["storage"]:
            machine.undefined(node, "optional-reset on invalid storage")
        entry.update(engaged=False, value=None, alive=False)
        return
    if op == "placement-construct":
        entry = slots.get(node["slot"])
        if entry is None:
            entry = {"kind": "placement", "alive": False, "value": None, "storage": True,
                     "value_type": node["value_type"]}
            slots[node["slot"]] = entry
        if entry["kind"] != "placement" or entry.get("value_type") != node["value_type"] or not entry["storage"] or entry["alive"]:
            machine.undefined(node, "placement-construct on already-alive, mistyped, or invalid storage")
        entry["value"] = machine.expression(node["initializer"])
        entry["alive"] = True
        return
    if op == "placement-destroy":
        entry = slots.get(node["slot"])
        if not entry or entry["kind"] != "placement" or not entry["storage"] or not entry["alive"]:
            machine.undefined(node, "placement-destroy on unconstructed or already-destroyed storage")
        entry["alive"] = False
        entry["value"] = None
        return
    if op == "union-init":
        slots[node["slot"]] = {
            "kind": "union", "storage": True, "tag": node["inactive_tag"],
            "inactive_tag": node["inactive_tag"],
            "variants": {k: {"tag_value": node["tag_map"][v["tag"]], "alive": False, "value": None}
                         for k, v in node["variants"].items()},
        }
        return
    if op == "union-activate":
        entry = slots.get(node["slot"])
        if not entry or entry["kind"] != "union" or not entry["storage"]:
            machine.undefined(node, "union-activate on invalid union")
        if entry["tag"] != entry["inactive_tag"]:
            machine.undefined(node, "union-activate while another variant is active")
        var = entry["variants"].get(node["variant"])
        if not var or var["tag_value"] != node["target_tag"] or var["alive"]:
            machine.undefined(node, "union-activate variant mismatch or already alive")
        var["value"] = machine.expression(node["initializer"])
        var["alive"] = True
        entry["tag"] = node["target_tag"]
        return
    if op == "union-deactivate":
        entry = slots.get(node["slot"])
        if not entry or entry["kind"] != "union" or not entry["storage"]:
            machine.undefined(node, "union-deactivate on invalid union")
        var = entry["variants"].get(node["variant"])
        if not var or entry["tag"] != node["expected_tag"] or not var["alive"]:
            machine.undefined(node, "union-deactivate on inactive union variant")
        var["alive"] = False
        var["value"] = None
        entry["tag"] = entry["inactive_tag"]
        return
    machine.undefined(node, "unsupported subobject statement: " + op)


def execute_expression(machine, node):
    op = node["op"]
    slots = machine.__dict__.setdefault("_subobject_slots", {})
    if op == "optional-access":
        entry = slots.get(node["slot"])
        if not entry or entry["kind"] != "optional" or not entry["engaged"] or not entry["alive"]:
            machine.undefined(node, "dereference of unengaged optional")
        return entry["value"]
    if op == "optional-is-engaged":
        entry = slots.get(node["slot"])
        if not entry or entry["kind"] != "optional" or not entry["storage"]:
            machine.undefined(node, "query on invalid optional")
        return 1 if entry["engaged"] else 0
    if op == "union-read":
        entry = slots.get(node["slot"])
        if not entry or entry["kind"] != "union" or not entry["storage"]:
            machine.undefined(node, "read from invalid union")
        var = entry["variants"].get(node["variant"])
        if not var or entry["tag"] != node["expected_tag"] or not var["alive"]:
            machine.undefined(node, "read of inactive union payload tag")
        return var["value"]
    if op == "union-tag":
        entry = slots.get(node["slot"])
        if not entry or entry["kind"] != "union" or not entry["storage"]:
            machine.undefined(node, "tag query on invalid union")
        return entry["tag"]
    machine.undefined(node, "unsupported subobject expression: " + op)


# ---- Real Clang AST capture for record subobject lifetimes ----

def _bind_subobject_api(clang):
    for name, restype, argtypes in (
        ("Type_getSizeOf", C.c_longlong, (Type,)),
        ("Type_getAlignOf", C.c_longlong, (Type,)),
        ("Type_getOffsetOf", C.c_longlong, (Type, C.c_char_p)),
        ("Cursor_getOffsetOfField", C.c_longlong, (Cursor,)),
        ("Cursor_isBitField", C.c_uint, (Cursor,)),
        ("Cursor_isAnonymous", C.c_uint, (Cursor,)),
        ("Cursor_isAnonymousRecordDecl", C.c_uint, (Cursor,)),
    ):
        if not hasattr(clang, name):
            clang._bind(name, restype, *argtypes)


def capture_subobject_layout(clang, tu, source, record_cursor):
    """Extract unions, placement operations, optional layouts, and default member initializers from Clang AST.

    Uses `Type_visitFields` (`traits.fields`) so instantiated class template
    specializations (whose CIndex direct children are empty) still yield their
    exact instantiated fields, anonymous union members, offsets, and defaults.
    """
    from .traits import fields as instantiated_fields
    _bind_subobject_api(clang)
    if clang.kind(record_cursor) not in {"StructDecl", "ClassDecl", "UnionDecl"}:
        raise IRError("subobject layout capture requires a record or union declaration")
    record_type = clang.getCursorType(record_cursor)
    identity = canonical_record_identity(clang, record_type, source)
    unions = []
    seen_union_usrs = set()
    default_initializers = []
    placement_ops = []
    optional_fields = []
    fields = []

    def inspect_union(u_cursor, u_type=None):
        u_type = u_type if u_type is not None else clang.getCursorType(u_cursor)
        u_id = canonical_record_identity(clang, u_type, source)
        if u_id["usr"] in seen_union_usrs:
            return None
        seen_union_usrs.add(u_id["usr"])
        members = []
        u_fields = instantiated_fields(clang, u_type) or [
            ch for ch in clang.children(u_cursor) if clang.kind(ch) == "FieldDecl"
        ]
        for child in u_fields:
            ft = clang.getCanonicalType(clang.getCursorType(child))
            members.append({
                "name": clang.string(clang.getCursorSpelling(child)),
                "usr": clang.string(clang.getCursorUSR(child)),
                "canonical_type": clang.string(clang.getTypeSpelling(ft)),
                "size_bytes": int(clang.Type_getSizeOf(ft)),
                "source": source.extent(clang, child),
            })
        return {
            "id": u_id["id"],
            "usr": u_id["usr"],
            "cpp": u_id["cpp"],
            "anonymous": bool(clang.Cursor_isAnonymousRecordDecl(u_cursor)),
            "size_bytes": int(clang.Type_getSizeOf(u_type)),
            "members": members,
            "source": source.extent(clang, u_cursor),
        }

    def scan_body(cursor, method_name):
        kind = clang.kind(cursor)
        if kind == "CXXNewExpr":
            tokens = clang.token_spellings(cursor)
            # Placement new has form `new (addr) T(...)` or `::new (addr) T(...)`.
            if "new" in tokens:
                idx = tokens.index("new")
                if idx + 1 < len(tokens) and tokens[idx + 1] == "(":
                    placement_ops.append({
                        "kind": "placement-new",
                        "enclosing_method": method_name,
                        "result_type": clang.string(clang.getTypeSpelling(clang.getCanonicalType(clang.getCursorType(cursor)))),
                        "source": source.extent(clang, cursor),
                    })
        elif kind == "CallExpr":
            ref = clang.getCursorReferenced(cursor)
            rkind = clang.kind(ref)
            spelling = clang.string(clang.getCursorSpelling(ref))
            if rkind == "CXXDestructor":
                placement_ops.append({
                    "kind": "explicit-destructor",
                    "callee_usr": clang.string(clang.getCursorUSR(ref)),
                    "enclosing_method": method_name,
                    "source": source.extent(clang, cursor),
                })
            elif spelling in {"construct_at", "destroy_at"}:
                placement_ops.append({
                    "kind": spelling,
                    "callee_usr": clang.string(clang.getCursorUSR(ref)),
                    "enclosing_method": method_name,
                    "source": source.extent(clang, cursor),
                })
        for child in clang.children(cursor):
            scan_body(child, method_name)

    def inspect_field(child):
        ft = clang.getCanonicalType(clang.getCursorType(child))
        fdecl = clang.getTypeDeclaration(ft)
        fname = clang.string(clang.getCursorSpelling(child))
        fusr = clang.string(clang.getCursorUSR(child))
        fext = source.extent(clang, child)
        offset_bits = int(clang.Cursor_getOffsetOfField(child))
        fields.append({
            "name": fname,
            "usr": fusr,
            "canonical_type": clang.string(clang.getTypeSpelling(ft)),
            "offset_bits": offset_bits,
            "size_bytes": int(clang.Type_getSizeOf(ft)),
            "source": fext,
        })
        init_children = [ch for ch in clang.children(child)
                         if clang.kind(ch) not in {"TypeRef", "NamespaceRef", "TemplateRef"}
                         and not clang.kind(ch).endswith("Attr")]
        if init_children:
            default_initializers.append({
                "field_name": fname,
                "field_usr": fusr,
                "initializer_kind": clang.kind(init_children[0]),
                "source": source.extent(clang, init_children[0]),
            })
        if clang.kind(fdecl) == "UnionDecl":
            u_info = inspect_union(fdecl, ft)
            if u_info is not None:
                unions.append(u_info)
        if clang.kind(fdecl) in {"StructDecl", "ClassDecl"}:
            defn = clang.getCursorDefinition(fdecl)
            if clang.kind(defn) not in {"InvalidFile", "NoDeclFound"}:
                fdecl = defn
            sub_fields = instantiated_fields(clang, ft)
            has_union = any(clang.kind(clang.getTypeDeclaration(clang.getCanonicalType(clang.getCursorType(sf)))) == "UnionDecl"
                            for sf in sub_fields)
            has_bool_or_flag = any(
                clang.getCanonicalType(clang.getCursorType(sf)).kind == 3
                for sf in sub_fields
            )
            if has_union or (has_bool_or_flag and len(sub_fields) >= 2):
                optional_fields.append({
                    "field_name": fname,
                    "field_usr": fusr,
                    "canonical_type": clang.string(clang.getTypeSpelling(ft)),
                    "has_union_storage": has_union,
                    "has_engaged_flag": has_bool_or_flag,
                    "source": fext,
                })

    inst_fields = instantiated_fields(clang, record_type)
    for f in inst_fields:
        inspect_field(f)

    direct_children = clang.children(record_cursor)
    if not direct_children:
        tmpl = clang.getSpecializedCursorTemplate(record_cursor)
        if clang.kind(tmpl) in {"ClassTemplate", "ClassTemplatePartialSpecialization"}:
            direct_children = clang.children(tmpl)

    for child in direct_children:
        ckind = clang.kind(child)
        if ckind == "UnionDecl":
            u_info = inspect_union(child)
            if u_info is not None:
                unions.append(u_info)
        elif ckind in {"CXXMethod", "CXXConstructor", "CXXDestructor", "CXXConversion"}:
            mname = clang.string(clang.getCursorSpelling(child))
            scan_body(child, mname)

    payload = {
        "schema_version": 1,
        "kind": "subobject-lifetime-layout",
        "record": identity,
        "fields": fields,
        "unions": unions,
        "default_member_initializers": default_initializers,
        "placement_operations": placement_ops,
        "optional_subobjects": optional_fields,
        "source": source.extent(clang, record_cursor),
    }
    return {**payload, "fingerprint": digest(payload)}
