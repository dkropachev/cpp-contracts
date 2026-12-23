"""Compare the selected baseline objects with a separate unproved Rattle link."""

import struct

from .elf import rattle_load_layout
from .interfaces import FUNCTIONS
from .rto import Refusal


# Item IDs from the selected Program, in dependency-first object order.
ITEMS = {
    9782134879525959944: ("core", "arithmetic"),
    7128527200161242435: ("leaf", "leaf"),
    8843609129404511351: ("bridge", "bridge"),
    12675127335416648791: ("calls", "main"),
}
PARTS = ("Recipe", "Thunk", "Function", "Descriptors")


def _require(ok, reason):
    if not ok:
        raise Refusal("baseline link: " + reason)


def _parts(selected):
    expected = [(item, part) for item in ITEMS for part in PARTS]
    _require([(item, part) for item, part, _, _ in selected] == expected, "item order or membership")
    for item, part, crate, definition in selected:
        owner, role = ITEMS[item]
        name = bytes(definition["declaration"]["name"])
        _require(owner == crate and name == FUNCTIONS[role][2].encode(), "wrong object or item name")
    return {(item, part): definition["contents"] for item, part, _, definition in selected}


def _descriptor(parts, item, distance):
    recipe = parts[item, "Recipe"]
    _require(recipe["kind"] == "Code" and len(recipe["bytes"]) == 16 and
             recipe["relocations"] == [
                 {"offset": 6, "field": ["WordLow"], "target": ["Descriptors", item]},
                 {"offset": 10, "field": ["WordHigh"], "target": ["Descriptors", item]}],
             "recipe relocation")
    _require(parts[item, "Thunk"] == {"kind": "Code", "bytes": [], "relocations": []}, "nonempty thunk")
    _require(parts[item, "Descriptors"] == {
        "kind": "Constant", "bytes": [0] * 8, "align": 8,
        "pointers": [{"offset": 0, "target": ["Thunk", item], "addend": 0}]}, "descriptor pointer")
    # WordHigh uses the same origin as WordLow, four bytes earlier.
    raw = bytearray(recipe["bytes"])
    struct.pack_into("<Q", raw, 6, distance - 6)
    return raw


def _body(code, address, overflow, callee):
    _require(code["kind"] == "Code", "function is not code")
    raw = bytearray(code["bytes"])
    expected = [(["Runtime", "Overflow"], overflow, b"\x0f\x8c")]
    if callee:
        expected.append((["Function", callee["item"]], callee["address"], b"\xe8"))
    _require(len(code["relocations"]) == len(expected), "unexpected number of relocations")
    end = 0
    for ref, (target, dest, opcode) in zip(code["relocations"], expected):
        at = ref["offset"]
        _require(ref["target"] == target and ref["field"] == ["Near"] and
                 end + len(opcode) <= at <= len(raw) - 4 and raw[at-len(opcode):at] == opcode,
                 "unexpected call or overflow relocation")
        delta = dest - (address + at + 4)
        _require(-(1 << 31) <= delta < 1 << 31, "near relocation out of range")
        struct.pack_into("<i", raw, at, delta)
        end = at + 4
    return raw


def compare_placement(selected, data):
    """Reconstruct this four-item prefix without reading ELF symbol names."""
    layout = rattle_load_layout(data)
    parts = _parts(selected)
    start, entry, writable = layout["text"], layout["entry"], layout["variables"]
    _require(layout["relative_pointer_count"] == len(ITEMS), "relative pointer count")
    padding = data[writable + 16 * len(ITEMS):layout["zeros"]]
    _require(padding == b"\xcc" * (4096 - 16 * len(ITEMS)), "descriptor page padding")
    # This Linux baseline has a 541-byte startup routine followed by the
    # aligned overflow trap. Reject any other startup layout.
    overflow = entry + 544
    _require(overflow + 3 <= writable, "runtime outside text")
    rows = []
    for index, (item, (_, role)) in enumerate(ITEMS.items()):
        address, slot = start + 16, writable + 16 * index
        recipe = _descriptor(parts, item, slot - start)
        _require(data[start:address] == recipe, "relocated recipe bytes")
        pointer = struct.unpack_from("<QQQ", data, 4096 + index * 24)
        _require(pointer == (slot, 8, address) and data[slot:slot+16] == bytes(16), "relative pointer")
        raw = _body(parts[item, "Function"], address, overflow, rows[-1] if rows else None)
        stop = address + len(raw)
        start = (stop + 15) // 16 * 16
        _require(start <= entry and data[address:stop] == raw, "relocated body of " + role)
        _require(data[stop:start] == b"\xcc" * (start - stop), "function padding")
        rows.append({"item": item, "role": role, "address": address, "size": len(raw), "descriptor": slot})
    _require(start == entry, "entry does not follow selected functions")
    call = entry + 521
    # call main, move its result to RDI, exit_group, jump to overflow,
    # three padding bytes and the int3/ud2 trap.
    tail = b"\xe8" + struct.pack("<i", rows[-1]["address"] - (call + 5))
    tail += bytes.fromhex("48 8b f8 b8 e7 00 00 00 0f 05 e9 03 00 00 00 cc cc cc cc 0f 0b")
    _require(data[call:overflow+3] == tail, "startup call, exit or overflow trap")
    return {"outcome": "unproved", "layout": layout, "functions": rows, "main_call": call,
            "overflow": overflow, "scope": "selected baseline bytes only, no runtime or optimized origin proof"}
