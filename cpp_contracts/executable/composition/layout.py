"""Host checks for the pinned Rattle Link.antt predicates on decoded objects."""

from dataclasses import dataclass

from .rto import Refusal


# compiler/limits/src/lib.rt and compiler/base/specs/Item.antt
MAX_IMAGE_BYTES = (1 << 35) // 6 * 4096 - (1 << 44) - (1 << 31) - (1 << 21) - 4096
MAX_NAME_BYTES = (1 << 32) - 1
MAX_OFFSET = (1 << 31) - 1
INPUT_BOUNDS = ("Static", 2001)
LINUX_STACK = {("Static", 2000), ("Static", 2002)}


def require_declarations(crate, targets, declared):
    """MayUse needs a declaration in the referring object, even for a known provider."""
    for symbol in targets:
        if symbol[0] in ("Marker", "Runtime") or symbol == INPUT_BOUNDS:
            # Marker addresses come from the linker. Runtime definitions
            # remain visible in the separate missing-target inventory.
            continue
        if symbol not in declared:
            raise Refusal(f"{crate} uses undeclared target {symbol}")


def _suits(symbol, kind):
    if symbol[0] == "Marker" or symbol in LINUX_STACK:
        return False
    if symbol[0] == "Function" or symbol == ("Runtime", "Start"):
        return kind == "Code"
    if symbol[0] == "Shortcut":
        return kind == "Cache"
    return (symbol[0] == "ThreadLocal") == (kind == "ThreadLocal")


def _name_size(symbol, kind, name):
    if symbol[0] in ("Recipe", "Descriptors"):
        return 0
    if symbol[0] == "Static" and kind == "Constant" and b"-" in name.rpartition(b":")[2]:
        return 0
    return len(name) + {"Thunk": 6, "Shortcut": 9}.get(symbol[0], 0) + 1


@dataclass
class Layout:
    """Accumulate bounds over all definitions, including unused ones."""

    image_bytes: int = 8 * 4096
    name_bytes: int = 0
    max_alignment: int = 0
    has_near: bool = False

    def add(self, symbol, name, contents):
        kind = contents["kind"]
        if not _suits(symbol, kind):
            raise Refusal(f"invalid {kind} definition for {symbol}")
        size = len(contents["bytes"]) if "bytes" in contents else contents["size"]
        align = 1 if kind == "Code" else contents["align"]
        if type(size) is not int or size < 0:
            raise Refusal(f"invalid size for {symbol}")
        if type(align) is not int or align <= 0 or (1 << 63) % align:
            raise Refusal(f"invalid alignment for {symbol}")
        pointers = contents.get("pointers", ())
        offsets = []
        for pointer in pointers:
            offset, addend = pointer["offset"], pointer["addend"]
            if (type(offset) is not int or type(addend) is not int
                    or offset < 0 or offset + 8 > size or addend < 0 or addend > MAX_IMAGE_BYTES):
                raise Refusal(f"pointer outside layout bounds for {symbol}")
            offsets.append(offset)
        offsets.sort()
        if any(first + 8 > second for first, second in zip(offsets, offsets[1:])):
            raise Refusal(f"overlapping pointers for {symbol}")
        relocations = contents.get("relocations", ())
        for relocation in relocations:
            if "offset" in relocation:
                offset = relocation["offset"]
                width = 7 if relocation["field"][0] in ("Address", "AddressOrStub") else 4
                if type(offset) is not int or offset < 0 or offset + width > size:
                    raise Refusal(f"relocation outside code bounds for {symbol}")
        self.image_bytes += (size + align - 1 + 15) // 16 * 16 + 24 * len(pointers)
        self.max_alignment = max(self.max_alignment, align)
        if size:
            self.name_bytes += _name_size(symbol, kind, name)
        if any(r["field"][0] in ("Near", "Address") for r in relocations):
            self.has_near = True

    def validate(self):
        if self.image_bytes > MAX_IMAGE_BYTES:
            raise Refusal("baseline image exceeds maximum size")
        if self.max_alignment > MAX_IMAGE_BYTES - self.image_bytes + 4096:
            raise Refusal("baseline image leaves insufficient alignment space")
        if self.name_bytes >= MAX_NAME_BYTES:
            raise Refusal("baseline symbol table exceeds name limit")
        if self.has_near and self.image_bytes > MAX_OFFSET:
            raise Refusal("baseline image exceeds near relocation range")
