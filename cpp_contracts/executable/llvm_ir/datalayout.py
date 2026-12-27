"""LLVM DataLayout parser and ABI/type layout calculator for M2 correspondence.

Implements the LLVM Language Reference data layout specification for scalar
types, pointers (including opaque `ptr` and address spaces), arrays, structs
(standard and packed), enum discriminants, and constant/symbolic GEP byte
offset computation.
"""

from __future__ import annotations

from dataclasses import dataclass
import math
import re
from typing import Mapping, Sequence


class DataLayoutError(ValueError):
    """Malformed LLVM datalayout string or unresolvable type layout."""


@dataclass(frozen=True)
class AlignmentSpec:
    abi_bits: int
    pref_bits: int

    @property
    def abi_bytes(self) -> int:
        return max(1, (self.abi_bits + 7) // 8)

    @property
    def pref_bytes(self) -> int:
        return max(1, (self.pref_bits + 7) // 8)


@dataclass(frozen=True)
class PointerLayout:
    address_space: int
    size_bits: int
    abi_bits: int
    pref_bits: int
    index_bits: int

    @property
    def size_bytes(self) -> int:
        return (self.size_bits + 7) // 8

    @property
    def abi_bytes(self) -> int:
        return max(1, (self.abi_bits + 7) // 8)


# LLVM Language Reference defaults when entries are omitted from target datalayout.
_DEFAULT_INT_ALIGNMENTS: dict[int, AlignmentSpec] = {
    1: AlignmentSpec(8, 8),
    8: AlignmentSpec(8, 8),
    16: AlignmentSpec(16, 16),
    32: AlignmentSpec(32, 32),
    64: AlignmentSpec(32, 64),
}

_DEFAULT_FLOAT_ALIGNMENTS: dict[int, AlignmentSpec] = {
    16: AlignmentSpec(16, 16),
    32: AlignmentSpec(32, 32),
    64: AlignmentSpec(64, 64),
    80: AlignmentSpec(128, 128),
    128: AlignmentSpec(128, 128),
}

_DEFAULT_POINTER = PointerLayout(
    address_space=0,
    size_bits=64,
    abi_bits=64,
    pref_bits=64,
    index_bits=64,
)


@dataclass(frozen=True)
class DataLayout:
    raw: str
    endianness: str  # "little" or "big"
    mangling: str | None
    pointers: tuple[PointerLayout, ...]
    int_alignments: tuple[tuple[int, AlignmentSpec], ...]
    float_alignments: tuple[tuple[int, AlignmentSpec], ...]
    aggregate_alignment: AlignmentSpec
    stack_align_bits: int | None
    native_int_widths: tuple[int, ...]

    def pointer_layout(self, address_space: int = 0) -> PointerLayout:
        for spec in self.pointers:
            if spec.address_space == address_space:
                return spec
        if address_space == 0:
            return _DEFAULT_POINTER
        return PointerLayout(
            address_space=address_space,
            size_bits=self.pointer_layout(0).size_bits,
            abi_bits=self.pointer_layout(0).abi_bits,
            pref_bits=self.pointer_layout(0).pref_bits,
            index_bits=self.pointer_layout(0).index_bits,
        )

    @property
    def pointer_width_bits(self) -> int:
        return self.pointer_layout(0).size_bits

    @property
    def pointer_align_bytes(self) -> int:
        return self.pointer_layout(0).abi_bytes

    def int_align_bytes(self, bits: int) -> int:
        if bits <= 0:
            raise DataLayoutError(f"invalid integer bit width: {bits}")
        table = dict(_DEFAULT_INT_ALIGNMENTS)
        table.update(dict(self.int_alignments))
        if bits in table:
            return table[bits].abi_bytes
        # LLVM rule: next largest specified integer width, else largest specified.
        larger = [k for k in sorted(table) if k >= bits]
        chosen = table[larger[0]] if larger else table[max(table)]
        return chosen.abi_bytes

    def float_align_bytes(self, bits: int) -> int:
        table = dict(_DEFAULT_FLOAT_ALIGNMENTS)
        table.update(dict(self.float_alignments))
        if bits not in table:
            raise DataLayoutError(f"unsupported float width: {bits}")
        return table[bits].abi_bytes

    def to_dict(self) -> dict:
        ptr0 = self.pointer_layout(0)
        return {
            "raw": self.raw,
            "endianness": self.endianness,
            "mangling": self.mangling,
            "pointer_width_bits": ptr0.size_bits,
            "pointer_align_bytes": ptr0.abi_bytes,
            "stack_align_bits": self.stack_align_bits,
            "native_int_widths": list(self.native_int_widths),
        }

    @classmethod
    def parse(cls, spec: str) -> "DataLayout":
        if not isinstance(spec, str) or not spec.strip():
            raise DataLayoutError("target datalayout must be a nonempty string")
        endianness = "big"  # LLVM default is big-endian unless 'e' is present
        mangling: str | None = None
        pointers: dict[int, PointerLayout] = {}
        int_aligns: dict[int, AlignmentSpec] = {}
        float_aligns: dict[int, AlignmentSpec] = {}
        agg_align = AlignmentSpec(0, 64)
        stack_align: int | None = None
        native_widths: tuple[int, ...] = ()

        for token in spec.strip().split("-"):
            if not token:
                continue
            if token == "e":
                endianness = "little"
            elif token == "E":
                endianness = "big"
            elif token.startswith("m:"):
                mangling = token[2:]
            elif token.startswith("p"):
                match = re.fullmatch(
                    r"p(\d*):(\d+):(\d+)(?::(\d+))?(?::(\d+))?", token
                )
                if not match:
                    raise DataLayoutError(f"malformed pointer layout token: {token!r}")
                as_num = int(match.group(1)) if match.group(1) else 0
                size_b = int(match.group(2))
                abi_b = int(match.group(3))
                pref_b = int(match.group(4)) if match.group(4) else abi_b
                idx_b = int(match.group(5)) if match.group(5) else size_b
                pointers[as_num] = PointerLayout(as_num, size_b, abi_b, pref_b, idx_b)
            elif token.startswith("i"):
                match = re.fullmatch(r"i(\d+):(\d+)(?::(\d+))?", token)
                if not match:
                    raise DataLayoutError(f"malformed integer layout token: {token!r}")
                width = int(match.group(1))
                abi_b = int(match.group(2))
                pref_b = int(match.group(3)) if match.group(3) else abi_b
                int_aligns[width] = AlignmentSpec(abi_b, pref_b)
            elif token.startswith("f"):
                match = re.fullmatch(r"f(\d+):(\d+)(?::(\d+))?", token)
                if not match:
                    raise DataLayoutError(f"malformed float layout token: {token!r}")
                width = int(match.group(1))
                abi_b = int(match.group(2))
                pref_b = int(match.group(3)) if match.group(3) else abi_b
                float_aligns[width] = AlignmentSpec(abi_b, pref_b)
            elif token.startswith("a:"):
                match = re.fullmatch(r"a:(\d+)(?::(\d+))?", token)
                if not match:
                    raise DataLayoutError(f"malformed aggregate layout token: {token!r}")
                abi_b = int(match.group(1))
                pref_b = int(match.group(2)) if match.group(2) else abi_b
                agg_align = AlignmentSpec(abi_b, pref_b)
            elif token.startswith("S"):
                match = re.fullmatch(r"S(\d+)", token)
                if not match:
                    raise DataLayoutError(f"malformed stack alignment token: {token!r}")
                stack_align = int(match.group(1))
            elif token.startswith("n"):
                parts = token[1:].split(":")
                if not all(p.isdigit() for p in parts):
                    raise DataLayoutError(f"malformed native width token: {token!r}")
                native_widths = tuple(int(p) for p in parts)
            elif token[0] in {"v", "F", "P", "G", "A", "ni"} or token.startswith("ni:"):
                # Recognized secondary LLVM datalayout attributes (vectors, function ptr, etc.).
                continue
            else:
                raise DataLayoutError(f"unrecognized datalayout token: {token!r}")

        if 0 not in pointers:
            pointers[0] = _DEFAULT_POINTER

        return cls(
            raw=spec.strip(),
            endianness=endianness,
            mangling=mangling,
            pointers=tuple(pointers[k] for k in sorted(pointers)),
            int_alignments=tuple(sorted(int_aligns.items())),
            float_alignments=tuple(sorted(float_aligns.items())),
            aggregate_alignment=agg_align,
            stack_align_bits=stack_align,
            native_int_widths=native_widths,
        )


@dataclass(frozen=True)
class LlvmType:
    kind: str  # void | int | ptr | float | array | struct | named | opaque
    bits: int | None = None
    address_space: int = 0
    count: int | None = None
    element: "LlvmType | None" = None
    fields: tuple["LlvmType", ...] = ()
    packed: bool = False
    name: str | None = None

    def format(self) -> str:
        if self.kind == "void":
            return "void"
        if self.kind == "int":
            return f"i{self.bits}"
        if self.kind == "ptr":
            return "ptr" if self.address_space == 0 else f"ptr addrspace({self.address_space})"
        if self.kind == "float":
            return {16: "half", 32: "float", 64: "double", 80: "x86_fp80", 128: "fp128"}[self.bits]
        if self.kind == "array":
            return f"[{self.count} x {self.element.format()}]"
        if self.kind == "struct":
            inner = ", ".join(f.format() for f in self.fields)
            return f"<{{ {inner} }}>" if self.packed else f"{{ {inner} }}"
        if self.kind == "named":
            return self.name or "%<unnamed>"
        if self.kind == "opaque":
            return "opaque"
        raise DataLayoutError(f"unknown LlvmType kind: {self.kind!r}")


def _split_top_level(text: str, sep: str = ",") -> list[str]:
    parts: list[str] = []
    depth = 0
    in_quotes = False
    current: list[str] = []
    i = 0
    while i < len(text):
        ch = text[i]
        if ch == '"' and (i == 0 or text[i - 1] != "\\"):
            in_quotes = not in_quotes
            current.append(ch)
        elif not in_quotes:
            if ch in "{[(<":
                depth += 1
                current.append(ch)
            elif ch in "}])>":
                depth -= 1
                current.append(ch)
            elif ch == sep and depth == 0:
                parts.append("".join(current).strip())
                current = []
            else:
                current.append(ch)
        else:
            current.append(ch)
        i += 1
    tail = "".join(current).strip()
    if tail:
        parts.append(tail)
    return parts


_FLOAT_BITS = {
    "half": 16,
    "bfloat": 16,
    "float": 32,
    "double": 64,
    "x86_fp80": 80,
    "fp128": 128,
}


def parse_llvm_type(text: str) -> LlvmType:
    s = text.strip()
    if not s:
        raise DataLayoutError("empty LLVM type")
    if s == "void":
        return LlvmType(kind="void")
    if s == "opaque":
        return LlvmType(kind="opaque")
    if s == "ptr":
        return LlvmType(kind="ptr", address_space=0)
    m_ptr = re.fullmatch(r"ptr\s+addrspace\((\d+)\)", s)
    if m_ptr:
        return LlvmType(kind="ptr", address_space=int(m_ptr.group(1)))
    m_int = re.fullmatch(r"i(\d+)", s)
    if m_int:
        bits = int(m_int.group(1))
        if bits <= 0:
            raise DataLayoutError(f"invalid integer type: {s!r}")
        return LlvmType(kind="int", bits=bits)
    if s in _FLOAT_BITS:
        return LlvmType(kind="float", bits=_FLOAT_BITS[s])
    if s.startswith("%"):
        return LlvmType(kind="named", name=s)
    if s.startswith("[") and s.endswith("]"):
        inner = s[1:-1].strip()
        m_arr = re.match(r"(\d+)\s+x\s+(.+)$", inner)
        if not m_arr:
            raise DataLayoutError(f"malformed array type: {s!r}")
        return LlvmType(
            kind="array",
            count=int(m_arr.group(1)),
            element=parse_llvm_type(m_arr.group(2)),
        )
    if s.startswith("<{") and s.endswith("}>"):
        inner = s[2:-2].strip()
        fields = tuple(parse_llvm_type(p) for p in _split_top_level(inner)) if inner else ()
        return LlvmType(kind="struct", fields=fields, packed=True)
    if s.startswith("{") and s.endswith("}"):
        inner = s[1:-1].strip()
        fields = tuple(parse_llvm_type(p) for p in _split_top_level(inner)) if inner else ()
        return LlvmType(kind="struct", fields=fields, packed=False)
    # Legacy typed pointer fallback (e.g., i8*)
    if s.endswith("*"):
        return LlvmType(kind="ptr", address_space=0)
    raise DataLayoutError(f"unsupported LLVM type: {s!r}")


@dataclass(frozen=True)
class TypeLayout:
    size_bytes: int
    abi_align_bytes: int
    field_offsets: tuple[int, ...] = ()


def align_up(offset: int, alignment: int) -> int:
    if alignment <= 1:
        return offset
    rem = offset % alignment
    return offset if rem == 0 else offset + (alignment - rem)


def resolve_type(ty: LlvmType, named_types: Mapping[str, LlvmType]) -> LlvmType:
    seen: set[str] = set()
    cur = ty
    while cur.kind == "named":
        if cur.name is None or cur.name in seen or cur.name not in named_types:
            raise DataLayoutError(f"unresolved or cyclic named LLVM type: {cur.name!r}")
        seen.add(cur.name)
        cur = named_types[cur.name]
    return cur


def compute_type_layout(
    ty: LlvmType,
    datalayout: DataLayout,
    named_types: Mapping[str, LlvmType] | None = None,
) -> TypeLayout:
    named = named_types or {}
    resolved = resolve_type(ty, named)
    if resolved.kind == "void":
        return TypeLayout(size_bytes=0, abi_align_bytes=1)
    if resolved.kind == "opaque":
        raise DataLayoutError("cannot compute layout of opaque LLVM type")
    if resolved.kind == "int":
        assert resolved.bits is not None
        store_bytes = max(1, (resolved.bits + 7) // 8)
        align_b = datalayout.int_align_bytes(resolved.bits)
        # ABI allocation size is rounded up to ABI alignment for scalars >= 8 bits
        alloc_size = align_up(store_bytes, align_b) if resolved.bits >= 8 else store_bytes
        return TypeLayout(size_bytes=alloc_size, abi_align_bytes=align_b)
    if resolved.kind == "ptr":
        ptr = datalayout.pointer_layout(resolved.address_space)
        return TypeLayout(size_bytes=ptr.size_bytes, abi_align_bytes=ptr.abi_bytes)
    if resolved.kind == "float":
        assert resolved.bits is not None
        align_b = datalayout.float_align_bytes(resolved.bits)
        size_b = align_up((resolved.bits + 7) // 8, align_b)
        return TypeLayout(size_bytes=size_b, abi_align_bytes=align_b)
    if resolved.kind == "array":
        assert resolved.element is not None and resolved.count is not None
        elem_layout = compute_type_layout(resolved.element, datalayout, named)
        stride = align_up(elem_layout.size_bytes, elem_layout.abi_align_bytes)
        return TypeLayout(
            size_bytes=stride * resolved.count,
            abi_align_bytes=elem_layout.abi_align_bytes,
        )
    if resolved.kind == "struct":
        offset = 0
        max_align = 1 if resolved.packed else max(1, datalayout.aggregate_alignment.abi_bytes)
        offsets: list[int] = []
        for field_ty in resolved.fields:
            fl = compute_type_layout(field_ty, datalayout, named)
            field_align = 1 if resolved.packed else fl.abi_align_bytes
            offset = align_up(offset, field_align)
            offsets.append(offset)
            offset += fl.size_bytes
            if not resolved.packed and fl.abi_align_bytes > max_align:
                max_align = fl.abi_align_bytes
        total_size = offset if resolved.packed else align_up(offset, max_align)
        return TypeLayout(
            size_bytes=total_size,
            abi_align_bytes=max_align,
            field_offsets=tuple(offsets),
        )
    raise DataLayoutError(f"cannot compute layout for type kind: {resolved.kind!r}")


@dataclass(frozen=True)
class GepOffsetResult:
    const_offset_bytes: int
    # ((operand_name, index_bits, stride_bytes), ...)
    dynamic_terms: tuple[tuple[str, int, int], ...]
    result_element_type: LlvmType

    @property
    def is_constant(self) -> bool:
        return not self.dynamic_terms


def _parse_int_literal(token: str, bits: int | None = None) -> int | None:
    s = token.strip()
    if re.fullmatch(r"-?\d+", s):
        val = int(s)
        if bits is not None and bits > 0:
            mask = (1 << bits) - 1
            val &= mask
            sign = 1 << (bits - 1)
            if val & sign:
                val -= 1 << bits
        return val
    return None


def compute_gep_offset(
    base_type: LlvmType,
    indices: Sequence[tuple[LlvmType, str]],
    datalayout: DataLayout,
    named_types: Mapping[str, LlvmType] | None = None,
) -> GepOffsetResult:
    """Compute exact byte offset (constant + typed dynamic stride terms) of an LLVM GEP."""
    if not indices:
        raise DataLayoutError("GEP requires at least one index")
    named = named_types or {}
    const_offset = 0
    dynamic_terms: list[tuple[str, int, int]] = []

    # First index steps over base_type elements (signed index per LLVM LangRef).
    first_ty, first_tok = indices[0]
    if first_ty.kind != "int" or first_ty.bits is None:
        raise DataLayoutError(f"GEP index must have integer type, got {first_ty.format()!r}")
    first_layout = compute_type_layout(base_type, datalayout, named)
    first_stride = align_up(first_layout.size_bytes, first_layout.abi_align_bytes)
    first_val = _parse_int_literal(first_tok, first_ty.bits)
    if first_val is not None:
        const_offset += first_val * first_stride
    else:
        dynamic_terms.append((first_tok.strip(), first_ty.bits, first_stride))

    current_ty = resolve_type(base_type, named)
    for idx_ty, idx_operand in indices[1:]:
        if idx_ty.kind != "int" or idx_ty.bits is None:
            raise DataLayoutError(f"GEP index must have integer type, got {idx_ty.format()!r}")
        idx_val = _parse_int_literal(idx_operand, idx_ty.bits)
        if current_ty.kind == "struct":
            if idx_val is None or idx_val < 0 or idx_val >= len(current_ty.fields):
                raise DataLayoutError(
                    f"struct GEP requires constant in-range field index, got {idx_operand!r}"
                )
            layout = compute_type_layout(current_ty, datalayout, named)
            const_offset += layout.field_offsets[idx_val]
            current_ty = resolve_type(current_ty.fields[idx_val], named)
        elif current_ty.kind == "array":
            assert current_ty.element is not None
            elem_layout = compute_type_layout(current_ty.element, datalayout, named)
            stride = align_up(elem_layout.size_bytes, elem_layout.abi_align_bytes)
            if idx_val is not None:
                const_offset += idx_val * stride
            else:
                dynamic_terms.append((idx_operand.strip(), idx_ty.bits, stride))
            current_ty = resolve_type(current_ty.element, named)
        else:
            raise DataLayoutError(
                f"cannot index further into non-aggregate LLVM type {current_ty.format()!r}"
            )

    return GepOffsetResult(
        const_offset_bytes=const_offset,
        dynamic_terms=tuple(dynamic_terms),
        result_element_type=current_ty,
    )


def alignment_divides(guaranteed_align: int, required_align: int) -> bool:
    """Return True iff required_align is a positive power of two dividing guaranteed_align."""
    if required_align <= 0 or guaranteed_align <= 0:
        return False
    if (required_align & (required_align - 1)) != 0:
        return False
    return required_align <= guaranteed_align and (guaranteed_align % required_align) == 0


def is_power_of_two(value: int) -> bool:
    return value > 0 and (value & (value - 1)) == 0 and math.isfinite(value)
