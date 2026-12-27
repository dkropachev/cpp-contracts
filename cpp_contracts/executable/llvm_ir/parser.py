"""Real textual LLVM IR (.ll) parser and canonicalizer.

Parses textual LLVM IR emitted by Clang (`clang++ -S -emit-llvm`) and rustc
(`rustc --emit=llvm-ir`) across both unoptimized (`-O0`) and optimized
(`-O2`/`-O3`) profiles. Preserves data layout, target triple, struct types,
calling conventions, parameter/return attributes (`align`, `noundef`, `nonnull`,
`noalias`, `dereferenceable`, `readonly`, `captures`, `range`), instruction
flags (`nsw`, `nuw`, `exact`, `inbounds`, `nusw`, `disjoint`, `samesign`),
metadata attachments (`!dbg`, `!tbaa`, `!noundef`, `!alias.scope`, `!noalias`),
LLVM intrinsics, basic blocks, SSA instructions, and inlined/split provenance.
Unrecognized instructions are retained verbatim (`opcode="unknown"`) so
downstream verification fails closed rather than silently dropping semantics.
"""

from __future__ import annotations

from dataclasses import dataclass, field
import hashlib
import json
import re
from typing import Any

from .datalayout import DataLayout, DataLayoutError, LlvmType, parse_llvm_type


class LlvmParseError(ValueError):
    """Malformed textual LLVM IR input."""


@dataclass(frozen=True)
class AttrValue:
    name: str
    value: str | None = None

    def to_dict(self) -> dict[str, Any]:
        return {"name": self.name, "value": self.value}


@dataclass(frozen=True)
class LlvmParam:
    name: str  # e.g. "%0", "%b"
    ty: LlvmType
    attrs: tuple[AttrValue, ...] = ()

    def has_attr(self, name: str) -> bool:
        return any(a.name == name for a in self.attrs)

    def attr_int(self, name: str) -> int | None:
        for a in self.attrs:
            if a.name == name and a.value is not None and a.value.isdigit():
                return int(a.value)
        return None

    def to_dict(self) -> dict[str, Any]:
        return {
            "name": self.name,
            "type": self.ty.format(),
            "attrs": [a.to_dict() for a in self.attrs],
        }


@dataclass(frozen=True)
class LlvmInstruction:
    opcode: str
    dest: str | None
    flags: tuple[str, ...]
    operands: dict[str, Any]
    metadata: tuple[tuple[str, str], ...]
    raw: str

    def has_flag(self, flag: str) -> bool:
        return flag in self.flags

    def metadata_dict(self) -> dict[str, str]:
        return dict(self.metadata)

    def to_dict(self) -> dict[str, Any]:
        return {
            "opcode": self.opcode,
            "dest": self.dest,
            "flags": list(self.flags),
            "operands": self.operands,
            "metadata": [{"kind": k, "ref": v} for k, v in self.metadata],
        }


@dataclass(frozen=True)
class LlvmBasicBlock:
    label: str
    instructions: tuple[LlvmInstruction, ...]

    def to_dict(self) -> dict[str, Any]:
        return {
            "label": self.label,
            "instructions": [i.to_dict() for i in self.instructions],
        }


@dataclass(frozen=True)
class LlvmFunction:
    name: str  # without leading '@'
    calling_conv: str
    return_type: LlvmType
    return_attrs: tuple[AttrValue, ...]
    params: tuple[LlvmParam, ...]
    attr_group_refs: tuple[str, ...]
    blocks: tuple[LlvmBasicBlock, ...]
    is_declaration: bool = False
    is_variadic: bool = False
    linkage: str | None = None
    personality: str | None = None
    metadata: tuple[tuple[str, str], ...] = ()
    raw_header: str = ""
    unsupported_types: tuple[str, ...] = ()

    def all_instructions(self) -> list[LlvmInstruction]:
        out: list[LlvmInstruction] = []
        for bb in self.blocks:
            out.extend(bb.instructions)
        return out

    def has_return_attr(self, name: str) -> bool:
        return any(a.name == name for a in self.return_attrs)

    def canonical_dict(self) -> dict[str, Any]:
        return {
            "name": self.name,
            "is_declaration": self.is_declaration,
            "is_variadic": self.is_variadic,
            "linkage": self.linkage,
            "calling_conv": self.calling_conv,
            "return_type": self.return_type.format(),
            "return_attrs": [a.to_dict() for a in self.return_attrs],
            "params": [p.to_dict() for p in self.params],
            "attr_group_refs": list(self.attr_group_refs),
            "personality": self.personality,
            "metadata": [{"kind": k, "ref": v} for k, v in self.metadata],
            "blocks": [b.to_dict() for b in self.blocks],
        }

    def canonical_digest(self) -> str:
        payload = json.dumps(self.canonical_dict(), sort_keys=True, separators=(",", ":"))
        return hashlib.sha256(payload.encode()).hexdigest()


@dataclass(frozen=True)
class DebugSubprogram:
    ref: str
    name: str
    linkage_name: str | None = None


@dataclass(frozen=True)
class DebugLocation:
    ref: str
    line: int
    column: int
    scope: str | None
    inlined_at: str | None


@dataclass(frozen=True)
class LlvmModule:
    source_filename: str | None
    target_datalayout: str | None
    target_triple: str | None
    datalayout: DataLayout | None
    named_types: dict[str, LlvmType]
    attribute_groups: dict[str, tuple[str, ...]]
    functions: dict[str, LlvmFunction]
    declarations: dict[str, LlvmFunction]
    metadata_nodes: dict[str, str]
    subprograms: dict[str, DebugSubprogram]
    debug_locations: dict[str, DebugLocation]
    raw_sha256: str
    module_asm: tuple[str, ...] = ()
    globals: dict[str, dict[str, Any]] = field(default_factory=dict)
    aliases: dict[str, str] = field(default_factory=dict)
    unsupported_module_items: tuple[str, ...] = ()

    def inlined_callees(self, fn_name: str) -> list[dict[str, Any]]:
        """Extract inlined callee provenance from !dbg / !DILocation(inlinedAt: ...) metadata."""
        fn = self.functions.get(fn_name)
        if fn is None:
            return []
        seen: set[tuple[str, str]] = set()
        records: list[dict[str, Any]] = []
        for bb in fn.blocks:
            for inst in bb.instructions:
                dbg_ref = inst.metadata_dict().get("!dbg")
                if not dbg_ref or dbg_ref not in self.debug_locations:
                    continue
                loc = self.debug_locations[dbg_ref]
                if loc.inlined_at is None:
                    continue
                # Walk scope up to DISubprogram if present
                sub = self.subprograms.get(loc.scope or "")
                callee_name = sub.linkage_name or sub.name if sub else (loc.scope or "unknown")
                key = (callee_name, loc.inlined_at)
                if key not in seen:
                    seen.add(key)
                    records.append({
                        "callee": callee_name,
                        "debug_ref": dbg_ref,
                        "line": loc.line,
                        "column": loc.column,
                        "inlined_at": loc.inlined_at,
                    })
        return records

    def split_fragments(self, fn_name: str) -> list[str]:
        """Detect outlined/split/cold LLVM function fragments associated with fn_name."""
        prefixes = (f"{fn_name}.cold", f"{fn_name}.part.", f"{fn_name}.llvm.", f"{fn_name}.resume", f"{fn_name}.destroy")
        found = [
            name for name in sorted(self.functions)
            if name != fn_name and any(name.startswith(p) for p in prefixes)
        ]
        return found

    def canonical_dict(self) -> dict[str, Any]:
        return {
            "source_filename": self.source_filename,
            "target_datalayout": self.target_datalayout,
            "target_triple": self.target_triple,
            "named_types": {k: v.format() for k, v in sorted(self.named_types.items())},
            "functions": {k: v.canonical_dict() for k, v in sorted(self.functions.items())},
            "declarations": {k: v.canonical_dict() for k, v in sorted(self.declarations.items())},
        }

    def canonical_digest(self) -> str:
        payload = json.dumps(self.canonical_dict(), sort_keys=True, separators=(",", ":"))
        return hashlib.sha256(payload.encode()).hexdigest()


def _strip_comment(line: str) -> str:
    in_quotes = False
    for i, ch in enumerate(line):
        if ch == '"' and (i == 0 or line[i - 1] != "\\"):
            in_quotes = not in_quotes
        elif ch == ";" and not in_quotes:
            return line[:i]
    return line


def _split_top_level(text: str, sep: str = ",") -> list[str]:
    parts: list[str] = []
    depth = 0
    in_quotes = False
    cur: list[str] = []
    for i, ch in enumerate(text):
        if ch == '"' and (i == 0 or text[i - 1] != "\\"):
            in_quotes = not in_quotes
            cur.append(ch)
        elif not in_quotes:
            if ch in "([{<":
                depth += 1
                cur.append(ch)
            elif ch in ")]}>":
                depth -= 1
                cur.append(ch)
            elif ch == sep and depth == 0:
                parts.append("".join(cur).strip())
                cur = []
            else:
                cur.append(ch)
        else:
            cur.append(ch)
    tail = "".join(cur).strip()
    if tail:
        parts.append(tail)
    return parts


def _tokenize_with_parens(text: str) -> list[str]:
    """Split whitespace-separated LLVM tokens while keeping balanced (...) / {...} / [...] / "..." together."""
    tokens: list[str] = []
    cur: list[str] = []
    depth = 0
    in_quotes = False
    i = 0
    while i < len(text):
        ch = text[i]
        if ch == '"' and (i == 0 or text[i - 1] != "\\"):
            in_quotes = not in_quotes
            cur.append(ch)
        elif not in_quotes:
            if ch in "([{<":
                depth += 1
                cur.append(ch)
            elif ch in ")]}>":
                depth -= 1
                cur.append(ch)
            elif ch.isspace() and depth == 0:
                if cur:
                    tokens.append("".join(cur))
                    cur = []
            else:
                cur.append(ch)
        else:
            cur.append(ch)
        i += 1
    if cur:
        tokens.append("".join(cur))
    return tokens


_LINKAGE_WORDS = frozenset({
    "private", "internal", "available_externally", "linkonce", "weak", "common",
    "appending", "extern_weak", "linkonce_odr", "weak_odr", "external",
})
_PREEMPTION_WORDS = frozenset({"dso_preemptable", "dso_local"})
_VISIBILITY_WORDS = frozenset({"default", "hidden", "protected"})
_DLL_WORDS = frozenset({"dllimport", "dllexport"})
_CCONV_WORDS = frozenset({
    "ccc", "fastcc", "coldcc", "tailcc", "swiftcc", "swifttailcc",
    "preserve_mostcc", "preserve_allcc", "x86_64_sysvcc", "win64cc",
    "ghccc", "anyregcc", "webkit_jscc", "cxx_fast_tlscc", "aarch64_vector_pcs",
})
_SIMPLE_ATTRS = frozenset({
    "noundef", "nonnull", "noalias", "nofree", "readonly", "writeonly",
    "readnone", "nocapture", "zeroext", "signext", "inreg", "returned",
    "swiftself", "swifterror", "immarg", "nest", "writable", "dead_on_unwind",
    "dead_on_return", "noext", "nopoison",
})
_PAREN_ATTR_PREFIXES = (
    "dereferenceable(", "dereferenceable_or_null(", "byval(", "sret(",
    "byref(", "preallocated(", "inalloca(", "alignstack(", "range(",
    "captures(", "initializes(", "elementtype(", "nofpclass(", "dead_on_return(",
)


def _consume_attr_tokens(tokens: list[str], idx: int) -> tuple[list[AttrValue], int]:
    attrs: list[AttrValue] = []
    while idx < len(tokens):
        tok = tokens[idx]
        if tok in _SIMPLE_ATTRS:
            attrs.append(AttrValue(tok))
            idx += 1
        elif tok == "align" and idx + 1 < len(tokens) and tokens[idx + 1].isdigit():
            attrs.append(AttrValue("align", tokens[idx + 1]))
            idx += 2
        elif tok.startswith("align(") and tok.endswith(")"):
            attrs.append(AttrValue("align", tok[6:-1].strip()))
            idx += 1
        elif any(tok.startswith(p) for p in _PAREN_ATTR_PREFIXES):
            open_idx = tok.index("(")
            attrs.append(AttrValue(tok[:open_idx], tok[open_idx + 1:-1].strip()))
            idx += 1
        else:
            break
    return attrs, idx


def _safe_parse_type(text: str, unsupported_out: list[str] | None = None) -> LlvmType:
    try:
        return parse_llvm_type(text)
    except DataLayoutError:
        if unsupported_out is not None:
            unsupported_out.append(text.strip())
        return LlvmType(kind="opaque", name=text.strip())


def _parse_type_from_tokens(
    tokens: list[str], idx: int, unsupported_out: list[str] | None = None
) -> tuple[LlvmType, int]:
    if idx >= len(tokens):
        raise LlvmParseError("expected LLVM type")
    tok = tokens[idx]
    if tok == "ptr" and idx + 1 < len(tokens) and tokens[idx + 1].startswith("addrspace("):
        return _safe_parse_type(f"{tok} {tokens[idx + 1]}", unsupported_out), idx + 2
    return _safe_parse_type(tok, unsupported_out), idx + 1


def _parse_param(
    param_text: str, unnamed_index: int, unsupported_out: list[str] | None = None
) -> tuple[LlvmParam, int]:
    tokens = _tokenize_with_parens(param_text.strip())
    if not tokens:
        raise LlvmParseError("empty parameter in LLVM signature")
    ty, idx = _parse_type_from_tokens(tokens, 0, unsupported_out)
    attrs, idx = _consume_attr_tokens(tokens, idx)
    if idx < len(tokens) and tokens[idx].startswith("%"):
        name = tokens[idx]
        idx += 1
        extra_attrs, idx = _consume_attr_tokens(tokens, idx)
        attrs.extend(extra_attrs)
        return LlvmParam(name=name, ty=ty, attrs=tuple(attrs)), unnamed_index
    # Declaration parameter without explicit name
    name = f"%{unnamed_index}"
    return LlvmParam(name=name, ty=ty, attrs=tuple(attrs)), unnamed_index + 1


def _extract_metadata(text: str) -> tuple[str, tuple[tuple[str, str], ...]]:
    """Strip trailing `, !kind !ref` metadata attachments from an LLVM instruction."""
    parts = _split_top_level(text, ",")
    kept: list[str] = []
    meta: list[tuple[str, str]] = []
    for part in parts:
        m = re.fullmatch(r"(![A-Za-z0-9_.-]+)\s+(![0-9]+|!\{.*\})", part)
        if m:
            meta.append((m.group(1), m.group(2)))
        else:
            kept.append(part)
    return ", ".join(kept), tuple(meta)


def _extract_name(sym: str) -> str:
    s = sym.strip()
    if s.startswith("@"):
        s = s[1:]
    if s.startswith('"') and s.endswith('"'):
        s = s[1:-1]
    return s


def _parse_function_header(header_line: str, is_declaration: bool) -> LlvmFunction:
    raw = header_line.strip()
    work = raw
    if work.endswith("{"):
        work = work[:-1].strip()
    prefix = "declare" if is_declaration else "define"
    if not work.startswith(prefix):
        raise LlvmParseError(f"expected {prefix}: {raw!r}")
    rest = work[len(prefix):].strip()

    # Locate `@name(...)`
    at_pos = rest.find("@")
    if at_pos == -1:
        raise LlvmParseError(f"missing function symbol '@' in: {raw!r}")
    before_at = rest[:at_pos].strip()
    after_at = rest[at_pos:]

    paren_start = after_at.find("(")
    if paren_start == -1:
        raise LlvmParseError(f"missing '(' in function header: {raw!r}")
    fn_name = _extract_name(after_at[:paren_start])

    # Find matching ')'
    depth = 0
    in_quotes = False
    paren_end = -1
    for i in range(paren_start, len(after_at)):
        ch = after_at[i]
        if ch == '"' and (i == 0 or after_at[i - 1] != "\\"):
            in_quotes = not in_quotes
        elif not in_quotes:
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth == 0:
                    paren_end = i
                    break
    if paren_end == -1:
        raise LlvmParseError(f"unmatched '(' in function header: {raw!r}")

    params_str = after_at[paren_start + 1:paren_end].strip()
    tail_str = after_at[paren_end + 1:].strip()

    # Parse prefix before @name: linkage, preemption, visibility, dll, cconv, ret attrs, ret type
    tokens = _tokenize_with_parens(before_at)
    idx = 0
    linkage: str | None = None
    calling_conv = "ccc"
    while idx < len(tokens):
        tok = tokens[idx]
        if tok in _LINKAGE_WORDS:
            linkage = tok
            idx += 1
        elif tok in _PREEMPTION_WORDS or tok in _VISIBILITY_WORDS or tok in _DLL_WORDS:
            idx += 1
        elif tok in _CCONV_WORDS:
            calling_conv = tok
            idx += 1
        elif tok == "cc" and idx + 1 < len(tokens):
            calling_conv = f"cc {tokens[idx + 1]}"
            idx += 2
        else:
            break

    unsupported_types: list[str] = []
    ret_attrs, idx = _consume_attr_tokens(tokens, idx)
    ret_ty, idx = _parse_type_from_tokens(tokens, idx, unsupported_types)
    more_ret_attrs, idx = _consume_attr_tokens(tokens, idx)
    ret_attrs.extend(more_ret_attrs)

    # Parse parameters (explicitly tracking variadic `...`!)
    params: list[LlvmParam] = []
    unnamed_counter = 0
    is_variadic = False
    if params_str:
        for ptxt in _split_top_level(params_str, ","):
            if ptxt == "...":
                is_variadic = True
                continue
            param, unnamed_counter = _parse_param(ptxt, unnamed_counter, unsupported_types)
            params.append(param)

    # Parse trailing attributes, personality, metadata
    tail_tokens = _tokenize_with_parens(tail_str)
    attr_refs: list[str] = []
    personality: str | None = None
    fn_meta: list[tuple[str, str]] = []
    t_idx = 0
    while t_idx < len(tail_tokens):
        tok = tail_tokens[t_idx]
        if tok.startswith("#"):
            attr_refs.append(tok)
            t_idx += 1
        elif tok == "personality" and t_idx + 2 < len(tail_tokens):
            personality = tail_tokens[t_idx + 2]
            t_idx += 3
        elif tok.startswith("!") and t_idx + 1 < len(tail_tokens):
            fn_meta.append((tok, tail_tokens[t_idx + 1]))
            t_idx += 2
        else:
            t_idx += 1

    return LlvmFunction(
        name=fn_name,
        calling_conv=calling_conv,
        return_type=ret_ty,
        return_attrs=tuple(ret_attrs),
        params=tuple(params),
        attr_group_refs=tuple(attr_refs),
        blocks=(),
        is_declaration=is_declaration,
        is_variadic=is_variadic,
        linkage=linkage,
        personality=personality,
        metadata=tuple(fn_meta),
        raw_header=raw,
        unsupported_types=tuple(unsupported_types),
    )


def _split_type_and_value(text: str) -> tuple[str, str]:
    tokens = _tokenize_with_parens(text.strip())
    if len(tokens) < 2:
        raise LlvmParseError(f"expected '<type> <value>', got {text!r}")
    if tokens[0] == "ptr" and tokens[1].startswith("addrspace(") and len(tokens) >= 3:
        return f"{tokens[0]} {tokens[1]}", " ".join(tokens[2:])
    return tokens[0], " ".join(tokens[1:])


_BINOP_OPCODES = frozenset({
    "add", "sub", "mul", "udiv", "sdiv", "urem", "srem",
    "shl", "lshr", "ashr", "and", "or", "xor",
})
_BINOP_FLAGS = frozenset({"nuw", "nsw", "exact", "disjoint"})
_CAST_OPCODES = frozenset({
    "zext", "sext", "trunc", "bitcast", "ptrtoint", "inttoptr", "addrspacecast",
})
_CAST_FLAGS = frozenset({"nneg", "nuw", "nsw"})


def _parse_instruction(raw_inst: str) -> LlvmInstruction:
    line = raw_inst.strip()
    dest: str | None = None
    body = line

    # Check for `%dest = ...`
    m_assign = re.match(r"^(%[^\s=]+)\s*=\s*(.+)$", body, re.DOTALL)
    if m_assign:
        dest = m_assign.group(1)
        body = m_assign.group(2).strip()

    body_no_meta, metadata = _extract_metadata(body)
    tokens = _tokenize_with_parens(body_no_meta)
    if not tokens:
        return LlvmInstruction("unknown", dest, (), {"raw": line}, metadata, line)

    idx = 0
    prefix_flags: list[str] = []
    if tokens[0] in {"tail", "musttail", "notail"} and len(tokens) > 1 and tokens[1] == "call":
        prefix_flags.append(tokens[0])
        idx = 1
    opcode = tokens[idx]

    # 1. Binary arithmetic / bitwise / shift
    if opcode in _BINOP_OPCODES:
        i = idx + 1
        flags = list(prefix_flags)
        while i < len(tokens) and tokens[i] in _BINOP_FLAGS:
            flags.append(tokens[i])
            i += 1
        rest = " ".join(tokens[i:])
        parts = _split_top_level(rest, ",")
        if len(parts) == 2:
            ty_str, lhs = _split_type_and_value(parts[0])
            rhs = parts[1].strip()
            return LlvmInstruction(
                opcode=opcode,
                dest=dest,
                flags=tuple(flags),
                operands={"type": ty_str, "lhs": lhs, "rhs": rhs},
                metadata=metadata,
                raw=line,
            )

    # 2. icmp
    if opcode == "icmp":
        i = idx + 1
        flags = []
        if i < len(tokens) and tokens[i] == "samesign":
            flags.append("samesign")
            i += 1
        if i < len(tokens):
            pred = tokens[i]
            rest = " ".join(tokens[i + 1:])
            parts = _split_top_level(rest, ",")
            if len(parts) == 2:
                ty_str, lhs = _split_type_and_value(parts[0])
                rhs = parts[1].strip()
                return LlvmInstruction(
                    opcode="icmp",
                    dest=dest,
                    flags=tuple(flags),
                    operands={"predicate": pred, "type": ty_str, "lhs": lhs, "rhs": rhs},
                    metadata=metadata,
                    raw=line,
                )

    # 3. Casts (zext, sext, trunc, bitcast, ptrtoint, inttoptr)
    if opcode in _CAST_OPCODES:
        i = idx + 1
        flags = []
        while i < len(tokens) and tokens[i] in _CAST_FLAGS:
            flags.append(tokens[i])
            i += 1
        rest = " ".join(tokens[i:])
        m_cast = re.match(r"^(.+?)\s+to\s+(.+)$", rest)
        if m_cast:
            src_ty, src_val = _split_type_and_value(m_cast.group(1))
            dst_ty = m_cast.group(2).strip()
            return LlvmInstruction(
                opcode=opcode,
                dest=dest,
                flags=tuple(flags),
                operands={"src_type": src_ty, "value": src_val, "dst_type": dst_ty},
                metadata=metadata,
                raw=line,
            )

    # 4. alloca
    if opcode == "alloca":
        rest = body_no_meta[len("alloca"):].strip()
        parts = _split_top_level(rest, ",")
        alloc_ty = parts[0].strip() if parts else ""
        align: int | None = None
        count: str | None = None
        for p in parts[1:]:
            p = p.strip()
            if p.startswith("align "):
                align = int(p.split()[1])
            elif p.startswith("addrspace("):
                continue
            else:
                count = p
        return LlvmInstruction(
            opcode="alloca",
            dest=dest,
            flags=(),
            operands={"type": alloc_ty, "count": count, "align": align},
            metadata=metadata,
            raw=line,
        )

    # 5. load
    if opcode == "load":
        i = idx + 1
        flags = []
        if i < len(tokens) and tokens[i] == "atomic":
            flags.append("atomic")
            i += 1
        if i < len(tokens) and tokens[i] == "volatile":
            flags.append("volatile")
            i += 1
        rest = " ".join(tokens[i:])
        parts = _split_top_level(rest, ",")
        if len(parts) >= 2:
            load_ty = parts[0].strip()
            ptr_ty, ptr_val = _split_type_and_value(parts[1])
            align = None
            for p in parts[2:]:
                p = p.strip()
                if p.startswith("align "):
                    align = int(p.split()[1])
            return LlvmInstruction(
                opcode="load",
                dest=dest,
                flags=tuple(flags),
                operands={"type": load_ty, "ptr_type": ptr_ty, "ptr": ptr_val, "align": align},
                metadata=metadata,
                raw=line,
            )

    # 6. store
    if opcode == "store":
        i = idx + 1
        flags = []
        if i < len(tokens) and tokens[i] == "atomic":
            flags.append("atomic")
            i += 1
        if i < len(tokens) and tokens[i] == "volatile":
            flags.append("volatile")
            i += 1
        rest = " ".join(tokens[i:])
        parts = _split_top_level(rest, ",")
        if len(parts) >= 2:
            val_ty, val = _split_type_and_value(parts[0])
            ptr_ty, ptr_val = _split_type_and_value(parts[1])
            align = None
            for p in parts[2:]:
                p = p.strip()
                if p.startswith("align "):
                    align = int(p.split()[1])
            return LlvmInstruction(
                opcode="store",
                dest=dest,
                flags=tuple(flags),
                operands={
                    "value_type": val_ty,
                    "value": val,
                    "ptr_type": ptr_ty,
                    "ptr": ptr_val,
                    "align": align,
                },
                metadata=metadata,
                raw=line,
            )

    # 7. getelementptr
    if opcode == "getelementptr":
        i = idx + 1
        flags = []
        while i < len(tokens) and tokens[i] in {"inbounds", "nusw", "nuw"}:
            flags.append(tokens[i])
            i += 1
        rest = " ".join(tokens[i:])
        parts = _split_top_level(rest, ",")
        if len(parts) >= 3:
            base_ty = parts[0].strip()
            ptr_ty, ptr_val = _split_type_and_value(parts[1])
            indices: list[dict[str, str]] = []
            for p in parts[2:]:
                idx_ty, idx_val = _split_type_and_value(p)
                indices.append({"type": idx_ty, "value": idx_val})
            return LlvmInstruction(
                opcode="getelementptr",
                dest=dest,
                flags=tuple(flags),
                operands={
                    "base_type": base_ty,
                    "ptr_type": ptr_ty,
                    "ptr": ptr_val,
                    "indices": indices,
                },
                metadata=metadata,
                raw=line,
            )

    # 8. br
    if opcode == "br":
        rest = body_no_meta[len("br"):].strip()
        parts = _split_top_level(rest, ",")
        if len(parts) == 1:
            target = parts[0].replace("label", "", 1).strip().lstrip("%")
            return LlvmInstruction(
                opcode="br",
                dest=None,
                flags=(),
                operands={"conditional": False, "target": target},
                metadata=metadata,
                raw=line,
            )
        if len(parts) == 3:
            _, cond = _split_type_and_value(parts[0])
            t_lbl = parts[1].replace("label", "", 1).strip().lstrip("%")
            f_lbl = parts[2].replace("label", "", 1).strip().lstrip("%")
            return LlvmInstruction(
                opcode="br",
                dest=None,
                flags=(),
                operands={
                    "conditional": True,
                    "condition": cond,
                    "true_target": t_lbl,
                    "false_target": f_lbl,
                },
                metadata=metadata,
                raw=line,
            )

    # 9. switch
    if opcode == "switch":
        m_sw = re.match(r"^switch\s+(.+?),\s*label\s+%?([^\s\[]+)\s*\[(.*)\]$", body_no_meta, re.DOTALL)
        if m_sw:
            val_ty, val = _split_type_and_value(m_sw.group(1))
            default_lbl = m_sw.group(2).strip().lstrip("%")
            cases_raw = m_sw.group(3).strip()
            cases: list[dict[str, str]] = []
            for m_case in re.finditer(r"(i\d+)\s+(-?\d+),\s*label\s+%?([^\s,]+)", cases_raw):
                cases.append({"type": m_case.group(1), "value": m_case.group(2), "target": m_case.group(3)})
            return LlvmInstruction(
                opcode="switch",
                dest=None,
                flags=(),
                operands={"type": val_ty, "value": val, "default": default_lbl, "cases": cases},
                metadata=metadata,
                raw=line,
            )

    # 10. phi
    if opcode == "phi":
        rest = body_no_meta[len("phi"):].strip()
        first_bracket = rest.find("[")
        if first_bracket != -1:
            phi_ty = rest[:first_bracket].strip()
            incoming: list[dict[str, str]] = []
            for m_inc in re.finditer(r"\[\s*([^,\]]+?)\s*,\s*%?([^\s\]]+)\s*\]", rest[first_bracket:]):
                incoming.append({"value": m_inc.group(1).strip(), "block": m_inc.group(2).strip().lstrip("%")})
            return LlvmInstruction(
                opcode="phi",
                dest=dest,
                flags=(),
                operands={"type": phi_ty, "incoming": incoming},
                metadata=metadata,
                raw=line,
            )

    # 11. select
    if opcode == "select":
        rest = body_no_meta[len("select"):].strip()
        parts = _split_top_level(rest, ",")
        if len(parts) == 3:
            _, cond = _split_type_and_value(parts[0])
            t_ty, t_val = _split_type_and_value(parts[1])
            _, f_val = _split_type_and_value(parts[2])
            return LlvmInstruction(
                opcode="select",
                dest=dest,
                flags=(),
                operands={"type": t_ty, "condition": cond, "true_value": t_val, "false_value": f_val},
                metadata=metadata,
                raw=line,
            )

    # 12. extractvalue / insertvalue
    if opcode == "extractvalue":
        rest = body_no_meta[len("extractvalue"):].strip()
        parts = _split_top_level(rest, ",")
        if len(parts) >= 2:
            agg_ty, agg_val = _split_type_and_value(parts[0])
            indices = [int(p.strip()) for p in parts[1:] if p.strip().isdigit()]
            return LlvmInstruction(
                opcode="extractvalue",
                dest=dest,
                flags=(),
                operands={"agg_type": agg_ty, "value": agg_val, "indices": indices},
                metadata=metadata,
                raw=line,
            )

    if opcode == "insertvalue":
        rest = body_no_meta[len("insertvalue"):].strip()
        parts = _split_top_level(rest, ",")
        if len(parts) >= 3:
            agg_ty, agg_val = _split_type_and_value(parts[0])
            elt_ty, elt_val = _split_type_and_value(parts[1])
            indices = [int(p.strip()) for p in parts[2:] if p.strip().isdigit()]
            return LlvmInstruction(
                opcode="insertvalue",
                dest=dest,
                flags=(),
                operands={
                    "agg_type": agg_ty,
                    "value": agg_val,
                    "elt_type": elt_ty,
                    "elt": elt_val,
                    "indices": indices,
                },
                metadata=metadata,
                raw=line,
            )

    # 13. ret
    if opcode == "ret":
        rest = body_no_meta[len("ret"):].strip()
        if rest == "void":
            return LlvmInstruction("ret", None, (), {"type": "void", "value": None}, metadata, line)
        ret_ty, ret_val = _split_type_and_value(rest)
        return LlvmInstruction("ret", None, (), {"type": ret_ty, "value": ret_val}, metadata, line)

    # 14. unreachable
    if opcode == "unreachable":
        return LlvmInstruction("unreachable", None, (), {}, metadata, line)

    # 15. call / invoke (non-greedy balanced-paren argument matching, detects operand bundles)
    if opcode in {"call", "invoke"}:
        if " asm " in f" {body_no_meta} ":
            return LlvmInstruction(
                opcode=opcode,
                dest=dest,
                flags=tuple(prefix_flags),
                operands={"callee": "<inline-asm>", "is_intrinsic": False, "is_inline_asm": True, "raw": body_no_meta},
                metadata=metadata,
                raw=line,
            )
        m_callee = re.search(r"(@(?:\"[^\"]+\"|[^\s(]+)|%[^\s(]+)\s*\(", body_no_meta)
        if m_callee:
            callee_raw = m_callee.group(1)
            callee = _extract_name(callee_raw) if callee_raw.startswith("@") else callee_raw
            open_paren = m_callee.end() - 1
            depth = 0
            in_q = False
            close_paren = -1
            for ci in range(open_paren, len(body_no_meta)):
                ch = body_no_meta[ci]
                if ch == '"' and (ci == 0 or body_no_meta[ci - 1] != "\\"):
                    in_q = not in_q
                elif not in_q:
                    if ch == "(":
                        depth += 1
                    elif ch == ")":
                        depth -= 1
                        if depth == 0:
                            close_paren = ci
                            break
            if close_paren != -1:
                args_str = body_no_meta[open_paren + 1:close_paren].strip()
                after_args = body_no_meta[close_paren + 1:].strip()
                args = _split_top_level(args_str, ",") if args_str else []
                before_callee = body_no_meta[:m_callee.start()].strip()
                call_tokens = _tokenize_with_parens(before_callee)
                ret_type = call_tokens[-1] if call_tokens else "void"
                is_intrinsic = callee.startswith("llvm.")
                has_operand_bundles = "[" in after_args
                ops: dict[str, Any] = {
                    "callee": callee,
                    "return_type": ret_type,
                    "args": args,
                    "is_intrinsic": is_intrinsic,
                    "is_inline_asm": False,
                    "has_operand_bundles": has_operand_bundles,
                    "trailing": after_args,
                }
                if opcode == "invoke":
                    m_inv = re.search(r"to\s+label\s+%?(\S+)\s+unwind\s+label\s+%?(\S+)", after_args)
                    if m_inv:
                        ops["normal_target"] = m_inv.group(1)
                        ops["unwind_target"] = m_inv.group(2)
                return LlvmInstruction(
                    opcode=opcode,
                    dest=dest,
                    flags=tuple(prefix_flags),
                    operands=ops,
                    metadata=metadata,
                    raw=line,
                )

    # 16. landingpad / resume
    if opcode in {"landingpad", "resume"}:
        return LlvmInstruction(opcode, dest, (), {"raw": body_no_meta}, metadata, line)

    # Anything else is preserved as unknown so verification fails closed (unsupported)!
    return LlvmInstruction(
        opcode="unknown",
        dest=dest,
        flags=tuple(prefix_flags),
        operands={"raw": body_no_meta},
        metadata=metadata,
        raw=line,
    )


def _join_block_lines(raw_lines: list[str]) -> list[str]:
    """Join multi-line LLVM instructions (landingpad, invoke, switch) structurally."""
    joined: list[str] = []
    bracket_depth = 0
    for raw in raw_lines:
        stripped = _strip_comment(raw).rstrip()
        if not stripped.strip():
            continue
        content = stripped.strip()
        is_label = (
            bracket_depth == 0
            and not raw[0].isspace()
            and content.endswith(":")
            and "=" not in content
        )
        if is_label:
            joined.append(content)
            continue
        is_continuation = (
            bracket_depth > 0
            or (
                joined
                and not joined[-1].endswith(":")
                and content.startswith(("to label ", "unwind label ", "cleanup", "catch ", "filter ", "]"))
            )
        )
        if is_continuation and joined:
            joined[-1] = joined[-1] + " " + content
        else:
            joined.append(content)
        bracket_depth += content.count("[") - content.count("]")
        bracket_depth = max(0, bracket_depth)
    return joined


def _parse_function_body(fn: LlvmFunction, body_lines: list[str]) -> LlvmFunction:
    logical = _join_block_lines(body_lines)
    # LLVM implicit entry block label is next unnamed numeric slot ("0" when no unnamed numeric params exist)
    unnamed_param_nums = [int(p.name[1:]) for p in fn.params if p.name.startswith("%") and p.name[1:].isdigit()]
    implicit_entry = str(max(unnamed_param_nums) + 1) if unnamed_param_nums else "0"

    blocks: list[LlvmBasicBlock] = []
    cur_label: str | None = None
    cur_insts: list[LlvmInstruction] = []

    for line in logical:
        if line.endswith(":") and "=" not in line:
            if cur_label is not None:
                blocks.append(LlvmBasicBlock(label=cur_label, instructions=tuple(cur_insts)))
            cur_label = line[:-1].strip().strip('"')
            cur_insts = []
        else:
            if cur_label is None:
                cur_label = implicit_entry
            cur_insts.append(_parse_instruction(line))

    if cur_label is not None:
        blocks.append(LlvmBasicBlock(label=cur_label, instructions=tuple(cur_insts)))

    return LlvmFunction(
        name=fn.name,
        calling_conv=fn.calling_conv,
        return_type=fn.return_type,
        return_attrs=fn.return_attrs,
        params=fn.params,
        attr_group_refs=fn.attr_group_refs,
        blocks=tuple(blocks),
        is_declaration=False,
        is_variadic=fn.is_variadic,
        linkage=fn.linkage,
        personality=fn.personality,
        metadata=fn.metadata,
        raw_header=fn.raw_header,
        unsupported_types=fn.unsupported_types,
    )


def parse_llvm_ir(text: str) -> LlvmModule:
    """Parse textual LLVM IR (.ll) into a structured, canonicalizable LlvmModule."""
    if not isinstance(text, str) or not text.strip():
        raise LlvmParseError("LLVM IR input must be a nonempty string")

    raw_sha256 = hashlib.sha256(text.encode()).hexdigest()
    source_filename: str | None = None
    target_datalayout: str | None = None
    target_triple: str | None = None
    named_types: dict[str, LlvmType] = {}
    attribute_groups: dict[str, tuple[str, ...]] = {}
    functions: dict[str, LlvmFunction] = {}
    declarations: dict[str, LlvmFunction] = {}
    metadata_nodes: dict[str, str] = {}
    subprograms: dict[str, DebugSubprogram] = {}
    debug_locations: dict[str, DebugLocation] = {}
    module_asm: list[str] = []
    globals_map: dict[str, dict[str, Any]] = {}
    aliases_map: dict[str, str] = {}
    unsupported_items: list[str] = []

    lines = text.splitlines()
    i = 0
    while i < len(lines):
        raw = lines[i]
        stripped = _strip_comment(raw).strip()
        i += 1
        if not stripped:
            continue

        if stripped.startswith("module asm "):
            module_asm.append(stripped)
            continue

        m_src = re.fullmatch(r'source_filename\s*=\s*"([^"]*)"', stripped)
        if m_src:
            source_filename = m_src.group(1)
            continue

        m_dl = re.fullmatch(r'target\s+datalayout\s*=\s*"([^"]*)"', stripped)
        if m_dl:
            target_datalayout = m_dl.group(1)
            continue

        m_tr = re.fullmatch(r'target\s+triple\s*=\s*"([^"]*)"', stripped)
        if m_tr:
            target_triple = m_tr.group(1)
            continue

        m_type = re.fullmatch(r"(%[^\s=]+)\s*=\s*type\s+(.+)", stripped)
        if m_type:
            named_types[m_type.group(1)] = _safe_parse_type(m_type.group(2), unsupported_items)
            continue

        m_glob = re.match(r"^(@(?:\"[^\"]+\"|[^\s=]+))\s*=\s*(.+)$", stripped)
        if m_glob:
            gname = _extract_name(m_glob.group(1))
            grhs = m_glob.group(2).strip()
            if re.search(r"\balias\b", grhs) or re.search(r"\bifunc\b", grhs):
                aliases_map[gname] = grhs
            else:
                is_private_const = (
                    re.search(r"\bprivate\b", grhs) is not None
                    and re.search(r"\bconstant\b", grhs) is not None
                )
                globals_map[gname] = {"raw": grhs, "is_private_const": is_private_const}
            continue

        m_attr = re.fullmatch(r"attributes\s+(#\d+)\s*=\s*\{(.*)\}", stripped)
        if m_attr:
            attribute_groups[m_attr.group(1)] = tuple(_tokenize_with_parens(m_attr.group(2).strip()))
            continue

        m_meta = re.fullmatch(r"(![0-9]+)\s*=\s*(.+)", stripped)
        if m_meta:
            ref = m_meta.group(1)
            val = m_meta.group(2).strip()
            metadata_nodes[ref] = val
            if "!DISubprogram(" in val:
                m_name = re.search(r'name:\s*"([^"]+)"', val)
                m_link = re.search(r'linkageName:\s*"([^"]+)"', val)
                if m_name:
                    subprograms[ref] = DebugSubprogram(
                        ref=ref,
                        name=m_name.group(1),
                        linkage_name=m_link.group(1) if m_link else None,
                    )
            elif "!DILocation(" in val:
                m_line = re.search(r"line:\s*(\d+)", val)
                m_col = re.search(r"column:\s*(\d+)", val)
                m_scope = re.search(r"scope:\s*(![0-9]+)", val)
                m_inlined = re.search(r"inlinedAt:\s*(![0-9]+)", val)
                debug_locations[ref] = DebugLocation(
                    ref=ref,
                    line=int(m_line.group(1)) if m_line else 0,
                    column=int(m_col.group(1)) if m_col else 0,
                    scope=m_scope.group(1) if m_scope else None,
                    inlined_at=m_inlined.group(1) if m_inlined else None,
                )
            continue

        if stripped.startswith("declare "):
            decl = _parse_function_header(stripped, is_declaration=True)
            declarations[decl.name] = decl
            continue

        if stripped.startswith("define "):
            header = stripped
            while not header.endswith("{") and i < len(lines):
                header += " " + _strip_comment(lines[i]).strip()
                i += 1
            fn_stub = _parse_function_header(header, is_declaration=False)
            body_lines: list[str] = []
            while i < len(lines):
                bl = lines[i]
                i += 1
                if _strip_comment(bl).strip() == "}":
                    break
                body_lines.append(bl)
            fn = _parse_function_body(fn_stub, body_lines)
            functions[fn.name] = fn
            continue

    parsed_dl: DataLayout | None = None
    if target_datalayout is not None:
        try:
            parsed_dl = DataLayout.parse(target_datalayout)
        except DataLayoutError as exc:
            raise LlvmParseError(f"invalid target datalayout: {exc}") from exc

    return LlvmModule(
        source_filename=source_filename,
        target_datalayout=target_datalayout,
        target_triple=target_triple,
        datalayout=parsed_dl,
        named_types=named_types,
        attribute_groups=attribute_groups,
        functions=functions,
        declarations=declarations,
        metadata_nodes=metadata_nodes,
        subprograms=subprograms,
        debug_locations=debug_locations,
        raw_sha256=raw_sha256,
        module_asm=tuple(module_asm),
        globals=globals_map,
        aliases=aliases_map,
        unsupported_module_items=tuple(unsupported_items),
    )
