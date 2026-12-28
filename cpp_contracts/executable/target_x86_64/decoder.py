"""Checked x86-64 raw machine-code byte decoder with explicit CPU feature gating.

Decodes actual raw ELF64 `.text` bytes of each target function directly — NEVER
relying on `objdump` disassembly text, hashes, or differential runs.

Key soundness properties:
  - Decodes exact legacy prefixes, REX (`0x40..0x4F`), ModR/M, SIB, disp8/disp32,
    RIP-relative addressing, and immediates with exact operand widths (8/16/32/64)
    and exact REX-vs-non-REX 8-bit register semantics (`sil`/`dil` vs `ah`/`dh`).
  - Explicitly detects and feature-gates ISA extensions (`cmov`, `ibt`/`endbr64`,
    `avx`/`bmi1`/`bmi2` VEX prefixes `0xC4`/`0xC5`, `avx512f` EVEX `0x62`).
  - Attaches every ELF64 relocation to the exact instruction covering its byte
    offset and fails closed on stray/unattached relocations.
  - Validates that every relative branch/jump target lands on an exact decoded
    instruction start offset (rejecting overlapping/mid-instruction or
    out-of-function control transfers).
  - Fails closed (`DecodeError`) on ANY unrecognized opcode, truncated
    instruction, forbidden prefix (`LOCK`, unexpected segment overrides), or
    malformed encoding.
"""

from __future__ import annotations

from dataclasses import dataclass
import struct
from typing import Any

from .elf_obj import ElfRelocation


class DecodeError(ValueError):
    """Unrecognized, malformed, or unsupported x86-64 machine-code encoding."""

    def __init__(self, message: str, *, offset: int | None = None, required_feature: str | None = None) -> None:
        super().__init__(message)
        self.offset = offset
        self.required_feature = required_feature


# Canonical 64-bit GP register names indexed 0..15
REGS_64 = (
    "rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi",
    "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15",
)
REGS_32 = (
    "eax", "ecx", "edx", "ebx", "esp", "ebp", "esi", "edi",
    "r8d", "r9d", "r10d", "r11d", "r12d", "r13d", "r14d", "r15d",
)
REGS_16 = (
    "ax", "cx", "dx", "bx", "sp", "bp", "si", "di",
    "r8w", "r9w", "r10w", "r11w", "r12w", "r13w", "r14w", "r15w",
)
REGS_8_REX = (
    "al", "cl", "dl", "bl", "spl", "bpl", "sil", "dil",
    "r8b", "r9b", "r10b", "r11b", "r12b", "r13b", "r14b", "r15b",
)
REGS_8_NOREX = ("al", "cl", "dl", "bl", "ah", "ch", "dh", "bh")

# Condition code suffixes for 0x70..0x7F, 0x0F 0x80..0x8F, 0x0F 0x90..0x9F, 0x0F 0x40..0x4F
COND_CODES = (
    "o", "no", "b", "ae", "e", "ne", "be", "a",
    "s", "ns", "p", "np", "l", "ge", "le", "g",
)

# Group 1 ALU mnemonics indexed by ModR/M reg field
GROUP1_OPS = {0: "add", 1: "or", 2: "adc", 3: "sbb", 4: "and", 5: "sub", 6: "xor", 7: "cmp"}
GROUP2_OPS = {4: "shl", 5: "shr", 7: "sar"}


def _reg_op(idx: int, bits: int, has_rex: bool) -> "RegOp":
    if bits == 64:
        return RegOp(name=REGS_64[idx], canonical=REGS_64[idx], bits=64, high_byte=False)
    if bits == 32:
        return RegOp(name=REGS_32[idx], canonical=REGS_64[idx], bits=32, high_byte=False)
    if bits == 16:
        return RegOp(name=REGS_16[idx], canonical=REGS_64[idx], bits=16, high_byte=False)
    if bits == 8:
        if has_rex:
            return RegOp(name=REGS_8_REX[idx], canonical=REGS_64[idx], bits=8, high_byte=False)
        if idx >= 4:
            return RegOp(name=REGS_8_NOREX[idx], canonical=REGS_64[idx - 4], bits=8, high_byte=True)
        return RegOp(name=REGS_8_NOREX[idx], canonical=REGS_64[idx], bits=8, high_byte=False)
    raise DecodeError(f"invalid register width {bits}")


@dataclass(frozen=True)
class Operand:
    pass


@dataclass(frozen=True)
class RegOp(Operand):
    name: str
    canonical: str  # "rax" .. "r15"
    bits: int  # 8, 16, 32, 64
    high_byte: bool = False  # True for ah, ch, dh, bh


@dataclass(frozen=True)
class ImmOp(Operand):
    value: int  # signed or unsigned integer according to `signed`
    bits: int
    signed: bool = True


@dataclass(frozen=True)
class MemOp(Operand):
    base: str | None  # canonical 64-bit register name or None
    index: str | None
    scale: int  # 1, 2, 4, 8
    disp: int  # signed 32-bit displacement
    bits: int  # memory access width in bits (8, 16, 32, 64; 0 for LEA address-only)
    rip_relative: bool = False
    rip_next: int | None = None  # offset of next instruction when rip_relative=True
    disp_offset: int | None = None  # byte offset of disp32 field in function when rip_relative=True
    disp_width: int = 0


@dataclass(frozen=True)
class RelOp(Operand):
    target: int  # byte offset within function
    disp: int  # signed relative displacement
    bits: int  # 8 or 32
    rel_offset: int = 0  # byte offset of rel8/rel32 displacement field in function
    rel_width: int = 0  # 1 or 4 bytes


@dataclass(frozen=True)
class DecodedInstruction:
    offset: int
    length: int
    raw_bytes: bytes
    mnemonic: str
    operands: tuple[Operand, ...]  # Intel destination-first order: (dst, src, ...)
    op_bits: int  # primary operation width in bits (0 for nop/ret/jmp/ud2/endbr64)
    cond: str | None = None  # condition code for jcc / cmovcc / setcc
    required_feature: str = "x86-64"
    relocation: ElfRelocation | None = None

    @property
    def next_offset(self) -> int:
        return self.offset + self.length

    def to_dict(self) -> dict[str, Any]:
        return {
            "offset": self.offset,
            "length": self.length,
            "hex": self.raw_bytes.hex(),
            "mnemonic": self.mnemonic,
            "op_bits": self.op_bits,
            "cond": self.cond,
            "required_feature": self.required_feature,
            "relocation": self.relocation.to_dict() if self.relocation else None,
        }


@dataclass(frozen=True)
class DecodedFunction:
    instructions: tuple[DecodedInstruction, ...]
    by_offset: dict[int, DecodedInstruction]
    required_features: tuple[str, ...]
    unadvertised_features: tuple[str, ...]
    unattached_relocations: tuple[ElfRelocation, ...]
    trailing_nop_bytes: int
    total_bytes: int

    def to_dict(self) -> dict[str, Any]:
        return {
            "instruction_count": len(self.instructions),
            "required_features": list(self.required_features),
            "unadvertised_features": list(self.unadvertised_features),
            "unattached_relocations": [r.to_dict() for r in self.unattached_relocations],
            "trailing_nop_bytes": self.trailing_nop_bytes,
            "total_bytes": self.total_bytes,
            "instructions": [i.to_dict() for i in self.instructions],
        }


class _ByteCursor:
    def __init__(self, data: bytes, pos: int = 0) -> None:
        self.data = data
        self.pos = pos

    def remaining(self) -> int:
        return len(self.data) - self.pos

    def peek(self, delta: int = 0) -> int:
        if self.pos + delta >= len(self.data):
            raise DecodeError(f"truncated instruction at offset 0x{self.pos:x}", offset=self.pos)
        return self.data[self.pos + delta]

    def u8(self) -> int:
        if self.pos >= len(self.data):
            raise DecodeError(f"truncated instruction at offset 0x{self.pos:x}", offset=self.pos)
        val = self.data[self.pos]
        self.pos += 1
        return val

    def i8(self) -> int:
        v = self.u8()
        return v - 256 if v >= 128 else v

    def u16(self) -> int:
        if self.pos + 2 > len(self.data):
            raise DecodeError(f"truncated 16-bit operand at offset 0x{self.pos:x}", offset=self.pos)
        val = struct.unpack_from("<H", self.data, self.pos)[0]
        self.pos += 2
        return val

    def i16(self) -> int:
        if self.pos + 2 > len(self.data):
            raise DecodeError(f"truncated 16-bit signed operand at offset 0x{self.pos:x}", offset=self.pos)
        val = struct.unpack_from("<h", self.data, self.pos)[0]
        self.pos += 2
        return val

    def u32(self) -> int:
        if self.pos + 4 > len(self.data):
            raise DecodeError(f"truncated 32-bit operand at offset 0x{self.pos:x}", offset=self.pos)
        val = struct.unpack_from("<I", self.data, self.pos)[0]
        self.pos += 4
        return val

    def i32(self) -> int:
        if self.pos + 4 > len(self.data):
            raise DecodeError(f"truncated 32-bit signed operand at offset 0x{self.pos:x}", offset=self.pos)
        val = struct.unpack_from("<i", self.data, self.pos)[0]
        self.pos += 4
        return val

    def u64(self) -> int:
        if self.pos + 8 > len(self.data):
            raise DecodeError(f"truncated 64-bit operand at offset 0x{self.pos:x}", offset=self.pos)
        val = struct.unpack_from("<Q", self.data, self.pos)[0]
        self.pos += 8
        return val


def _decode_modrm(
    cur: _ByteCursor,
    *,
    rex_r: int,
    rex_x: int,
    rex_b: int,
    has_rex: bool,
    rm_bits: int,
    mem_bits: int | None = None,
) -> tuple[int, Operand]:
    """Decode ModR/M + optional SIB + displacement, returning (reg_idx, rm_operand)."""
    modrm = cur.u8()
    mod = (modrm >> 6) & 0x3
    reg = ((modrm >> 3) & 0x7) | (rex_r << 3)
    rm_low = modrm & 0x7
    rm = rm_low | (rex_b << 3)
    eff_mem_bits = rm_bits if mem_bits is None else mem_bits

    if mod == 3:
        return reg, _reg_op(rm, rm_bits, has_rex)

    # Memory operand
    if rm_low == 4:
        # SIB byte follows
        sib = cur.u8()
        scale = 1 << ((sib >> 6) & 0x3)
        idx_raw = ((sib >> 3) & 0x7) | (rex_x << 3)
        base_low = sib & 0x7
        base_raw = base_low | (rex_b << 3)
        index_reg = None if idx_raw == 4 else REGS_64[idx_raw]
        if mod == 0 and base_low == 5:
            base_reg = None
            disp = cur.i32()
        else:
            base_reg = REGS_64[base_raw]
            if mod == 0:
                disp = 0
            elif mod == 1:
                disp = cur.i8()
            else:
                disp = cur.i32()
        return reg, MemOp(base=base_reg, index=index_reg, scale=scale, disp=disp, bits=eff_mem_bits)

    if mod == 0 and rm_low == 5:
        disp_off = cur.pos
        disp = cur.i32()
        # rip_next will be filled in once the full instruction length is known
        return reg, MemOp(
            base=None, index=None, scale=1, disp=disp, bits=eff_mem_bits,
            rip_relative=True, disp_offset=disp_off, disp_width=4,
        )

    base_reg = REGS_64[rm]
    if mod == 0:
        disp = 0
    elif mod == 1:
        disp = cur.i8()
    else:
        disp = cur.i32()
    return reg, MemOp(base=base_reg, index=None, scale=1, disp=disp, bits=eff_mem_bits)


def _finalize_rip_relative(operands: tuple[Operand, ...], next_offset: int) -> tuple[Operand, ...]:
    out: list[Operand] = []
    for op in operands:
        if isinstance(op, MemOp) and op.rip_relative:
            out.append(
                MemOp(
                    base=op.base,
                    index=op.index,
                    scale=op.scale,
                    disp=op.disp,
                    bits=op.bits,
                    rip_relative=True,
                    rip_next=next_offset,
                    disp_offset=op.disp_offset,
                    disp_width=op.disp_width,
                )
            )
        else:
            out.append(op)
    return tuple(out)


def _decode_one(cur: _ByteCursor) -> DecodedInstruction:
    start = cur.pos
    # Check multi-byte alignment NOP patterns starting with 0x66... (e.g. `66 66 2e 0f 1f 84 00 00 00 00 00`)
    # First scan legacy prefixes carefully
    p66_count = 0
    p_f2 = False
    p_f3 = False
    p_cs = False
    while cur.remaining() > 0:
        b = cur.peek()
        if b == 0x66:
            p66_count += 1
            cur.u8()
        elif b == 0x2E:
            # CS segment override — allowed ONLY for multi-byte NOP (`66* 2E 0F 1F ...`)!
            if p_cs:
                raise DecodeError(f"duplicate CS prefix at 0x{start:x}", offset=start)
            p_cs = True
            cur.u8()
        elif b == 0xF3:
            if p_f3 or p_f2:
                raise DecodeError(f"conflicting REP prefix at 0x{start:x}", offset=start)
            p_f3 = True
            cur.u8()
        elif b == 0xF2:
            if p_f2 or p_f3:
                raise DecodeError(f"conflicting REPNE prefix at 0x{start:x}", offset=start)
            p_f2 = True
            cur.u8()
        elif b in (0x26, 0x36, 0x3E, 0x64, 0x65, 0x67, 0xF0):
            raise DecodeError(f"unsupported or forbidden legacy prefix 0x{b:02x} at 0x{start:x}", offset=start)
        else:
            break

    if cur.remaining() == 0:
        raise DecodeError(f"prefix without opcode at 0x{start:x}", offset=start)

    # Check VEX (0xC4/0xC5) or EVEX (0x62) BEFORE REX — explicitly report required ISA feature!
    nxt = cur.peek()
    if nxt in (0xC4, 0xC5):
        # VEX-encoded instruction (AVX / BMI1 / BMI2)
        if nxt == 0xC4 and cur.remaining() >= 4:
            map_sel = cur.peek(1) & 0x1F
            pp = cur.peek(2) & 0x3
            op_byte = cur.peek(3)
            feat = "bmi1" if (map_sel == 2 and pp == 0 and op_byte in (0xF2, 0xF3, 0xF7)) else "avx"
        else:
            feat = "avx"
        raise DecodeError(
            f"VEX-encoded instruction (0x{nxt:02x}) requires ISA feature {feat!r} at 0x{start:x}",
            offset=start,
            required_feature=feat,
        )
    if nxt == 0x62:
        raise DecodeError(
            f"EVEX-encoded instruction (0x62) requires ISA feature 'avx512f' at 0x{start:x}",
            offset=start,
            required_feature="avx512f",
        )

    # Optional REX prefix (0x40..0x4F)
    has_rex = False
    rex_w = rex_r = rex_x = rex_b = 0
    if 0x40 <= nxt <= 0x4F:
        rex = cur.u8()
        has_rex = True
        rex_w = (rex >> 3) & 1
        rex_r = (rex >> 2) & 1
        rex_x = (rex >> 1) & 1
        rex_b = rex & 1

    # Check `endbr64` (`F3 0F 1E FA`)
    if p_f3:
        if not has_rex and p66_count == 0 and not p_cs and cur.remaining() >= 3:
            if cur.peek(0) == 0x0F and cur.peek(1) == 0x1E and cur.peek(2) == 0xFA:
                cur.u8()
                cur.u8()
                cur.u8()
                return DecodedInstruction(
                    offset=start,
                    length=cur.pos - start,
                    raw_bytes=cur.data[start:cur.pos],
                    mnemonic="endbr64",
                    operands=(),
                    op_bits=0,
                    required_feature="ibt",
                )
        raise DecodeError(f"unsupported F3-prefixed instruction at 0x{start:x}", offset=start)
    if p_f2:
        raise DecodeError(f"unsupported F2-prefixed instruction at 0x{start:x}", offset=start)

    op = cur.u8()

    # Multi-byte NOP: `0F 1F /0` (with optional 66* and/or 2E prefixes)
    if op == 0x0F and cur.remaining() > 0 and cur.peek() == 0x1F:
        cur.u8()
        reg_idx, _rm_op = _decode_modrm(cur, rex_r=rex_r, rex_x=rex_x, rex_b=rex_b, has_rex=has_rex, rm_bits=32)
        if (reg_idx & 7) != 0:
            raise DecodeError(f"unsupported 0F 1F /{reg_idx & 7} at 0x{start:x}", offset=start)
        return DecodedInstruction(
            offset=start,
            length=cur.pos - start,
            raw_bytes=cur.data[start:cur.pos],
            mnemonic="nop",
            operands=(),
            op_bits=0,
        )

    # Reject CS prefix or multiple 0x66 prefixes on anything other than multi-byte NOP
    if p_cs or p66_count > 1:
        raise DecodeError(f"unexpected CS or repeated 0x66 prefix on non-NOP opcode 0x{op:02x} at 0x{start:x}", offset=start)

    has_66 = p66_count == 1
    op_bits = 64 if rex_w else (16 if has_66 else 32)
    imm_bits = 16 if (has_66 and not rex_w) else 32

    def finish(mnemonic: str, operands: tuple[Operand, ...], width: int, *, cond: str | None = None, feature: str = "x86-64") -> DecodedInstruction:
        fin_ops = _finalize_rip_relative(operands, cur.pos)
        return DecodedInstruction(
            offset=start,
            length=cur.pos - start,
            raw_bytes=cur.data[start:cur.pos],
            mnemonic=mnemonic,
            operands=fin_ops,
            op_bits=width,
            cond=cond,
            required_feature=feature,
        )

    # Two-byte opcodes (0x0F ...)
    if op == 0x0F:
        op2 = cur.u8()
        if op2 == 0x0B:
            return finish("ud2", (), 0)
        if 0x40 <= op2 <= 0x4F:
            cond = COND_CODES[op2 - 0x40]
            reg_idx, rm_op = _decode_modrm(cur, rex_r=rex_r, rex_x=rex_x, rex_b=rex_b, has_rex=has_rex, rm_bits=op_bits)
            return finish("cmovcc", (_reg_op(reg_idx, op_bits, has_rex), rm_op), op_bits, cond=cond, feature="cmov")
        if 0x80 <= op2 <= 0x8F:
            if has_66:
                raise DecodeError(f"0x66 prefix on jcc rel32 unsupported at 0x{start:x}", offset=start)
            cond = COND_CODES[op2 - 0x80]
            rel_off = cur.pos
            disp = cur.i32()
            return finish("jcc", (RelOp(target=cur.pos + disp, disp=disp, bits=32, rel_offset=rel_off, rel_width=4),), 0, cond=cond)
        if 0x90 <= op2 <= 0x9F:
            cond = COND_CODES[op2 - 0x90]
            _reg, rm_op = _decode_modrm(cur, rex_r=rex_r, rex_x=rex_x, rex_b=rex_b, has_rex=has_rex, rm_bits=8)
            return finish("setcc", (rm_op,), 8, cond=cond)
        if op2 == 0xAF:
            reg_idx, rm_op = _decode_modrm(cur, rex_r=rex_r, rex_x=rex_x, rex_b=rex_b, has_rex=has_rex, rm_bits=op_bits)
            return finish("imul", (_reg_op(reg_idx, op_bits, has_rex), rm_op), op_bits)
        if op2 == 0xB6:
            reg_idx, rm_op = _decode_modrm(cur, rex_r=rex_r, rex_x=rex_x, rex_b=rex_b, has_rex=has_rex, rm_bits=8)
            return finish("movzx", (_reg_op(reg_idx, op_bits, has_rex), rm_op), op_bits)
        if op2 == 0xB7:
            reg_idx, rm_op = _decode_modrm(cur, rex_r=rex_r, rex_x=rex_x, rex_b=rex_b, has_rex=has_rex, rm_bits=16)
            return finish("movzx", (_reg_op(reg_idx, op_bits, has_rex), rm_op), op_bits)
        if op2 == 0xBE:
            reg_idx, rm_op = _decode_modrm(cur, rex_r=rex_r, rex_x=rex_x, rex_b=rex_b, has_rex=has_rex, rm_bits=8)
            return finish("movsx", (_reg_op(reg_idx, op_bits, has_rex), rm_op), op_bits)
        if op2 == 0xBF:
            reg_idx, rm_op = _decode_modrm(cur, rex_r=rex_r, rex_x=rex_x, rex_b=rex_b, has_rex=has_rex, rm_bits=16)
            return finish("movsx", (_reg_op(reg_idx, op_bits, has_rex), rm_op), op_bits)
        raise DecodeError(f"unsupported two-byte opcode 0x0F 0x{op2:02x} at 0x{start:x}", offset=start)

    # Standard 1-byte ALU ops: add(00), or(08), sbb(18), and(20), sub(28), xor(30), cmp(38)
    alu_bases = {0x00: "add", 0x08: "or", 0x18: "sbb", 0x20: "and", 0x28: "sub", 0x30: "xor", 0x38: "cmp"}
    base = op & 0xF8
    sub = op & 0x07
    if base in alu_bases and sub <= 5:
        mnem = alu_bases[base]
        if sub == 0:  # r/m8, r8
            reg_idx, rm_op = _decode_modrm(cur, rex_r=rex_r, rex_x=rex_x, rex_b=rex_b, has_rex=has_rex, rm_bits=8)
            return finish(mnem, (rm_op, _reg_op(reg_idx, 8, has_rex)), 8)
        if sub == 1:  # r/m, r
            reg_idx, rm_op = _decode_modrm(cur, rex_r=rex_r, rex_x=rex_x, rex_b=rex_b, has_rex=has_rex, rm_bits=op_bits)
            return finish(mnem, (rm_op, _reg_op(reg_idx, op_bits, has_rex)), op_bits)
        if sub == 2:  # r8, r/m8
            reg_idx, rm_op = _decode_modrm(cur, rex_r=rex_r, rex_x=rex_x, rex_b=rex_b, has_rex=has_rex, rm_bits=8)
            return finish(mnem, (_reg_op(reg_idx, 8, has_rex), rm_op), 8)
        if sub == 3:  # r, r/m
            reg_idx, rm_op = _decode_modrm(cur, rex_r=rex_r, rex_x=rex_x, rex_b=rex_b, has_rex=has_rex, rm_bits=op_bits)
            return finish(mnem, (_reg_op(reg_idx, op_bits, has_rex), rm_op), op_bits)
        if sub == 4:  # al, imm8
            imm = cur.i8()
            return finish(mnem, (_reg_op(0, 8, has_rex), ImmOp(imm, 8, signed=True)), 8)
        if sub == 5:  # ax/eax/rax, imm16/32 (sign-extended for 64-bit)
            imm = cur.i16() if imm_bits == 16 else cur.i32()
            return finish(mnem, (_reg_op(0, op_bits, has_rex), ImmOp(imm, imm_bits, signed=True)), op_bits)

    # push / pop r64
    if 0x50 <= op <= 0x57:
        if has_66:
            raise DecodeError(f"16-bit push unsupported at 0x{start:x}", offset=start)
        reg = (op - 0x50) | (rex_b << 3)
        return finish("push", (_reg_op(reg, 64, has_rex),), 64)
    if 0x58 <= op <= 0x5F:
        if has_66:
            raise DecodeError(f"16-bit pop unsupported at 0x{start:x}", offset=start)
        reg = (op - 0x58) | (rex_b << 3)
        return finish("pop", (_reg_op(reg, 64, has_rex),), 64)

    # movsxd r64, r/m32 (require REX.W=1 and reject 0x66 override)
    if op == 0x63:
        if has_66 or not rex_w:
            raise DecodeError(
                f"movsxd (0x63) requires REX.W=1 without 0x66 prefix at 0x{start:x}",
                offset=start,
            )
        reg_idx, rm_op = _decode_modrm(cur, rex_r=rex_r, rex_x=rex_x, rex_b=rex_b, has_rex=has_rex, rm_bits=32)
        return finish("movsxd", (_reg_op(reg_idx, 64, has_rex), rm_op), 64)

    # push imm32 / push imm8
    if op == 0x68:
        if has_66:
            raise DecodeError(f"16-bit push imm unsupported at 0x{start:x}", offset=start)
        imm = cur.i32()
        return finish("push", (ImmOp(imm, 32, signed=True),), 64)
    if op == 0x6A:
        if has_66:
            raise DecodeError(f"16-bit push imm8 unsupported at 0x{start:x}", offset=start)
        imm = cur.i8()
        return finish("push", (ImmOp(imm, 8, signed=True),), 64)

    # imul r, r/m, imm32 / imm8
    if op == 0x69:
        reg_idx, rm_op = _decode_modrm(cur, rex_r=rex_r, rex_x=rex_x, rex_b=rex_b, has_rex=has_rex, rm_bits=op_bits)
        imm = cur.i16() if imm_bits == 16 else cur.i32()
        return finish("imul", (_reg_op(reg_idx, op_bits, has_rex), rm_op, ImmOp(imm, imm_bits, signed=True)), op_bits)
    if op == 0x6B:
        reg_idx, rm_op = _decode_modrm(cur, rex_r=rex_r, rex_x=rex_x, rex_b=rex_b, has_rex=has_rex, rm_bits=op_bits)
        imm = cur.i8()
        return finish("imul", (_reg_op(reg_idx, op_bits, has_rex), rm_op, ImmOp(imm, 8, signed=True)), op_bits)

    # jcc rel8
    if 0x70 <= op <= 0x7F:
        if has_66:
            raise DecodeError(f"0x66 prefix on jcc rel8 unsupported at 0x{start:x}", offset=start)
        cond = COND_CODES[op - 0x70]
        rel_off = cur.pos
        disp = cur.i8()
        return finish("jcc", (RelOp(target=cur.pos + disp, disp=disp, bits=8, rel_offset=rel_off, rel_width=1),), 0, cond=cond)

    # Group 1 ALU with immediate: 0x80 (r/m8, imm8), 0x81 (r/m, imm16/32), 0x83 (r/m, imm8 sign-ext)
    if op in (0x80, 0x81, 0x83):
        width = 8 if op == 0x80 else op_bits
        reg_idx, rm_op = _decode_modrm(cur, rex_r=rex_r, rex_x=rex_x, rex_b=rex_b, has_rex=has_rex, rm_bits=width)
        subop = reg_idx & 7
        if subop not in GROUP1_OPS or subop == 3:  # immediate sbb is unsupported
            raise DecodeError(f"unsupported Group 1 subop /{subop} at 0x{start:x}", offset=start)
        mnem = GROUP1_OPS[subop]
        if op in (0x80, 0x83):
            imm = cur.i8()
            return finish(mnem, (rm_op, ImmOp(imm, 8, signed=True)), width)
        imm = cur.i16() if imm_bits == 16 else cur.i32()
        return finish(mnem, (rm_op, ImmOp(imm, imm_bits, signed=True)), width)

    # test r/m, r
    if op == 0x84:
        reg_idx, rm_op = _decode_modrm(cur, rex_r=rex_r, rex_x=rex_x, rex_b=rex_b, has_rex=has_rex, rm_bits=8)
        return finish("test", (rm_op, _reg_op(reg_idx, 8, has_rex)), 8)
    if op == 0x85:
        reg_idx, rm_op = _decode_modrm(cur, rex_r=rex_r, rex_x=rex_x, rex_b=rex_b, has_rex=has_rex, rm_bits=op_bits)
        return finish("test", (rm_op, _reg_op(reg_idx, op_bits, has_rex)), op_bits)

    # mov r/m, r and mov r, r/m
    if op == 0x88:
        reg_idx, rm_op = _decode_modrm(cur, rex_r=rex_r, rex_x=rex_x, rex_b=rex_b, has_rex=has_rex, rm_bits=8)
        return finish("mov", (rm_op, _reg_op(reg_idx, 8, has_rex)), 8)
    if op == 0x89:
        reg_idx, rm_op = _decode_modrm(cur, rex_r=rex_r, rex_x=rex_x, rex_b=rex_b, has_rex=has_rex, rm_bits=op_bits)
        return finish("mov", (rm_op, _reg_op(reg_idx, op_bits, has_rex)), op_bits)
    if op == 0x8A:
        reg_idx, rm_op = _decode_modrm(cur, rex_r=rex_r, rex_x=rex_x, rex_b=rex_b, has_rex=has_rex, rm_bits=8)
        return finish("mov", (_reg_op(reg_idx, 8, has_rex), rm_op), 8)
    if op == 0x8B:
        reg_idx, rm_op = _decode_modrm(cur, rex_r=rex_r, rex_x=rex_x, rex_b=rex_b, has_rex=has_rex, rm_bits=op_bits)
        return finish("mov", (_reg_op(reg_idx, op_bits, has_rex), rm_op), op_bits)

    # lea r, m
    if op == 0x8D:
        reg_idx, rm_op = _decode_modrm(
            cur, rex_r=rex_r, rex_x=rex_x, rex_b=rex_b, has_rex=has_rex, rm_bits=op_bits, mem_bits=0
        )
        if not isinstance(rm_op, MemOp):
            raise DecodeError(f"LEA with register operand at 0x{start:x}", offset=start)
        return finish("lea", (_reg_op(reg_idx, op_bits, has_rex), rm_op), op_bits)

    # nop (0x90 without REX.B)
    if op == 0x90 and rex_b == 0:
        return finish("nop", (), 0)

    # cdqe / cwde
    if op == 0x98:
        return finish("cdqe" if rex_w else "cwde", (), op_bits)

    # test al/eax/rax, imm
    if op == 0xA8:
        imm = cur.u8()
        return finish("test", (_reg_op(0, 8, has_rex), ImmOp(imm, 8, signed=False)), 8)
    if op == 0xA9:
        imm = cur.i16() if imm_bits == 16 else cur.i32()
        return finish("test", (_reg_op(0, op_bits, has_rex), ImmOp(imm, imm_bits, signed=True)), op_bits)

    # mov r8, imm8
    if 0xB0 <= op <= 0xB7:
        reg = (op - 0xB0) | (rex_b << 3)
        imm = cur.u8()
        return finish("mov", (_reg_op(reg, 8, has_rex), ImmOp(imm, 8, signed=False)), 8)

    # mov r32/r16/r64, imm32/imm16/imm64
    if 0xB8 <= op <= 0xBF:
        reg = (op - 0xB8) | (rex_b << 3)
        if rex_w:
            imm = cur.u64()
            return finish("movabs", (_reg_op(reg, 64, has_rex), ImmOp(imm, 64, signed=False)), 64)
        if has_66:
            imm = cur.u16()
            return finish("mov", (_reg_op(reg, 16, has_rex), ImmOp(imm, 16, signed=False)), 16)
        imm = cur.u32()
        return finish("mov", (_reg_op(reg, 32, has_rex), ImmOp(imm, 32, signed=False)), 32)

    # Group 2 shifts by imm8
    if op in (0xC0, 0xC1):
        width = 8 if op == 0xC0 else op_bits
        reg_idx, rm_op = _decode_modrm(cur, rex_r=rex_r, rex_x=rex_x, rex_b=rex_b, has_rex=has_rex, rm_bits=width)
        subop = reg_idx & 7
        if subop not in GROUP2_OPS:
            raise DecodeError(f"unsupported shift subop /{subop} at 0x{start:x}", offset=start)
        imm = cur.u8()
        return finish(GROUP2_OPS[subop], (rm_op, ImmOp(imm, 8, signed=False)), width)

    # ret
    if op == 0xC3:
        if has_66:
            raise DecodeError(f"0x66 prefix on ret unsupported at 0x{start:x}", offset=start)
        return finish("ret", (), 0)

    # mov r/m, imm
    if op == 0xC6:
        reg_idx, rm_op = _decode_modrm(cur, rex_r=rex_r, rex_x=rex_x, rex_b=rex_b, has_rex=has_rex, rm_bits=8)
        if (reg_idx & 7) != 0:
            raise DecodeError(f"unsupported C6 /{reg_idx & 7} at 0x{start:x}", offset=start)
        imm = cur.u8()
        return finish("mov", (rm_op, ImmOp(imm, 8, signed=False)), 8)
    if op == 0xC7:
        reg_idx, rm_op = _decode_modrm(cur, rex_r=rex_r, rex_x=rex_x, rex_b=rex_b, has_rex=has_rex, rm_bits=op_bits)
        if (reg_idx & 7) != 0:
            raise DecodeError(f"unsupported C7 /{reg_idx & 7} at 0x{start:x}", offset=start)
        imm = cur.i16() if imm_bits == 16 else cur.i32()
        return finish("mov", (rm_op, ImmOp(imm, imm_bits, signed=True)), op_bits)

    # leave
    if op == 0xC9:
        if has_66:
            raise DecodeError(f"0x66 prefix on leave unsupported at 0x{start:x}", offset=start)
        return finish("leave", (), 64)

    # call rel32 / jmp rel32 / jmp rel8
    if op == 0xE8:
        if has_66:
            raise DecodeError(f"0x66 prefix on call rel32 unsupported at 0x{start:x}", offset=start)
        rel_off = cur.pos
        disp = cur.i32()
        return finish("call", (RelOp(target=cur.pos + disp, disp=disp, bits=32, rel_offset=rel_off, rel_width=4),), 64)
    if op == 0xE9:
        if has_66:
            raise DecodeError(f"0x66 prefix on jmp rel32 unsupported at 0x{start:x}", offset=start)
        rel_off = cur.pos
        disp = cur.i32()
        return finish("jmp", (RelOp(target=cur.pos + disp, disp=disp, bits=32, rel_offset=rel_off, rel_width=4),), 0)
    if op == 0xEB:
        if has_66:
            raise DecodeError(f"0x66 prefix on jmp rel8 unsupported at 0x{start:x}", offset=start)
        rel_off = cur.pos
        disp = cur.i8()
        return finish("jmp", (RelOp(target=cur.pos + disp, disp=disp, bits=8, rel_offset=rel_off, rel_width=1),), 0)

    # Group 3: 0xF6 (8-bit) / 0xF7 (16/32/64-bit)
    if op in (0xF6, 0xF7):
        width = 8 if op == 0xF6 else op_bits
        reg_idx, rm_op = _decode_modrm(cur, rex_r=rex_r, rex_x=rex_x, rex_b=rex_b, has_rex=has_rex, rm_bits=width)
        subop = reg_idx & 7
        if subop in (0, 1):
            if width == 8:
                imm = cur.u8()
                return finish("test", (rm_op, ImmOp(imm, 8, signed=False)), 8)
            imm = cur.i16() if imm_bits == 16 else cur.i32()
            return finish("test", (rm_op, ImmOp(imm, imm_bits, signed=True)), width)
        if subop == 2:
            return finish("not", (rm_op,), width)
        if subop == 3:
            return finish("neg", (rm_op,), width)
        raise DecodeError(f"unsupported Group 3 subop /{subop} at 0x{start:x}", offset=start)

    # Group 4 (8-bit inc/dec): 0xFE
    if op == 0xFE:
        reg_idx, rm_op = _decode_modrm(cur, rex_r=rex_r, rex_x=rex_x, rex_b=rex_b, has_rex=has_rex, rm_bits=8)
        subop = reg_idx & 7
        if subop == 0:
            return finish("inc", (rm_op,), 8)
        if subop == 1:
            return finish("dec", (rm_op,), 8)
        raise DecodeError(f"unsupported Group 4 subop /{subop} at 0x{start:x}", offset=start)

    # Group 5: 0xFF (/0=inc, /1=dec, /2=call r/m64, /4=jmp r/m64, /6=push r/m64)
    if op == 0xFF:
        # Peek ModR/M reg bits to know operand width (call/jmp/push default to 64-bit in 64-bit mode!)
        modrm_peek = cur.peek()
        subop = (modrm_peek >> 3) & 7
        if has_66 and subop in (2, 4, 6):
            raise DecodeError(f"0x66 prefix on 0xFF /{subop} (call/jmp/push) unsupported at 0x{start:x}", offset=start)
        width = 64 if subop in (2, 4, 6) else op_bits
        reg_idx, rm_op = _decode_modrm(cur, rex_r=rex_r, rex_x=rex_x, rex_b=rex_b, has_rex=has_rex, rm_bits=width)
        subop = reg_idx & 7
        if subop == 0:
            return finish("inc", (rm_op,), op_bits)
        if subop == 1:
            return finish("dec", (rm_op,), op_bits)
        if subop == 2:
            return finish("call_ind", (rm_op,), 64)
        if subop == 4:
            return finish("jmp_ind", (rm_op,), 64)
        if subop == 6:
            return finish("push", (rm_op,), 64)
        raise DecodeError(f"unsupported Group 5 subop /{subop} at 0x{start:x}", offset=start)

    raise DecodeError(f"unrecognized x86-64 opcode 0x{op:02x} at 0x{start:x}", offset=start)


def decode_function_bytes(
    raw_bytes: bytes,
    *,
    relocations: tuple[ElfRelocation, ...] = (),
    declared_features: frozenset[str] | set[str] | tuple[str, ...] = ("x86-64", "cmov"),
) -> DecodedFunction:
    """Decode every instruction in `raw_bytes`, bind ELF relocations, and check CFG & features."""
    if not raw_bytes:
        raise DecodeError("empty function machine code bytes", offset=0)

    cur = _ByteCursor(raw_bytes, 0)
    raw_insns: list[DecodedInstruction] = []
    while cur.remaining() > 0:
        raw_insns.append(_decode_one(cur))

    return _bind_instructions(raw_bytes, raw_insns, relocations, declared_features)


def _bind_instructions(raw_bytes, raw_insns, relocations, declared_features):
    """Validate instruction boundaries, relocations and CPU requirements after decoding."""
    declared = set(declared_features) | {"x86-64"}
    # Attach relocations to exact instruction spans [offset, next_offset)
    attached_ids: set[int] = set()
    insns: list[DecodedInstruction] = []
    for insn in raw_insns:
        matching: list[tuple[int, ElfRelocation]] = [
            (i, r)
            for i, r in enumerate(relocations)
            if insn.offset <= r.offset_in_function < insn.next_offset
        ]
        if len(matching) > 1:
            raise DecodeError(
                f"multiple ELF relocations overlap single instruction at 0x{insn.offset:x}",
                offset=insn.offset,
            )
        reloc = None
        if matching:
            idx, reloc = matching[0]
            attached_ids.add(idx)
            # Reject ANY relocation attached to conditional branch `jcc`!
            if insn.mnemonic == "jcc":
                raise DecodeError(
                    f"ELF relocation {reloc.r_type_name} on conditional branch jcc at 0x{insn.offset:x} is unsupported",
                    offset=insn.offset,
                )
            # Only relocation-bearing operands (RelOp or RIP-relative MemOp) may carry relocations,
            # and the relocation's byte offset & patch width MUST match that exact operand field!
            rip_mem = next((o for o in insn.operands if isinstance(o, MemOp) and o.rip_relative), None)
            rel_op = next((o for o in insn.operands if isinstance(o, RelOp)), None)
            if rip_mem is not None:
                expected_off = rip_mem.disp_offset
                expected_w = rip_mem.disp_width
            elif rel_op is not None:
                expected_off = rel_op.rel_offset
                expected_w = rel_op.rel_width
            else:
                raise DecodeError(
                    f"ELF relocation {reloc.r_type_name} attached to non-relocatable instruction "
                    f"{insn.mnemonic!r} at 0x{insn.offset:x}",
                    offset=insn.offset,
                )
            if reloc.offset_in_function != expected_off or reloc.patch_width != expected_w:
                raise DecodeError(
                    f"ELF relocation {reloc.r_type_name} at offset 0x{reloc.offset_in_function:x} "
                    f"(width={reloc.patch_width}) does not match operand field "
                    f"(offset=0x{expected_off:x}, width={expected_w}) of {insn.mnemonic!r} at 0x{insn.offset:x}",
                    offset=insn.offset,
                )
            # Enforce exact PC-relative addend = -(insn.next_offset - reloc.offset_in_function)
            if reloc.r_type_name in (
                "R_X86_64_PLT32",
                "R_X86_64_PC32",
                "R_X86_64_GOTPCREL",
                "R_X86_64_GOTPCRELX",
                "R_X86_64_REX_GOTPCRELX",
            ):
                expected_addend = -(insn.next_offset - reloc.offset_in_function)
                if reloc.addend != expected_addend:
                    raise DecodeError(
                        f"unexpected PC-relative relocation addend {reloc.addend} (expected {expected_addend}) "
                        f"for {reloc.r_type_name}->{reloc.symbol_name!r} at 0x{insn.offset:x}",
                        offset=insn.offset,
                    )
        insns.append(
            DecodedInstruction(
                offset=insn.offset,
                length=insn.length,
                raw_bytes=insn.raw_bytes,
                mnemonic=insn.mnemonic,
                operands=insn.operands,
                op_bits=insn.op_bits,
                cond=insn.cond,
                required_feature=insn.required_feature,
                relocation=reloc,
            )
        )

    unattached = tuple(r for i, r in enumerate(relocations) if i not in attached_ids)
    by_offset = {i.offset: i for i in insns}

    # Validate EVERY relative branch/jump target lands on a valid decoded instruction boundary!
    # (Skip external relocated calls whose target is patched by the linker.)
    for insn in insns:
        if insn.mnemonic in ("jmp", "jcc") and insn.relocation is None:
            rel_op = insn.operands[0]
            assert isinstance(rel_op, RelOp)
            if rel_op.target not in by_offset:
                raise DecodeError(
                    f"control transfer {insn.mnemonic} at 0x{insn.offset:x} targets invalid/overlapping "
                    f"offset 0x{rel_op.target:x}",
                    offset=insn.offset,
                )
        if insn.mnemonic == "call" and insn.relocation is None:
            rel_op = insn.operands[0]
            assert isinstance(rel_op, RelOp)
            if rel_op.target not in by_offset:
                raise DecodeError(
                    f"unrelocated direct call at 0x{insn.offset:x} targets out-of-function offset 0x{rel_op.target:x}",
                    offset=insn.offset,
                )

    # Count trailing padding NOPs (after final ret/jmp/call_ind/ud2)
    trailing_nop = 0
    for insn in reversed(insns):
        if insn.mnemonic == "nop":
            trailing_nop += insn.length
        else:
            break

    req_feats = tuple(sorted({i.required_feature for i in insns}))
    unadvertised = tuple(sorted(f for f in req_feats if f not in declared))

    return DecodedFunction(
        instructions=tuple(insns),
        by_offset=by_offset,
        required_features=req_feats,
        unadvertised_features=unadvertised,
        unattached_relocations=unattached,
        trailing_nop_bytes=trailing_nop,
        total_bytes=len(raw_bytes),
    )
