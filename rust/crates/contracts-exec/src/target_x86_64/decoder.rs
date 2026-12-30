//! Checked raw x86-64 machine-code byte decoder with explicit CPU feature gating (#203).
//!
//! Decodes raw ELF64 `.text` bytes directly — never relying on `objdump` text.
//! Handles legacy prefixes, REX (`0x40..0x4F`), ModR/M, SIB, disp8/disp32,
//! RIP-relative addressing, 8/16/32/64-bit registers (`ah..bh` vs REX `spl..dil`),
//! `xorb $-1` (`80 F0 FF` / `34 FF`), `cmovcc`, `setcc`, `endbr64`, multi-byte NOPs,
//! VEX/EVEX feature detection (`avx`/`avx512f`), optional `LOCK`/fence/xchg decoding
//! for concurrency lowering, strict relocation attachment, and branch-target
//! instruction-boundary validation. Fails closed on ANY unrecognized opcode or prefix.

use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

use crate::error::ExecError;
use crate::target_x86_64::elf_obj::ElfRelocation;

pub const REGS_64: [&str; 16] = [
    "rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi", "r8", "r9", "r10", "r11", "r12", "r13",
    "r14", "r15",
];
pub const REGS_32: [&str; 16] = [
    "eax", "ecx", "edx", "ebx", "esp", "ebp", "esi", "edi", "r8d", "r9d", "r10d", "r11d", "r12d",
    "r13d", "r14d", "r15d",
];
pub const REGS_16: [&str; 16] = [
    "ax", "cx", "dx", "bx", "sp", "bp", "si", "di", "r8w", "r9w", "r10w", "r11w", "r12w", "r13w",
    "r14w", "r15w",
];
pub const REGS_8_REX: [&str; 16] = [
    "al", "cl", "dl", "bl", "spl", "bpl", "sil", "dil", "r8b", "r9b", "r10b", "r11b", "r12b",
    "r13b", "r14b", "r15b",
];
pub const REGS_8_NOREX: [&str; 8] = ["al", "cl", "dl", "bl", "ah", "ch", "dh", "bh"];
pub const REGS_XMM: [&str; 16] = [
    "xmm0", "xmm1", "xmm2", "xmm3", "xmm4", "xmm5", "xmm6", "xmm7", "xmm8", "xmm9", "xmm10",
    "xmm11", "xmm12", "xmm13", "xmm14", "xmm15",
];

pub const COND_CODES: [&str; 16] = [
    "o", "no", "b", "ae", "e", "ne", "be", "a", "s", "ns", "p", "np", "l", "ge", "le", "g",
];

/// Decoded x86-64 instruction operand.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "kebab-case")]
pub enum Operand {
    Reg {
        name: String,
        canonical: String,
        bits: u8,
        high_byte: bool,
    },
    Imm {
        value: i128,
        bits: u8,
        signed: bool,
    },
    Mem {
        base: Option<String>,
        index: Option<String>,
        scale: u8,
        disp: i32,
        bits: u8,
        rip_relative: bool,
        rip_next: Option<usize>,
        disp_offset: Option<usize>,
        disp_width: usize,
    },
    Rel {
        target: isize,
        disp: i32,
        bits: u8,
        rel_offset: usize,
        rel_width: usize,
    },
}

/// Decoded x86-64 machine instruction.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DecodedInstruction {
    pub offset: usize,
    pub length: usize,
    pub hex: String,
    pub mnemonic: String,
    pub operands: Vec<Operand>,
    pub op_bits: u8,
    pub cond: Option<String>,
    pub lock_prefix: bool,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub fs_segment: bool,
    pub required_feature: String,
    pub relocation: Option<ElfRelocation>,
    /// Optional second non-overlapping relocation on instructions that encode
    /// both a memory displacement and an immediate (e.g. `movq $imm32, disp32(%rip)`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub secondary_relocation: Option<ElfRelocation>,
}

impl DecodedInstruction {
    pub const fn next_offset(&self) -> usize {
        self.offset + self.length
    }
}

/// Decoded function stream with feature audit and relocation attachment.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DecodedFunction {
    pub instructions: Vec<DecodedInstruction>,
    pub required_features: Vec<String>,
    pub unadvertised_features: Vec<String>,
    pub unattached_relocations: Vec<ElfRelocation>,
    pub total_bytes: usize,
}

impl DecodedFunction {
    pub fn by_offset(&self) -> BTreeMap<usize, &DecodedInstruction> {
        self.instructions.iter().map(|i| (i.offset, i)).collect()
    }
}

/// Bitmask encoding for declared/used x86-64 CPU ISA features (matches `TargetX86_64.antt`).
pub fn feature_bitmask(features: &[String]) -> u64 {
    let mut mask = 0u64;
    for f in features {
        mask |= match f.as_str() {
            "x86-64" => 1 << 0,
            "cmov" => 1 << 1,
            "ibt" => 1 << 2,
            "sse2" => 1 << 3,
            "avx" => 1 << 4,
            "bmi1" => 1 << 5,
            "bmi2" => 1 << 6,
            "avx512f" => 1 << 7,
            "lzcnt" => 1 << 8,
            "popcnt" => 1 << 9,
            _ => 1 << 15,
        };
    }
    mask
}

fn reg_op(idx: usize, bits: u8, has_rex: bool, offset: usize) -> Result<Operand, ExecError> {
    match bits {
        64 => Ok(Operand::Reg {
            name: REGS_64[idx].to_string(),
            canonical: REGS_64[idx].to_string(),
            bits: 64,
            high_byte: false,
        }),
        128 => Ok(Operand::Reg {
            name: REGS_XMM[idx].to_string(),
            canonical: REGS_XMM[idx].to_string(),
            bits: 128,
            high_byte: false,
        }),
        32 => Ok(Operand::Reg {
            name: REGS_32[idx].to_string(),
            canonical: REGS_64[idx].to_string(),
            bits: 32,
            high_byte: false,
        }),
        16 => Ok(Operand::Reg {
            name: REGS_16[idx].to_string(),
            canonical: REGS_64[idx].to_string(),
            bits: 16,
            high_byte: false,
        }),
        8 => {
            if has_rex {
                Ok(Operand::Reg {
                    name: REGS_8_REX[idx].to_string(),
                    canonical: REGS_64[idx].to_string(),
                    bits: 8,
                    high_byte: false,
                })
            } else if idx >= 4 {
                Ok(Operand::Reg {
                    name: REGS_8_NOREX[idx].to_string(),
                    canonical: REGS_64[idx - 4].to_string(),
                    bits: 8,
                    high_byte: true,
                })
            } else {
                Ok(Operand::Reg {
                    name: REGS_8_NOREX[idx].to_string(),
                    canonical: REGS_64[idx].to_string(),
                    bits: 8,
                    high_byte: false,
                })
            }
        }
        other => Err(ExecError::Decode {
            offset,
            message: format!("invalid register width {other}"),
            required_feature: None,
        }),
    }
}

struct Cursor<'a> {
    data: &'a [u8],
    pos: usize,
}

impl<'a> Cursor<'a> {
    fn remaining(&self) -> usize {
        self.data.len().saturating_sub(self.pos)
    }

    fn peek(&self) -> Result<u8, ExecError> {
        self.data.get(self.pos).copied().ok_or(ExecError::Decode {
            offset: self.pos,
            message: "truncated x86-64 instruction".to_string(),
            required_feature: None,
        })
    }

    fn u8(&mut self) -> Result<u8, ExecError> {
        let b = self.peek()?;
        self.pos += 1;
        Ok(b)
    }

    fn i8(&mut self) -> Result<i8, ExecError> {
        Ok(self.u8()? as i8)
    }

    fn u16(&mut self) -> Result<u16, ExecError> {
        if self.pos + 2 > self.data.len() {
            return Err(ExecError::Decode {
                offset: self.pos,
                message: "truncated 16-bit immediate".to_string(),
                required_feature: None,
            });
        }
        let v = u16::from_le_bytes([self.data[self.pos], self.data[self.pos + 1]]);
        self.pos += 2;
        Ok(v)
    }

    fn i32(&mut self) -> Result<i32, ExecError> {
        if self.pos + 4 > self.data.len() {
            return Err(ExecError::Decode {
                offset: self.pos,
                message: "truncated 32-bit operand".to_string(),
                required_feature: None,
            });
        }
        let v = i32::from_le_bytes([
            self.data[self.pos],
            self.data[self.pos + 1],
            self.data[self.pos + 2],
            self.data[self.pos + 3],
        ]);
        self.pos += 4;
        Ok(v)
    }

    fn u64(&mut self) -> Result<u64, ExecError> {
        if self.pos + 8 > self.data.len() {
            return Err(ExecError::Decode {
                offset: self.pos,
                message: "truncated 64-bit immediate".to_string(),
                required_feature: None,
            });
        }
        let mut arr = [0u8; 8];
        arr.copy_from_slice(&self.data[self.pos..self.pos + 8]);
        self.pos += 8;
        Ok(u64::from_le_bytes(arr))
    }
}

#[allow(clippy::too_many_arguments)]
fn decode_modrm(
    cur: &mut Cursor<'_>,
    rex_r: usize,
    rex_x: usize,
    rex_b: usize,
    has_rex: bool,
    rm_bits: u8,
    mem_bits: u8,
    start: usize,
) -> Result<(usize, Operand), ExecError> {
    let modrm = cur.u8()?;
    let mode = (modrm >> 6) & 0x3;
    let reg = (((modrm >> 3) & 0x7) as usize) | (rex_r << 3);
    let rm_low = (modrm & 0x7) as usize;
    let rm = rm_low | (rex_b << 3);

    if mode == 3 {
        return Ok((reg, reg_op(rm, rm_bits, has_rex, start)?));
    }

    if rm_low == 4 {
        let sib = cur.u8()?;
        let scale = 1u8 << ((sib >> 6) & 0x3);
        let idx_raw = (((sib >> 3) & 0x7) as usize) | (rex_x << 3);
        let base_low = (sib & 0x7) as usize;
        let base_raw = base_low | (rex_b << 3);
        let index = if idx_raw == 4 {
            None
        } else {
            Some(REGS_64[idx_raw].to_string())
        };
        let (base, disp) = if mode == 0 && base_low == 5 {
            (None, cur.i32()?)
        } else {
            let d = match mode {
                0 => 0,
                1 => cur.i8()? as i32,
                _ => cur.i32()?,
            };
            (Some(REGS_64[base_raw].to_string()), d)
        };
        return Ok((
            reg,
            Operand::Mem {
                base,
                index,
                scale,
                disp,
                bits: mem_bits,
                rip_relative: false,
                rip_next: None,
                disp_offset: None,
                disp_width: 0,
            },
        ));
    }

    if mode == 0 && rm_low == 5 {
        let disp_offset = cur.pos;
        let disp = cur.i32()?;
        return Ok((
            reg,
            Operand::Mem {
                base: None,
                index: None,
                scale: 1,
                disp,
                bits: mem_bits,
                rip_relative: true,
                rip_next: None,
                disp_offset: Some(disp_offset),
                disp_width: 4,
            },
        ));
    }

    let disp = match mode {
        0 => 0,
        1 => cur.i8()? as i32,
        _ => cur.i32()?,
    };
    Ok((
        reg,
        Operand::Mem {
            base: Some(REGS_64[rm].to_string()),
            index: None,
            scale: 1,
            disp,
            bits: mem_bits,
            rip_relative: false,
            rip_next: None,
            disp_offset: None,
            disp_width: 0,
        },
    ))
}

fn finalize_rip(operands: &mut [Operand], next_offset: usize) {
    for op in operands {
        if let Operand::Mem {
            rip_relative: true,
            rip_next,
            ..
        } = op
        {
            *rip_next = Some(next_offset);
        }
    }
}

fn group1_mnemonic(reg_field: usize, offset: usize) -> Result<&'static str, ExecError> {
    match reg_field & 0x7 {
        0 => Ok("add"),
        1 => Ok("or"),
        2 => Ok("adc"),
        3 => Ok("sbb"),
        4 => Ok("and"),
        5 => Ok("sub"),
        6 => Ok("xor"),
        7 => Ok("cmp"),
        _ => Err(ExecError::Decode {
            offset,
            message: format!("invalid Group 1 reg field {reg_field}"),
            required_feature: None,
        }),
    }
}

fn decode_one(cur: &mut Cursor<'_>, allow_lock_and_fences: bool) -> Result<DecodedInstruction, ExecError> {
    let start = cur.pos;
    let mut p66 = 0usize;
    let mut p_f2 = false;
    let mut p_f3 = false;
    let mut p_cs = false;
    let mut p_fs = false;
    let mut p_lock = false;

    while cur.remaining() > 0 {
        match cur.peek()? {
            0x66 => {
                p66 += 1;
                cur.u8()?;
            }
            0x2E => {
                if p_cs {
                    return Err(ExecError::Decode {
                        offset: start,
                        message: "duplicate CS segment prefix".to_string(),
                        required_feature: None,
                    });
                }
                p_cs = true;
                cur.u8()?;
            }
            0xF3 => {
                if p_f3 || p_f2 {
                    return Err(ExecError::Decode {
                        offset: start,
                        message: "conflicting REP prefix".to_string(),
                        required_feature: None,
                    });
                }
                p_f3 = true;
                cur.u8()?;
            }
            0xF2 => {
                if p_f2 || p_f3 {
                    return Err(ExecError::Decode {
                        offset: start,
                        message: "conflicting REPNE prefix".to_string(),
                        required_feature: None,
                    });
                }
                p_f2 = true;
                cur.u8()?;
            }
            0xF0 => {
                if !allow_lock_and_fences {
                    return Err(ExecError::Decode {
                        offset: start,
                        message: "LOCK prefix (0xF0) forbidden in sequential x86-64 decoder".to_string(),
                        required_feature: None,
                    });
                }
                if p_lock {
                    return Err(ExecError::Decode {
                        offset: start,
                        message: "duplicate LOCK prefix".to_string(),
                        required_feature: None,
                    });
                }
                p_lock = true;
                cur.u8()?;
            }
            0x64 if allow_lock_and_fences => {
                if p_fs {
                    return Err(ExecError::Decode {
                        offset: start,
                        message: "duplicate FS segment prefix".to_string(),
                        required_feature: None,
                    });
                }
                p_fs = true;
                cur.u8()?;
            }
            0x26 | 0x36 | 0x3E | 0x64 | 0x65 | 0x67 => {
                return Err(ExecError::Decode {
                    offset: start,
                    message: format!("unsupported segment/addr-size prefix 0x{:02x}", cur.peek()?),
                    required_feature: None,
                });
            }
            _ => break,
        }
    }

    // Optional REX prefix (0x40..0x4F)
    let mut has_rex = false;
    let mut rex_w = 0usize;
    let mut rex_r = 0usize;
    let mut rex_x = 0usize;
    let mut rex_b = 0usize;
    if cur.remaining() > 0 && (0x40..=0x4F).contains(&cur.peek()?) {
        let rex = cur.u8()?;
        has_rex = true;
        rex_w = ((rex >> 3) & 1) as usize;
        rex_r = ((rex >> 2) & 1) as usize;
        rex_x = ((rex >> 1) & 1) as usize;
        rex_b = (rex & 1) as usize;
    }

    let op = cur.u8()?;
    let default_bits: u8 = if rex_w != 0 {
        64
    } else if p66 > 0 {
        16
    } else {
        32
    };

    // Detect VEX / EVEX vector prefixes explicitly for CPU feature gating!
    if op == 0xC4 || op == 0xC5 {
        return Err(ExecError::Decode {
            offset: start,
            message: format!("VEX-encoded AVX/BMI instruction (0x{op:02x}) requires `avx` feature"),
            required_feature: Some("avx".to_string()),
        });
    }
    if op == 0x62 {
        return Err(ExecError::Decode {
            offset: start,
            message: "EVEX-encoded AVX-512 instruction (0x62) requires `avx512f` feature".to_string(),
            required_feature: Some("avx512f".to_string()),
        });
    }

    let make = |mnemonic: &str,
                mut operands: Vec<Operand>,
                op_bits: u8,
                cond: Option<&str>,
                feature: &str,
                end_pos: usize|
     -> Result<DecodedInstruction, ExecError> {
        finalize_rip(&mut operands, end_pos);
        // Validate LOCK prefix (0xF0): ONLY legal on memory-dest LOCKable RMW instructions!
        if p_lock {
            let lockable_mnem = matches!(
                mnemonic,
                "add" | "adc" | "and" | "or" | "sbb" | "sub" | "xor" | "inc" | "dec" | "neg"
                    | "not" | "xchg" | "xadd" | "cmpxchg" | "cmpxchg8b" | "cmpxchg16b" | "bts"
                    | "btr" | "btc"
            );
            let has_mem_dest = matches!(operands.first(), Some(Operand::Mem { .. }));
            if !lockable_mnem || !has_mem_dest {
                return Err(ExecError::Decode {
                    offset: start,
                    message: format!(
                        "illegal LOCK prefix (0xF0) on `{mnemonic}` without memory destination"
                    ),
                    required_feature: None,
                });
            }
        }
        Ok(DecodedInstruction {
            offset: start,
            length: end_pos - start,
            hex: hex::encode(&cur.data[start..end_pos]),
            mnemonic: mnemonic.to_string(),
            operands,
            op_bits,
            cond: cond.map(ToString::to_string),
            lock_prefix: p_lock,
            fs_segment: p_fs,
            required_feature: feature.to_string(),
            relocation: None,
            secondary_relocation: None,
        })
    };

    // Multi-byte NOPs with CS prefix are ONLY legal for `0F 1F`
    if p_cs && op != 0x0F {
        return Err(ExecError::Decode {
            offset: start,
            message: format!("unexpected CS prefix before opcode 0x{op:02x}"),
            required_feature: None,
        });
    }

    // Two-byte escape `0x0F`
    if op == 0x0F {
        let op2 = cur.u8()?;
        // `endbr64`: F3 0F 1E FA — the ONLY legal F3-prefixed 0x0F instruction we decode!
        if p_f3 && op2 == 0x1E {
            let b3 = cur.u8()?;
            if b3 == 0xFA {
                return make("endbr64", vec![], 0, None, "ibt", cur.pos);
            }
            return Err(ExecError::Decode {
                offset: start,
                message: format!("unsupported F3 0F 1E 0x{b3:02x}"),
                required_feature: None,
            });
        }
        // `movdqu`: F3 0F 6F (xmm, xmm/m128), F3 0F 7F (xmm/m128, xmm)
        if p_f3 && (op2 == 0x6F || op2 == 0x7F) {
            let (reg, rm) = decode_modrm(cur, rex_r, rex_x, rex_b, has_rex, 128, 128, start)?;
            let xmm = reg_op(reg, 128, has_rex, start)?;
            let ops = if op2 == 0x6F {
                vec![xmm, rm]
            } else {
                vec![rm, xmm]
            };
            return make("movdqu", ops, 128, None, "sse2", cur.pos);
        }
        // `popcnt`: F3 0F B8, `tzcnt`: F3 0F BC, `lzcnt`: F3 0F BD
        if p_f3 && matches!(op2, 0xB8 | 0xBC | 0xBD) {
            let (reg, rm) =
                decode_modrm(cur, rex_r, rex_x, rex_b, has_rex, default_bits, default_bits, start)?;
            let dst = reg_op(reg, default_bits, has_rex, start)?;
            let (mnem, feat) = match op2 {
                0xB8 => ("popcnt", "popcnt"),
                0xBC => ("tzcnt", "bmi1"),
                0xBD => ("lzcnt", "lzcnt"),
                _ => unreachable!(),
            };
            return make(mnem, vec![dst, rm], default_bits, None, feat, cur.pos);
        }
        // Reject F2/F3 on ALL other 0x0F opcodes fail-closed!
        if p_f2 || p_f3 {
            return Err(ExecError::Decode {
                offset: start,
                message: format!("unsupported REP/REPNE prefix before 0x0F 0x{op2:02x}"),
                required_feature: None,
            });
        }
        // Reject CS segment override on 0x0F opcodes other than 0F 1F NOP!
        if p_cs && op2 != 0x1F {
            return Err(ExecError::Decode {
                offset: start,
                message: format!("unexpected CS prefix before 0x0F 0x{op2:02x}"),
                required_feature: None,
            });
        }
        // `ud2`: 0F 0B
        if op2 == 0x0B {
            return make("ud2", vec![], 0, None, "x86-64", cur.pos);
        }
        // Multi-byte NOP: 0F 1F /0
        if op2 == 0x1F {
            let _ = decode_modrm(cur, rex_r, rex_x, rex_b, has_rex, 32, 32, start)?;
            return make("nop", vec![], 0, None, "x86-64", cur.pos);
        }
        // `cmovcc r, r/m`: 0F 40..4F
        if (0x40..=0x4F).contains(&op2) {
            let cc = COND_CODES[(op2 - 0x40) as usize];
            let (reg, rm) = decode_modrm(cur, rex_r, rex_x, rex_b, has_rex, default_bits, default_bits, start)?;
            let dst = reg_op(reg, default_bits, has_rex, start)?;
            return make(&format!("cmov{cc}"), vec![dst, rm], default_bits, Some(cc), "cmov", cur.pos);
        }
        // `jcc rel32`: 0F 80..8F
        if (0x80..=0x8F).contains(&op2) {
            let cc = COND_CODES[(op2 - 0x80) as usize];
            let rel_off = cur.pos;
            let disp = cur.i32()?;
            let target = (cur.pos as isize) + (disp as isize);
            return make(
                &format!("j{cc}"),
                vec![Operand::Rel {
                    target,
                    disp,
                    bits: 32,
                    rel_offset: rel_off,
                    rel_width: 4,
                }],
                0,
                Some(cc),
                "x86-64",
                cur.pos,
            );
        }
        // `setcc r/m8`: 0F 90..9F
        if (0x90..=0x9F).contains(&op2) {
            let cc = COND_CODES[(op2 - 0x90) as usize];
            let (_, rm) = decode_modrm(cur, rex_r, rex_x, rex_b, has_rex, 8, 8, start)?;
            return make(&format!("set{cc}"), vec![rm], 8, Some(cc), "x86-64", cur.pos);
        }
        // `imul r, r/m`: 0F AF
        if op2 == 0xAF {
            let (reg, rm) = decode_modrm(cur, rex_r, rex_x, rex_b, has_rex, default_bits, default_bits, start)?;
            let dst = reg_op(reg, default_bits, has_rex, start)?;
            return make("imul", vec![dst, rm], default_bits, None, "x86-64", cur.pos);
        }
        // `cmpxchg r/m, r`: 0F B0 (8-bit) / 0F B1 (16/32/64-bit)
        if allow_lock_and_fences && (op2 == 0xB0 || op2 == 0xB1) {
            let bits = if op2 == 0xB0 { 8 } else { default_bits };
            let (reg, rm) = decode_modrm(cur, rex_r, rex_x, rex_b, has_rex, bits, bits, start)?;
            let src = reg_op(reg, bits, has_rex, start)?;
            return make("cmpxchg", vec![rm, src], bits, None, "x86-64", cur.pos);
        }
        // `xadd r/m, r`: 0F C0 (8-bit) / 0F C1 (16/32/64-bit)
        if allow_lock_and_fences && (op2 == 0xC0 || op2 == 0xC1) {
            let bits = if op2 == 0xC0 { 8 } else { default_bits };
            let (reg, rm) = decode_modrm(cur, rex_r, rex_x, rex_b, has_rex, bits, bits, start)?;
            let src = reg_op(reg, bits, has_rex, start)?;
            return make("xadd", vec![rm, src], bits, None, "x86-64", cur.pos);
        }
        // `lfence`/`mfence`/`sfence`: 0F AE E8 / F0 / F8
        // `ldmxcsr m32` (0F AE /2) and `stmxcsr m32` (0F AE /3)
        if op2 == 0xAE {
            let b3 = cur.peek()?;
            if allow_lock_and_fences && matches!(b3, 0xE8 | 0xF0 | 0xF8) {
                cur.u8()?;
                let mnem = match b3 {
                    0xE8 => "lfence",
                    0xF0 => "mfence",
                    0xF8 => "sfence",
                    _ => unreachable!(),
                };
                return make(mnem, vec![], 0, None, "sse2", cur.pos);
            }
            if (b3 >> 6) != 3 && matches!((b3 >> 3) & 0x7, 2 | 3) {
                let (reg, rm) = decode_modrm(cur, 0, rex_x, rex_b, has_rex, 32, 32, start)?;
                let mnem = if (reg & 0x7) == 2 { "ldmxcsr" } else { "stmxcsr" };
                return make(mnem, vec![rm], 32, None, "sse2", cur.pos);
            }
            return Err(ExecError::Decode {
                offset: start,
                message: format!("unsupported 0F AE 0x{b3:02x}"),
                required_feature: None,
            });
        }
        // Bit-test & bit-scan instructions:
        // `bt` (0F A3), `bts` (0F AB), `btr` (0F B3), `btc` (0F BB)
        if matches!(op2, 0xA3 | 0xAB | 0xB3 | 0xBB) {
            let (reg, rm) =
                decode_modrm(cur, rex_r, rex_x, rex_b, has_rex, default_bits, default_bits, start)?;
            let src = reg_op(reg, default_bits, has_rex, start)?;
            let mnem = match op2 {
                0xA3 => "bt",
                0xAB => "bts",
                0xB3 => "btr",
                0xBB => "btc",
                _ => unreachable!(),
            };
            return make(mnem, vec![rm, src], default_bits, None, "x86-64", cur.pos);
        }
        // Group 8 bit-test imm8: 0F BA /4 (bt), /5 (bts), /6 (btr), /7 (btc)
        if op2 == 0xBA {
            let (reg, rm) =
                decode_modrm(cur, 0, rex_x, rex_b, has_rex, default_bits, default_bits, start)?;
            let mnem = match reg & 0x7 {
                4 => "bt",
                5 => "bts",
                6 => "btr",
                7 => "btc",
                other => {
                    return Err(ExecError::Decode {
                        offset: start,
                        message: format!("unsupported 0F BA /{other}"),
                        required_feature: None,
                    });
                }
            };
            let imm = cur.u8()? as i128;
            return make(
                mnem,
                vec![rm, Operand::Imm { value: imm, bits: 8, signed: false }],
                default_bits,
                None,
                "x86-64",
                cur.pos,
            );
        }
        // `bsf` (0F BC) / `bsr` (0F BD)
        if op2 == 0xBC || op2 == 0xBD {
            let (reg, rm) =
                decode_modrm(cur, rex_r, rex_x, rex_b, has_rex, default_bits, default_bits, start)?;
            let dst = reg_op(reg, default_bits, has_rex, start)?;
            let mnem = if op2 == 0xBC { "bsf" } else { "bsr" };
            return make(mnem, vec![dst, rm], default_bits, None, "x86-64", cur.pos);
        }
        // `cmpxchg8b` / `cmpxchg16b`: 0F C7 /1 (memory operand)
        if allow_lock_and_fences && op2 == 0xC7 {
            let b3 = cur.peek()?;
            if (b3 >> 6) != 3 && ((b3 >> 3) & 0x7) == 1 {
                let mem_bits = if rex_w != 0 { 128 } else { 64 };
                let (_, rm) =
                    decode_modrm(cur, 0, rex_x, rex_b, has_rex, mem_bits, mem_bits, start)?;
                let mnem = if rex_w != 0 { "cmpxchg16b" } else { "cmpxchg8b" };
                return make(mnem, vec![rm], mem_bits, None, "x86-64", cur.pos);
            }
            return Err(ExecError::Decode {
                offset: start,
                message: format!("unsupported 0F C7 0x{b3:02x}"),
                required_feature: None,
            });
        }
        // `bswap r32/r64`: 0F C8..CF
        if (0xC8..=0xCF).contains(&op2) {
            let bits = if rex_w != 0 { 64 } else { 32 };
            let r = ((op2 - 0xC8) as usize) | (rex_b << 3);
            let reg = reg_op(r, bits, has_rex, start)?;
            return make("bswap", vec![reg], bits, None, "x86-64", cur.pos);
        }
        // `movzx`: 0F B6 (r/m8), 0F B7 (r/m16)
        if op2 == 0xB6 || op2 == 0xB7 {
            let src_bits = if op2 == 0xB6 { 8 } else { 16 };
            let (reg, rm) = decode_modrm(cur, rex_r, rex_x, rex_b, has_rex, src_bits, src_bits, start)?;
            let dst = reg_op(reg, default_bits, has_rex, start)?;
            return make("movzx", vec![dst, rm], default_bits, None, "x86-64", cur.pos);
        }
        // `movsx`: 0F BE (r/m8), 0F BF (r/m16)
        if op2 == 0xBE || op2 == 0xBF {
            let src_bits = if op2 == 0xBE { 8 } else { 16 };
            let (reg, rm) = decode_modrm(cur, rex_r, rex_x, rex_b, has_rex, src_bits, src_bits, start)?;
            let dst = reg_op(reg, default_bits, has_rex, start)?;
            return make("movsx", vec![dst, rm], default_bits, None, "x86-64", cur.pos);
        }
        // Baseline SSE/SSE2 128-bit zeroing and moves emitted by `-O2` (gated on `sse2`):
        // `movups`/`movupd` (0F 10/11), `movaps`/`movapd` (0F 28/29),
        // `xorps`/`xorpd` (0F 57), `movdqa` (66 0F 6F/7F), `pxor` (66 0F EF).
        let has_66 = p66 > 0;
        if matches!(op2, 0x10 | 0x11 | 0x28 | 0x29 | 0x57)
            || (has_66 && matches!(op2, 0x6F | 0x7F | 0xEF))
        {
            let (reg, rm) = decode_modrm(cur, rex_r, rex_x, rex_b, has_rex, 128, 128, start)?;
            let xmm = reg_op(reg, 128, has_rex, start)?;
            let (mnem, ops) = match op2 {
                0x10 => (if has_66 { "movupd" } else { "movups" }, vec![xmm, rm]),
                0x11 => (if has_66 { "movupd" } else { "movups" }, vec![rm, xmm]),
                0x28 => (if has_66 { "movapd" } else { "movaps" }, vec![xmm, rm]),
                0x29 => (if has_66 { "movapd" } else { "movaps" }, vec![rm, xmm]),
                0x57 => (if has_66 { "xorpd" } else { "xorps" }, vec![xmm, rm]),
                0x6F => ("movdqa", vec![xmm, rm]),
                0x7F => ("movdqa", vec![rm, xmm]),
                0xEF => ("pxor", vec![xmm, rm]),
                _ => unreachable!(),
            };
            return make(mnem, ops, 128, None, "sse2", cur.pos);
        }

        return Err(ExecError::Decode {
            offset: start,
            message: format!("unsupported two-byte opcode 0x0F 0x{op2:02x}"),
            required_feature: None,
        });
    }

    // `pause`: F3 90 (spin-wait hint, SSE2 baseline)
    if p_f3 && !p_f2 && op == 0x90 && !has_rex && p66 == 0 && !p_lock {
        return make("pause", vec![], 0, None, "sse2", cur.pos);
    }

    // Reject REP/REPNE on all other non-0x0F instructions
    if p_f2 || p_f3 {
        return Err(ExecError::Decode {
            offset: start,
            message: format!("unsupported REP/REPNE prefix before opcode 0x{op:02x}"),
            required_feature: None,
        });
    }

    // One-byte opcodes
    match op {
        // `push r64`: 50..57
        0x50..=0x57 => {
            let r = ((op - 0x50) as usize) | (rex_b << 3);
            let reg = reg_op(r, 64, has_rex, start)?;
            make("push", vec![reg], 64, None, "x86-64", cur.pos)
        }
        // `pop r64`: 58..5F
        0x58..=0x5F => {
            let r = ((op - 0x58) as usize) | (rex_b << 3);
            let reg = reg_op(r, 64, has_rex, start)?;
            make("pop", vec![reg], 64, None, "x86-64", cur.pos)
        }
        // `movsxd r64, r/m32`: 63
        0x63 => {
            let (reg, rm) = decode_modrm(cur, rex_r, rex_x, rex_b, has_rex, 32, 32, start)?;
            let dst = reg_op(reg, default_bits, has_rex, start)?;
            make("movsxd", vec![dst, rm], default_bits, None, "x86-64", cur.pos)
        }
        // `push imm32` (68) / `push imm8` (6A)
        0x68 => {
            let imm = cur.i32()? as i128;
            make(
                "push",
                vec![Operand::Imm {
                    value: imm,
                    bits: 32,
                    signed: true,
                }],
                64,
                None,
                "x86-64",
                cur.pos,
            )
        }
        0x6A => {
            let imm = cur.i8()? as i128;
            make(
                "push",
                vec![Operand::Imm {
                    value: imm,
                    bits: 8,
                    signed: true,
                }],
                64,
                None,
                "x86-64",
                cur.pos,
            )
        }
        // `imul r, r/m, imm32` (69) / `imul r, r/m, imm8` (6B)
        0x69 => {
            let (reg, rm) =
                decode_modrm(cur, rex_r, rex_x, rex_b, has_rex, default_bits, default_bits, start)?;
            let dst = reg_op(reg, default_bits, has_rex, start)?;
            let imm = if default_bits == 16 {
                Operand::Imm {
                    value: (cur.u16()? as i16) as i128,
                    bits: 16,
                    signed: true,
                }
            } else {
                Operand::Imm {
                    value: cur.i32()? as i128,
                    bits: 32,
                    signed: true,
                }
            };
            make("imul", vec![dst, rm, imm], default_bits, None, "x86-64", cur.pos)
        }
        0x6B => {
            let (reg, rm) =
                decode_modrm(cur, rex_r, rex_x, rex_b, has_rex, default_bits, default_bits, start)?;
            let dst = reg_op(reg, default_bits, has_rex, start)?;
            let imm = cur.i8()? as i128;
            make(
                "imul",
                vec![
                    dst,
                    rm,
                    Operand::Imm {
                        value: imm,
                        bits: 8,
                        signed: true,
                    },
                ],
                default_bits,
                None,
                "x86-64",
                cur.pos,
            )
        }
        // `jcc rel8`: 70..7F
        0x70..=0x7F => {
            let cc = COND_CODES[(op - 0x70) as usize];
            let rel_off = cur.pos;
            let disp = cur.i8()? as i32;
            let target = (cur.pos as isize) + (disp as isize);
            make(
                &format!("j{cc}"),
                vec![Operand::Rel {
                    target,
                    disp,
                    bits: 8,
                    rel_offset: rel_off,
                    rel_width: 1,
                }],
                0,
                Some(cc),
                "x86-64",
                cur.pos,
            )
        }
        // Standard ALU r/m, r and r, r/m + AL/rAX imm
        // add(00..05), or(08..0D), adc(10..15), sbb(18..1D), and(20..25), sub(28..2D), xor(30..35), cmp(38..3D)
        0x00..=0x05
        | 0x08..=0x0D
        | 0x10..=0x15
        | 0x18..=0x1D
        | 0x20..=0x25
        | 0x28..=0x2D
        | 0x30..=0x35
        | 0x38..=0x3D => {
            let mnem = group1_mnemonic((op >> 3) as usize, start)?;
            let sub = op & 0x7;
            match sub {
                0 => {
                    let (reg, rm) = decode_modrm(cur, rex_r, rex_x, rex_b, has_rex, 8, 8, start)?;
                    let src = reg_op(reg, 8, has_rex, start)?;
                    make(mnem, vec![rm, src], 8, None, "x86-64", cur.pos)
                }
                1 => {
                    let (reg, rm) = decode_modrm(cur, rex_r, rex_x, rex_b, has_rex, default_bits, default_bits, start)?;
                    let src = reg_op(reg, default_bits, has_rex, start)?;
                    make(mnem, vec![rm, src], default_bits, None, "x86-64", cur.pos)
                }
                2 => {
                    let (reg, rm) = decode_modrm(cur, rex_r, rex_x, rex_b, has_rex, 8, 8, start)?;
                    let dst = reg_op(reg, 8, has_rex, start)?;
                    make(mnem, vec![dst, rm], 8, None, "x86-64", cur.pos)
                }
                3 => {
                    let (reg, rm) = decode_modrm(cur, rex_r, rex_x, rex_b, has_rex, default_bits, default_bits, start)?;
                    let dst = reg_op(reg, default_bits, has_rex, start)?;
                    make(mnem, vec![dst, rm], default_bits, None, "x86-64", cur.pos)
                }
                4 => {
                    let imm = cur.i8()? as i128;
                    let dst = reg_op(0, 8, has_rex, start)?;
                    make(mnem, vec![dst, Operand::Imm { value: imm, bits: 8, signed: true }], 8, None, "x86-64", cur.pos)
                }
                5 => {
                    let imm = if default_bits == 16 {
                        (cur.u16()? as i16) as i128
                    } else {
                        cur.i32()? as i128
                    };
                    let dst = reg_op(0, default_bits, has_rex, start)?;
                    make(mnem, vec![dst, Operand::Imm { value: imm, bits: default_bits.min(32), signed: true }], default_bits, None, "x86-64", cur.pos)
                }
                _ => unreachable!(),
            }
        }
        // Group 1 imm: 0x80 (r/m8, imm8 — includes `xorb $-1, %al` = `80 f0 ff`), 0x81 (r/m, imm32), 0x83 (r/m, imm8 sign-ext)
        0x80 => {
            let (reg, rm) = decode_modrm(cur, 0, rex_x, rex_b, has_rex, 8, 8, start)?;
            let mnem = group1_mnemonic(reg, start)?;
            let imm = cur.i8()? as i128;
            make(
                mnem,
                vec![rm, Operand::Imm { value: imm, bits: 8, signed: true }],
                8,
                None,
                "x86-64",
                cur.pos,
            )
        }
        0x81 => {
            let (reg, rm) = decode_modrm(cur, 0, rex_x, rex_b, has_rex, default_bits, default_bits, start)?;
            let mnem = group1_mnemonic(reg, start)?;
            let (imm, ibits) = if default_bits == 16 {
                ((cur.u16()? as i16) as i128, 16)
            } else {
                (cur.i32()? as i128, 32)
            };
            make(
                mnem,
                vec![rm, Operand::Imm { value: imm, bits: ibits, signed: true }],
                default_bits,
                None,
                "x86-64",
                cur.pos,
            )
        }
        0x83 => {
            let (reg, rm) = decode_modrm(cur, 0, rex_x, rex_b, has_rex, default_bits, default_bits, start)?;
            let mnem = group1_mnemonic(reg, start)?;
            let imm = cur.i8()? as i128;
            make(
                mnem,
                vec![rm, Operand::Imm { value: imm, bits: 8, signed: true }],
                default_bits,
                None,
                "x86-64",
                cur.pos,
            )
        }
        // `test`: 84 (r/m8, r8), 85 (r/m, r), A8 (AL, imm8), A9 (AX imm16 / rAX imm32)
        0x84 => {
            let (reg, rm) = decode_modrm(cur, rex_r, rex_x, rex_b, has_rex, 8, 8, start)?;
            let src = reg_op(reg, 8, has_rex, start)?;
            make("test", vec![rm, src], 8, None, "x86-64", cur.pos)
        }
        0x85 => {
            let (reg, rm) = decode_modrm(cur, rex_r, rex_x, rex_b, has_rex, default_bits, default_bits, start)?;
            let src = reg_op(reg, default_bits, has_rex, start)?;
            make("test", vec![rm, src], default_bits, None, "x86-64", cur.pos)
        }
        0xA8 => {
            let imm = cur.u8()? as i128;
            let dst = reg_op(0, 8, has_rex, start)?;
            make("test", vec![dst, Operand::Imm { value: imm, bits: 8, signed: false }], 8, None, "x86-64", cur.pos)
        }
        0xA9 => {
            let (imm, ibits) = if default_bits == 16 {
                ((cur.u16()? as i16) as i128, 16)
            } else {
                (cur.i32()? as i128, 32)
            };
            let dst = reg_op(0, default_bits, has_rex, start)?;
            make("test", vec![dst, Operand::Imm { value: imm, bits: ibits, signed: true }], default_bits, None, "x86-64", cur.pos)
        }
        // `xchg r/m, r`: 86 (8-bit), 87 (16/32/64-bit) — implicit LOCK when operand is memory!
        0x86 | 0x87 if allow_lock_and_fences => {
            let bits = if op == 0x86 { 8 } else { default_bits };
            let (reg, rm) = decode_modrm(cur, rex_r, rex_x, rex_b, has_rex, bits, bits, start)?;
            let src = reg_op(reg, bits, has_rex, start)?;
            make("xchg", vec![rm, src], bits, None, "x86-64", cur.pos)
        }
        // `mov`: 88 (r/m8, r8), 89 (r/m, r), 8A (r8, r/m8), 8B (r, r/m)
        0x88 => {
            let (reg, rm) = decode_modrm(cur, rex_r, rex_x, rex_b, has_rex, 8, 8, start)?;
            let src = reg_op(reg, 8, has_rex, start)?;
            make("mov", vec![rm, src], 8, None, "x86-64", cur.pos)
        }
        0x89 => {
            let (reg, rm) = decode_modrm(cur, rex_r, rex_x, rex_b, has_rex, default_bits, default_bits, start)?;
            let src = reg_op(reg, default_bits, has_rex, start)?;
            make("mov", vec![rm, src], default_bits, None, "x86-64", cur.pos)
        }
        0x8A => {
            let (reg, rm) = decode_modrm(cur, rex_r, rex_x, rex_b, has_rex, 8, 8, start)?;
            let dst = reg_op(reg, 8, has_rex, start)?;
            make("mov", vec![dst, rm], 8, None, "x86-64", cur.pos)
        }
        0x8B => {
            let (reg, rm) = decode_modrm(cur, rex_r, rex_x, rex_b, has_rex, default_bits, default_bits, start)?;
            let dst = reg_op(reg, default_bits, has_rex, start)?;
            make("mov", vec![dst, rm], default_bits, None, "x86-64", cur.pos)
        }
        // `lea r, m`: 8D
        0x8D => {
            let (reg, rm) = decode_modrm(cur, rex_r, rex_x, rex_b, has_rex, default_bits, 0, start)?;
            if !matches!(rm, Operand::Mem { .. }) {
                return Err(ExecError::Decode {
                    offset: start,
                    message: "LEA requires memory operand".to_string(),
                    required_feature: None,
                });
            }
            let dst = reg_op(reg, default_bits, has_rex, start)?;
            make("lea", vec![dst, rm], default_bits, None, "x86-64", cur.pos)
        }
        // `pop r/m64`: 8F /0
        0x8F => {
            let (reg, rm) = decode_modrm(cur, 0, rex_x, rex_b, has_rex, 64, 64, start)?;
            if (reg & 0x7) != 0 {
                return Err(ExecError::Decode {
                    offset: start,
                    message: format!("unsupported 0x8F /{reg}"),
                    required_feature: None,
                });
            }
            make("pop", vec![rm], 64, None, "x86-64", cur.pos)
        }
        // `nop` (90 with rex_b == 0) or `xchg r, rAX` (90 with rex_b == 1, 91..97)
        0x90 => {
            if rex_b == 0 {
                make("nop", vec![], 0, None, "x86-64", cur.pos)
            } else {
                let dst = reg_op(8, default_bits, has_rex, start)?;
                let ax = reg_op(0, default_bits, has_rex, start)?;
                make("xchg", vec![dst, ax], default_bits, None, "x86-64", cur.pos)
            }
        }
        0x91..=0x97 => {
            let r = ((op - 0x90) as usize) | (rex_b << 3);
            let dst = reg_op(r, default_bits, has_rex, start)?;
            let ax = reg_op(0, default_bits, has_rex, start)?;
            make("xchg", vec![dst, ax], default_bits, None, "x86-64", cur.pos)
        }
        // `cdqe`/`cltq`: 48 98, `cdq`/`cqo`: 99, `fwait`: 9B
        0x98 => make(if rex_w != 0 { "cdqe" } else { "cwde" }, vec![], default_bits, None, "x86-64", cur.pos),
        0x99 => make(if rex_w != 0 { "cqo" } else { "cdq" }, vec![], default_bits, None, "x86-64", cur.pos),
        0x9B => make("fwait", vec![], 0, None, "x86-64", cur.pos),
        // `mov r8, imm8`: B0..B7
        0xB0..=0xB7 => {
            let r = ((op - 0xB0) as usize) | (rex_b << 3);
            let imm = cur.u8()? as i128;
            let dst = reg_op(r, 8, has_rex, start)?;
            make("mov", vec![dst, Operand::Imm { value: imm, bits: 8, signed: false }], 8, None, "x86-64", cur.pos)
        }
        // `mov r, imm`: B8..BF (64-bit movabs if REX.W, else 32/16)
        0xB8..=0xBF => {
            let r = ((op - 0xB8) as usize) | (rex_b << 3);
            let dst = reg_op(r, default_bits, has_rex, start)?;
            let imm = if default_bits == 64 {
                Operand::Imm { value: cur.u64()? as i128, bits: 64, signed: false }
            } else if default_bits == 16 {
                Operand::Imm { value: cur.u16()? as i128, bits: 16, signed: false }
            } else {
                Operand::Imm { value: (cur.i32()? as u32) as i128, bits: 32, signed: false }
            };
            make("mov", vec![dst, imm], default_bits, None, "x86-64", cur.pos)
        }
        // Group 2 shifts: C0 (r/m8, imm8), C1 (r/m, imm8), D0/D1 (by 1), D2/D3 (by CL)
        0xC0 | 0xC1 | 0xD0 | 0xD1 | 0xD2 | 0xD3 => {
            let bits = if matches!(op, 0xC0 | 0xD0 | 0xD2) {
                8
            } else {
                default_bits
            };
            let (reg, rm) = decode_modrm(cur, 0, rex_x, rex_b, has_rex, bits, bits, start)?;
            let mnem = match reg & 0x7 {
                4 => "shl",
                5 => "shr",
                7 => "sar",
                other => {
                    return Err(ExecError::Decode {
                        offset: start,
                        message: format!("unsupported Group 2 shift /{other}"),
                        required_feature: None,
                    });
                }
            };
            let shift_op = if op == 0xD2 || op == 0xD3 {
                reg_op(1, 8, false, start)?
            } else {
                let cnt = if op == 0xC0 || op == 0xC1 {
                    cur.u8()? as i128
                } else {
                    1
                };
                Operand::Imm {
                    value: cnt,
                    bits: 8,
                    signed: false,
                }
            };
            make(mnem, vec![rm, shift_op], bits, None, "x86-64", cur.pos)
        }
        // `ret`: C3
        0xC3 => make("ret", vec![], 0, None, "x86-64", cur.pos),
        // `leave`: C9 (mov rsp, rbp; pop rbp)
        0xC9 => make("leave", vec![], 64, None, "x86-64", cur.pos),
        // x87 FPU control word save/restore: `fldcw m16` (D9 /5), `fnstcw m16` (D9 /7)
        0xD9 => {
            let b2 = cur.peek()?;
            if (b2 >> 6) == 3 {
                return Err(ExecError::Decode {
                    offset: start,
                    message: format!("unsupported x87 register form 0xD9 0x{b2:02x}"),
                    required_feature: None,
                });
            }
            let (reg, rm) = decode_modrm(cur, 0, rex_x, rex_b, has_rex, 16, 16, start)?;
            match reg & 0x7 {
                5 => make("fldcw", vec![rm], 16, None, "x86-64", cur.pos),
                7 => make("fnstcw", vec![rm], 16, None, "x86-64", cur.pos),
                other => Err(ExecError::Decode {
                    offset: start,
                    message: format!("unsupported 0xD9 /{other}"),
                    required_feature: None,
                }),
            }
        }
        // `mov r/m8, imm8`: C6 /0, `mov r/m, imm32`: C7 /0
        0xC6 => {
            let (reg, rm) = decode_modrm(cur, 0, rex_x, rex_b, has_rex, 8, 8, start)?;
            if (reg & 0x7) != 0 {
                return Err(ExecError::Decode {
                    offset: start,
                    message: format!("unsupported C6 /{reg}"),
                    required_feature: None,
                });
            }
            let imm = cur.u8()? as i128;
            make("mov", vec![rm, Operand::Imm { value: imm, bits: 8, signed: false }], 8, None, "x86-64", cur.pos)
        }
        0xC7 => {
            let (reg, rm) = decode_modrm(cur, 0, rex_x, rex_b, has_rex, default_bits, default_bits, start)?;
            if (reg & 0x7) != 0 {
                return Err(ExecError::Decode {
                    offset: start,
                    message: format!("unsupported C7 /{reg}"),
                    required_feature: None,
                });
            }
            let (imm, ibits) = if default_bits == 16 {
                ((cur.u16()? as i16) as i128, 16)
            } else {
                (cur.i32()? as i128, 32)
            };
            make("mov", vec![rm, Operand::Imm { value: imm, bits: ibits, signed: true }], default_bits, None, "x86-64", cur.pos)
        }
        // `call rel32`: E8
        0xE8 => {
            let rel_off = cur.pos;
            let disp = cur.i32()?;
            let target = (cur.pos as isize) + (disp as isize);
            make(
                "call",
                vec![Operand::Rel {
                    target,
                    disp,
                    bits: 32,
                    rel_offset: rel_off,
                    rel_width: 4,
                }],
                0,
                None,
                "x86-64",
                cur.pos,
            )
        }
        // `jmp rel32`: E9, `jmp rel8`: EB
        0xE9 => {
            let rel_off = cur.pos;
            let disp = cur.i32()?;
            let target = (cur.pos as isize) + (disp as isize);
            make(
                "jmp",
                vec![Operand::Rel {
                    target,
                    disp,
                    bits: 32,
                    rel_offset: rel_off,
                    rel_width: 4,
                }],
                0,
                None,
                "x86-64",
                cur.pos,
            )
        }
        0xEB => {
            let rel_off = cur.pos;
            let disp = cur.i8()? as i32;
            let target = (cur.pos as isize) + (disp as isize);
            make(
                "jmp",
                vec![Operand::Rel {
                    target,
                    disp,
                    bits: 8,
                    rel_offset: rel_off,
                    rel_width: 1,
                }],
                0,
                None,
                "x86-64",
                cur.pos,
            )
        }
        // Group 3: F6 (8-bit), F7 (16/32/64-bit) — test(/0,/1), not(/2), neg(/3), mul(/4), imul(/5), div(/6), idiv(/7)
        0xF6 | 0xF7 => {
            let bits = if op == 0xF6 { 8 } else { default_bits };
            let (reg, rm) = decode_modrm(cur, 0, rex_x, rex_b, has_rex, bits, bits, start)?;
            match reg & 0x7 {
                0 | 1 => {
                    let (imm, ibits) = if bits == 8 {
                        (cur.u8()? as i128, 8)
                    } else if bits == 16 {
                        (cur.u16()? as i128, 16)
                    } else {
                        (cur.i32()? as i128, 32)
                    };
                    make("test", vec![rm, Operand::Imm { value: imm, bits: ibits, signed: false }], bits, None, "x86-64", cur.pos)
                }
                2 => make("not", vec![rm], bits, None, "x86-64", cur.pos),
                3 => make("neg", vec![rm], bits, None, "x86-64", cur.pos),
                4 => make("mul", vec![rm], bits, None, "x86-64", cur.pos),
                5 => make("imul", vec![rm], bits, None, "x86-64", cur.pos),
                6 => make("div", vec![rm], bits, None, "x86-64", cur.pos),
                7 => make("idiv", vec![rm], bits, None, "x86-64", cur.pos),
                other => Err(ExecError::Decode {
                    offset: start,
                    message: format!("unsupported Group 3 opcode 0x{op:02x} /{other}"),
                    required_feature: None,
                }),
            }
        }
        // Group 5: FE (8-bit inc/dec), FF (inc /0, dec /1 with default_bits; call /2, jmp /4, push /6 with 64-bit)
        0xFE => {
            let (reg, rm) = decode_modrm(cur, 0, rex_x, rex_b, has_rex, 8, 8, start)?;
            match reg & 0x7 {
                0 => make("inc", vec![rm], 8, None, "x86-64", cur.pos),
                1 => make("dec", vec![rm], 8, None, "x86-64", cur.pos),
                other => Err(ExecError::Decode {
                    offset: start,
                    message: format!("unsupported 0xFE /{other}"),
                    required_feature: None,
                }),
            }
        }
        0xFF => {
            let subop = (cur.peek()? >> 3) & 0x7;
            let rm_bits = if subop <= 1 { default_bits } else { 64 };
            let (reg, rm) = decode_modrm(cur, 0, rex_x, rex_b, has_rex, rm_bits, rm_bits, start)?;
            match reg & 0x7 {
                0 => make("inc", vec![rm], default_bits, None, "x86-64", cur.pos),
                1 => make("dec", vec![rm], default_bits, None, "x86-64", cur.pos),
                2 => make("call", vec![rm], 64, None, "x86-64", cur.pos),
                4 => make("jmp", vec![rm], 64, None, "x86-64", cur.pos),
                6 => make("push", vec![rm], 64, None, "x86-64", cur.pos),
                other => Err(ExecError::Decode {
                    offset: start,
                    message: format!("unsupported 0xFF /{other}"),
                    required_feature: None,
                }),
            }
        }
        other => Err(ExecError::Decode {
            offset: start,
            message: format!("unrecognized x86-64 opcode 0x{other:02x}"),
            required_feature: None,
        }),
    }
}

/// Decode a function's raw x86-64 bytes, attach ELF64 relocations, gate CPU features,
/// and validate that every relative branch lands on an exact instruction boundary.
pub fn decode_x86_64_function(
    bytes: &[u8],
    relocations: &[ElfRelocation],
    declared_features: &[String],
    allow_lock_and_fences: bool,
) -> Result<DecodedFunction, ExecError> {
    if bytes.is_empty() {
        return Err(ExecError::Decode {
            offset: 0,
            message: "empty function byte stream".to_string(),
            required_feature: None,
        });
    }

    let mut cur = Cursor {
        data: bytes,
        pos: 0,
    };
    let mut instructions = Vec::new();
    let mut required_features = BTreeSet::new();
    required_features.insert("x86-64".to_string());

    while cur.remaining() > 0 {
        let inst = decode_one(&mut cur, allow_lock_and_fences)?;
        required_features.insert(inst.required_feature.clone());
        instructions.push(inst);
    }

    // Attach relocations to their covering instructions; fail closed on stray/ambiguous relocs.
    let mut first_stray = None;
    for reloc in relocations {
        let rel_end = reloc.offset_in_function + reloc.patch_width;
        // Instruction ends increase strictly. Equality includes a zero-width patch
        // at a shared boundary in the earlier instruction.
        let index = instructions.partition_point(|inst| inst.next_offset() < rel_end);
        let Some(inst) = instructions
            .get_mut(index)
            .filter(|inst| inst.offset <= reloc.offset_in_function)
        else {
            // A later duplicate still takes precedence over the first stray.
            first_stray.get_or_insert(reloc);
            continue;
        };
        if let Some(existing) = &inst.relocation {
            // An x86-64 instruction encoding both a memory displacement and an immediate
            // (e.g. `movq $imm32, disp32(%rip)`) legitimately carries two strictly
            // non-overlapping, non-zero-width relocations (one for disp, one for imm).
            let has_mem_and_imm = inst
                .operands
                .iter()
                .any(|o| matches!(o, Operand::Mem { .. }))
                && inst.operands.iter().any(|o| matches!(o, Operand::Imm { .. }));
            let existing_end = existing.offset_in_function + existing.patch_width;
            let non_overlapping = existing.patch_width > 0
                && reloc.patch_width > 0
                && (existing_end <= reloc.offset_in_function
                    || rel_end <= existing.offset_in_function);
            if inst.secondary_relocation.is_none() && has_mem_and_imm && non_overlapping {
                if reloc.offset_in_function < existing.offset_in_function {
                    let prev = inst.relocation.replace(reloc.clone());
                    inst.secondary_relocation = prev;
                } else {
                    inst.secondary_relocation = Some(reloc.clone());
                }
            } else {
                return Err(ExecError::Decode {
                    offset: inst.offset,
                    message: format!(
                        "multiple relocations attached to single instruction at 0x{:x}",
                        inst.offset
                    ),
                    required_feature: None,
                });
            }
        } else {
            inst.relocation = Some(reloc.clone());
        }
    }
    if let Some(reloc) = first_stray {
        return Err(ExecError::Decode {
            offset: reloc.offset_in_function,
            message: format!(
                "stray/unattached relocation `{}` at +0x{:x}",
                reloc.r_type_name, reloc.offset_in_function
            ),
            required_feature: None,
        });
    }

    // Validate all non-relocated relative branch targets land on exact instruction boundaries.
    let valid_starts: BTreeSet<usize> = instructions.iter().map(|i| i.offset).collect();
    for inst in &instructions {
        if inst.relocation.is_some() {
            continue;
        }
        for op in &inst.operands {
            if let Operand::Rel { target, .. } = op {
                if inst.mnemonic == "call" {
                    continue;
                }
                if *target < 0 || !valid_starts.contains(&(*target as usize)) {
                    return Err(ExecError::Decode {
                        offset: inst.offset,
                        message: format!(
                            "branch `{}` target 0x{target:x} does not land on a valid instruction start",
                            inst.mnemonic
                        ),
                        required_feature: None,
                    });
                }
            }
        }
    }

    let declared_set: BTreeSet<&str> = declared_features.iter().map(String::as_str).collect();
    let unadvertised_features: Vec<String> = required_features
        .iter()
        .filter(|f| !declared_set.contains(f.as_str()))
        .cloned()
        .collect();

    Ok(DecodedFunction {
        instructions,
        required_features: required_features.into_iter().collect(),
        unadvertised_features,
        unattached_relocations: Vec::new(),
        total_bytes: bytes.len(),
    })
}
