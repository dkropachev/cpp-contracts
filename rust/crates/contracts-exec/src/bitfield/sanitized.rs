//! O0 Clang Linux x86-64 ASan/UBSan getter checks. The caller supplies
//! addressable storage. Verify both shadow tests and the runtime call
//! destinations. No claims about invalid accesses or runtime internals.
use super::*;
use crate::rust_m2::{parse_linked_elf_tables, LinkedElfTables};
use crate::target_x86_64::ElfFunctionSymbol;
use regex::Regex;

const TYPE: &str = "__ubsan_handle_type_mismatch_v1";
const LOAD: &str = "__asan_report_load_n";

// Prove the addressability branch separately from the data projection.
// A partially addressable granule permits offsets below its signed count.
// Check both possible LLVM and x86-64 comparisons for every shadow value.
fn shadow() -> Result<()> {
    for low in 0..8u8 {
        for shadow in 0..=255u8 {
            let allowed = shadow == 0 || (shadow < 128 && low < shadow);
            let ir = shadow == 0 || (low as i8) < (shadow as i8);
            let diff = low.wrapping_sub(shadow);
            let overflow = ((low ^ shadow) & (low ^ diff)) >> 7;
            let machine = shadow == 0 || diff >> 7 != overflow;
            if allowed != ir || allowed != machine {
                return Err(invalid());
            }
        }
    }
    Ok(())
}

fn function(ir: &str, name: &str) -> Result<String> {
    let marker = format!("@{name}(");
    let mut definitions = ir.split("\n}").filter_map(|chunk| {
        let (_, f) = chunk.rsplit_once("\ndefine ")?;
        f.lines().next()?.contains(&marker).then_some(f)
    });
    let body = definitions.next().ok_or_else(invalid)?;
    if definitions.next().is_some() {
        return Err(invalid());
    }
    // Numeric metadata, attributes and static UBSan location numbers
    // depend on the other functions emitted in the same translation unit.
    let ids = Regex::new(r"([!#@])[0-9]+").unwrap();
    let normalized = body
        .lines()
        .map(|line| line.split(';').next().unwrap().trim())
        .filter(|s| !s.is_empty())
        .collect::<Vec<_>>()
        .join("\n");
    Ok(ids.replace_all(&normalized, "${1}N").into_owned())
}
const GUARD: &str = include_str!("guard.txt");
fn ir_ops(ir: &str, wrapper: &str, getter: &str) -> Result<Vec<Op>> {
    let call = function(ir, wrapper)?;
    if call!=format!("hidden zeroext i8 @{wrapper}(ptr noundef nonnull align 1 dereferenceable(2) %x) #N !func_sanitize !N {{
entry:
%x.addr = alloca ptr, align 8, !annotation !N
store ptr %x, ptr %x.addr, align 8
%0 = load ptr, ptr %x.addr, align 8, !nonnull !N
%call = call noundef zeroext i8 @{getter}(ptr noundef nonnull align 1 dereferenceable(2) %0)
ret i8 %call"){return Err(invalid())}
    let body = function(ir, getter)?;
    let header=format!("linkonce_odr hidden noundef zeroext i8 @{getter}(ptr noundef nonnull align 1 dereferenceable(2) %this) #N comdat align 2 {{\n");
    let mut rest = body
        .strip_prefix(&header)
        .and_then(|s| s.strip_prefix(GUARD))
        .ok_or_else(invalid)?;
    let mut var = "%bf.load";
    let mut ops = vec![];
    if let Some(s) = rest.strip_prefix("%bf.lshr = lshr i16 %bf.load, ") {
        let (amount, tail) = s.split_once('\n').ok_or_else(invalid)?;
        let n = amount.parse::<u32>().map_err(|_| invalid())?;
        if n >= 16 {
            return Err(invalid());
        }
        ops.push(Op::Shift(n));
        var = "%bf.lshr";
        rest = tail;
    }
    if let Some(s) = rest.strip_prefix(&format!("%bf.clear = and i16 {var}, ")) {
        let (amount, tail) = s.split_once('\n').ok_or_else(invalid)?;
        ops.push(Op::Mask(amount.parse().map_err(|_| invalid())?));
        var = "%bf.clear";
        rest = tail;
    }
    if rest != format!("%bf.cast = trunc i16 {var} to i8\nret i8 %bf.cast") {
        return Err(invalid());
    }
    ops.push(Op::LowByte);
    Ok(ops)
}

const WRAPPER: &str = "554889e54883ec1048897df8488b7df8e8000000004883c4105dc3";
const BOOL_WRAPPER: &str = "554889e54883ec1048897df8488b7df8e80000000024014883c4105dc3";
const UBSAN_PROLOGUE_8: &str =
    "554889e5535048897df0488b5df04883fb00750e488d3d0000000031f6e800000000";
const UBSAN_PROLOGUE_24: &str =
    "554889e5534883ec1848897de8488b5de84883fb00750e488d3d0000000031f6e800000000";
const ASAN_LOAD2_X86: &str = concat!(
    // Form p+1. Check shadow[(p >> 3) + 0x7fff8000] and the signed
    // partial-granule condition. The zero/less edges both target +0x30.
    "4889df4883c7014889d848c1e8038a800080ff7f3c0074184889d94883e10738c17c0d4889dfbe02000000e800000000",
    // Repeat for p+1. Both successful edges reach the word load at +0x56.
    "4889f848c1e8038a800080ff7f3c0074154889f94883e10738c17c0abe02000000e800000000668b03"
);
const PREFIX: &str = concat!(
    // Save receiver, test for null, form the UBSan location and call.
    "554889e5535048897df0488b5df04883fb00750e488d3d0000000031f6e800000000",
    // Form p+1. Check shadow[(p >> 3) + 0x7fff8000] and the signed
    // partial-granule condition. The zero/less edges both target 0x52.
    "4889df4883c7014889d848c1e8038a800080ff7f3c0074184889d94883e10738c17c0d4889dfbe02000000e800000000",
    // Repeat for p+1. Both successful edges reach the word load at 0x78.
    "4889f848c1e8038a800080ff7f3c0074154889f94883e10738c17c0abe02000000e800000000668b03"
);
fn machine_ops(code: &[u8]) -> Result<Vec<Op>> {
    let prefix = hex::decode(PREFIX).unwrap();
    let mut rest = code.strip_prefix(prefix.as_slice()).ok_or_else(invalid)?;
    let mut ops = vec![];
    match rest {
        [0x66, 0xd1, 0xe8, tail @ ..] => {
            ops.push(Op::Shift(1));
            rest = tail;
        }
        [0x66, 0xc1, 0xe8, n, tail @ ..] if *n < 16 => {
            ops.push(Op::Shift((*n).into()));
            rest = tail;
        }
        _ => {}
    }
    if let [0x66, 0x83, 0xe0, n, tail @ ..] = rest {
        ops.push(Op::Mask((*n as i8 as i16) as u16));
        rest = tail;
    }
    if rest != [0x48, 0x83, 0xc4, 8, 0x5b, 0x5d, 0xc3] {
        return Err(invalid());
    }
    ops.push(Op::LowByte);
    Ok(ops)
}

fn bind(
    image: &[u8],
    tables: &LinkedElfTables,
    name: &str,
    f: &ElfFunctionSymbol,
    calls: &[(usize, &str)],
) -> Result<Body> {
    let (address, len) = *tables.text_symbols.get(name).ok_or_else(invalid)?;
    if f.raw_bytes.len() as u64 != len || f.relocations.len() != calls.len() {
        return Err(invalid());
    }
    let mut bytes = f.raw_bytes.clone();
    for &(i, symbol) in calls {
        let r = f
            .relocations
            .iter()
            .find(|r| r.offset_in_function == i)
            .ok_or_else(invalid)?;
        if r.symbol_name != symbol || r.patch_width != 4 || bytes.get(i..i + 4) != Some(&[0; 4]) {
            return Err(invalid());
        }
        let end = address.checked_add(i as u64 + 4).ok_or_else(invalid)?;
        let rel = if symbol == ".data" {
            // Location metadata is consumed only by the unreachable null
            // handler. Check its relocation kind and mapped destination.
            if r.r_type != 2 || r.is_undefined || r.symbol_type != "SECTION" {
                return Err(invalid());
            }
            let off = address
                .checked_sub(tables.text_addr)
                .and_then(|a| usize::try_from(a).ok())
                .and_then(|a| tables.text_offset.checked_add(a))
                .and_then(|a| a.checked_add(i))
                .ok_or_else(invalid)?;
            let n = i32::from_le_bytes(
                image
                    .get(off..)
                    .and_then(|b| b.get(..4))
                    .ok_or_else(invalid)?
                    .try_into()
                    .unwrap(),
            );
            let target = end.checked_add_signed(n.into()).ok_or_else(invalid)?;
            let elf = crate::rust_m2::inspect_elf64_envelope(image)?;
            if !elf.segments.iter().any(|seg| {
                seg.p_type == 1
                    && seg.flags == 6
                    && target
                        .checked_sub(seg.virtual_address)
                        .is_some_and(|d| d < seg.file_size)
            }) {
                return Err(invalid());
            }
            n
        } else {
            if r.r_type != 4 || r.addend != -4 || r.is_undefined != matches!(symbol, TYPE | LOAD) {
                return Err(invalid());
            }
            let (target, size) = *tables.text_symbols.get(symbol).ok_or_else(invalid)?;
            if size == 0 {
                return Err(invalid());
            }
            i32::try_from(target as i128 - end as i128).map_err(|_| invalid())?
        };
        bytes[i..i + 4].copy_from_slice(&rel.to_le_bytes());
    }
    Ok(Body::leaf(name, &bytes))
}

pub(super) fn verify(
    work: &Path,
    dump: &str,
    record: &str,
    specs: &[GetterSpec<'_>],
) -> Result<Value> {
    shadow()?;
    let module = read_regular_to_string(&work.join("getters.ll"))?;
    if !module
        .lines()
        .any(|line| line == "target triple = \"x86_64-unknown-linux-gnu\"")
        || !module
            .lines()
            .any(|line| line.starts_with("target datalayout = \"e-"))
    {
        return Err(invalid());
    }
    let object = parse_elf64_object(&work.join("getters.o"))?;
    let image = read_regular_bytes(&work.join("getters.pie"))?;
    let tables = parse_linked_elf_tables(&image)?;
    let mut bodies = Vec::new();
    let mut projections = Vec::new();
    for spec in specs {
        let bits = layout(dump, record, spec.field)?;
        let path = record
            .split("::")
            .chain([spec.method])
            .map(|part| format!("{}{part}", part.len()))
            .collect::<String>();
        let name = format!("_ZN{path}Ev");
        let wrapper = object.get_function(spec.symbol)?;
        let getter = object.get_function(&name)?;
        if hex::encode(&wrapper.raw_bytes) != WRAPPER {
            return Err(invalid());
        }
        compare(
            bits,
            &ir_ops(&module, spec.symbol, &name)?,
            &machine_ops(&getter.raw_bytes)?,
        )?;
        bodies.push(bind(&image, &tables, spec.symbol, wrapper, &[(17, &name)])?);
        bodies.push(bind(
            &image,
            &tables,
            &name,
            getter,
            &[(23, ".data"), (30, TYPE), (78, LOAD), (116, LOAD)],
        )?);
        projections.push(json!({"symbol":spec.symbol,"method":format!("{record}::{}",spec.method),"callee":name,"field":spec.field,
            "offset":bits.0,"width":bits.1,"inputs":65536}));
    }
    let linked = check_pie(&image, &sha256_bytes(&image), &bodies)?;
    Ok(
        json!({"record":record,"projections":projections,"linked_image":linked,"object_sha256":object.object_sha256,
        "llvm_ir_sha256":sha256_bytes(module.as_bytes()),"layout_sha256":sha256_bytes(dump.as_bytes()),
        "sanitizers":{"shadow_reads":2,"checked_offsets":8,"shadow_values":256,"callbacks":[TYPE,LOAD]},
        "assumptions":["A live nonnull two-byte record is readable, initialized and stable.",
            "Linux x86-64 System V calls, ordinary loading, initialized sanitizer runtime and accurate shadow memory apply.",
            "Only addressable inputs are covered. Diagnostic handlers, their metadata and recovery behavior remain outside this result."]}),
    )
}

fn mangle_nullary_method(record: &str, method: &str) -> String {
    let path = record
        .split("::")
        .chain([method])
        .map(|part| format!("{}{part}", part.len()))
        .collect::<String>();
    format!("_ZN{path}Ev")
}

fn asan_load2_ir(base: usize, load_var: &str) -> String {
    let b = base;
    format!(
        "%{b} = ptrtoint ptr %this1 to i64\n\
         %{b1} = add i64 %{b}, 1\n\
         %{b2} = inttoptr i64 %{b1} to ptr\n\
         %{b3} = ptrtoint ptr %this1 to i64\n\
         %{b4} = lshr i64 %{b3}, 3\n\
         %{b5} = add i64 %{b4}, 2147450880\n\
         %{b6} = inttoptr i64 %{b5} to ptr\n\
         %{b7} = load i8, ptr %{b6}, align 1\n\
         %{b8} = icmp ne i8 %{b7}, 0\n\
         br i1 %{b8}, label %{b9}, label %{b14}, !prof !N\n\
         {b9}:\n\
         %{b10} = and i64 %{b3}, 7\n\
         %{b11} = trunc i64 %{b10} to i8\n\
         %{b12} = icmp sge i8 %{b11}, %{b7}\n\
         br i1 %{b12}, label %{b13}, label %{b14}\n\
         {b13}:\n\
         call void @__asan_report_load_n(i64 %{b3}, i64 2) #N\n\
         unreachable\n\
         {b14}:\n\
         %{b15} = ptrtoint ptr %{b2} to i64\n\
         %{b16} = lshr i64 %{b15}, 3\n\
         %{b17} = add i64 %{b16}, 2147450880\n\
         %{b18} = inttoptr i64 %{b17} to ptr\n\
         %{b19} = load i8, ptr %{b18}, align 1\n\
         %{b20} = icmp ne i8 %{b19}, 0\n\
         br i1 %{b20}, label %{b21}, label %{b26}, !prof !N\n\
         {b21}:\n\
         %{b22} = and i64 %{b15}, 7\n\
         %{b23} = trunc i64 %{b22} to i8\n\
         %{b24} = icmp sge i8 %{b23}, %{b19}\n\
         br i1 %{b24}, label %{b25}, label %{b26}\n\
         {b25}:\n\
         call void @__asan_report_load_n(i64 %{b15}, i64 2) #N\n\
         unreachable\n\
         {b26}:\n\
         {load_var} = load i16, ptr %this1, align 1\n",
        b1 = b + 1,
        b2 = b + 2,
        b3 = b + 3,
        b4 = b + 4,
        b5 = b + 5,
        b6 = b + 6,
        b7 = b + 7,
        b8 = b + 8,
        b9 = b + 9,
        b10 = b + 10,
        b11 = b + 11,
        b12 = b + 12,
        b13 = b + 13,
        b14 = b + 14,
        b15 = b + 15,
        b16 = b + 16,
        b17 = b + 17,
        b18 = b + 18,
        b19 = b + 19,
        b20 = b + 20,
        b21 = b + 21,
        b22 = b + 22,
        b23 = b + 23,
        b24 = b + 24,
        b25 = b + 25,
        b26 = b + 26,
    )
}

#[derive(Debug, Clone, Copy, serde::Serialize)]
struct SanitizedRangeDecision {
    shift1: u32,
    mask1: u16,
    hi1: i32,
    shift2: u32,
    mask2: u16,
    lo2: i32,
    shift3: u32,
    mask3: u16,
    hi2: i32,
}

impl SanitizedRangeDecision {
    fn eval(self, word: u16) -> bool {
        let f1 = i32::from((((word >> self.shift1) & self.mask1) & 0xff) as u8);
        if f1 <= self.hi1 {
            return true;
        }
        let f2 = i32::from((((word >> self.shift2) & self.mask2) & 0xff) as u8);
        if f2 < self.lo2 {
            return false;
        }
        let f3 = i32::from((((word >> self.shift3) & self.mask3) & 0xff) as u8);
        f3 <= self.hi2
    }
}

fn parse_ir_extract_u8_to_i32<'a>(
    mut rest: &'a str,
    load_var: &str,
    lshr_var: &str,
    clear_var: &str,
    cast_var: &str,
    conv_var: &str,
) -> Result<(&'a str, u32, u16)> {
    let s = rest
        .strip_prefix(&format!("{lshr_var} = lshr i16 {load_var}, "))
        .ok_or_else(invalid)?;
    let (sh_s, tail) = s.split_once('\n').ok_or_else(invalid)?;
    let shift = sh_s.parse::<u32>().map_err(|_| invalid())?;
    if shift >= 16 {
        return Err(invalid());
    }
    rest = tail;
    let s = rest
        .strip_prefix(&format!("{clear_var} = and i16 {lshr_var}, "))
        .ok_or_else(invalid)?;
    let (m_s, tail) = s.split_once('\n').ok_or_else(invalid)?;
    let mask = m_s.parse::<u16>().map_err(|_| invalid())?;
    rest = tail
        .strip_prefix(&format!("{cast_var} = trunc i16 {clear_var} to i8\n"))
        .and_then(|t| t.strip_prefix(&format!("{conv_var} = zext i8 {cast_var} to i32\n")))
        .ok_or_else(invalid)?;
    Ok((rest, shift, mask))
}

fn parse_sanitized_predicate_ir(
    ir: &str,
    wrapper: &str,
    callee: &str,
) -> Result<SanitizedRangeDecision> {
    let wrap = function(ir, wrapper)?;
    if wrap
        != format!(
            "hidden zeroext i1 @{wrapper}(ptr noundef nonnull align 1 dereferenceable(2) %x) #N !func_sanitize !N {{\n\
             entry:\n\
             %x.addr = alloca ptr, align 8, !annotation !N\n\
             store ptr %x, ptr %x.addr, align 8\n\
             %0 = load ptr, ptr %x.addr, align 8, !nonnull !N\n\
             %call = call noundef zeroext i1 @{callee}(ptr noundef nonnull align 1 dereferenceable(2) %0)\n\
             ret i1 %call"
        )
    {
        return Err(invalid());
    }
    let body = function(ir, callee)?;
    let header = format!(
        "linkonce_odr hidden noundef zeroext i1 @{callee}(ptr noundef nonnull align 1 dereferenceable(2) %this) #N comdat align 2 {{\n"
    );
    let rest = body
        .strip_prefix(&header)
        .and_then(|s| s.strip_prefix(GUARD))
        .ok_or_else(invalid)?;
    let (rest, shift1, mask1) = parse_ir_extract_u8_to_i32(
        rest,
        "%bf.load",
        "%bf.lshr",
        "%bf.clear",
        "%bf.cast",
        "%conv",
    )?;
    let (hi1_s, rest) = rest
        .strip_prefix("%cmp = icmp sle i32 %conv, ")
        .and_then(|s| s.split_once('\n'))
        .ok_or_else(invalid)?;
    let hi1 = hi1_s.parse::<i32>().map_err(|_| invalid())?;
    let rest = rest
        .strip_prefix("br i1 %cmp, label %lor.end, label %lor.rhs\nlor.rhs:\n")
        .and_then(|s| s.strip_prefix(&asan_load2_ir(29, "%bf.load2")))
        .ok_or_else(invalid)?;
    let (rest, shift2, mask2) = parse_ir_extract_u8_to_i32(
        rest,
        "%bf.load2",
        "%bf.lshr3",
        "%bf.clear4",
        "%bf.cast5",
        "%conv6",
    )?;
    let (lo2_s, rest) = rest
        .strip_prefix("%cmp7 = icmp sge i32 %conv6, ")
        .and_then(|s| s.split_once('\n'))
        .ok_or_else(invalid)?;
    let lo2 = lo2_s.parse::<i32>().map_err(|_| invalid())?;
    let rest = rest
        .strip_prefix("br i1 %cmp7, label %land.rhs, label %land.end\nland.rhs:\n")
        .and_then(|s| s.strip_prefix(&asan_load2_ir(56, "%bf.load8")))
        .ok_or_else(invalid)?;
    let (rest, shift3, mask3) = parse_ir_extract_u8_to_i32(
        rest,
        "%bf.load8",
        "%bf.lshr9",
        "%bf.clear10",
        "%bf.cast11",
        "%conv12",
    )?;
    let (hi2_s, rest) = rest
        .strip_prefix("%cmp13 = icmp sle i32 %conv12, ")
        .and_then(|s| s.split_once('\n'))
        .ok_or_else(invalid)?;
    let hi2 = hi2_s.parse::<i32>().map_err(|_| invalid())?;
    if rest
        != "br label %land.end\n\
            land.end:\n\
            %83 = phi i1 [ false, %55 ], [ %cmp13, %82 ]\n\
            br label %lor.end\n\
            lor.end:\n\
            %84 = phi i1 [ true, %28 ], [ %83, %land.end ]\n\
            ret i1 %84"
    {
        return Err(invalid());
    }
    if shift1 != shift2 || shift2 != shift3 || mask1 != mask2 || mask2 != mask3 {
        return Err(invalid());
    }
    Ok(SanitizedRangeDecision {
        shift1,
        mask1,
        hi1,
        shift2,
        mask2,
        lo2,
        shift3,
        mask3,
        hi2,
    })
}

fn parse_sanitized_predicate_x86(code: &[u8]) -> Result<SanitizedRangeDecision> {
    let pro = hex::decode(UBSAN_PROLOGUE_8).unwrap();
    let asan = hex::decode(ASAN_LOAD2_X86).unwrap();
    let rest = code
        .strip_prefix(pro.as_slice())
        .and_then(|s| s.strip_prefix(asan.as_slice()))
        .ok_or_else(invalid)?;
    let [0x66, 0xc1, 0xe8, sh1, 0x66, 0x83, 0xe0, m1, 0x0f, 0xb6, 0xc8, 0xb0, 0x01, 0x83, 0xf9, hi1, 0x0f, 0x8e, r0, r1, r2, r3, tail @ ..] =
        rest
    else {
        return Err(invalid());
    };
    let rel32 = i32::from_le_bytes([*r0, *r1, *r2, *r3]);
    // jle ends at 0x91; epilogue `and $1, %al` is at 0x166 (rel = 0xd5).
    if *sh1 >= 16 || *m1 >= 128 || *hi1 >= 128 || rel32 != 0xd5 {
        return Err(invalid());
    }
    let rest = tail.strip_prefix(asan.as_slice()).ok_or_else(invalid)?;
    let [0x66, 0xc1, 0xe8, sh2, 0x66, 0x83, 0xe0, m2, 0x0f, 0xb6, 0xc8, 0x31, 0xc0, 0x83, 0xf9, lo2, 0x7c, rel8, tail @ ..] =
        rest
    else {
        return Err(invalid());
    };
    // jl ends at 0xfc; epilogue `and $1, %al` is at 0x166 (rel = 0x6a).
    if *sh2 >= 16 || *m2 >= 128 || *lo2 >= 128 || *rel8 != 0x6a {
        return Err(invalid());
    }
    let rest = tail.strip_prefix(asan.as_slice()).ok_or_else(invalid)?;
    let [0x66, 0xc1, 0xe8, sh3, 0x66, 0x83, 0xe0, m3, 0x0f, 0xb6, 0xc0, 0x83, 0xf8, hi2, 0x0f, 0x9e, 0xc0, 0x24, 0x01, 0x48, 0x83, 0xc4, 0x08, 0x5b, 0x5d, 0xc3] =
        rest
    else {
        return Err(invalid());
    };
    if *sh3 >= 16
        || *m3 >= 128
        || *hi2 >= 128
        || *sh1 != *sh2
        || *sh2 != *sh3
        || *m1 != *m2
        || *m2 != *m3
    {
        return Err(invalid());
    }
    Ok(SanitizedRangeDecision {
        shift1: u32::from(*sh1),
        mask1: u16::from(*m1),
        hi1: i32::from(*hi1),
        shift2: u32::from(*sh2),
        mask2: u16::from(*m2),
        lo2: i32::from(*lo2),
        shift3: u32::from(*sh3),
        mask3: u16::from(*m3),
        hi2: i32::from(*hi2),
    })
}

#[derive(Debug, Clone, Copy)]
struct SanitizedLengthModel {
    flag_shift: u32,
    flag_mask: u16,
    flag_cost: u64,
    tag_shift1: u32,
    tag1: u16,
    add1: u64,
    tag_shift2: u32,
    tag2: u16,
    add2: u64,
}

impl SanitizedLengthModel {
    fn eval(self, word: u16) -> u64 {
        let flag = ((word >> self.flag_shift) & self.flag_mask) & 0xff;
        let mut total = if flag != 0 { self.flag_cost } else { 0 };
        let t1 = (word >> self.tag_shift1) & 0xff;
        if t1 == self.tag1 {
            total += self.add1;
        } else {
            let t2 = (word >> self.tag_shift2) & 0xff;
            if t2 == self.tag2 {
                total += self.add2;
            }
        }
        total
    }
}

fn parse_sanitized_length_ir(
    ir: &str,
    wrapper: &str,
    callee: &str,
) -> Result<SanitizedLengthModel> {
    let wrap = function(ir, wrapper)?;
    if wrap
        != format!(
            "hidden i64 @{wrapper}(ptr noundef nonnull align 1 dereferenceable(2) %x) #N !func_sanitize !N {{\n\
             entry:\n\
             %x.addr = alloca ptr, align 8, !annotation !N\n\
             store ptr %x, ptr %x.addr, align 8\n\
             %0 = load ptr, ptr %x.addr, align 8, !nonnull !N\n\
             %call = call noundef i64 @{callee}(ptr noundef nonnull align 1 dereferenceable(2) %0)\n\
             ret i64 %call"
        )
    {
        return Err(invalid());
    }
    let body = function(ir, callee)?;
    let prefix = format!(
        "linkonce_odr hidden noundef i64 @{callee}(ptr noundef nonnull align 1 dereferenceable(2) %this) #N comdat align 2 {{\n\
         entry:\n\
         %this.addr = alloca ptr, align 8, !annotation !N\n\
         %next_read_length = alloca i64, align 8, !annotation !N\n\
         store ptr %this, ptr %this.addr, align 8\n\
         %this1 = load ptr, ptr %this.addr, align 8\n\
         %0 = icmp ne ptr %this1, null, !nosanitize !N\n\
         br i1 %0, label %cont, label %handler.type_mismatch, !prof !N, !nosanitize !N\n\
         handler.type_mismatch:\n\
         %1 = ptrtoint ptr %this1 to i64, !nosanitize !N\n\
         call void @__ubsan_handle_type_mismatch_v1(ptr @N, i64 %1) #N, !nosanitize !N\n\
         br label %cont, !nosanitize !N\n\
         cont:\n\
         call void @llvm.lifetime.start.p0(ptr %next_read_length) #N\n"
    );
    let rest = body
        .strip_prefix(&prefix)
        .and_then(|s| s.strip_prefix(&asan_load2_ir(2, "%bf.load")))
        .ok_or_else(invalid)?;
    let (flag_sh_s, rest) = rest
        .strip_prefix("%bf.lshr = lshr i16 %bf.load, ")
        .and_then(|s| s.split_once('\n'))
        .ok_or_else(invalid)?;
    let flag_shift = flag_sh_s.parse::<u32>().map_err(|_| invalid())?;
    if flag_shift >= 16 {
        return Err(invalid());
    }
    let (flag_m_s, rest) = rest
        .strip_prefix("%bf.clear = and i16 %bf.lshr, ")
        .and_then(|s| s.split_once('\n'))
        .ok_or_else(invalid)?;
    let flag_mask = flag_m_s.parse::<u16>().map_err(|_| invalid())?;
    let (flag_cost_s, rest) = rest
        .strip_prefix(
            "%bf.cast = trunc i16 %bf.clear to i8\n\
             %tobool = icmp ne i8 %bf.cast, 0\n\
             %29 = zext i1 %tobool to i64\n\
             %cond = select i1 %tobool, i64 ",
        )
        .and_then(|s| s.split_once(", i64 0\n"))
        .ok_or_else(invalid)?;
    let flag_cost = flag_cost_s.parse::<u64>().map_err(|_| invalid())?;
    let (tag_sh1_s, rest) = rest
        .strip_prefix(
            "store i64 %cond, ptr %next_read_length, align 8\n\
             %bf.load2 = load i16, ptr %this1, align 1\n\
             %bf.lshr3 = lshr i16 %bf.load2, ",
        )
        .and_then(|s| s.split_once('\n'))
        .ok_or_else(invalid)?;
    let tag_shift1 = tag_sh1_s.parse::<u32>().map_err(|_| invalid())?;
    if tag_shift1 >= 16 {
        return Err(invalid());
    }
    let (tag1_s, rest) = rest
        .strip_prefix(
            "%bf.cast4 = trunc i16 %bf.lshr3 to i8\n\
             %conv = zext i8 %bf.cast4 to i32\n\
             %cmp = icmp eq i32 %conv, ",
        )
        .and_then(|s| s.split_once('\n'))
        .ok_or_else(invalid)?;
    let tag1 = tag1_s.parse::<u16>().map_err(|_| invalid())?;
    let (add1_s, rest) = rest
        .strip_prefix(
            "br i1 %cmp, label %if.then, label %if.else\n\
             if.then:\n\
             %30 = load i64, ptr %next_read_length, align 8\n\
             %add = add i64 %30, ",
        )
        .and_then(|s| s.split_once('\n'))
        .ok_or_else(invalid)?;
    let add1 = add1_s.parse::<u64>().map_err(|_| invalid())?;
    let rest = rest
        .strip_prefix(
            "store i64 %add, ptr %next_read_length, align 8\n\
             br label %if.end12\n\
             if.else:\n",
        )
        .and_then(|s| s.strip_prefix(&asan_load2_ir(31, "%bf.load5")))
        .ok_or_else(invalid)?;
    let (tag_sh2_s, rest) = rest
        .strip_prefix("%bf.lshr6 = lshr i16 %bf.load5, ")
        .and_then(|s| s.split_once('\n'))
        .ok_or_else(invalid)?;
    let tag_shift2 = tag_sh2_s.parse::<u32>().map_err(|_| invalid())?;
    if tag_shift2 >= 16 {
        return Err(invalid());
    }
    let (tag2_s, rest) = rest
        .strip_prefix(
            "%bf.cast7 = trunc i16 %bf.lshr6 to i8\n\
             %conv8 = zext i8 %bf.cast7 to i32\n\
             %cmp9 = icmp eq i32 %conv8, ",
        )
        .and_then(|s| s.split_once('\n'))
        .ok_or_else(invalid)?;
    let tag2 = tag2_s.parse::<u16>().map_err(|_| invalid())?;
    let (add2_s, rest) = rest
        .strip_prefix(
            "br i1 %cmp9, label %if.then10, label %if.end\n\
             if.then10:\n\
             %58 = load i64, ptr %next_read_length, align 8\n\
             %add11 = add i64 %58, ",
        )
        .and_then(|s| s.split_once('\n'))
        .ok_or_else(invalid)?;
    let add2 = add2_s.parse::<u64>().map_err(|_| invalid())?;
    if rest
        != "store i64 %add11, ptr %next_read_length, align 8\n\
            br label %if.end\n\
            if.end:\n\
            br label %if.end12\n\
            if.end12:\n\
            %59 = load i64, ptr %next_read_length, align 8\n\
            call void @llvm.lifetime.end.p0(ptr %next_read_length) #N\n\
            ret i64 %59"
    {
        return Err(invalid());
    }
    Ok(SanitizedLengthModel {
        flag_shift,
        flag_mask,
        flag_cost,
        tag_shift1,
        tag1,
        add1,
        tag_shift2,
        tag2,
        add2,
    })
}

fn parse_sanitized_length_x86(code: &[u8]) -> Result<SanitizedLengthModel> {
    let pro = hex::decode(UBSAN_PROLOGUE_24).unwrap();
    let asan = hex::decode(ASAN_LOAD2_X86).unwrap();
    let rest = code
        .strip_prefix(pro.as_slice())
        .and_then(|s| s.strip_prefix(asan.as_slice()))
        .ok_or_else(invalid)?;
    let [0x66, 0xc1, 0xe8, flag_sh, 0x66, 0x83, 0xe0, flag_m, 0x31, 0xc9, 0xba, fc0, fc1, fc2, fc3, 0x3c, 0x00, 0x48, 0x0f, 0x45, 0xca, 0x48, 0x89, 0x4d, 0xf0, 0x66, 0x8b, 0x03, 0x66, 0xc1, 0xe8, tag_sh1, 0x0f, 0xb6, 0xc0, 0x83, 0xf8, tag1, 0x75, 0x0e, 0x48, 0x8b, 0x45, 0xf0, 0x48, 0x83, 0xc0, add1, 0x48, 0x89, 0x45, 0xf0, 0xeb, 0x73, tail @ ..] =
        rest
    else {
        return Err(invalid());
    };
    if *flag_sh >= 16 || *flag_m >= 128 || *tag_sh1 >= 16 || *tag1 >= 128 || *add1 >= 128 {
        return Err(invalid());
    }
    let rest = tail.strip_prefix(asan.as_slice()).ok_or_else(invalid)?;
    let [0x66, 0xc1, 0xe8, tag_sh2, 0x0f, 0xb6, 0xc0, 0x83, 0xf8, tag2, 0x75, 0x0c, 0x48, 0x8b, 0x45, 0xf0, 0x48, 0x83, 0xc0, add2, 0x48, 0x89, 0x45, 0xf0, 0xeb, 0x00, 0x48, 0x8b, 0x45, 0xf0, 0x48, 0x83, 0xc4, 0x18, 0x5b, 0x5d, 0xc3] =
        rest
    else {
        return Err(invalid());
    };
    if *tag_sh2 >= 16 || *tag2 >= 128 || *add2 >= 128 {
        return Err(invalid());
    }
    let flag_cost = u64::from(u32::from_le_bytes([*fc0, *fc1, *fc2, *fc3]));
    Ok(SanitizedLengthModel {
        flag_shift: u32::from(*flag_sh),
        flag_mask: u16::from(*flag_m),
        flag_cost,
        tag_shift1: u32::from(*tag_sh1),
        tag1: u16::from(*tag1),
        add1: u64::from(*add1),
        tag_shift2: u32::from(*tag_sh2),
        tag2: u16::from(*tag2),
        add2: u64::from(*add2),
    })
}

pub(super) fn verify_methods(
    work: &Path,
    dump: &str,
    spec: &super::RecordMethods<'_>,
) -> Result<Value> {
    shadow()?;
    let module = read_regular_to_string(&work.join("methods.ll"))?;
    if !module
        .lines()
        .any(|line| line == "target triple = \"x86_64-unknown-linux-gnu\"")
        || !module
            .lines()
            .any(|line| line.starts_with("target datalayout = \"e-"))
    {
        return Err(invalid());
    }
    let opcode_bits = layout(dump, spec.record, spec.decision.field)?;
    let masked_bits = layout(dump, spec.record, spec.flag)?;
    let length_bits = layout(dump, spec.record, spec.tag)?;
    if spec.decision.width != opcode_bits.1
        || !(1..=7).contains(&opcode_bits.1)
        || opcode_bits.0 > 16 - opcode_bits.1
        || masked_bits.1 != 1
        || spec.length.additions[0].0 == spec.length.additions[1].0
        || spec
            .length
            .additions
            .iter()
            .any(|(tag, _)| *tag >= 1u16 << length_bits.1)
    {
        return Err(invalid());
    }

    let object = parse_elf64_object(&work.join("methods.o"))?;
    let image = read_regular_bytes(&work.join("methods.pie"))?;
    let tables = parse_linked_elf_tables(&image)?;

    let pred_callee = mangle_nullary_method(spec.record, spec.predicate);
    let len_callee = mangle_nullary_method(spec.record, spec.length_method);

    let pred_wrap = object.get_function("check_predicate")?;
    let pred_fn = object.get_function(&pred_callee)?;
    let len_wrap = object.get_function("check_length")?;
    let len_fn = object.get_function(&len_callee)?;

    if hex::encode(&pred_wrap.raw_bytes) != BOOL_WRAPPER
        || hex::encode(&len_wrap.raw_bytes) != WRAPPER
    {
        return Err(invalid());
    }

    let ir_pred = parse_sanitized_predicate_ir(&module, "check_predicate", &pred_callee)?;
    let x86_pred = parse_sanitized_predicate_x86(&pred_fn.raw_bytes)?;
    let mut allowed = vec![false; 1 << opcode_bits.1];
    for value in spec.decision.accepted {
        let slot = allowed.get_mut(usize::from(*value)).ok_or_else(invalid)?;
        if *slot {
            return Err(invalid());
        }
        *slot = true;
    }
    for word in 0..=u16::MAX {
        let field = usize::from(word >> opcode_bits.0) & (allowed.len() - 1);
        if ir_pred.eval(word) != allowed[field] || x86_pred.eval(word) != allowed[field] {
            return Err(ExecError::Extraction(format!(
                "sanitized decision mismatch at record {word:#06x}, field {field}"
            )));
        }
    }

    let ir_len = parse_sanitized_length_ir(&module, "check_length", &len_callee)?;
    let x86_len = parse_sanitized_length_x86(&len_fn.raw_bytes)?;
    for word in 0..=u16::MAX {
        let masked = (word >> masked_bits.0) & ((1u16 << masked_bits.1) - 1);
        let length = (word >> length_bits.0) & ((1u16 << length_bits.1) - 1);
        let base = if masked != 0 {
            spec.length.flag_cost
        } else {
            0
        };
        let extra = spec
            .length
            .additions
            .iter()
            .find(|(tag, _)| *tag == length)
            .map_or(0, |(_, n)| *n);
        let expected = base.checked_add(extra).ok_or_else(invalid)?;
        if ir_len.eval(word) != expected || x86_len.eval(word) != expected {
            return Err(ExecError::Extraction(format!(
                "sanitized length disagreement on input {word:#06x}"
            )));
        }
    }

    let bodies = vec![
        bind(&image, &tables, "check_predicate", pred_wrap, &[(17, &pred_callee)])?,
        bind(
            &image,
            &tables,
            &pred_callee,
            pred_fn,
            &[
                (23, ".data"),
                (30, TYPE),
                (78, LOAD),
                (116, LOAD),
                (189, LOAD),
                (227, LOAD),
                (296, LOAD),
                (334, LOAD),
            ],
        )?,
        bind(&image, &tables, "check_length", len_wrap, &[(17, &len_callee)])?,
        bind(
            &image,
            &tables,
            &len_callee,
            len_fn,
            &[
                (26, ".data"),
                (33, TYPE),
                (81, LOAD),
                (119, LOAD),
                (224, LOAD),
                (262, LOAD),
            ],
        )?,
    ];
    let linked = check_pie(&image, &sha256_bytes(&image), &bodies)?;

    Ok(json!({
        "record": spec.record,
        "header": spec.header,
        "methods": [
            {
                "symbol": "check_predicate",
                "method": format!("{}::{}", spec.record, spec.predicate),
                "callee": pred_callee,
                "decision": {
                    "accepted": spec.decision.accepted,
                    "llvm": ir_pred,
                    "machine": x86_pred,
                },
                "fields": [{"field": spec.decision.field, "offset": opcode_bits.0, "width": opcode_bits.1}],
                "inputs": 65536,
            },
            {
                "symbol": "check_length",
                "method": format!("{}::{}", spec.record, spec.length_method),
                "callee": len_callee,
                "length": spec.length,
                "fields": [
                    {"field": spec.flag, "offset": masked_bits.0, "width": masked_bits.1},
                    {"field": spec.tag, "offset": length_bits.0, "width": length_bits.1},
                ],
                "inputs": 65536,
            },
        ],
        "llvm_ir_sha256": sha256_bytes(module.as_bytes()),
        "object_sha256": object.object_sha256,
        "linked_image": linked,
        "layout_sha256": sha256_bytes(dump.as_bytes()),
        "sanitizers": {"shadow_reads": 2, "checked_offsets": 8, "shadow_values": 256, "callbacks": [TYPE, LOAD]},
        "assumptions": [
            "A live nonnull two-byte record is readable, initialized and stable.",
            "Linux x86-64 System V calls, ordinary loading, initialized sanitizer runtime and accurate shadow memory apply.",
            "Only addressable inputs are covered. Diagnostic handlers, their metadata and recovery behavior remain outside this result."
        ]
    }))
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn reject_guard_and_access_mutations() {
        shadow().unwrap();
        let mut bytes = hex::decode(format!("{PREFIX}66c1e8046683e00f4883c4085b5dc3")).unwrap();
        let ir = [Op::Shift(4), Op::Mask(15)];
        compare((4, 4), &ir, &machine_ops(&bytes).unwrap()).unwrap();
        for i in 0..bytes.len() {
            bytes[i] ^= 1;
            assert!(
                machine_ops(&bytes)
                    .and_then(|ops| compare((4, 4), &ir, &ops))
                    .is_err(),
                "offset {i}"
            );
            bytes[i] ^= 1;
        }
    }

    #[test]
    fn sanitized_record_methods_reject_single_bit_mutations() {
        // Complete sanitized `is_opcode_known` machine code (367 bytes).
        let mut pred = hex::decode(concat!(
            "554889e5535048897df0488b5df04883fb00750e488d3d0000000031f6e800000000",
            "4889df4883c7014889d848c1e8038a800080ff7f3c0074184889d94883e10738c17c0d4889dfbe02000000e800000000",
            "4889f848c1e8038a800080ff7f3c0074154889f94883e10738c17c0abe02000000e800000000668b03",
            "66c1e8046683e00f0fb6c8b00183f9020f8ed5000000",
            "4889df4883c7014889d848c1e8038a800080ff7f3c0074184889d94883e10738c17c0d4889dfbe02000000e800000000",
            "4889f848c1e8038a800080ff7f3c0074154889f94883e10738c17c0abe02000000e800000000668b03",
            "66c1e8046683e00f0fb6c831c083f9087c6a",
            "4889df4883c7014889d848c1e8038a800080ff7f3c0074184889d94883e10738c17c0d4889dfbe02000000e800000000",
            "4889f848c1e8038a800080ff7f3c0074154889f94883e10738c17c0abe02000000e800000000668b03",
            "66c1e8046683e00f0fb6c083f80a0f9ec024014883c4085b5dc3"
        ))
        .unwrap();
        let accepted = [0u8, 1, 2, 8, 9, 10];
        let check_pred = |buf: &[u8]| -> Result<()> {
            let m = parse_sanitized_predicate_x86(buf)?;
            for word in 0..=u16::MAX {
                let f = ((word >> 4) & 0xf) as u8;
                if m.eval(word) != accepted.contains(&f) {
                    return Err(invalid());
                }
            }
            Ok(())
        };
        check_pred(&pred).unwrap();
        for i in 0..pred.len() {
            pred[i] ^= 1;
            assert!(check_pred(&pred).is_err(), "pred offset {i}");
            pred[i] ^= 1;
        }

        // Complete sanitized `get_rest_of_header_length` machine code (306 bytes).
        let mut len = hex::decode(concat!(
            "554889e5534883ec1848897de8488b5de84883fb00750e488d3d0000000031f6e800000000",
            "4889df4883c7014889d848c1e8038a800080ff7f3c0074184889d94883e10738c17c0d4889dfbe02000000e800000000",
            "4889f848c1e8038a800080ff7f3c0074154889f94883e10738c17c0abe02000000e800000000668b03",
            "66c1e8086683e00131c9ba040000003c00480f45ca48894df0668b0366c1e8090fb6c083f87e750e488b45f04883c002488945f0eb73",
            "4889df4883c7014889d848c1e8038a800080ff7f3c0074184889d94883e10738c17c0d4889dfbe02000000e800000000",
            "4889f848c1e8038a800080ff7f3c0074154889f94883e10738c17c0abe02000000e800000000668b03",
            "66c1e8090fb6c083f87f750c488b45f04883c008488945f0eb00488b45f04883c4185b5dc3"
        ))
        .unwrap();
        let check_len = |buf: &[u8]| -> Result<()> {
            let m = parse_sanitized_length_x86(buf)?;
            for word in 0..=u16::MAX {
                let masked = (word >> 8) & 1;
                let tag = (word >> 9) & 0x7f;
                let expected = if masked != 0 { 4 } else { 0 }
                    + match tag {
                        126 => 2,
                        127 => 8,
                        _ => 0,
                    };
                if m.eval(word) != expected {
                    return Err(invalid());
                }
            }
            Ok(())
        };
        check_len(&len).unwrap();
        for i in 0..len.len() {
            len[i] ^= 1;
            assert!(check_len(&len).is_err(), "len offset {i}");
            len[i] ^= 1;
        }
    }
}
