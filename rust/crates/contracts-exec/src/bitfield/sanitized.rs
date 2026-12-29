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
const PREFIX:&str=concat!(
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
}
