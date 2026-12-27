"""Read selected codegen functions and their branch and exception tables."""

from pathlib import Path
import re
from struct import unpack_from

from ..executable.llvm_ir import X86_64_LINUX_DATALAYOUT, X86_64_LINUX_TRIPLE
from ..executable.target_x86_64 import parse_elf64_object_bytes
from .rlib import members


def require(condition, message):
    if not condition:
        raise ValueError(message)


def landing_pads(data):
    """Implicit LPStart and ULEB128 rows. Only action-zero cleanups are taken."""
    require(data[:2] in (b"\xff\xff", b"\xff\x9b"), "unsupported Rust landing pad encoding")
    pos = 2

    def uleb():
        nonlocal pos
        n = 0
        for shift in range(0, 35, 7):
            require(pos < len(data), "truncated LSDA")
            byte = data[pos]
            pos += 1
            n |= (byte & 127) << shift
            if byte < 128:
                return n
        raise ValueError("oversized LSDA value")

    limit = len(data)
    if data[1] == 0x9b:
        limit = uleb() + pos
    require(data[pos:pos+1] == b"\x01", "non-ULEB128 call sites")
    pos += 1
    end = uleb() + pos
    pads = []
    while pos < end:
        start, length, target, action = uleb(), uleb(), uleb(), uleb()
        require(length > 0 and (not pads or start >= pads[-1][1]), "unexpected LSDA action")
        pads.append([start, start + length, target, action])
    require(pos == end <= limit <= len(data), "unexpected LSDA suffix")
    return pads


def tables(obj, fn, data):
    """Resolve each signed PC-relative jump table entry against this function."""
    result = {}
    for prefix in (".rodata.", ".gcc_except_table."):
        name = prefix + fn.name
        found = [s for s in obj.sections if s.name == name]
        if not found:
            continue
        sec, = found
        require(sec.sh_type == 1 and sec.sh_flags == 2, "expected a read-only code table")
        raw = data[sec.sh_offset:sec.sh_offset + sec.sh_size]
        rels = [s for s in obj.sections if s.sh_type == 4 and s.sh_info == sec.index]
        if prefix == ".gcc_except_table.":
            require(not rels, "relocated LSDA")
            result["unwind"] = landing_pads(raw)
            continue
        rel, = rels
        sym = obj.sections[rel.sh_link]
        require(sym.sh_type == 2 and sym.sh_entsize == rel.sh_entsize == 24
                and sec.sh_size % 4 == 0 and rel.sh_size == 6 * sec.sh_size, "invalid jump table")
        targets = []
        for index in range(sec.sh_size // 4):
            offset, info, addend = unpack_from("<QQq", data, rel.sh_offset + 24 * index)
            require((info >> 32)*24 < sym.sh_size, "invalid jump table symbol")
            _, kind, _, section, value, _ = unpack_from("<IBBHQQ", data, sym.sh_offset + (info >> 32) * 24)
            require(offset == 4 * index and info & 0xffff_ffff == 2 and kind == 3
                    and section == fn.section_index and not value, "foreign jump table entry")
            targets.append(addend - offset)
        result["jump"] = targets
    return result


def observe(bundle, target, names):
    """Select exact monomorphic instances, including standard library instantiations."""
    profile, = bundle["profiles"]
    config = profile["configuration"]
    events = bundle["metadata"]["events"]
    require(config["target_triple"] == X86_64_LINUX_TRIPLE and config["pointer_width"] == 64
            and events["target_layout"] == X86_64_LINUX_DATALAYOUT and events["cpu"] == "x86-64"
            and not events["features"] and config["opt_level"] == "No" and config["panic"] == "unwind",
            "requires unoptimized x86-64 Linux baseline with unwinding")
    args = bundle["metadata"]["rustc_args"]
    out, = [Path(args[i+1]) for i, arg in enumerate(args) if arg == "--out-dir"]
    extra, = [arg.split("=", 1)[1] for arg in args if arg.startswith("extra-filename=")]
    prefix = config["crate_name"] + extra
    archive = out / f"lib{prefix}.rlib"
    require(archive.resolve().is_relative_to(Path(target).resolve()) and archive.is_file()
            and not archive.is_symlink() and archive.stat().st_mtime_ns >= events["since"], "stale Rust archive")
    data = archive.read_bytes()
    files = members(data)
    cache, result = {}, {}
    symbols = events["symbols"]
    for role, name in names.items():
        matches = [(s, r) for s, r in symbols.items() if r and r["instance"] == name]
        require(len(matches) == 1, f"missing or ambiguous mono item {name}")
        symbol, record = matches[0]
        member, = [key for key in files if re.fullmatch(
            re.escape(prefix + "." + record["unit"]) + r"(?:\.[a-z0-9]+)?\.rcgu\.o", key)]
        start, end = files[member]
        raw = data[start:end]
        if member not in cache:
            cache[member] = parse_elf64_object_bytes(raw, file_path=member)
        obj = cache[member]
        fn = obj.get_function(symbol)
        require(fn.section_name == ".text." + symbol and not fn.offset_in_section
                and obj.sections[fn.section_index].sh_size == fn.size
                and not obj.gnu_property_features and not obj.gnu_isa_needed, "unsupported function section")
        calls = {}
        for r in fn.relocations:
            target_symbol = (r.symbol_name or r.symbol_section or "").removeprefix(".text.")
            target_record = symbols.get(target_symbol)
            calls[target_symbol] = target_record["instance"] if target_record else target_symbol
        result[role] = dict(record, calls=calls, archive=archive.name, object_sha256=obj.object_sha256, offset=start,
                            function=fn.to_dict(), text=fn.raw_bytes.hex(), **tables(obj, fn, raw))
    return result
