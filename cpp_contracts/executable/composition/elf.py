"""Read the ELF envelope; this is not a loader or machine-code proof."""

import hashlib
import struct


class ELFError(ValueError):
    pass


def inspect_elf(data):
    """Inspect a bounded ELF64 little-endian x86-64 file without executing it.

    Rattle's loader/model theorem must establish semantic applicability. These
    observations only expose obvious foreign-loader and dynamic-link inputs.
    """
    if len(data) < 64 or data[:4] != b"\x7fELF":
        raise ELFError("not an ELF64 file")
    if data[4:7] != b"\x02\x01\x01":
        raise ELFError("only ELF64 little-endian version 1 is inspected")
    fields = struct.unpack_from("<HHIQQQIHHHHHH", data, 16)
    type_, machine, version, entry, phoff, shoff, flags, ehsize, phsize, phnum, shsize, shnum, shstr = fields
    if machine != 62 or version != 1 or ehsize != 64 or type_ not in {2, 3}:
        raise ELFError("not a supported x86-64 executable envelope")
    if phnum == 0xFFFF:
        raise ELFError("extended program-header counts are unsupported")
    if phsize != 56 or not phnum or phoff < ehsize:
        raise ELFError("invalid program-header table")
    if phoff + phsize * phnum > len(data):
        raise ELFError("program-header table exceeds file")

    segments = []
    interpreters = []
    dynamic = []
    for index in range(phnum):
        kind, permissions, offset, address, physical, size, memory, alignment = struct.unpack_from(
            "<IIQQQQQQ", data, phoff + index * phsize)
        if offset + size > len(data):
            raise ELFError("segment exceeds file")
        if kind == 1 and (size > memory or (alignment > 1 and (
                alignment & (alignment - 1) or (address - offset) % alignment))):
            raise ELFError("invalid load segment")
        segment = {"index": index, "type": kind, "flags": permissions, "offset": offset,
                   "virtual_address": address, "file_size": size, "memory_size": memory,
                   "alignment": alignment}
        segments.append(segment)
        if kind == 3:
            raw = data[offset:offset + size]
            if not raw or raw[-1:] != b"\0" or b"\0" in raw[:-1]:
                raise ELFError("invalid interpreter name")
            interpreters.append(raw[:-1].decode("utf-8", errors="strict"))
        if kind == 2:
            if size % 16:
                raise ELFError("invalid dynamic table size")
            entries = []
            for at in range(offset, offset + size, 16):
                tag, value = struct.unpack_from("<qQ", data, at)
                entries.append({"tag": tag, "value": value})
                if tag == 0:
                    break
            if not entries or entries[-1]["tag"] != 0:
                raise ELFError("unterminated dynamic table")
            dynamic.append({"segment": index, "entries": entries})

    load = [s for s in segments if s["type"] == 1]
    return {"kind": "elf-envelope-observations", "elf_class": 64, "endianness": "little",
            "machine": "x86-64", "file_type": type_, "entry": entry, "segments": segments,
            "interpreters": interpreters, "dynamic_tables": dynamic,
            "entry_in_executable_segment": any(
                s["flags"] & 1 and s["virtual_address"] <= entry < s["virtual_address"] + s["memory_size"]
                for s in load),
            "machine_code_or_loader_correspondence": "unproved"}


def rattle_load_layout(data):
    """Compare the load records with backend/link/src/elf.rt at the pinned revision.

    A match only describes the on-disk structure. In particular, the target
    words can include arbitrary addends. Their identities need the link map.
    """
    elf = inspect_elf(data)
    headers = elf["segments"]
    page = 4096
    if (elf["file_type"] != 3 or data[7:16] != bytes(9) or len(headers) != 7
            or struct.unpack_from("<Q", data, 32)[0] != 64 or data[48:52] != bytes(4)):
        raise ELFError("expected the Rattle x86-64 static PIE header")
    _, ro, code, writable, _, _, _ = headers
    text, variables = code["offset"], writable["offset"]
    zeros = variables + writable["file_size"]
    end = variables + writable["memory_size"]
    if (not (3 * page <= text <= elf["entry"] < variables < zeros <= end < 2**64)
            or any(address % page for address in (text, variables, zeros))
            or ro["alignment"] < page):
        raise ELFError("Rattle entry or page boundaries differ")

    # The linker uses identical file offsets, virtual and physical addresses.
    note = 64 + 7 * 56
    symbols = note + 24
    hash_table = symbols + 24
    dynamic = hash_table + 16
    strings = dynamic + 10 * 16
    segments = (
        (6, 4, 64, note, note, 8),
        (1, 4, 0, text, text, ro["alignment"]),
        (1, 5, text, variables, variables, page),
        (1, 6, variables, zeros, end, page),
        (2, 4, dynamic, strings, strings, 8),
        (0x6474E551, 6, 0, 0, 0, 0),
        (4, 4, note, symbols, symbols, 4),
    )
    for i, (kind, flags, start, stop, limit, align) in enumerate(segments):
        actual = struct.unpack_from("<IIQQQQQQ", data, 64 + 56 * i)
        if actual != (kind, flags, start, start, start, stop - start, limit - start, align):
            raise ELFError(f"Rattle program header {i} differs")

    size = struct.unpack_from("<Q", data, dynamic + 2 * 16 + 8)[0]
    expected = [(0x6FFFFFFB, 0x8000000), (7, page), (8, size), (9, 24), (6, symbols),
                (11, 24), (5, strings), (10, 1), (4, hash_table), (0, 0)]
    if (list(struct.iter_unpack("<QQ", data[dynamic:strings])) != expected
            or data[symbols:dynamic] != bytes(24) + struct.pack("<IIII", 1, 1, 0, 0)
            or data[strings] != 0):
        raise ELFError("Rattle static PIE dynamic metadata differs")
    # section.rt in_pages always adds a page, including at exact multiples.
    if size % 24 or page + (size // page + 1) * page + page > text:
        raise ELFError("invalid Rattle pointer table size")
    pointers = memoryview(data)[page:page + size]
    for place, info, _target in struct.iter_unpack("<QQQ", pointers):
        if info != 8 or not variables <= place <= zeros - 8:
            raise ELFError("expected a relative pointer in file-backed writable data")
    return {"outcome": "unproved", "sha256": hashlib.sha256(data).hexdigest(),
            "entry": elf["entry"], "text": text, "variables": variables, "zeros": zeros, "end": end,
            "relative_pointer_count": size // 24, "pointer_table_sha256": hashlib.sha256(pointers).hexdigest(),
            "scope": "linker layout only, symbol targets and WhenLoaded remain unchecked"}


_PT_GNU_EH_FRAME = 0x6474E550
_PT_GNU_STACK = 0x6474E551
_DYNAMIC_EXTERNAL_TAGS = frozenset({1, 12, 13, 15, 25, 26, 29, 32, 0x7FFFFFFD, 0x7FFFFFFF})


def inspect_elf_boundaries(data):
    """Extract ABI/loader/unwinding boundary signals from an ELF64 x86-64 binary.

    Like ``inspect_elf``, this reads static headers without executing the file
    and never establishes loader or machine-code soundness.
    """
    elf = inspect_elf(data)
    segments = elf["segments"]
    dynamic_tags = sorted({entry["tag"]
                           for table in elf["dynamic_tables"]
                           for entry in table["entries"]
                           if entry["tag"] != 0})
    has_dynamic_dependencies = bool(
        elf["interpreters"] or any(tag in _DYNAMIC_EXTERNAL_TAGS for tag in dynamic_tags)
    )
    has_eh_frame = any(segment["type"] == _PT_GNU_EH_FRAME for segment in segments)
    stack_segments = [segment for segment in segments if segment["type"] == _PT_GNU_STACK]
    executable_stack = any(bool(segment["flags"] & 1) for segment in stack_segments)
    try:
        rattle_layout = rattle_load_layout(data)
        rattle_static_pie = True
        rattle_layout_error = None
    except ELFError as exc:
        rattle_layout = None
        rattle_static_pie = False
        rattle_layout_error = str(exc)
    return {
        "kind": "elf-boundary-observations",
        "sha256": hashlib.sha256(data).hexdigest(),
        "size": len(data),
        "machine": elf["machine"],
        "elf_class": elf["elf_class"],
        "endianness": elf["endianness"],
        "file_type": elf["file_type"],
        "entry": elf["entry"],
        "entry_in_executable_segment": elf["entry_in_executable_segment"],
        "interpreters": list(elf["interpreters"]),
        "dynamic_tags": dynamic_tags,
        "has_dynamic_dependencies": has_dynamic_dependencies,
        "has_eh_frame": has_eh_frame,
        "has_gnu_stack": bool(stack_segments),
        "executable_stack": executable_stack,
        "rattle_static_pie": rattle_static_pie,
        "rattle_load_layout": rattle_layout,
        "rattle_layout_error": rattle_layout_error,
        "machine_code_or_loader_correspondence": "unproved",
    }
