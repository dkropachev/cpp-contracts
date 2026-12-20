"""Read the ELF envelope; this is not a loader or machine-code proof."""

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
