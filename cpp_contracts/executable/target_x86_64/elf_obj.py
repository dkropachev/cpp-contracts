"""Direct raw-byte ELF64/x86-64 relocatable object (.o) parser & #16 PIE bridge.

Parses ELF64 headers, section headers, symbol tables, executable code sections
(`.text` / `.text.<fn>`), `SHT_RELA` relocation sections, `.rodata*`,
`.note.GNU-stack`, and `.note.gnu.property` directly from raw ELF bytes —
NEVER trusting `objdump` or `readelf` text output.

Security & soundness invariants enforced fail-closed:
  - Missing `.note.GNU-stack` or executable `.note.GNU-stack` is rejected
    (Linux GNU `ld` defaults objects lacking `.note.GNU-stack` to an
    executable stack).
  - Writable+executable (`SHF_WRITE | SHF_EXECINSTR`) sections are rejected.
  - Every `SHT_RELA` relocation's exact patch width is validated against both
    its target section bounds (`r_offset + patch_width <= sh_size`) AND every
    function symbol's byte span (rejecting relocations that straddle function
    boundaries).
  - Unknown x86-64 relocation types and non-addend `SHT_REL` sections fail closed.

Also bridges cleanly to `cpp_contracts.executable.codegen.elf.reify_elf` (#16)
for closed-program static PIE binaries (`ET_DYN`).
"""

from __future__ import annotations

from dataclasses import dataclass
import hashlib
from pathlib import Path
import struct
from typing import Any

from cpp_contracts.executable.codegen.elf import reify_elf as reify_static_pie_elf


class ElfObjectError(ValueError):
    """Malformed, unsupported, or security-violating ELF64 object file."""


# ELF64 constants
ELF_MAGIC = b"\x7fELF"
ELFCLASS64 = 2
ELFDATA2LSB = 1
EV_CURRENT = 1
ET_REL = 1
ET_EXEC = 2
ET_DYN = 3
EM_X86_64 = 62

# Section header types
SHT_NULL = 0
SHT_PROGBITS = 1
SHT_SYMTAB = 2
SHT_STRTAB = 3
SHT_RELA = 4
SHT_NOTE = 7
SHT_NOBITS = 8
SHT_REL = 9

# Section header flags
SHF_WRITE = 0x1
SHF_ALLOC = 0x2
SHF_EXECINSTR = 0x4

# Symbol binding / type / visibility
STB_NAMES = {0: "LOCAL", 1: "GLOBAL", 2: "WEAK"}
STT_NOTYPE = 0
STT_OBJECT = 1
STT_FUNC = 2
STT_SECTION = 3
STT_FILE = 4
STT_NAMES = {0: "NOTYPE", 1: "OBJECT", 2: "FUNC", 3: "SECTION", 4: "FILE"}
STV_NAMES = {0: "DEFAULT", 1: "INTERNAL", 2: "HIDDEN", 3: "PROTECTED"}
SHN_UNDEF = 0
SHN_ABS = 0xFFF1
SHN_COMMON = 0xFFF2

# x86-64 ELF relocation types & exact patched byte widths (System V AMD64 ABI Table 4.9)
X86_64_RELOC_NAMES: dict[int, str] = {
    0: "R_X86_64_NONE",
    1: "R_X86_64_64",
    2: "R_X86_64_PC32",
    3: "R_X86_64_GOT32",
    4: "R_X86_64_PLT32",
    9: "R_X86_64_GOTPCREL",
    10: "R_X86_64_32",
    11: "R_X86_64_32S",
    19: "R_X86_64_TLSGD",
    24: "R_X86_64_PC64",
    26: "R_X86_64_GOTPC32",
    41: "R_X86_64_GOTPCRELX",
    42: "R_X86_64_REX_GOTPCRELX",
}

X86_64_RELOC_WIDTHS: dict[int, int] = {
    0: 0,   # R_X86_64_NONE
    1: 8,   # R_X86_64_64
    2: 4,   # R_X86_64_PC32
    3: 4,   # R_X86_64_GOT32
    4: 4,   # R_X86_64_PLT32
    9: 4,   # R_X86_64_GOTPCREL
    10: 4,  # R_X86_64_32
    11: 4,  # R_X86_64_32S
    19: 4,  # R_X86_64_TLSGD
    24: 8,  # R_X86_64_PC64
    26: 4,  # R_X86_64_GOTPC32
    41: 4,  # R_X86_64_GOTPCRELX
    42: 4,  # R_X86_64_REX_GOTPCRELX
}

# GNU property note constants (Linux x86-64 ABI)
NT_GNU_PROPERTY_TYPE_0 = 5
GNU_PROPERTY_X86_ISA_1_USED = 0xC0010002
GNU_PROPERTY_X86_ISA_1_NEEDED = 0xC0008002
GNU_PROPERTY_X86_FEATURE_1_AND = 0xC0000002
GNU_PROPERTY_X86_FEATURE_1_IBT = 0x1
GNU_PROPERTY_X86_FEATURE_1_SHSTK = 0x2


@dataclass(frozen=True)
class ElfSection:
    index: int
    name: str
    sh_type: int
    sh_flags: int
    sh_addr: int
    sh_offset: int
    sh_size: int
    sh_link: int
    sh_info: int
    sh_addralign: int
    sh_entsize: int

    @property
    def is_executable(self) -> bool:
        return bool(self.sh_flags & SHF_EXECINSTR)

    @property
    def is_writable(self) -> bool:
        return bool(self.sh_flags & SHF_WRITE)

    @property
    def is_alloc(self) -> bool:
        return bool(self.sh_flags & SHF_ALLOC)


@dataclass(frozen=True)
class ElfRelocation:
    offset_in_function: int
    section_offset: int
    r_type: int
    r_type_name: str
    symbol_index: int
    symbol_name: str
    symbol_bind: str
    symbol_type: str
    symbol_section: str | None
    is_undefined: bool
    addend: int
    patch_width: int = 4

    def to_dict(self) -> dict[str, Any]:
        return {
            "offset_in_function": self.offset_in_function,
            "section_offset": self.section_offset,
            "r_type": self.r_type,
            "r_type_name": self.r_type_name,
            "patch_width": self.patch_width,
            "symbol_index": self.symbol_index,
            "symbol_name": self.symbol_name,
            "symbol_bind": self.symbol_bind,
            "symbol_type": self.symbol_type,
            "symbol_section": self.symbol_section,
            "is_undefined": self.is_undefined,
            "addend": self.addend,
        }


@dataclass(frozen=True)
class ElfFunctionSymbol:
    name: str
    section_name: str
    section_index: int
    offset_in_section: int
    file_offset: int
    size: int
    binding: str
    visibility: str
    raw_bytes: bytes
    bytes_sha256: str
    relocations: tuple[ElfRelocation, ...]

    def to_dict(self) -> dict[str, Any]:
        return {
            "name": self.name,
            "section_name": self.section_name,
            "section_index": self.section_index,
            "offset_in_section": self.offset_in_section,
            "file_offset": self.file_offset,
            "size": self.size,
            "binding": self.binding,
            "visibility": self.visibility,
            "bytes_sha256": self.bytes_sha256,
            "relocations": [r.to_dict() for r in self.relocations],
        }


@dataclass(frozen=True)
class ElfObjectArtifact:
    file_path: str
    object_sha256: str
    file_size: int
    elf_type: int
    machine: int
    executable_stack: bool
    has_gnu_stack_note: bool
    gnu_property_features: tuple[str, ...]
    gnu_isa_needed: tuple[str, ...]
    sections: tuple[ElfSection, ...]
    functions: dict[str, ElfFunctionSymbol]
    rodata_sections: dict[str, bytes]
    all_undefined_symbols: tuple[str, ...]

    def get_function(self, name: str) -> ElfFunctionSymbol:
        if name not in self.functions:
            raise ElfObjectError(f"function symbol {name!r} not found in {self.file_path}")
        return self.functions[name]

    def to_dict(self) -> dict[str, Any]:
        return {
            "file_path": self.file_path,
            "object_sha256": self.object_sha256,
            "file_size": self.file_size,
            "elf_type": self.elf_type,
            "machine": self.machine,
            "executable_stack": self.executable_stack,
            "has_gnu_stack_note": self.has_gnu_stack_note,
            "gnu_property_features": list(self.gnu_property_features),
            "gnu_isa_needed": list(self.gnu_isa_needed),
            "functions": {k: v.to_dict() for k, v in sorted(self.functions.items())},
            "all_undefined_symbols": list(self.all_undefined_symbols),
        }


def _read_cstr(table: bytes, offset: int) -> str:
    if offset < 0 or offset >= len(table):
        raise ElfObjectError(f"ELF string table offset {offset} out of bounds (len={len(table)})")
    end = table.find(b"\x00", offset)
    if end < 0:
        raise ElfObjectError(f"unterminated string in ELF string table at offset {offset}")
    try:
        return table[offset:end].decode("utf-8")
    except UnicodeDecodeError as exc:
        raise ElfObjectError(f"non-UTF8 ELF string at offset {offset}") from exc


def _parse_gnu_property_note(data: bytes) -> tuple[tuple[str, ...], tuple[str, ...]]:
    """Parse `.note.gnu.property` x86 feature flags & ISA level notes."""
    features: list[str] = []
    isa_needed: list[str] = []
    pos = 0
    while pos + 12 <= len(data):
        namesz, descsz, ntype = struct.unpack_from("<III", data, pos)
        pos += 12
        name_aligned = (namesz + 7) & ~7
        desc_aligned = (descsz + 7) & ~7
        if pos + namesz > len(data):
            raise ElfObjectError("truncated .note.gnu.property name")
        name = data[pos : pos + namesz].rstrip(b"\x00")
        pos += name_aligned
        if pos + descsz > len(data):
            raise ElfObjectError("truncated .note.gnu.property descriptor")
        desc = data[pos : pos + descsz]
        pos += desc_aligned
        if name != b"GNU" or ntype != NT_GNU_PROPERTY_TYPE_0:
            continue
        dpos = 0
        while dpos + 8 <= len(desc):
            pr_type, pr_datasz = struct.unpack_from("<II", desc, dpos)
            dpos += 8
            if dpos + pr_datasz > len(desc):
                raise ElfObjectError("truncated GNU property entry")
            pdata = desc[dpos : dpos + pr_datasz]
            dpos += (pr_datasz + 7) & ~7
            if pr_type == GNU_PROPERTY_X86_FEATURE_1_AND and pr_datasz == 4:
                bits = struct.unpack_from("<I", pdata, 0)[0]
                if bits & GNU_PROPERTY_X86_FEATURE_1_IBT:
                    features.append("ibt")
                if bits & GNU_PROPERTY_X86_FEATURE_1_SHSTK:
                    features.append("shstk")
            elif pr_type == GNU_PROPERTY_X86_ISA_1_NEEDED and pr_datasz == 4:
                bits = struct.unpack_from("<I", pdata, 0)[0]
                if bits & 0x1:
                    isa_needed.append("x86-64-baseline")
                if bits & 0x2:
                    isa_needed.append("x86-64-v2")
                if bits & 0x4:
                    isa_needed.append("x86-64-v3")
                if bits & 0x8:
                    isa_needed.append("x86-64-v4")
    return tuple(sorted(set(features))), tuple(sorted(set(isa_needed)))


def parse_elf64_object_bytes(data: bytes, *, file_path: str = "<memory>") -> ElfObjectArtifact:
    """Parse an ELF64 little-endian x86-64 relocatable object (`.o`) directly from bytes."""
    if len(data) < 64:
        raise ElfObjectError(f"ELF file too small ({len(data)} bytes < 64)")
    if data[:4] != ELF_MAGIC:
        raise ElfObjectError("missing ELF magic header")
    ei_class, ei_data, ei_version = data[4], data[5], data[6]
    if (ei_class, ei_data, ei_version) != (ELFCLASS64, ELFDATA2LSB, EV_CURRENT):
        raise ElfObjectError(
            f"expected ELF64 little-endian v1, got class={ei_class} data={ei_data} ver={ei_version}"
        )

    (
        e_type,
        e_machine,
        e_version,
        _e_entry,
        _e_phoff,
        e_shoff,
        e_flags,
        e_ehsize,
        _e_phentsize,
        _e_phnum,
        e_shentsize,
        e_shnum,
        e_shstrndx,
    ) = struct.unpack_from("<HHIQQQIHHHHHH", data, 16)

    if e_type != ET_REL:
        raise ElfObjectError(f"expected relocatable ELF object (ET_REL=1), got e_type={e_type}")
    if e_machine != EM_X86_64:
        raise ElfObjectError(f"expected EM_X86_64 (62), got e_machine={e_machine}")
    if e_version != EV_CURRENT or e_flags != 0 or e_ehsize != 64 or e_shentsize != 64:
        raise ElfObjectError("unsupported ELF64 header version, flags, or entry size")
    if e_shnum == 0 or e_shoff == 0 or e_shoff + e_shnum * e_shentsize > len(data):
        raise ElfObjectError("ELF section header table out of bounds")
    if e_shstrndx >= e_shnum:
        raise ElfObjectError("ELF section header string table index out of bounds")

    raw_sections = [
        struct.unpack_from("<IIQQQQIIQQ", data, e_shoff + i * e_shentsize)
        for i in range(e_shnum)
    ]

    shstr_hdr = raw_sections[e_shstrndx]
    if shstr_hdr[1] != SHT_STRTAB or shstr_hdr[4] + shstr_hdr[5] > len(data):
        raise ElfObjectError("invalid section header string table")
    shstrtab = data[shstr_hdr[4] : shstr_hdr[4] + shstr_hdr[5]]

    sections: list[ElfSection] = []
    for idx, hdr in enumerate(raw_sections):
        sh_name, sh_type, sh_flags, sh_addr, sh_offset, sh_size, sh_link, sh_info, sh_align, sh_entsize = hdr
        if sh_type != SHT_NOBITS and sh_offset + sh_size > len(data):
            raise ElfObjectError(f"section {idx} extends past end of ELF file")
        name = _read_cstr(shstrtab, sh_name)
        sec = ElfSection(
            index=idx,
            name=name,
            sh_type=sh_type,
            sh_flags=sh_flags,
            sh_addr=sh_addr,
            sh_offset=sh_offset,
            sh_size=sh_size,
            sh_link=sh_link,
            sh_info=sh_info,
            sh_addralign=sh_align,
            sh_entsize=sh_entsize,
        )
        # Fail closed on W+X sections (consistent with #16 no_writable_code)
        if sec.is_writable and sec.is_executable:
            raise ElfObjectError(f"writable+executable section forbidden: {sec.name!r}")
        if sec.sh_type == SHT_REL and sec.sh_size > 0:
            raise ElfObjectError(f"unsupported SHT_REL relocation section on x86-64: {sec.name!r}")
        sections.append(sec)

    # Check .note.GNU-stack (MUST be present and non-executable — Linux ld defaults missing note to exec stack!)
    has_gnu_stack = False
    executable_stack = False
    gnu_features: list[str] = []
    gnu_isa_needed: list[str] = []
    rodata_sections: dict[str, bytes] = {}
    for sec in sections:
        if sec.name == ".note.GNU-stack":
            has_gnu_stack = True
            if sec.is_executable:
                executable_stack = True
        elif sec.name == ".note.gnu.property" and sec.sh_type == SHT_NOTE:
            feats, isas = _parse_gnu_property_note(data[sec.sh_offset : sec.sh_offset + sec.sh_size])
            gnu_features.extend(feats)
            gnu_isa_needed.extend(isas)
        elif sec.name.startswith(".rodata") and sec.sh_type == SHT_PROGBITS:
            rodata_sections[sec.name] = data[sec.sh_offset : sec.sh_offset + sec.sh_size]

    if not has_gnu_stack:
        raise ElfObjectError("missing .note.GNU-stack section (Linux ld defaults to executable stack)")
    if executable_stack:
        raise ElfObjectError("executable .note.GNU-stack is forbidden")

    # Parse symbol table (SHT_SYMTAB)
    symtabs = [s for s in sections if s.sh_type == SHT_SYMTAB]
    if len(symtabs) != 1:
        raise ElfObjectError(f"expected exactly 1 SHT_SYMTAB section, found {len(symtabs)}")
    symtab = symtabs[0]
    if symtab.sh_entsize != 24 or symtab.sh_size % 24 != 0 or symtab.sh_link >= len(sections):
        raise ElfObjectError("malformed ELF64 symbol table")
    strtab_sec = sections[symtab.sh_link]
    if strtab_sec.sh_type != SHT_STRTAB:
        raise ElfObjectError("symbol table sh_link does not point to SHT_STRTAB")
    strtab = data[strtab_sec.sh_offset : strtab_sec.sh_offset + strtab_sec.sh_size]

    raw_symbols: list[dict[str, Any]] = []
    undefined_names: list[str] = []
    num_syms = symtab.sh_size // 24
    for i in range(num_syms):
        st_name, st_info, st_other, st_shndx, st_value, st_size = struct.unpack_from(
            "<IBBHQQ", data, symtab.sh_offset + i * 24
        )
        bind_id = st_info >> 4
        type_id = st_info & 0xF
        vis_id = st_other & 0x3
        bind = STB_NAMES.get(bind_id, f"STB_{bind_id}")
        stype = STT_NAMES.get(type_id, f"STT_{type_id}")
        vis = STV_NAMES.get(vis_id, f"STV_{vis_id}")
        if st_name == 0 and type_id == STT_SECTION and st_shndx < len(sections):
            sym_name = sections[st_shndx].name
        elif st_name == 0:
            sym_name = ""
        else:
            sym_name = _read_cstr(strtab, st_name)
        sec_name = sections[st_shndx].name if 0 < st_shndx < len(sections) else None
        is_undef = st_shndx == SHN_UNDEF and i > 0
        if is_undef and sym_name:
            undefined_names.append(sym_name)
        raw_symbols.append(
            {
                "index": i,
                "name": sym_name,
                "bind": bind,
                "type_id": type_id,
                "type": stype,
                "visibility": vis,
                "shndx": st_shndx,
                "section_name": sec_name,
                "value": st_value,
                "size": st_size,
                "is_undefined": is_undef,
            }
        )

    # Parse SHT_RELA sections indexed by target section (sh_info) with exact patch-width bounds checks
    relas_by_target_section: dict[int, list[tuple[int, int, int, int, int]]] = {}
    for sec in sections:
        if sec.sh_type != SHT_RELA:
            continue
        if sec.sh_entsize != 24 or sec.sh_size % 24 != 0:
            raise ElfObjectError(f"malformed SHT_RELA section {sec.name!r}")
        if sec.sh_link != symtab.index:
            raise ElfObjectError(f"SHT_RELA {sec.name!r} references unknown symtab {sec.sh_link}")
        if sec.sh_info >= len(sections):
            raise ElfObjectError(f"SHT_RELA {sec.name!r} targets invalid section {sec.sh_info}")
        target_sec = sections[sec.sh_info]
        entries: list[tuple[int, int, int, int, int]] = []
        for pos in range(sec.sh_offset, sec.sh_offset + sec.sh_size, 24):
            r_offset, r_info, r_addend = struct.unpack_from("<QQq", data, pos)
            r_sym = r_info >> 32
            r_type = r_info & 0xFFFFFFFF
            if r_sym >= len(raw_symbols):
                raise ElfObjectError(f"relocation in {sec.name!r} references out-of-range symbol {r_sym}")
            if r_type not in X86_64_RELOC_WIDTHS:
                raise ElfObjectError(f"unsupported x86-64 relocation type {r_type} in {sec.name!r}")
            patch_w = X86_64_RELOC_WIDTHS[r_type]
            if r_offset + patch_w > target_sec.sh_size:
                raise ElfObjectError(
                    f"relocation [{r_offset:#x}, {r_offset + patch_w:#x}) extends past target section "
                    f"{target_sec.name!r} (size={target_sec.sh_size:#x})"
                )
            entries.append((r_offset, r_sym, r_type, r_addend, patch_w))
        relas_by_target_section.setdefault(sec.sh_info, []).extend(entries)

    # Extract every STT_FUNC symbol in an executable PROGBITS section
    functions: dict[str, ElfFunctionSymbol] = {}
    for sym in raw_symbols:
        if sym["type_id"] != STT_FUNC or sym["shndx"] == SHN_UNDEF or not sym["name"]:
            continue
        if sym["shndx"] >= len(sections):
            raise ElfObjectError(f"function symbol {sym['name']!r} has invalid section index {sym['shndx']}")
        sec = sections[sym["shndx"]]
        if not sec.is_executable or sec.sh_type != SHT_PROGBITS:
            raise ElfObjectError(f"function symbol {sym['name']!r} not in executable PROGBITS section")
        start = sym["value"]
        size = sym["size"]
        if size == 0 or start + size > sec.sh_size:
            raise ElfObjectError(
                f"function symbol {sym['name']!r} span [{start}, {start + size}) outside {sec.name!r} (size={sec.sh_size})"
            )
        file_offset = sec.sh_offset + start
        fn_bytes = data[file_offset : file_offset + size]
        fn_relocs: list[ElfRelocation] = []
        for r_offset, r_sym, r_type, r_addend, patch_w in sorted(relas_by_target_section.get(sec.index, [])):
            # Check ANY byte overlap with [start, start + size) — fail closed on boundary straddling!
            rel_end = r_offset + patch_w
            overlaps = (r_offset < start + size and rel_end > start) if patch_w > 0 else (start <= r_offset < start + size)
            if not overlaps:
                continue
            if r_offset < start or rel_end > start + size:
                raise ElfObjectError(
                    f"relocation [{r_offset:#x}, {rel_end:#x}) straddles function {sym['name']!r} "
                    f"boundary [{start:#x}, {start + size:#x})"
                )
            target_sym = raw_symbols[r_sym]
            fn_relocs.append(
                ElfRelocation(
                    offset_in_function=r_offset - start,
                    section_offset=r_offset,
                    r_type=r_type,
                    r_type_name=X86_64_RELOC_NAMES[r_type],
                    symbol_index=r_sym,
                    symbol_name=target_sym["name"],
                    symbol_bind=target_sym["bind"],
                    symbol_type=target_sym["type"],
                    symbol_section=target_sym["section_name"],
                    is_undefined=target_sym["is_undefined"],
                    addend=r_addend,
                    patch_width=patch_w,
                )
            )
        if sym["name"] in functions:
            raise ElfObjectError(f"duplicate function symbol name {sym['name']!r} in {file_path}")
        functions[sym["name"]] = ElfFunctionSymbol(
            name=sym["name"],
            section_name=sec.name,
            section_index=sec.index,
            offset_in_section=start,
            file_offset=file_offset,
            size=size,
            binding=sym["bind"],
            visibility=sym["visibility"],
            raw_bytes=fn_bytes,
            bytes_sha256=hashlib.sha256(fn_bytes).hexdigest(),
            relocations=tuple(fn_relocs),
        )

    return ElfObjectArtifact(
        file_path=file_path,
        object_sha256=hashlib.sha256(data).hexdigest(),
        file_size=len(data),
        elf_type=e_type,
        machine=e_machine,
        executable_stack=executable_stack,
        has_gnu_stack_note=has_gnu_stack,
        gnu_property_features=tuple(sorted(set(gnu_features))),
        gnu_isa_needed=tuple(sorted(set(gnu_isa_needed))),
        sections=tuple(sections),
        functions=functions,
        rodata_sections=rodata_sections,
        all_undefined_symbols=tuple(sorted(set(undefined_names))),
    )


def parse_elf64_object(path: Path | str) -> ElfObjectArtifact:
    """Read and parse an ELF64/x86-64 relocatable object file (`.o`)."""
    resolved = Path(path).resolve(strict=True)
    return parse_elf64_object_bytes(resolved.read_bytes(), file_path=str(resolved))


def bridge_codegen_static_pie(path: Path | str) -> dict[str, Any]:
    """Reuse #16's `codegen.elf.reify_elf` for closed-program static PIE binaries."""
    model = reify_static_pie_elf(path)
    return {
        "reuse_source": "cpp_contracts.executable.codegen.elf.reify_elf (#16)",
        "artifact_kind": "elf64-x86-64-static-pie",
        "supports_relocations": False,
        "model": model,
    }
