"""Untrusted ELF reification for a checked, restricted static-PIE validator.

The Python parser supplies candidate data, never semantic evidence. The emitted
goal compares the pinned x86 model's parser against every literal input byte.
Only page-aligned, nonoverlapping ELF64/x86-64 PIEs without an interpreter or
dynamic relocations are currently supported. Other files fail explicitly.
"""

from pathlib import Path
import hashlib
import struct

from .actions import BackendError
from .certificate import _byte_definitions


def reify_elf(path):
    path = Path(path).resolve(strict=True)
    data = path.read_bytes()
    if len(data) < 64 or data[:7] != b"\x7fELF\x02\x01\x01":
        raise BackendError("expected ELF64 little-endian version1")
    fields = struct.unpack_from("<HHIQQQIHHHHHH", data, 16)
    kind, machine, version, entry, phoff, shoff, flags, ehsize, phsize, phnum, shsize, shnum, _ = fields
    if (kind, machine, version, flags, ehsize, phsize, shsize) != (3, 62, 1, 0, 64, 56, 64):
        raise BackendError("unsupported ELF target, headers, or flags")
    if not phnum or phoff + phnum * phsize > len(data) or shoff + shnum * shsize > len(data):
        raise BackendError("ELF header table outside literal file")
    segments, alignments, executable_stack = [], [], False
    for index in range(phnum):
        type_, permissions, offset, address, _, filesz, memsz, alignment = struct.unpack_from(
            "<IIQQQQQQ", data, phoff + index * phsize)
        if type_ == 3:
            raise BackendError("ELF interpreter is unsupported")
        if type_ == 0x6474E551:
            executable_stack = bool(permissions & 1)
        if type_ != 1:
            continue
        if (not filesz or filesz > memsz or offset + filesz > len(data)
                or address % 4096 or offset % 4096 or memsz % 4096
                or alignment != 4096 or permissions & ~7 or permissions & 3 == 3
                or (segments and segments[-1]["addr"] + segments[-1]["memSize"] > address)):
            raise BackendError("unsupported load segment or writable executable mapping")
        segments.append(dict(addr=address, memSize=memsz, offset=offset, fileSize=filesz,
            readable=bool(permissions & 4), writable=bool(permissions & 2), executable=bool(permissions & 1)))
        alignments.append(alignment)
    if not segments or executable_stack or not any(
            s["executable"] and s["addr"] <= entry < s["addr"] + s["memSize"] for s in segments):
        raise BackendError("unsupported ELF entry or executable stack")
    sections = [struct.unpack_from("<IIQQQQIIQQ", data, shoff + i * shsize) for i in range(shnum)]
    symbols, relocations = [], []
    for section in sections:
        _, type_, _, _, offset, size, link, _, _, stride = section
        if offset + size > len(data) and type_ != 8:
            raise BackendError("ELF section outside literal file")
        if type_ in (4, 9) and size:
            relocations.append(dict(type=type_, offset=offset, size=size))
        if type_ != 2:
            continue
        if stride != 24 or size % stride or link >= len(sections):
            raise BackendError("unsupported ELF symbol table")
        strings = sections[link]
        if strings[1] != 3 or strings[4] + strings[5] > len(data):
            raise BackendError("unsupported ELF symbol string table")
        names = data[strings[4]:strings[4] + strings[5]]
        for position in range(offset, offset + size, stride):
            name, info, _, index, address, size = struct.unpack_from("<IBBHQQ", data, position)
            if not name or not index or not size or info & 15 != 2:
                continue
            end = names.find(b"\0", name)
            if end < name:
                raise BackendError("unterminated ELF symbol")
            matches = [s for s in segments if s["addr"] <= address
                and address + size <= s["addr"] + s["fileSize"] and s["executable"]]
            if len(matches) != 1:
                raise BackendError("function symbol lacks unique file-backed executable mapping")
            file_offset = matches[0]["offset"] + address - matches[0]["addr"]
            try:
                spelling = names[name:end].decode("utf-8")
            except UnicodeDecodeError as error:
                raise BackendError("non-UTF8 ELF symbol is unsupported") from error
            symbols.append(dict(name=spelling, address=address,
                offset=file_offset, size=size, bytes=list(data[file_offset:file_offset + size])))
    if relocations:
        raise BackendError("dynamic relocation reification is not implemented")
    phdrs = [s["addr"] + phoff - s["offset"] for s in segments
        if s["offset"] <= phoff and phoff + phnum * phsize <= s["offset"] + s["fileSize"]]
    if not phdrs:
        raise BackendError("program headers lack a file-backed load mapping")
    return dict(file=str(path), sha256=hashlib.sha256(data).hexdigest(), bytes=len(data), entry=entry, segments=segments,
        alignments=alignments, phdr=phdrs[-1], phnum=phnum, symbols=symbols, relocations=relocations)


def elf_parser_goal(path):
    """Return untrusted candidate data and an exact pinned-model parse goal."""
    model = reify_elf(path)
    data = Path(model["file"]).read_bytes()
    if hashlib.sha256(data).hexdigest() != model["sha256"]:
        raise BackendError("ELF changed during reification")
    def record(values):
        return "record { " + " ".join(f"{k} = {str(v).lower()};" for k, v in values.items()) + " }"
    source = """from RattleGenerated.Prelude use ThisTarget
mod Elf {𝓁} ⦃this_target : ThisTarget⦄ where
from Prim.Native.Nat use ℕ
from Rattle.link.specs.Loading use IsStaticPie, file_of
from RattleLemmas.Proofs.Quantifiers use All-cons, All-nil
from X86User.Abi.Elf use Elf, Kind, Segment, parse
from X86User.Proofs.Unfold use all as x86_user_unfold
from std.List use List, [], ◌∷◌, ◌++◌
from std.Bool use false, true, ◌&&◌
from std.Option use none, some
from std.Path use refl, ◌≡◌

""" + _byte_definitions("elf_bytes", data)
    names = [f"segment_{index}" for index in range(len(model["segments"]))]
    for name, segment in zip(names, model["segments"]):
        source += f"\nabbrev {name} : Segment\n{name} = {record(segment)}\n"
    source += "\nabbrev pub expected : Elf\nexpected = record {\n  kind = Kind.dyn;\n"
    source += f"  entry = {model['entry']};\n  segments = [ " + ", ".join(names) + " ];\n"
    source += "  emptySegments = [];\n  alignments = [ " + ", ".join(map(str, model["alignments"])) + " ];\n"
    source += f"  phdr = {model['phdr']};\n  phnum = {model['phnum']};\n  executableStack = false;\n  interpreter = none;\n}}\n"
    source += "\npub parses : parse (file_of elf_bytes) ≡ some expected\nunfolding x86_user_unfold\nparses = refl\n"
    predicate = "(λ (it : Segment). it.writable && it.executable ≡ false)"
    no_wx = f"All-nil {predicate}"
    for index in reversed(range(len(names))):
        rest = "[ " + ", ".join(names[index + 1:]) + " ]" if names[index + 1:] else "[]"
        no_wx = f"All-cons {predicate} {names[index]} ({rest}) refl ({no_wx})"
    source += "\npub static_pie : IsStaticPie elf_bytes\nstatic_pie = record {\n"
    source += "  elf = expected; parses = parses; is_position_independent = refl;\n"
    source += "  is_static = refl; no_executable_stack = refl; no_empty_segments = refl;\n"
    source += f"  no_writable_code = {no_wx};\n}}\n"
    return model, source


def scalar_body_goal(model, *, symbol="checked::main", result=42):
    """Bind a selected literal body to encoding and abstract instruction steps.

    This proves no ``HasBody``/ABI, instruction-decoder simulation, or process
    theorem. Those bridges remain mandatory even if these concrete goals pass.
    The requested result is independent of the ELF bytes: a changed immediate
    must fail the encoding goal rather than redefine its expected behavior.
    """
    if type(result) is not int or not 0 <= result < 2**32:
        raise BackendError("the restricted scalar result must be an unsigned32 integer")
    matches = [item for item in model["symbols"] if item["name"] == symbol]
    if len(matches) != 1 or matches[0]["size"] != 6:
        raise BackendError("the restricted validator requires one six-byte function")
    body = matches[0]
    source = """from RattleGenerated.Prelude use ThisTarget
mod Body {𝓁} ⦃this_target : ThisTarget⦄ where
from Prim.Native.Nat use ℕ
from Rattle.artifact_elf.specs.Elf {𝓁} use elf_bytes
from Rattle.assembler.specs.Encoding use encode, constant, head, opcode_bytes, rex_prefix
from Rattle.assembler.specs.Instructions use MovAbs, Rax, Ret
from Rattle.assembler.specs.Machine use Core, execute
from Rattle.assembler_theory.specs.Lemmas.Encodes use encode-eq
from Rattle.assembler_theory.specs.Translation use to_inst
from Rattle.parts.specs.Spells use bytes_of
from Rattle.object.specs.Code use little_endian
from native.List use drop, take
from std.List use List, [], ◌∷◌, ◌++◌
from std.Path use ap, refl, sym, ◌∙◌, ◌≡◌

""" + _byte_definitions("body_bytes", bytes(body["bytes"]))
    source += f"\npub from_literal_elf : take 6 (drop {body['offset']} elf_bytes) ≡ body_bytes\nfrom_literal_elf = refl\n"
    source += f"\npub encoded : encode (MovAbs Rax {result}) ++ encode Ret ≡ body_bytes\n"
    source += "unfolding encode constant head opcode_bytes rex_prefix little_endian\nencoded = refl\n"
    source += f"\npub model_encoded : bytes_of (to_inst (MovAbs Rax {result})) ++ bytes_of (to_inst Ret) ≡ body_bytes\n"
    source += f"model_encoded =\n    sym (ap (λ bytes. bytes ++ bytes_of (to_inst Ret))\n      (encode-eq (MovAbs Rax {result}) omega (λ impossible. absurd (cc only impossible))))\n    ∙ sym (ap (λ bytes. encode (MovAbs Rax {result}) ++ bytes)\n      (encode-eq Ret tt (λ impossible. absurd (cc only impossible))))\n    ∙ encoded\n"
    source += f"\npub returns : (state : Core)\n    → (execute Ret 0 0 (execute (MovAbs Rax {result}) 0 0 state)).register Rax ≡ {result}\nreturns state = refl\n"
    return source
