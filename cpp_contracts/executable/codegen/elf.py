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
            executable_stack = executable_stack or bool(permissions & 1)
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
        if type_ in (4, 9, 19) and size:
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


def _literal_layout(model, data):
    """Reify the whole file and the parser's expected result in both checkers."""
    if hashlib.sha256(data).hexdigest() != model["sha256"]:
        raise BackendError("ELF changed during reification")

    def record(values):
        return "record { " + " ".join(f"{k} = {str(v).lower()};" for k, v in values.items()) + " }"

    source = _byte_definitions("elf_bytes", data)
    names = [f"segment_{index}" for index in range(len(model["segments"]))]
    for name, segment in zip(names, model["segments"]):
        source += f"\nabbrev {name} : Segment\n{name} = {record(segment)}\n"
    source += "\nabbrev pub expected : Elf\nexpected = record {\n  kind = Kind.dyn;\n"
    source += f"  entry = {model['entry']};\n  segments = [ " + ", ".join(names) + " ];\n"
    source += "  emptySegments = [];\n  alignments = [ " + ", ".join(map(str, model["alignments"])) + " ];\n"
    source += f"  phdr = {model['phdr']};\n  phnum = {model['phnum']};\n  executableStack = false;\n  interpreter = none;\n}}\n"
    return source, names


def elf_parser_goal(path):
    """Return untrusted candidate data and an exact pinned-model parse goal."""
    model = reify_elf(path)
    data = Path(model["file"]).read_bytes()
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

"""
    layout, names = _literal_layout(model, data)
    source += layout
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
    if (type(body.get("offset")) is not int or body["offset"] < 0
            or type(body.get("bytes")) is not list or len(body["bytes"]) != 6
            or any(type(v) is not int or not 0 <= v < 256 for v in body["bytes"])):
        raise BackendError("invalid restricted scalar body candidate bytes or offset")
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


def raw_instruction_goal(model, *, symbol="checked::main", result=42):
    """Recognize the two actual instructions in a literal-backed RX image.

    Other image fields remain explicit parameters. Relating this RX view at a
    load address to Linux's actual process image is a separate loader theorem.
    A ``HasInst`` value recognizes an instruction; it supplies no ABI/``HasBody``
    or MIR-refinement result and makes no assertion about ``ret`` stack safety.
    """
    scalar_body_goal(model, symbol=symbol, result=result)
    body = next(item for item in model["symbols"] if item["name"] == symbol)
    segments = [item for item in model["segments"] if item["executable"]
        and item["addr"] <= body["address"]
        and body["address"] + 6 <= item["addr"] + item["fileSize"]]
    if len(segments) != 1:
        raise BackendError("raw instruction view requires one file-backed executable segment")
    segment = segments[0]
    pc = body["address"]
    if pc + 6 >= 2**47:
        raise BackendError("the restricted instruction view exceeds canonical user addresses")
    source = """from RattleGenerated.Prelude use ThisTarget
mod Raw {𝓁} ⦃this_target : ThisTarget⦄ where
from Prim.Native.Nat use suc, zero, ℕ, ◌+◌, ◌-◌, ◌<◌, ◌^◌
from Rattle.artifact_elf.specs.Elf {𝓁} use elf_bytes
from Rattle.assembler.specs.Encoding use encode, constant, head, opcode_bytes, rex_prefix
from Rattle.assembler.specs.Instructions use MovAbs, Rax, Ret
from Rattle.assembler_theory.specs.Lemmas.Text use has_inst
from Rattle.assembler_theory.specs.Translation use to_inst
from Rattle.object.specs.Code use little_endian
from Rattle.x86_processor.specs.Instruction use Host
from Rattle.x86_processor.specs.Lemmas.Execute use HasInst, runs_baseline
from RattleFunction.Processor use Image
from RattleLanguage.Bytes use range, in_range
from native.List use get_or, length
from std.Bool use cond, true
from std.List use List, [], ◌∷◌, ◌++◌
from std.Option use none, some
from std.Path use refl, ◌≡◌

"""
    source += "abbrev pub literal_image : Image → Image\nliteral_image other = record other {\n"
    source += f"  code = range {segment['addr']} {segment['fileSize']};\n"
    source += f"  bytes = λ address. cond (in_range (range {segment['addr']} {segment['fileSize']}) address)\n"
    source += f"    (some (get_or elf_bytes ({segment['offset']} + address - {segment['addr']}) 0)) none;\n}}\n"
    unfold = "unfolding encode constant head opcode_bytes rex_prefix little_endian\n"
    for name, instruction, start, size in (("move", f"(MovAbs Rax {result})", pc, 5), ("ret", "Ret", pc + 5, 1)):
        source += f"\n{name}_bytes : (other : Image) (j : ℕ) → j < {size}\n"
        source += f"    → ((literal_image other).bytes ({start} + j) ≡ some (get_or (encode {instruction}) j 0))\n"
        source += f"      × (in_range (literal_image other).code ({start} + j) ≡ true)\n"
        source += f"      × get_or (encode {instruction}) j 0 < 256\n" + unfold
        pattern = "zero"
        for index in range(size):
            source += f"{name}_bytes other ({pattern}) _ = (refl, refl, omega)\n"
            pattern = f"suc ({pattern})"
        remainder = "j"
        for _ in range(size):
            remainder = f"suc ({remainder})"
        source += f"{name}_bytes other ({remainder}) impossible = absurd omega\n"
        source += f"\npub {name}_has_inst : (host : Host) (other : Image)\n"
        source += f"    → HasInst host (literal_image other) {start} (to_inst {instruction}) {start + size}\n" + unfold
        source += f"{name}_has_inst host other = has_inst host (literal_image other) {start} {instruction}\n"
        source += "    " + ("omega" if name == "move" else "tt")
        source += " (λ impossible. absurd (cc only impossible)) (λ impossible. absurd (cc only impossible))\n"
        source += f"    (runs_baseline host (to_inst {instruction}) refl refl) omega ({name}_bytes other)\n"
    return source


def scalar_abi_goal(*, result=42):
    """Construct the pinned no-argument/u8 ABI return predicate.

    Its state is the two recognized instructions' abstract state. CPU-step,
    caller/stack safety, and original MIR function agreement are separate goals.
    The result encoding is the actual upstream ``Encodes`` relation, not an
    assumed scalar representation predicate supplied by a caller.
    """
    if type(result) is not int or not 0 <= result < 256:
        raise BackendError("the selected main ABI result must fit unsigned8")
    source = """from RattleGenerated.Prelude use ThisTarget
mod Abi {𝓁} ⦃this_target : ThisTarget⦄ where
from Rattle.assembler.specs.Instructions use MovAbs, Rax, Rsp, Ret
from Rattle.assembler.specs.Machine use Core, execute, load
from Rattle.x64_refinement.specs.Convention use HasReturned, Signature, in_word
from Rattle.x64_refinement.specs.Internal.Frame use Shapes, signature_for
from Rattle.x64_refinement.specs.Lemmas.Values use holds_int
from RattleFunction.Agreement use Encodes
from RattleFunction.Processor use Setting
from RattleIntegers.Integer use pos
from RattleLanguage.Syntax use Ty, u8
from RattleLanguage.Target use x86_64
from RattleLanguage.Value use Provenance, int
from RattleMemory.Memory use Memory
from std.List use []
from std.Path use refl, ◌≡◌

abbrev pub signature : Signature
signature = record { parameters = []; result = in_word }

pub main_signature : (shapes : Shapes) → signature_for shapes [] (Ty.int u8) ≡ signature
main_signature _ = refl

abbrev pub after : Core → Core
"""
    source += f"after start = execute Ret 0 0 (execute (MovAbs Rax {result}) 0 0 start)\n"
    source += "\npub returned : (setting : Setting)\n"
    source += "    → setting.program.declarations.target ≡ x86_64\n"
    source += "    → (Describes : Provenance → Type 0) (memory : Memory) (start : Core)\n"
    source += f"    → HasReturned setting signature start (Encodes Describes memory) (int u8 (pos {result}))\n"
    source += "        (load 8 (start.register Rsp) start.bytes) (after start)\n"
    source += "returned setting target Describes memory start = record {\n"
    source += f"  has_result = (holds_int setting.program.declarations target Describes memory u8 (pos {result}) {result}).1 (refl, refl);\n"
    source += "  is_back = (refl, refl);\n  keeps_registers = refl;\n}\n"
    return source


def scalar_cpu_goal(model, *, symbol="checked::main", result=42):
    """Connect the literal instructions to the real pinned x86 CPU step rule.

    Byte/word invariants, the caller CPU state, readable stack and canonical
    return address are explicit semantic premises. No feature-extension premise
    or successful native execution stands in for instruction correctness.
    """
    scalar_abi_goal(result=result)
    raw_instruction_goal(model, symbol=symbol, result=result)
    body = next(item for item in model["symbols"] if item["name"] == symbol)
    source = (Path(__file__).parent / "proofs" / "ScalarCpu.antt").read_text()
    for marker, value in (("PC", body["address"]), ("NEXT", body["address"] + 5),
                          ("END", body["address"] + 6), ("RESULT", result)):
        source = source.replace(f"@{marker}@", str(value))
    return source


def scalar_object_goal(model, *, function_id, symbol="checked::main", result=42):
    """Construct the structural HasBody witness for reified literal code.

    The name/interface remain parameters: an exact decoded MIR/header binding
    must supply them. This candidate object is not an exported compiler object,
    and HasBody alone supplies no IsPiece/source-refinement or load/link proof.
    """
    scalar_body_goal(model, symbol=symbol, result=result)
    if type(function_id) is not int or not 0 <= function_id < 2**64:
        raise BackendError("the function symbol must be an unsigned64 identifier")
    return """from RattleGenerated.Prelude use ThisTarget
mod Object {𝓁} ⦃this_target : ThisTarget⦄ where
from Rattle.artifact_elf.specs.Body {𝓁} use body_bytes, from_literal_elf
from Rattle.artifact_elf.specs.Elf {𝓁} use elf_bytes
from Rattle.base.specs.Text use Bytes, Text
from Rattle.codegen.specs.Internal.Definitions use HasBody
from Rattle.object.specs.Code use Code
from Rattle.object.specs.Object use Definition
from Rattle.object.types use contents-Contents as Forms, symbol-Symbol as Symbols
from native.List use drop, take
from std.List use List, [], ◌∷◌
from std.Logic use inl, inr
from std.Option use none
from std.Path use refl, sym, ◌≡◌

abbrev pub code : Code
code = record { bytes = body_bytes; relocations = [] }

abbrev pub label_code : Code
label_code = record { bytes = []; relocations = [] }

abbrev pub body : Text → Bytes → Definition
body name interface = record {
  declaration = record { symbol = Symbols.Function @ID@; name = name; interface = interface };
  contents = Forms.Code code;
}

abbrev pub label : Text → Bytes → Definition
label name interface = record {
  declaration = record { symbol = Symbols.Thunk @ID@; name = name; interface = interface };
  contents = Forms.Code label_code;
}

abbrev pub definitions : Text → Bytes → List Definition
definitions name interface = [ label name interface, body name interface ]

pub has_body : (name : Text) (interface : Bytes)
    → HasBody @ID@ none code (definitions name interface)
has_body name interface = record {
  body = record {
    it = body name interface;
    is_listed = inr (inl refl);
    has_symbol = refl;
    has_contents = refl;
  };
  label = record {
    it = label name interface;
    code = label_code;
    comes_before = inl (refl, refl);
    has_symbol = refl;
    is_empty = (refl, refl);
  };
}

pub bytes_are_literal : code.bytes ≡ take 6 (drop @OFFSET@ elf_bytes)
bytes_are_literal = sym from_literal_elf
""".replace("@ID@", str(function_id)).replace("@OFFSET@", str(next(
        item["offset"] for item in model["symbols"] if item["name"] == symbol)))


def scalar_fragment_sources(path, *, function_id, symbol="checked::main", result=42):
    """Emit all explicit module inputs for the restricted scalar fragment.

    This is an untrusted source generator, not a checked verdict. The output
    includes the whole ELF, fixed result, real CPU/ABI rules and structural
    candidate object. Runtime, MIR/header, IsPiece and load/link joins remain.
    """
    scalar_abi_goal(result=result)
    model, elf_source = elf_parser_goal(path)
    sources = {
        "Elf.antt": elf_source,
        "Body.antt": scalar_body_goal(model, symbol=symbol, result=result),
        "Raw.antt": raw_instruction_goal(model, symbol=symbol, result=result),
        "Abi.antt": scalar_abi_goal(result=result),
        "Cpu.antt": scalar_cpu_goal(model, symbol=symbol, result=result),
        "Object.antt": scalar_object_goal(model, function_id=function_id, symbol=symbol, result=result),
    }
    sources["Lib.antt"] = (
        "from RattleGenerated.Prelude use ThisTarget\n"
        "mod specs {𝓁} ⦃this_target : ThisTarget⦄ where\n"
        + "".join(f"pub mod {Path(name).stem}\n" for name in sources))
    return model, sources
