"""Untrusted extraction of a bounded PackedFunction literal from compiler MIR.

The scanner supplies candidate offsets and data. It proves neither full-file
read_file nor membership in Program.theorem. The emitted small format.read
roots must be checked independently before using even the candidate header.
"""

from pathlib import Path
import hashlib

from ..encoding import checksum
from .actions import BackendError
from .certificate import _byte_definitions


class _Bytes:
    def __init__(self, data):
        self.data, self.at = data, 0

    def take(self, size):
        if size < 0 or self.at + size > len(self.data):
            raise BackendError("truncated MIR envelope or function span")
        start = self.at
        self.at += size
        return self.data[start:self.at]

    def word(self, size):
        return int.from_bytes(self.take(size), "little")

    def compact(self):
        first = self.word(1)
        if first != 255:
            return first
        value = self.word(4)
        if value < 255:
            raise BackendError("noncanonical MIR compact integer")
        return value

    def packed(self):
        start = self.at
        payload = self.take(self.word(4))
        return start, payload

    def raw(self):
        count = self.compact()
        return (count - 1, self.take(self.word(4))) if count else (0, b"")


def _ty(reader, references=None):
    tag = reader.word(1)
    plain = ("Unit", "Bool", "Usize", "Isize", "RawPointer", "NonNull")
    if tag < len(plain):
        return "Ty." + plain[tag]
    if tag == 6:
        integer = reader.word(1)
        names = ("U8", "U16", "U32", "U64", "U128", "I8", "I16", "I32", "I64", "I128")
        if integer < len(names):
            return "Ty.Int IntTy." + names[integer]
    if tag == 9 and references is not None:
        index = reader.compact()
        if index >= len(references) or references[index]["kind"] != "Named":
            raise BackendError("MIR type does not reference an available named term")
        return f"Ty.Term {index}"
    raise BackendError("restricted MIR header supports only primitive scalar types")


def _types(reader, references=None):
    count, payload = reader.raw()
    items = _Bytes(payload)
    if count > len(payload):
        raise BackendError("MIR type count exceeds its literal span")
    result = [_ty(items, references) for _ in range(count)]
    if items.at != len(payload):
        raise BackendError("MIR type payload has trailing bytes")
    return result


def _term_indices(reader, references):
    count, payload = reader.raw()
    if count > len(payload):
        raise BackendError("MIR term argument count exceeds its literal span")
    args = _Bytes(payload)
    indices = [args.compact() for _ in range(count)]
    if args.at != len(payload) or any(i >= len(references) or references[i]["kind"] == "Impl" for i in indices):
        raise BackendError("invalid MIR term arguments or unresolved reference")
    return indices


def _terms(reader, references=None):
    count, payload = reader.raw()
    terms = _Bytes(payload)
    if count > len(payload):
        raise BackendError("MIR term count exceeds its literal span")
    result = []
    for _ in range(count):
        tag = terms.word(1)
        if tag == 0:
            ty = _ty(terms, references)
            result.append("Term.«Type» (" + ty + ")")
            if references is not None:
                references.append({"kind": "Type", "type": ty})
        elif references is not None and tag in (4, 8):
            kind = "Named" if tag == 4 else "Impl"
            identifier = terms.word(8)
            indices = _term_indices(terms, references)
            references.append({"kind": kind, "id": identifier, "arguments": indices})
            result.append(f"Term.{kind} {identifier} {indices}")
        else:
            raise BackendError("unsupported MIR term for the selected reader")
    if terms.at != len(payload):
        raise BackendError("MIR term payload has trailing bytes")
    return result


def reify_mir_function(path, *, function_id, max_span=65536):
    """Find a candidate Named<PackedFunction>; offsets/membership are unproved.

    The outer lists follow pinned codegen.Formats.Unit and UnitNamed. Bodies
    stay opaque literals. Only zero-parameter primitive scalar headers with
    primitive Type terms and Start entry are supported.
    """
    return _reify(path, function_id, max_span, None)


def reify_mir_header(path, *, function_id, max_span=65536):
    """Read a literal function with named terms and implementation references.

    This opt-in reader follows the same bounded envelope and Start-entry rules
    as the scalar reader. Term identifiers are recorded with their candidate declaration spans. No layout,
    calling convention, resolution or Program membership follows from them.
    """
    references = []
    candidate = _reify(path, function_id, max_span, references)
    return {**candidate, "term_references": references, "abi": "unresolved"}


def _items(reader, crates):
    for crate in range(crates):
        for kind in ("function", "declaration"):
            count = reader.compact()
            if count > (len(reader.data) - reader.at) // 13:
                raise BackendError("MIR item count exceeds envelope bytes")
            for index in range(count):
                named_at = reader.at
                id_ = reader.word(8)
                name_bytes = reader.take(reader.compact())
                try:
                    name = name_bytes.decode("utf-8")
                except UnicodeDecodeError as error:
                    raise BackendError("MIR name is not UTF8") from error
                item_at, payload = reader.packed()
                yield kind, crate, index, id_, name, name_bytes, named_at, item_at, payload


def mir_envelope(path):
    """Index the complete verified CLI file without unfolding packed bodies.

    Mirrors Compiling.mir_file at the pinned Rattle revision. The hints are
    a Rope, so even a very large zero suffix costs only one integer here.
    This does not establish the reference Grammar or Program equalities.
    """
    data = Path(path).read_bytes()
    if len(data) < 8 or checksum(data[:-8]) != data[-8:]:
        raise BackendError("MIR file checksum differs")
    reader = _Bytes(data[:-8])
    depth, main, count = reader.word(4), reader.word(8), reader.compact()
    if not count or count > (len(reader.data) - reader.at) // 2:
        raise BackendError("invalid MIR crate count")
    crates = []
    entries = []
    for kind, crate, index, identifier, name, _, start, item, _ in _items(reader, count):
        while len(crates) <= crate:
            crates.append({"functions": [], "declarations": []})
        record = {"id": identifier, "name": name, "named_offset": start,
                  "named_size": reader.at - start, "item_offset": item,
                  "named_sha256": hashlib.sha256(data[start:reader.at]).hexdigest()}
        crates[crate][kind + "s"].append(record)
        if kind == "function" and identifier == main:
            entries.append({"crate": crate, "index": index})
    if len(entries) != 1:
        raise BackendError("MIR main does not identify exactly one function")
    crates.extend({"functions": [], "declarations": []} for _ in range(count - len(crates)))
    runs = []
    length = 0
    run_count = reader.compact()
    if run_count > (len(reader.data) - reader.at) // 16:
        raise BackendError("MIR hint run count exceeds envelope bytes")
    for _ in range(run_count):
        size = reader.word(8)
        offset = reader.at
        literal = reader.take(size)
        zeros = reader.word(8)
        length += size + zeros
        if length >= 1 << 64:
            raise BackendError("MIR hint rope length exceeds u64")
        runs.append({"offset": offset, "size": size, "sha256": hashlib.sha256(literal).hexdigest(),
                     "zeros": zeros})
    if reader.at != len(reader.data):
        raise BackendError("trailing MIR bytes before checksum")
    return {"sha256": hashlib.sha256(data).hexdigest(), "size": len(data),
            "max_type_depth": depth, "main": main, "entry": entries[0], "crates": crates,
            "hint_runs": runs, "hint_length": length, "outcome": "unproved",
            "scope": "complete file framing only; packed shapes and Program membership unchecked"}


def _term_declarations(data, start, crates, references, max_span):
    requested = {term["id"] for term in references if "id" in term}
    found = {}
    if requested:
        reader = _Bytes(data)
        reader.at = start
        for item in _items(reader, crates):
            kind, crate, index, identifier, name, _, offset, _, _ = item
            if kind != "declaration" or identifier not in requested:
                continue
            if identifier in found or reader.at - offset > max_span:
                raise BackendError("ambiguous or oversized MIR term declaration")
            found[identifier] = {"id": identifier, "crate": crate, "index": index, "name": name,
                                 "named_offset": offset, "named_size": reader.at - offset,
                                 "named_sha256": hashlib.sha256(data[offset:reader.at]).hexdigest()}
    return [found[i] for i in sorted(found)], sorted(requested - found.keys())


def _reify(path, function_id, max_span, references):
    if type(function_id) is not int or not 0 <= function_id < 2**64:
        raise BackendError("the selected function identifier must be unsigned64")
    if type(max_span) is not int or not 0 < max_span <= 65536:
        raise BackendError("the bounded function span limit is at most64KiB")
    path = Path(path).resolve(strict=True)
    data = path.read_bytes()
    reader = _Bytes(data)
    depth = reader.word(4)
    main = reader.word(8)
    crates = reader.compact()
    if crates > len(data):
        raise BackendError("MIR crate count exceeds literal input")
    matches = []
    start = reader.at
    for item in _items(reader, crates):
        kind, crate, index, id_, name, name_bytes, named_at, item_at, payload = item
        if kind == "function" and id_ == function_id:
            if reader.at - named_at > max_span:
                raise BackendError("selected Named<PackedFunction> exceeds64KiB limit")
            matches.append(dict(crate=crate, index=index, id=id_, name=name,
                name_bytes=list(name_bytes), named_offset=named_at,
                named_bytes=list(data[named_at:reader.at]), item_offset=item_at,
                item_bytes=list(data[item_at:reader.at]), payload=payload))
    if len(matches) != 1:
        raise BackendError("expected one unique selected MIR function identifier")
    candidate = matches[0]
    function = _Bytes(candidate.pop("payload"))
    parameters = function.compact()
    if parameters:
        raise BackendError("restricted MIR header requires zero generic parameters")
    terms = _terms(function, references)
    arguments = _types(function, references)
    result = _ty(function, references)
    signature_end = function.at
    variables = _types(function, references)
    if function.word(1) != 0:
        raise BackendError("restricted MIR header requires Start entry")
    body_count, body_bytes = function.raw()
    if body_count == 0 and body_bytes:
        raise BackendError("empty MIR body count has non-empty bytes")
    if function.at != len(function.data):
        raise BackendError("selected function span has trailing bytes")
    # Native codegen::without_body preserves exactly this signature prefix,
    # followed by empty variables, Start entry and empty body. This is a new
    # canonical candidate interface, not a claimed exported compiler object.
    header = function.data[:signature_end] + b"\x00\x00\x00"
    interface = len(header).to_bytes(4, "little") + header
    candidate.update(file=str(path), sha256=hashlib.sha256(data).hexdigest(), file_bytes=len(data),
        max_type_depth=depth, envelope_main=main, envelope_main_bytes=list(data[4:12]),
        crate_count=crates, generic_parameter_count=parameters, terms=terms,
        arguments=arguments, result=result, variables=variables,
        body_count=body_count, body_bytes=list(body_bytes), interface_bytes=list(interface),
        status="unproved", scope="candidate selected span; no whole MIR/Program membership or emitted-object proof")
    if references is not None:
        declarations, missing = _term_declarations(data, start, crates, references, max_span)
        candidate.update(term_declarations=declarations, missing_term_declarations=missing)
    return candidate



# Explicit normalization of the pinned reference decoder; no proof or axiom
# declaration is unfolded into an assumption.
_DECODER_UNFOLD = " ".join(
    module + "." + name
    for module, names in (
        ("Rattle.encoding.specs.Format", "return fail ◌>>=◌"),
        ("Rattle.encoding.specs.Primitives", "raw_bytes little_endian compact byte_string long_byte_string short_byte_string text one_of repeat list_of"),
        ("Rattle.mir.specs.Internal.Parser", "return ◌>>=◌ take_bytes byte four_bytes u32 u64 counted_bytes one_of u128 i64 option pair raw items list"),
        ("Rattle.mir.specs.Internal.Shape", "end both one_of has_u32 has_counted has_raw bool u32 u64 u128 i64 counted_bytes option inner single accepts_all list"),
        ("Rattle.mir.specs.Internal.Shapes", "int_ty format ty term mode rounding unary_op binary_op wide_op bulk_op ordering intrinsic operand projection place generic_arg function_ref rvalue mask vector_op abort_kind arm statement constant generics entry function repr type_definition method impl_constant impl thread_local static declaration"),
        ("Rattle.mir.specs.Internal.Grammar", "int_ty format ty term mode rounding unary_op binary_op wide_op bulk_op ordering intrinsic operand projection place generic_arg function_ref rvalue mask vector_op abort_kind arm statement constant generics entry function repr type_definition method impl_constant impl thread_local static declaration"),
        ("Rattle.mir.specs.Internal.Sound", "is_sound owed_of"),
    )
    for name in names.split())


def _mir_function_goal(candidate, module_name, *, scalar_bridge=True):
    """Literal formats shared by the caller and callee goals."""
    for field in ("named_bytes", "item_bytes", "name_bytes", "envelope_main_bytes",
                  "interface_bytes", "body_bytes"):
        raw = candidate.get(field)
        if (type(raw) is not list or len(raw) > 65536
                or any(type(v) is not int or not 0 <= v < 256 for v in raw)):
            raise BackendError("literal interface inputs must be bounded byte lists (at most 64KiB per span)")
    for field, limit in (("id", 2**64), ("body_count", 2**32), ("generic_parameter_count", 2**32)):
        value = candidate.get(field, 0 if field == "generic_parameter_count" else None)
        if type(value) is not int or not 0 <= value < limit:
            raise BackendError("invalid candidate integer field: " + field)
    def items(values):
        return "[ " + ", ".join(values) + " ]" if values else "[]"
    text = """from RattleGenerated.Prelude use ThisTarget
mod Interface {𝓁} ⦃this_target : ThisTarget⦄ where
from Prim.Native.Nat use ℕ
"""
    if scalar_bridge:
        text += """from Rattle.artifact_elf.specs.Object {𝓁} use code, definitions, has_body
from Rattle.artifact_elf.specs.Abi {𝓁} use signature
"""
    else:
        text += "from Rattle.encoding.specs.File use read_file\n"
    text += """from Rattle.codegen.specs.Formats.UnitNamed use format as named_format
from Rattle.codegen.specs.Internal.Definitions use HasBody
from Rattle.codegen.types use unit-Named as Named
from Rattle.encoding.specs.Formats.ItemItemId use format as id_format
from Rattle.mir.specs.Formats.PackedPackedFunction use format
from Rattle.mir.specs.Types.Items.ItemFunction use Function
from Rattle.mir.specs.Items use function_of
from Rattle.x64_refinement.specs.Internal.Frame use Shapes, signature_for
from Rattle.mir.types use ty-Ty as Ty, ty-IntTy as IntTy, item-Entry as Entry
from std.List use List, [], ◌∷◌, ◌++◌
from std.Option use none, some
from std.Path use refl, ◌≡◌

"""
    if candidate.get("terms"):
        text = text.replace("item-Entry as Entry\n", "item-Entry as Entry, ty-Term as Term\n")
    for field in ["named_bytes", "item_bytes", "name_bytes", "envelope_main_bytes", "interface_bytes", "body_bytes"]:
        text += _byte_definitions(field, bytes(candidate[field])) + "\n"
    text += "abbrev pub selected : Function\nselected = record {\n"
    text += ("  generics = record { parameter_count = "
             + str(candidate.get("generic_parameter_count", 0))
             + "; terms = " + items(candidate.get("terms", [])) + " };\n")
    text += f"  parameters = {items(candidate['arguments'])}; result = {candidate['result']};\n"
    text += f"  variables = {items(candidate['variables'])}; entry = Entry.Start;\n"
    text += f"  body = record {{ count = {candidate['body_count']}; bytes = body_bytes }};\n}}\n"
    text += "\nabbrev pub named : Named Function\nnamed = record {\n"
    text += f"  id = {candidate['id']}; name = name_bytes; item = selected;\n}}\n"
    text += "\nabbrev pub header : Function\nheader = record selected {\n"
    text += "  variables = []; entry = Entry.Start; body = record { count = 0; bytes = [] };\n}\n"
    text += f"\npub item_decodes : format.read item_bytes ≡ some (selected, [])\nunfolding {_DECODER_UNFOLD}\nitem_decodes = refl\n"
    text += f"\npub named_decodes : (named_format format).read named_bytes ≡ some (named, [])\nunfolding {_DECODER_UNFOLD}\nnamed_decodes = refl\n"
    text += f"\npub interface_decodes : format.read interface_bytes ≡ some (header, [])\nunfolding {_DECODER_UNFOLD}\ninterface_decodes = refl\n"
    return text.replace("mod Interface ", "mod " + module_name + " ")


def mir_interface_goal(candidate, *, expected_id, expected_result="Ty.Int IntTy.U8"):
    """Emit literal named-function decode and canonical-interface equality.

    Both expected identity and result are independent of the candidate. The
    current selected main bridge expects no arguments and unsigned8 result.
    The global main bytes and local named bytes are independent literals;
    their location/membership in the full MIR is a separate mandatory proof.
    """
    if type(expected_id) is not int or not 0 <= expected_id < 2**64:
        raise BackendError("expected main identifier must be unsigned64")
    if expected_result != "Ty.Int IntTy.U8":
        raise BackendError("the selected main interface requires unsigned8")
    text = _mir_function_goal(candidate, "Interface")
    text += f"\npub selected_identity : named.id ≡ {expected_id}\nselected_identity = refl\n"
    text += f"\npub envelope_main_identity : id_format.read envelope_main_bytes ≡ some ({expected_id}, [])\nunfolding {_DECODER_UNFOLD}\nenvelope_main_identity = refl\n"
    text += "\npub selected_parameters : selected.parameters ≡ []\nselected_parameters = refl\n"
    text += f"\npub selected_result : selected.result ≡ {expected_result}\nselected_result = refl\n"
    text += f"\npub has_selected_header : HasBody {expected_id} none code (definitions name_bytes interface_bytes)\nhas_selected_header = has_body name_bytes interface_bytes\n"
    text += "\npub header_abi : (shapes : Shapes)\n    → signature_for shapes (function_of header).parameters (function_of header).result ≡ signature\nheader_abi shapes = refl\n"
    return text


_BODY_UNFOLD = _DECODER_UNFOLD + " " + " ".join(
    "Rattle.mir.specs.Internal.Nesting." + name
    for name in ("nested", "nested_within", "fold_with")) + " Rattle.mir.specs.Bodies.body_of"


def scalar_call_sources(caller, callee, *, caller_id, callee_id, arithmetic_id,
                        argument, increment):
    """Emit checked-body candidates for the restricted scalar caller/callee.

    Expected IDs and unsigned32 operands are independent of the literal
    candidates. This checks the caller's call/remainder/cast/return and the
    callee's call/return. It does not establish the arithmetic helper's meaning,
    Program membership, inlining, simulation, or compiler preservation.
    Add the returned modules to the scalar_fragment_sources carrier explicitly.
    """
    for name, value, width in (("caller_id", caller_id, 64),
                               ("callee_id", callee_id, 64),
                               ("arithmetic_id", arithmetic_id, 64),
                               ("argument", argument, 32),
                               ("increment", increment, 32)):
        if type(value) is not int or not 0 <= value < 2**width:
            raise BackendError(name + " must be unsigned" + str(width))
    sources = {"Interface.antt": mir_interface_goal(caller, expected_id=caller_id)}
    text = _mir_function_goal(callee, "Callee")
    text += f"\npub selected_identity : named.id ≡ {callee_id}\nselected_identity = refl\n"
    sources["Callee.antt"] = text
    text = """from RattleGenerated.Prelude use ThisTarget
mod Semantic {𝓁} ⦃this_target : ThisTarget⦄ where
from Rattle.artifact_elf.specs.Interface {𝓁} use selected as caller
from Rattle.artifact_elf.specs.Callee {𝓁} use selected as callee
from Rattle.mir.specs.Items use function_of
from RattleLanguage.Syntax use
    Body, assign, binary, call, cast, constant, copy, function, int, rem, return,
    skip, strict, u32, u8, ◌⨾◌
from std.List use [], ◌∷◌
from std.Path use refl, ◌≡◌

"""
    expected_caller = f"""(call 1 (function {callee_id} []) [ constant (int u32) {argument} ]
      ⨾ assign 3 (binary (rem strict) (int u32) (copy 1) (constant (int u32) 256))
      ⨾ assign 2 (cast (int u32) (int u8) (copy 3))
      ⨾ return (copy 2) ⨾ skip)"""
    expected_callee = f"""(call 2 (function {arithmetic_id} []) [ copy 0, constant (int u32) {increment} ]
      ⨾ return (copy 2) ⨾ skip)"""
    for name, expected in (("caller", expected_caller), ("callee", expected_callee)):
        text += f"abbrev pub expected_{name} : Body\nexpected_{name} = {expected}\n\n"
        text += f"pub {name}_body : (function_of {name}).body ≡ expected_{name}\n"
        text += f"unfolding {_BODY_UNFOLD}\n{name}_body = refl\n\n"
    sources["Semantic.antt"] = text
    return sources


def scalar_arithmetic_goal(candidate, *, expected_id):
    """Emit literal header/body goals for the restricted unsigned32 helper.

    The pinned decoder must validate the candidate and its retained type terms.
    This is neither a Program lookup nor an optimization/simulation theorem.
    """
    if type(expected_id) is not int or not 0 <= expected_id < 2**64:
        raise BackendError("expected helper identifier must be unsigned64")
    text = _mir_function_goal(candidate, "Arithmetic")
    imports = """from RattleLanguage.Syntax use
    Body, add, assign, binary, copy, int, return, skip, type_term, u32, wrapping, ◌⨾◌
"""
    text = text.replace("from std.Path use refl, ◌≡◌\n", imports + "from std.Path use refl, ◌≡◌\n")
    text += f"pub selected_identity : named.id ≡ {expected_id}\nselected_identity = refl\n\n"
    for name, left, right in (
            ("parameter_count", "(function_of selected).generics.parameter_count", "0"),
            ("header_terms", "(function_of selected).generics.terms", "[ type_term (int u32) ]"),
            ("parameters", "(function_of selected).parameters", "[ int u32, int u32 ]"),
            ("result", "(function_of selected).result", "int u32")):
        text += f"pub {name} : {left} ≡ {right}\n{name} = refl\n\n"
    text += """abbrev pub expected_body : Body
expected_body =
    assign 2 (binary (add wrapping) (int u32) (copy 0) (copy 1))
    ⨾ return (copy 2) ⨾ skip

pub body : (function_of selected).body ≡ expected_body
"""
    text += f"unfolding {_BODY_UNFOLD}\nbody = refl\n"
    return text
