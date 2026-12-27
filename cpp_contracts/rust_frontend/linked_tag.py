"""Bind one closed, immutable enum predicate to its loaded Linux x86-64 entry."""

from hashlib import sha256
from pathlib import Path

from ..executable.target_x86_64 import parse_elf64_object_bytes
from ..shared import scalar
from ..shared.schema import canonical_digest
from .coverage import DependencyGraph
from .rlib import members
from .static_link import require


def predicate(profile, name):
    """There must be a unique emitted copy with no further call or drop obligations."""
    key, = [k for k, d in profile["definitions"].items() if d["name"] == name]
    definition = profile["definitions"][key]
    instance, = [k for k, i in profile["instances"].items() if i["definition"] == key]
    item = profile["instances"][instance]
    graph = DependencyGraph(profile)
    require(key in graph.roots and graph.closure([key]) == {key, instance}
            and not graph.boundaries[key] and not graph.boundaries[instance]
            and item["unit"] == definition["unit"] and item["kind"] == "function"
            and not definition["uses"] and not item["uses"] and not definition["ffi"]
            and not definition["foreign"] and definition["abi"] == "Rust",
            "expected one closed public Rust function")
    unit = definition["scalar_unit"]
    scalar.check_unit_supported(unit)
    inv = profile["invocations"][item["unit"]]
    receipt = unit["source_receipt"]
    param, = unit["parameters"]
    projection, = receipt["parameter_projections"]
    binding, = projection["bindings"]
    require(receipt["def_hash"] == key and receipt["profile_name"] == profile["id"]
            and receipt["rustc_args_sha256"] == canonical_digest(inv["rustc_args"])
            and receipt["features"] == inv["features"] and receipt["crate_name"] == inv["crate_name"]
            and unit["contract"]["contract_fingerprint"] == definition["annotation"]
            and unit["qualified_name"] == name and unit["result_type"]["kind"] == "bool"
            and param["type"]["source_type"] == "u16" and not receipt["mutable_parameters"]
            and projection["shared"] and not projection["exclusive"] and not projection["record"]
            and binding["parameter"] == param["id"] and binding["name"] == param["name"]
            and not unit["contract"]["raw_clauses"]["requires"] and projection["variants"]
            and all(v["payload_index"] is None and 0 <= v["tag"] < 65536 for v in projection["variants"]),
            "expected an unrestricted predicate on a shared fieldless u16 enum")
    return key, instance, item, unit, inv


def provider(profile, name, target):
    """Locate the provider in precisely the archive emitted by this rustc invocation."""
    _, _, item, _, inv = predicate(profile, name)
    args = inv["rustc_args"]
    out, = [args[i + 1] for i, a in enumerate(args) if a == "--out-dir"]
    suffix, = [arg.removeprefix("extra-filename=") for arg in args if arg.startswith("extra-filename=")]
    archive = target / out.removeprefix("<target>/") / f"lib{inv['crate_name']}{suffix}.rlib"
    require(out.startswith("<target>/") and archive.resolve().is_relative_to(target.resolve())
            and not archive.is_symlink(), "foreign Cargo target")
    data = archive.read_bytes()
    symbol = item["symbol"]
    section = ".text." + symbol
    found = []
    for member, (start, end) in members(data).items():
        if member.endswith(".o") and data.find(section.encode() + b"\0", start, end) != -1:
            obj = parse_elf64_object_bytes(data[start:end], file_path=member)
            if symbol in obj.functions:
                fn = obj.get_function(symbol)
                require(fn.section_name == section and not fn.relocations and not fn.offset_in_section
                        and fn.size == obj.sections[fn.section_index].sh_size and fn.binding == "GLOBAL"
                        and not obj.gnu_property_features and not obj.gnu_isa_needed, "open tag predicate")
                found.append(dict(archive=archive.name, archive_sha256=sha256(data).hexdigest(), offset=start,
                                  object_sha256=obj.object_sha256, function=fn.to_dict(), text=fn.raw_bytes.hex()))
    record, = found
    return record


def decode(code, profile):
    """Translate every instruction including the branch targets, red-zone accesses and ret.

    Input is the zero-extended 16-bit tag at RDI. Output is AL. Arithmetic
    immediates are signed bytes. RDI points outside the private red zone.
    """
    require(code[:3] == bytes.fromhex("0fb707"), "expected movzwl (%rdi),%eax")
    if profile == "dev":
        # add imm8,eax ; sub imm8,ax ; jb true ; jmp false. Each
        # arm stores a byte at rsp-1. The common suffix reads it and masks AL.
        require(len(code) == 33 and code[3:5] == bytes.fromhex("83c0")
                and code[6:9] == bytes.fromhex("6683e8")
                and code[10:18] == bytes.fromhex("7209eb00c64424ff")
                and code[19:25] == bytes.fromhex("eb05c64424ff")
                and code[26:] == bytes.fromhex("8a4424ff2401c3"), "unsupported dev predicate CFG")
        bias = int.from_bytes(code[5:6], signed=True) % 65536
        threshold = int.from_bytes(code[9:10], signed=True) % 65536
        return f"cond (ltb ((tag + {bias}) % 65536) {threshold}) {code[25] & 1} {code[18] & 1}"
    # and imm8,eax ; cmp imm8,ax ; sete al
    require(profile == "release" and len(code) == 14 and code[3:5] == bytes.fromhex("83e0")
            and code[6:9] == bytes.fromhex("6683f8") and code[10:] == bytes.fromhex("0f94c0c3"),
            "unsupported release predicate CFG")
    mask = int.from_bytes(code[5:6], signed=True) % 65536
    expected = int.from_bytes(code[9:10], signed=True) % 65536
    return f"cond (eqb (bit_and tag {mask}) {expected}) 1 0"


def loaded(directory, profile, runtime, record):
    """Check the final file/segment offset and the bytes at the invoked function pointer."""
    digest, = [v for path, v in runtime["inputs"]["files"].items() if Path(path).name == record["archive"]]
    require(digest == record["archive_sha256"] and runtime["event_records"] == canonical_digest({"tag": record}),
            "different selected provider")
    placement = runtime["placements"]["tag"]
    start, size = placement["address"], placement["length"]
    segment, = [s for s in runtime["elf"]["segments"] if s["type"] == 1
                and s["virtual_address"] <= start < s["virtual_address"] + s["memory_size"]]
    pos = start - segment["virtual_address"]
    offset = segment["offset"] + pos
    code = bytes.fromhex(record["text"])
    observation, = [line for line in (directory / "observations.txt").read_text().splitlines()
                    if line.startswith("serial ")]
    require(segment["flags"] == 5 and pos + size <= segment["file_size"]
            and size == len(code) and not placement["patches"]
            and observation == f"serial {offset} {code.hex()}", "different loaded predicate")
    return dict(file_offset=offset, address=start, text=code.hex(), expression=decode(code, profile))
