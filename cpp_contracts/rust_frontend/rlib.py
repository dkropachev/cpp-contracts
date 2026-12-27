"""Bind optimized rustc partitions to ELF64 objects from the same Cargo build."""

from hashlib import sha256
from pathlib import Path
import re

from ..executable.target_x86_64 import X86_64_BASELINE_FEATURES, parse_elf64_object_bytes


def members(data, *, name_offsets=None):
    """Read regular GNU ar. Reject thin archives, aliases and malformed offsets."""
    if not data.startswith(b"!<arch>\n"):
        raise ValueError("expected an ordinary rustc rlib")
    pos, names, files = 8, {}, {}
    while pos < len(data):
        header = data[pos:pos+60]
        if len(header) != 60 or header[-2:] != b"`\n":
            raise ValueError("invalid rlib member header")
        start = pos + 60
        length = int(header[48:58])
        end = start + length
        pos = end + length % 2
        if length < 0 or pos > len(data) or data[end:pos] != (b"\n" if length % 2 else b""):
            raise ValueError("invalid rlib member length")
        name = header[:16].rstrip()
        if name == b"/":
            continue
        if name == b"//":
            if names:
                raise ValueError("duplicate rlib string table")
            for m in re.finditer(rb"([^/\n]+)/\n", data[start:end]):
                names[m.start()] = m.group(1)
                if name_offsets is not None:
                    name_offsets[m.group(1)] = start + m.start()
            continue
        if name.startswith(b"/"):
            name = names[int(name[1:])]
        elif name.endswith(b"/"):
            name = name[:-1]
        key = name.decode("ascii")
        if not key or "/" in key or key in files:
            raise ValueError("unsupported or duplicate rlib member")
        files[key] = (start, end)
    return files


def workspace_archive_digest(data):
    """Bind all bytes except rustc's per-build suffix on paired codegen-unit names."""
    names = {}
    files = members(data, name_offsets=names)
    if "lib.rmeta-link" not in files:
        return sha256(data).hexdigest()
    start, end = files["lib.rmeta-link"]
    edits = []
    suffixes = set()
    for name, position in names.items():
        match = re.fullmatch(rb"[A-Za-z0-9_]+-[0-9a-f]{16}[.][a-z0-9]{25}[.]([a-z0-9]{7})[.]rcgu[.]o", name)
        if not match or name.decode("ascii") not in files:
            continue
        # Only pair a complete GNU long name with its length-prefixed
        # metadata entry. Never rewrite text in an ELF object or an index.
        if len(name) > 127:
            continue
        reference = bytes([len(name)]) + name
        offset = data.find(reference, start, end)
        if offset < 0 or data.find(reference, offset + 1, end) >= 0:
            continue
        suffixes.add(match.group(1))
        edits.extend((position + match.start(1), offset + 1 + match.start(1)))
    if len(suffixes) != 1:
        return sha256(data).hexdigest()
    result = bytearray(data)
    for offset in edits:
        result[offset:offset+7] = b"_______"
    return sha256(result).hexdigest()


def _target(emitted, obj):
    # rustc follows the attribute reference with personality, !dbg or
    # !guid. Require a concrete CPU on this exact definition.
    head = emitted["body"].splitlines()[0]
    group, = re.findall(r" unnamed_addr #(\d+)\b", head)
    attrs, = re.findall(rf"^attributes #{group} = (.*)$", emitted["context"], re.M)
    if (re.findall(r'"target-cpu"="([^"]+)"', attrs) != ["x86-64"]
            or '"target-features"' in attrs or obj.gnu_property_features or obj.gnu_isa_needed):
        raise ValueError("expected baseline x86-64 CPU and features")
    return sorted(X86_64_BASELINE_FEATURES)


def observe_objects(raw, paths, target, since, archive_log=None):
    """Use the actual library selected by rustc's --out-dir and extra-filename."""
    args = raw["rustc_args"]
    out, = [Path(args[i+1]) for i, arg in enumerate(args) if arg == "--out-dir"]
    extra, = [arg.split("=", 1)[1] for arg in args if arg.startswith("extra-filename=")]
    prefix = raw["crate_name"] + extra
    archive = out / f"lib{prefix}.rlib"
    if (not archive.resolve().is_relative_to(target) or archive.is_symlink() or not archive.is_file()
            or archive.stat().st_mtime_ns < since or any(Path(p).parent != out for p in paths)):
        raise ValueError("missing, stale or mismatched rustc archive")
    data = archive.read_bytes()
    files = members(data)
    cache, selected = {}, {}
    for f in raw["functions"]:
        trees = f.get("preservation")
        if not trees:
            continue
        sources = dict(zip(trees["partitions"], paths, strict=True))
        for emitted in trees["llvm"]:
            unit, symbol = emitted["unit"], emitted["symbol"]
            member, = [key for key in files if re.fullmatch(
                re.escape(prefix + "." + unit) + r"(?:\.[a-z0-9]+)?\.rcgu\.o", key)]
            expected = prefix + ".ll" if len(sources) == 1 else member[:-1] + "ll"
            if Path(sources[unit]).name != expected:
                raise ValueError("LLVM and object partition mismatch")
            start, end = files[member]
            if member not in cache:
                cache[member] = parse_elf64_object_bytes(data[start:end], file_path=member)
            obj = cache[member]
            selected[member] = dict(unit=unit, offset=start, size=end-start, object_sha256=obj.object_sha256)
            fn = obj.get_function(symbol)
            if (fn.section_name != ".text." + symbol or fn.offset_in_section
                    or obj.sections[fn.section_index].sh_size != fn.size):
                raise ValueError("expected one complete function per Rust text section")
            # Incremental rustc changes the temporary suffix between
            # rebuilds. Bind the exact member bytes, CGU and location.
            # The archive and unrelated members are outside this proof.
            emitted["object"] = dict(
                archive=archive.name, offset=start,
                object_sha256=obj.object_sha256, size=end-start, unit=unit, cpu="x86-64",
                features=_target(emitted, obj), function=fn.to_dict(), text=fn.raw_bytes.hex(),
            )

    if archive_log is not None:
        archive_log.append(dict(archive=archive.name, sha256=sha256(data).hexdigest(), members=selected))
