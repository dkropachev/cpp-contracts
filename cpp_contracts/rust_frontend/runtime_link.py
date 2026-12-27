"""Inventory a pinned Linux Rust dynamic link. Never issue a whole-program proof."""

from hashlib import file_digest
import json
from pathlib import Path
import re
import struct
import subprocess
import tarfile

from ..executable.composition.elf import inspect_elf, inspect_elf_boundaries
from ..executable.target_x86_64 import parse_elf64_object_bytes
from ..shared.schema import canonical_digest
from .rlib import members
from .static_link import require, tool_paths

RUN_ENV = {"LD_BIND_NOW": "1", "LD_DEBUG": "bindings"}
OPEN = {
    "entry": "Loader, startup objects, libc entry, Rust lang_start, TLS, unwind and process termination.",
    "providers": "All static and dynamic providers, versions, interposition, relocations and ABI refinements.",
    "allocation": "Rust global allocator shim, libc allocation and deallocation including exhaustion.",
    "runtime": "Tokio task dispatch, timers, wake delivery, cancellation and OS I/O progress.",
    "request": "Reachability, control flow and composition of the request with every linked dependency.",
}


def _digest(path):
    with path.open("rb") as stream:
        return file_digest(stream, "sha256").hexdigest()


def build(directory, source, target, *, profile="dev", extern=()):
    """Use the existing Cargo build. The pinned rustc needs both metadata and code."""
    directory.mkdir(parents=True)
    out = target.resolve() / {"dev": "debug", "release": "release"}[profile] / "build"
    tools = tool_paths()
    command = [str(tools["rustc"]), "--edition=2024", "--crate-name=session"]
    if profile == "release":
        command += ["-O"]
    for crate in ("scylla", "tokio", *extern):
        archive, = out.glob(f"*/*/out/lib{crate}-*.rlib")
        for path in (archive, archive.with_suffix(".rmeta")):
            command += ["--extern", f"{crate}={path}"]
    command.extend(f"-Ldependency={p}" for p in sorted(out.glob("*/*/out")))
    command.extend(["-C", "link-arg=-Wl,--no-relax,--emit-relocs,--reproduce=link.tar,-Map=link.map",
                    "session.rs", "-o", "session"])
    (directory / "session.rs").write_bytes(source.read_bytes())
    (directory / "command.json").write_text(json.dumps(command) + "\n")
    subprocess.run(command, cwd=directory, timeout=300, check=True)
    return command


def _inputs(directory, records):
    """LLD records the actual ordered response file, scripts and all linker inputs."""
    archive, = {record["archive"] for record in records.values()}
    files = {}
    with tarfile.open(directory / "link.tar", "r:") as bundle:
        for item in bundle:
            require(item.isfile() and item.name not in files, "unexpected LLD input")
            with bundle.extractfile(item) as stream:
                files[item.name] = file_digest(stream, "sha256").hexdigest()
        version = bundle.extractfile("link/version.txt").read().decode().strip()
        require(version and subprocess.check_output(
            [tool_paths()["lld"], "-flavor", "gnu", "--version"], text=True).startswith(version),
            "different LLD toolchain")
        options = bundle.extractfile("link/response.txt").read().decode().splitlines()
        path, = [p for p in files if p.endswith("/" + archive)]
        require(options.count(path.removeprefix("link/")) == 1 and "--no-relax" in options
                and "--emit-relocs" in options, "missing archive, relax or relocation evidence")
        raw = bundle.extractfile(path).read()
    names = {Path(p).name for p in files}
    require({"Scrt1.o", "crti.o", "crtbeginS.o", "crtendS.o", "crtn.o"} <= names and all(
        any(n.startswith("lib" + crate + "-") and n.endswith(".rlib") for n in names)
        for crate in ("std", "alloc", "tokio", "core")), "incomplete startup or Rust runtime")
    selected = {}
    index = members(raw)
    objects = {}
    for role, r in records.items():
        member, = [key for key, (start, _) in index.items() if start == r["offset"]]
        start, end = index[member]
        if member not in objects:
            objects[member] = parse_elf64_object_bytes(raw[start:end], file_path=member)
        obj = objects[member]
        fn = obj.get_function(r["function"]["name"])
        require(obj.object_sha256 == r["object_sha256"] and fn.to_dict() == r["function"]
                and fn.raw_bytes.hex() == r["text"], "different event object")
        selected[role] = f"{archive}({member}):(.text.{r['function']['name']})"
    return dict(version=version, options=options, files=files), selected


def _table(data):
    shoff, = struct.unpack_from("<Q", data, 40)
    size, count, strings = struct.unpack_from("<HHH", data, 58)
    require(size == 64 and 0 < strings < count and shoff + size*count <= len(data), "wrong ELF sections")
    headers = [struct.unpack_from("<IIQQQQIIQQ", data, shoff + size*i) for i in range(count)]

    def name(table, pos):
        return table[pos:table.index(b"\x00", pos)].decode()

    def body(i):
        offset, length = headers[i][4:6]
        require(offset + length <= len(data), "truncated section")
        return data[offset:offset+length]

    table = body(strings)
    sections = {name(table, h[0]): i for i, h in enumerate(headers)}
    require(len(sections) == count, "ambiguous ELF sections")
    symbols = sections[".symtab"]
    text = sections[".text"]
    strings = body(headers[symbols][6])
    names = [(name(strings, n), section, value, length)
             for n, _, _, section, value, length in struct.iter_unpack("<IBBHQQ", body(symbols))]
    rel = sections[".rela.text"]
    require(headers[rel][6:8] == (symbols, text), "missing text relocations")
    references = {place: (info & 0xffffffff, names[info >> 32], addend)
                  for place, info, addend in struct.iter_unpack("<QQq", body(rel))}
    got = {place: addend for place, info, addend in struct.iter_unpack("<QQq", body(sections[".rela.dyn"]))
           if info == 8}  # R_X86_64_RELATIVE
    strings = body(sections[".dynstr"])
    dynsym = [name(strings, n) for n, *_ in struct.iter_unpack("<IBBHQQ", body(sections[".dynsym"]))]
    jumps = {place: dynsym[info >> 32]
             for place, info, addend in struct.iter_unpack("<QQq", body(sections[".rela.plt"]))
             if info & 0xffffffff == 7 and addend == 0}
    plt = headers[sections[".plt"]]
    stubs = {}
    for offset in range(16, plt[5], 16):
        op, disp = struct.unpack_from("<2si", data, plt[4] + offset)
        require(op == b"\xff\x25", "unexpected PLT instruction")
        address = plt[3] + offset
        stubs[jumps[address + 6 + disp]] = address
    return headers[text], {n: (v, s) for n, i, v, s in names if i == text}, references, got, stubs


def _placements(directory, data, records, selected):
    """Match selected input sections and check every PC-relative patch they contain."""
    text, names, references, got, stubs = _table(data)
    placements = {}
    inputs = {}
    archive, = {r["archive"] for r in records.values()}
    with (directory / "link.map").open() as stream:
        for line in stream:
            if archive in line and "):(" in line:
                address, _, length, _, section = line.split(maxsplit=4)
                key = section.rstrip().rsplit("/", 1)[-1]
                inputs[key] = int(address, 16), int(length, 16)
    for role, r in records.items():
        address, length = inputs[selected[role]]
        fn = r["function"]
        require(names[fn["name"]] == (address, length) and length == fn["size"]
                and 0 <= address - text[3] <= text[5] - length, "event symbol placement changed")
        offset = text[4] + address - text[3]
        expected = bytearray.fromhex(r["text"])
        patches = []
        for reloc in fn["relocations"]:
            pos = reloc["offset_in_function"]
            place = address + pos
            kind, (name, section, value, _), addend = references[place]
            require(kind == reloc["r_type"] and kind in (2, 4, 9), "different event relocation")
            disp, = struct.unpack_from("<i", data, offset + pos)
            target = place + disp - addend
            if kind == 9:  # GOTPCREL -> relocated pointer slot
                target = got[target]
            if not name:  # LLD folded a local section into an output section.
                local = selected[role].split(":(")[0] + ":(" + reloc["symbol_section"] + ")"
                require(inputs[local][0] + reloc["addend"] == value + addend,
                        "wrong local section provider")
            else:
                require(name == reloc["symbol_name"] and addend == reloc["addend"], "wrong named provider")
                if not section:
                    require(kind == 4, "unsupported dynamic import")
                    value = stubs[name]
            require(target == value, "wrong event relocation displacement")
            struct.pack_into("<i", expected, pos, disp)
            patches.append(dict(place=place, kind=kind, symbol=name, target=target, addend=addend))
        require(data[offset:offset+length] == expected, "changed linked event code")
        placements[role] = dict(address=address, length=length, source=selected[role], patches=patches)
    return placements


def _runtime(directory, files):
    providers = {}
    bindings = (directory / "bindings.txt").read_text()
    pattern = r"binding file \./session \[0\] to (\S+) \[0\]: normal symbol \x60([^']+)'(?: \[(\S+)\])?"
    for path, symbol, version in re.findall(pattern, bindings):
        providers[symbol] = dict(path=path, version=version)
    for symbol in ("malloc", "free", "calloc", "realloc", "__libc_start_main", "_Unwind_Resume"):
        library = "libgcc_s.so.1" if symbol == "_Unwind_Resume" else "libc.so.6"
        provider = providers[symbol]
        require(Path(provider["path"]).name == library and provider["version"], "wrong runtime provider")
    libraries, indirect = {}, []
    listing = (directory / "libraries.txt").read_text()
    for path in re.findall(r"(?:^|\s)(/\S+) \(0x", listing, re.M):
        name = Path(path).name
        digest = _digest(Path(path))
        # OpenSSL links against an unversioned development symlink and
        # loads its versioned soname. Check the linker's actual bytes.
        direct = [v for p, v in files.items() if Path(p).name == name]
        if not direct:
            direct = [v for p, v in files.items()
                      if p.endswith(".so") and name.startswith(Path(p).name + ".") and v == digest]
        if direct:
            require(direct == [digest], "different loaded library")
        else:
            require(name in {"libz.so.1", "libzstd.so.1"}
                    and any(p.endswith("/libcrypto.so") for p in files), "untracked runtime library")
            indirect.append(path)
        libraries[path] = digest
    require({Path(p).name for p in libraries} >= {"libc.so.6", "libgcc_s.so.1", "ld-linux-x86-64.so.2"}
            and {Path(p["path"]).resolve() for p in providers.values()} <= {Path(k).resolve() for k in libraries},
            "incomplete loaded library inventory")
    return dict(libraries=libraries, providers=providers, indirect=sorted(indirect))


def observe(directory, records):
    inputs, selected = _inputs(directory, records)
    data = (directory / "session").read_bytes()
    image = inspect_elf_boundaries(data)
    require(image["file_type"] == 3 and image["interpreters"] == ["/lib64/ld-linux-x86-64.so.2"]
            and image["entry_in_executable_segment"] and not image["executable_stack"]
            and image["has_eh_frame"], "unexpected dynamic image")
    return dict(kind="rust-dynamic-inventory", executable="unproved", open_obligations=dict(OPEN),
                command=json.loads((directory / "command.json").read_text()), environment=dict(RUN_ENV),
                event_records=canonical_digest(records), image=image, elf=inspect_elf(data), inputs=inputs,
                placements=_placements(directory, data, records, selected),
                runtime=_runtime(directory, inputs["files"]), tools={k: _digest(p) for k, p in tool_paths().items()},
                files={p.name: _digest(p) for p in directory.iterdir()})


def capture(directory, source, target, records, *, profile="dev", extern=()):
    build(directory, source, target, profile=profile, extern=extern)
    library = subprocess.check_output(["/lib64/ld-linux-x86-64.so.2", "--list", "./session"],
                                      cwd=directory, env={}, timeout=30)
    (directory / "libraries.txt").write_bytes(library)
    result = subprocess.run(["./session"], cwd=directory, env=RUN_ENV, check=True, capture_output=True, timeout=45)
    (directory / "bindings.txt").write_bytes(result.stderr)
    (directory / "observations.txt").write_bytes(result.stdout)
    return observe(directory, records)
