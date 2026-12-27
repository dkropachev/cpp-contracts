"""Check the complete load image of a one-request, one-word Linux client."""

from hashlib import sha256
from pathlib import Path
import re
import struct
import subprocess

from ..executable.composition import boundaries, elf
from ..executable.target_x86_64 import parse_elf64_object_bytes
from .extract import PINNED_NIGHTLY, _toolchain_info
from .rlib import members

RUNTIME = {
    "loader": "Linux x86-64 ET_EXEC, 4096-byte pages, exact PT_LOAD mappings, entry at e_entry",
    "stack": "16-byte aligned initial rsp, private writable stack and SysV red zone",
    "syscalls": "Linux read(0), write(1), exit. Single thread, no signals, complete I/O and finite service.",
    "peer": "One atomic record: success prefix and a big-endian u64, exact error, or EOF for cancellation.",
    "result": "One little-endian u64 only on success. Exit 0 success, 1 error, 2 cancelled.",
    "allocator": None, "shared_libraries": [], "startup": "_start",
}


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def _hash(path):
    return sha256(path.read_bytes()).hexdigest()


def tool_paths():
    root = Path(_toolchain_info()["sysroot"])
    tools = root / "lib/rustlib/x86_64-unknown-linux-gnu/bin"
    return {"rustc": root / "bin/rustc", "objcopy": tools / "llvm-objcopy", "lld": tools / "rust-lld"}


def _provider(claim):
    graph = claim["trees"]["optimized"]
    abi = claim["machine_abi"]
    lowered = boundaries.lower_call_signature(
        boundaries.CallSignature((boundaries.U64_TYPE,), boundaries.U64_TYPE), boundaries.LINUX_X86_64_SYSV_ABI)
    require(graph["arguments"] == 1 and graph["types"][:2] == ["u64", "u64"]
            and claim["limits"] == [1 << 64] and not claim["contract"]["raw_clauses"]["requires"]
            and not claim["writes"] and not claim["memory"] and not abi["calls"]
            and not abi["unresolved"] and not abi["excluded_panics"] and not lowered["stack_arg_bytes"]
            and lowered["parameters"][0]["registers"] == abi["arguments"] == ["rdi"]
            and lowered["return"]["registers"] == ["rax"] and abi["result_bits"] == 64,
            "expected one total, closed SysV u64 -> u64 provider")
    emitted, = claim["trees"]["llvm"]
    obj = emitted["object"]
    require(re.fullmatch(r"[a-zA-Z_][a-zA-Z0-9_]+", emitted["symbol"])
            and not obj["function"]["relocations"], "unsupported provider name or relocation")
    return emitted["symbol"], obj, lowered


def _client(symbol, request, width):
    return f'''#![no_std]
core::arch::global_asm!(r#"
.section .rodata.request,"a",@progbits
.globl request
.type request,@object
request:
.byte {','.join(map(str, request))}
.size request, .-request
.section .text._start,"ax",@progbits
.globl _start
.type _start,@function
_start:
    mov eax, 1
    mov edi, 1
    lea rsi, [rip + request]
    mov edx, {len(request)}
    syscall
    sub rsp, 64
    xor eax, eax
    xor edi, edi
    mov rsi, rsp
    mov edx, 64
    syscall
    mov edi, 2
    test rax, rax
    jz .Ldone
    mov edi, 1
    cmp rax, {width}
    jne .Ldone
    mov rdi, [rsp + {width-8}]
    bswap rdi
    call {symbol}
    mov [rsp], rax
    mov eax, 1
    mov edi, 1
    mov rsi, rsp
    mov edx, 8
    syscall
    xor edi, edi
.Ldone:
    mov eax, 60
    syscall
.size _start, .-_start
"#);
'''


def _commands(symbol):
    return [
        ["objcopy", "--only-section=.text." + symbol, "--only-section=.note.GNU-stack",
         "--globalize-symbol=" + symbol, "member.o", "provider.o"],
        ["rustc", "--edition=2021", "--crate-type=lib", "--emit=obj", "client.rs"],
        ["lld", "-flavor", "gnu", "-static", "--gc-sections", "--emit-relocs", "--no-relax",
         "--entry=_start", "-o", "client", "client.o", "provider.o"],
    ]


def _start(code, request_size, success_size):
    """Decode a restricted startup CFG. Check every instruction and both taken offsets."""
    def match(offset, opcodes):
        data = bytes.fromhex(opcodes)
        require(code[offset:offset+len(data)] == data, f"unexpected startup instruction at {offset}")

    require(len(code) == 109, "unexpected startup extent")
    match(0, "b801000000 bf01000000 488d35")  # write(1, rip+disp, count)
    match(17, "ba")
    count, = struct.unpack_from("<I", code, 18)
    require(count == request_size, "wrong request length")
    match(22, "0f05 4883ec40 31c0 31ff 4889e6 ba40000000 0f05")  # read(0, rsp-64, 64)
    match(42, "bf")
    cancel, = struct.unpack_from("<I", code, 43)
    match(47, "4885c0 7432 bf")  # zero -> exit at 102
    error, = struct.unpack_from("<I", code, 53)
    match(57, "4883f8")
    width = code[60]
    match(61, "7527 488b7c24")  # different length -> exit at 102
    require(0 < code[67] == width - 8 and width <= 64 and width == success_size,
            "invalid response word offset or width")
    match(68, "480fcf e8")  # big endian response word -> rdi, call rel32
    match(76, "48890424 b801000000 bf01000000 4889e6 ba08000000 0f05 31ff")
    match(102, "b83c000000 0f05")
    return dict(cancel=cancel, error=error, width=width, count=count, frame=64)


def _image(data, symbol, request, client, provider):
    """Reconstruct file-backed symbols and both RELA records from the final ET_EXEC."""
    image = elf.inspect_elf(data)
    entry = image["entry"]
    require(image["file_type"] == 2 and image["entry_in_executable_segment"]
            and not image["interpreters"] and not image["dynamic_tables"], "unexpected loader")
    ph, ro, rx, stack = image["segments"]
    require([(s["type"], s["flags"]) for s in image["segments"]] == [
                (6, 4), (1, 4), (1, 5), (0x6474E551, 6)]
            and ph["offset"] == 64 and ph["virtual_address"] == 0x200040
            and ph["file_size"] == ph["memory_size"] == 224 and ph["alignment"] == 8
            and stack["file_size"] == stack["memory_size"] == 0
            and ro["offset"] == 0 and ro["virtual_address"] == 0x200000 and rx["virtual_address"] == entry
            and entry == 0x201000 + rx["offset"] and rx["offset"] == (ro["file_size"] + 15) // 16 * 16
            and ro["file_size"] == 288 + len(request) <= rx["offset"]
            and all(s["alignment"] == 4096 and s["file_size"] == s["memory_size"] < 4096 for s in (ro, rx)),
            "unexpected static segment placement or permissions")
    require(data[7:16] == bytes(9) and struct.unpack_from("<Q", data, 32) == (64,)
            and data[48:52] == bytes(4) and struct.unpack_from("<HHH", data, 58) == (64, 8, 6),
            "unexpected ELF header")
    shoff, = struct.unpack_from("<Q", data, 40)
    require(shoff + 8 * 64 == len(data), "truncated ELF sections")
    sections = [struct.unpack_from("<IIQQQQIIQQ", data, shoff + 64*i) for i in range(8)]

    def section(i):
        pos, size = sections[i][4:6]
        require(pos + size <= len(data), "section out of bounds")
        return data[pos:pos+size]

    def name(table, index):
        return table[index:table.index(b"\0", index)].decode("ascii")

    require([name(section(6), h[0]) for h in sections] == [
                "", ".rodata", ".text", ".rela.text", ".comment", ".symtab", ".shstrtab", ".strtab"]
            and [h[1] for h in sections] == [0, 1, 1, 4, 1, 2, 3, 3]
            and [h[2] for h in sections] == [0, 2, 6, 64, 48, 0, 0, 0]
            and sections[3][6:] == (5, 2, 8, 24) and sections[5][6:] == (7, 6, 8, 24),
            "unexpected linked sections")
    request_addr = ro["virtual_address"] + 288
    require(sections[1][3:6] == (request_addr, 288, len(request)) and section(1) == request
            and sections[2][3:6] == (entry, rx["offset"], rx["file_size"]), "section/load mismatch")
    symbols = list(struct.iter_unpack("<IBBHQQ", section(5)))
    require(len(symbols) == 9 and not any(symbols[0]) and all(s[1] in (3, 4) for s in symbols[1:6]),
            "unexpected symbol closure")
    fn_addr = entry + 112
    definitions = [(name(section(7), s[0]), *s[1:]) for s in symbols[6:]]
    require(definitions == [("request", 17, 0, 1, request_addr, len(request)), ("_start", 18, 0, 2, entry, 109),
                            (symbol, 18, 0, 2, fn_addr, len(provider))], "wrong provider or entry definition")
    code = section(2)
    require(code[109:112] == b"\xcc" * 3 and code[112:] == provider, "changed loaded provider or padding")
    patches = list(struct.iter_unpack("<QQq", section(3)))
    require(patches == [(entry+13, 6 << 32 | 2, -4), (entry+72, 8 << 32 | 4, -4)],
            "changed relocation type, position, target or addend")
    linked = bytearray(client.raw_bytes)
    references = []
    for place, info, addend in patches:
        offset = place - entry
        address = symbols[info >> 32][4]
        displacement = address + addend - place
        struct.pack_into("<i", linked, offset, displacement)
        references.append(dict(place=place, target=address, kind=info & 0xffffffff, addend=addend,
                               encoded=int.from_bytes(code[offset:offset+4], "little")))
    require(code[:109] == linked, "relocated startup bytes differ")
    return image, definitions, references, code[:109]


def _frames(exchange):
    request, prefix, error = (exchange[k] for k in ("request", "prefix", "error"))
    width = len(prefix) + 8
    require(set(exchange) == {"request", "prefix", "error"} and all(type(x) is bytes for x in (request, prefix, error))
            and 0 < len(request) <= 128 and 8 < width <= 64 and 0 < len(error) <= 64 and len(error) != width,
            "ambiguous or oversized peer record")
    return request, width


def observe(root, claim, exchange):
    symbol, obj, lowered = _provider(claim)
    request, width = _frames(exchange)
    require((root / "client.rs").read_text() == _client(symbol, request, width), "changed entry source")
    member = (root / "member.o").read_bytes()
    require(sha256(member).hexdigest() == obj["object_sha256"], "changed archive member")
    original = parse_elf64_object_bytes(member, file_path="member.o").get_function(symbol)
    provider = parse_elf64_object_bytes((root / "provider.o").read_bytes(), file_path="provider.o")
    fn = provider.get_function(symbol)
    require(original.to_dict() == obj["function"] and original.raw_bytes.hex() == obj["text"]
            and fn.binding == "GLOBAL" and fn.visibility == "DEFAULT" and not fn.relocations
            and list(provider.functions) == [symbol] and not provider.all_undefined_symbols
            and fn.raw_bytes == original.raw_bytes, "changed provider body or ABI")
    client = parse_elf64_object_bytes((root / "client.o").read_bytes(), file_path="client.o")
    start = client.get_function("_start")
    require(start.binding == "GLOBAL" and list(client.functions) == ["_start"]
            and list(client.all_undefined_symbols) == [symbol] and client.rodata_sections == {".rodata.request": request}
            and [(r.offset_in_function, r.r_type, r.symbol_name, r.addend, r.is_undefined, r.symbol_bind)
                 for r in start.relocations] == [
                     (13, 2, "request", -4, False, "GLOBAL"), (72, 4, symbol, -4, True, "GLOBAL")],
            "unexpected input relocation or import")
    image, defs, refs, code = _image((root / "client").read_bytes(), symbol, request, start, fn.raw_bytes)
    entry = _start(code, len(request), width)
    return dict(runtime=RUNTIME, abi=lowered, image=image, definitions=defs, references=refs, startup=entry,
                imports=start.to_dict(), frames={k: v.hex() for k, v in exchange.items()},
                commands=_commands(symbol), toolchain=PINNED_NIGHTLY,
                tools={k: _hash(p) for k, p in tool_paths().items()},
                artifacts={p.name: _hash(p) for p in root.iterdir()})


def link(spec, target, root, exchange, *, build):
    claim, = spec["claims"].values()
    symbol, obj, _ = _provider(claim)
    archive, = Path(target).rglob(obj["archive"])
    raw = archive.read_bytes()
    (start, end), = [p for p in members(raw).values() if p[0] == obj["offset"]]
    member = raw[start:end]
    require(sha256(member).hexdigest() == obj["object_sha256"], "mismatched source archive")
    if build:
        request, width = _frames(exchange)
        root.mkdir()
        (root / "member.o").write_bytes(member)
        (root / "client.rs").write_text(_client(symbol, request, width))
        tools = tool_paths()
        for key, *args in _commands(symbol):
            subprocess.run([tools[key], *args], cwd=root, check=True, timeout=60)
    spec["linkage"] = observe(root, claim, exchange)
