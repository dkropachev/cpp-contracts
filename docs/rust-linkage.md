# A Rust contract in a loaded Linux executable

`verify_preservation` accepts `exchange` with three byte strings.
`request` is the only outgoing record, `prefix` precedes an arbitrary
big-endian u64 on success, and `error` is the entire failure record.
Cancellation is EOF after dispatch. All three input lengths must differ.
Choose a single total u64 to u64 leaf and supply a Cargo target directory.

```python
from cpp_contracts.verification.preservation import verify_preservation

report = verify_preservation(
    manifest, lock, output, tools, package=package, roots=[leaf],
    codegen=True, llvm=True, machine=True, target_dir=target,
    exchange=dict(request=b"read", prefix=b"value", error=b"failure"),
)
```

Run `python3 -m unittest tests.test_rust_linkage -v` in the proof image
with nightly-2026-08-20, rustc-dev and llvm-tools-preview mounted as in
Rust CI. The test includes a wrong cancellation status that must fail
elaboration, and mutations of the ABI, a relocation, a linked displacement,
the stack, a provider and the runtime binding. Some leave smoke runs green.

## What the static result covers

All [Rust object checks](rust-machine.md) still apply. The verifier retains
the selected Cargo archive member. It extracts its one text section with
the pinned llvm-objcopy and makes a private symbol global in the isolated
link input. The body must equal the exact checked bytes and have zero
relocations. This operation has no effect on the original library. The
other input is a freestanding Rust global assembly entry assembled with
the same toolchain. The only additional definition is the request data.
The verifier invokes rust-lld directly and retains the two objects,
original member, entry source and executable in `image/` beside the AnTT
project, spec, kernel transcripts and report. The link commands and tool
digests are in `spec.json`. Cold reproduction reruns the public API with
the same selection and the saved spec as `expected`.

The shared ELF reader and System V ABI lowering check the target envelope
and the rdi argument, rax result and red zone. The Rattle static PIE layout
and calling convention do not apply here. This mode checks a fixed-address
ET_EXEC with a read-only header and request, an executable segment containing
exactly the entry, trap padding and provider, a non-executable stack, and
no TLS, interpreter, allocator, shared objects or dynamic relocations.
It checks all global definitions, the unique provider, both input and
output relocations, signed patch ranges and exact startup instructions.
The LEA and CALL operands are recomputed from the symbol positions. Every
byte of the loaded leaf must equal the independently reified function.

Both kernels check `preservation.sourceToLoaded` in the same certificate
as the source, MIR, LLVM and machine obligations. For every u64 it checks
both PC-relative equations and call alignment. The source context selects
one of three peer outcomes. The loaded entry branches on the read count.
Both programs run in the preservation calculus. Their observation sequences
must agree on request, read count, call and return, optional output and
exit status. The request is encoded as a natural with an extra leading
one byte to preserve leading zeros. On success the returned word must
satisfy the original postcondition. The proof uses the exact source and
machine programs independently. A missing return, wrong status or changed
result fails this relation. Fresh extraction and inspection after the
two kernel runs bind the evidence to the retained files.

The result is `linkage=checked`, `executable=conditional` for this entry.
Trusted components include the Rust object assumptions, ELF and opcode
parsers, translation to the calculus, record encoding, Linux x86-64 loader
with 4096-byte pages and an aligned private stack, and faithful execution
of read, write and exit. The script supplies one complete response or EOF.
Writes succeed completely and all calls receive finite service. No signal
or concurrent observer intervenes. A same-length malformed reply violates
the peer premise. The kernels do not implement ELF loading or syscalls.

## A dynamic Rust application

`rust_frontend.runtime_link.capture` builds a separate Session client
against Cargo's actual dev artifacts. It retains the rustc command, the
LLD reproduction archive with ordered inputs and scripts, link map,
executable, glibc library list, eager binding transcript and observations.
For each selected event function it matches the member bytes and exact
symbol placement, checks the unchanged instructions, and checks every
PC32, PLT32 and GOTPCREL field against the output symbols, local section
positions, PLT stubs or relative GOT entries. It matches loaded libraries
to link inputs and requires the libc startup and allocation providers and
libgcc unwinder. Its result is always `executable=unproved`. Link metadata,
the dynamic loader trace and successful queries supply an inventory.
Their agreement cannot establish code reachability, full dependency or
ABI preservation, unwinding, memory allocation semantics, fairness,
transport or the behavior of unexamined paths.
