# Restricted literal executable validator

The first target is the retained nonempty-entry DEV executable: 79,528 bytes,
SHA-256 `b115dfb5a9173a4d659049be5d551ad0c9d13499b2c7ad090cbc179b05ed57ea`.
Its entry is `0x3010`. Its six-byte `checked::main` at `0x3000` is
`b8 2a 00 00 00 c3`; the 1,334-byte `_start` calls that address before
`exit_group`. All emitted parser goals include the entire executable.

The Python reifier supplies candidate ELF metadata and symbol ranges. It has
no authority to certify the candidate. The emitted `Elf.parses` goal compares
`X86User.Abi.Elf.parse (file_of elf_bytes)` with the candidate ELF. The actual
goal elaborated in 4.581 seconds. BOTH kernels checked its complete retained
producer closure and printed its transitive census: 9,381 dependencies,
840 items using native answers, no axioms. The actual `Elf.static_pie` root
also passed both kernels with 9,471 dependencies, 845 items using native
answers, and no axioms. The whole command still failed
with exit 1 because its loaded modules contain the existing global `ac`/`lem`
declarations. That whole failure is retained; it is not a successful global
kernel check. An initial wrong input order failed before checking this root;
the corrected command retained all 57 cache directories in producer DAG order.

`scalar_body_goal` fixes the requested result independently of the candidate
bytes. Its goals bind the selected six bytes to the full literal ELF, to
`assembler.Encoding.encode`, to the pinned x86 instruction spelling through
`assembler_theory.specs.Lemmas.Encodes.encode-eq`, and to return-register
behavior in `assembler.specs.Machine`. These describe a local instruction
sequence. All four local body roots were checked by both kernels, with no
axioms in their transitive censuses; the whole command retains the same global
axiom-guard failure. The actual single-byte immediate mutation from 42 to 41
was rejected by the elaborator at `Body.encoded`, with the expected result
fixed at 42. No mutated executable was run. These components do not certify an ABI call, stack safety, raw x86 execution,
`HasBody`, `IsPiece`, Linux process execution, or compiler preservation.

The next required relations are concrete ABI and instruction execution,
`WhenLoaded (HasProgram ...)`, the actual runtime fragments and linked objects,
and `IsLinkOf`/`IsLinked`. The complete 9,381,708-byte MIR must also decode to
the exact limits, selected main and 14 crate codes of `Program.theorem`.
A conditional constructor keeps the backend premise explicit; it cannot
supply these missing witnesses. Full dev/O3 acceptance and issue 16 remain
unproved. No invalid executable is run to test a negative.
