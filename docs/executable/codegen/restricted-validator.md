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
fixed at 42. No mutated executable was run. These body roots alone do not certify an ABI call, stack safety, raw x86 execution,
`HasBody`, `IsPiece`, Linux process execution, or compiler preservation.

The remaining whole-program relations include
`WhenLoaded (HasProgram ...)`, the actual runtime fragments and linked objects,
and `IsLinkOf`/`IsLinked`. The complete 9,381,708-byte MIR must also decode to
the exact limits, selected main and 14 crate codes of `Program.theorem`.
A conditional constructor keeps the backend premise explicit; it cannot
supply these missing witnesses. Full dev/O3 acceptance and issue 16 remain
unproved. No invalid executable is run to test a negative.

`raw_instruction_goal` now produces baseline raw-x86 `HasInst` roots for
both literal instructions. `scalar_cpu_goal` connects those recognitions to
actual `x86_processor.Instruction.Step` using the pinned `Execute.executes`
and `assembler_theory` semantics. Its `Cpu.execute_return` composes both
steps, identifies the returned program counter and proves the upstream
`HasReturned` predicate for unsigned8 value42, including preserved registers.
It requires a sound starting CPU state, a readable return-address stack slot
and a canonical return address. The literal RX view is at its stated address;
its other image fields remain parameters. No feature-extension axiom,
assumed instruction-result predicate or native run supplies the CPU result.
Both kernels checked this named root: 24,871 dependencies, 12,804 items using
native answers, no transitive axioms. The complete command still exited1 at
the global loaded `ac`/`lem` guard. The genuine semantic negative that also
clobbers callee-saved `Rbx` was rejected at `HasReturned.keeps_registers`, while
keeping result register `Rax` at42. No negative executable was run.

`scalar_object_goal` builds a candidate `HasBody` using the six literal bytes
and an adjacent empty thunk label. Function ID is explicit. Name and interface
remain parameters and must be bound to the actual decoded MIR/header; an
empty or guessed signature is never supplied as the compiler's interface.
`HasBody` is a structural definition predicate; it does not assert the
`IsPiece`/origin semantic relation. The candidate object is reconstructed by
the validator, not exported from the installed compiler.

`scalar_fragment_sources` emits the full ELF and every required module,
including the CPU bridge, in one explicit source mapping. It returns source
text, never a proof verdict. The actual CPU fixture was checked in
`build/literal-scalar-cpu-return-7702-v6`. Earlier runner failures are retained.
A mistaken output path overwrote the own ABI-v2 generated cache; that cache is
explicitly invalid/stale, and its earlier raw logs are historical evidence.
The new CPU fixture uses a fresh output; subsequent runners enforce resolved
output ownership and absence before elaboration. The pinned model inputs and
original DEV source, MIR and ELF were unchanged.
