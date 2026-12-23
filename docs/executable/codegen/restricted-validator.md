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

`reify_mir_function` extracts a bounded candidate `Named<PackedFunction>` from
the retained MIR. `mir_interface_goal(candidate, expected_id=...)` emits
independent reference-decoder obligations. The actual selected main occupies
119 bytes at offset112, including its 97-byte packed item at offset134.
Its canonical `without_body` interface is 12 bytes. The checked roots establish
the pinned `format.read` results for these literals, the independently fixed
main identifier, no parameters, unsigned8 result, and the canonical header's
ABI signature. They instantiate the structural `HasBody` with that literal
name and interface. All nine roots passed both kernels without transitive
axioms; the complete command still exited1 at the loaded global `ac`/`lem`
guard. Coherent candidate mutations to unsigned32 result or a different
function identifier were rejected at the fixed result or identity goal.

This extractor is untrusted. The bounded goals contain the selected bytes,
not the whole 9,381,708-byte MIR. The outer scanner supplies offsets and a
candidate crate position; it does not prove full-file `read_file`, membership
in the 14-crate `Program.theorem`, or the compiler's emitted object interface.
The basic interface emitter leaves the body as an opaque literal `Raw` value. The Python API
always reports `unproved`; consumers must check emitted goals and retain
these missing joins. Only zero-parameter primitive scalar headers with `Start`
entry and primitive `Type` terms are supported. Larger than64KiB spans and
other headers are rejected.

The next semantic obligation is stronger than a fixed return-register result.
Upstream `HasCrate` requires `HasCompiled` for every function and declaration.
Its `IsCode` premise contains an actual source plan and `Runs` for programs
with the relevant function and declaration bindings. `HoldsFunction.runs`
similarly requires the baseline `FunctionCode` relation or the optimizing
`RunsWhenLinked` simulation. The selected source main calls another function;
a local main lookup alone does not fix that callee's behavior. Replacing it
with a constant-return function requires the actual global rewrite relation,
not just the source contract's result. The bounded next step is to decode this
small body's MIR instructions, bind its callee to the unchanged verified
function, and construct the corresponding typed rewrite/plan relation before
attempting `HasCrate`/`IsPiece`. Full-file membership, whole-program simulation,
runtime/load composition and the concrete closed build theorem remain open.

`scalar_call_sources(caller, callee, caller_id=..., callee_id=...,
arithmetic_id=..., argument=41, increment=1)` now emits `Interface`, `Callee`
and `Semantic` modules for the restricted two-body case. Add those modules to
the literal carrier and its `Lib.antt` declarations. Each candidate comes from
its own untouched selected MIR span. Expected identifiers and unsigned32
operands are separate inputs. The API returns source text, never a verdict.

For the actual 119-byte main and 98-byte verified function, `function_of`
decodes the caller to a call with41, remainder256, unsigned8 cast and return.
The callee decodes to a call of helper9782134879525959944 with its original
input and constant1, followed by return. Both kernels checked the two named
body equalities with no transitive axioms: caller510 dependencies/107 native
answer items; callee510/107. The whole command retains its final global
`ac`/`lem` failure. Coherent changes to the call target, argument41→40 and
arithmetic argument1→2 each failed the corresponding fixed body equality.

Those two facts leave the helper body open. `scalar_arithmetic_goal` now also
checks the actual 124-byte `wrapping_add` helper: zero generic parameters,
one retained `Type u32` term, two unsigned32 parameters and unsigned32 result.
Its 14-byte body decodes to wrapping addition of locals0 and1 into local2,
then return of local2. Nine named decoder/header/body roots passed both
kernels without transitive axioms; the body root has 509 dependencies and 106
native-answer items. The whole command retains the global `ac`/`lem` failure.
Coherent changes to the operand, type term, addition operation and wrapping
mode failed their fixed semantic goals. The type-term mutation is rejected
at `header_terms`; terms are retained rather than erased by the reifier.

These are exact syntax/denotation reification facts. The actual Program
lookup, type/layout and inlining/simulation premises are still required for
source-to-machine correspondence. Full-file membership and the 14-crate join
remain open. Diagnostic probes, import/list-placement errors and one kernel
runner error before checker invocation are retained separately from the
successful checks. The fresh kernel-only correction reused the same genuine
helper output without copying its proof cache.

Resource receipts distinguish physical memory from virtual address space.
The native elaborator runs in a two-CPU, 4GiB Docker container with a 120-second
deadline and no `RLIMIT_AS`. The separate kernel command uses
`--process-memory 3GiB`. Native sampling observed about 214GiB virtual space
and 1.13GiB resident memory, with no cgroup OOM event. Earlier shorthand that
called the native policy an address-space limit was inaccurate. Exact launch,
container limits, samples and cgroup counters accompany the helper receipts.
