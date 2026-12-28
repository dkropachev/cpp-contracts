# Code-generation evidence development

This component is **unproved**. No checked executable-preservation result has
been produced. Issue 16 remains open. The accepted route is
[closed generated Rattle](../route.md), with the pinned x86-64/Linux backend.

The codegen assessment layer in `contracts-exec` (`rust/crates/contracts-exec`) orchestrates the existing fresh-source
verifier and AST-model preservation assessment. It accepts the source root,
compilation database, profiles, toolchain lock, fresh output directory, concrete
`ProofTools`, explicit `entry=EntryConfig((41,))` machine-domain arguments and
source/profile selection options. It accepts no saved report,
handwritten Rattle counterpart, command or claimed proof status as its input.

Two independent full-verification runs use dev and O3 with whole-program
optimization. Both disable whole-build retries. Individual generator declines
can still select another generator; actual notes must remain visible. A preset
describes the pinned policy, not proof that every function was optimized. The
shared verifier owns bounded backend configuration, generation and checking.

`ObservableScalarStrategy` implements that verifier's public adapter protocol.
It delegates the independent source serializer and executable emitter to
`ScalarStrategy`; the selected function keeps its original universal
`result ≡ specs.source ...` contract. The generated `main() -> u8` calls that
function on the configured arguments and returns its result modulo 256. Its
postcondition states equality to the same encoded source computation modulo
256. The entry adds checked source-precondition and source-contract instances;
it cannot narrow the original function's input domain or assume its contract.
An entry outside the original precondition fails the actual checker.

Actual accepted-image development checks are retained under
`build/observable-entry-7702-v2`: 11 tests passed with no skips, including actual
Clang extraction and AnTT plus both kernels for the universal source contract
and concrete entry obligations. The selected entry-contract proof has 199
transitive dependencies, 16 native answers and no axioms. The source body is
`return x + 1`, the entry argument is 41, and the precondition excludes unsigned
overflow. Argument 4294967295 fails with `NoProofFound`. These source checks do
not yet check the generated entry's MIR or its emitted machine code.

A later focused dev run completed the fresh source obligations, full Rattle
MIR proof/build and action capture with all six checks returning zero. The
collector retained actual verified MIR and an ELF whose noted replay matched
the published verdict bytes. A separate complete-cache inspection ran both
kernels but returned 3: the proved kernel reached its default 50-million-step
task limit in a heap lemma. It emitted no requested theorem statements or
transitive censuses. That failed result is retained unchanged.

A finite 200-million-step retry used the same complete producer DAG and exact
17 cache inventories. Both kernels completed without limited tasks and printed
all 11 requested roots with axiom-free transitive censuses. The selected
function has 18,461 dependencies, main has 18,575, and `Program.theorem` has
46,461. The latter states `IsVerified` for the actual quoted crates and entry.
The whole command still returned 1: its final global guard rejected loaded
`Prim.Axiom.ac` and `Prim.Axiom.lem`. The raw failure and scoped root statements
are retained separately. No axiom allowlist or dependency removal was used.
O3 and the artifact-specific backend refinement remain unproved.

After a successful shared full check, the collector reads its actual Bazel
`RattleVerdict` action and transitive inputs. Sliced, trial, foreign-image,
baseline, fallback, axiom-bearing and unproved actions (including `=`-attached
forms) and duplicate graph IDs or conflicting producer paths are rejected. It
replays the action with only its output changed and `--mir` added, retaining
the actual verified MIR. Another replay changes only the output and adds
`--notes`, retaining a separate executable and a bounded `backend_notes`
summary of compiler fallback diagnostics for that invocation. Diagnostics
absent from the original build are not attributed to it.
It retains `checked`, `checked.verdict`, `checked.theorem`, compiler identity,
arguments/environment, selected action inputs (following nested directory
symlinks while rejecting cycles, dangling symlinks and non-regular files) and
logs. The collector verifies `checked.verdict` matches `checked`,
`checked.theorem` matches the MIR verdict layer match, and the verdict compiler
matches the pinned Rattle binary. ELF bytes are captured without executing them.

`checked.theorem` is the crate theorem. Its presence is not an independently
checked instantiation of `IsBuiltFrom` or `IsCompiledFrom` for these bytes.
Successful commands, hashes, ELF recognition and action graphs cannot discharge
the outstanding preservation obligations.

The AST-model assessment independently re-extracts the same original source.
All three captured IR and typed-contract reports must agree exactly. Clang
parsing/capture, model adequacy and IR reification remain explicit trust; this
model-level component does not establish the whole C++/MIR bridge.

Reports use `kind: codegen-development-assessment` and overall `outcome` of
`unproved` or `tool-error`. Each configuration separately retains source
verification outcomes, source/IR/contract digests, tool identities and
assumptions, alongside top-level `backend_assumptions`, `trusted_components`
and `required_pending`. Unsupported source, incomplete internal
dependencies, absent tools and failed proof checks cannot become executable
success. No source termination or eventual async completion is inferred.

`require_current_artifacts` checks retained generated/backend inputs, compiler
and tool binaries, preset policy, `backend_notes`, cross-artifact digests
(`checked` vs `checked.verdict`, `checked.theorem` vs MIR layers, replay
commands/cwds), cross-boundary `input-ir.json`/`input-contracts.json` digests,
observation logs/commands, output bytes and logs. It neither authenticates
caller JSON nor certifies its semantic claims. New source assessment requires a
fresh run. Parser and byte-mutation tests use synthetic metadata and inert
files; they establish no optimization proof or successful Rattle invocation.

`assess` checks the entire report with the driver's pinned AnTT root before
building bridges for examined dev targets. Each bridge still checks its own
source binding and evidence across both presets. Before publishing a nonempty
batch, `assess` checks the report and staged bridges together, deriving the
AnTT root from Rattle as a standalone consumer would. Failure leaves the
bridge list off the report. These checks sample retained files at the batch
boundaries and cannot detect every transient write. Standalone bridge creation
and revalidation each check the entire report on every call.

`kernel_cache_closure(graph, target="//:checked")` derives every proof-cache
output from the transitive producer DAG of the selected actual verdict. It
retains library contract and theorem caches, checked logic and verdict caches;
paths remain relative to the original execution root. Identical producer
aliases reported by real Bazel graphs are retained, and conflicting producers
or cycles are rejected. The caller must preserve the raw graph and all cache
bytes and run the real checker. This helper neither checks proof terms nor
certifies that mathematical dependencies are complete.

The development [certificate checker](certificate.md) reifies literal MIR and
ELF bytes into a mandatory `Compiles` goal. Its derived `IsBuiltFrom` root
requires an actual proof of that goal. It does not extract erased compiler
postconditions into proof terms. The concrete backend witness, typed compiler
model environment, and equality to the quoted program remain missing.

## Remaining acceptance

- Complete O3 checks and regenerate both presets using the accepted environment and final
  dependencies. The accepted bootstrap image is now available; issues 9 and 15
  remain development dependencies in this branch.
- Retain and independently inspect the actual source/IR/MIR relation, build
  theorem instantiation, kernel evidence and exact emitted bytes.
- Retain the generated observable entry's checked MIR relation and establish
  its process claim through an artifact-specific backend refinement theorem.
- Compose source-to-compiler-IR evidence with the selected backend theorem and
  issue 17's ABI/link/runtime/process treatment.
- Exercise incorrect transformation/body fixtures with real proof failures;
  source, contract, model, compiler, flag, MIR and binary mutations must
  invalidate affected evidence. A failed proof alone stays unproved.
- Retain target/profile, pass policy and fallbacks, runtime settings, trusted
  components, assumptions and unsupported boundaries.
- Complete mandatory review/fix cycles, current checks, final dependency
  integration and the final main-targeted PR before merge.

## Runtime export selection

The runtime root selector in `contracts-exec` takes the producer's
interface views and an independently reviewed module map. For each module,
`public` maps expected public names to their kernel binding kinds, including
`module.@generated`. The `fields` map lists short projection names in source
order for each record. Supply these expectations from reviewed declarations.
Deriving them from the export table under inspection defeats the comparison.

The reader checks the record owner, ordinal and fully qualified field binding.
For example, `ImageMatches.bytes` is a public projection attached to the
`ImageMatches` record. It has no separate top-level export. Two modules can
each declare `instructions_when_loaded`, so the reader returns qualified names
for the kernel's print requests. The list establishes neither successful
kernel checking nor an executable guarantee.

## Reading kernel output

Pass the original log bytes, the independently reviewed ordered cache paths,
the requested qualified names and the checker exit code to
the kernel transcript parser in `contracts-antt` / `contracts-exec`. The reader
checks the two phases, directory summaries, item count and each printed
statement with its immediately following axiom census. A directory containing
only duplicate modules can report zero newly checked modules.

The pinned checker can reject `Prim.Axiom.ac` and `Prim.Axiom.lem` globally
even when every requested statement has an empty axiom census. The reader
retains exit 1 and records that rejection, refusing any non-blank lines between
the final root census and the terminal `passed` or global-rejection line. Other
failure diagnostics require separate investigation. The outcome remains
`unproved` even with a zero exit.
Compare the verbatim statements with the expected types and verify the actual
command, inputs, process and output hashes separately before using the evidence.

### Offline allocator interface comparison

Use `mir.reify_mir_header` to inspect a bounded nongeneric MIR function with
primitive, named and implementation terms. The original scalar reader retains
its restrictions. The extended reader accepts only backward references to
supported terms. It records the offset, length and SHA256 of each matching
named declaration, reports missing IDs and refuses duplicate matches.
Declaration payloads and function bodies remain opaque.

`declarations.compare_mir_declaration` takes the MIR path, an independently
selected `function_id` and a function declaration from the decoded object.
It checks the interface checksum, framing, name, ID, retained term prefix,
parameter types and result type. Both headers must resolve their type
references independently. The result includes all additional MIR terms,
even for a zero-term object interface.

For the retained calls fixture, the four global allocator definitions and four
heap allocator imports have matching parameter and result types. Their object
headers omit one or two terms present in the corresponding MIR function. None
has an identical complete header payload. Host checks identify five distinct
term declaration spans across the eight functions. They leave the role of
the omitted terms, recipe availability, layout, ABI, provider selection,
kernel decoding and whole Program correspondence open. These results cannot
authorize a link, replace a scalar proof or supply default signatures.

### Complete MIR file framing

The backend capture records the limits, main ID, ordered crates, named function
and declaration spans, and each optimizer hint run in `verified_mir`.
`mir_envelope(path)` checks the Rattle file checksum, exact consumption,
the 64-bit hint length and a unique main function. It retains zero runs by
length. A change to any crate or hint affects the file identity.
`require_current_artifacts` reconstructs this index and checks the compiler
path, arguments, environment and preset against the retained Bazel graph.

The packed bodies remain opaque at this layer. Reference decoding and the
join with Program.theorem require kernel evidence. The source regression job
runs framing and mutation tests. The separate `test_codegen_native.py` suite
requires the pinned proof tools or an actual retained project.

### Verdict layer correspondence

The CLI positive regression uses the retained Bazel verdict action to emit
MIR for the existing identity fixture. The original executable stays untouched.
The regression keeps the MIR and diagnostics under `build/verdict-layers` in
the fixture and compares it with the ordered theorem inputs. The identity
fixture's empty main exercises serialization only. The nonempty observable
entry and both presets remain separate acceptance requirements.

`theorem_layers(path)` reads the stamped proof header, checks the encoded
header checksum and interface prefix, and decodes the lower and upper layers.
`match_theorem_layers(mir, theorem_paths, main_crate="checked")` expects the
full list of theorem files in verdict argument order. It computes the
transitive slice of library items and headers, stacks the first ready layer
at each step, and reverses the stack for the compiler. It compares every
retained function and declaration in order by ID and full named-span digest.
It also checks the main identity and the upper layers' depth requirements.
The capture and freshness APIs obtain these inputs from the Bazel action.

This is a structural comparison. It leaves packed grammar, logic compatibility,
the full proof interface, axiom checks and the kernel equality to
`Program.theorem` open. It cannot establish a compilation or executable verdict.

### Replaying the bounded entries

The positive CLI check keeps each theorem input in verdict argument order
beside the MIR. Library theorems can contain foreign or assembly declarations
outside the selected slice. The reader records their names, IDs and byte spans
and refuses a match if a boundary appears in the selected identifiers.
It cannot establish call closure inside opaque bodies.

The `codegen` job calls `assess` on the observable unsigned
increment with argument 41. It requires fresh dev and whole-program O3
verification, compares the source inputs and ordered MIR units, checks each
noted ELF against its own verdict and checks the scalar AST relation with
both kernels. The native regression creates an empty, private Bazel disk
cache for the two builds and deletes it when the assessment exits. O3 can
reuse identical dependency actions from dev. The generated `//:checked`
rule carries `no-cache`, and the test checks that flag on every Rattle
action for the target in both action graphs. Each preset keeps its own
output tree, source checks, MIR capture, verdict and literal kernel transcripts.
The seven negative cases share a separate AnTT cache that starts empty.
Each case moves its rejected module and declarations into its own evidence
directory before the next check. The shared dependencies are retained once.
No cache comes from an earlier run. The test never executes the produced ELF. Machine-level
preservation and a process theorem remain separate obligations.

### Source result in the loaded instruction bytes

For a six-byte `checked::main` and the selected runtime tail, the collector
creates a fresh AnTT project for each preset. It includes the original generated scalar obligations and
source interpreter, all literal ELF bytes and the selected x86 model. The
project checks the same source argument instance and the following statements
with both kernels, using the native natural number extension.

- The x86 user model parses the file to the stated ELF layout.
- The first and last bytes of the selected function are in the specified
  executable, nonwritable segment.
- The segment bytes decode in baseline long mode to a move into EAX and
  a near return. The immediate is computed from the source at the configured
  arguments modulo 256, independently of the ELF.
- Dispatch of that decoded move writes the source status into RAX, for
  arbitrary CPU configuration and incoming registers with RIP advanced
  past the instruction.
- In these two runtimes a 15-byte sequence starts 20 bytes from the end
  of `_start`. The kernel checks its segment bounds and decodes the direct
  call, both subsequent moves and the syscall instruction. The relative
  call destination at the file's virtual addresses equals the main address.
- Assume control resumes immediately after the call with the result in RAX.
  All other caller registers are arbitrary. The two moves then place the
  result in RDI and 231 in EAX. The Linux model decodes the call number
  as `exit_group`, and its handler reduces to `exitGroup` with the source
  status. This is a conditional argument transfer, with no kernel entry,
  syscall filtering, or termination guarantee.

The additional `stack_result` theorem checks one concrete stack and relocation.
It starts at the direct call with the file addresses shifted by the x86 user
model's `ELF_ET_DYN_BASE`. RSP starts at `0x7fffffffe000` with a flat user
code segment, four-level paging, initial hidden registers and no shadow stack.
The theorem covers both model vendors and both answers to `badCallPushes`.
The CALL must request a plain store of the exact eight return-address bytes
at RSP minus eight. The RET load reads from that write over arbitrary initial
memory. The trace checks the requested translations and fences, the main and
return instruction pointers, restored RSP and the source result in RAX.
It passes the returned registers through both moves and the syscall instruction.
The resulting registers leave user mode. Linux dispatch on the model's
`syscallContext` reduces to the `exitGroup` operation with the source status
and the usual return continuation.

The same syscall context also enters the Linux model's `syscall`. The
`isolated` state selects a single root thread with the default allow-all
seccomp filter, no other processes or file mappings, no pending group exit
and no thread cleanup hooks. The `Ends` witness permits only reads of that
unchanged state before a thread exit. It checks the resulting final status
against the low byte of the source result. Replacing the filter with
`killProcess` must invalidate the witness.

The trace assumes successful identity translations for the stack slot and
visibility of the write with no interference. It leaves loader placement,
instruction fetch, reachability from `_start`, establishment of the isolated
state, scheduling, general termination and the complete compiler and link
witnesses open. The kernel input is the fresh literal component project.
The earlier full-program kernel failures remain separate and unresolved.

The regression changes the immediate, return opcode, call displacement
and syscall number separately. Each change must fail its decoding equation.
An independent change to the saved return address must fail the stack trace.
No generated or mutated ELF runs.


## Checking the printed Program

For each preset, the assessment now runs both kernels on the ordered input
directories of the actual Bazel verdict. The scalar fixture has 17 directories.
The checker uses four workers with a shared 10 GiB process limit. It runs
after the Bazel build finishes, once per preset by default.

The native regression enables `share_program_checks` for this assessment.
O3 can use the dev run for the same profile and target only when the
checker digest, full command (including cache order), relative filenames
and all file digests match. Otherwise it runs both kernels again. A shared
record names dev in `reused_from` and retains the original working directory
and log. Each preset checks the transcript against its own MIR and quotation
modules. Freshness validation requires the matching dev record and checks
both input trees again. The tool check for each preset and every Program
check, including a shared run, independently reopen `antt-core` and hash
it through EOF. Only the read buffer is reused within a digest. No run is
imported from outside the assessment.

The assessment requires the printed `Program.theorem` to match the complete expected
`IsVerified` statement, including x86-64, type-depth limit, Linux system calls
and loader, main ID, entry guarantee and all 14 quoted code references.
The MIR comparison supplies the layer order. An independent lookup in the
verdict cache identifies the single public code definition of each library.
A numbered piece may own that definition.

The report retains the checker command, constructive isolation manifest, log
digest, whole exit, input hashes and selected statement. Freshness checks
repeat every comparison and re-verify `constructive_isolation` against the
pinned upstream `seplogic` sources and original Bazel caches. Both phases must
cover all directories, and the selected statement must have an empty axiom
list. Because `check_program` isolates the constructive subset of the three
upstream `seplogic` modules (`Ra/IProd.antt`, `Ra/Constructions/Opt.antt`,
`Ra/Share/Defs/PosShare.antt`) via
`contracts-antt`'s constructive cache isolation (`contracts_antt::constructive`)
without passing `--allow-axioms` or weakening the global axiom guard, fresh
`Program.theorem` checks require BOTH kernels to exit `0` (`passed`) with
`global_rejection: false`. Any non-zero exit or global axiom rejection aborts
the assessment. The program result remains `unproved` because `Program.theorem`
alone checks names and context, leaving literal code equality, the compiler
witness and the link to the observed ELF open.
