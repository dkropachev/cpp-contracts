# Executable assurance route assessment

Decision for [#14](https://github.com/dkropachev/cpp-contracts/issues/14), assessed
2026-12-20 against the source interfaces below. Select **closed-program generation
through Rattle's verified backend** for a restricted pilot. The executable will be
generated from the actual extracted C++ body, with checked correspondence required
at each semantic boundary. It will be a separate Linux executable implementing
the selected C++ behavior, not an assurance claim about a normal Clang-built
Seastar executable, shared library, or replacement object linked into Seastar.

This selects a route for implementation; it does not report completed executable
preservation. The source-to-compiler-IR bridge, composed artifact theorem, and
Seastar pilot remain unproved. The pinned upstream theorem and implementation
make this candidate preferable to routes with a missing machine-code theorem.
Project integration has not yet established that theorem for our generated
programs. If the required bridges cannot be checked, stop at the last checked
boundary and reassess the route. No source proof, matching digest, native trace,
or successful compilation alone establishes an executable guarantee.

## Inputs and evidence inspected

The assessment uses exact snapshots, rather than treating open draft PRs as
completed source-level capabilities:

| Input | Evidence and current boundary |
| --- | --- |
| Environment [#4 / PR20](https://github.com/dkropachev/cpp-contracts/pull/20) | [Lock at `db63ef3`](https://github.com/dkropachev/cpp-contracts/blob/db63ef397b9117975343242c72792e62b2217441/environment/toolchain.lock.json): Linux amd64; image `scylladb/scylla-toolchain@sha256:14a537cf3815cfa5147ee780356d31b2dc0c3298a3a20089b88d746d4b66d299`; Clang/libclang 22.1.8; Python 3.14.8; Rust nightly-2026-08-15; Rattle/AnTT `3237c1496bb7566637d2bacf51c67d8c984d4e56`. Full Rattle bootstrap acceptance is pending at assessment time. |
| Extraction [#8 / PR22](https://github.com/dkropachev/cpp-contracts/pull/22) | [IR v1 at `acb480b`](https://github.com/dkropachev/cpp-contracts/blob/acb480b706514ed7abcec104e3e3ac4afa50502c/docs/ir/v1.md): actual Clang AST to typed machine/scalar IR; parsed-buffer, source/dependency/profile and implementation identities; source correspondence and defined-behavior obligations remain unproved. Native differential traces supplement them. |
| Verification [#9 / PR25](https://github.com/dkropachev/cpp-contracts/pull/25) | [Interface at `5bac3e5`](https://github.com/dkropachev/cpp-contracts/blob/5bac3e5ba0c1dfe3e5513f0d79205d9ecc5cb749/docs/verification/README.md) and [generator](https://github.com/dkropachev/cpp-contracts/blob/5bac3e5ba0c1dfe3e5513f0d79205d9ecc5cb749/cpp_contracts/verification/generate.py): independent IR reification into `Scalar.antt` and Rattle emission; source-contract theorem about that interpreter; universal generated Rattle contract relating results to the interpreter. Seven standalone scalar source-contract positives were checked with AnTT and both kernels; IR-to-MIR checks and the full report pipeline are still pending. This is not executable evidence. |
| Seastar | [Recorded baseline](../baselines/seastar.md), fork revision `ae7e346cdbf94d3419bd960a61cb07619673160f`. The six declared C++23/26 dev/debug/release profiles are separate claims; no whole-library executable result exists. |

The inspected #9 local standalone receipt identifies its scope as source-contract
proofs only. It retains encoded IR, exact theorem statements, both-kernel logs,
and tool/source hashes. Those development artifacts motivate the interface; they
are not accepted pinned-environment or backend-preservation evidence. The
downstream implementation must generate fresh retained evidence instead of
depending on a contributor's local build directory. Interface changes require
updating the bridge and its evidence identity, even if the JSON schema number is
unchanged.

## Route comparison

Integration effort below is a qualitative assessment of missing semantic bridges,
not a measured implementation estimate. No alternative toolchain was built or
benchmarked for this assessment.

| Route | Constructs and profiles it can address | Preservation and trust boundary | Integration effort and decision |
| --- | --- | --- | --- |
| **Generate a closed Rattle program from verification IR** | Project support is currently only the #9 unsigned scalar fragment listed below. Upstream targets x86-64 Linux; its theorem assumes x86-64-v3 and the modeled Linux environment. Rattle dev and O3 are its own backend presets, not C++ build modes. | Upstream `IsBuiltFrom`/`IsCompiledFrom` connects verified closed MIR, optimization, code generation and emitted bytes to an x86/Linux process model. C++ extraction, semantic reification, Rattle frontend and source-language correspondence are separate bridges. Bootstrap/checker, driver/build and machine-model assumptions remain. | Reuses #9's AnTT semantics and generator, and the pinned backend theorem. Substantial source/IR and process-contract composition remains. **Selected restricted pilot.** It avoids adding a second proof assistant and a separate unverified assembler/linker edge to the initial generated-program route. |
| **Compile ordinary C++ with Clang/LLVM and validate optimizations with Alive2** | Retains the production C++ compilation path; validator coverage is narrower than compiler acceptance. Alive2 validates LLVM IR transformations and explicitly excludes interprocedural transformations. | It does not establish C++/verification-IR-to-LLVM correspondence, LLVM-to-machine-code preservation, or final linking. LLVM poison/undef/UB must be related to our defined-behavior semantics. | Useful future supplement for production binaries, but several required theorem boundaries remain. The surveyed Alive2 revision targets LLVM main; compatibility with pinned LLVM 22.1.8 is untested. **Not selected as a complete executable route.** |
| **Lower verification IR to CompCert C AST, then use CompCert** | C subset, including x86-64; not a C++23/26 frontend. C++ records, lifetimes, exceptions and async need an explicit lowering, rather than inheriting support from C compilation. | Verified compilation relates CompCert C AST to Asm AST. Preprocessing/elaboration and external assembly/linking leave additional boundaries. Its documented signed-overflow semantics also differ from the project's C++ UB guards. | Requires a new C++/IR-to-CompCert semantic bridge and proof/evidence composition across AnTT and Rocq, plus executable assembly/link validation. Strong fallback for an isolated C-like fragment; **not selected initially** because it introduces more bridges while not removing the byte/link boundary. |
| **Call the real C++ object through Rattle FFI, or export generated Rattle into a C++ executable** | Can interoperate with native code within documented ABI restrictions; interoperability does not establish C++ semantics. | Upstream explicitly states that foreign contracts are axioms and the conditional verdict concerns MIR only. No backend theorem covers that executable; linker, libc and foreign implementation are trusted. Calling Rattle from foreign code requires an unproved program. | Low mechanical integration effort but fails the intended checked preservation chain. **Rejected as evidence for a proved executable.** It may support a separately labeled assumption-based experiment, never substitute for #15–#17. |

Primary comparison evidence: pinned Rattle [backend overview](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/compiler/backend/README.md),
[refinement theorem scope](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/compiler/backend/refinement/README.md),
[build theorem](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/compiler/backend/codegen/specs/Program.antt),
[configured build composition](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/compiler/backend/build/specs/Build.antt),
[foreign ABI rules](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/compiler/backend/abi/ffi/README.md),
[Bazel verdict rules](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/bazel/rules.bzl),
[Alive2 README at `6f298a4`](https://github.com/AliveToolkit/alive2/blob/6f298a474626ff2cb92782bf28aff257a49cd1d9/README.md),
and the CompCert maintainers' [theorem/compiler boundary](https://compcert.org/man/manual001.html)
and [language semantics](https://compcert.org/man/manual005.html).
The latter manual pages were inspected on the assessment date; they are
comparison references, not a locked executable toolchain selection.

## Supported claim and preservation boundaries

For a selected profile, let `C` be the actual parsed C++ body, `V` its extracted
verification IR, `S(V)` the reified semantic interpreter, `M` generated Rattle MIR,
and `B` final executable bytes. A contract proof about `S(V)` composes only when
the relations below preserve the contract's inputs, outcomes and observations.
Refinement must cover every target behavior permitted by the models, not just
one sampled execution.

```text
actual C++ buffers + AST ──#15──> verification IR V / S(V)
                                         │
                        source contract ──#9──> property of S(V)
                                         │
                                  #9 + #15
                                         ↓
                              generated Rattle MIR M
                                         │
                                    #16 + #17
                                         ↓
                         exact executable B + process claim
```

The Rattle surface program is an intermediate artifact between `V` and `M`;
its frontend lowering is trusted upstream, because the surface language lacks a
defined formal semantics. Its universal function contract must actually check
against `M`. Hashing generated source is not this check. The #9 interpreter's
reification is also currently trusted, so #15 must either check it against `V`
or expose that trust as an explicit assumption. Source/Clang-to-`V` trust is
likewise retained until #15 discharges the corresponding relation. A `proved`
source result under the source project's declared trust base does not discharge
those executable preservation obligations.

| Edge / owner | Required checked relation | Present evidence and missing work |
| --- | --- | --- |
| Actual C++ buffers/AST → `V`, #15 | Canonical target and exact parse context; C++ inputs/state/outcomes simulate IR transitions. Prove defined behavior under contract preconditions; preserve machine widths, promotions, evaluation order, cleanup and exceptional outcomes for each supported rule. | #8 extracts and fingerprints this edge, with source-located unproved obligations. Clang and extractor are currently trusted; no source-correspondence theorem exists. Checking only `V` against generated MIR leaves this edge open. |
| `V` → `S(V)` → `M`, #9/#15 | Exact IR encoding plus universal generated function correspondence to the same interpreter used by the checked source contract. Represent pre-state, result, heap/footprint and outcomes under one relation as those features are introduced. | #9 has standalone contract proofs; its checked IR-to-MIR results remain pending. A theorem about a handwritten counterpart cannot fill either relation. |
| `M` → optimized IR → code generation → bytes, #16 | Instantiate the selected backend's checked build theorem for the actual whole-program MIR, chosen preset/options, runtime configuration and emitted bytes. Preserve all observable outcomes and defined-behavior obligations. | Upstream has the theorem and backend implementation. Project-specific instantiation, artifact capture and negative mutations remain. A crate build, `.dev` target, unproved O3 object, or compilation with proofs disabled cannot fill this edge. |
| ABI / generated linker / runtime / loader, #17 | Compose function and main/process claims with calling convention, data layout, runtime and ELF loading semantics; check every reachable internal definition, model and link input. State external machine/environment assumptions. | Upstream's closed-program theorem includes its own ABI, linker/runtime and x86/Linux model. Applicability to our program must still be checked. Ordinary C++ ABI, external ELF objects, glibc, C++ exception unwinding and Seastar runtime integration are outside this route's current theorem. |
| Process observations → requested source contract, #18 | Relate actual entry inputs and observable exit/trace/state to the source contract and composed theorem, for the exact artifact and launch assumptions. | No composed Seastar executable theorem exists. An empty generated `main`, or a function eliminated because it is never called, does not demonstrate the requested executable behavior. |

### Construct and profile coverage

The effective fragment is the intersection of extraction, contract semantics,
generator, proof checker and backend support. Upstream Rattle supporting a type
does not mean this C++ extraction/proof pipeline supports it.

| Construct | #8 extraction snapshot | #9 checked-contract fragment / selected initial route |
| --- | --- | --- |
| Unsigned 32/64-bit by-value scalars; literal/return/terminal conditional; wraparound add/subtract/multiply, comparison and unsigned conversion | Represented with explicit machine types and guards. | Generator/interpreter implemented; standalone contract positives checked. Generated MIR correspondence still pending. Contracts require empty modifications and no throws. |
| Other integral widths, bool, signed arithmetic; bit operations, division, shifts; locals/loops/calls | Extraction covers many scalar cases with guards and dependency propagation. | Outside the initial #9 subset unless expressly listed in its versioned semantics. No implicit lowering, bounded-loop proof, or unproved-callee axiom is allowed. |
| Scalar heap/lifetime and scalar throw/catch/noexcept termination | Explicit #8 operations and outcomes, subject to documented restrictions and allocation assumptions. | Not supported by #9; #10 and bridge/contract extensions precede executable claims. |
| Records/members, references, arrays, nontrivial RAII/destruction/moves, templates, atomics/volatile, floating point | Unsupported semantics in the inspected IR snapshot. | Unsupported. A scalar abstraction of a record needs a proved representation relation to the actual source; it is not automatically a source contract proof. |
| Futures/coroutines, cancellation, scheduler/shard transfer, concurrency | Require #11 state and semantic extensions. | Unsupported. Rattle's language capabilities do not discharge Seastar semantics or fairness/progress premises. |

Start with `c++23-dev` extraction and a separately named Rattle proved-dev
backend configuration. Then assess C++23 debug/release and C++26 profiles
individually, and Rattle proved-O3 separately. Record actual frontend flags,
macros, target features, backend preset and any fallback. Rattle has dev/O3
presets; there is no inferred mapping from Seastar's release mode to Rattle O3.
The backend can mix baseline, quick and optimizing generators under one theorem;
a documented fallback within that proved path may be accepted if the verdict
and actual configuration are retained. A fallback to an unproved compilation or
an unsupported transformation is never accepted. LTO, PGO data, sanitizers,
instrumentation and post-link rewriting require explicit modeled coverage; they
cannot be added after checking the final bytes.

### Trusted base and external assumptions

The selected route retains AnTT's elaborator, kernels/cache/native extensions,
the Rattle source-to-MIR frontend, semantic definitions/theorem statements,
compiler bootstrap and installed binaries, proof driver, Bazel/build rules and
their trusted caches, artifact publication and digest implementation. Until
checked bridges replace them, Clang/extraction and IR reification are additional
explicit trust. Tool identities identify this base; they do not prove it correct.
Use immutable inputs and private fresh proof outputs; a stale success must not
survive an interrupted or failed build. Require the environment's accepted
bootstrap evidence and retain the actual binary provenance.

Pinned Rattle is an unmaintained research preview with documented known holes,
including cache, contract-reading and frontend issues. Its theorem ends at the
x86/Linux model, whose agreement with real machines is tested rather than
proved. The theorem permits resource aborts, including stack overflow at any
call, so even `total` does not establish useful progress or resource sufficiency.
The process may be killed and system calls may block. No timing, side-channel,
memory-budget or eventual async-completion claim follows. Review the exact
[threat model](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/docs/THREAT_MODEL.md),
[details](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/docs/THREAT_MODEL_DETAILS.md),
[backend assumptions](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/compiler/backend/refinement/README.md)
and [AnTT checker](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/antt/docs/core-checker.md).

The launch assumptions include a covered x86-64-v3 processor, a kernel behaving
as modeled Linux 6.18, sufficient startup resources, required file descriptors
and permitted syscalls/signals, no debugger/uprobe or external memory mutation,
and no special-file access that breaks the model (including symlink aliases).
Record actual CPU/kernel/launch settings and the complete upstream assumption
set, not only this summary. Fair scheduling and syscall-response premises are
separate progress assumptions. Closed-program runtime/loader model assumptions
are not permission to assume the correctness of an unknown internal C++ callee.

## Concrete pilot and stop criteria

Keep reusable generators/checkers/evidence formats here. Keep the following
Seastar sidecars, wrappers, build records and generated pilot artifacts in
`dkropachev/seastar`, based on the recorded experiment revision. Read upstream
only; publish no experiments or workflow runs to `scylladb/seastar`.

1. **Establish route integration on an actual small Seastar body.** Use
   [`seastar::max_scheduling_groups()`](https://github.com/dkropachev/seastar/blob/ae7e346cdbf94d3419bd960a61cb07619673160f/include/seastar/core/scheduling.hh#L35).
   It returns the configured `SEASTAR_SCHEDULING_GROUPS_COUNT` as `unsigned`.
   Bind its canonical Clang identity, original included header, generated config
   headers and observing TU to the actual `c++23-dev` compilation context.
   The [CMake definition](https://github.com/dkropachev/seastar/blob/ae7e346cdbf94d3419bd960a61cb07619673160f/CMakeLists.txt#L1106)
   is part of the profile, not a guessed constant. Add an adjacent contract
   fixing the result to that recorded value, with no throws or modifications.
   Extract the real definition; do not copy its body into a handwritten fixture.
   Check the #9 source-contract and MIR-correspondence obligations, then #15's
   source/IR bridge. Generate a proved closed `main` that invokes the generated
   function and whose process claim checks its result, rather than retaining
   #9's current empty-main scaffold. Build a whole-program verdict and retain
   the exact executable; run it as supplementary progress/trace evidence.
   Repeat with proved O3 only after the dev chain checks. This is a narrow route
   integration probe, not the representative gate/async pilot or #18 acceptance.
2. **Deliver the representative stateful pilot after semantic extensions.** Use
   [`seastar::gate::try_enter()`](https://github.com/dkropachev/seastar/blob/ae7e346cdbf94d3419bd960a61cb07619673160f/include/seastar/core/gate.hh#L112),
   the source suite's canonical sidecar contract and exact implementation.
   Require #10's record/lifetime/ownership rules and the necessary #9 generator
   extensions; model `_stopped`/optional engagement, `_count`, all invoked
   operations and member layout with checked representation relations. Exercise
   open/closed states and count boundaries. Specify whether count arithmetic is
   modular or excluded by an invariant; do not silently turn machine wrap into
   a mathematical increment. Prove preservation of the closed state, result and
   modification footprint for all admissible represented inputs. Model the
   construction/destruction and harness calls too. The executable's main must
   call this generated operation under checked entry invariants and establish
   its stated process observation. Concrete scenarios supplement the universal
   operation theorem. Gate closure/eventual drain needs additional future,
   scheduler and progress evidence from #11/#12; it is not obtained from this
   local transition proof.
3. **Attempt native Seastar composition only as a new route boundary.** Linking
   an original C++ gate object, using glibc/Seastar startup, or calling a C++
   optional/promise through FFI invalidates the selected closed-program theorem.
   Stop the executable claim unless #16/#17 add a checked cross-language and
   machine/link relation. Merely declaring the foreign function's contract is
   not that relation. Reassess an LLVM or direct binary validation route if an
   ordinary production Seastar executable is required.

The small probe is not yet extracted, built or checked as an executable in this
assessment. Its scalar source shape fits the planned intersection, but actual
header parsing, macro typing and no-argument generation must be checked in the
pinned environment. A failure to fit must be reported, not avoided by changing
the source body or substituting an unrelated function. The stateful gate pilot
is explicitly unsupported by the current source/backend subset.

At every stage, preserve the six public outcomes separately:

| Outcome | Executable-stage criterion |
| --- | --- |
| `proved` | Every required source/IR/MIR/build/process preservation obligation checked for the identified artifact, with the declared fixed trusted base and no additional unproved preservation or external-function assumptions. Enumerate machine-model/environment scope even here. |
| `conditional` | Supported checked relations compose only under explicitly named extra assumptions, with their scope and evidence. State exactly which preservation edge is assumed. A foreign-MIR conditional verdict must say **no checked machine-code theorem**, rather than claiming conditional machine-code preservation was checked. |
| `violated` | Retained checked counterevidence contradicts the claimed property at its stated semantic level. IR/source counterevidence alone is not a violation of a particular executable unless its preservation chain is established. |
| `unproved` | A required implemented proof has not checked, timed out, or was refused. This does not establish a bug. The current integrated executable chain is unproved. |
| `unsupported` | Missing semantic rule, construct/profile/transform/model, unresolved internal dependency, incompatible ABI, or unavailable required preservation path. Propagate through callers and artifact claims. Do not replace a missing rule by an arbitrary axiom. |
| `tool-error` | Invalid/stale/missing artifact, tool identity mismatch, crashed checker, malformed evidence or failed invocation. Never reuse an earlier success. |

A passing native test or bounded trace cannot promote any row. Do not collapse
annotation `ready` into a proof status. The report must expose outcomes at every
edge and the final claim level; one scalar proved target cannot turn unsupported
gate functions or unexamined profiles into a proved executable suite.

## Downstream evidence obligations

These are requirements for later implementations, not a schema validator or
implemented executable report API. Reuse the #8/#9 canonical identities rather
than inventing a parallel function-name matching system.

| Issue | Deliverable required to close its part of the chain |
| --- | --- |
| [#15](https://github.com/dkropachev/cpp-contracts/issues/15) | Define versioned relations among actual C++/Clang AST, `V`, `S(V)` and `M`; explicitly classify trusted bridges. Retain source-located obligations and checker statements for representative control flow/arithmetic, then heap/lifetime/exception cases when their rules exist. Check defined-behavior premises and all internal callees. Wrong operator, width/conversion, branch, cleanup or exception translations must fail, or be explicitly unsupported. Contract/source/compiler flags/model edits must invalidate results. |
| [#16](https://github.com/dkropachev/cpp-contracts/issues/16) | Instantiate and check the actual closed whole-program build theorem for dev and O3 independently; bind optimizer passes/options/fallback, code generators, MIR input, runtime config, build theorem and final bytes. Retain all proof and verdict artifacts, commands, tool versions and failures. Reject proofs-disabled builds and unsupported transformations. Wrong transformation/body/byte fixtures must not obtain a proved artifact; byte changes must fail artifact binding even if not executed. |
| [#17](https://github.com/dkropachev/cpp-contracts/issues/17) | Check calling-convention/layout/entry/exit and link/runtime composition within the selected model. Enumerate every crate/object/runtime, loader/ELF input, symbol resolution and external interface. Show why the no-foreign-code predicate holds. Add explicit allocation, unwind, assembly and syscall treatment as needed; unsupported C++ unwinding/assembly stays unsupported. Internal missing implementations cannot be external axioms. Changes to link order, runtime, ABI, models or dependencies invalidate composition. |
| [#18](https://github.com/dkropachev/cpp-contracts/issues/18) | Produce the fork-hosted source-linked representative pilot, source-suite/CLI prerequisites, contract and actual executable with a checked composed process claim. Publish immutable retained evidence and assumptions, not only an executable hash. Verify source/contract/dependency/model/toolchain/build/link/binary mutations cannot reuse assurance. Report all unsupported/conditional/progress boundaries and profiles. The scalar integration probe alone does not close this issue. |

Each immutable run needs the following evidence envelope:

- Source repository/revision/dirty state; exact parsed file-buffer snapshot,
  source and dependency fingerprints, canonical target/signature/locations;
  complete typed sidecar/model/ghost/optional proof inputs and their identities.
- Profile ID/definition and full observing compile contexts, target/data layout,
  language mode/macros/generated headers, compiler/libclang binary hashes,
  toolchain lock/container digest and actual installed tool provenance.
- Extractor/validator/semantics document and implementation identity; exact `V`
  and encoded `S(V)`; generator and generated Rattle/specification identity;
  generated MIR and transitive reachable definitions; every relation's version,
  statement, assumptions, status and checked proof artifact.
- Optimizer/backend selection and effective fallback, flags/configuration,
  optional profile data; backend theorem/checker identities and commands;
  complete crate/build/link/runtime inputs, ABI and external-model versions;
  actual linker or internal link path, ordering, resolution and runtime config.
- Exact published ELF bytes/digest and file format, process entry/observation
  theorem and launch/machine assumptions; independent source-contract,
  preservation and final-artifact statuses, source-located failures and
  counterevidence; supplementary native/differential logs labeled as tests.

Evidence composes only when the producer's output artifact and semantic relation
are exactly the consumer's inputs, with compatible assumptions and observation
meaning. Hashes establish identity, not the relation itself. A successful proof
of an unrelated or stale statement is not accepted. Changing any relevant
source, contract, dependency, model, implementation, toolchain, profile, backend
option, runtime/link input, launch assumption or final binary invalidates the
affected edge and every dependent executable result. Recheck after final
publication/copying; no stripping, patching, instrumentation or relinking may
silently replace the artifact covered by the theorem. Interrupted checks leave
no successful final report, and unexamined profiles remain unexamined.
