# Code-generation evidence development

This component is **unproved**. No checked executable-preservation result has
been produced. Issue 16 remains open. The accepted route is
[closed generated Rattle](../route.md), with the pinned x86-64/Linux backend.

`cpp_contracts.executable.codegen.assess` orchestrates the existing fresh-source
verifier and AST-model preservation assessment. It accepts the source root,
compilation database, profiles, toolchain lock, fresh output directory, concrete
`ProofTools` and source/profile selection options. It accepts no saved report,
handwritten Rattle counterpart, command or claimed proof status as its input.

Two independent full-verification runs use dev and O3 with whole-program
optimization. Both disable whole-build retries. Individual generator declines
can still select another generator; actual notes must remain visible. A preset
describes the pinned policy, not proof that every function was optimized. The
shared verifier owns bounded backend configuration, generation and checking.

After a successful shared full check, the collector reads its actual Bazel
`RattleVerdict` action and transitive inputs. Sliced, trial, foreign-image,
axiom-bearing and unproved actions are rejected. It replays the action with
only its output changed and `--mir` added, retaining the actual verified MIR.
Another replay changes only the output and adds `--notes`, retaining a separate
executable and compiler fallback diagnostics for that invocation. Diagnostics
absent from the original build are not attributed to it.
It retains `checked`, `checked.verdict`, `checked.theorem`, compiler identity,
arguments/environment, selected action inputs and logs. ELF bytes are captured
without executing them.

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
verification outcomes and assumptions. Unsupported source, incomplete internal
dependencies, absent tools and failed proof checks cannot become executable
success. No source termination or eventual async completion is inferred.

`require_current_artifacts` checks retained generated/backend inputs, compiler,
output bytes and logs. It neither authenticates caller JSON nor certifies its
semantic claims. New source assessment requires a fresh run. Parser and
byte-mutation tests use synthetic metadata and inert files; they establish no
optimization proof or successful Rattle invocation.

## Remaining acceptance

- Run actual dev and O3 full checks using the accepted environment and final
  dependencies. The current full bootstrap is still running.
- Retain and independently inspect the actual source/IR/MIR relation, build
  theorem instantiation, kernel evidence and exact emitted bytes.
- Establish a nontrivial entry/process claim reaching the source target. The
  scalar verifier's empty `main` cannot demonstrate that the source function
  contributes to an executable pilot.
- Compose source-to-compiler-IR evidence with the selected backend theorem and
  issue 17's ABI/link/runtime/process treatment.
- Exercise incorrect transformation/body fixtures with real proof failures;
  source, contract, model, compiler, flag, MIR and binary mutations must
  invalidate affected evidence. A failed proof alone stays unproved.
- Retain target/profile, pass policy and fallbacks, runtime settings, trusted
  components, assumptions and unsupported boundaries.
- Complete mandatory review/fix cycles, current checks, final dependency
  integration and the final main-targeted PR before merge.
