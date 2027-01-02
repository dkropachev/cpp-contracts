# Verification Coverage Metrics

A single **“% verified”** number is misleading: proving that a function cleans up RAII locals or `Drop` values on error is fundamentally weaker than proving that its return value satisfies a full functional postcondition *and* that the compiled machine code refines that contract.

All C++ and Rust repositories verified with `cpp-contracts` report verification quality along **six orthogonal axes**. Every metric below maps directly to source-linked, replayable JSON evidence emitted by `contracts` (`verify`, `matrix`, `gate`, `replay`, `boundaries validate`).

---

## Axis 1 — Breadth (*How much of the codebase is examined?*)

| Metric | Formula / Source Field | Interpretation |
| --- | --- | --- |
| **Total Target Inventory** | `expanded_profile_target_entries` (`sum` of targets across all declared profiles) | Complete denominator of live targets across all declared build/profile/feature configurations. |
| **Definition Coverage** | `checked_targets / implemented_definitions` (`scoped_obligations.checked_targets` excluding bodyless forward declarations) | Fraction of real implemented functions/methods backed by fresh AST/MIR extraction and dual-kernel AnTT evidence. |
| **Inventory Coverage** | `scoped_obligations.checked_targets / (checked_targets + missing_targets)` | Fraction of the full expanded profile-target inventory carrying any scoped evidence. |
| **Profile / Feature Matrix Coverage** | `examined_profiles / declared_profiles` (and active feature-interference components examined) | Confirms `#ifdef`, sanitizer (`debug`/`dev`/`release`), standard (`c++23`/`c++26`), and Cargo `cfg` feature combinations are covered rather than silently omitted (`unexamined-profile` blocker = 0). |

---

## Axis 2 — Depth (The Proof Pyramid) (*How strong is the proof per target?*)

Never average weak and strong proofs together. Report the stacked breakdown across all five levels:

| Level | Metric | JSON Source / Kind | What it establishes |
| --- | --- | --- | --- |
| **L0** | **Declaration & Hygiene** | `evidence_coverage.declaration_only` (`by_kind.declaration`), verdicts `non-callable` / `interface-contract` / `assumed-boundary` | Sidecar/annotation is attached, bound to live source, lint-clean, and non-body declarations are classified into single-meaning verdicts (`= delete` -> `non-callable`, `= 0` -> `interface-contract`, `#219`-backed `extern` -> `assumed-boundary`), strictly disjoint from executable L1/L3/L4 counts. |
| **L1** | **Exit / Cleanup / Boundary Safety** | `by_kind.exit` (plus `ownership`, `source-safety`) | Exception-safety (`throws false` compliance), panic/unwind LIFO RAII / `Drop` cleanup, coroutine/async frame cleanup, and `#219` FFI/external boundary accounting. |
| **L2** | **Concrete Spec Ratio & Provenance** *(anti-vanity metrics)* | `targets_with_concrete_functional_clauses / total_annotated_targets` + `independent_spec_ratio` (`independent + rfc + bug-regression` over total targets via `//@ provenance`) | Fraction of targets carrying real `requires`/`ensures`/`model` functional specifications rather than opaque placeholder annotations (`//@ antt`), paired with `independent_spec_ratio` so mechanically synthesized `//@ provenance inferred` specs never masquerade as independent specifications. |
| **L3** | **Functional Source Contract** | `evidence_coverage.source_only + evidence_coverage.source_and_preservation` (`by_kind["source-contract"]`, `member-equation`, `finite-decision`, `l3_structural_ast_audits`, `l3_semantic_vc_proved`, `unlowered_clause_count`) | Actual input-output behavior and state invariants proved directly from the real AST/MIR via constructive AnTT. Explicitly distinguishes `structural-ast-audit` from `semantic-vc-proved`, and fails closed whenever any `requires`/`ensures`/`ensures_on_throw`/`invariant` clause cannot be lowered (`unlowered_clause_count > 0` never claims L3 discharge). |
| **L4** | **Executable Preservation (M2)** | `evidence_coverage.source_and_preservation` (`by_kind.preservation`) + M2 matrix checks (`matrix_report`, ELF64/PIE/bitfield/scalar checks) | Compiled LLVM IR and target x86-64 ELF64 machine code proved to refine the source contract. Under `ProofScope::Full`, a target promotes to `Conditional` (or `Proved`) **only** when both L3 (`source-contract`) and L4 (`preservation`) hold with independent check receipts. |

---

## Axis 3 — Liveness & Progress (*Does it terminate and avoid starvation/deadlock?*)

Progress is always tracked **independently from safety** (`progress.discharged_by_safety == false` is a hard fail-closed invariant across every report).

| Metric | Source Field | Interpretation |
| --- | --- | --- |
| **Tier 0 — Synchronous Termination** | `progress_summary.tier0_count` (`by_kind.progress`) | Rust checks a return derivation for each reachable block and every supported direct call. A rank annotation alone gives no credit for cyclic control flow. |
| **Tier 1 — Async / Coroutine Fair Resumption** | `progress_summary.tier1_count` (`by_kind.progress`) | Rust proves resumption from a wake at an extracted pending state to the next poll. This does not establish completion. Scheduling uses the explicit cooperative executor/reactor fairness premises (`runnable_eventually_polled`, `wake_eventually_delivered`) backed by `Temporal.antt::compose` + `Temporal.antt::propagate`. |
| **Tier 2 — Protocol & Concurrent-Sync Fair Progress** | `protocol_progress.protocol_count` + `progress_summary.tier2_count` | Stateful concurrency/retry/pool/networking protocols proved via fair Büchi leads-to (`G(trigger -> F target)`) AND per-function C-3 `//@ progress assumes(...) eventually(...)` concurrent-sync protocols (e.g. `peer_eventually_signals_or_drops` for `std::thread::join` / `std::barrier::arrive_and_wait`) backed by dual-kernel `Temporal.antt::compose`/`cases` + omission refutation `Temporal.antt::propagate`. |
| **Omission-Refutation Rate** | `verified_omission_lassos / required_fairness_premises` (`protocol_progress.omission_counterexample_total`) | Must be **100%**: omitting *each* required fairness premise must yield a concrete fair Büchi lasso counterexample, proving every fairness assumption is genuinely needed and non-vacuous. |

### Rust call and drop proofs

The driver visits every reachable MIR successor, including cleanup blocks.
For a closure call it records the nested definition or the instantiated
`FnOnce` adapter. For a nontrivial drop it follows the compiler's instantiated
drop glue to its field drops and `Drop::drop` implementation. Two invocations
of the same shim retain distinct incoming sites. A virtual method call stays
open even when the trait provides a panic-free default implementation.
Unknown dispatch, unresolved glue and unsupported shim effects block an
unconditional result.

Each build links direct calls and destructors by rustc definition and provider
hash. A provider valid only within a single compiler invocation cannot supply a
proof to another crate. A supporting library lemma alone cannot discharge a
callee's guarantee. For a nontrivial `requires` clause, the caller needs a
`mir_call_preconditions` receipt from both kernels. The verifier constructs
this check from the site's argument intervals, difference constraints and
domain facts. It cannot use a normal-path argument fact for a cleanup call.
A public function with a nontrivial precondition stays conditional, including
when both kernels prove its scalar contract. The scorecard can count an
internal invocation as proved when its caller proves the actual arguments
and the callee's only premise concerns external callers.

The verifier processes strongly connected components after their callees.
For recursive calls it replays the simultaneous `mir_cfg_returns` induction
against the current bodies and matches every internal call site. Each member
also needs its own exit and contract proofs. A cycle supported only by its
members' summaries retains the delegated boundary. The verifier rebuilds
these relationships after every cache lookup, separately for each build
cell. Safety closure never grants a progress result.

The `--require-closed-calls` gate fails when a delegated obligation remains.
An external declaration cannot discharge a workspace obligation. The gate
does not supply human approval for specifications or prove that compilation
preserved a body. The scorecard keeps those dimensions separate.

### Rust termination evidence

Use `contracts verify --manifest-path Cargo.toml --require-progress` to
require a separate progress proof for every selected Rust target. Explicit
violations fail even when the option is absent. A computed source verdict
stays separate from the gate result. The report preserves the affected
edges, rank and progress outcome. A declared `!` loop with no normal MIR
return is identified as non-returning and gets no termination credit.
An `exits(unwind)` contract leaves progress open. A target that declares
both `decreases` and `progress` also stays open because a single progress
record cannot prove both obligations. Clean and cached runs use the same rule.

The compiler records reachable MIR blocks and loop edges in the safety report.
A `mir_cfg_returns` receipt proves normal return for the covered control flow.
Direct calls require the resolved definition and provider from the same
extraction. The proof includes both the callee and the continuation. A change
to any expanded callee invalidates the caller's proof cache entry.

For concrete calls in acyclic synchronous code, the extractor can also
supply `mir_safety.finite_returns`. These graphs use drop-elaborated local
MIR and the optimized MIR that rustc exposes for dependency items. The
compiler resolves the instance and substitutes its arguments. Each graph
records the definition, provider, substitution, compiler stage and MIR
digest. The proof input includes this entire observation, including branch
labels. The two kernels check the resulting return derivation. This relies
on the pinned compiler for MIR extraction and instance selection.

Each reachable switch arm needs a return proof. The only default that may
be omitted is an empty `Unreachable` block after a fresh enum discriminant
test whose explicit arms cover every declared tag. The checker compares the
two sets and rejects missing or duplicate labels. An ordinary call can only reference
an earlier graph whose entry already has a return proof. The definition,
provider and substitution recorded at the call must match that graph.
Every graph and every recorded block must be reachable from the selected
entry.

Unsigned saturating subtraction has a separate return rule. The compiler
must identify the inherent unsigned operation and show that the pinned
sysroot wrapper passes both inputs in order to the compiler intrinsic
and returns its result directly, without an unwind successor. The graph
records the wrapper's definition, provider, MIR digest and integer width.
The rule models the intrinsic as truncated natural subtraction. Both kernels
check that the result fits the unsigned width for all input pairs and that
the caller's continuation returns. A diverging continuation still fails.

The finite graph also handles two kinds of checked integer operations
on widths up to 64 bits. A constant shift needs a strict bound on the
amount. For signed negation after an unsigned bitwise mask and a
same-width cast, both kernels check by induction on the bits that the
masked word is at most the mask. A mask below the sign bit therefore
excludes the signed minimum. Each rule also requires a return proof
for the successor of the assertion.

The extractor reads the comparison, operand widths and actual operation
on the unique success edge. It records a separate `checked_asserts`
inventory in each graph, including instantiated callees. The replay
checks the block, successor, kind, width and literal at every site.
Regenerate older extractions without this inventory. A variable shift,
a mask that admits the sign bit or a missing guard cannot use these rules.
When rustc disables overflow checks, it can emit ordinary arithmetic
without an assertion. Progress then describes that compiled profile only.

Dependency MIR lacks source-level unsafe block markers. The extractor
checks inlined function signatures as well as direct calls, even when the
optimizer removed the call instruction. It examines typed projections and
rejects raw dereferences, unions, unsafe fields, unchecked arithmetic,
transmutation and unsupported intrinsics. These checks concern the MIR
rustc supplies. They cannot establish that dependency source code contains
no unsafe blocks.

This analysis stops at 256 basic blocks or 12 active definitions. Unresolved
calls, unavailable bodies, inline assembly, nontrivial destructors, asserts
and cycles leave this rule unavailable. It cannot discharge an iterator
rank, a recursive descent or an async progress contract. A normal-return
proof in the MIR model supplies no memory safety or code generation proof.

For a cyclic body, inspect `loop_progress.backedges` and `loop_progress.ranked`.
The compiler follows local copies, an unsigned positive guard, and the value
flow to the next iteration. It accepts the predecessor of a positive counter
and the tail of a nonempty shared slice. An explicit parameter rank must match
the outer counter. Inner loops may start with any natural bound. The verifier
proves them first and requires the outer counter to decrease after each
complete inner traversal. The receipt binds each header, latch and rank local
to the MIR digest. Both kernels check the lower bound and strict descent.

A recursive group uses one induction over its reachable definitions. The
zero case must return, each positive path must pass the predecessor to the
resolved callee, and each continuation must return. This proves termination
in the MIR model assuming adequate stack space. Recursion involving other
argument transfers, unaccounted cleanup, arbitrary branches, dynamic dispatch
and loops without a supported measure stay open. A scheduler proof only
establishes a subsequent poll under its stated assumptions.
A [cooperative response proof](rust-waker.md#completion-and-cancellation-of-nested-cooperative-futures)
checks the poll outcomes and release paths for an explicitly declared
`CompletedOrCancelled` goal, under three recorded service premises.

---

## Axis 4 — Trust & Closure Surface (*How much is assumed vs. proved?*)

| Metric | Source Field | Interpretation |
| --- | --- | --- |
| **Dual-Kernel Axioms / Holes** | `dual_kernel.terminal_passed`, `allow_axioms_used`, `allow_holes_used`, `axioms_none_count` | Must be **0 axioms, 0 holes** across both independent AnTT kernels (`antt` and `antt-core --kernel both`). |
| **Interprocedural Closure Ratio** | `(closure_summary.closed_acyclic_count + closure_summary.closed_concurrent_protocol_count) / exits_verified_count` (scorecard fields `closure_closed_acyclic_min` + `closure_closed_concurrent_protocol_min` when > 0) | Two strictly disjoint closure tiers (zero contamination, zero double-counting): **`closed_acyclic_count`** tracks strictly single-thread, non-blocking, acyclic Tarjan SCC closure; **`closed_concurrent_protocol_count`** tracks functions performing or calling verified Tier 2 C-3 concurrent-sync protocols (`join`, `arrive_and_wait`) under `#219` `environment/scheduler-and-resource-starvation` (verdict capped at `Conditional`, `unconditional_proved == false`). Always rendered separately as `acyclic + concurrent-protocol`. |
| **Boundary Exposure (`#219`)** | `boundary_audit.entry_count`, `boundary_audit.unverified_tcb_boundaries`, `boundary_audit.specification_premises`, `boundary_audit.violation_count`, matched `#219` boundary IDs | Explicitly separates genuinely unverified external code/toolchains (`boundary_class = "unverified-tcb"`: ordinary Clang/rustc codegen, libc/glibc, OS syscalls, hardware/DPDK, third-party FFI, generated parsers, unexamined build dimensions) from domain/liveness/environment premises (`boundary_class = "specification-premise"`: silent remote peers, arbitrary caller callbacks, scheduler fairness, fatal hardware/OOM faults, cooperative reactor deadlines). Whole-repo `unconditional_proved` MUST stay `false` whenever `unverified_tcb_boundaries > 0`, any `assumed-boundary` target, or any external assumption exists. |
| **Per-Target `Proved` vs. `Conditional`** | `proved_pure_targets`, `conditional_tcb_targets` (in gate & scorecard `trust`) | Pure, self-contained functions backed by full L3 + L4 evidence with zero external assumptions and zero matched `unverified-tcb` boundaries honestly carry per-target `ProofStatus::Proved` (`proved_pure_targets`). Any target matching an `unverified-tcb` boundary (including a matching profile-wide compiler boundary) or carrying external assumptions MUST stay `Conditional` (`conditional_tcb_targets`, never `Proved`). |

---

## Axis 5 — Integrity & CI Sustainability (*Can the proofs be trusted and maintained?*)

| Metric | Source Field | Interpretation |
| --- | --- | --- |
| **Mutation Kill Rate** | Mutation suite report (`killed / total_mutants`) + CI tamper controls (`altered_source`, `altered_matrix`) | Fraction of deliberately injected code/contract bugs and forged receipts rejected fail-closed. Guardrail against vacuous verifiers. |
| **VC Bug Refutation Rate** | `integrity.vc_bug_refutation_rate` (`buggy_refuted / total`, plus `vc_refutation_summary` via `--vc-benchmark <path>`) | Fraction of paired `(buggy, fixed)` real-C++ VC benchmark fixtures whose buggy variant fails with a concretely verified counterexample (`eval_vc_under_model == ViolatesGoal`) while the fixed variant passes with `SemanticVcProved` and `0/0` dual-kernel AnTT. Regressions fail `--fail-on-regression`. See [`docs/bug-slip-limits.md`](bug-slip-limits.md). |
| **Clean-vs-Incremental Replay Equivalence** | `equivalence.equivalent` (`mismatches == []`) and `--verify-against-source --strict` replay pass | Must be **100%** (`true`): warm incremental runs must produce semantically identical verdicts, assumptions, boundaries, and obligations to a clean cold run. |
| **Warm Cache Hit Rate** | `gate_report.budget.summary.warm_cache_hit_rate` (`warm_cache_hits / total_targets`) | Fraction of full `Conditional`/`Proved` targets reused from the content-addressed proof cache on a warm pass (target threshold `>= 0.85`). Naturally remains low while most targets have only L1/L3 evidence without L4 preservation. |
| **Cold / Warm Time & Peak RSS Budgets** | `clean_elapsed_ms`, `warm_elapsed_ms`, `gate_report.budget.checks` (`peak_memory_kib`) | Verifies that whole-library verification and replay stay within declared CI wall-clock and memory limits. |

---

## Axis 6 — Specification adequacy

The scorecard reconciles candidates, approvals and mutation totals with
the individual receipts. `expectation_coverage` includes the number of
expectation and profile pairs, missing campaigns, skipped sites, outcome
counts and gate gaps. A zero denominator is unmeasured. A smaller mutation
inventory or more unresolved outcomes require baseline review. These
consistency checks do not replace fresh replay of the report.

The C++ scorecard reads `expectations.adequacy` from the gate report. Compare the following counts separately. Zero counts in a report without expectation evidence convey no assurance.

| Counts | Interpretation |
| --- | --- |
| `candidates`, `accepted`, `approvals`, `stale_approvals` | Current inventory, trusted baseline, verified independent reviews and invalidated reviews |
| `independent_evidence`, `satisfiable`, `non_vacuous` | Entries with independently reviewed evidence files and checked specification witnesses |
| `implication_proved`, `source_proved`, `executable_proved` | Entries with the corresponding evidence across every applicable profile |
| `required_mutations`, `detected_mutations` | Generated non-equivalent or unresolved edits per expectation and profile, and the subset with checked behavioral counterexamples |
| `conflicts`, `unsupported` | Detected conflicts and incomplete property checks |

See [Behavioral expectations](expectations.md) for supported claims and current limits.

---

## Rust target scorecards

For each Cargo profile, `rust_profiles` joins verdicts to compiler target IDs
and parsed annotations from `rust_builds`. Each build is keyed by its compiler
evidence digest. Missing, repeated or unmatched target IDs fail the join.
The report seal protects the supplied inventory. Establishing freshness and
scope also requires replaying verification on the intended source and builds.

### Replaying the compiler inventory

The `rust-replay` CI job compiles two Cargo profiles with different
definitions. It runs the reports in both orders and compares the
clean and warm receipts for each run. After a successful test, open
`rust-inventory/inventory.json` in the
`contract-proof-rust-replay-<run-id>-<attempt>` artifact to see the
compiler identities, targets, emitted instances, receipt digests and
individual rejection diagnostics. These records cover the regression
workspace. A production scorecard still requires fresh extraction from
the production checkout.

The same artifact contains `rust-inventory/limits.json`. The limits test
weakens a postcondition in one profile, then compares verification using
the existing proof cache with a fresh run that bypasses the cache. The
receipts must agree for the edited source. The report records the cache
decisions, commands, configured thresholds, measured values and exit codes.

With one of two functional obligations proved, the edited profile meets
a 50% floor. It fails a 51% floor and a ceiling of zero outstanding
obligations in separate runs, even when compared with an identical
baseline. Restoring the postcondition raises coverage to two of two.
These comparisons test the threshold rules. They grant no specification
approval or executable proof.

Run both checks in the pinned image with the built compiler wrapper.

```sh
mkdir -p build/rust-inventory
CONTRACTS_RUST_INVENTORY_EVIDENCE="$PWD/build/rust-inventory" \
CPP_CONTRACTS_DRIVER_BIN="$PWD/rust/driver/target/debug/cpp-contracts-rustc-driver" \
  cargo test --locked --manifest-path rust/Cargo.toml -p contracts-cli \
    --test rust_replay -- --ignored compiled_profiles_reconcile absolute_limits_on_live_builds
```

### Reading a target

Each target has five independent obligations. The JSON, table and Markdown
outputs show applicability, status, assumptions and the matching kernel
receipt digests and theorems. All five apply to every live definition.
Source evidence provides no checked exemptions. An absent annotation or proof
therefore leaves a gap in the denominator.

Each outstanding dimension has a `reason` in JSON and a **Reason** column in
the human reports. For example, a method with only `ensures(true)` can have a
checked exit proof and still show `No nontrivial postcondition` under
functional correctness. A violation, unsupported obligation or tool error
identifies the affected check. Proved and conditional obligations omit
`reason`. Their proof references and any assumptions remain visible.

The optional target `diagnostic` preserves the original verifier message.
It can describe several checks, so it appears once above the dimension rows.
Only the checked receipts and recorded premises determine proof credit.

| Dimension | Required evidence |
| --- | --- |
| Safety | A checked MIR safety or exit proof, or a scalar contract that also proves successful execution |
| Functional correctness | A nontrivial compiler-extracted postcondition and the corresponding checked source theorem |
| Progress | A separate MIR return derivation, or the conditional polling theorem and both premise omission checks |
| Specification adequacy | Independently approved requirements from a trusted integration baseline and their checked adequacy evidence |
| Executable preservation | A checked proof linking that source obligation to the compiled executable |

Both AnTT kernels must pass with zero axioms and holes for each credited
proof. A scheduling premise appears only on the progress obligation.
External source assumptions stay attached to the affected source proofs.
Each build and profile counts `proved`, `conditional` and `outstanding`
separately. Their sum for each dimension is exactly its target count.
The project totals count each target once per profile, including for the
specification denominator. Only the explicitly named per-profile minima use
the smallest count. A profile comparison checks unconditional coverage
separately from the total with assumptions.

Each build's `source` summary separates `proved_pure_targets` from
`conditional_tcb_targets` and records L1 exit, ownership and safety
counts. A definition with both safety and functional proofs contributes
once to the source total. The primary verification domain determines the
L1 category when a target has several safety proofs. The build's `tier2_protocols` counts
conditional progress proofs that use a premise beyond the default
scheduling assumptions. These two counts let the verifier check project
totals even when the comparison baseline omits individual target rows.

A general library identity or a specialization theorem that assumes the
generic law provides no proof of the method's postcondition. The scorecard
keeps that functional obligation open and counts any independently checked
exit proof under safety. A structural theorem about restoring a future's
state, forwarding a poll or selecting a concrete callee leaves the return
value and progress of the caller open unless each has its own proof.

The Rust `trust.overall_verdict` summarizes the source verification reports.
Those reports carry neither independent human approvals nor executable
proofs. The last two dimensions remain unproved and both
`whole_project_complete` and `unconditional_proved` stay false, even with a
passing artifact accounting matrix. Comparison baselines can omit the detailed
rows while retaining their digest, all build totals and all denominators.

In the pinned proof image, run the same compiler-backed test as CI. It
compares a fresh run with a warm replay and checks that removing a progress
receipt or substituting an exit proof for a postcondition fails.

```sh
CPP_CONTRACTS_DRIVER_BIN=/workspace/rust/driver/target/debug/cpp-contracts-rustc-driver \
  cargo test --manifest-path rust/Cargo.toml -p contracts-cli --test rust_replay \
  -- --ignored reconcile_live_dimensions
```

To repeat the cross-obligation controls on production code, use an unfiltered
report that includes an async polling proof with checked exits and a
functional proof.

```sh
CONTRACTS_RUST_REPORT=/absolute/path/to/verify.json cargo test \
  --manifest-path rust/Cargo.toml -p contracts-gate --test rust_dimensions \
  -- --ignored --nocapture
```

---

## Single-Meaning Verdict Taxonomy

The full coverage gate uses the following `ProofStatus` values. A Rust source scorecard reports them separately for each obligation. Annotation readiness remains independent.

| Verdict | Scope | Cached (`Full`)? | Blocks Gate? | Meaning & Required Evidence |
| --- | --- | --- | --- | --- |
| `proved` | Executable body | Yes | No | Implemented definition with real body proved at both L3 (`source-contract`) and L4 (`preservation`) with zero external assumptions and zero matched `#219` / `unverified-tcb` boundaries. Reported per target in `proved_pure_targets` even when other targets or repo-level `unverified-tcb` boundaries keep whole-repo `unconditional_proved == false`. |
| `conditional` | Executable body | Yes | No | Implemented definition with real body proved at L3 + L4 under explicit assumptions or matched `#219` boundaries (`conditional_tcb_targets`; caps whole-repo `unconditional_proved == false`). |
| `non-callable` | Non-body declaration (`L0`) | Yes | No | Explicitly deleted C++ declaration (`= delete`), verified statically uncallable by Clang AST (`explicitlyDeleted == true`) + dual-kernel AnTT declaration-hygiene receipt (`DeclarationWitness`). Zero runtime code; never inflates L1/L3/L4. |
| `interface-contract` | Non-body declaration (`L0`) | Yes | No | Pure-virtual / abstract interface declaration (`= 0` or bodyless trait method), verified by Clang AST (`pure == true`) + well-formed contract + dual-kernel AnTT declaration-hygiene receipt (`DeclarationWitness`). Concrete overrides refine it separately; never inflates L1/L3/L4. |
| `assumed-boundary` | Non-body declaration (`L0`) | Yes | No *(caps `unconditional_proved = false`)* | Bodyless `extern` / foreign ABI declaration explicitly registered in `#219` `boundaries.toml` with required assumptions + dual-kernel AnTT declaration-hygiene receipt (`DeclarationWitness`). An unregistered bodyless `extern` MUST stay `unproved`. |
| `unproved` | Missing / partial proof | **Never** | **Yes** | Target lacks a complete proof (including unregistered bodyless `extern` declarations or targets with only L1/L3 partial evidence under `ProofScope::Full`). |
| `unsupported` | Verifier gap | **Never** | **Yes** | Actual verifier gap on code that needs a proof (e.g. unverified compiler/runtime construct or incomplete dependency closure). Always blocks `whole_project_complete`. |
| `violated` | Refuted contract | **Never** | **Yes** | Concrete counterexample or contract violation detected. |
| `tool-error` | Infrastructure failure | **Never** | **Yes** | Tooling, toolchain, or integrity error (exit code `2`). |

**Overall Verdict Precedence:**
`tool-error` > `violated` > `unsupported` > `unproved` > `conditional` *(if any `conditional`, any `assumed-boundary`, any external assumption, or any `unverified-tcb` boundary entry is present)* > `proved`.
`non-callable` and `interface-contract` never drag `overall_verdict` to `unsupported` or `unproved`, and `Kind::Declaration` can never be mixed with any executable `Kind` (`exit`, `source-contract`, `preservation`, `progress`).

### `#219` Boundary Classes (`unverified-tcb` vs. `specification-premise`)

Every entry in `boundaries.toml` carries an explicit (or `boundary_kind`-derived) `boundary_class`:

- **`unverified-tcb`**: External binaries/FFI (`external-trusted-component`), unverified optimizing compilers (`unverified-toolchain`), build-time generated code (`generated-code-boundary`), and unexamined configuration dimensions (`unexamined-configuration-dimension`). Cannot be downgraded to `specification-premise` in `boundaries validate` or `boundaries diff`. Any active `unverified-tcb` entry forces whole-repo `unconditional_proved == false`, and any target matching an `unverified-tcb` boundary can never promote to `Proved`.
- **`specification-premise`**: Irreducible domain, liveness, or environment premises (`impossible-unconditional-guarantee`) such as silent remote peers, arbitrary caller callbacks, cooperative reactor deadlines, scheduler starvation, or abrupt process/hardware faults. Never counted as unverified external code, while still requiring explicit assumptions and `progress.discharged_by_safety == false` on matching targets.

---

## Standard Scorecard Template

Every repository milestone, wave PR, or release status update should report the full scorecard rather than a single percentage:

```markdown
| Axis | Metric | Value | Notes |
| --- | --- | --- | --- |
| **1. Breadth** | Definition / Inventory Coverage | `checked / total` (`%`) | Profiles examined: `N/N` |
| **2. Depth (L1)** | Exit / Cleanup / Boundary (`Kind::Exit`) | `count / total` (`%`) | Dual-kernel `Cleanup` + `External` |
| **2. Depth (L2)** | Concrete Spec Ratio | `concrete / annotated` (`%`) | Non-opaque functional specs |
| **2. Depth (L3)** | Functional Source Contract (`Kind::SourceContract`) | `count / total` (`%`) | Real AST/MIR functional proofs |
| **2. Depth (L4)** | Executable Preservation (`Kind::Preservation` / M2) | `count / total` (`%`) | LLVM IR + x86-64 ELF64 refinement |
| **3. Progress** | Tier 0 + Tier 1 (`Kind::Progress`) | `count / total` (`%`) | `discharged_by_safety == false` |
| **3. Progress** | Tier 2 Protocols & Omission Refutation | `P/P` protocols (`L/L` lassos) | 100% non-vacuous fairness |
| **4. Trust** | Dual-Kernel Axioms / Holes | `0 / 0` | `antt` + `antt-core` |
| **4. Trust** | Interprocedural Closure Ratio | `closed / checked` (`%`) | Tarjan SCC acyclic closure |
| **4. Trust** | `#219` Boundaries & Verdict Cap | `B` total (`T` `unverified-tcb`, `P` `specification-premise`), `0` violations | Whole-repo `unconditional_proved == false` while `T > 0` |
| **4. Trust** | Per-Target Verdicts | `X` `proved` (pure) \| `Y` `conditional` (TCB/assumptions) | Pure L3+L4 targets vs. TCB/assumption-bound targets |
| **5. Integrity** | Replay Equivalence & CI Budgets | `equivalent == true`, RSS/time | Warm cache hit rate: `%` |
| **5. Integrity** | VC Bug Refutation Rate (`vc_bug_refutation_rate`) | `100.0%` (`N/N` buggy refuted, `N/N` fixed verified) | `0/0` dual-kernel AnTT, verified concrete counterexamples |
```

## Reporting Rules

1. **Never conflate annotation readiness with proof status** (`ready` sidecars/annotations are `unproved` until discharged by real extraction and dual-kernel AnTT).
2. **Never collapse L1–L4 into one headline percentage**; always report L2 (concrete spec ratio), L3 (`source-contract`), and L4 (`preservation`) explicitly alongside L1 (`exit`).
3. **Never count safety as progress** (`progress.discharged_by_safety == false` must hold in every report).
4. **Never promote `unverified-tcb` boundaries to `Proved` or `specification-premise`** (`unconditional_proved == false` whenever `unverified_tcb_boundaries > 0`, any `assumed-boundary` target, or any external assumption exists; `boundaries diff` rejects downgrading `unverified-tcb` to `specification-premise`).
5. **Keep target-repository scorecards in the target repository** (for example, in `<target-repo>/contracts/ci/coverage-gate.md`), not in `cpp-contracts`.

---

## Generating & Comparing Scorecards

Generate and compare sealed 6-axis scorecards natively via [`contracts scorecard`](cli.md#scorecard--6-axis-verification-coverage-scorecard):

```bash
contracts scorecard --verify verify-summary.json [--matrix exec-rust.json] \
  [--vc-benchmark vc-benchmark.json] \
  [--baseline prev-scorecard.json --fail-on-regression] \
  --format markdown --output scorecard.md
```

See [`docs/schemas-v0.1.md`](schemas-v0.1.md#61-verificationscorecard-contracts-scorecard) for the frozen JSON schema, [`docs/bug-slip-limits.md`](bug-slip-limits.md) for automatic VC coverage vs. independent specifications, and [`docs/quickstart.md`](quickstart.md) for full end-to-end C++ and Rust workflows.
