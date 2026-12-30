# Verification Coverage Metrics

A single **“% verified”** number is misleading: proving that a function cleans up RAII locals or `Drop` values on error is fundamentally weaker than proving that its return value satisfies a full functional postcondition *and* that the compiled machine code refines that contract.

All C++ and Rust repositories verified with `cpp-contracts` report verification quality along **five orthogonal axes**. Every metric below maps directly to source-linked, replayable JSON evidence emitted by `contracts` (`verify`, `matrix`, `gate`, `replay`, `boundaries validate`).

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
| **L2** | **Concrete Spec Ratio** *(anti-vanity metric)* | `targets_with_concrete_functional_clauses / total_annotated_targets` | Fraction of targets carrying real `requires`/`ensures`/`model` functional specifications rather than opaque placeholder annotations (`//@ antt`). High proof rates over opaque specs are vanity coverage. |
| **L3** | **Functional Source Contract** | `evidence_coverage.source_only + evidence_coverage.source_and_preservation` (`by_kind["source-contract"]`, `member-equation`, `finite-decision`) | Actual input-output behavior and state invariants proved directly from the real AST/MIR via constructive AnTT. |
| **L4** | **Executable Preservation (M2)** | `evidence_coverage.source_and_preservation` (`by_kind.preservation`) + M2 matrix checks (`matrix_report`, ELF64/PIE/bitfield/scalar checks) | Compiled LLVM IR and target x86-64 ELF64 machine code proved to refine the source contract. Under `ProofScope::Full`, a target promotes to `Conditional` (or `Proved`) **only** when both L3 (`source-contract`) and L4 (`preservation`) hold with independent check receipts. |

---

## Axis 3 — Liveness & Progress (*Does it terminate and avoid starvation/deadlock?*)

Progress is always tracked **independently from safety** (`progress.discharged_by_safety == false` is a hard fail-closed invariant across every report).

| Metric | Source Field | Interpretation |
| --- | --- | --- |
| **Tier 0 — Acyclic Sync Termination** | `progress_summary.tier0_count` (`by_kind.progress`) | Synchronous, loop-free, SCC-acyclic functions independently proved terminating via `asynchronous/Temporal.antt::descend`. Functions with loops or unverified recursion stay honestly unproved without an explicit ranking function. |
| **Tier 1 — Async / Coroutine Fair Resumption** | `progress_summary.tier1_count` (`by_kind.progress`) | Suspending `async fn` / C++20 coroutines proved under explicit cooperative executor/reactor fairness premises (`runnable_eventually_polled`, `wake_eventually_delivered`) backed by `Temporal.antt::compose` + `Temporal.antt::propagate`. |
| **Tier 2 — Protocol & Concurrent-Sync Fair Progress** | `protocol_progress.protocol_count` + `progress_summary.tier2_count` | Stateful concurrency/retry/pool/networking protocols proved via fair Büchi leads-to (`G(trigger -> F target)`) AND per-function C-3 `//@ progress assumes(...) eventually(...)` concurrent-sync protocols (e.g. `peer_eventually_signals_or_drops` for `std::thread::join` / `std::barrier::arrive_and_wait`) backed by dual-kernel `Temporal.antt::compose`/`cases` + omission refutation `Temporal.antt::propagate`. |
| **Omission-Refutation Rate** | `verified_omission_lassos / required_fairness_premises` (`protocol_progress.omission_counterexample_total`) | Must be **100%**: omitting *each* required fairness premise must yield a concrete fair Büchi lasso counterexample, proving every fairness assumption is genuinely needed and non-vacuous. |

---

## Axis 4 — Trust & Closure Surface (*How much is assumed vs. proved?*)

| Metric | Source Field | Interpretation |
| --- | --- | --- |
| **Dual-Kernel Axioms / Holes** | `dual_kernel.terminal_passed`, `allow_axioms_used`, `allow_holes_used`, `axioms_none_count` | Must be **0 axioms, 0 holes** across both independent AnTT kernels (`antt` and `antt-core --kernel both`). |
| **Interprocedural Closure Ratio** | `(closure_summary.closed_acyclic_count + closure_summary.closed_concurrent_protocol_count) / exits_verified_count` (scorecard fields `closure_closed_acyclic_min` + `closure_closed_concurrent_protocol_min` when > 0) | Two strictly disjoint closure tiers (zero contamination, zero double-counting): **`closed_acyclic_count`** tracks strictly single-thread, non-blocking, acyclic Tarjan SCC closure; **`closed_concurrent_protocol_count`** tracks functions performing or calling verified Tier 2 C-3 concurrent-sync protocols (`join`, `arrive_and_wait`) under `#219` `environment/scheduler-and-resource-starvation` (verdict capped at `Conditional`, `unconditional_proved == false`). Always rendered separately as `acyclic + concurrent-protocol`. |
| **Boundary Exposure (`#219`)** | `boundary_audit.entry_count`, `boundary_audit.violation_count`, matched `#219` boundary IDs | Explicit inventory of unverified external boundaries (ordinary Clang/rustc codegen, libc/glibc, OS syscalls, hardware/DPDK, third-party FFI). Any active `#219` boundary caps the strongest achievable verdict at `Conditional` (`unconditional_proved == false`). |

---

## Axis 5 — Integrity & CI Sustainability (*Can the proofs be trusted and maintained?*)

| Metric | Source Field | Interpretation |
| --- | --- | --- |
| **Mutation Kill Rate** | Mutation suite report (`killed / total_mutants`) + CI tamper controls (`altered_source`, `altered_matrix`) | Fraction of deliberately injected code/contract bugs and forged receipts rejected fail-closed. Guardrail against vacuous verifiers. |
| **Clean-vs-Incremental Replay Equivalence** | `equivalence.equivalent` (`mismatches == []`) and `--verify-against-source --strict` replay pass | Must be **100%** (`true`): warm incremental runs must produce semantically identical verdicts, assumptions, boundaries, and obligations to a clean cold run. |
| **Warm Cache Hit Rate** | `gate_report.budget.summary.warm_cache_hit_rate` (`warm_cache_hits / total_targets`) | Fraction of full `Conditional`/`Proved` targets reused from the content-addressed proof cache on a warm pass (target threshold `>= 0.85`). Naturally remains low while most targets have only L1/L3 evidence without L4 preservation. |
| **Cold / Warm Time & Peak RSS Budgets** | `clean_elapsed_ms`, `warm_elapsed_ms`, `gate_report.budget.checks` (`peak_memory_kib`) | Verifies that whole-library verification and replay stay within declared CI wall-clock and memory limits. |

---

## Single-Meaning Verdict Taxonomy

Every target carries a single unambiguous `ProofStatus` (strictly disjoint from `AnnotationStatus` `ready` / `pending`):

| Verdict | Scope | Cached (`Full`)? | Blocks Gate? | Meaning & Required Evidence |
| --- | --- | --- | --- | --- |
| `proved` | Executable body | Yes | No | Implemented definition with real body proved at both L3 (`source-contract`) and L4 (`preservation`) with zero external assumptions and zero active `#219` boundaries. |
| `conditional` | Executable body | Yes | No | Implemented definition with real body proved at L3 + L4 under explicit assumptions or active `#219` boundaries (`unconditional_proved == false`). |
| `non-callable` | Non-body declaration (`L0`) | Yes | No | Explicitly deleted C++ declaration (`= delete`), verified statically uncallable by Clang AST (`explicitlyDeleted == true`) + dual-kernel AnTT declaration-hygiene receipt (`DeclarationWitness`). Zero runtime code; never inflates L1/L3/L4. |
| `interface-contract` | Non-body declaration (`L0`) | Yes | No | Pure-virtual / abstract interface declaration (`= 0` or bodyless trait method), verified by Clang AST (`pure == true`) + well-formed contract + dual-kernel AnTT declaration-hygiene receipt (`DeclarationWitness`). Concrete overrides refine it separately; never inflates L1/L3/L4. |
| `assumed-boundary` | Non-body declaration (`L0`) | Yes | No *(caps `unconditional_proved = false`)* | Bodyless `extern` / foreign ABI declaration explicitly registered in `#219` `boundaries.toml` with required assumptions + dual-kernel AnTT declaration-hygiene receipt (`DeclarationWitness`). An unregistered bodyless `extern` MUST stay `unproved`. |
| `unproved` | Missing / partial proof | **Never** | **Yes** | Target lacks a complete proof (including unregistered bodyless `extern` declarations or targets with only L1/L3 partial evidence under `ProofScope::Full`). |
| `unsupported` | Verifier gap | **Never** | **Yes** | Actual verifier gap on code that needs a proof (e.g. unverified compiler/runtime construct or incomplete dependency closure). Always blocks `whole_project_complete`. |
| `violated` | Refuted contract | **Never** | **Yes** | Concrete counterexample or contract violation detected. |
| `tool-error` | Infrastructure failure | **Never** | **Yes** | Tooling, toolchain, or integrity error (exit code `2`). |

**Overall Verdict Precedence:**
`tool-error` > `violated` > `unsupported` > `unproved` > `conditional` *(if any `conditional`, any `assumed-boundary`, or any `#219` boundary entry is present)* > `proved`.
`non-callable` and `interface-contract` never drag `overall_verdict` to `unsupported` or `unproved`, and `Kind::Declaration` can never be mixed with any executable `Kind` (`exit`, `source-contract`, `preservation`, `progress`).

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
| **4. Trust** | `#219` Boundaries & Verdict Cap | `B` entries, `0` violations | Max verdict: `Conditional` |
| **5. Integrity** | Replay Equivalence & CI Budgets | `equivalent == true`, RSS/time | Warm cache hit rate: `%` |
```

## Reporting Rules

1. **Never conflate annotation readiness with proof status** (`ready` sidecars/annotations are `unproved` until discharged by real extraction and dual-kernel AnTT).
2. **Never collapse L1–L4 into one headline percentage**; always report L2 (concrete spec ratio), L3 (`source-contract`), and L4 (`preservation`) explicitly alongside L1 (`exit`).
3. **Never count safety as progress** (`progress.discharged_by_safety == false` must hold in every report).
4. **Never promote `#219` boundaries to unconditional `Proved`** (`unconditional_proved == false` whenever an active external/compiler/runtime boundary applies).
5. **Keep target-repository scorecards in the target repository** (for example, in `<target-repo>/contracts/ci/coverage-gate.md`), not in `cpp-contracts`.
