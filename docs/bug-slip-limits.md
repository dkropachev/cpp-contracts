# What a verification condition can establish

A verification condition (VC) asks whether a particular set of premises implies a goal on a path through a function. The paired benchmark checks the C++ CFG pipeline on a finite set of examples. Its rates apply only to those cases. For a production target, check that the run extracted the intended definition from the current translation unit, lowered the actual clauses and body, and checked the resulting theorems. A passing inventory, exit audit or test suite alone cannot establish a functional postcondition. The C++ structural audit can identify contradictions and report unsupported clauses even when the semantic engine has no translation of the body.

## How to read the proof

The solver proposes a result for each VC. For a refutation, replay the model against the original premises and goal. For a proof, the emitter translates the VC into a universally quantified integer theorem checked by both AnTT kernels. A strategy label, path or digest cannot discharge a goal.

The emitter also supports a conservative translation for some machine expressions. It can represent a narrowing cast or low-bit mask by a bounded remainder, express unsigned division by a positive constant using two inequalities, and check an unsigned product bound using a division guard. It can replace an unknown product by any value in the destination range or drop a quantified *premise*. This strengthens the obligation. Every original counterexample must still satisfy the translated premises and violate the translated goal. The translator is part of the trusted base. The kernel checks the translated theorem. Unsupported goals and rejected proofs provide no semantic proof credit.

## 1. Checks available on supported C++ CFGs

The following checks depend on the lowering, enabled engines, supplied contracts and available alias, lifetime and range facts. A category in this list does not imply that every instance of that bug can be detected.

### 1.1 Implicit C++ Language-Safety & Async-Lifecycle VCs (VC-5)

Enabled by default on every lowered C++ `CfgFunction`:

| Category | Automatic Obligation | Representative Bug Families Caught |
| --- | --- | --- |
| **Arithmetic Safety** | Unsigned subtraction underflow (`a >= b`, unless explicitly opted in via `//@ allows_wrap`), signed integer overflow (`+`, `-`, `*`, `/`, `%`, unary `-`, shifts), allocation multiply & `align_up` wrap-around (`count * elem_size`, `(n + align - 1) & ~(align - 1)`), unguarded narrowing conversions, rounding-to-zero loop progress, and wrap-safe unsigned loop guards | Packet header `pkt_len - data_offset` underflow; allocator `count * elem_size` and `align_up` wrap-around; truncation loops (`step = rem / 4`) |
| **Memory, Buffer & Initialization Safety** | `memcpy`/`memmove` bounds against known buffer capacity, known-length array indexing bounds, non-null pointer dereference (`ptr != nullptr`), path-sensitive definite initialization of locals, C-string NUL termination before `strlen`, and returned byte-slice initialization | Stack/fixed-buffer `memcpy` overflow; unguarded `p->field` null dereference; uninitialized branch reads |
| **Exception-Safety Framing & Invariants** | Class invariants on **both** normal and exception-unwind exits, zero escaping exceptions from `noexcept` / `extern "C"` / async-error-callback functions, non-RAII holder leak detection on early-error/unwind paths, and moved-from object invariants | Refcount/deleter `append` mutating state before throwing allocation; slab partial-registration corrupting invariants on unwind; leaking raw handles on error return |
| **Async Object-Lifecycle & Exclusivity** | Dangling `[&]` / unguarded movable-`this` captures escaping into async continuations or surviving across `co_await`, container reallocation invalidating held references/iterators, destructor pending-op preconditions, and overlapping async-write exclusivity | Async continuation `[&]` / raw `[this]` use-after-free; held `vec[0]` reference invalidated by `push_back` or `co_await`; destructor closing active I/O |
| **Assertions, Enums & Atomics** | Mandatory `assert(cond)` reachability/validity checks, exhaustive fail-closed `enum` `switch` dispatch, `std::atomic` acquire/release pairing, and strict-aliasing pointer type-punning checks | Missing `switch` case silently falling through on overloaded/mode dispatch; relaxed atomic publish/consume races; `(uint32_t*)` strict-aliasing punning |

### 1.2 Untrusted-Input Taint & Resource-Bound VCs (VC-7)

Triggered automatically whenever parameters or fields are marked `//@ untrusted` (with optional `//@ max_alloc`, `//@ max_entries`, `//@ max_body_size` ceilings):

- **Bounded allocation (`BoundedAllocation`)**: tainted sizes flowing to `malloc`/`calloc`/`realloc`/`operator new`/`resize`/`reserve` must satisfy `0 <= size <= max_alloc`.
- **Bounded tainted indexing (`BoundedTaintedIndex`)**: tainted indices reaching `table[idx]` or shard dispatch must satisfy `0 <= idx < count` (catches off-by-one `idx > count` bugs with exact boundary witness `idx == count`).
- **No remote-triggered aborts (`NoTaintedAbort`)**: `assert()` / `abort()` / `std::terminate()` must be unreachable under all untrusted wire inputs.
- **Bounded collection & cache growth (`BoundedCollectionGrowth`)**: untrusted loops or wire caches invoking `push_back`/`emplace`/`insert` must enforce `size < max_entries`.
- **Framed body limits & request smuggling (`FramedBodyLimit`)**: rejects `uint64_t` wrap-around bypassing body caps and rejects conflicting `Content-Length` + `Transfer-Encoding` framing.
- **ReDoS, path traversal & FD flags (`NoTaintedRegex`, `PathTraversal`, `FdSecurityFlags`)**: rejects tainted regex patterns and uncapped regex inputs, enforces separator-safe path containment, and requires `O_CLOEXEC`/`O_NOFOLLOW`/`O_EXCL` on FD/FS creation sinks.

### 1.3 Execution-Domain Concurrency Safety & Fair Liveness VCs (VC-8)

Triggered via `//@ domain` annotations (`shard_local`, `cross_shard_atomic`, `immutable_after_publish`, `non_blocking_reactor`) and concurrency liveness obligations:

- **Cross-shard / thread-affinity data races (`CrossShardDataRace`)**: rejects plain non-atomic writes to `cross_shard_atomic`, post-publish writes to `immutable_after_publish`, and unguarded writes to foreign `shard_local` objects.
- **Cross-shard teardown barriers (`TeardownBarrier`)**: requires a dominating cross-shard barrier (`invoke_on_all`, `barrier_wait`, `join_all`, or `all_shards_destroyed`) before reclaiming or recycling shared IDs/slots/handles.
- **Non-blocking reactor domain (`NonBlockingDomain`)**: rejects reachable blocking syscalls (`fsync`, `pread`, `sleep`, `fcntl(F_SETLKW)`), blocking locks (`std::mutex::lock`), or FDs opened without `O_NONBLOCK` inside `non_blocking_reactor` functions.
- **Cancellation, throttle-release & close-queue fair liveness (`AbortWakesWaiters`, `DestroyReleasesThrottles`, `ClosePreservesEof`)**: catches abort-while-backpressured deadlocks, permanent parent-supergroup throttle leaks on destroy, and dropped EOF markers on full bounded queues — returning a concrete CFG counterexample **and** a fair-cycle Büchi lasso witness while enforcing `progress.discharged_by_safety == false`.

---

## 2. What Requires an Independent Specification (Where Bugs Can Slip)

Automatic safety, taint, and concurrency checks **cannot** know your application's business rules, wire protocol semantics, or custom state-machine intent when the buggy code is simultaneously:

1. **Memory-safe** (no OOB, null deref, UAF, or uninitialized reads),
2. **Arithmetic-safe** (no underflow, overflow, or narrowing UB),
3. **Exception- and leak-safe** (no escaping `noexcept` throws or leaked handles),
4. **Taint-bounded** (no unbounded allocation or remote abort), and
5. **Race-free and deadlock-free**.

### Concrete Examples of Pure Specification-Intent Bugs

| Bug Class | Why Automatic VCs Pass | Required Independent Specification |
| --- | --- | --- |
| **Control-frame protocol reply bug** | Echoing `opcode = PING (9)` instead of `opcode = PONG (10)` is completely memory-safe, arithmetic-safe, and deadlock-free. | `//@ provenance rfc`<br>`//@ ensures opcode == 9 ==> self.reply_opcode == 10 && self.reply_len == req_len` |
| **Wrong HTTP / RPC status code** | Returning `200 OK` on a malformed header instead of `400 Bad Request` violates no C++ language rule. | `//@ provenance rfc`<br>`//@ ensures !valid_header ==> result == 400` |
| **Preemption / scheduling policy intent** | Eagerly returning `ready` before checking `need_preempt` is type-safe and overflow-free. | `//@ provenance bug-regression`<br>`//@ ensures self.need_preempt ==> result == 0` |
| **Data-structure representation intent** | Forgetting to adjust `prefix_len` during `trim_prefix` or failing to reclaim cancelled FIFO tombstones stays within machine integer bounds until an explicit class invariant checks it. | `//@ provenance independent`<br>`//@ invariant self.prefix_len <= self.len`<br>`//@ invariant self.live_count + self.dead_slots == self.storage_len && self.storage_len <= self.max_storage` |

### Why Self-Inferred Specs (`//@ provenance inferred`) Cannot Catch Intent Bugs

Mechanically synthesized specifications (`contracts infer-specs`, tagged `//@ provenance inferred`) extract postconditions directly from the existing implementation's AST/CFG. If the implementation mistakenly echoes `PING` instead of `PONG`, an inferred spec faithfully records `self.reply_opcode == opcode` and **tautologically confirms the buggy code**.

For that reason, `contracts scorecard` exposes **`independent_spec_ratio`** on Axis 2 (Depth L2):

```text
independent_spec_ratio = (independent + rfc + bug-regression) / total_targets
```

An inferred spec is useful for regression-pinning existing behavior and bootstrapping L3 coverage, but it is **never** counted as an independent specification.

---

## 3. Closed-Loop Bug-Refutation Workflow

Use the same independent specification on both revisions. Check that its premises hold for the failing example and remain reachable on the fix.

```text
bug-scan / RFC / incident report
        │
        ▼
1. Encode independent contract in sidecar
   (`//@ provenance independent | rfc | bug-regression`)
        │
        ▼
2. Run VC prover on the UNFIXED code
   ──► MUST fail with `ProofStatus::Violated` + concretely verified
       counterexample (`eval_vc_under_model == ViolatesGoal`, inputs,
       field values, and failing CFG path)
        │
        ▼
3. Apply the fix in source code
        │
        ▼
4. Re-run VC prover + dual-kernel AnTT (`antt` + `antt-core --kernel both`)
   ──► MUST pass with `TheoremStrength::SemanticVcProved`, `0/0` axioms/holes
       (and `progress.discharged_by_safety == false` for liveness)
        │
        ▼
5. Record pair in refutation benchmark & attach to `contracts scorecard`
   ──► Tracks `independent_spec_ratio` (Axis 2) and
       `vc_bug_refutation_rate` (Axis 5), failing CI on regression
```

### Step-by-Step Verification Discipline

1. **Red first (refutation before fix)**: Never merge a new `//@ provenance bug-regression` or `//@ provenance rfc` contract without observing it **refute** the unfixed implementation with a concrete counterexample. A contract that passes on both the buggy and fixed code is too weak to guard the bug.
2. **Green second (constructive discharge)**: Apply the fix and verify that the exact same contract discharges with `TheoremStrength::SemanticVcProved` and a sealed `0/0` dual-kernel AnTT receipt (`antt` + `antt-core`).
3. **Continuous Axis 5 gating**: Run `contracts --container never cpp vc-benchmark > benchmark.json` with the pinned tools and feed its sealed `vc-refutation-benchmark-report` JSON into `contracts scorecard --vc-benchmark <path> --baseline <prev.json> --fail-on-regression`. Any drop in `vc_bug_refutation_rate` or `fixed_pass_rate` fails the scorecard gate immediately.

---

## 4. Evidence required for a passing result

Check each of the following before treating a result as a verified production property.

1. **Zero silent clause drops (`unlowered_clause_count`)**: If any `requires`, `ensures`, `ensures_on_throw`, or `invariant` clause cannot be lowered into symbolic VCs, `unlowered_clause_count > 0` blocks L3 discharge and fails scorecard integrity checks if paired with a `proved` or `conditional` verdict.
2. **Fail-closed unsupported IR (`UnsupportedIrConstruct`)**: Encountering an unsupported C++/MIR construct emits `ProofStatus::Unsupported` (`VcOutcome::Unsupported`) instead of silently skipping the statement or fabricating a passing check.
3. **Explicit proof strength (`TheoremStrength`)**: `contracts verify` and `contracts scorecard` strictly separate `TheoremStrength::StructuralAstAudit` (shallow structural checks) from `TheoremStrength::SemanticVcProved` (full symbolic VC discharge backed by a verified `0/0` dual-kernel AnTT receipt). Structural audits are never disguised as semantic VC proofs.
4. **Concrete model replay**: Before emitting `VcOutcome::Refuted(cex)`, the solver evaluates `eval_vc_under_model(&vc.premises, &vc.goal, &vc.free_vars, &model)` against the original, unsimplified VC and requires `ModelEvalOutcome::ViolatesGoal`. The benchmark runner and scorecard reject any case claiming `buggy_refuted == true` without `buggy_model_verified == true`.
5. **Safety never discharges progress (`progress.discharged_by_safety == false`)**: All liveness checks (Tier 0/1/2 and VC-8 cancellation/throttle/close-queue liveness) discharge through `Temporal.antt` with explicit fairness premises and omission-refutation lassos, capping fair liveness verdicts at `ProofStatus::Conditional`.
6. **Honest TCB accounting (`unconditional_proved == false`)**: Whenever any active `unverified-tcb` boundary, `assumed-boundary` target, residual dependency boundary, or external assumption exists, whole-repo `unconditional_proved` MUST remain `false`.
7. **Zero axioms, zero holes (`0/0`)**: Both `antt` and `antt-core --kernel both` must agree with `allow_axioms_used == false`, `allow_holes_used == false`, and `axioms_none_count == shown_theorems.len()`.

---

## Related Documents

- [Verification Coverage Metrics (`contracts scorecard`)](verification-metrics.md)
- [Canonical `v0.1.0` Schema Inventory](schemas-v0.1.md)
- [CLI Reference](cli.md)
