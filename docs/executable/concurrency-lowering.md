# Executable memory ordering, coroutine lowering & destructor verification (#205)

This document describes the reusable cross-language M2 executable preservation
layer in [`cpp_contracts/executable/concurrency_lowering/`](../../cpp_contracts/executable/concurrency_lowering/).
It extends executable-level functional verification beyond sequential scalar
correctness to cover:

1. **Memory ordering & x86-64 TSO synchronization lowering** for both **Rust**
   (`core::sync::atomic::Atomic*` / `fence`, stream publication, observation,
   and competing publication/teardown CAS) and **C++/Seastar** (`std::atomic`,
   `std::atomic_thread_fence`, and `systemwide_memory_barrier`).
2. **Coroutine & async state-machine lowering, pinning/HALO elision, wakeups,
   exact single destruction, and fairness** for both **Rust** (`Future::poll`
   discriminant states, saved loans across suspension, `Pin` address stability,
   `Waker` registration, drop flags, `Drop`) and **C++20/23 / Seastar**
   (`llvm.coro.*` / Clang-lowered ramp + `.resume` + `.destroy`, HALO
   stack-elision non-escape safety, RAII `gate::holder` / `defer` / unwind
   cleanup, and cooperative shard-reactor fairness).
3. **Extracted-artifact-bound dual-kernel AnTT replay** through `antt check src`
   and `antt-core --kernel both --allow-native-ext nat` with **zero** axioms
   (`axioms: none`) and **zero** holes (`0 with holes`).

## Architecture and modules

| Module | Responsibility |
| --- | --- |
| `extract.py` | Compiles authentic Rust (`rustc --crate-type=lib --emit=llvm-ir` / `--emit=obj`) and C++23 (`clang++ -std=c++23 -S -emit-llvm` / `-c`) artifacts plus `llvm-objdump -d -r --no-show-raw-insn` disassembly. Receipts are tagged `evidence_kind="concurrency-extraction-only"` and NEVER accepted as preservation evidence. |
| `memory_ordering.py` | Parses real LLVM IR atomic operations (`load atomic`, `store atomic`, `atomicrmw`, `cmpxchg`, `fence`, external `systemwide_memory_barrier` calls) with end-anchored ordering/syncscope parsing (immune to SSA variable names like `%release`/`%acquire`) and strict cross-thread `syncscope` allowlisting (`None` / `"system"` only). Parses x86-64 TSO machine events (`mov` loads/stores with parsed byte displacements, `xchg`, `lock` RMW, `mfence`, `lock orl $0x0, ...(%rsp)`, `sfence`, `lfence`, relocated barrier calls). Verifies partial-order strength across ALL atomic ops (including `cmpxchg` `failure_ordering`), strict IR & x86-64 event ordering (`payload < store < fence/sys_barrier < load`), no trailing payload stores after publication, competing teardown CAS synchronization, and two-location SC Dekker exclusion. |
| `coroutine_lowering.py` | Genuinely extracts lowered state-machine transitions, per-path wake registration, exact resource drop counts & drop-flag idempotence across all 5 mandatory exit paths (`completion`, `error`, `unwind`, `cancel_before_suspend`, `cancel_after_suspend`), HALO heap-allocation absence (`_Znwm`/`malloc` check), and BOTH LLVM IR AND x86-64 basic-block CFG acyclicity directly by concretely executing the real compiled `.ll` functions and analyzing the `.o` disassembly. Never trusts caller-supplied drop/wake/HALO assertions. |
| `ConcurrencyLowering.antt` | Pure constructive AnTT theory (ZERO axioms, ZERO holes) encoding the memory-ordering partial order (`acquire` and `release` strictly incomparable), x86-64 TSO lowering rules, happens-before publication & teardown, universal SC Dekker exclusion (`sc_dekker_forbids_both_miss`), coroutine transition safety, `pin_halo_ok`, `single_drop_ok` / `all_five_exits_ok`, `wake_preserved_ok`, well-founded `rank_decreases`, and stage-separated conditional progress (`progress_follows_with_fairness` + `progress_not_discharged_by_safety`). |
| `proof.py` | Generates per-artifact AnTT projects bound directly to actual extracted IR/x86-64 facts (never hardcoded tautologies), replays them through `antt check src` + `antt-core --kernel both` in a fresh private cache, cryptographically binds `ConcurrencyLoweringReceipt`, and implements fail-closed `validate_concurrency_lowering_evidence`. |

## Memory ordering & x86-64 TSO lowering semantics

The memory-ordering model preserves the exact C++11 / Rust / LLVM partial order
(not a bogus linear order):

```text
                seq_cst
                   |
                acq_rel
               /       \
          acquire     release
               \       /
                relaxed
                   |
               nonatomic
```

`acquire` and `release` are strictly incomparable (`order_ge mo_acquire mo_release = false`
and `order_ge mo_release mo_acquire = false`).

Under x86-64 TSO (Total Store Order):

- **Load-Load & Load-Store** are preserved by hardware TSO: `acquire` loads
  lower to `mov` loads (`x86_mov_load`) provided the atomic state load precedes
  the payload read in both LLVM IR and x86-64 (checked by exact struct byte
  offsets).
- **Store-Store** is preserved by hardware TSO: `release` stores lower to `mov`
  stores (`x86_mov_store`) provided the payload store precedes the atomic
  publication store in both LLVM IR and x86-64.
- **Store-Load** is **NOT** preserved by hardware TSO (store buffer reordering):
  - A `seq_cst` store REQUIRES `xchg` (implicit `LOCK`) or `lock` RMW, OR a
    plain `mov` store followed by a full hardware barrier (`mfence`,
    `lock orl $0x0, offset(%rsp)`, or `systemwide_memory_barrier`).
  - A `seq_cst` fence REQUIRES a full hardware barrier; compiler barriers,
    `sfence`, `lfence`, or omitted fences fail closed as `violated`.
  - Two-location Dekker store buffering is ruled out ONLY when both sides emit
    full SC hardware barriers (`dekker_outcome_admitted true true first_left false false ≡ false`);
    admitting store-load reordering without full fences yields a concrete
    `(left_observes=False, right_observes=False)` counterexample.
- **Competing publication & teardown**: Teardown MUST synchronize via an
  `acq_rel`/`seq_cst` `cmpxchg`/`atomicrmw` lowered to a locked x86-64
  instruction (`lock cmpxchg` / `lock xadd` / `xchg`) so teardown cannot
  reclaim or uninitialize a stream slot while an observer's acquire read is
  in flight.
- **Un-inlined internal callees**: At `-O0` (e.g., `rustc -C opt-level=0`),
  un-inlined `AtomicU8::store`/`load` wrapper calls are NEVER silently treated
  as axioms; the verifier fails closed until the atomic operations are inlined
  or verified compositionally.

## Coroutine lowering, exact single destruction & fairness

### State transitions, pinning & HALO elision

- Every lowered transition `(from_state, to_state, kind)` must lie within the
  valid state range, belong to the source-permitted transition relation, and
  NEVER exit a terminal state (`completed`, `cancelled`, `error`).
- C++23 `.resume` functions must null the frame's resume pointer at final
  suspend (`store ptr null`), and both Rust `poll` and C++23 `.resume` must
  perform explicit discriminant dispatch.
- **Self-referential / saved-loan frames & HALO elision**: Require `Pin`
  address stability across suspension points. Claiming `halo_elided=True` on a
  heap-allocating C++23 coroutine (e.g., calling `_Znwm`/`malloc` in IR or
  x86-64) fails closed as `violated`; genuine HALO stack elision is verified
  separately on non-allocating, non-escaping drivers (`seastar_coro_halo_driver`,
  via `check_halo_elision`).
- **Both LLVM IR and x86-64 CFG acyclicity**: Every lowered coroutine/future
  function is checked for acyclicity in BOTH LLVM IR basic blocks AND x86-64
  disassembly basic blocks (with noreturn terminators such as `_Unwind_Resume`
  modeled accurately), rejecting injected backward jumps or spin loops in
  either representation.

### Single destruction across all 5 mandatory exit paths

Every verified coroutine/future MUST cover ALL FIVE exit paths:

1. `completion`
2. `error`
3. `unwind`
4. `cancel_before_suspend`
5. `cancel_after_suspend`

For every acquired resource (Rust `Drop` holder / drop flag, Seastar RAII
`gate::holder`, `defer` guard), both LLVM IR and x86-64 destruction counts MUST
equal `1` (`single_drop_ok 1 ≡ true`). Omitting a drop (`0`) or double-dropping
(`2`), omitting the drop-flag/active-guard check on unwind/cancel paths, or
stripping the `destroy`/`drop` body fails closed as `violated`.

### Fairness relation & stage separation (safety vs. conditional progress)

Progress is **NEVER** discharged by safety alone:

- `progress.discharged_by_safety` is strictly `False` (both in Python and in
  the AnTT theorem `progress_not_discharged_by_safety : progress_conditional_ok true true true false ≡ false`).
- **No newly introduced infinite internal execution**: Every internal
  (non-suspending) state transition strictly decreases a well-founded `ℕ` rank
  (`rank_decreases`), AND every extracted LLVM IR basic-block CFG (`poll`,
  `drop`, ramp, `.resume`, `.destroy`) is verified acyclic.
- **Cross-level fairness relation**:
  - *Rust*: Source `Future::poll` weak fairness -> acyclic LLVM IR preserving
    waker registration before `Pending` -> x86-64 preserving wake hook &
    bounded internal steps, conditional on `#211` (Rust executor wakeup
    fairness) and `#216` (cancellation/stream notification delivery).
  - *C++/Seastar*: Source cooperative coroutine fairness -> acyclic LLVM IR
    `.resume`/`.destroy` preserving `@seastar_reactor_register_wake` ->
    x86-64 preserving wake hook & bounded internal steps, conditional on `#212`
    (Seastar cooperative shard-reactor poll queue fairness) and `#216`
    (I/O, timer, and cancellation continuation scheduling).
- Because progress depends on explicit environment/scheduler fairness premises,
  `progress.status` and `overall_outcome` are `"conditional"` even when
  `safety_status == "proved"`, `dual_kernel_replay == "proved"`, and
  `source_correspondence == "proved"`.

## Explicit trust boundaries & stop conditions

### Trust boundaries (explicitly tracked premises)

1. **`#211` (Rust async executor, timer & I/O fairness)**: Assumes the Rust
   runtime executor eventually polls every woken runnable future.
2. **`#212` (Seastar cooperative shard-reactor fairness)**: Assumes the Seastar
   shard reactor drains its runnable continuation queue without starvation.
3. **`#216` (Wakeup, timer & cancellation delivery fairness)**: Assumes awaited
   I/O, timers, or cancellation signals eventually schedule registered
   continuations/wakers.
4. **`#218` (Target hardware x86-64 TSO & Linux kernel `membarrier`)**: Assumes
   x86-64 TSO memory-ordering guarantees and OS kernel `membarrier(2)` /
   `systemwide_memory_barrier` cross-core synchronization semantics.
5. **`#219` (Extractor, disassembler & AnTT kernel TCB)**: Assumes fidelity of
   the LLVM IR / `llvm-objdump` extractors, upstream `source_correspondence`,
   and the AnTT elaborator + dual kernels (`antt-core --kernel both`) + native
   `nat` extension inside the pinned toolchain image `7702c5d1fda9`.

### Fail-closed stop conditions

Verification stops and reports `violated` or `unsupported` (never `proved`, and
rejected by `validate_concurrency_lowering_evidence`) whenever:

- Any atomic ordering is weakened (e.g., `release`/`acquire` -> `relaxed` /
  `monotonic`, `seq_cst` -> `release`), uses `syncscope("singlethread")`, or
  omits a required hardware barrier (`xchg`/`lock`/`mfence`/`systemwide_memory_barrier`).
- Payload stores/loads are reordered across publication/observation barriers in
  either LLVM IR or x86-64, or store-load reordering admits a Dekker both-miss
  counterexample.
- Competing teardown omits `acq_rel`/`seq_cst` locked CAS/RMW synchronization.
- Any coroutine resume edge corrupts a discriminant, exits a terminal state
  (`completed`, `cancelled`, `error`), breaks `Pin` address stability, or lets
  a HALO stack-elided frame escape.
- Any of the 5 exit paths is missing, omits a drop (`0`), double-drops (`>= 2`),
  or strips cleanup/drop-flag logic.
- Any internal step cycle or LLVM IR basic-block CFG backedge is injected, or
  any suspension edge drops wake registration.
- `progress.discharged_by_safety` is `True`, `evidence_kind` is non-preservation
  (`concurrency-extraction-only`, `compilation-only`, `hash-only`,
  `disassembly-only`, `differential-run-only`), or any receipt/fingerprint/
  cross-artifact binding is tampered.

## Verification commands

Run the full positive + adversarial negative test suite with **zero skips**:

```bash
# On host (auto-invokes pinned podman toolchain image 7702c5d1fda9)
python3 -m unittest tests/test_concurrency_lowering.py -v

# Directly inside pinned podman toolchain image 7702c5d1fda9
podman run --rm --userns=keep-id -v "$(pwd):$(pwd):rw" -w "$(pwd)" \
  7702c5d1fda9 python3 -m unittest tests/test_concurrency_lowering.py -v
```
