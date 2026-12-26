# Collection and shared ownership proofs

The [Rust fixture](../tests/fixtures/collections/src/lib.rs) moves opaque
inputs through one `Vec<Arc<T>>`. Its [source adapter](../cpp_contracts/rust_frontend/collections.py)
reads rustc MIR. The [AnTT model](../cpp_contracts/verification/Collections.antt)
checks each resulting path and the caller's return contract.

## Calling the checker

`verify_collections` accepts a manifest, a map from definition paths to result
contracts, a toolchain lock, a fresh output directory and pinned `ProofTools`.
Pass `package` and `target_dir` as keyword arguments. For example, select
the fixture's two-input consuming iterator and the suspended iterator with
the following contracts.

```python
expected = {
    "consume": {"0": [1, 2], "1": [0, 0]},
    "pause": {"ready": [], "resume": [], "cancel": []},
}
```

Each nonzero number names a one-based argument position. Zero denotes
`None`, and an empty list denotes no transferred owner. Tuples are read
left to right. An explicit `Some` must wrap a single strong handle.
Nested options are unsupported. A Boolean input contributes one digit in declaration order,
with zero for false. Synchronous functions without Boolean inputs use
`normal`. All assignments must be covered. Here the ordinary path returns
both payloads in order. Early return destroys the first, fails to upgrade
its weak handle and destroys the unconsumed second payload.

## What is checked

* The adapter follows MIR assignments and branch discriminants and consumes
  moved places. It recognizes direct standard library calls by crate and
  definition. For trait calls it also checks the selected implementation
  under the generic body's typing environment. A custom iterator with a
  method named `next` cannot use the vector summary. Unsupported operations
  and missing control-flow facts block derivation.
* The vector and its consuming iterator are successive owners of one logical
  storage allocation. Initially its initialized range is empty. Each push
  adds one handle at the end. Capacity is a guaranteed lower bound, starting
  at the requested capacity and growing to cover the initialized length.
  The checker makes no prediction about spare capacity or address changes.
  A shared index must identify an initialized cell in the same epoch.
  Exclusive mutation ends that epoch, even when the allocation stays put.
  `into_iter` consumes the vector. Each successful `next` removes the first
  remaining handle and transfers it to the caller. Empty iteration yields
  `None`. Drop discharges every remaining cell.
* Each `Arc::new` consumes a unique payload. The model records each handle
  with a fresh serial and the original allocation identity. The count is
  the number of live handles with that identity. Clone and successful
  upgrade add one strong handle. Downgrade creates a weak handle. A weak
  handle keeps allocation metadata alive and cannot resurrect a destroyed
  payload. Every release checks the last-owner flag against the remaining
  strong handles. Only an explicit return matching the contract may
  transfer ownership beyond the path. Missing handles, lost payloads and
  duplicate releases fail the replay.
* For an async function the checker requires a direct constructor moving
  each generic argument in declaration order into the returned coroutine.
  Synchronous wrappers and nested async blocks are unsupported.
  With one await and a final independent future argument, the checker
  covers immediate readiness, suspension then resumption and cancellation
  while suspended. It compares ownership before and after repoll and checks
  the [lowered frame and drop shim](rust-future-frames.md) separately.
  The `repeat_pending` theorem lifts an unchanged pending step to any finite
  number of repetitions. There is no claim of eventual readiness.

The checker writes the source identities and MIR block sequences to
`paths.json`. It extracts fresh Rust again after replay and requires the same
paths and identities. The safety receipt checks the generated `Replay.antt`
through both kernels with no axioms. Frame proofs have separate receipts.
Source correspondence and proof success are independent. Reversing the
returned pair still produces an accurate trace but fails the result theorem.

## Assumptions and limits

The checker trusts rustc's safe Rust borrowing rules, compiler observations
and the adapter mapping into the documented standard library summaries.
It assumes successful allocation with representable layouts and pointer
arithmetic, no count overflow, no racing owners, no reentrant interference
and normal completion of calls and destructors. Cancellation here occurs
after suspension. Arbitrary unwind paths, pointer addresses, physical
allocator internals, borrowed returns, custom allocators, user-defined
iterator implementations and loops outside the poll boundary are excluded.
The adapter accepts at most eight Boolean inputs. The reusable `Buffer`
snapshot expresses a nonnegative logical allocation, epoch, initialized
prefix, capacity and exclusive access flag. A snapshot alone establishes
no source or proof claim.

## Reproduce

Run the stable and Miri cases, then run the Python suite in the pinned
proof image for both kernel replays. Without those tools the suite skips
the two kernel tests.

```sh
cargo +stable test --manifest-path tests/fixtures/collections/Cargo.toml
cargo +nightly-2026-08-20 miri test --manifest-path tests/fixtures/collections/Cargo.toml
python3 -m unittest tests.test_rust_collections -v
```
