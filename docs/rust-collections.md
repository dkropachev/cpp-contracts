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
  An indexed clone requires a previously issued loan in the current epoch.
  Exclusive mutation ends that epoch, even when the allocation stays put.
  `into_iter` consumes the vector. Each successful `next` removes the first
  remaining handle and transfers it to the caller. Empty iteration yields
  `None`. Drop discharges every remaining cell. After destruction starts,
  the only permitted steps are dropping another cell and closing storage.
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
The durable `report.json` distinguishes `checked`, `unproved`, `unsupported`
and `tool-error`. Unsupported operations and failed compiler invocations
leave source correspondence unproved.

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

One cold positive run in the pinned proof image took **45.35 seconds** and
peaked at **1,398,595,584 bytes** of container memory. This measured elapsed
time with Python's monotonic clock and the cgroup's `memory.peak`, with
three CPUs, three Cargo jobs and a 10 GiB limit. The run included a fresh
compiler helper build, two extractions, all eight paths in the five fixture
functions, the frame transfer and the repeated-pending theorem through
both kernels. It excluded the negative controls and runtime tests. This
single observation is workload dependent.

## Reproduce the driver integration

Run from the verifier root with `DRIVER` pointing to a local driver fork
containing the pinned revision. This temporary client uses real
`SerializedRequest` payloads with distinct stream numbers. It checks
storage identity, byte order, early return and weak-handle expiry on
stable and Miri. The ownership theorem treats each payload as opaque.
Serialization and frame contents are exercised by these runtime checks.

```sh
set -eu
work=$(mktemp -d)
mkdir -p "$work/driver" "$work/client/src"
git -C "$DRIVER" archive 92a398bd935d2c5048ae7e9bf0a100b57e528926 |
    tar -xf - -C "$work/driver"
cat >"$work/client/Cargo.toml" <<TOML
[workspace]
[package]
name = "frame-client"
version = "0.1.0"
edition = "2024"
[dependencies]
collections = { path = "$PWD/tests/fixtures/collections" }
scylla-cql = { path = "../driver/scylla-cql" }
TOML
cat >"$work/client/src/lib.rs" <<'RS'
#[test]
fn request_buffers() {
    use collections::{borrow, consume, empty, upgrade};
    use scylla_cql::frame::{SerializedRequest, request::options::Options};
    use std::sync::Arc;
    let request = |stream| {
        let mut r = SerializedRequest::make(&Options, None, false).unwrap();
        r.set_stream(stream);
        r
    };
    let first = request(1);
    let addr = first.get_data().as_ptr();
    let (head, tail) = consume(first, request(2), false);
    let head = head.unwrap();
    assert_eq!(addr, head.get_data().as_ptr());
    assert_eq!(head.get_data(), request(1).get_data());
    assert_eq!(tail.unwrap().get_data(), request(2).get_data());
    assert_eq!(Arc::strong_count(&head), 1);
    let weak = Arc::downgrade(&head);
    drop(head);
    assert!(weak.upgrade().is_none());
    let (a, b) = consume(request(1), request(2), true);
    assert!(a.is_none() && b.is_none());
    assert!(empty::<SerializedRequest>().is_none());
    assert_eq!(borrow(request(3)).unwrap().get_data(), request(3).get_data());
    assert_eq!(upgrade(request(4)).unwrap().get_data(), request(4).get_data());
}
RS
cargo +stable test --manifest-path "$work/client/Cargo.toml"
cargo +nightly-2026-08-20 miri test --manifest-path "$work/client/Cargo.toml"
```
