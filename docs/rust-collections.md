# Collection and shared ownership proofs

## Inline MIR contracts for sequence operations

Use the [inline contract macro](rust-contracts.md) on a function in the
crate being verified. The same contract applies to a mutable slice or a
mutable `Vec` of unsigned integers.

```rust
#[contract(
    requires(buf.len >= 3), modifies(buf),
    ensures(result == old(buf[1]) && replaced(buf[1], x))
)]
pub fn replace(buf: &mut [u8], x: u8) -> u8 {
    let prev = buf[1];
    buf[1] = x;
    prev
}

#[contract(modifies(it), ensures(result == old(it.get(0)) && it == old(it.tail())))]
pub fn advance<'a>(it: &mut std::slice::Iter<'a, u8>) -> Option<&'a u8> {
    it.next()
}
```

`replaced(buf[k], x)` requires exactly one write to index `k` with the
second argument's value. All other cells, their order and the length must
stay unchanged. Use the shown conjunction to require the previous value
as the return. The length lower bound must imply the requested index is
valid. For an immutable read, use `requires(buf.len >= 1)` with
`ensures(result == buf[0])`. The arguments can have other names.

The iterator contract observes the sequence of remaining references.
`get(0)` returns the first reference or `None`. The tail of an empty
sequence is empty. A nonempty step must return the original first
reference and leave exactly the suffix. The equation quantifies over all
cells. In particular, a singleton step leaves an empty sequence.

### Evidence and limits

The rustc driver follows each local, reference, field, checked index,
load, store and call destination on the unique path to return. A proof
requires a complete path through all blocks. The
[AnTT definitions](../rust/crates/contracts-antt/antt/verification/Structured.antt)
evaluate each bounds check, the result, the final ordered cells and the
sequence of writes. For an indexed update the proof quantifies over a
prefix of the required length and an arbitrary suffix. This checks
preservation beyond every index observed in the function. The same
model checks record reconstruction from unsigned fields in declaration
order against `copy_of(arg0)`.

Vector indexing and iterator advancement use the traits, concrete
implementation identities and receiver types that rustc resolves.
The contracts for these standard library operations remain explicit
external assumptions, so the results are conditional. Intrinsic slice
operations and direct record transfers need no such assumptions.
Each proof records the MIR digest, block and statement locations,
lowered equation and kernel receipt. Counterexamples include the
violated obligation, path, input and observed bindings. To expose
constant substitutions, replay assigns different values to each input
and skips literals in the trace. Only the quantified equation can prove
the contract. A failed kernel check retains the equation and the MIR
observation even when replay has no concrete witness.

On a cache hit the verifier regenerates the projects from the current
compiler evidence and contract. It checks the theorem names and source
digests against the kernel receipts, replays the external assumptions
and checks any independent exit obligation. A new counterexample, an
unsupported operation or a missing proof invalidates the previous
success even if the cache entry itself has a valid checksum.

The scorecard reconstructs the expected theorem and input digest from
each fresh build and checks its premises. These checks grant no approval,
progress or executable preservation credit. Acceptance still requires
[independent review](expectations.md#review-and-acceptance) against a
trusted integration baseline.

The sequence model accepts straight-line operations over unsigned
integer cells, literal indices, records of up to 64 fields, a required
prefix of 1 to 64 cells and at most 128 events. The input sequence can
be arbitrarily long. Unsupported statements, unresolved calls, custom
iterators and incomplete traces cannot discharge this obligation.
Standalone window, map, set and codec lemmas give no source credit
for matching method names or operation counts.

### Reproduce the checks

Inside the pinned proof image, run the live CLI test from the verifier
checkout. It compiles and executes empty, singleton and longer examples,
compares clean and cached receipts, and compiles each mutation separately.
It also checks rejection of missing evidence, a substituted proof and
removed external assumptions.

```sh
git rev-parse HEAD
(cd rust/driver && cargo build --locked)
RUSTC_RECEIPT_DRIVER="$PWD/rust/driver/target/debug/cpp-contracts-rustc-driver" \
    cargo test --locked --manifest-path rust/Cargo.toml -p contracts-cli \
    --test rust_sequences -- --ignored --nocapture
```

## Partial consumption and rollback

Use one guarded postcondition for every truncation length and one for
all longer inputs. This reader commits the first byte even when the
second byte is missing.

```rust
#[contract(
    modifies(input),
    ensures(
        (old(input.len()) == 0 ==> result == err(0) && input == old(input)) &&
        (old(input.len()) == 1 ==> result == err(1) && input == old(input.tail())) &&
        (old(input.len()) >= 2 ==> result == ok(old(input[1])) &&
            input == old(input.tail().tail()))
    )
)]
pub fn read_pair(input: &mut &[u8]) -> Result<u8, u8> {
    let [_, rest @ ..] = *input else { return Err(0) };
    *input = rest;
    let [second, tail @ ..] = *input else { return Err(1) };
    *input = tail;
    Ok(*second)
}
```

For transactional rollback, require `input == old(input)` on both error
paths. The implementation must restore the saved cursor or delay advancing
it. If a second argument `out: &mut [u8; N]` receives writes, also declare
`modifies(out)`. Each path must require `out == old(out)` or specify every
slot once, for example `out[0] == old(input[0]) && out[1] == old(out[1])`.
These clauses describe the committed state. Temporary writes followed by
restoration are allowed. The result payload and output bytes may refer to
valid entry bytes in either argument or use decimal byte literals.

The [compiler pass](../rust/driver/src/transaction.rs) follows both sides
of each slice length test. It resolves direct `Result` constructors and
matches from their rustc identities, propagates payloads, and records the
block path and each cursor or array write, including explicit cleanup on
early returns. Every used input place contributes a minimum length even if
a later write overwrites it. A fixed array access needs a statically
successful bounds check.

The [proof generator](../rust/crates/contracts-verify/src/rust_mir/functional/transaction.rs)
compares the observed decision tree with the separately parsed guards and
postconditions. Both AnTT kernels check the bounds, variant, payload,
consumed count, remaining slice and complete output for every input.
The final length case quantifies over an arbitrary suffix. Progress
requires its own control-flow theorem. For a body with checked indices
or a resolved discriminant, it uses the union of the compiler's paths
to a return. A cycle or incomplete path cannot supply this theorem.

This model accepts acyclic safe functions returning `Result<u8, u8>`.
Use prefix slice patterns, constant array indices, and explicit cleanup
assignments. The limit is 16 prefix bytes, 16 output slots, 16 nested
length tests, 64 writes per path and 256 block visits including branch
expansion. Unsupported operations, including calls, user destructors
and unwind cleanup, leave the obligation open. No external assumptions
are used. Acceptance of requirements still needs
[independent review](expectations.md#review-and-acceptance). The proof
does not establish preservation in a compiled executable.

Run the [live test](../rust/crates/contracts-cli/tests/rust_transactions.rs)
in the pinned proof image. It checks complete and short inputs, recovery
with replenished input, stale cache entries and the scorecard. For each
mutation it compares the clean and cached verdicts and prints the input,
violated clause, MIR path, writes and observed state.

```sh
git rev-parse HEAD
(cd rust/driver && cargo build --locked)
RUSTC_RECEIPT_DRIVER="$PWD/rust/driver/target/debug/cpp-contracts-rustc-driver" \
    cargo test --locked --manifest-path rust/Cargo.toml -p contracts-cli \
    --test rust_transactions -- --ignored --nocapture
```

## Shared ownership proofs

The [Rust fixture](../tests/fixtures/collections/src/lib.rs) moves opaque
inputs through one `Vec<Arc<T>>`. The native Rust source adapter in
`contracts-frontend-rust` reads rustc MIR, and the
[AnTT model](../rust/crates/contracts-antt/antt/verification/Collections.antt)
checks each resulting path and the caller's return contract.

## Calling the checker

Invoke verification via `cargo contracts verify` (or `contracts-verify` in Rust),
supplying the manifest, target contracts, toolchain lock, fresh output
directory, and pinned dual-kernel AnTT binaries. For example, select
the fixture's two-input consuming iterator and the suspended iterator with
the following JSON contracts:

```json
{
  "consume": {"0": [1, 2], "1": [0, 0]},
  "pause": {"ready": [], "resume": [], "cancel": []}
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

Run the stable and Miri cases, then run the native Rust verification suite in
the pinned proof image for both kernel replays.

```sh
cargo +stable test --manifest-path tests/fixtures/collections/Cargo.toml
cargo +nightly-2026-08-20 miri test --manifest-path tests/fixtures/collections/Cargo.toml
cargo test --manifest-path rust/Cargo.toml --locked -p contracts-frontend-rust -p contracts-verify
```

One cold positive run in the pinned proof image took **45.35 seconds** and
peaked at **1,398,595,584 bytes** of container memory. This measured elapsed
time with a monotonic clock and the cgroup's `memory.peak`, with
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
frame-codec = { path = "../target-repo/frame-codec" }
TOML
cat >"$work/client/src/lib.rs" <<'RS'
#[test]
fn request_buffers() {
    use collections::{borrow, consume, empty, upgrade};
    use frame_codec::SerializedRequest;
    use std::sync::Arc;
    let request = |stream| {
        let mut r = SerializedRequest::new(stream);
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
