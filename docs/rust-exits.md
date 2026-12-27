# Rust panic freedom and exceptional cleanup

Use `cpp_contracts.verification.exits.verify_exits` for selected, acyclic
Rust bodies. The proof quantifies over every admitted integer and Boolean
input, including each modeled allocation outcome. It checks the actual
unwind successors of compiler assertions, explicit panics and checked
integer unwraps. Each positive proof includes an inhabitant of the
precondition.

## Running a proof

Run the following Python in the pinned verification image from the repository
root. Start with an unused output directory.

```python
from cpp_contracts.verification.exits import verify_exits
from tests.test_rust_source_proofs import TOOLS

report = verify_exits(
    "tests/fixtures/exits/Cargo.toml", "environment/toolchain.lock.json",
    "build/checked-add", TOOLS, package="exits", profile="dev", panic="unwind",
    contracts={"exits::checked": {
        "requires": "arg1 < 255",
        "ensures": "result == arg1 + 1",
        "witness": [254],
    }},
)
assert report["passed"], report.get("reason")
```

Select `profile="release"` separately. The report binds the observed
overflow checks, pointer width, panic strategy, compiler, dependencies
and selected source. The compiler must actually use the requested
`panic="unwind"` or `panic="abort"` strategy.

Use the existing Rust contract expressions. Parameter names start at
`arg1`. Each allocation site adds a Boolean input `failed0`, `failed1`, and
so on, ordered by first encounter during traversal. The `allocations` list
in each claim records the corresponding MIR blocks. The witness uses
unsigned bit patterns in input order, followed by the allocation bits.
It defaults to all zeroes.

| `kind` | Exit | Meaning of `result` | Obligation |
| --- | --- | --- | --- |
| 0 | Return or Ok | Returned scalar | Empty owner stack |
| 1 | Err | Error scalar | Empty owner stack |
| 2 | Resumed unwind | 0 | Empty owner stack |
| 3 | Process abort | 0 | No cleanup guarantee |

The default `mode="safe"` requires kind 0 or 1 as well as the postcondition.
Specify `mode="cleanup"` to check an explicit exceptional contract, for
example `if failed0 { kind == 3 } else { kind == 0 && result == arg1 }`
for `exits::boxed`. A cleanup result alone never establishes panic freedom.
The evidence covers selected functions only. It makes no temporal,
executable or whole-driver claim.

## Proof boundary

The trusted frontend expands both sides of each supported Boolean branch,
substituting typed locals and preserving cleanup blocks. It rejects loops,
unsafe blocks, unmodeled calls, indirect dispatch, opaque drops, unknown
projections and paths beyond its traversal budget. It uses the compiler's
lang-item crates to bind library calls. The pinned standard library,
successful Rust type and borrow checking, and non-panicking byte container
destructors are trusted.

* `Scalar.antt` evaluates bit patterns at compiler-selected widths. Integer
  casts extend or truncate as specified by Rust. Plain addition, subtraction,
  multiplication, negation and shift counts must stay in range even when
  release builds omit overflow assertions. Division and remainder require
  a nonzero divisor and exclude signed minimum divided by minus one.
  Explicit wrapping, saturating and checked add, subtract and multiply have
  separate rules. A failed checked operation panics when unwrapped.
* Fixed array reads require a valid index independently of the emitted MIR
  assertion. The supported return shapes are a scalar or a Result with the
  same scalar type in both arms.
* `Exits.antt` uses the ownership list from [collections](rust-collections.md)
  and initialized-prefix publication from the [buffer boundary](rust-boundaries.md).
  Each completed local owner gets a unique site token. A successful byte
  store must fit the guaranteed capacity and advances the initialized
  prefix by one. Each destructor must consume the newest outstanding token.
  Forgetting an owner leaves a token even after its local disappears.
  This checks reverse construction order, a stricter policy than the set
  of all legal Rust drop orders.
* A fresh Vec of bytes starts empty. One `try_reserve_exact` can fail on a
  nonzero request or must fail above `isize::MAX`. Zero needs no allocation.
  Each push must fit the guaranteed reservation. The frontend refuses a
  push on an unreserved vector. For a reservation of dynamic size, the
  kernel leaves the outcome of growth arbitrary. A proof or refutation must
  hold for every such outcome, so insufficient space alone can establish
  neither a safety claim nor a counterexample. A Box of one byte either
  initializes a new owner or terminates through the allocation error
  handler. The global allocator
  must report failure or return valid memory. External termination, memory
  corruption and reentrant or panicking deallocation remain outside the model.

Each run generates a fresh project and checks one certificate through both
AnTT kernels with no axioms. It then re-extracts the selected source and
rechecks the proof inputs and receipts. Supply the parsed `spec.json` from
an earlier run as `expected` to require exact agreement. A stale graph or
contract fails correspondence separately from a rejected theorem.
Use `refute=True` to check that every supplied witness is admitted and
violates its exit law. A failed proof alone yields no counterexample.

## Decoder integration

For [issue #159](https://github.com/dkropachev/cpp-contracts/issues/159),
prepare the [driver checkout](https://github.com/dkropachev/scylla-rust-driver/commit/92a398bd935d2c5048ae7e9bf0a100b57e528926)
as described in [workspace coverage](rust-coverage.md). Use its workspace
manifest and package `scylla-cql-core` with the following selection.

```python
prefix = "scylla_cql_core::frame::types::"
contracts = {
    prefix + "zig_zag_decode": {
        "ensures": "result == if arg1 % 2 == 0 { arg1 / 2 } else { 0 - arg1 / 2 - 1 }",
        "witness": [2**63],
    },
    prefix + "vint_flags": {
        "requires": "arg1 <= 8",
        "ensures": "result == if arg1 == 8 { 0 } else { "
                   "(255u64 ^ (255u64 >> arg1)) << 8u32.wrapping_mul(arg1) }",
        "witness": [8],
    },
}
```

These laws cover the arithmetic decoder over all 64-bit words and the
prefix flags over all nine legal suffix lengths. They leave the enclosing
stream reader, transport errors and other decoders open. In a disposable
checkout, remove the low-bit mask before negation in the decoder and change
the flag helper's equality test against eight to a strict greater-than.
Use the same two witnesses with `refute=True` to check signed negation
overflow and a shift by the word width.

Run `python3 -m unittest tests.test_rust_exits -v` in the image for full
replay, stale input checks and mutated arithmetic, index and cleanup cases.
The stable and Miri fixture tests exercise normal return, early errors,
partially initialized locals and caught unwinding. All instrumentation
runs outside the target binary.

In one local Linux x86-64 run with cached dependencies and two build jobs,
the two production claims together took 42.23 seconds in dev and 23.05
seconds in release. Peak child RSS across those runs was 488,188 KiB.
Both profiles replayed with both kernels. The two mutations together
took 27.20 and 16.64 seconds respectively, with peak child RSS of
491,372 KiB across the entire sequence. Both witnesses were confirmed
in each profile. Timing includes source re-extraction and proof checks.
