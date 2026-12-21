# Original wrap full-gate failure and receipt boundary

The first started full-wrap run used frozen implementation `2639cfb`, accepted
image7702 and the original unsigned32 input domain. Source elaboration and nine
source obligations passed both kernels without axioms. The MIR theorem build
failed after 983.411 seconds, at selector1 of the unchanged twelve-cell store.
The selected row is unproved; the nine-row global report is incomplete. The
backend action-graph stage did not run. All outputs and earlier failed attempts
remain retained.

The compiler's original `m1` is
`((p0 as u64).wrapping_add(1u64) & 4294967295u64)`. Its actual known context
relates this result to native `bit_and`. The independently summarized expression
uses `((p0 + 1) % 18446744073709551616) % 4294967296`. The generated
`grind_qf only (known, selector_is)` supplied no mask-to-modulo equation. Its
reported assignment `bit_and 1 4294967295 = 2` therefore demonstrates an
underconstrained tactic context, not a checked source counterexample.

The pinned AnTT library at Rattle revision
`3237c1496bb7566637d2bacf51c67d8c984d4e56` provides:

```text
native.Bits.bit_and-two-pow-sub-one :
  (k n : Nat) -> bit_and n (2^k - 1) = n % 2^k
```

The source file `antt/lib/native/src/Bits.antt` has SHA256
`d1c40bab1471c2306ed14274f1eee9a4f0797c202641f8f138afb37c88e9ddac`.
A proposed proof-only repair must instantiate the checked library lemma at
widths found in the actual independent target summary, supplying the resulting
universal equations to the unchanged compiler goal. For wrap the sole width is
32. The actual u64 wrapping operation and its modulo64 equation must remain
present. Source inputs must retain `p0 < 2^32`, selectors retain the actual u64
range, and source-model coverage retains all Nat selectors and arbitrary tail.
No bound on `p0 + 1` may exclude the unsigned32 wraparound endpoint.

The lifetime owner owns that shared generator repair. No repaired mask proof,
source check or compiler run is claimed here. Twelve selectors, arbitrary tail,
full state observations and all source/contract clauses remain mandatory.

A second, independent runner failure compared an in-memory strategy identity to
its JSON receipt. Its only differences were tuple versus list representations at
`external_assumptions` and
`implementation.delegate.component_adapter.operations`. Complete serialized
identities match. `preservation.receipts.require_same_strategy_receipt` compares
all fields after JSON serialization, preserving array order and scalar types;
it excludes no field and supplies no proof or freshness verdict. Future runners
must retain exact in-process before/after equality separately. Historical
receipts continue to bind their original implementation, never the new helper.
