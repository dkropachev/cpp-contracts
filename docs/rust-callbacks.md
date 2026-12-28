# Callback evidence in Rust workspace inventories

Use [workspace coverage](rust-coverage.md) to collect both profiles via
`contracts-frontend-rust` (`rust/crates/contracts-frontend-rust`).
The keys are definition IDs or triples of owner ID, use kind and compiler
detail. Preserve the profile and its invocation digests with these keys.

* Inspect `sites` for each use. Repeated calls to the same trait with the
  same substitutions share a dependency edge but retain individual bodies,
  basic blocks and source spans. A method's first argument carries its
  MIR type, shared, unique or by-value mode and observed operand. Associated
  functions without a receiver have a null receiver.
* `default` and `overrides` name possible implementations in these units.
  Check the actual substitution and receiver before using an implementation.
  The [concrete dispatch checker](rust-dispatch.md) covers selected scalar
  calls. A shared signature, public reachability or emitted vtable cannot
  close a receiver of unknown origin.
* A pointer has a `reified` item and substitutions only for a safe item or
  noncapturing closure cast immediately before use. Only storage ends of
  unrelated locals may intervene. An unknown origin stays null.
* `environments` records ordered captures for each observed construction,
  including coroutine frames. Inspect the parallel `borrows` entries for
  contiguous reborrows, frame fields, direct writes and diagnostic names.
  An absent construction leaves environment provenance open. Direct writes
  omit aliases and say nothing about dominance or initialization.
* `callback_result` interprets a restricted straight-line enum producer
  after argument evaluation. It retains projections, the one optional
  indirect call and its result. Only a normal return or propagation of
  that call's unwind is supported. A branch, cleanup, projected write,
  additional call, unsupported place or destructor blocks the adapter.
  Match the complete terms and program inputs before transferring a law.

## Open calls

[`Callback.antt`](../rust/crates/contracts-antt/antt/verification/Callback.antt) quantifies
over target lists, actual implementations, external provider predicates,
input including captures, and effects including panic, abort and stalls.
A caller needs membership of the actual target and the same law for
every candidate and admitted extension. Even an empty list requires the
external proof for an admitted receiver. `callback_contract` reports the
outstanding premises. A listed candidate still needs its substitutions
and implementation law. A proof about one case never supplies the universal
premise. A consumer can import the module into a fresh AnTT project and
request its instantiated theorem from both kernels.

Run `cargo test --manifest-path rust/Cargo.toml --locked -p contracts-frontend-rust -p contracts-verify` with the pinned compiler.
These tests check observations independently of any model. Replay the
inventory against a clean compiler invocation to detect changed source or
missing sites that still share a coalesced edge.
