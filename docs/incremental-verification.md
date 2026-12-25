# Incremental Verification, Affected-Contract Selection, and Evidence Reuse

This document describes the conservative affected-contract selection and
immutable checked-evidence reuse mechanism (`cpp_contracts.incremental`, #49).

## Versioned Proof Input Key (`pik:v1:<sha256>`)

Every verification unit receives a versioned proof input key binding all inputs
that its theorem relies on:

- `key_version` (`1`), `proof_scope` (`full` or `source-contracts`),
  `language`, `schema_version`, and `semantics`.
- Selected profile ID and complete profile configuration (target triple,
  optimization level, overflow-checking mode, features, compiler flags).
- Target canonical ID, qualified name, parameter names/types, result type,
  extraction/closure status, and language-specific `source_receipt`.
- Per-unit `source_fingerprint`, `contract_fingerprint`, `ir_fingerprint`,
  `dependency_fingerprint`, `compiler_fingerprint`, and `frontend_fingerprint`.
- Frontend implementation identity, toolchain lock, proof-tool binary/revision
  identity, shared verifier/semantic-model identity, explicit external
  assumptions, and `dependency_evidence` for every callee edge.

Any change to source, contract, build profile/features, semantic models,
compiler identity, checker identity, or callee evidence changes the key.

## Conservative Affected-Contract Selection

`select_affected_contracts` compares the current extracted bundle against the
previous `index.json` snapshot:

1. **Global invalidation (broaden to full profile)**: triggered whenever no
   previous index exists, or when shared semantics, compiler identity,
   toolchain, proof tools, verifier identity, or profile configuration/features
   change, or when the dependency graph is incomplete (e.g., unresolved call or
   incomplete extraction).
2. **Directly changed units**: units newly added or whose own source, contract,
   IR, assumptions, or base key changed.
3. **Transitive affected callers**: computed across the union of the previous
   and current reverse call graphs so added or removed edges never miss an
   affected caller.
4. **Modular summary reuse gate**: by default (`allow_modular_summary_reuse=False`),
   every affected caller is conservatively reproved across a callee body
   change. Narrower reuse is permitted ONLY when an explicit
   `checked_call_composition=True` theorem receipt attests that the caller
   depends solely on the callee's checked summary, the callee's contract and
   assumptions are unchanged, and the callee's new proof has outcome `proved`.

## Immutable Checked-Evidence Store

Evidence is stored outside ordinary build artifact directories (separate from
Cargo `target/` and C++ `build/`):

- Layout: `<evidence-store>/v1/<proof_input_key_hex>.json`.
- Only passing outcomes (`proved` or `conditional`) with checked
  `source_contract` (and checked `ir_to_rattle_mir` for `proof_scope="full"`)
  may be written, and ONLY after final input freshness succeeds.
- Every record is sealed with `record_sha256` and bound to `proof_input_key`,
  `theorem_digest`, and `proof_scope`.
- On lookup, missing, symlinked, corrupt, tampered, stale, wrong-scope,
  wrong-theorem, or non-passing entries fail closed as a cache miss and cannot
  produce a successful verdict.

## Bounded Concurrency and Metrics

`verify_incremental` bounds concurrent prover jobs via `max_workers` (1..16)
and records selection coverage, cache hits/misses/reasons, extraction wall
time, proof wall time, total wall time, and peak RSS in `report.json` under
`incremental`.
