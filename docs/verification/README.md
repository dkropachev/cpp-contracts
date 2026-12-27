# Checked scalar verification

This backend connects the IR from `cpp_contracts.ir` to generated Rattle programs
and standalone AnTT obligations. It is an implementation under development for
issue #9. Full acceptance requires the pinned Rattle bootstrap, source-linked
positive proofs and checker-rejected negative mutations. Generation, fingerprint
agreement and compiled differential samples alone are not proof results.

## Two necessary proofs

For an actual C++ function, the backend independently traverses its extracted IR
twice. One traversal serializes the IR into `Expr`/`Code` constructors interpreted
by the generic `Scalar.antt` semantics. The other emits executable Rattle. For
example, a function returning its unsigned input becomes an IR value
`scope (returns (parameter 0))`, not an imported handwritten identity function.

Every generated Rattle function has the universal correspondence contract:

```rattle
#[total]
pub fn verified(p0: u32) -> u32
    ensures { result ≡ specs.source p0 }
{
    return p0;
}
```

`specs.source` interprets the serialized IR with the parameters' entry values.
There is no `requires` on this correspondence theorem: it applies to every input
in the original machine types. Rattle checks its MIR against this semantic
interpreter through its normal proof generation and whole-program verdict. A
source hash, matching syntax, successful example trace, standalone contract
proof, `.dev` invocation, or build without proofs cannot replace that check.
The generated binary uses no foreign calls, custom axioms, skipped modules or
prechecked proof archives. Its executable and unsliced theorem must exist.

The second proof, `obligations.source_contract`, states the typed contract about
that same interpreter. It quantifies natural-number representations of each
unsigned parameter, explicitly assumes each original machine range and the
user's `requires`, then proves every `ensures`. It is checked first by `antt`,
then by `antt-core --kernel both --show obligations.source_contract`. The latter
retains the elaborated theorem statement and checks with both kernels. A fresh
private cache is created for each attempt; refused proofs are never replaced by
an earlier successful result. A nearby handwritten proof is included in binding
identity but supplies neither theorem automatically.

A passing result requires both proofs, unchanged input snapshots, current
extractor/backend identities, matching pinned tools and the canonical
source/contract join. Final verification reparses the original inputs again.
A user-supplied Rattle counterpart is not an input to `verify`.

Each scalar source capture builds a fresh inventory for lint. IR extraction
can use that inventory within the same capture after checking the source
revision, toolchain, profiles, scope and ordered compilation commands again.
Lint and IR still parse the sources independently. The IR parse checks
diagnostics, dependency hashes and native role receipts against the inventory.
Extensions, native lifecycle captures, non-repeatable selections and compiler
modes that stop extraction before a reparse use separate inventories.

## Declared semantics and supported subset

`cpp_contracts/verification/Scalar.antt` defines a finite, deterministic fragment
of the scalar semantics in `docs/ir/v1.md`: initialized by-value unsigned
32/64-bit parameters; unsigned results; nonnegative literals; machine
addition/subtraction/multiplication modulo the original width; unsigned
conversions; comparisons; nonzero/boolean operations; conditional expressions;
and terminal `if`/`else`, scope and return nodes. A scope must contain exactly
one terminal return or branch. There are no observable stores or escaping
addresses, and parameter lifetimes end at function exit. Consequently the
accepted fragment has no exceptional exit, memory effect or undischarged
arithmetic guard. Its contracts must explicitly state `throws false` and
`modifies nothing`.

Contract mathematics supports unsigned values embedded in mathematical
arithmetic, nonnegative constants, addition/multiplication, comparisons,
booleans, conditionals and entry snapshots. Unsigned `machine` arithmetic wraps;
`old` preserves entry values. Mathematical subtraction is explicitly unsupported
rather than incorrectly using truncated natural subtraction. Signed source
arithmetic, division/remainder, shifts, nonempty footprints, record/model/ghost
predicates, locals, loops, heap, exceptions and calls require extensions.
Unsupported constructs and incomplete extracted dependencies remain visible in
callers. An internal unproved function or pure getter is never an axiom.

This conservative subset does not implement the ownership, exception, async,
shard or core Seastar suite issues. Bounded reference traces remain supplementary
testing; they do not prove safety for all inputs, termination or eventual async
completion. The finite subset's Rattle `#[total]` statement is not a progress
proof for unsupported C++ or future async extensions.

## Trust boundary

Source-level claims explicitly trust pinned Clang and the shared inventory/IR
extractor, including their canonical identities, typed source buffers and
source-to-IR mapping. They also trust IR reification into `Scalar.antt`, its
declared scalar semantics, Rattle's source-to-MIR frontend, AnTT's elaborator,
kernels and native natural-number extension, installed checker binaries, Rust,
Bazel, and the ordinary build/runtime environment. The IR reifier is a trusted
encoding bridge; its correctness is not inferred from a hash or a theorem about
an unrelated AST. The checked correspondence is between the reified extracted
IR semantics and Rattle's generated MIR semantics. There is no checked theorem
here establishing arbitrary Clang or source-to-IR correctness.

Rattle/AnTT are pinned research previews with documented known holes; consult
`rattle/docs/THREAT_MODEL.md` and `antt/docs/core-checker.md` at the locked
revision. A successful check must be interpreted under that trusted base.
Installed files and source inputs must remain immutable while a run executes.
Tools are identified by exact binary hashes and a clean pinned source revision;
those identities do not themselves prove that the binaries were built correctly.
Use the reproducible environment from issue #4 for accepted evidence. Standalone
development builds must state their actual provenance and do not establish full
environment acceptance.

## Shared extension and assessment APIs

The [versioned strategy protocol](strategies.md) lets reviewed lifetime and
other semantic extensions use this same fresh-source verifier and proof driver.
It receives complete actual call closures, cannot return proof-status flags,
and must preserve the universal IR-to-MIR relation. Its constrained
`BackendConfig` supports proved dev/O3 presets with explicit whole-program and
fallback settings, bound to the manifest and actual artifact/action capture.
The explicit
`assess_source_contracts` development API runs genuine source/kernel component
checks while always leaving MIR and source-linked outcomes unproved.

The Python API accepts scheduling limits through
`dataclasses.replace(tools, build_resources=BuildResources(jobs=1, memory_mb=12000))`.
`BuildResources` is exported by `cpp_contracts.verification`. Its defaults preserve
the existing `--jobs=2 --local_resources=memory=12000` invocation and tool-identity
fields. Nondefault settings appear in tool identity, target results and the actual
Bazel command. Implementation hashes still change when checker code changes;
historical proof bindings must not be relabeled. Jobs must be an integer in
1..256 and scheduler memory an integer in 128..1048576 MB. These are Bazel
scheduling hints; the launcher must separately enforce its process/container
memory limit. They do not alter proof obligations, backend flags or time limits.
This API does not enable a shared disk cache or accept arbitrary Bazel options.

The verification test suite reads `CPP_CONTRACTS_TEST_BUILD_JOBS` and
`CPP_CONTRACTS_TEST_BUILD_MEMORY_MB` through that same validated configuration.
Every test-created `ProofTools`, including the two Bazel-build freshness races,
uses these settings. Their defaults are 2 and 12000 respectively.

The freshness tests identify the owned Bazel build by its process handle and
start time. After observing analysis output, they stop that exact invocation
through a PID descriptor, mutate the input while its stopped state is retained,
then resume it. The receipt establishes mutation during the live Bazel build
invocation; it does not establish Rattle or kernel child-process liveness at that
instant. A completed build invocation with retained analysis output is rejected.
Earlier receipts using analysis text alone retain their original evidence:
mutation and final stale-input rejection were observed, but overlap with a live
checker was not established by that stimulus protocol.

`verify`, `assess_source_contracts` and `source_inputs` also accept an explicit
`selected_definitions` tuple of canonical function IDs for compiler-selected
supporting definitions. The installed extractor validates this selection and
binds its actual source contexts and implementation identity. Only extraction
receives the selection: inventory and annotation scope stay unchanged. The same
selection is used for final source re-extraction. Supporting definitions remain
actual bodies in the complete IR supplied to the strategy; selecting a body
does not prove it or permit an internal-call axiom. The scalar strategy still
rejects calls. `None` preserves the default extractor call.

## Results and artifacts

Annotation state `pending`/`ready` is separate from these proof outcomes:

| Outcome | Meaning |
| --- | --- |
| `proved` | Both semantic correspondence and the source contract checked, with no external assumptions. |
| `conditional` | Requires checked obligations plus explicit external assumptions. The scalar strategy refuses such boundaries; extensions must list their explicitly modeled assumptions. |
| `violated` | A concrete source-IR counterexample and its failed postcondition checked with both AnTT kernels, and IR-to-MIR correspondence checked. |
| `unproved` | A proof refused, met a resource limit, or the contract remains pending. This is not evidence of a violation. |
| `unsupported` | A required construct or dependency has no checked lowering rule. |
| `tool-error` | A checker invocation, input, pinned tool identity or artifact failed. |

Optional `counterexamples` map canonical function IDs to concrete unsigned
argument lists. These are conjectured witnesses, never trusted counterevidence.
The generated `counterevidence.checked_counterexample` proves that the entry
precondition holds and the postcondition is false for the IR interpreter at
that input. An inadmissible or unproved witness cannot produce `violated`.

The output directory must be fresh. It retains exact `input-ir.json` and
`input-contracts.json`, per-target/profile generated Rattle source, encoded IR,
shared semantics, standalone theorem, binding data, checker commands/logs,
both-kernel statement output and checked Rattle artifacts. A successful report
is published only after all final freshness checks. These are immutable run
artifacts, not a mutable shared success cache. A failed run returns no previous
success and does not read previous generated projects.

Each completed generated target also retains `result.json`. Successful full
checks copy the actual executable, crate theorem and verdict into regular files
under `checked-artifacts/`, checking their hashes against the original outputs.
These copies remain readable outside the container, where Bazel's absolute
convenience symlinks may no longer resolve. A per-target result concerns its
captured inputs. It cannot replace the final report's successful freshness
checks: changing the original source or a checker during an actual proof run
must prevent publication of the global report, even if the captured-input
proof succeeded. Failure to start a checker produces a tool-error receipt,
with no claim that any obligation was checked.

Bindings include source revision and dirty state, source/dependency/IR
fingerprints, the full typed contract including models and optional handwritten
proof hash, type contracts, profile input/definitions, original toolchain,
installed proof binary identities, extractor/semantics implementation identity,
backend/semantics source hashes and explicit assumptions. Per-node source
locations are retained in the input IR and sidecar predicate locations.

The default scalar verifier loads the shared C++ adapter and scalar generator
at the start of verification. Before generation, it compares the source
hashes recorded when the five Python modules of the scalar strategy were
imported with both the installed backend and strategy identities. If a
module has changed since import, restart the process with a consistent
installation. Each target gets its own copy of the identities, including
unselected targets. The verifier checks the raw `Scalar.antt` bytes used for
generation against both identities. AnTT requires LF line endings, so the
verifier checks both generated copies against those same bytes with only
line endings normalized to LF before invoking the proof tools.
It rejects a checker receipt for different project inputs. The verifier reads
both installed identities again before publishing the report and rejects a
mismatch. These boundary reads alone cannot detect changes restored between
reads. Caller-supplied strategies still trigger fresh identity reads for each
target.

Run with the completed pinned environment:

```sh
python3 -m cpp_contracts.verification \
  --source-root /source \
  --compilation-database /source/build/compile_commands.json \
  --profiles environment/profiles.json \
  --toolchain-lock environment/toolchain.lock.json \
  --profile c++23-dev --include-prefix src \
  --rattle-root /opt/rattle/rattle \
  --antt /usr/local/bin/antt --antt-core /usr/local/bin/antt-core \
  --bazel /usr/local/bin/bazel \
  --output-directory build/verification-new-run
```

Exit 0 means every in-scope function in an examined profile is proved; exit 1
means an inspectable incomplete report; exit 2 means a tool/input error.
Unexamined profiles remain explicit. Passing an empty selection cannot establish
an overall proved report. Failures do not narrow the scope to passing functions.

The Python `verify` and `assess_source_contracts` APIs accept optional
`checked_targets=[(profile_id, canonical_target_id), ...]`. This selects proof
dispatch without changing source extraction, inventory or contract scope. The
nonempty list or tuple is copied into immutable pairs. The complete selection
must name distinct inventoried targets in examined profiles with ready contracts
and extracted dependency closures before any generator or proof tool runs.
Malformed, duplicate, unknown, unexamined and unready selections are errors.

Every function remains in the report, with the full input IR, contracts,
dependency closures, evidence and final freshness checks retained. Unselected
rows have `outcome: unproved`, no checks and reason `not selected for proof
checking`. Reports and each provenance binding record the exact `checked_targets`
pairs. A partial selection always produces an incomplete full-verification
report, even when all dispatched obligations succeed; source-only assessment
remains unproved. `None`, the default, preserves ordinary full-scope dispatch.
This option does not select supporting definitions or change annotations.

## Regression evidence

`tests/fixtures/verification/src/cases.cc` is the actual compiled source input.
Its fixtures include identity, maximum, bounded increment, unsigned wraparound,
multiplication, conditionals, narrowing, an incorrect increment, a caller,
missing dependencies and a loop. The native driver invokes the eight scalar
fixtures from identity through the incorrect increment. The caller,
missing-dependency cases and loop are compiled and checked for unsupported
propagation; their bodies are not invoked by the native driver.

`tests/test_verification.py` checks real Clang generation and canonical joins,
compiled C++/IR trace agreement, provenance invalidation, unsupported propagation,
actual AnTT contract proofs with both kernels, rejected wrong contracts, checked
concrete counterevidence, and real Rattle body/encoding mutations. Tests which
lack the actual proof executables are marked skipped; a partial run is not
acceptance evidence. Final acceptance requires running all proof checks against
the fully bootstrapped pinned environment and reviewing the retained artifacts.

Unsigned narrowing reduces the original source value modulo the destination width before the public checked Rattle cast. The correspondence obligation retains every original unsigned input; it does not add a cast-range precondition. Boundary differential checks include `2^32`, `2^32+1`, and `2^64-1`.
