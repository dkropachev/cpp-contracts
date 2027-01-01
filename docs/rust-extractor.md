# Rust MIR and Contract Extraction (`contracts-frontend-rust` + `rust/driver`)

The Rust verification frontend extracts inline `#[contract(...)]` metadata and
typed MIR for the exact Cargo-selected function definition without requiring
Clang or any C++ tooling.

## Pinned Toolchain and Selected MIR Stage

- Pinned toolchain (`rust/driver/rust-toolchain.toml`): `nightly-2026-08-20`
  with components `rustc-dev`, `llvm-tools-preview`, and `rust-src`.
- Selected MIR stage: `mir_drops_elaborated_and_const_checked`.
  At this stage, checked arithmetic in debug/overflow-checked profiles appears
  explicitly as `*WithOverflow` + `Assert(AssertKind::Overflow(..))`, while
  explicit unsigned `wrapping_{add,sub,mul}` calls resolve to the corresponding
  `core` definitions.

Scalar lowering passes the current symbolic bindings to each successive
MIR block. When control flow splits, each arm gets independent bindings.
Writes and enum refinements stay local to that path, while all paths share
the function's loop unrolling budget.

## Cargo Integration and Warm-Cache Safety

`cpp-contracts-rustc-driver` runs as Cargo's `RUSTC_WRAPPER`.

The following rules apply to single-package extraction. For multi-package
coverage, see [Rust workspace coverage](rust-coverage.md), which also captures
selected proc macros and monomorphized codegen items.

- Probe invocations (`-vV`, `--print`), build scripts, proc-macro crates, and
  non-target dependency crates pass straight through to `rustc`.
- The selected primary target crate runs `rustc_driver::run_compiler` with
  `ExtractCallbacks::after_analysis`, reading `#[doc = "cpp-contracts:v1:..."]`
  attributes from HIR and lowering each function's typed MIR to JSON bound to a
  per-invocation nonce.
- `contracts verify --manifest-path` normally uses `cargo build --locked`.
  With `--cargo-check` it runs `cargo check --locked` under the same profile.
  Both modes collect source MIR in `after_analysis`. Only the full build
  checks final code generation and linking for ordinary targets.
- When reusing a Cargo target directory the verifier cleans the selected
  package to force a fresh wrapper invocation while keeping dependencies warm.
  Missing output or a stale nonce fails verification in either mode.

The input key hashes the full compiler-selected definition including its
body, the effective rustc arguments with the temporary Cargo target root
normalized, and the exact artifacts passed via `--extern`. A body-only
edit can therefore invalidate one proof without evicting an unaffected
neighbor. Compiler option and dependency changes invalidate all dependent
units. The source text is read from rustc’s source map. Reports retain its
digest. When a target directory already exists without Cargo's cache tag,
the extractor uses a dedicated `cpp-contracts-target` child for its builds.

## Inventory a Cargo workspace with the native CLI

Build the pinned helper and run the CLI from the verifier checkout.
Set `PROJECT` to the absolute path of a prepared Cargo workspace with
a lockfile and a Rust `contracts.toml`.

```sh
cargo +nightly-2026-08-20 build --locked --manifest-path rust/driver/Cargo.toml
cargo +stable run --locked --manifest-path rust/Cargo.toml -p contracts-cli -- \
  --root "$PROJECT" --container never inventory --all-profiles --format json \
  --driver "$PWD/rust/driver/target/debug/cpp-contracts-rustc-driver"
```

The CLI runs one compiler invocation per selected ordinary library and
profile. Each has an independent Cargo target directory and a fresh nonce.
Follow `profiles[].driver_extractions` in `inventory.json` to the sealed
package reports. The counts include unsupported definitions. A library
whose crate name differs from its package name after replacing hyphens
with underscores needs a separate target mapping.

The source roots select packages by their Cargo target files. The ordinary
wrapper skips proc macros and build scripts. The inventory lists unobserved
target files inside those roots. The generic feature space includes unstable
features. The Scylla proof job selects its own stable request domain and
checks additional compiler observations. See [Scylla jobs](rust-scylla.md).

## Native Rust receipt parser

`contracts_frontend_rust::parse_driver_output` reads an ordinary
`rust-mir-extraction` v1 receipt from driver 0.1.0 at the pinned MIR stage.
It checks the expected nonce, crate identity, compiler configuration,
definition identities, source locations and contract encoding.
`execute_driver_plan` additionally checks the wrapper digest, the requested
Cargo profile and the returned target crate. An ordinary invocation selects
one library package per file, with hyphens in the package name mapped to
underscores in the crate name. Workspace coverage has a separate format.
When replaying saved receipts directly, supply the profile from the invocation
record. The compiler receipt carries optimization flags but no Cargo profile name.

The report keeps the compiler records in `extraction`. Each entry in `units`
points to one record by `function_index` and retains any decoded annotation.
The receipt digest covers the original JSON bytes, including the compiler
arguments, source file list, dependencies and coroutine observations. A source
digest covers the function text when rustc supplied it. The parser never reads
paths from a receipt. To check freshness against a checkout, regenerate the
receipt with a fresh nonce.

Inventory calls `RustExtractionReport::inventory_artifact()` to compute the
aggregate fingerprint once for both the published artifact and its summary row.
Manifest verification uses the validated report directly. It removes each
private primary receipt file after successful extraction, with temporary
directory cleanup as a fallback. Dependency receipts and published inventory
files keep their existing lifetimes.

Only `Translation::Shared` carries a shared verification unit. The native
translator handles pure scalar returns and branches over booleans and machine
integers, including typed literals, comparisons, integer casts, wrapping
arithmetic, bit operations and masked shifts. It accepts simple typed predicates
over parameters and the result, including nested comparisons and bitwise
expressions. A missing annotation stays pending. A resolved annotation can
be ready for verification. **All extracted units remain unproved.**

`Translation::Unsupported` gives a reason for each remaining definition.
Examples include missing source text, generic or async bodies, assertions,
calls, projected or mutable parameters, cleanup, effects and unresolved
annotations. Their compiler observations remain available for subsequent
translation. The broader backend capabilities below describe the specialized
extractor and proof path.

The regular frontend tests use a small captured receipt. To also run the
pinned wrapper on a temporary crate and check the three observed Scylla
snapshots, set `SCYLLA_RECEIPTS` to the directory containing
`{scylla,scylla-cql,scylla-cql-core}/extraction.json`. On Linux, run the
following commands from the repository root after building the pinned driver.

```sh
export RUSTC_RECEIPT_DRIVER="$PWD/rust/driver/target/debug/cpp-contracts-rustc-driver"
export LD_LIBRARY_PATH="$(rustc +nightly-2026-08-20 --print sysroot)/lib:${LD_LIBRARY_PATH:-}"
cargo +stable test --manifest-path rust/Cargo.toml --locked --release \
  -p contracts-frontend-rust --test receipts -- --include-ignored
```

## Supported Subset and Explicit Refusals

- The scalar backend accepts signed and unsigned integer parameters and results
  from 8 through 128 bits, including `isize` and `usize`. The compiler target determines the pointer width. Bodies
  may use boolean expressions, comparisons, branches, integer casts, bitwise
  `&`, `|`, `^`, unsigned complement and explicit wrapping addition,
  subtraction and multiplication. Complement uses a mask with one bit set
  for every bit in the target width.
- When rustc emits checked arithmetic, the extractor binds the
  overflow flag to its tuple and preserves the assertion as a control-flow
  guard. Every path allowed by the precondition must complete without panic,
  even when the program discards the computed value. For plain unchecked
  profile arithmetic the MIR carries the wrapping result directly.
- Division and remainder require the matching rustc nonzero guard
  in both profiles. Signed operations also preserve the `MIN / -1` and
  `MIN % -1` overflow checks. In checked profiles, negation requires the
  corresponding minimum-value guard. Shifts use the low bits of the count in the value model.
  In checked builds, the MIR assertion independently requires a count below
  the value width before evaluating that expression.
- Integer `match` arms become equality branches using the signedness of the
  MIR discriminant. Shared integer references and non-generic structs with
  named integer fields can be read directly. The source receipt records the
  original argument index and type, borrow mode, field order and scalar
  bindings. Assignment to an owned field updates only that symbolic path.
  The backend checks the resulting scalar expression for every entry state.
- Two generic cases admit a type-independent scalar proof. A function
  taking shared references can return a literal without reading an input.
  A function taking one owned record can compute a scalar result from its
  integer and Boolean fields. Other fields must be shared references and
  have no symbolic value. Reading one fails lowering. This case excludes
  destructors, calls, inline assembly and constants requiring substitution.
  Both use the actual MIR and signature. Neither establishes machine-code
  preservation for any instantiation.
- By-value enums, including `Option` and `Result`, can be matched if tags
  start at zero and each variant has at most one integer field. The theorem
  restricts the logical tag to the actual variants. Payload reads require
  the corresponding active arm. Unused payloads are universally quantified.
  The representation makes no assumptions about the compiled byte layout.
- An exclusive integer or boolean input supports direct loads and stores. Each return
  carries every final referent value, including a value unchanged on that
  path. The model relies on valid Rust borrows at entry and accepts no
  alias-producing operations. The source checker proves the return and
  all post-state clauses together. Every output has its own generated
  Rattle correspondence function.
- Owned and shared fixed arrays of 1 to 64 integer elements are expanded
  in index order. Dynamic reads select the matching element. An owned
  indexed write updates exactly that element on the current path. MIR
  bounds assertions remain mandatory even when the element is discarded.
  Larger arrays require a different representation to keep the generated
  conditional expressions bounded.
- Shared byte slices support length queries and reads at statically known
  offsets. The receipt binds the target-width length and one byte for each
  candidate constant offset. Repeated reads of an offset use the same
  value. Length is bounded by `isize::MAX`. The body retains rustc bounds
  checks. An evaluated contract access has a separate bounds obligation.
  The model does not yet represent dynamic offsets, returned subslices or
  changing the caller's slice cursor.
- The extractor can unroll a loop when it resolves every repeated header
  from closed unsigned arithmetic and an integer comparison. It retains
  overflow and bounds assertions from each iteration. A definition has a
  budget of eight expanded backedges across all paths. Reaching the limit
  before an exit reports `unsupported`. The source receipt records the
  actual expansion count.
- For the unsigned loop `while i < n { i += 1; }` returning `i`, an
  independent rule recognizes the typed comparison, checked increment,
  overflow assertion, backedge and return. The start is a literal or
  parameter and the bound is an unchanged parameter. The `induction`
  receipt identifies those inputs and source locations. The kernel proves
  a finite execution by induction on the remaining distance `n - i`.
  The invariant equates the final result with the current counter plus
  that distance. Every increment must fit the machine type. This derivation
  is required even for a counterexample. Other symbolic loops remain
  unsupported.
- A direct call to a local, monomorphic scalar leaf can be checked when the
  leaf has a ready contract, no dependencies, no
  projections and an empty footprint. The frontend substitutes actual
  arguments into the leaf body and continues each return path separately.
  Each nontrivial entry requirement becomes a guard on the path to the
  call. Supported guards compare scalar arguments and representable integer
  constants at a common width, optionally joined with `&&` or `||`.
  It keeps assertions even for discarded results. Each expanded path records
  the call span, argument digest and the identity and fingerprints of the
  callee. The statement budget is 4096 per expanded caller.
- The separate workspace check uses each direct call's compiler definition
  hash and crate provider. It matches callers by target ID. A local provider
  must belong to the same extraction. Display names appear in diagnostics.
  Interval, relational and domain facts must establish every required
  conjunct. A nonzero duration alone cannot establish a positive number of
  whole milliseconds. An unresolved dispatch stays open.
- The scalar fragment reports `unsupported` for `unsafe fn`, `unsafe { ... }` blocks,
  `async fn`, other generics, reborrows, escaping references, other destructors, nested records,
  other inductive loops and unmodeled calls (recording callees in `dependencies` with
  `used_as_axiom: false`).

## Function inventory

Run `cargo contracts inventory --manifest-path Cargo.toml --package my_crate
--profile dev --declared-profile rust-release --target-dir target/contracts
--output-directory build/inventory-dev` from a workspace with the
`cargo-contracts` binary on PATH. Choose a fresh output directory for each
invocation. The target directory can be reused across runs.

`inventory.json` lists compiler-selected free functions and methods with
bodies, including unannotated definitions. The report keeps the Cargo command,
actual rustc arguments, revision, feature selection, source spans, canonical
IDs and direct MIR call edges. These edges exclude recognized scalar intrinsics
and do not establish transitive closure. Bodyless declarations, separate
closure rows and definitions removed by cfg are outside this inventory.

Each enclosing function's `coroutines` receipt includes separate compiler
identities for its coroutine and any nested async blocks. A rustc query
callback records the promoted MIR graph before state transformation and
the poll and drop graphs after drop elaboration. The receipt links each
yield to a saved-field variant and the dispatch blocks generated for that
variant. A missing edge, dispatch case, field or source match leaves the
link unsupported. The graph records resume and cancellation successors
and identifies trait poll calls through the compiler language item.

`dispatch.status = linked` describes this structural check. It does not
prove the effects of a poll, registration or delivery of a wake, cleanup
of a live field or eventual completion. Async bodies remain unsupported
in the scalar verifier.

The body counts partition the selected definitions into supported and
unsupported. Support requires both the AnTT and executable Rattle scalar
translations. The independent annotation counts partition them into ready and
pending. Neither dimension establishes a checked proof. Unexamined profiles
have null counts. Missing fresh compiler output fails the run.

## Atomic word observations

For an unsigned atomic word the compiler adapter accepts one direct
`load`, `fetch_or`, `fetch_and` or `fetch_xor` followed by a return of the
observed word. The receiver must be a shared reference to the core atomic
type. The mask must be the second parameter for an update. The compiler
receipt identifies the method, ordering variant, parameter, span and
definition hash. A load with release semantics, a computed ordering or
another operation in the wrapper is unsupported. The atomic input is a
single observation and cannot serve as a pure leaf in call composition.

## Prefix-split readers

The cursor adapter follows the typed MIR for a length comparison and its
two paths. It checks the input and output slice lifetimes against the
bound signature, identifies the core slice length and split operations,
and follows reborrows, tuple projections and assignments through the
exclusive cursor. A success must return the original prefix. Only the
original suffix can replace the cursor. A skipped assignment leaves the
entry length unchanged, so the postcondition can reject it. Extra calls,
additional splits, escaping aliases and unrecognized cleanup paths fall
outside this fragment. A recognized reader records both paths in
`cursor_split` and uses separate Rattle outputs for success and length.

## Enum discriminants

An immutable borrow of a local enum can expose only its logical
discriminant even when an owned payload would need destruction. The tags must form a dense range starting at zero. Declaration order
can differ from numeric order. The compiler must accept every field as
inhabited. The adapter rejects payload reads
in this fragment. The caller continues to own the enum and its payload.

For direct constructors of unsigned, fieldless enum results, the compiler
records the variant names and tags in `result_variants`. The returned
scalar denotes the logical discriminant. Payloads, generic arguments
and drop implementations are excluded from this output rule.

## Guard ownership

The ownership adapter follows reborrowing an exclusive boolean into a
single-field local guard. A MIR move transfers the owner and removes the
old binding. Each path must consume the current owner with an elaborated
drop or the compiler-identified `mem::drop`. Returning while the loan is
live, copying the owner and forgetting it are unsupported.

For this rule the local destructor must have one straight-line block,
store one boolean constant through its reference field and return normally.
The reference has no further drop glue. The receipt binds the destructor
identity, body text, write span, move chain and drop site. The verifier
checks the state after destruction even on early returns. Destructors with
calls, branches or potential unwinding require separate cleanup rules.

## Event order and reservation checks

`synchronization` contains the normal and cleanup MIR graph when the
compiler identifies a relevant library operation. It distinguishes standard
mutex lock calls and guard destruction, OnceLock reads and initialization,
task waker access and wake calls, and sequentially consistent fences with
an immediate compiler-resolved ordering. An unknown fence ordering cannot
match a required sequentially consistent fence.

`check_order` explores the product of the control-flow graph and the
required sequence of events. Each reachable final event requires its prefix.
A fresh first event restarts the check. A persistent prefix permits repeated
uses such as a sequence of lock calls after publication. An absent final
event also fails. A failure path is a sequence of blocks that may include
infeasible branches. The check excludes cleanup and makes no inference
about lock identity, successful acquisition or visibility between threads.

`check_mutex_guards` follows a standard lock result through direct
unwrap, guard dereferences and explicit or implicit destruction. It
requires a matching release before every wake, normal return and loop
backedge in the selected trace. A second guard cannot authorize the
first guard's release. Opaque direct transfers such as forgetting the
guard fail the check. Exclusion and visibility on successful handoff
are explicit standard library premises. Poisoning and unwinding are
outside the normal path guarantee.

Effect graphs also retain directly constructed closures by compiler
identity. Each nested closure has its own argument namespace and graph.
A missing graph leaves the body unsupported. A parent graph records
the captured values separately at each construction. Changing a child
body changes the enclosing graph fingerprint. The adapter can trace
pair results, unsigned shifts and checked addition and subtraction
with their overflow assertions. Consumers must check the guards and
supply the semantics of library calls.

`check_reservations` follows the true and false successors of an immediate
test of a boolean call result, tracking one permission through each normal
resume edge. It consumes the permission on the selected call and revisits
each loop with both possible permission states. It checks neither cancellation
edges nor the implementation of the reservation. These graph checks leave
the scalar and progress verdicts unchanged.

## Guarded enum transitions

The optional `guarded_take` observation relates a single core `mem::take`
of a local enum through a standard mutex guard to an immediate discriminant
switch and boolean returns. For each variant the adapter follows direct
moves, distinguishes restoration from constructing a new value, and tracks
one write through the original guard. For a moved `Option<Waker>` field it
records separate Some and None paths and counts direct consuming wake calls
on the extracted waker. A separate `constructor` observation identifies a
zero-argument, single-block enum constructor, including a derived default.

The path set overapproximates compiler cleanup flags. Loops, ambiguous guard
origins and more than 4096 block visits disable this observation. It covers
normal successors only and does not prove what other calls do, what the
new variant contains, or how the mutex orders separate threads. Paths are
bound to the compiler receipt and do not confer a scalar proof verdict.

### Byte reader paths

For an acyclic function taking one mutable reference to a shared byte
slice, the optional `reader_paths` observation enumerates normal returns.
Each path records calls with compiler identities, const arguments and
operands, discriminant choices, explicit cursor writes and the returned
expression. Integer references point to earlier call events by zero-based
index. An input dereference after a cursor call or write, an unsupported
statement, a cycle or exhaustion of the 256-block exploration budget
discards the entire observation. Calls remain symbolic. Matching a path
does not prove the library semantics, panic freedom or a scalar contract.

### Argument origins and normal returns

The optional `effects` graph records field projections by compiler name,
enum constructors, moves, copies, borrows, assignments, drop targets and
direct call arguments. Selected bodies include struct and enum constructors,
functions with mutable inputs, synchronization and closures. Promoted
references retain the owner's compiler hash and the promotion index.
A reference to a promoted closure also identifies its definition, so a
consumer can check the closure's own graph against the caller's tuple of
arguments. The value of a promoted constant remains opaque.

`trace_effects` follows normal edges, splitting on typed enum, integer and
boolean tests. Integer switches keep one branch per raw bit pattern and a
complement listing excluded values. Signed cases use the target width to
recover negative labels. These structural paths can include infeasible
integer combinations. A consumer has to justify its own reachability
claims. Calls receive fresh result symbols. Calls, drops and projected
writes invalidate cached discriminant choices. Repeated dereferences of a
guard can therefore admit extra paths. The checker reports nonreturning
calls separately. Unsupported statements, cycles and budget exhaustion
discard the analysis. The origin of a place identifies its syntactic
source. The graph supplies no heap semantics, alias proof, panic safety
or cross-thread visibility guarantee.

With `stop_at_backedge=True`, a repeated block instead ends the current
path. The observation records the event position of the loop header
and changes to the origins of locals live on reentry. Backward liveness
includes nested loops, indexing operands and the success edges of
assertions. Conditions for normal assertion returns remain explicit.
Casts and pointer metadata remain symbolic. This mode checks the first
traversal only and gives no termination or memory safety verdict.

### Direct await paths

`check_await_paths` follows a suspension's resume edge to the next poll.
It checks that the discriminant of this poll's result branches to the
same yield on Pending. It also follows generated poll dispatch to a
Pending return that saves the selected coroutine variant. The generated pin must borrow a field
of that suspension from the coroutine argument. The same pin must reach
the language item's poll call on a direct path. Field indices come from
the post-transformation layout, which can differ from the earlier witness.
On normal cancellation, follow all drops to return. Check that the pinned
field is dropped once if it needs destruction, and distinguish captured
arguments from saved locals even when their indices coincide. Unsupported
layouts, branches and cleanup paths remain explicit.

`progress.check_poll_progress` checks conditional liveness for an
uncancelled invocation. It compares all normal stretches from entry or
a poll result to the next poll, suspension or return across both MIR
stages. The projection retains call identities and distinguishable branch
labels. It erases context conversion, storage operations and drops,
assuming normal termination and valid enum discriminants. Cycles inside
a stretch are unsupported. The finite graph permits spurious repolls,
delays before wake issuance, delayed delivery and scheduler starvation.
Each await needs its own external resolution premise. A resolution must
remain observable and a pending poll must maintain a valid registration.

The fair-path check retains a starvation cycle for each omitted premise,
the complete transition graph and the path witnesses. The fingerprint
includes the frame, goal and assumptions. In one-step mode the goal
permits another poll boundary after Ready. A loop needs an additional
termination argument. Neither mode establishes the behavior of external
futures, the scheduler, captured data or unwind handlers.

`trace_poll_paths` traces local origins in promoted coroutine MIR from
entry until a return, suspension or first backedge. A nested coroutine
value records its compiler definition hash and captured inputs. Switches
retain their enum tags and payload projections. Each opaque assignment
replaces the previous origin with a location-specific symbol. Missing
statement or branch information makes the trace unsupported. A promoted
drop is a conditional site, since the compiler elaborates drops later.
Origins denote places and producers. A mutable call can change the value
at a place. Reasoning across a second poll or loop iteration requires
separate invariants and the semantics of the called functions.

### Async source refinement

The [Rust async refinement format](rust-async-refinement.md) records
separate safety and progress proof obligations, source identities,
per-claim premises and the boundary of a conditional verdict.

### Finite protocol checks

`verification.finite.check_invariant` computes the reachable closure of
an explicit finite transition system. It returns the complete graph, a
shortest violating trace, or an unsupported result on exhaustion of the
state budget. This is a safety check of the supplied transition model. The
caller must record its assumptions and any connection to compiler paths
separately. It cannot discharge a progress obligation.

For repeated array initializers the origin trace distinguishes the
buffer, indexed writes and by-value snapshots. Copying a buffer before
a write therefore produces a different trace. Const arguments remain
on the call blocks. This covers the order of these operations only.
Checking an assembled word still requires the byte and slice semantics
of the observed callees.

`check_leads_to` uses a closed, total finite state graph to check
eventuality under named justice conditions. A condition is a predicate
on edges that must hold infinitely often. To express weak fairness for a
transition, accept an edge if the transition is disabled at its source
or that edge takes it. The check rejects unreachable triggers and states
with no fair continuation. A violation records a prefix leading to the
trigger, a target-free path and a repeatable cycle containing a witness
for each justice condition. This establishes a model property only.

### Paired publications

`publication_pair` checks a restricted two-location model. Each caller
identifies one publication and the observation of the opposite location.
The compiler graph must order a single known fence between them.
Under the listed coherence and SC order premises a missed observation
orders the observing side's fence first, so two SC fences rule out a
joint miss. With an acquire, release or acquire-release fence on either
side the model admits a joint miss. The result records the permitted
and excluded combinations, both graph digests, the ordering on each
side and any counterexample. Unknown orderings are unsupported. The
caller must separately establish object identity, one-way publication,
normal completion and any lock semantics. This model covers one pair of
observations, without modeling general Rust weak memory.

For ownership across repeated polling, see
[Ownership of a compiled Rust future](rust-future-frames.md). It documents
the distinct lowered layout, closure graphs and kernel-checked frame relation.

See [Collection and shared ownership proofs](rust-collections.md) for Vec, iterator,
Arc and Weak operations across early returns and suspension.

See [Rust reservation and shutdown safety](rust-concurrency.md) for the memory rules, caller obligations and concurrent fixture.

See [Notification and repoll](rust-waker.md) for the checked handoff from a
guarded registration through delivery and resumption of the same wait.

See [Panic freedom and exceptional cleanup](rust-exits.md) for the optional
exit graphs, exact arithmetic rules and kernel-checked resource cleanup.

See [Rust source to MIR preservation](rust-preservation.md) for independent
typed HIR capture and checked agreement with the selected drop-elaborated
MIR, including calls, mutation, allocation and cleanup.
