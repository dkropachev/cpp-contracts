# Source-to-IR preservation development

Issue [#15](https://github.com/dkropachev/cpp-contracts/issues/15) remains open.
This component checks an actual-source-linked **AST-model → verification-IR**
relation for declared scalar, stateful, call, recursive-record and loop fragments.
It does not establish ISO C++ model adequacy, IR-to-Rattle-MIR correspondence,
complete heap/lifetime/exception preservation,
backend preservation or an executable guarantee. These remain required work,
including the semantic extensions from #10 and actual MIR checks from #9.

`capture` inventories the original C++ with shared canonical identities and
function traversal. It reparses every observing command, checks the parsed
buffer hashes against that inventory, and retains all buffer bytes, cursor
kinds, canonical Clang types, token spellings, source extents, operators,
parameter declaration locations and literal values. For each cursor it reads
token spellings directly from Clang in source order. Source extents and
declaration locations come from the cursors, so capture needs no per-token
location or kind for this step. It does not reconstruct the AST from
verification IR or invoke the IR Lowerer.

Within one function or field tree, capture reuses a completed node when Clang
returns the same cursor through child traversal and indexed argument lookup.
Treat the captured nodes as read-only. Each tree starts with an empty cache,
and the JSON still includes both views in full, in Clang's order.

`AstModel` independently encodes that captured tree into `AstScalar.antt` v1.
The existing #9 serializer independently encodes verification IR into
`Scalar.antt`. The generated theorem universally quantifies the actual unsigned
machine inputs and their range bounds:

```text
(p0 : ℕ) → p0 < 2^32 →
  AstScalar.execute source_ast environment ≡ Scalar.run verification_ir environment
```

The theorem is generated from both actual trees. Its `refl` proof succeeds only
when the independent evaluators reduce to the same result expression. This is a
conservative check: a semantically equivalent alternate translation may require
additional lemmas. There is no finite-input enumeration or handwritten
counterpart function. Wrong operations, widths and branch choices fail the
relation; a successful source-contract theorem cannot replace this relation.
Source contracts are retained and bound but this check does not prove them.

The fragment includes unsigned 32/64-bit by-value inputs/results, initialized
parameter reads, nonnegative literals, unsigned conversions, wrapping addition,
subtraction and multiplication, scalar comparisons, boolean operations, pure
conditional expressions, and terminal return/if-else scopes. Its observations
are the normal returned scalar; there are no stores, address escapes, calls,
heap operations, local objects, exceptions, loops or runtime cleanup in the
admitted fragment. Signed arithmetic and guards are refused rather than
strengthening source preconditions. Unknown nodes, attributes, ambiguous
parameter expansion locations and incomplete/dependent functions are refused.
Every internal callee still needs a checked relation; no axiom is introduced.

`assess` is the source-linked development entry point. It freshly extracts and
lints original C++, captures its AST separately, checks canonical targets,
source/dependency/profile identities and every observing context, creates fresh
private proof projects, invokes actual AnTT and both kernels, and checks inputs
again before writing a report. It never accepts caller-authored observation JSON
as source assurance. Low-level `generate` accepts in-memory inputs for testing
wrong translations; its output is an obligation, never an assurance verdict.

The assessment always remains `unproved` (or a more specific unsupported/tool
failure), even when its AST-model relation is `checked`. It is not a source or
executable proof report. Current integration checks use accepted image `7702c5d1…`,
AnTT `4e11af36…` and core `6db11133…`. Using those tools does not supply the
missing actual MIR theorem. No proof cache or previous success is reused. Time limits, failed
proofs and tool errors remain distinct; no failure alone establishes violation.

Reports retain exact commands, exit codes, logs and their hashes, both-kernel
core statements, checker binary and upstream/library identities, complete source
contract/type/model inputs, source/dependency/profile/toolchain identities,
AST observations, IR, and semantic/implementation identities. Hashes bind these
inputs; the theorem is the semantic check. `require_current_inputs` rejects
source, contract, dependency, compiler/flags/profile, model, implementation,
checker, generated-theorem, external-assumption, profile/function-binding,
observing-context, symlink or log changes, as well as invalid/promoted report
outcomes. It checks freshness only and is not an independent proof verifier.
The installed verification package and contract implementation identity is
checked as well as the preservation package and generated model copies, both
during assessment and on a later freshness check. Artifacts must remain
immutable; publication and the digest/checking implementation remain trusted.

Standalone reports set `ast_fingerprint_format` to
`cpp-contracts.ast-buffer-digests.v1`. For each fresh capture, the assessment
hashes each shared `parsed_buffers` list once, including paths, Base64 content
and entry order. It substitutes that canonical SHA-256 digest for the list in
each top-level observation when computing two fingerprints. The aggregate
`inputs_fingerprint` covers `format`, `ir`, `contracts` and `ast`. Each function’s
`ast_observations` binding covers `format` and its ordered `observations`.
Both use the reported format value. Regenerate reports from older versions.
`input-ast.json` and generated projects still contain all inline buffer bytes.

The scalar operand preservation engine in `contracts-verify` joins a fresh scalar
source assessment to an existing literal AnTT operand. Alongside the four source
input paths, output directory and concrete `AnTTTools`, it requires
`operand_directory` (actual `Lib.antt` and `Scalar.antt`), `operand_namespace`,
`original_ir`, `original_binding`, `profile_id` and canonical `target_id`.
The original IR and binding must match the freshly extracted entire function,
typed contract, source revision, machine types, toolchain and observing context.
All original source targets remain in the embedded source assessment.
Checker failures in that assessment or any operand relation retain a top-level
`tool-error`; successful component checks remain globally `unproved`.

The actual operand modules are copied unchanged under their original namespace;
only package declarations needed to import that namespace are generated. The
scalar interpretation must be the installed public semantics. Three mandatory
roots check AST→V, AST→imported operand and V→imported operand, universally over
the original unsigned machine domains. The independent AST reifier supplies the
source term; the existing serializer supplies V. Hashes identify the imported
bytes while actual AnTT and both kernels establish equality with no axioms.

Full `StateCorrespondenceStrategy.generate` also emits literal-state operand
obligations. It imports the actual generated `specs/` module tree unchanged under
`Rattle.checked.specs`; package wrappers make that original namespace importable.
It adds `ir_to_mir_operand` for every Nat store selector, a separate arbitrary-tail
equality, and `ast_to_mir_operand_context_N` using the same complete state relation
as `ast_to_ir_context_N`, including retained root-parameter values. The target
must be the actual base lifetime `Reify`; the independent AST Action model is
never substituted for Code or passed through a base-reifier guard. Component-only
generation adds no MIR operand or MIR assertion. Generated goals are not checked
proofs. `state_operand.require_current_literal_operand_inputs(project)` checks
the retained original/imported module and mount inputs only; it does not verify
the equalities or certify a caller-authored manifest. See the
[composition candidate](composition-candidate.md) for the pending actual checks.
An optional installed lifetime `source_evidence` collector is passed unchanged
through the strategy to its delegate. The same instance must be supplied to the
shared verifier, which retains its raw initial/final observations. Target Code
reification uses the delegate's exact configured base validator and extraction
identity; this transport never changes the independent AST source semantics.

`LiteralStateSourceStrategy` in `preservation.source_stage` is the explicit
installed source-stage variant. Its `generate_source_contracts` invokes full
generation, keeps the actual literal modules and full-store obligations
(including matching literal MIR obligations for every observing AST context),
and requires the manifest to enumerate all generated and imported project inputs.
Pass it to the shared `assess_source_contracts` with the exact same installed
evidence collector. The shared driver owns source-scope checking and final whole
input freshness; the global report remains `unproved` and no MIR command runs.
Optional `checked_targets=((profile_id, canonical_id),)` changes proof dispatch
only: all source/contract functions remain present and unselected entries stay
unproved. This variant does not change ordinary State component generation.

`preservation.launch` supplies the held component runner's bounded container
supervision. Every mutation requires the invocation's exact name, nonce, plan,
image and full CID. Create intent is retained before contacting Docker; partial
creation can be recovered by that same identity. Missing-name observations
after an unknown create do not prove absence. Primary failure/signal and cleanup
failure remain separate, and incomplete cleanup prevents a successful launch.
These are driver lifecycle controls, not evidence that source or MIR goals hold.
The report remains globally `unproved`. It does not establish machine ABI,
backend, process or compiler composition, or prove the retained source contract.

`require_current_scalar_operand_inputs` additionally checks literal operand,
original IR/binding, imported package, theorem, log and source freshness. A
changed operand or observing command cannot reuse the previous relation.
Wrong operands that do not satisfy the equality remain rejected obligations;
their rejection is not a checked negative theorem or a source violation.

The trusted base explicitly includes Clang parsing/type checking, low-level AST
capture, the adequacy of this restricted C++ AST model, IR reification and the
declared interpreter semantics, AnTT elaboration/kernels/native Nat, installed
checker binaries and the driver. The two models are independently defined but
share the intended machine arithmetic rules: equality does not prove those
rules adequate for ISO C++. Later composition must retain these assumptions or
discharge them. Rattle frontend/backend/process trust has not been removed by
this development check.

Full acceptance still requires representative actual-source control flow,
arithmetic, heap/lifetime and exceptional behavior at all required relations;
wrong-translation negatives; unsupported/assumption propagation into dependent
claims; complete relevant input invalidation; accepted dependency integration;
and fresh review. Scalar progress alone does not close #15.

## Stateful component

`assess_stateful` is a separate, explicit development entry point using #10's
installed lifetime IR extension. It captures the original AST independently and
checks it against the actual `Reify`/`Lifetime.antt` IR interpreter. `AstState`,
`AstClosure` and `AstRecords`
never reads IR, invokes the IR Lowerer, or uses `Reify` to infer source behavior.
Its own `AstState.antt` defines stateful evaluation independently. The IR side
alone uses the existing lifetime reifier and semantics.

The admitted additional fragment covers initialized automatic unsigned/bool/pointer
locals, assignment, scalar parameter/local reads, scalar allocation with an
explicit initializer, dereference, scalar delete, terminal/general if-else,
throwing unsigned scalar payloads, scalar by-value/catch-all handlers, and
noexcept termination, ordinary finite internal calls, explicit records and recursive record subobjects,
constructors, move constructors, methods, destructors, default member
initializers and reverse completed-object cleanup on normal and exceptional
paths. Non-automatic (`static`, `thread_local`, `extern`, `register`) locals
and unsequenced effectful binary operands are explicitly refused rather than
assuming automatic storage or a single evaluation order. Each call body comes from its original canonical source definition.
The explicit helper rule introduced in v4 executes free helpers returning their
sole same-record reference parameter. Original helper effects and throws run
before the caller's move construction or member access. The source declaration,
return operand, exact record type and canonical call context determine the
alias; no helper name or unproved identity axiom supplies it. Multiple effectful
arguments remain unsupported because their permitted evaluation orders need
another rule. Bodyless compiler builtins and unavailable template definitions
do not inherit this explicit-body rule.
Recursion, virtual/implicit/defaulted members, bases,
temporaries, arrays and placement allocation remain pending. The stateful
entry point keeps loops unsupported; the explicit loop entry point below also
checks the unchanged `loop_cleanup` representative. The original 15 record
representatives plus `zero_argument_cleanup` remain checked alongside six
additional nested-record representatives.

Every static allocation-failure and exception-storage choice is explicit.
The v5 relation quantifies **all natural environmental values**, with zero
meaning success and every successor meaning failure. This is the exact public
IR interpreter domain and includes every u64 environment argument of the
generated MIR contract. The generic checked `ast_failure_nonzero` lemma supports
these exhaustive constructor cases. No environmental `< 2` premise or unchecked
normalization bridge is used. Original source parameters remain universally quantified over their
actual machine domains. No failure choice or source input is excluded to make
the check pass. Actual compiler-MIR composition of the full source relation
required by #15 is not complete.

`assess_stateful(..., builtin_targets=(canonical_id,))` and
`StateCorrespondenceStrategy(..., builtin_targets=(canonical_id,))` explicitly
enable the pinned Clang reference primitive. The default keeps bodyless calls
incomplete. `capture` invokes the public factual producer on its own original
live TU, independently of the IR Lowerer, and binds original owner/callee,
numeric builtin 998, canonical record types, argument/call spans and observing
context. Stable descriptors remain in the source observations; complete native
JSON/query receipts are retained separately in compressed evidence and checked
for integrity, direct file storage and bidirectional descriptor coverage. Raw pointer IDs never become stable
semantic identities.

`AstBuiltinRecords` evaluates the actual argument recursively, including real
helper effects and exceptions, then returns its original object as an xvalue
under the explicit `clang-ca7933-builtin-move-998-v1` frontend assumption. It
does not invent a callable body for `std::move`, use a name-based identity rule,
or read V to derive the source action. After both programs are independently
built, every factual occurrence is joined to the same descriptor and canonical
V call context. Source/fact/producer/configuration/raw-receipt changes invalidate
freshness. `require_current_inputs` needs the same explicit `builtin_targets`.
This rule does not admit defaulted members, NRVO, unavailable template bodies,
macro builtin occurrences or builtin/loop composition. Those need separate
independent rules and preservation obligations. All outcomes remain globally
unproved pending the actual compiler-MIR and complete representative chain.

Source-object addresses deliberately differ from IR addresses. The checked
relation covers outcome status, normal/exception payload, canonical exception
type, every source object's lifetime/initialization/storage cells, and its value
when alive, initialized and stored. Pointer values are related through a
source-declaration/allocation-site bijection; the generator rejects ambiguous,
missing or non-injective mappings and requires coverage of every IR source
object and allocation. Call contexts join original canonical callers/callees
and exact source call sites to unique IR occurrences. Parameters retain their
original declaration/index; fields join canonical record identity and the
original FieldDecl, without inferring addresses from field order or type.
The source model uses lifecycle phases 11–14 and explicitly relates them to
the IR's phases 1–4. It checks record phases even after destruction. Internal interpreter temporaries are not observable
source objects. Dead/uninitialized values are not claimed to be readable.
Root parameter value cells are additionally related after cleanup because the
installed contract model retains them as postcondition observations. This does
not assert that a dead C++ object can be read by the executing source program.
Cleanup, allocation failure, exception storage failure, handler dispatch and
noexcept outcomes are retained rather than collapsed into a normal return.

The stateful relation uses the same fresh capture, context joins, real checker,
both kernels and before/after input checks as the scalar assessment. It binds
#10's complete extension implementation/semantic identity, complete source
contracts/types/models, the independent AST model, both encoded programs,
object and environmental-choice relations, and all tools/profile inputs.
The declared standard scalar allocation and scalar C++ exception-unwinding
models remain explicit assumptions. The assessment remains globally unproved.

Actual IR-to-Rattle MIR composition is still required. The IR state operand is
#10's exact `Reify`/`Lifetime.run` encoding; the installed strategy places the AST
relation alongside the actual source-contract interpreter and must relate it to the
same `specs.source` used in the universal generated MIR contract. A matching
encoding hash, separate successful component statuses, or this development
report cannot replace that checked semantic composition. The lifetime delegate
now emits independent imperative Rattle and its all-store correspondence
obligations. This preservation increment has not checked that MIR composition.

AST capture retains type kind and spelling for unsupported dependent, record,
function and pseudo types, with a null byte width. It queries actual target
layout only for concrete integral and pointer kinds. This avoids asking Clang
for layout of valid bound-member/dependent expressions without weakening the
exact machine widths required by the admitted semantic rules.

`StateCorrespondenceStrategy` wires this relation into #9's installed strategy
protocol, delegating source contracts to #10. Each generated target gets a
fresh capture from the explicit path/profile request. Capture checks every
parsed context and builds all inventoried definition trees before selecting
closure roots in that context. Errors in unrelated definitions still propagate.
The strategy checks the request against the actual IR inputs and every
observing context. Its additional `obligations.ast_to_ir_context_N`
theorems refer directly to `cpp_contracts_checked.source`, the same public IR
interpreter used in the source-contract/ownership obligations. They do not
substitute a copied interpreter function or a separate successful receipt.
The shared driver checks every added theorem with both kernels and includes its
model/capture inputs in the manifest. Mutating the shared IR program breaks the
AST obligation even with a permissive source contract. Full generation delegates
the independent lifetime emitter and retains the extra AST obligations against
the same public source operand. Generating this manifest is not a proof result:
all source, extra AST, full-store and actual MIR checks must pass. No fallback
promotes source-only checks to MIR or executable proof. Backend/process
instantiation and the empty generated main remain separate pending boundaries.

Ordinary non-void functions whose captured control flow may reach the end without
returning are explicitly unsupported by the independent state reifier. Its
conservative source control analysis runs before IR reification and does not
exclude such paths by strengthening preconditions. It admits complete return
and throwing paths; hosted-main and coroutine special rules are outside this
unsigned free-function fragment. A fallthrough is never modeled as a normal
zero result or accepted running-state outcome.

## Independent source loops

`assess_loops(..., loop_bounds={canonical_while_id: 2}, source_bound=2)` and
`LoopCorrespondenceStrategy` opt into one lexical root `while` with stationary
scalar storage and its actual typed source invariant. The original AST rule
reifies the condition, body, parameter declarations and invariant independently
of V. It joins the original while extent and canonical call context to the
public V while. Loops in callees or conditional/nested entries, loop-local
allocation/declarations, abrupt control and calls inside the body are explicitly
unsupported by this rule. The unchanged `loop_cleanup` has flat-record
construction/cleanup around its scalar loop; all original sixteen record
representatives and the six additional nested-record representatives are
retained alongside this loop.

The generated obligations include the whole-function AST→V relation, loop entry
and result relations, invariant establishment, an arbitrary-store backedge
invariant theorem, independent source and V no-cutoff theorems, and both
unbounded traces. Source parameters keep their full machine domains and every
environmental argument ranges over all Nat. A running-entry premise in the
local loop lemmas describes control reaching that loop; the whole-function
relation retains the original input domain and requires no such premise.

`AstLoops.antt` defines source transitions with the independent AST evaluator.
Its generic `source_expansion` and `source_adequate` lemmas are checked by both
kernels: for arbitrary fuel, source condition/body, inputs and store, a
non-cutoff source expansion constructs an inductive unbounded `Trace` of the
source transitions. Only the generic `Tick`/`Trace` mathematics is shared with
the V loop library. The V trace uses the public V interpreter's separate
adequacy theorem. Thus expansion bounds are proof search configuration, not
execution limits or additional source preconditions. Equal source/V cutoff
results cannot certify a loop because both no-cutoff roots are mandatory.

Every generated named root is independently checked by both kernels and is
retained in the shared verifier manifest. Actual wrong-loop translation,
insufficient bounds on both sides and a fresh false source backedge invariant
reject elaboration. These are failed obligations, not checked negative
theorems or claims of invalid native execution. `require_current_inputs`
requires the same explicit source and V bound configuration in addition to
all existing source/model/tool freshness checks. The loop component and its
shared source obligations remain globally unproved until the actual selected
Rattle MIR composition and remaining original #15 criteria are checked.

## Nested record construction and cleanup

The v3 source state model derives recursive fields from original canonical
record definitions and FieldDecl USRs/extents. Explicit child constructor calls,
move-reference aliases and destructor bodies come from the separately captured
source closure. Each source record and scalar field receives independent
storage; its canonical field path, parent/root record and allocation call
context must join the public V origin exactly. No address, name-only type,
field-order offset or V-derived source tree supplies that association.

A source record's alive flag ends at destructor entry. Its separate completion
flag remains set after successful construction, including after destruction;
automatic cleanup therefore detects an already destroyed completed child
instead of silently skipping it. The constructor-failure rule in
`AstState.antt` directly unwinds only completed children, in reverse declaration
order, without invoking the incomplete parent's destructor. The destructor
rule destroys children after the parent body, including exceptional exit.
A second escaping cleanup exception terminates through the independent source
exception interpreter. Canonical implicit cleanup sites bind the actual parent
function and FieldDecl to V's validated `cleanup_origins`; every callee context
is joined, including empty destructors with no scalar storage.

The unchanged source representatives cover nested field reads, nested moves,
second-child initializer failure, parent destructor exceptions and a second
cleanup exception. Source requires and machine input domains are unchanged;
all environmental choices remain arbitrary Nat. Deliberately incorrect move,
partial cleanup, parent exception and double-exception translations must fail
the actual relation. These source-model components and their shared public V
obligations do not establish actual V→Rattle MIR preservation, ISO C++ model
adequacy or executable behavior. Unsupported implicit/defaulted construction,
bases, virtual dispatch and temporaries still propagate as unsupported.

## Selected exceptional full-MIR regression

The finite `preservation-exceptional` proof selection (`xtask ci proof --proof-selection preservation-exceptional`)
runs the native exceptional full-MIR preservation check (`contracts verify --suite preservation`).
It uses the ordinary lifetime fixture and the installed
`LiteralStateSourceStrategy` with the shared `verify(..., checked_targets=...)`
API. The selected function is the original `exceptional(unsigned)` body, including
its allocation, actual constructor/destructor, conditional delete and cleanup
count, unwind and unsigned catch. All 84 source entries remain inputs; 83 stay
unproved. No C++ fixture or generated target binary is executed.

The fixture records the original C++ bytes and every nonbinding annotation byte.
It also checks all canonical binding fields except the two profile input and
dependency fingerprints, which must come from the actual fresh observing context.
A hosted fixture has its own retained Git revision and compilation directory;
it is never reported as the historical `67479544` source repository. The source
parameter retains its full `uint32` domain. Environmental choices are arbitrary
Nat in the source theorems and `u64` in the generated Rattle function. The complete
ten-object correspondence, 72 target store cells and arbitrary selector tail
remain required.

The test performs one full shared verification call. That call checks fresh
source obligations in its new project before completing the actual MIR and
action-graph checks. It does not rerun a standalone source assessment or import
old proof statuses/caches. Actual initial/final whole IR, contracts, independent
AST, raw evidence, model/tool identities and literal module inputs must agree.
Success is a selected conditional MIR result under the declared source-model and
compiler trust base, with global status incomplete. It does not establish a
normal C++ binary, backend/ABI/process assurance, or completion of issue #15.

The existing contract-checks workflow exposes this case only through its explicit
manual selection. That selection suppresses its other contract jobs for the
request; ordinary PR/push and standard-manual jobs keep their existing behavior.
It uses the accepted immutable public image and the existing monitored 2 CPU,
12 GiB total memory/swap runner, one Bazel job, 12000 MiB scheduling bound and
5400-second runner limit. A data-only job step also retains interrupted positive
inputs and logs after exact owned cleanup; it never reruns a test or changes the
original failure result. A skip or a missing/changed registered helper or fixture
fails the selection. Generated inputs, actual logs, checked artifacts, resource
and owned cleanup records are retained by the existing CI mechanism. Private
Bazel trees and Git metadata are excluded; regular standalone proof-cache files
follow the existing retention mechanism and are never used as a subsequent proof
input. Defining this selection is not a claim that it has run or passed.
