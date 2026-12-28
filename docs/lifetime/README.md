# Record lifetime extension (development)

`extract_lifetime` opts into the record lifetime dialect through the shared IR
extractor. Schema version 6 (`cpp-contracts.record-lifetime-cpp23.v6`)
invalidates earlier record reports. `LifetimeStrategy` supplies actual AnTT source components to the shared
`assess_source_contracts` API. Full `verify` also generates an independent
imperative Rattle program for the supported finite subset. Its state correspondence
is an actual MIR proof obligation, with no generated or stored success flag.
Passing component proofs leave every target and the global report **unproved**.
Issue #10 acceptance and executable assurance are not claimed.

The actual Clang constructor, move constructor, destructor, helper and member
bodies are canonical internal dependencies. No class name, annotation or ghost
resource replaces a first-party body with an ownership axiom. Member initializers
run in field declaration order. Only completed automatic objects enter the cleanup
stack. Scopes invoke destructors in reverse order on fallthrough, return, break,
continue and exception propagation. A destructor exception replaces a pending
return; a second exception during unwinding terminates. No final heap or cleanup
guarantee is made after termination or undefined behavior.

Scalar default member initializers come from their original Clang `FieldDecl`
expressions. A constructor's explicit member initializer suppresses that field's
default expression, including its calls and possible exceptions. Otherwise the
default runs in declaration order and can read already initialized fields. Calls
remain canonical dependencies. Reading a later field before initialization is
checked as undefined; bit fields still require a separate storage/arithmetic rule.
Direct-value, default-field and cleanup fixtures have separate source-linked
obligations. Comparison-heavy default observers also retain their original
universal inputs and propositions. A checked reflexive-equality simplification
lemma factors their proof scripts; it changes neither the source evaluator nor
the claims. Every expected normal outcome is checked separately from safety.

The source rules cover recursively nested scalar/pointer-field records, references to local records,
explicit special members, statically dispatched calls and explicit destruction.
Moves execute the original constructor body: copying a pointer and nulling its
source changes actual modeled fields. Fixtures also expose a scalar moved-from
state. The explicit literal `noexcept(false)` member specification is recognized
from Clang's function type; other computed specifications remain
unsupported. Failed construction never invokes that incomplete object's destructor.
Completed scalar fields end; raw dynamic resources not released by a throwing
constructor remain visible as leaks. Scalar-new initializer failure releases its
reserved allocation before propagating the exception.

Explicit record subobjects initialize in actual declaration order through their
source-resolved constructor calls. On constructor failure, completed child
subobjects are destroyed in reverse order; the incomplete parent destructor does
not run. Parent destructor bodies run before reverse child cleanup, including
when the parent body throws. A second exception during cleanup terminates.
After child cleanup, the reference executor ends the remaining live direct
fields in reverse declaration order. It keeps the field mapping intact for
storage release and the final heap trace.
Persistent completion and separate lifetime flags expose repeated destruction.

Bases, unresolved nontrivial implicit special members, virtual dispatch,
nonempty aggregate initialization, dynamic record allocation, nontrivial
exception objects and rethrow remain unsupported. The containing function and its
callers retain explicit unsupported dependency outcomes. Default child construction
without a resolved explicit constructor call remains unsupported.

## Record results, parameters and full-expressions

Free functions returning a record reference currently require one same-record
reference parameter. Each `record-reference-return` retains that exact parameter
alias. `record-alias-call` invokes the actual canonical callee body, including
its effects and exceptions, and checks the returned address against the caller's
existing record before exposing the alias. It allocates no new owner or cleanup.
The algebra reifier and independent emitter perform this invocation separately;
neither replaces a helper with an identity axiom. A sole effectful subobject
constructor argument is sequenced normally. Multiple effectful arguments still
need evaluation-order rules. Member reference results, local-object reference
escapes and unavailable concrete template bodies remain unsupported or incomplete
at their actual extraction/dependency boundary. In particular, the pinned frontend
does not expose an instantiated `std::move` body for the current Seastar guard
constructor context. A body observed in another context cannot discharge it.

A record-returning callee receives its caller's exact result allocation through
`Reify.function(..., result_destination=binding)` and independently through
`Emit.function(..., result_destination=storage)`. `record-result` aliases that
allocation; `record-initializer` retains the actual canonical constructor or
record-returning call. A same-type prvalue constructs at the destination, with
no extra move or temporary destructor. The shared native AST capture supplies
the prvalue/category occurrence fact; CIndex's constructor-looking call alone
does not establish mandatory elision.

For a restricted flat record with authoritative trivial copy/move and destructor
facts, `nrvo-body` retains one actual same-type nonvolatile automatic local and
its selected return constructor. A new `optional-nrvo-elision` environmental
input chooses both C++ alternatives: zero performs the selected memberwise copy
and local cleanup; every nonzero value constructs directly in the caller-owned
result allocation. The latter allocation remains caller-owned even if the
constructor fails. Before the return statement runs, a completed elided local
remains on its lexical cleanup stack; it is not yet protected as a returned
object. Concrete execution selects `nrvo='copy'` or `'elide'`;
the four source propositions quantify all Nat choices. Origins, call bindings,
and layouts include the alternative's `branch_context`, without changing their
canonical call paths. Multiple named return candidates, nontrivial special
members, volatile candidates and other optional elision contexts remain
unsupported. A compiler's chosen NRVO code generation does not prove the other
permitted alternative.

`materialize-record` instead owns one temporary allocation. `full-expression`
destroys completed temporaries in reverse order independently of lexical local
objects. The returned object is constructed before return-operand temporary and
local cleanup. If that cleanup throws, its completed result is destroyed before
earlier locals continue unwinding; a second exception terminates. The current
rule requires one source-bound record-return occurrence per callee. It does not
infer a hidden constructor or destructor target from a type spelling.

`record-argument` constructs the actual by-value parameter object, using the
selected copy/move constructor or same-type prvalue destination. Its metadata
joins the canonical callee, parameter index, exact source declaration and type.
The implementation-defined parameter destruction points in
[expr.call](https://eel.is/c++draft/expr.call) are both modeled: a new environmental
slot selects callee exit or the enclosing full-expression. All-Nat source claims
cover zero and arbitrary nonzero values, including exceptional cleanup. An entry
flag keeps already constructed arguments owned by the caller if the callee is
never entered. Multiple effectful argument initializations remain unsupported
until their indeterminate sequencing is modeled. Concrete reference execution
can select either policy with `parameter_destruction='callee'` or
`'full-expression'`; this trace setting does not restrict the proof domain.

Actual CAPI-defaulted, non-deleted special-member declarations use the shared
`accepts_declaration` opt-in hook without changing their `is_definition=False`
fact. `defaulted-body` records the owning canonical declaration, raw USR, source
and language rule. Copy/move of scalar and pointer fields uses declaration-order
memberwise initialization; a defaulted destructor has no invented user body and
still performs represented child cleanup. Defaulted copying of record fields
requires authoritative selected child constructors and is not inferred. Opaque
`void*` fields may be stored and copied; no void-object dereference is admitted.

Implicit flat trivial destruction and copy/move use compiler-bound language
rules rather than invented user bodies. `traits.fields` visits the actual
instantiated type through `clang_Type_visitFields`, including specializations
whose CIndex record children are empty. `traits.record_fact` joins that exact
canonical record through a shared native declaration join for an actual selected
method and its nearest native record parent. A primary non-template declaration
can instead join through its unique exact source extent. Neither a template
pattern nor a spelling search supplies specialized facts. Concrete field types
and declaration order must agree between the two observations; bases, unions,
virtual members, mutable fields and bit fields are rejected. The enclosing
source, dependency, toolchain and implementation fingerprints bind this capture.

Such records serialize `destructor: null` together with `trivial_destruction`
facts. Their `destroy` node has no invocation; it still checks completed-object
and repeated-destruction guards and ends every represented lifetime. A
`trivial-copy` node retains its actual selected, defaulted, non-deleted canonical
constructor and initializes scalar/pointer fields in declaration order. No
first-party nontrivial body is replaced by this rule. Explicit parent
constructors may use that selected rule for a trivial record subobject. Empty
aggregate `InitListExpr` initialization is admitted only with the actual native
aggregate fact and zero fields; it invents no constructor target.

Explicit `selected_definitions=(canonical_id, ...)` uses the shared extractor's
supporting-definition closure. Its actual compiler declarations and source
contexts remain separate from the first-party inventory. Lifetime validation,
execution and both semantic traversals include those ordinary bodies and bind
the selection in `current_implementation(selected_definitions=...)`. A missing
supporting body stays incomplete; its signature is never an axiom.

The pinned native Clang 22 omits a returned-object destructor after a local
destructor throws, contrary to [except.ctor/2](https://eel.is/c++draft/except.ctor#2).
The valid-lifecycle regression retains this actual disagreement and the upstream
[LLVM report](https://github.com/llvm/llvm-project/issues/12658) and
[duplicate](https://github.com/llvm/llvm-project/issues/124306). Its normative
source/kernel outcome remains unchanged. That case has a **failed native
acceptance boundary**, even when its source-model proof passes; the discrepancy
is not a native verification success or a reason to weaken cleanup.

Generated projects retain `specification/inputs/compiler-correspondence.json`.
This source-effect report follows canonical ordinary and supporting callees and
identifies completed record returns with active potentially throwing local,
parameter or return-expression cleanup. It retains each return, cleanup and
callee source occurrence, including scalar allocation failure inside cleanup.
Full-expression temporary cleanup does not remove a declaration from its enclosing
lexical cleanup scope. A `noexcept` destructor is an escape barrier; an
unproved destructor effect is not silently considered nonthrowing. This is a
conservative inspection, including throws whose reachability it has not proved.
Neither a feature match nor the absence of one establishes native code
correctness. Every such report remains `unproved`; it supplies no proof verdict,
changes no source contract, and does not change the lifetime model. The failed
native fixture observation is separate from this generic source inspection and
from the independent generated Rattle/MIR relation.

## Generic source components

`Lifetime.antt` defines a generic store, scalar-expression, lifetime and control
algebra. `algebra.py` reifies the complete finite source call closure, assigning
fresh per-call object identities and keeping allocation/source maps. No source
helper is replaced by its contract. Object blocks retain value, lifetime,
initialization and storage cells. Status distinguishes return, exception,
termination, undefined behavior, ownership/invariant failure and an incomplete
invalid-pointer-value boundary. Exception payloads
share the result cell selected by status; handlers preserve the payload.

Every origin retains its canonical call path and call-site IDs. Record layouts
map canonical defining record IDs/USRs and actual FieldDecl USRs/source extents to actual
store cells. Recursive field paths, parent addresses and root addresses distinguish
subobjects; field names provide readable labels. Constructor/destructor wrappers
retain complete reverse cleanup call nodes and their defining field/parent-function
origins. Repeated calls to the same constructor remain distinct. Parameter
origins include their canonical parameter ID and index. Retained `call_bindings`
also distinguish parameter storage from reference/receiver aliases, while
`root_bindings` identifies the cells observed by postconditions. These mappings
support independent correspondence checks; they do not establish correspondence.

The current proof subset has unsigned 32/64-bit or boolean scalar source inputs,
finite acyclic calls, initialized locals/fields, scalar heap allocation and the supported
record rules. Source and environmental inputs are separate: every static allocation
and explicit throw has an independent natural-number failure input, decoded as
zero for success and any nonzero value for failure. All four source propositions
quantify every environmental Nat and every machine-bounded source input. Their
proofs exhaust zero and arbitrary successors using a checked nonzero lemma; no
source precondition is strengthened. Recursion remains unsupported. The admitted
loop subset has separate invariant and finite-trace obligations described below. Safety is separate from progress; neither
component checking nor native execution proves eventual completion.

Reaching the closing brace of an ordinary non-void function is an undefined
outcome, including when it is called by another function. Void functions,
constructors and destructors may complete normally without an explicit return.
The shared extractor emits hosted `main`'s implicit return of zero explicitly;
the current unsigned/boolean proof boundary still rejects its signed result type.
Coroutine completion requires separate rules and remains unsupported.

Typed contract joins use canonical function IDs, profiles and source/dependency
fingerprints. Defining-type joins use the shared canonical record ID and USR.
Scalar type invariants and nullable owned scalar-new pointer fields are monitored
at completed construction and function boundaries, including exceptional exits.
Owned fields require initialized, live storage and separation from other completed
owners. Moved-from null fields hold no resource. Failure of a monitor is a distinct
ownership/invariant outcome, rather than C++ undefined behavior.

Source `requires`, scalar `ensures`, snapshots, literal boolean `throws` and
one original-AST-typed scalar exception predicate are translated into checked
obligations. The exceptional payload retains its exact machine type. An empty external `modifies` footprint is
supported for this closed scalar-input subset: effects are confined to source
locals and fresh allocations; external-memory inputs, globals and external calls
have no entry model. Nonempty footprints, multiple typed exception alternatives,
borrowed-resource ghost predicates, named models and handwritten proof adapters
need further rules and are rejected.

Typed loop invariants join the original while location. The initial loop rule
admits one lexical root while with stationary scalar storage, with an explicit
`LifetimeStrategy(loop_bounds={canonical_loop_node_id: bound})`. Bounds range
from zero through eight. Declarations, allocation, calls, nested loops, nonlocal
loop control and conditional/callee loop entry need further rules and are rejected.
The invariant is checked before the condition at entry and every backedge,
including the final condition test. It uses the accepted contract grammar;
`old()` remains a postcondition operator.

The finite expansion is an obligation, rather than a source termination premise.
Its cutoff has status 7 and leaves the result unproved; it cannot establish a
source counterexample. `Loops.antt` checks generic equality between expansion and
a fuel evaluator, then constructs an inductive, unbounded iteration trace when
the result has no cutoff. Each source loop retains its actual body, condition,
canonical node and entry prefix. Separate checked statements prove no cutoff
at that entry and instantiate the trace theorem. Entry reachability is a local
theorem premise when earlier allocation can fail; the source `requires` and
complete normal/exceptional outcome obligations keep every original input and
environmental choice. This establishes the admitted loop's execution without
inferring scheduler progress or eventual completion from a safety check.

Both kernels check the source contract, defined-behavior safety and ownership/
cleanup statements. Every positive fixture also checks expected normal/caught/escaping/terminating
outcomes for every environmental choice, including exact values and exception
types/payloads. An always-terminating encoding cannot satisfy these expectations. Separate concrete counter-obligations check double cleanup,
use after lifetime, missing cleanup, broken ownership, failed-construction leaks
and non-void fallthrough.
A failed proof alone remains unproved; counter-obligations remain component evidence
until the independent Rattle correspondence boundary is checked.

## Executable correspondence

`rattle.py` traverses the original canonical IR closure separately from
`algebra.py`. It emits safe unsigned scalar storage, explicit guard/status
transitions, field construction, inlined actual callee bodies, cleanup and handler
control. It never uses the encoded algebra program as an executable template.
An arbitrary `u64` cell index selects the final value, lifetime, initialization,
storage or control cell; the universal Rattle contract equates it with the exact
same `source` evaluator used by all four source obligations. Environmental slots
accept every `u64` value in this relation; the source claims quantify all Nat
environments and therefore cover the same inputs. There is no strengthened source precondition.
The loop emitter traverses the original while and typed invariant independently;
it expands the selected bound without reading the algebra program. Its final
store relation retains every cell and all original machine inputs.
For each combination of environmental choices, the target pass symbolically
executes the emitted program once. It renders the nonzero cell assignments and
derives the proof summary from that same state. The executable keeps the original
cell selector and both arms of each choice even when their summaries coincide.
The full-store proof uses checked per-cell lemmas to bound each elaboration task,
then assembles the same universal `source_form` statement. This factoring changes
neither the serialized evaluator nor the independently emitted executable.
The MIR return proof likewise checks each final selector and the arbitrary
out-of-range tail in separate lemmas. A checked exhaustive natural-number
coverage lemma assembles the original universal return goal. These local proof
premises add no executable precondition or public contract restriction, and
the helpers retain the compiler's complete original context.

For an emitted unsigned low-bit mask, the proof generator collects the exact
operand from the independent target summary and instantiates
`native.Bits.bit_and-two-pow-sub-one` at its mask width. This supplies the
bitwise-mask/modulo equality without guessing an intermediate compiler-context
field. Mask operands admit unsigned integer inputs/literals, integer casts,
wrapping arithmetic and nested low-bit masks. Subtraction and multiplication
import their actual operators. Conditional or Boolean operands are rejected
before elaboration until their typed bridge rules exist. Other masks remain
unsupported by this summary pass. Mask-free return proofs keep their existing
tactic and imports.

A proof-only diagnostic checked this repair against the unchanged historical
issue 15 wrap project at `2639cfb`: all twelve selectors, the arbitrary tail,
the original return goal and the low-mask equation had axiom-free dependency
censuses after both kernels checked the complete nine-folder input sequence.
Rattle elaboration succeeded. The whole checker still exited 1 for unrelated
loaded `Prim.Axiom.ac` and `Prim.Axiom.lem`; it was not a whole-command pass.
The diagnostic did not recapture current source inputs, run a fresh high-level
verification, build an executable or execute native code. Those boundaries
remain separate from this checked proof repair.

Rattle specification modules retain the exact serialized program and generic
algebra, with only the package qualification changed. The independently traversed
allocation and input receipts must agree before generation succeeds. Agreement of
receipts is bookkeeping, not the semantic theorem. The shared verifier still must
run the actual proved build and source kernels and retain its verdict, executable,
theorem and action graph. The development emitter is not evidence that any such
build has succeeded. Installed semantic adapters need their own independent
executable traversal and remain unsupported in this full generator.

## Declaring expected outcomes

Pass `LifetimeStrategy(expected_outcomes={canonical_function_id: cases})` to
`assess_source_contracts`. Each case has `choices` (the full vector of environmental
0/1 decoder classes: zero versus arbitrary nonzero), `kind` (`normal`, `exception` or `terminate`), and an exact `value`
for a normal result. A value is a nonnegative literal or `{"entry": "parameter"}`.
Exceptional cases require `exception_type`, the original canonical IR type, and
may specify a scalar payload with `value`. Termination promises no final value.
For example, a scalar-new failure uses
`{"kind": "external-exception", "cpp": "std::bad_alloc"}`.

`Reify(ir, profile_id, function_id, contracts).inputs` and the retained
`specification/inputs/encoding.json` identify the exact environmental slots,
source nodes and canonical call contexts. Source parameters are separate slots
and never split or restricted by these cases. All environmental vectors must be
covered exactly once. Configuration is hashed in the strategy identity. The
additional `obligations.expected_outcomes` statement is checked by both kernels;
a supplied expectation is never an assumed source behavior. An assessment that
omits these extra expectations establishes only its stated partial-correctness
components and supplies no nonvacuous completion evidence.

## Installed component adapters

`schema.validate(report, semantics=..., schema_version=..., node_rules=...)`
supports installed additive `NodeRule(operation, fields, children, roles, validate)`
descriptors. Additional operations require a distinct dialect identity. A rule
cannot replace a scalar or lifetime operation. Shared validation still checks
every node's source, type, identity, child role and all ordinary lifetime rules;
the callback checks only its new operation. The extension identity must bind the
registry configuration and callback sources. No source JSON selects callbacks.
`ComponentAdapter.current_implementation(selected_definitions=...)` and component
generation bind the report's exact explicit supporting-definition selection.

`generate_component(..., adapter=adapter)` and
`LifetimeStrategy(adapter=adapter, expected_outcomes=...)` accept an explicit
`cpp_contracts.lifetime.adapters.ComponentAdapter`. Source annotations and JSON
reports cannot select or import a Python implementation. Omitting the adapter
retains the strict lifetime validator and rejects unknown dialects and operations.
The adapter fields are:

- `extension`: the installed shared-IR extraction descriptor, including its
  validator and implementation identity.
- `Reifier`: a subclass of `Reify`; ordinary function, statement and expression
  dispatch stays in the shared generator.
- `algebra_source`: the installed source file emitted as `Lifetime.antt`.
- `operations`: the common `BASE_OPERATIONS` tuple plus declared identifiers.
- `configuration`: JSON configuration copied at construction.
- `algebra_dependencies`: additional flat module names such as
  `ScalarLifetime.antt`, mapped to installed source paths.
- `protocol_version`: exactly `1`.

The generator declares and retains every algebra module. An owned wrapper can
import the original generic algebra as `cpp_contracts_checked.ScalarLifetime`
and extend it without copying its rules. Dependency names must be distinct
identifier-based `.antt` filenames; nested module paths are currently rejected.
The adapter algebra must preserve the `Code`/`run` interface, natural-valued
inputs and store, and the existing status, payload, lifetime and storage meanings.
These are explicit semantic obligations of an installed adapter, not facts proved
by an identity hash or by the hook itself.

Before recursive dispatch, `Reify.context` contains the adapter identity and
configuration, whole IR/contracts input fingerprint, canonical function/profile,
source revision/root, profile fingerprint and original observing contexts/source
references. The constructor accepts paired `validator` and `implementation`
callbacks for this composition; both must be supplied together. The generator
checks that source inputs, context and adapter identity stay unchanged and retains
them in `specification/inputs`. The encoding receipt includes both the reifier's
intermediate program and its exact emitted algebra term. It hashes the adapter helper, reifier and extraction
callback Python sources, combined core/extension identity, protocol, configuration,
operation names and every emitted algebra file. The strategy binds that identity.

Adapters emit model terms, never verdicts. Additional claims cannot replace the
required contract, safety, ownership or expected-outcome obligations. The shared
checker still invokes the actual elaborator and both kernels; the full generator
still rejects missing Rattle/MIR correspondence. This hook supplies no coroutine,
root-record, template, partial-construction or progress rule by itself.

## Evidence and assumptions

The shared verifier owns fresh source capture, typed joins, tool invocation,
manifest and input freshness, theorem/no-axioms receipts and outcome classification.
The lifetime strategy has no status-setting path. Its full generator submits the
actual executable relation to the common checker. Retained
projects include original IR/contracts, source-located object/encoding maps, the
generic semantics, exact theorem statements, elaborator logs and both-kernel logs.
The lifetime implementation identity includes the shared canonical-record helper
sources and is combined with the core inventory/IR identity.

Source guarantees trust pinned Clang/extraction, the reifier and declared semantics,
the contract translator and installed AnTT elaborator/kernels/native natural
extension. `standard-scalar-allocation-v1` assumes fresh aligned scalar storage or
`std::bad_alloc`, standard release, and no unobserved replacement allocator.
`cxx-scalar-exception-unwinding-v1` assumes the selected platform invokes C++ cleanup
frames and matches scalar handlers as modeled; exception-storage failure terminates.
These boundaries are explicit in shared reports and would make a successful full
proof conditional. Internal unproved functions are never external assumptions.

`tests/test_lifetime.py` compiles the actual C++ fixture in six declared profiles,
compares source results and compiler-instrumented destructor traces, injects
reference allocation failures and runs sanitizers on valid lifecycle paths and
leak cases. Undefined lifetime paths have checked model witnesses and are never
executed as native dangling-pointer or duplicate-release experiments. Instrumentation is
supplemental; it is not the verification semantics. `test_lifetime_components.py`
uses the shared source assessor and real AnTT/both-kernel executables. Its source
assessment is always unproved. Set `CPP_CONTRACTS_TEST_ARTIFACTS` to a fresh path
to retain source, contracts, encodings, projects and receipts.


The full generator retains `specification/inputs/imperative.rt`, its independent
original-IR traversal, before a closed target-language compiler pass propagates
constants and removes guards. The executable still performs scalar store writes;
it never calls the specification or reads the serialized V during generation.
`source_form` separately checks equality between that same V and the compiler's
full-store summary. The four source claims keep their original propositions.
The shared driver checks both kernels for the summary and `source_zero_tail`,
then checks the actual generated Rattle function and its executable verdict.
A tactic or resource failure leaves the obligation unproved.

The Rattle selector and returned cells are unsigned64 machine values. Its MIR
contract quantifies those actual machine domains, with original unsigned32/64 or
boolean source inputs. The source-form theorem separately quantifies unbounded
natural environmental values and cell indices. All allocated cells fit below
2^64. The checked zero-tail theorem permits a virtual-store lifting that selects
machine cells below 2^64 and returns zero above that domain. This describes the
closed, initially zero store used here; it supplies no arbitrary initial-heap
or external-record entry guarantee.

### Opt-in compiler-instantiated lifecycle bodies

The lifetime extension consumes the shared `native_lifecycle_owners` selection.
A record's exact canonical record ID and concrete USR must match one sealed
`NativeLifecycleDefinition`. Its destructor is the distinct `native-lifecycle:`
endpoint, with the genuine primary Clang source key retained as provenance.
The selected native body is never replaced with a template-pattern CAPI body.

The initial typed-body rule admits compound scopes, empty statements, boolean
field reads and logical negation, boolean `if`, and a no-argument void member
operator call with an exact canonical declaration join. Other native constructs
remain unsupported and propagate through callers. The additive
`native-lifecycle-body` NodeRule rederives the entire admitted ordinary IR body
from the sealed typed native tree, exact receiver and joined fields; altered
conditions, calls or bindings fail validation. Exact native source offsets are
retained; unavailable line/column positions are explicitly zero. Reverse record
member destruction uses the existing `destructor-body`/`destroy` rules, including
exception unwinding and termination. The reference executor, generic Code
reifier and independent Rattle emitter all index native supporting definitions.
No internal constructor, callback or destructor is assumed as an axiom.

These source components use the unchanged generic `Lifetime.run` algebra and
all-Nat environmental domains. They do not by themselves establish MIR
correspondence or close the complete issue. In particular, the original Seastar
`deferred_action` destructor can be lowered through the native endpoint, while
its actual `std::move` constructor helpers still need ordinary reference-result
concrete instantiated bodies and explicit supporting-definition closure before its callers can be
proved. Functional record construction and `decltype` category casts retain
source-bound native occurrence joins; no type-name special case supplies them.

Native-owner extraction requires an initially empty explicit
`native_lifecycle_receipts` list. Persist its full sealed capture documents beside
the report, including both original and final freshness observations. The stable
schema 2 descriptors retain source, body, fields, callees, context, tools and
producer binding; raw capture receipts stay outside semantic IR. Fresh semantic
reports compare in full without filtering volatile fields. Validate each sidecar
with the shared `validate_lifecycle_capture_receipt` helper and its descriptor.

Pinned compiler reference primitive
-----------------------------------

`extract_lifetime(..., builtin_targets=(canonical_id,), builtin_receipts=[])`
opts into the shared compiler-facts producer for an explicitly selected builtin.
`LifetimeStrategy` accepts the same two keywords and adds the explicit
`clang-ca7933-builtin-move-998-v1` frontend assumption. A successful full check
using this strategy is conditional on that assumption. The default configuration
rejects the extra operation.

The initial rule admits only the pinned compiler's numeric `BImove` identifier
998 with an exact free-function reference signature, canonical record USR,
original call/argument extents, selected declaration, enclosing function and
observing context. It consumes the public producer's typed descriptor and full
capture validator. A spelling or function name never grants semantics. The
`builtin-record-alias` node evaluates its original argument, including ordinary
callee effects and exceptions, then preserves that object's address and xvalue
category. It creates no object, cleanup obligation or callable definition.
Reify and the independent imperative emitter implement this argument traversal
separately using the existing lifetime algebra and store rules.

The caller must retain the full separate builtin JSON/query capture receipts
for both initial and final observations. Stable descriptors enter the complete
semantic IR; raw receipts do not. Both observations must validate and complete
IR equality stays strict. This transport is separate from native lifecycle
receipts; neither kind may be replaced by an input hash alone. This frontend
boundary does not resolve the documented native return-unwind discrepancy or
establish a source-preservation or MIR theorem by itself.
## Retained native producer evidence

High-level native lifecycle extraction uses the installed collector, with the
same explicit owner tuple and selected definitions at both source captures:

```python
from cpp_contracts.lifetime.evidence import LifetimeEvidence
from cpp_contracts.lifetime.verification import LifetimeStrategy
from cpp_contracts.verification import assess_source_contracts

evidence = LifetimeEvidence(native_lifecycle_owners=owners,
                            builtin_targets=builtin_targets)
strategy = LifetimeStrategy(expected_outcomes=expected_outcomes,
                            builtin_targets=builtin_targets,
                            source_evidence=evidence)
report = assess_source_contracts(
    source, database, profiles, lock, output, tools,
    strategy=strategy, selected_definitions=selected_definitions,
    native_lifecycle_owners=owners, source_evidence=evidence,
    selected_profiles=["c++23-dev"])
```

The owners are genuine selected callable IDs observed by the shared producer;
they are a subset of `selected_definitions`. The collector does not discover or
invent owners. The verifier creates distinct empty native receipt sinks for
initial and final extraction, saves the complete genuine producer JSON before
callback ingestion, and binds the retained file hashes into stage receipts and
history. Full builtin JSON/query packets also remain in each stage snapshot.
The collector validates every actual IR descriptor against its public producer
validator, owner, call, source context and current implementation. Strict full
IR comparison remains unchanged. Missing packets, callback changes, mutations,
verdict returns and raw-file replacement fail closed.

An installed component adapter with its own collector can be composed through
`LifetimeEvidence(delegate=adapter.extension.evidence, ...)`; the exact delegate
must belong to the selected extension. Its observations remain in immutable
stage history. Custom semantic adapters still require their own independent
executable traversal. Evidence-bearing ordinary lifetime proofs use the actual
installed `Reify`, base operations and `Lifetime.antt`; the internal adapter's
full implementation identity is part of strategy provenance.

`assess_source_contracts` always reports global/MIR status as unproved. Raw
capture validation is not a source, refinement or MIR proof. The source-only
collector integration does not resolve the recorded native result-unwind
compiler discrepancy or establish coroutine progress.

## Borrowed record entry (unverified development increment)

Schema 5 derives an external entry layout from one actual record-reference
parameter and its validated canonical record/field identities. The original
lowerer already retains those identities; this increment does not invent a
constructor occurrence or change the C++ body. The entry importer supports
nonunion records with recursively supported unsigned32/64 and bool fields.
Original root and member identities, source extents, parent/root addresses and
field paths remain in the generated encoding and independent allocation
receipts. Both reference categories refer to existing storage; neither adds
root or child destruction to the automatic cleanup stack.

Reference syntax supplies no constant imported object-state invariant. Every
root and nonunion member record has an explicit state-tag input. Every record
and scalar has independent lifetime, initialization and storage inputs, in
addition to the scalar's original machine value. Thus a still-live parent does
not silently imply that a previously destroyed child is alive. No count bound,
zero-value restriction, hidden initialized-value assumption or finite value
enumeration is added. The generated source theorem quantifies all these inputs;
no new metadata premise is added to the original requires clause. A source read
or specification field observation must discharge its actual lifetime/storage
and initialization requirements. Invalid metadata or an unconstrained
uninitialized field can therefore prevent a positive safety/definedness theorem.
An ownership/entry-state validity interpretation still needs its own checked
rules. Existing closed scalar inputs retain their old behavior.

The source reifier and imperative emitter independently import values and flags
and execute ordinary original IR. Internal reference calls alias the exact
borrowed `Binding`/`Storage`; they do not create another owner. Multiple external
root references currently refuse because possible same-object/subobject overlap
requires an explicit alias relation. Pointer-valued entry fields also refuse
until their provenance and reachable storage have an entry rule. Signed fields,
volatile/bit fields, base subobjects, virtual layout/dispatch and unions retain
their existing extraction refusals. Borrowed-loop invariants require another
snapshot rule. These refusals do not assert that the original source is wrong.

Typed field predicates resolve through the actual imported source layout.
`old` uses `entry_state`, including reachable field values and initialization
metadata; normal postconditions use `source_main`. Nonempty scalar-field
`modifies` clauses produce an explicit external-footprint obligation. They may
change that field's value/initialization state, while preserving its lifetime
and storage, every other imported field, root and child lifetime metadata.
Whole-record lifetime footprints and root ownership predicates still refuse.
Named AnTT predicates, including an undefined owner-shard predicate, do not
acquire an interpretation from this entry layout.

A pure-model call requires the exact current canonical source body, parameter
alias, source/dependency fingerprints and explicit pure declaration. The first
read-only getter rule admits one expression return over original scalar fields,
with supported conversions/arithmetic. It refuses stores, calls, temporaries,
throwing expressions or any unavailable concrete callee. A pending annotation
supplies no axiom: the generator emits separate normality, value and purity
obligations from the actual getter Code at each required snapshot. In the full
route an additional universal proof-observation selector chooses the original
operation or independently traversed entry/exit getter body. These selector
cases are retained in the whole-store correspondence, not validated by a stored
success bit. Primary source-contract claims still concern `source_main`.

The frame has two explicit obligations. The independent Rattle function retains
an arbitrary unsigned64 value for an out-of-layout output cell rather than
returning zero; `source_frame_tail` and the unchanged universal selector bridge
must check it. Separately, `borrowed_frame` quantifies an arbitrary Nat-valued
untouched store and every Nat selector, relating `source_framed` to the finite
access footprint. A static locality validator refuses dynamic/out-of-footprint
algebra accesses in this increment. That validator is not a theorem: the actual
source-frame, full-store and MIR obligations must still pass their checkers.
Private control/local cells and imported cells have separate generated origins;
this representation makes no native address/layout or ABI claim.

Legacy positional scalar counterexample APIs refuse borrowed entry reports;
they cannot silently set imported fields, flags and framed state to zero. A
borrowed negative needs an explicit typed receiver-state witness. Pure host tests
exercise import/alias associations, snapshots, initialization flags, unchanged
lifetimes/fields, generated obligations, target differential traces and failure
boundaries. They do not run Clang, AnTT, MIR, an executable or a container. The
`lifetime-borrowed` C++ fixture is prepared for a later pinned frontend/checker
run and has not been extracted or proved by those host tests.

The initial Seastar experiment used six clauses and the full machine count
domain. The [fork's revised contract](https://github.com/dkropachev/seastar/commit/45fef47245f7b5dd5039db441891d5647db46367)
requires spare capacity only for open entry. The optional conversion,
base/union/promise representation and ownership/shard interpretation still
need general source correspondence. This increment proves neither `try_enter` nor `close`/`leave`
and does not close any of the seven Seastar suite areas. Native return-unwind
acceptance stays false as a separate original-C++ compiler boundary, not an
additional prerequisite for a source-suite theorem. All new generated proof
statements and schema-5 correspondence remain unverified until actual checks.

## Direct getter on a polymorphic receiver

The lifetime extractor can import one field of a complete borrowed object
with a virtual destructor. The field must be an ordinary nonmutable,
unqualified 64-bit `unsigned long`. The nonvirtual `const noexcept` method
must take no arguments and return that field directly. Both the member
layout capture and the independent getter observation must agree on the
receiver, method, field and address. The IR records the getter observation
digest and full field layout in `borrowed_getter`. Only the selected
field enters the lifetime store. Other fields and dispatch state remain
opaque. The layout offsets are byte positions in the C++ object, separate
from the logical addresses of lifetime cells.

The validator restricts that view to the original direct load. It cannot
serve as a subobject, local object or cleanup rule. The complete-object
projection is an explicit unresolved entry obligation. A successful
extraction leaves caller provenance, lifetime phase, initialization,
aliasing and ownership to be established. Source certification still
refuses this borrowed entry. Virtual dispatch, virtual deletion and
construction of the receiver remain unsupported.

## Borrowed Boolean conversion through nonvirtual bases

A second projection covers a single `return bool(member)` on the same
kind of complete receiver. The conversion must return a call on a direct
nonvirtual base of `this`. The helper must return an ordinary Boolean
field reached through a payload member and an unambiguous chain of
nonvirtual bases. All three definitions must be nonvirtual, nullary,
`const noexcept` and visible in the translation unit.

The `borrowed-conversion-read` node binds the receiver to those three
definitions and the selected field and base declarations. Its entry
layout retains the full path with byte-aligned offsets. Every record
along that path, including a base at offset zero, has a distinct logical
block for phase, lifetime, initialization and storage. The terminal
block holds the Boolean value and its own metadata. Both translations
require complete live records, initialized storage and a readable
terminal field. A failed check stops the model with status 4.

The projection cannot construct, destroy or copy an object. It leaves
the actual subobject lifetimes, base adjustments, access rights and
caller ownership unresolved. A successful read of the imported logical
state does not certify a C++ caller or the enclosing contract.

## Borrowed conditional increment

The nonconst rule admits a single automatic Boolean initialized by
negating the conversion above. The same variable must control a sole
prefix increment and supply the return value. The destination must be
a separate, ordinary 64-bit `unsigned long` field. The extractor retains
the original declaration, branch and discarded increment. It also
records the conversion call site, subobject path and destination field
in `borrowed_update`.

Both translations preserve the unsigned update, including wrap at the
maximum. Any mathematical postcondition that excludes wrap still needs
a separate caller precondition. A false branch does not read the counter.
An observation can use a getter on this receiver only when the complete
layout and the selected counter declaration or the exact conversion
path and helper bodies match. The ordinary borrowed entry and model
correspondence obligations remain open.

## Borrowed release prefix

`projected_release.lower_release_prefix` takes a Clang definition, the
companion increment's `Reify` instance and its two getter expressions.
It checks the layout and recaptures the companion conversion in the
release translation unit. It accepts a prefix decrement followed by
`if (!count && state) { notify(); }` with the same unsigned field and
conversion as the increment. The terminal statement must be a void call.
The getter bindings supply the guard and logical address of each read.
Only a zero result after the decrement evaluates the conversion.

The returned program stops with status 7 before evaluating the terminal
call, including its receiver and arguments. Its receipt identifies the
definition, call site, selected callee and typed subtree. Before resuming
at that point a client must independently bind the full call and establish
its effects. An unsigned decrement at zero still wraps. The caller must
supply a positive count for a non-wrapping release. This component leaves
the method's ordinary extraction status and source obligations unchanged.

## Borrowed close branches

`projected_close.lower_close_branches` checks two reads on the same
receiver as the companion increment and release. It recognizes a
single-iteration assertion on a Boolean conversion with a literal message,
an overloaded assignment on that member, a notification guarded by a zero
count and a handle return through the same arrow operator. A different
member, count field or control path fails extraction.

Each fragment imports a separate receiver state. Both return status 7
at a pending effect. Cell 1 identifies the operation at that point.

| Fragment | Guard | Pending operation | Cell 1 |
| --- | --- | --- | --- |
| `before_install` | Member engaged | Assertion handler | 0 |
| `before_install` | Member empty | Assignment, including evaluation of its operands | 1 |
| `after_install` | Count zero | Notification through the installed member | 2 |
| `after_install` | Count nonzero | Handle construction and return | 3 |

The receipt binds each operation to the selected callee and the complete
typed statement in the source definition. The caller must establish
successful installation and the resulting state before using the second
fragment. If the notification runs, its post-state must feed the return.
No effect, result-object lifetime, or normal exit is inferred from these
reads. The complete method retains its ordinary extraction status.

## Schema 6 borrowed entry development boundary

Schema6 adds the lifetime-owned `borrowed-entry-boundary` NodeRule. Its typed
source descriptor wraps the unchanged ordinary member/reference-function body.
It records canonical parameter/type/field paths, original extents, exact active
source/profile/tool context and declared CV/mutable observations. Declared
field facts use Clang qualifier/mutable APIs. Method constness is a declaration
fact; implicit-object volatile qualification is currently unresolved. No type
spelling, non-const signature or desired body result establishes runtime
writability, object lifetime, initialization, alias or provenance.

`ordinary_complete_candidate` is an explicit numeric conditional relation:
completed records have state2/lifetime/init/storage1; scalar members have live
storage and retain initialization0 OR1 and every original machine value. This
is a development candidate, not a language-validity proof. Raw source execution
and independently emitted Rattle are unchanged and unconditional on that
relation; all original inputs, Nat selectors and arbitrary framed stores remain.
Low-level generation additionally emits ordinary source/safety candidate goals.
No complete-language or C++ caller proof follows from them.

The mandatory base `LifetimeStrategy` preflight retains
`specification/inputs/entry-obligations.json` and refuses borrowed source
certification while runtime/caller/phase/alias/CV obligations remain unresolved.
This is separate from unchanged user requires/type/ghost predicates. The sidecar
lists exact required representation, coverage, type-invariant, source/getter/
caller entry, footprint and raw-correspondence roots with unresolved/unproved
statuses and source locations. It does not supply theorem verdicts. Constructor/
destructor phase cases, source record returns, readonly/cast/provenance and
owner models are not silently declared invalid. Adapters with another declared
language retain their existing explicit admission rules; no generic source
suite acceptance is inferred from them.

`admissibility.diagnose` requires a complete typed raw assignment; no missing
flag becomes zero. It can report incompatible model tags or unresolved numeric
complete cases. There is deliberately no established-caller route yet: a
Boolean, declared qualifier or string claiming proof cannot establish a caller.
Absent-root status4 is expected model-domain refusal, not a valid-source bug.
An initialized containing record does not force scalar values initialized;
set-before-read may be defined, while the original getter on an uninitialized
field still produces the existing source safety failure.

The schema 6 accounting fixture constructs an object inside `update_count`
and calls its original increment method. Both kernels check the machine
arithmetic postcondition, normal return, preservation of the other field
and cleanup for every 64-bit input and both Boolean values. A separate
boundary statement checks the wrap to zero and disagreement with the
mathematical successor. The post-destruction observations describe retained
model cells. The C++ caller never reads a destroyed field.

The original gate's optional/base/union/access paths, actual
constructor representation invariants, old/call-based getters, owner-shard
resource and capacity at each caller remain unproved. The revised gate
clauses and seven actual Seastar suite areas remain required. Native/object/ABI
assurance remains a separate extension; source-suite status is still UNPROVED.

The numeric complete case is not an exhaustive classification of all ordinary
C++ calls: ended/reused subobjects, phase contexts and readonly/cast access need
actual source/world evidence. Such cases remain unresolved, rather than being
removed from the language domain. Entry/caller/getter root names in the sidecar
are pending mandatory obligations; this increment does not emit fake theorem
proofs for them. The base strategy therefore refuses borrowed certification.

## Direct unsigned getter and generated Rattle MIR

`getter_mir.capture_read` independently follows the single return expression
of a const nonvirtual getter in a live Clang translation unit. The accepted
field is an unqualified, nonmutable, 64-bit `unsigned long` directly on
the receiver. `getter_mir.generate` joins the canonical method, source
extent, owner, declared field and byte offset with a reviewed member
projection. Use a second translation unit for the target capture and check
both compilation contexts and dependency sets. The Rattle emitter uses the
second field observation. The specification uses the program from
`lower_member`.

For an arbitrary logical store, `obligations.source_contract` requires the
generated lifetime program to return the selected value normally, clear
the exception tag and preserve all other cells. `obligations.source_frame`
relates execution with the field initialized in an arbitrary store to
execution with just the queried frame value and field value. It quantifies
over every natural-number selector. The generated Rattle function takes
three unsigned 64-bit parameters, the field value, the previous value at
the selected cell and the cell index. Its postcondition compares its
result to the same program run through the lifetime interpreter. Index 0
selects status, 1 selects the return value and 3 selects the exception tag.
For every other index the original field or frame value must survive.

Use the returned manifest with `ProofTools.check(project, manifest=manifest)`
and the pinned toolchain. The default full check includes the standalone
obligations, the Rattle theorem, the verdict and the backend action graph.
The source CI suite tests the capture and project layout. The bounded
proof suite checks both standalone equations and a wrong-field mutation.
The full Rattle build is a separate check. Its scope is the generated
component on represented inputs. It assumes entry with a live, initialized
field and valid access. It cannot certify a C++ caller, infer a sidecar
contract, or establish correctness of an original native executable.

## Reading through a const subobject getter

`lower_member(..., getters=...)` accepts a map from a callee USR to an
`InlineGetter`. Supply the records, source buffers and arguments for
`observe_borrowed_getter` from the same live capture. The lowerer checks the
reviewed path and each definition again when it reaches the call. It requires
the call to use a direct field of the enclosing object, with matching source
buffer, declaration, const receiver conversion, type and layout. It rejects
an expression summary for the same call.

The emitted load starts at cell 8 and adds each byte offset in receiver
order, including nonvirtual base adjustments. The sum must fit a 64-bit word.
The receipt records the body digests, terminal field and individual offsets.
Each callee must directly return the selected scalar or the next const
getter in the chain. The result remains conditional on a live and initialized
subobject path, a valid scalar representation and permission to read it.
This does not cover mutable access, union activation, constructor effects,
virtual dispatch or other internal calls.

## Borrowed nonvirtual member components

`cpp_contracts.lifetime.member.capture_members` reads a selected set of
nullary, nonstatic, nonvirtual `noexcept` methods using a live `IRClang`
translation unit. It records the enclosing source buffer, canonical identities,
typed statement trees, complete object size and alignment, field offsets and
the virtual destructor identity. A virtual destructor is allowed on the
borrowed complete object. The component neither calls it nor constructs a
partial record in the ordinary lifetime IR. Base receivers, bit-fields,
overlap and virtual calls are outside this fragment.

`lower_member` takes a separately reviewed digest of the entire projection
and emits the existing `Lifetime.Code` algebra. A conditional component assumes
a live, fully initialized receiver and exclusive access throughout the call.
The caller retains cleanup responsibility. Control cells 0 through 3 retain
their existing meanings. Cell 4 holds one automatic Boolean. A supported field
occupies one natural-valued cell at 8 plus its byte offset. This addresses
logical field values, not machine bytes. Other cells, including virtual
dispatch state, remain opaque. Direct unsigned reads and discarded prefix
updates use the declared field and its width. A conditional block evaluates
its guard after earlier writes. Short-circuit conjunction selects its right
operand only for a true left operand.

An installed consumer can provide explicit `Summary` terms for reviewed
call expressions, statement effects, assertion expansions and non-scalar
return transfers. Each term must match the exact typed subtree digest and
role. The report retains the premise descriptions. These are trusted model
inputs. Reviewing the projection and the summaries is essential, especially
for implicit conversions, macro expansions and internal calls. A changed
projection or an absent required summary stops lowering. Consumers should
also recheck the compilation context, sidecar, library dependencies and
toolchain. Use the generated program with the shared AnTT algebra to check
component equations. This API always returns `unproved` and
`source_acceptance=false`. It provides no proof of caller admissibility,
callee implementations, dynamic destruction or independent MIR correspondence.

### A getter on a fresh automatic receiver

`automatic.capture_automatic_getter` starts at a live Clang definition of
a nullary, nonthrowing free function with two statements. It declares a
local complete object and returns an unsigned value from a direct const
getter on that object. The capture follows the referenced constructor,
local declaration, method and field. It retains the caller, layout, field
declarations and destructor, including the typed cleanup body. The default
constructor must have an empty body and no explicit initializers. The
selected field must have an in-class nonnegative integer literal initializer.
The getter may only read that field. Other record members require separate
models for construction and destruction. The capture rejects extra statements,
alias expressions, intervening calls, temporaries and static storage.

`automatic.lower_automatic_getter` requires a reviewed digest of the full
capture. It emits construction, getter and destruction programs as well as
the composed lifetime program. The getter saves its result before cleanup.
Other fields are destroyed in reverse declaration order after the destructor
body. Each modeled field operation and each unhandled destructor body needs
a `Summary` keyed by the digest of the declaration and role. Callers must
review the source and toolchain dependencies of each assumption, including
the possibility of escape, reentry or shard changes.

With `guarded_cleanup=True`, the capture resolves the complete object's
destructor and an empty, nonvirtual `void () const noexcept` helper. The
destructor must check the same unsigned field that the caller read, using
`do { if (!(!field && "message")) ... } while (0)`, then call the helper
on the same receiver. The literal converts to a non-null pointer. The
lowerer emits a requirement that the field is zero. A nonzero value stops
the model with incomplete status 4 before the excluded branch. The rule
provides no semantics for failure handling. It refuses a second summary
for the destructor body. The exact automatic type fixes the destructor
even when its declaration is virtual. Deletion through a base pointer
and virtual calls in the destructor still require separate rules.

The component uses one private receiver per synchronous invocation. Input 0
identifies the executing shard. Logical cells 4 through 7 hold the phase
(1 constructing, 2 complete, 3 destroying, 4 ended), the selected scalar's
initialization flag, the shard at construction and the storage flag. The
surrounding proof must check these cells at the getter and check the actual
return and storage release after cleanup. The final store retains historical
field values. No source read occurs after lifetime end. These cells are
private to this fragment and cannot be shared with a method using scratch
cell 4. Direct getters need no scratch.

A checked equation about this particular caller remains conditional on its
summaries and synchronous shard model. It supplies no general borrowed-entry
verdict. The production admissibility gate remains in force.

### Consecutive calls on one automatic receiver

`automatic_trace.capture_automatic_trace` takes a live Clang caller and a
selected local. It records default construction, a contiguous sequence of
direct nullary member calls, their result declarations and the destructor
of the complete object. Repeated calls have distinct sites and share the
member definition. Every explicit reference to the local must be accounted
for. The typed caller includes statements before and after the sequence so
a consumer can check the surrounding code separately.

`capture_thread_slot` follows a direct unsigned load through a helper that
returns the address of one static thread-local variable. A consumer must
check initialization and thread identity and rule out intervening writes.
Both captures remain unproved. They do not establish that a callee keeps
the receiver private, that control returns normally or that cleanup runs.

### Checking stack links in optimized code

`local_memory.replay_local` accepts reviewed, complete Clang module
digests, a mapping from symbols to modules, record sizes and a nullary
caller returning the current thread's unsigned ID. It follows the reached
blocks across direct calls. Pointer values retain an allocation identity
and byte offset across scalar and two-lane loads and stores. The replay
checks every access against the live allocation and its alignment,
requires initialized typed loads and rejects overlapping typed cells.
An allocation cannot end while a different live allocation still stores
a pointer into it. The lifetime markers describe stack storage only.

The replay permits two external addresses. The thread-local slot is
read-only and the vtable address is opaque. The slot's i32 value remains
symbolic and the caller must return it. Reached unknown calls, pointer
casts, writes outside live local storage, repeated blocks, recursive
calls and unsupported instructions stop the replay. Untaken branches
supply no evidence about other executions.

This check assumes well-formed optimized x86-64 Clang output, the reviewed
ABI and layout, the selected definitions at link time, a stable thread
and zero bytes for a null pointer. It trusts compiler metadata and the
translation to the recorded events. It does not establish source-level
exclusivity, subobject lifetimes, optimizer correctness or a verdict for
a linked executable. The result always retains `source_acceptance=false`.

### Checking the order of base-pointer conversions

`base_order.constructor_order` follows an instantiated Clang JSON
`DerivedToBase` conversion to the exact embedded field declaration.
It checks semantic initializer order. Passing a pointer to a member's
base as a direct base constructor argument happens before the member's
construction, even if the source lists the member first. A direct
assignment or member call in the constructor body follows construction.
See [C++23 construction and destruction](https://timsong-cpp.github.io/cppwp/n4950/class.cdtor)
and [initializer order](https://timsong-cpp.github.io/cppwp/n4950/class.base.init).

`replacement_order` distinguishes saving a base pointer before placement
from assigning a member and then binding its base. In the first case a
later use needs a new justification. [C++23 object lifetime](https://timsong-cpp.github.io/cppwp/n4950/basic.life)
excludes [base subobjects](https://timsong-cpp.github.io/cppwp/n4950/intro.object)
from automatic pointer retargeting.

`check_order` emits a restricted lifetime obligation from a reviewed
observation. It assumes an ordinary member lifetime, no intervening
reconstruction, a successful assignment and the selected callee bodies.
The caller must bind the selected symbol, source extent, compiler and
dependencies. An unsupported expression stops extraction. A successful
local check provides no whole-program verdict.

## Extended C++23 lifetime & IR extraction (templates, subobjects, intrusive lists, dispatch, unwinding)

Issue #191 extends the schema-6 lifetime dialect with five additive,
source-linked capabilities. Every construct retains strict AST-to-IR
validation, `Lifetime.antt` algebra reification (`Reify`), independent
finite-store Rattle lowering (`Emit`), and concrete reference execution
(`LifetimeMachine`). Unsupported C++ constructs continue to fail closed as
`unsupported` and propagate through callers.

### 1. Clang-instantiated templates and canonical specialization receipts (`templates.py`)

`capture_specialization_receipt` and `capture_template_specializations` bind
concrete Clang-instantiated class templates (such as
`basic_semaphore<ExceptionFactory, Clock>`, `future<T>`, `future_state<T>`,
`promise<T>`, `sharded<Service>`, `deferred_action<Func>`), class-template
members, and function templates through libclang's template-argument C APIs
(`Cursor_getNumTemplateArguments`, `Cursor_getTemplateArgumentKind`,
`Cursor_getTemplateArgumentType`, `Cursor_getTemplateArgumentValue`, and
`Type_getNumTemplateArguments`).

Every `template-specialization-receipt` seals:
- Primary template identity (`id`, `usr`, `qualified_name`, `kind`, location, extent).
- Ordered concrete specialization arguments (canonical type spelling, declaration USR,
  layout size/alignment, or exact signed/unsigned integral value).
- Enclosing class specialization (for class-template members).
- Specialization source location/extent, parsed file buffer SHA-256, `source_fingerprint`,
  and `receipt_fingerprint`.

Selected concrete function template definitions lowered by `LifetimeLowerer`
wrap their lowered body in `template-specialization-boundary` carrying the
verified receipt. Mutating any argument, argument order, template USR,
location, buffer digest, or fingerprint fails closed with `IRError`.

### 2. Record subobject lifetimes (`subobjects.py`)

Adds explicit lifetime IR nodes, validators, algebra reification, independent
Rattle lowering, and Clang AST layout capture (`capture_subobject_layout` via
`Type_visitFields` so instantiated template records with empty CIndex children
preserve exact instantiated fields and anonymous union members):

- **Optional storage (`std::optional` / `optimized_optional`)**:
  `optional-init`, `optional-emplace`, `optional-reset`, `optional-access`,
  `optional-is-engaged`. Accessing an unengaged or reset optional fails closed
  with status 4 (undefined behavior).
- **Placement construction and explicit destruction (`construct_at` / placement `new` / `~T()`)**:
  `placement-construct` and `placement-destroy`. Double placement construction
  without intervening destruction, or destroying unconstructed/already-destroyed
  storage, fails closed with status 4 while preserving reusable storage.
- **Discriminated union payload tags (`future_state<T>`)**:
  `union-init`, `union-activate`, `union-deactivate`, `union-read`, `union-tag`.
  Activating over an already-active variant or reading/deactivating an inactive
  union payload tag fails closed with status 4.
- **Default member initializers**: `capture_subobject_layout` binds `FieldDecl`
  default member initializer expressions alongside `LifetimeLowerer`'s existing
  declaration-order initialization and constructor-override suppression.

### 3. Intrusive list ownership (`intrusive.py`)

Models `boost::intrusive::list` waiter and subscription queue ownership without
class-name intrinsics (`intrusive-list-init`, `intrusive-hook-init`,
`intrusive-link`, `intrusive-unlink`, `intrusive-hook-move`,
`intrusive-hook-destroy`, `intrusive-list-destroy`, `intrusive-hook-is-linked`,
`intrusive-list-empty`, plus Clang AST structural capture via
`capture_intrusive_ownership`):

- Tracks link/unlink state (`owner_list_id == 0` vs owning `list_id`) and live
  member counts per list.
- Enforces single-list membership: double-linking or cross-list linking fails
  closed with status 5 (ownership/invariant failure).
- Enforces non-dangling destruction and move: destroying a linked `safe-link`
  hook, destroying a nonempty list, moving into an already-linked destination
  hook, or auto-unlinking against an already-destroyed list fails closed with
  status 5.

### 4. Virtual dispatch and type-erased callbacks (`dispatch.py`)

Models polymorphic interfaces (`task::run_and_dispose`, `continuation_base`,
`io_completion`) and type-erased/user callbacks (`noncopyable_function`,
template functors, function pointers) through explicit, sealed behavioral
contracts (`virtual-interface-contract`, `type-erased-callback-contract`) and
`virtual-dispatch-call` / `callback-dispatch-call` IR nodes, plus Clang AST
site capture (`capture_dispatch_sites`):

- **No silent axioms (#217)**: missing or withdrawn contracts fail closed
  (`assess_dispatch_obligations` returns `status="rejected"`, `Reify`/`Emit`
  refuse with `Unsupported`, and `execute` returns `incomplete`).
- **Explicit unresolved assumptions**: contract-abstracted virtual dispatch and
  type-erased callbacks MUST record explicit `unresolved_assumptions` with
  `used_as_axiom=False` and `discharged_by_safety=False` (even when a contract
  declares `override_set_closed=True` or `verified_implementation`, until
  override bodies are inlined with checked call-site preconditions and
  closed-world hierarchy evidence; `unconditional_proof_allowed=False`).
  Attempting to omit them fails schema validation. Unbounded callbacks record
  `callback-nontermination-boundary` and refuse unconditional termination/
  completion claims. Nonempty `modifies` footprints fail closed until memory-
  havoc rules exist.
- **Reentrant callback frame/aliasing obligations**: calling a virtual method
  or callback declaring `reentrancy != "non-reentrant"` (including
  `"bounded-reentrant"` and `"arbitrary"`) or
  `frame_aliasing != "disjoint-from-caller-frame"` while
  `caller_frame_guard="frame-borrowed"` fails closed (status 5 in both Algebra
  and Rattle; rejected by `assess_dispatch_obligations`). Invoking a null
  receiver or empty callback fails closed with status 4.

### 5. Exception-unwinding and `noexcept` boundary edges (`unwinding.py`)

`extract_unwinding_graph`, `validate_unwinding_graph`,
`check_unwinding_obligations`, `unwinding-boundary`, and Clang AST
`capture_exception_boundaries` represent normal, `unwind`, `cleanup-unwind`,
`partial-construct-rollback`, `double-exception-terminate`,
`noexcept-terminate`, and `catch-handle` edges explicitly:

- Dropping or reordering any required destructor or partial-construction
  rollback cleanup on a throwing/unwinding edge fails closed with a
  `dropped-cleanup-on-unwind` violation. Dropping any required
  `double-exception-terminate`, `noexcept-terminate`, `catch-handle`, or
  escaping `unwind` edge also fails closed with an explicit violation kind.
- Handler matching checks each `try` block's handlers sequentially against the
  thrown exception type (`catch(...)` or exact match for a known thrown type);
  mismatched handlers or non-catch-all handlers around calls/dispatches with
  unknown exception types continue unwinding to outer scopes/boundaries.
- Leaving a linked `safe-link` intrusive hook (including across `if`/`else`/`while`
  branches and `intrusive-hook-move` transfers) uncleaned on a throwing path
  fails closed with `dangling-intrusive-hook-on-unwind`.
- An uncaught exception reaching a `noexcept(true)` function boundary MUST
  route to `noexcept-terminate` (`exit:terminate`, matching status 3 in both
  Algebra and Rattle), never an escaping `unwind` edge; violating a
  `no_terminate=True` source contract fails closed with
  `noexcept-terminate-contract-violation`.

### Trust boundaries

These extensions trust pinned Clang 22.1.8 parsing/type checking, libclang
template/layout/virtual queries, the IR schema validator, and the checked
reifier/emitter correspondence. Open virtual overrides and arbitrary user
callbacks remain conditional on their explicitly recorded caller/override
contracts (`used_as_axiom=False`, `discharged_by_safety=False`). Neither
receipt validation nor concrete differential traces replace full AnTT/Rattle
kernel proof checking for a downstream C++ target.
