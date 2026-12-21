# Native frame implementation status

The retained original development model now has checked universal model
equations: all 13 natural-valued environmental slots and the entire natural
store, including its arbitrary tail. The original 12 statements and 121
supporting equations passed one combined BOTH check with no axioms. This is
the historical model result described in the [acceptance map](acceptance.md).
It establishes neither the original C++ execution relation nor the conservative
storage-omission alternative's applicability. Default complete-coroutine source
admission remains unsupported.

The implementation milestones below describe earlier scoped checks as well as
the installed candidate. Earlier failures and partial results remain evidence;
they are not the current universal model result. The latest host source-rule
candidate stops at the source-bound promise-address builtin/ABI relation before
initial suspension. That relation and the full source-state simulation remain
unproved. No proof or native run was repeated for the accepted-main integration.

## Capture and generic operational rules

The installed selected-constructor adapter uses the shared inventory
`capture_query` transaction. Its static AsIs matcher asks Clang for the actual
selected constructor declaration. The transaction binds the installed consumer
module, original parse arguments, tool bytes, frozen parsed buffers,
preprocessing, diagnostics, native transport and raw output. It retains the
normal producer history. This transaction binds provenance; it does not prove
coroutine execution semantics.

`native_endpoints.capture_endpoints` joins diagnostic source anchors and native
dump kinds/types to the original canonical declaration index and a unique
source-ranged object in the retained native JSON. Native pointer identities are
local to each observation. Repeated opaque references to one object deduplicate;
distinct objects collapsing to one anchor are refused. No constructor is chosen
from a class name, constructor type, or an assumed trivial constructor. Macro
source stacks, absent selected declarations and ambiguous joins remain explicit
limitations. Defaulted selected declarations are identified without gaining an
execution rule; implicit copy declarations outside the original index remain
unresolved.

`frame_source.lower_frame_prefix` lowers actual hidden scalar parameter copies
and the selected explicit promise construction into the existing typed lifetime
IR. Copy bindings preserve the original parameter/native-copy association;
substitutions direct later body lowering to the persistent copy. The selected
promise constructor and destructor are ordinary canonical callees. This is a
partial prefix with `proof_status: unproved` and an unsupported complete entry.
It is not substituted for the whole coroutine body or assessed as a completed
coroutine contract. Return-object construction, record-parameter copies,
awaiter storage, full-expression cleanup and all coroutine transitions still
need source-linked integration.

`FrameLifetime.antt` adds control operations over unchanged scalar lifetime
`Code`/`run`: distinct lifecycle/storage/continuation cells, guarded resume and
destroy, scope retention during suspension, and bool/void await-suspend routing.
Actual source invocation and cleanup code must be supplied by the source
lowerer. The generic checked equations in `FrameRules.antt` quantify arbitrary
callee bodies and stores. Both kernels check retention, active cleanup,
refused invalid resume, and bool/void/throw routing with no axioms. An altered
algebra that skips every cleanup is rejected. These are generic operational
lemmas, not source-frame or progress theorems; no invalid native lifecycle is
executed.

Run `tests/test_async_endpoints.py` in the accepted image for four actual
source tests and five transport tests. It retains the native JSON, raw query,
exact receipts, typed prefixes and canonical joins. Rehashed substitutions of
source, dependencies, backend and consumer identity are rejected. Run
`tests/test_async_frame_code.py` for the actual generic algebra and cleanup
mutation checks. Missing installed tools cause explicit skips, not proof
receipts. Every checker invocation remains bounded at120seconds.

Full source-frame correspondence requires the actual out-of-root standard
library callees and their typed record/return-object semantics to enter the
shared source closure. A separate standard-library AST reifier, an assumed
`coroutine_handle` implementation or a handwritten Rattle counterpart does not
fill that gap. Full IR-to-MIR correspondence, universal asynchronous scheduler,
shard/message ownership and explicit fairness-based progress remain pending.

The development `language.FrameExtension` uses the shared additive `NodeRule`
registry. Its `coro-primitive` nodes retain the actual implicit compiler
`BuiltinAttr` declaration, selected canonical identity, signature, source
occurrence and same-input native observation. Ordinary source callees retain
their ordinary shared lowering. The installed `component_adapter()` supplies
`FrameReify` and the frame algebra to the existing source assessor; source data
cannot select an implementation or return a checking verdict.

Actual instantiated `alignof` expressions use Clang evaluation and a native
owner/source join. Record addresses and pointer erasure used by the promise
builtin also require actual native cast kinds, pointer types and source ranges.
Their representation nodes are restricted to the first operand of that builtin.
They cannot authorize ordinary byte access, pointer arithmetic, or conversion
back to an arbitrary record. The primitive fixture checks these source joins,
rejects an escaped representation, and checks a null-frame refusal without
executing an invalid native operation.

`frame_runtime.FrameRuntime` dispatches over allocations registered by the
source reifier. Object footprints and control cells must be distinct, including
across frame instances and from primitive result temporaries. Resume retains the
registered source continuation; destroy retains completed-object cleanup and
storage release. Promise conversion checks storage, promise lifetime and the
actual alignment. Allocation-address accounts for an elided allocation. Generic
kernel tests check these effects and guards, including rejection of a wrong
continuation result. A registered frame table is not an external-frame model:
unrestricted pointer roots remain outside this proof subset.

The Awaiter decomposition fixture includes the original `coroutines.cc` bytes
unchanged and calls its actual constructor, ready/resume methods and destructor.
Three checked source-model components establish cleanup on ordinary completion,
abandonment and exception unwinding. They retain all unsigned source inputs and
all natural-valued environmental classes, with explicit successful and
exception-storage termination outcomes. Valid compiled calls supplement those
components. They do not replace the complete coroutine factory, parameter and
promise storage, awaiter retention, program counter or destruction proof. Those
source-frame rules and their independent Rattle/MIR correspondence remain
unfinished.

`frame_source.lower_factory_initialization` lowers the actual hidden parameter
copies, selected promise construction and `get_return_object` result into common
typed lifetime IR. The result initializer uses the caller-owned `record-result`;
the hidden return reuses the same native result occurrence. Clang gives several
implicit expressions the function-name source range, so this lowering binds the
specific `CoroutineBodyStmt` result role, its canonical member declaration and
its exact hidden promise receiver. It does not select by method spelling or by
record name. The resulting artifact retains the required order: frame allocation,
parameter copies, promise construction, caller-result initialization, initial
await, then caller-return completion.

The source initialization test covers both original coroutine bodies and rejects
six rehashed substitutions of the promise receiver, returned occurrence and
canonical callee. Its common IR descriptors and types are checked. This is source
lowering evidence; complete factory execution is still unsupported until initial
await, persistent frame storage, PC transitions and cleanup have a checked
interpretation. No source/kernel, MIR or progress theorem follows from this test.

The generic `frame_step` advances its PC only if the body returns normally with
that same PC and lifecycle still running. A body that suspends or reenters a
later continuation keeps the new saved PC. Three full-store equations quantify
over the body `Code`, all natural inputs and stores, with explicit before/after
conditions. The frame-rule test checks all 22 named roots with both kernels and
rejects the old unconditional PC overwrite. These generic equations do not yet
establish the complete source coroutine or an independent MIR correspondence.

The continuation-bound `frame_await_suspend_*_at` rules retain the exact source
PC across a published handle. A false result or exception can resume only that
same saved continuation. A normal void or true result does not inspect frame
storage after the callback, which may already have resumed or destroyed it. Four
universal equations check these routes; a disabled PC guard is rejected by the
actual checker. Complete source lowering must use the continuation-bound rules.

`await_source.lower_boundary_await` now binds the actual initial and final await
roles to common typed initialization and protocol calls. It maps all three
receiver uses to one materialized awaiter, retains the selected handle conversion
calls and current-frame primitive, and checks their exact source ranges and
native result types. Source tests reject a substituted materialization even when
its surrounding artifact hashes are recomputed. These partial source operations
still carry `unproved` and do not admit a complete coroutine entry.

The installed `coro-rethrow` operation uses a dynamic handled-exception context.
Each actual handler saves the previous context and restores it on exit. Payload
and type remain separate from function result cells, which ordinary calls can
overwrite. An active bare throw reuses that context without a new storage choice;
without one it terminates. Source components invoke the unchanged original
promise's `unhandled_exception` body, with ordinary promise construction and
destruction. They check intervening calls, restoration after a nested handler and
no-active-exception termination for all unsigned inputs and every environmental
class. Wrong-payload and false-success outcomes are refused by the real checker;
six valid native calls supplement the checks. Global and MIR results stay
unproved.

Complete frame exception routing must distinguish exceptions before the initial
await-resume call from later exceptions. The C++23 replacement-body rule sets its
initial-resume marker immediately before that call; see
[N4950, dcl.fct.def.coroutine](https://www.open-std.org/jtc1/sc22/wg21/docs/papers/2023/n4950.pdf).
That complete routing, persistent frame/PC interpretation and independent
source/state/MIR correspondence remain pending.

`frame_source.bind_frame_parameters` applies the coroutine parameter substitution
using the exact original-to-hidden-copy relation captured in the compiler's
copy initializer. Clang's user-body `DeclRefExpr` still names the original
`ParmVarDecl`; it does not directly name the hidden frame copy. Each source use
must match that exact original declaration in both native JSON and live CAPI.
Only then does the typed use refer to retained copy storage. A rehashed mapping
to a different original declaration is rejected.

`source_regions.lower_source_regions` preserves the original lexical scopes,
ordinary source statements, initial/user/final awaits, explicit and implicit
void `co_return` calls, and the hidden exception-handler call. All promise calls
retain their actual selected canonical callees and the same promise object.
Suspension inside a branch or other control construct still needs a continuation
graph rule. The source-region artifact remains unproved and does not admit the
complete coroutine entry.

The installed frame compiler can reserve a `FrameLayout` before its source
callbacks are compiled. Primitive calls made during this phase produce private
static links. Every reserved layout must receive complete continuation,
destruction and release `Code`; `FrameRuntime.resolve` replaces all links before
the shared allocation/checkpoint pass and encoding. It rejects unresolved links,
links from another compiler observation and recursive callback cycles that need
an induction rule. No fallback callback executes. Generic both-kernel equations
check that resolved links retain the callback, cleanup and release effects.
These equations do not establish source-frame or MIR correspondence.

`allocation_source.lower_frame_allocation` binds the allocation and release
roles selected in the actual coroutine expansion. The current subset requires
implicit global operator declarations, exact live mangling/type/source matches,
the actual target ABI operand types, and the compiler-bound size/free/frame
operands. Sized release must reuse the original size occurrence. The shared
replacement-allocation flag rejects source definitions; an actual fixture with
global replacement definitions checks that rejection. Custom allocation-failure
return paths remain unsupported. The mapper does not infer a byte size or execute
an allocator body.

`FrameLayout.allocate_default` and `release_default` supply the storage portion
of the eventual source frame compiler. Fourteen both-kernel equations check all
natural allocation-choice inputs: successful storage, heap allocation failure,
allocation omission and release. Missing release and an omitted choice are
refused by the actual checker. The compiler must still authorize allocation
omission from the source context and compose actual parameter, promise, result,
continuation and cleanup effects. These generic equations do not establish
source-frame correspondence or admit a coroutine entry.

The native evidence interface under development keeps semantic facts separate
from complete observations. `FrameEvidence` is an explicit output sink selected
by `frame_extension(evidence=...)`; its identity binds installed collector and
validator code, and excludes mutable output packets. Callers name each extraction
stage before using the descriptor. Each stage groups the exact observing
context, retains every complete native capture and endpoint transaction, and
associates semantic descriptors with observation-local witnesses. Native pointer
IDs are used inside one observation only.

Alignment, pointer-view and compiler-builtin semantic descriptors bind the public
capture input fingerprint, whole-context digest, exact tool receipts and installed
producer identity. Complete context bytes, native ASTs, constructor-query output,
canonical joins, parsed buffers and source-role artifacts remain in independently
sealed sidecars. The endpoint validator reparses the same raw query against the
retained buffers and canonical declarations. Unkeyed seals detect changes; they
do not authenticate a compiler or establish a source theorem. The shared verifier
must still compare the entire fresh semantic IR and contracts without exclusions.

The initial standalone alignment/builtin regression checks two actual fresh
extractions, both complete raw observations and substitution refusals. Shared
initial/final sidecar transport is being coordinated with the verification owner;
this interface has not yet established a high-level source-frame assessment,
frame execution theorem, independent MIR relation or progress result.

An explicit standalone capture uses the same sink for both stages:

```python
from cpp_contracts.asynchronous.evidence import FrameEvidence
from cpp_contracts.asynchronous.language import frame_extension

evidence = FrameEvidence()
extension = frame_extension(evidence=evidence)
evidence.begin_stage("initial")
ir = extract_ir(*source_inputs, extension=extension, **profile_options)
packet = evidence.snapshot()  # Save this complete packet before validation.
evidence.validate(packet, ir, stage="initial")
```

For a second direct extraction, call `begin_stage("final")` on the same sink and use
that same installed descriptor. The initial snapshot is immutable caller-owned
JSON data; later snapshots include the unchanged initial stage. Outputs and stage
names do not change the implementation identity. This standalone interface does
not replace the accepted shared verifier's explicit `source_evidence`
initial/final transport. Select the same installed extension and evidence sink
when using that transport; raw evidence remains separate from semantic IR.

The typed `coro-frame` candidate now retains common source declarations and
record calls, one full-expression boundary per await, and explicit promise,
caller-result, parameter-copy, phase and cleanup roles. Its test descriptor uses
a distinct development dialect and leaves canonical callee closure unsupported.
The default extension still refuses complete `CoroutineBodyStmt` entries. These
nodes remain outside default admission. The later development model result
does not supply an independent runtime emitter.

The current two-fresh regression has two logical tests in four bounded process
phases: simple alignment/builtin evidence, original frame initial capture, original
frame final capture, and complete receipt/equality/schema-refusal validation.
Both original source coroutines are present in each frame capture. Initial and
final captures each retain the full native/query evidence; the validation phase
requires all six frame substitutions to be rejected. Earlier 180-second aggregate
timeouts remain failures even though the second retained a narrower positive
full-IR equality observation before timing out. No timeout is a passed test.


The explicit `development.development_adapter(evidence=..., coroutines=(...))`
selects exact canonical coroutine IDs and a separate
`allocation-overapprox-development` dialect. It retains an unconditional
heap/omitted-storage alternative as a conservative development model. This is
not an exact allocation-omission rule, a checked C++ refinement, or a progress
result. The default source extension continues to reject complete coroutine
entries.

`factory.DevelopmentFactory` and `continuation.SourceContinuation` are the
installed compiler candidate for that dialect. They use common typed
parameter-copy, promise, caller-result and ordinary callee nodes, rather than
replacement runtime bodies. The candidate reserves a frame before compiling
`get_return_object`, saves a PC across initial/user awaits, retains the same
awaiter and late full-expression arguments, and composes actual reverse
completed-object cleanup. Initial-resume marking precedes the actual resume
call. Promise exception handling uses the dynamic handled-exception context.
Final-suspend and destruction callbacks must be closed before model encoding.
The actual selected promise record supplies alignment through Clang; no frame
byte count is guessed. Binding schema3 includes that source ABI fact.

At checkpoint `aea0969`, the first actual source probe stopped before reification: the ordinary source
closure lacks a record alias rule for the actual unary `*this` expression and
the selected implicit copy constructor's actual formal binding. Additional
ordinary standard-library callees also need explicit selected-definition
admission. These are shared lifetime boundaries, not permission to infer a
formal from signature text or substitute a class body. At that checkpoint, the
factory and continuation compiler had no executed complete source model or
checked source-frame theorem. The complete partial IR, source-closure
errors and raw evidence from that failed probe are retained.

Separate generic checks quantify all natural-valued object states. Six equations
check storage/completion guards, ended state/storage, cleanup once, and reverse
construction order against the unchanged shared `Code`/`run`. Both kernels
report no axioms. Removing the storage guard or reversing cleanup is refused by
the real checker. These checks exercise the generic cleanup builders; they do
not certify the new source compiler. A valid compiled destroy-before-start
observer returns zero as supplementary native evidence only.

Exact source admission still needs a checked allocation-omission witness or an
applicable checked refinement. The intended witness is specific to an actual
selected caller/factory ownership chain: the handle must remain within its
owning scope, every permitted exit must destroy its frame, and no call or stored
alias may let that frame escape. Actual selected call bodies and exceptional
cleanup paths must justify those properties. No such witness is installed; a
factory-wide annotation, assumed frame size or safety theorem alone cannot
supply it. Independent source/state/Rattle correspondence and progress remain
separate requirements.


The receiver/formal rules are now integrated through normal public dependency
history: lifetime `bd3a693` and verification `68b819f`. The next unchanged-source
probe explicitly selected the two additional canonical standard helpers from
its retained dependency records. The original observer, `get_return_object` and
implicit-copy source closures are extracted. The development compiler now builds
one complete source-bound frame model: seven PC events, 183 source/model object
origins and 13 natural-valued environmental slots. Its 187849-byte Code retains
actual call bodies, optional NRVO choices, both by-value destruction policies,
allocation failure and the explicit conservative omission alternative.

The first model attempt reached the owned compiler and exposed a list-valued
declaration sequence in the common statement IR. The continuation builder now
traverses that list in the existing lexical scope and source order. A fresh
capture/model/native-observer run then passed under the same bounds, with full
initial native evidence validated through the public verification evidence
transaction. The entire original translation-unit bytes match the prior probe;
its valid native observer returns zero. The source fixture Git revision remains
distinct from implementation identity.

That extraction result is model generation, not a universal kernel theorem. The fixture
has no adjacent contracts, so an initial attempt through contract-linting
`source_inputs` correctly failed before IR extraction; that failure remains
retained. The diagnostic instead uses the public evidence transaction around
direct IR extraction and does not claim contract assessment or final freshness.
No default coroutine admission, source-bound allocation refinement, independent
Rattle/MIR relation or progress theorem follows. Those gates and universal
checks over all 13 natural environmental slots remain pending.


A subsequent closed zero-environment diagnostic uses exactly that retained
187849-byte source Code. Six named goals check normal completion, result zero,
frame lifecycle six, released frame storage, ended promise and released initial
awaiter storage. AnTT admits all six; both kernels check each with no axioms.
The same Code's result-one claim is refused. This is one explicitly fixed
all-zero environmental vector, not a universal theorem over the 13 natural
slots. No final source freshness, allocation eligibility, independent MIR or
progress result is implied. Two earlier script failures remain retained: missing
explicit unfolding, then an incorrectly indented unfolding directive. Internal
tool suggestions and trial elaborations were not counted as retained proofs.

Subsequent diagnostics found a materialization-cleanup association error in the
candidate compiler. The exact-node/created-binding correction and old-mapping
negative are described in the [coroutine integration plan](coroutines.md).
Fresh initial extraction of the unchanged original source then produced the
corrected Code hash recorded in the [acceptance map](acceptance.md). Its seven
closed diagnostic goals and later universal 12 model statements are separate
retained checks; neither promotes the earlier Code or closed vector into a
universal C++ source theorem. The complete source-state relation, final
freshness, omission eligibility, MIR and progress remain open.
