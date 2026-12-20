# Native frame implementation status

The installed selected-constructor adapter uses the shared inventory
`capture_query` transaction. Its static AsIs matcher asks Clang for the actual
selected constructor declaration. The transaction binds the installed consumer
module, original parse arguments, tool bytes, frozen parsed buffers,
preprocessing, diagnostics, native transport and raw output. It retains the
normal producer history; the producer issue7 whole-source gate is still pending.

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

Run `tests/test_async_endpoints.py` in the accepted image for three actual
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
