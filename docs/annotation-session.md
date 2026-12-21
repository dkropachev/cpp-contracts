# Draft: one source-type recovery per annotation transaction

The preceding adapter and fixture revision passed all 16 bounded tests in the accepted
pinned image in 87.957 seconds with producer af068fb7f2dc0f4d6ce2e1ad71847426a03e7288.
That historical result does not validate later adapter, fixture or producer changes; the current
closure still needs its own bounded validation. Default inventory/scaffold/lint/
coverage APIs and their producer-bound implementation files are unchanged.

```python
from cpp_contracts.annotation_session import AnnotationSession

with AnnotationSession(inventory_directory, new_capture_directory) as session:
    baseline, created = session.bootstrap(synchronization)
    current = session.check(baseline)
```

The first actual source_types recovery remains complete. Subsequent calls reuse
sealed annotation-independent Python metadata and return independent deep copies.
Every annotation, attachment, binding, type/model/predicate/proof input and
coverage comparison remains freshly checked by the original functions. In
particular, lint's pure-method updates cannot contaminate the cached base types.

Reuse does not mean skipping current C++ observations. Before a cache hit and
after each operation, every originally parsed TU passes the SAME existing public
capture_query transaction: original CAPI buffers/PP/diagnostics, actual driver
availability discovery, byte-frozen closed replay, VFS/alias/dependency closure,
tools/caller identities, warning equality and pre/post guards. A fixed empty
native matcher makes this a context observation; it never supplies replacement
associated-role facts or infers an empty inventory. All substantive current
source context must equal the genuine first recovery. No associated-role query,
canonical/type/field discovery or annotation decision is repeated from a cache.

The current producer captures genuine associated-role context evidence for
EVERY parsed TU, including TUs with no function owners. The adapter requires
that evidence before source recovery and retains the actual fresh full-role
receipts from recovery. Missing or other-kind command evidence is refused;
there is no legacy or synthesized initial-guard fallback. The adapter's lexical
factory returns actual Clang/TU objects, with ordinary lifetime handling and no
synthetic cursor or definition. Failed, stale, mutated or incomplete contexts
poison the session; there is no automatic cache refresh or baseline reset.

The adapter lives outside inventory/contracts/coverage so their current exact
producer implementation remains unchanged. Its complete own module bytes and
the producer/reader/contracts/coverage module closure are explicitly bound in a
separate transaction receipt, together with artifact/profile/source-data seals
and current contract/proof bytes. Held regular FDs protect source/config/tool
inputs across the lexical transaction, including mutate/restore. A ContextVar
dispatcher delegates unconditionally to the original functions for other
threads/default calls and is exclusively installed/restored. Exceptions retain
incomplete evidence; they cannot publish a complete transaction marker.

The new capture directory contains lossless full raw query/receipt documents,
including initial full role recovery and every new guard. Keep it alongside the
ordinary baseline/report. validate_session_receipt checks these retained seals
and installed adapter identity; it is artifact validation, not permission to
claim source currentness at some later time. Baseline create-only publication,
normal source/Git/profile provenance and ordinary review policy still apply.
Each retained raw/receipt document is bounded at128MiB and the transaction index
at64MiB on validation; exceeding a bound is an explicit incomplete failure,
never receipt truncation or a passing policy result.

The adapter retains ordinary results exactly, while its own receipt records
additional implementation/currentness evidence separately. A transaction marked
complete does not imply its lint/coverage result passed, annotation readiness or
proof success. Returned policy states and every unexamined configuration remain
authoritative. The initial pending backlog is not silently made ready or proved.

This draft intentionally keeps full per-operation guards. It still incurs native
parsing/preprocessing work, full artifact reads and metadata-copy memory. Its
actual benefit must be measured on bounded fixtures before proposing a whole
profile consumer run. Existing per-command/output and outer resource limits
still apply; individual metadata or captures may exhaust the budget honestly.
