# Rust synchronization and suspension in ELF objects

A Rust reservation can survive a poll, a transfer to another worker and
cancellation. Checking a scalar return leaves open which mutex protected
a write, which saved field resumed and which destructor ran. The event
checker proves those properties for selected x86-64 Linux dev paths. It
takes an ordinary Rust library build with unwinding. Each supported
consumer supplies its own type layouts, call contracts and entry cases.

## Correspondence

1. Extract the complete Rust bundle with `codegen=True`,
   `include_uncontracted=True`, `event_instances=True` and an explicit
   `target_dir`. The [rustc callback](../rust/driver/src/events.rs) records
   monomorphized symbols, codegen units and coroutine frame byte offsets
   after the MIR snapshots. It leaves rustc's optimization and inlining
   settings unchanged.
2. [Select the exact instances](../cpp_contracts/rust_frontend/event_object.py)
   in the fresh rlib from the same invocation. Match one complete text
   section per symbol. Resolve dispatch tables from PC-relative ELF
   relocations and cleanup edges from the associated call-site table.
   Only action-zero cleanup entries are taken. The personality routine
   and association between this table and the unwinder are premises.
3. [Join MIR and storage](../cpp_contracts/rust_frontend/event_paths.py).
   Check promoted, lowered and cancellation MIR with the
   [frame checker](rust-future-frames.md). Match the direct byte tag, the
   selected pinned field, other saved drop flags and the destructor shim.
   Follow the actual receiver and context, moves into private storage and
   typed calls along the selected object paths.
4. [Interpret instructions](../cpp_contracts/rust_frontend/event_machine.py).
   The checker follows branches using a byte store with symbolic pointer
   identities. It forgets caller-saved registers and the stack red zone
   across calls. Unknown branch inputs, foreign jump entries, unexpected
   relocation forms and unaccounted cycles fail the check. The consumer
   supplies and validates the ABI at each call boundary.
5. Run [`verify_events`](../cpp_contracts/verification/events.py) with an
   adapter that freshly selects source and object code. Both AnTT kernels
   check the event laws and the temporal transfer. The checker repeats
   extraction after replay and compares the complete binding before
   issuing a conditional verdict. The input record, generated theorems
   and receipts are kept alongside a separate `progress/` project.

## Memory and progress

The [memory interpreter](../cpp_contracts/rust_frontend/event_memory.py)
checks the ordering argument, target dispatch, locked compare-exchange,
mask, address, previous value and retry edge. At the loop header it keeps
only the address, mask and comparison spills. The failure arm must restore
this invariant with the value returned by the failed CAS. A successful
attempt linearizes the selected RMW. The [bit rules](rust-concurrency.md)
admit arbitrary intervening RMWs on other bits. For progress each failed
strong CAS spends a distinct intervening change. The induction in
[Events.antt](../cpp_contracts/verification/Events.antt) excludes infinite
retries if there are only finitely many such changes during this operation.
Unbounded interference could starve one worker.

The selected SC fence arm executes a locked stack OR. Mutex acquisition
checks the u32 compare-exchange arguments and the branch to contended
acquisition. Unlock checks the exchange to zero and conditional futex
wake. The imported compare-exchange, futex functions, poisoning support
and OnceLock operations retain their library contracts. The memory
theorem uses coherence, handoff on the same mutex and a common SC order.
A scanner that missed the segment cannot also leave an installed waiter
unaware of closure.

The temporal projection uses the [owned wait protocol](rust-waker.md).
It contracts finite synchronous work, associates each driver step with
its checked event path, and models an internal prefix followed by one
visible exit. Registration, publication, wake, delivery, Pending, repoll
and cancellation remain distinct. A worker receives CPU time, lock
attempts terminate, callbacks return without reentry, and destruction
is serialized with polling. Recurrence of visible steps is proved
without scheduler justice on internal steps. Delivery and scheduling
justice on visible machine exits imply the two source justice conditions.
After resolution a live waiter returns Ready or is cancelled. Silence
before resolution can last forever.

## Proof boundary and tests

The trusted code includes rustc extraction, ELF and ABI interpretation,
the instruction interpreter, the source adapter and the mapping from
machine paths to events. The kernels check the reified path laws,
publication and progress argument. Invalid Rust values, unknown memory
aliases, double panics, foreign exceptions, arbitrary callers, link-time
changes and release-mode copies lie outside this proof.

Run `python3 -m unittest -v tests.test_rust_events` in the proof image.
The fixture exercises actual emitted atomics, frame layout and drop glue.
Independent event cases exercise the positive and negative kernel inputs.
The driver suite performs the complete integration on production objects.
