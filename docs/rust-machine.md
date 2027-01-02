# Checking Rust output in Linux x86-64 object files

## Check a Cargo library

Run this command in the pinned toolchain image with the matching rustc
wrapper in `CPP_CONTRACTS_DRIVER_BIN`.

```sh
contracts --root "$repo" --output "$out" exec rust \
  --manifest-path "$repo/Cargo.toml" --package "$package" \
  --profiles rust-dev,rust-release --json
```

Each certified profile pairs every entry of the [LLVM inventory](rust-llvm.md)
with a row in `llvm_to_machine`. The unit, rustc definition hash and symbol
must match in order. Inspect `status` and `outcome` together.

* `pointwise` reuses the closed single-expression proof in
  `source_to_optimized`.
* `paths` records the archive member and object hash, ELF section and
  function offsets, raw bytes, decoded half-open instruction ranges, branch
  targets, observed actions and any open dispatch slot. The `extra` field
  carries the compiler origin, inlined definitions and LLVM partition for
  instances outside the current MIR proof language.
* `unsupported` preserves the instance and the reason it remains unproved.
  A missing standalone copy of an always-inline callee stays open. Only the
  enclosing definition can get credit for executing its inlined operations.

The verifier rebuilds each checked observation from the receipt and checks
the generated theorems in both AnTT kernels with zero holes and axioms.
Scorecard replay rebuilds the Cargo library and compares the entire
receipt, including the inventory, source and artifact digests. The
`--eval-only` mode gives no machine credit. Count targets with
`status = proved` only for this LLVM-to-object step. Source coverage,
linkage, behavioral approval and progress have separate obligations.
The existing `min_object_proofs` gate still requires the stronger
pointwise chain from source.

### What each path covers

The path interpreter starts with the arguments of one exact LLVM function
and the corresponding System V registers. Both sides compute ordered
stores, final fields and returns independently. The machine side decodes
the entire text section, follows both branches at every conditional jump
and requires a known successor for every nonterminal instruction. It only
uses caller-saved registers, the argument memory and aligned private
eight-byte red-zone slots. A red-zone load requires a previous write on
that path. Stack adjustment, an unknown flag, a clobbered callee-saved
register, relocation, unsupported opcode or unexplored instruction blocks
this result. Limits are 2,048 bytes, 128 instructions and 512 visits.

The checker accepts the following cases when the emitted shapes match.

* Closed [word operations](rust-llvm.md), including unsigned branches,
  joins and updates through a unique borrow of a pair of words.
* A read-only slice of 64-bit words with a running accumulator, one
  backedge and possible early return. At the loop header LLVM carries a
  pointer and a word through phi nodes. The machine carries the base in
  RDI, byte length in RSI, byte index in RCX and accumulator in RAX.
  Entry must exit on an empty slice or establish index zero. A step starts
  with an arbitrary current word, index and accumulator. It compares the
  read, transformed value and every exit. The only continuation advances
  one word under the guard that the next pointer differs from the end.
  The kernels compare both transitions and prove that the next cursor
  stays in bounds, the remaining element count decreases and the byte
  extent fits the signed pointer range. The compiler's slice bound is
  fewer than 2^60 elements.
* A tail call through a trait-object vtable with one method. Both sides
  must transfer the same receiver and word to the same byte slot. This
  result is conditional on valid vtable contents and the selected callee.
  A concrete target set, callee behavior and link binding remain open.
* A compiler-resolved `Future::poll` method with a single 64-bit state
  word, unused context and Boolean return tag. The relation checks one
  invocation for all entering states, including every repeated poll. It
  gives no guarantee of a wake or eventual completion.

The trusted boundary includes rustc attribution and ABI lowering, the
shared LLVM and ELF parsers, the instruction decoder, the path interpreters
and their translation into AnTT. Inputs must meet Rust validity, ownership
and allocation requirements. Execution assumes ordinary CPU and stack
service, no interposition, interference or faults, and a valid return
address. Branching cleanup paths, general coroutine layouts, multiple
loops, vectorized code and arbitrary indirect calls remain open.

### Reproduce the mutation checks

```sh
cargo test --locked --manifest-path rust/Cargo.toml -p contracts-cli \
  --lib changes_to_optimized_mir_machine -- --ignored --nocapture
```

The test builds a Cargo library twice, executes application assertions
under both profiles and checks matching independent proof receipts.
It changes a jump condition, store displacement, loop stride, inlined
shift, tail transfer, vtable slot and resume edge in separate copies of
the emitted bytes. Each mutation refreshes the byte digest. A changed
transfer that can still be decoded and executed must also fail the
regenerated kernel equality. Other controls remove an inventory row
and promote a conditional transfer.

## Additional lower-level proof adapters

The standalone and inline APIs below have separate inputs and trust
assumptions. Their selected intervals contribute no automatic credit to
the Cargo inventory.

### Artifact and target

The extractor uses the ordinary rustc library output beside the optimized
LLVM files. It requests no changes to codegen units, optimization, LTO or
inlining. For each selected LLVM definition it requires the matching
fresh GNU archive, exactly one object for the codegen unit and the matching
ELF64 function occupying its complete text section. The proof binds the
archive path relative to the output directory, member offset, length and
object digest, exact symbol bytes, section offsets, relocations, LLVM,
target, implementation and pinned tools.

Dev rustc can randomize the temporary suffix of a member name. The two
build receipts in `report.json` retain both literal archive digests and
member names. The stable identity uses the codegen unit and the complete
object bytes. The proof stops if the second extraction changes those
bytes or any other proof input. Other objects in the archive are outside
the claim.

The shared [target checker](executable/target-x86-64.md) supplies ELF
reification, instruction decoding, feature checks, architectural state,
stack, calls and CFG exploration. The older [#16 backend](codegen/)
handles a Rattle static PIE and a small scalar encoding. Its linked image
and entry assumptions do not apply to relocatable rustc library members,
Rust ABI lowering or inlined transfers.

The target is `x86_64-unknown-linux-gnu`, baseline `x86-64`, with no
explicit CPU extensions. Each instruction must be available in that
feature set. TLSGD patch locations can occur elsewhere in the same
object. A selected straight-line interval cannot overlap any relocation.
Standalone locations must match the decoded operand and PC-relative
addend. The symbol record retains every required patch. The ABI summary
also lists undefined targets, including dead panic helpers. A live
call requires a selected total scalar leaf with checked body, argument
and result. The downstream linker must bind each reference to that
definition without interposition or an instruction rewrite.

### What the kernels check

The adapter translates the returning paths from the shared executor into
the same finite `Program` calculus as LLVM. The guard of each path
contains the decoded conditional transfers. In this mode both branch
edges are explored. A panic contributes no returning path. The default
arm is `invalid`, so a missing return for any admitted input fails the
theorem. AnTT compares the exit tag, result, exclusive cell and ordered
events, including calls, byte writes and length updates. Each read of a
slice byte must use its frozen index and satisfy the allocation bound.
A write of the wrong width or to an unsupported field stops translation.

The checked examples include signed 32-to-64 extension at both signed
boundaries, unsigned widening, the full token domain, a timeout floor
implemented by a comparison and add-with-carry, a dev call and its
optimized equivalent, slice lookup, a preconditioned read, a mutable
byte and append to an existing allocation. Empty and full inputs include
the error path with no writes. The dev functions exercise real stack
spills, the red zone and stack alignment at calls. The tests also change
the machine branch, register, stack adjustment, relocation, carry,
constant, store width and field displacement. Byte controls recompute
the symbol digest before reification.

The progress argument requires finite acyclic decoded paths, a valid
return address and CPU forward progress. The register executor checks
callee-saved registers, balanced stack and 16-byte call alignment. It
also clobbers the red zone and caller-saved state across a call. Unknown
calls, recursive calls, unwinding machine paths, loops, allocation
routines, vectors, atomics and general Rust ABIs are outside this mode.

### Inline sites and trusted premises

The caller supplies one reviewed site per LLVM region. A record gives
a symbol selector, exact SSA input, ordered half-open byte ranges relative
to the function, low register, optional high register, output register,
clobbered integer registers and private eight-byte spill offsets from
the current stack pointer. Each hoisted constant lists the candidate
instruction ranges that set its register before the input is available.
Every producer must compute the same register and value. A separate
`copy` range may move that value to another 64-bit register before the
dynamic input arrives. The checker follows the source into that copy and
keeps only its destination live at the arithmetic interval. Both registers
count as clobbers. Interleaved caller stack stores have separate exact
offsets and values. A single 64-bit value or a bounded 128-bit
value split into low and high words is admitted. The latter represents
the LLVM value after scaling, before narrowing. For example, a zero test
can OR both halves before a conditional move. Negating the high word sets
the borrow used by a self-subtract to form a saturation mask.

The checker decodes every byte within these ranges and executes the
supported register, flag and private spill operations. The proof assumes
correct attribution and instruction boundaries, live input values at
the indicated registers, dead scratch locations, private aligned slots
and preservation of the required live values across gaps. The report
records each range and its instruction count. A repeated range can model
a machine tail shared by distinct LLVM paths. This proves a conditional
transfer to the result register. It excludes the surrounding code,
arrival at the interval, the producer of the input, gaps, consumers and
other instances.

The trusted front end includes Cargo and rustc attribution, archive and
ELF parsing, byte decoding, the System V mapping for these pinned Rust
signatures, symbolic execution and translation to AnTT. The kernels
check the resulting universal arithmetic, return coverage and observation
relations. They do not independently decode x86 bytes. The proof assumes
a correctly operating CPU, valid disjoint allocations, sufficient stack,
no intervening observers or faults and the [LLVM premises](rust-llvm.md).
It makes no claim for final linked bytes, the loader or the running
driver.

[Reservation and coroutine events](rust-events.md) use the same archive
and x86 decoder support to check selected synchronization and cleanup paths.

For a closed unary leaf, [static linkage](rust-linkage.md) extends this
certificate to a fixed request and three peer outcomes. The dynamic
application inventory keeps separate open obligations.
