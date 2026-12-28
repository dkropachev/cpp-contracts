# Linux x86-64 machine-code generation verification (#203)

This document describes the reusable Linux x86-64 LLVM-IR-to-ELF-object-code
verification layer in
`contracts-exec` (`rust/crates/contracts-exec`, invoked via `contracts exec x86`).
It connects verified LLVM IR ([`#201`](./llvm-ir.md)) to authentic Linux x86-64
ELF64 relocatable object files (`.o`) produced by both `clang++ -std=c++23`
(C++/Seastar) and `rustc` (Rust) across `dev` (`-O0`) and `release` (`-O2`)
profiles, and replays concrete IR-bound and machine-code-bound preservation
obligations through both AnTT kernels (`antt-core --kernel both`) with zero
`--allow-axioms` and zero `--allow-holes`.

## Preservation boundary and stage separation

Target machine-code verification is one explicit edge in the executable
assurance chain defined in [`docs/executable/route.md`](./route.md):

```text
actual C++/Rust source
        │
        ▼ (source_correspondence: #15 / #197)
verified MIR / SourceFunctionSpec
        │
        ▼ (llvm_ir_correspondence: #201)
emitted LLVM IR (.ll, dev -O0 / release -O2)
        │
        ▼ (x86_64_refinement: #203 — raw ELF64 .o + x86-64 byte decoder + symbolic CFG)
emitted Linux x86-64 ELF64 relocatable object (.o, .text/.text.<fn>, .rela.*)
        │
        ▼ (dual_kernel_replay: antt check src + antt-core --kernel both)
cryptographically bound X86DualKernelReceipt
        │
        ▼ [OUTSIDE THIS EDGE: #209 / #18 ELF linking, relocation resolution, loader & runtime]
linked executable & external callee contracts
```

Every `X86RefinementResult` keeps all four verification stages and the composed
outcome strictly separated across the six public outcomes (`proved`,
`conditional`, `violated`, `unproved`, `unsupported`, `tool-error`):

| Field | Meaning |
| --- | --- |
| `source_correspondence` | Upstream source/AST/MIR status (never promoted by target checks). |
| `llvm_ir_correspondence` | Upstream `#201` LLVM IR correspondence status (never promoted by target checks). |
| `x86_64_refinement` | Checked refinement from LLVM IR to decoded ELF64 `.o` x86-64 machine bytes. |
| `dual_kernel_replay` | Dual-kernel AnTT replay status (`unproved` until `antt-core --kernel both` succeeds with `axioms: none` and `0 with holes`). |
| `overall_outcome` | Fail-closed composition: `tool-error` / `violated` / `unsupported` dominate; `unproved` if `x86_64_refinement != "proved"` or `dual_kernel_replay != "proved"`; `conditional` when upstream stages are not yet `"proved"` OR when live unresolved external call relocations remain for downstream linkage (`#209`/`#18`); `proved` only when every stage is `"proved"` and zero live external linkage obligations remain. |

### Progress vs. safety separation

Safety never silently discharges progress or termination:
`result.progress["discharged_by_safety"]` is always explicitly `False`.
Progress/termination is tracked independently via:

- `acyclic_cfg_proved`: every reachable execution path in the decoded x86-64
  CFG is proved finite and acyclic (any loop/back-edge fails closed as
  `unsupported` rather than claiming termination).
- `max_path_insns`: exact upper bound on decoded machine instructions per path.
- `requires_callee_termination`: explicitly `True` whenever an external call
  relocation is executed (requiring downstream callee termination under
  `#209`/`#18`).
- `premises`: explicit CPU forward-progress, System V AMD64 stack/return-address,
  and external callee termination assumptions.

Compilation success, `.o` SHA-256 hashes, differential runs, and `objdump`
disassembly text **never** establish preservation. `validate_x86_64_evidence(...)`
rejects `x86_64-compilation-extraction-only`, `compilation-only`, `hash-only`,
`differential-run-only`, and `disassembly-only` evidence, as well as any
tampered or cross-function/cross-profile replayed dual-kernel receipt.

## Reuse of `#16` (`codegen/`) and Rust-toolchain-specific gaps

The `codegen` layer in `contracts-exec` (`rust/crates/contracts-exec/antt/codegen/`)
(`#16`) provides ELF64 parsing (`reify_elf`), W^X/NX checks, and Rattle x86-64
static-PIE verification for closed-program binaries. `#203` explicitly bridges
to `#16` via `bridge_codegen_static_pie(...)` while addressing the structural
and Rust-toolchain-specific gaps between `#16`'s closed static PIE model and
real `clang++`/`rustc` object code:

| Area | `#16` (`codegen/elf.py`) | `#203` (`target_x86_64/`) |
| --- | --- | --- |
| ELF artifact type | Closed static PIE (`ET_DYN`), rejects any `SHT_REL`/`SHT_RELA` section | Relocatable ELF64 objects (`ET_REL`, `.o`) with full `SHT_RELA` parsing & linkage obligation export for `#209`/`#18` |
| Function section layout | Single executable `PT_LOAD` segment | Handles both Clang's shared `.text` + `.rela.text` and `rustc`'s per-function `.text.<symbol>` + `.rela.text.<symbol>` |
| Calling & PIC relocations | Direct zero-relocation 6-byte `MovAbs Rax; Ret` body | Supports Clang `callq rel32` (`R_X86_64_PLT32`/`R_X86_64_PC32`), `rustc` PIC `callq *(%rip)` (`R_X86_64_GOTPCREL`/`GOTPCRELX`/`REX_GOTPCRELX`), and `rustc -O2` GOT-register hoisting (`movq (%rip), %r13; callq *%r13`), while rejecting unresolvable indirect calls/jumps |
| Rust `-O0` debug checks & panics | Not present in closed Rattle scalar | Models `rustc -C overflow-checks=on` null-pointer (`panic_null_pointer_dereference`) and overflow (`panic_const_add_overflow`) guards, proves them unreachable under admitted preconditions, and still records their ELF relocations (`dead-panic-call`, `dead-panic-rodata`) |
| Rust overflow-flag lowering | Not modeled | Models x86 `OF`/`CF` flags (`addl; jo` from `llvm.sadd.with.overflow.i32` in `rustc -O2`) as well as wide `movslq` boundary checks |
| Stack probes & unwind policy | Static PIE only | Documents `"probe-stack"="inline-asm"` and `nonlazybind` emitted by `rustc`; pins `-C panic=abort` / `-fno-exceptions` so unwinding/landingpad relocations are explicitly scoped out of this edge |
| CPU feature & CET gating | Baseline x86 only | Parses LLVM `"target-cpu"`/`"target-features"` and ELF `.note.gnu.property` (`GNU_PROPERTY_X86_FEATURE_1_IBT`/`SHSTK`), gating `endbr64` (`ibt`), `cmovcc` (`cmov`), and rejecting unadvertised VEX/EVEX (`avx`/`bmi1`/`avx512f`) encodings |

## Architecture and modules

| Module | Responsibility |
| --- | --- |
| `elf_obj.py` | Raw-byte ELF64/x86-64 `ET_REL` parser (headers, sections, `.symtab`, `.text`/`.text.<fn>`, `SHT_RELA` with exact patch-width & function-boundary validation, `.rodata*`, mandatory non-executable `.note.GNU-stack`, W^X rejection, `.note.gnu.property` x86 feature flags) plus `bridge_codegen_static_pie` reusing `#16`. |
| `extract.py` | Compiles real C++23 (`clang++`) and Rust (`rustc`) sources inside pinned container `7702c5d1fda9` (or natively inside that container) to emit BOTH `.ll` and `.o` with matching target flags, cryptographic receipts, and function-scoped LLVM `"target-features"` extraction (never letting untrusted ELF `.note.gnu.property` self-authorize features). |
| `decoder.py` | Checked x86-64 raw-byte decoder (legacy prefixes, rejecting `0x66` on stack/branch opcodes, REX, ModR/M, SIB, disp8/disp32, RIP-relative, exact 8/16/32/64-bit register widths including REX `sil`/`dil` vs non-REX `ah`/`dh`, ISA feature gating, exact operand-field & PC-relative addend ELF relocation binding, rejecting relocated `jcc`, instruction-boundary jump validation). |
| `semantics.py` | Faithful System V AMD64 ABI & x86-64 architectural state executor: 16 GP registers (32-bit zero-extension, 8/16-bit upper-bit preservation, undefined upper bits on sub-64-bit ABI parameters), exact `rflags` (`ZF`, `CF`, `SF`, `OF`), stack spills, 128-byte red zone (bounds-checked on load/store and pruned on `rsp` raise / clobbered across `call`), strict non-positive `rsp_delta` & 16-byte stack alignment at `call`, callee-saved preservation (`rbx, rbp, r12-r15`), exact store widths & load signedness, store-to-load overlap invalidation, acyclic CFG exploration. |
| `refinement.py` | Path-complete symbolic IR-to-x86-64 refinement checker extracting `MExpr` ASTs from BOTH parsed LLVM IR (`#201`) and decoded x86-64 CFGs across all 5 M2 scenarios (zero finite point-testing, zero boolean oracle shortcuts), relocation classification & accounting, stage separation, progress record, and fail-closed `validate_x86_64_evidence(...)`. |
| `TargetX86_64.antt` | Formal AnTT theory encoding System V AMD64 ABI predicates (`abi_callee_saved_ok`, `abi_stack_balanced_ok`, `abi_call_stack_aligned_ok`), `feature_subset_ok`, `store_width_ok`, exact two's-complement arithmetic, and shared first-class `MExpr`/`eval_mexpr` ASTs directly comparing extracted LLVM IR vs decoded x86-64 semantics. |
| `proof.py` | Generates concrete per-function AnTT projects directly bound to extracted LLVM IR and x86-64 `MExpr` ASTs (zero boolean oracle flags or hardcoded semantic literals), replays through `antt check src` + `antt-core --kernel both --allow-native-ext nat` in a fresh private cache, and binds `X86DualKernelReceipt` cryptographically to `(symbol_name, object_sha256, symbol_bytes_sha256, llvm_ir_sha256, target_features, refinement_fingerprint)`. |

## Explicit trust boundary (#219) and stop conditions

### Trust boundary (explicit assumptions)

1. Fidelity of `elf_obj.py` and `decoder.py` to the ELF64 x86-64 specification
   and Intel SDM Vol. 2 instruction encodings.
2. Fidelity of `semantics.py` to System V AMD64 ABI register, `rflags`, stack,
   red-zone, and byte-addressed memory semantics.
3. Upstream source/MIR correspondence (`#15`/`#197`) and LLVM IR correspondence
   (`#201`), tracked independently and never promoted here.
4. AnTT elaborator, dual kernels (`antt-core --kernel both`), and native `nat`
   extension in pinned toolchain container `7702c5d1fda9`.
5. **Out of scope of this edge**: ELF linking, PLT/GOT/PC32 relocation
   resolution, dynamic loader placement, kernel/hardware execution, and
   external callee implementations (`#209`/`#18`).

### Stop conditions (fail-closed)

Verification stops and returns `violated` or `unsupported` (never `proved`) on:

- Missing or executable `.note.GNU-stack`, writable+executable code sections,
  malformed ELF64 headers, `SHT_REL` sections, boundary-straddling relocations,
  wrong relocation operand offsets/widths/addends, or relocated `jcc` instructions.
- Any unrecognized opcode, truncated encoding, forbidden prefix (`LOCK`,
  unexpected segment override), overlapping/mid-instruction jump target, or
  unattached/unexpected ELF relocation.
- Any instruction requiring a CPU feature (`ibt`/`endbr64`, `cmov`, VEX `avx`/
  `bmi1`, EVEX `avx512f`) not present in the artifact's declared `target_features`.
- Any cyclic CFG / loop, unresolvable indirect call or indirect jump, reachable
  `ud2` trap, reachable Rust panic helper, or unmodeled external callee (never
  silently turned into an axiom).
- Any ABI violation: wrong parameter register, clobbered callee-saved register
  (`rbx, rbp, r12-r15`), unaligned stack at `call` (`(8 + rsp_delta) % 16 != 0`),
  unbalanced stack at `ret`, or red-zone read after a `call`.
- Any semantic mismatch: mutated branch condition (`jae` vs `ja`/`jb`, `jne` vs
  `je`), mutated store width (`movq` vs `movl`, `movb` vs `movw`), or mutated
  signed/unsigned extension (`movzbl` vs `movsbl`, `movl`/`leal` vs `movslq`).
- Any AnTT elaboration or dual-kernel refusal, missing `"axioms: none"`,
  missing `"0 with holes"`, or tampered/cross-function/cross-profile receipt.

## Validation scenarios and verification commands

All five M2 validation scenarios are verified end-to-end across both C++23
(`clang++`) and Rust (`rustc`), across `dev` (`-O0`) and `release` (`-O2`),
plus Rust `checked_add` (`addl; jo` OF lowering) and comprehensive fail-closed
negative controls:

1. **`scalar_convert_add`**: wrapping `u32 + u32` widened to `u64` (composed
   with `#201` LLVM IR correspondence).
2. **`signed_add_checked`** (+ Rust **`signed_add_checked_of`**): signed `i32`
   overflow boundaries (`INT32_MIN`/`INT32_MAX`), error return `-1` with zero
   stores vs `0` with exact 4-byte store to `*out`.
3. **`slice_lookup`**: bounds-checked byte lookup (`movzbl`, `-1` OOB, Rust
   `-O0` dead null-pointer panic discharge).
4. **`buf_append`**: stateful `ByteBuf { ptr@0, len@8, cap@16 }` append (exact
   1-byte data store, exact 8-byte length store, Rust `-O0` dead panic discharge).
5. **`spill_and_call`**: callee-saved register spills (`rbx, rbp, r12-r15`),
   16-byte stack alignment at both external calls, and recorded `external_sink`
   ELF relocations (`R_X86_64_PLT32` / `R_X86_64_GOTPCREL`).

Run the test suite both on host (invoking pinned `podman` `7702c5d1fda9`) and
directly inside the pinned container:

```bash
# Run M2 x86-64 refinement via native Rust CLI
contracts exec x86 --lang cpp --profile release --function scalar_convert_add --json
contracts exec x86 --lang rust --profile release --function scalar_convert_add --json

# Run native Rust regression tests
cargo test --manifest-path rust/Cargo.toml --locked -p contracts-exec
```
