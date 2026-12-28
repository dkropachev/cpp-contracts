# Checking a public Rust entry in a loaded program

The executable matrix (`contracts-exec` / `contracts-scylla`, invoked via
`contracts exec matrix --repo rust-driver` and `contracts scylla loaded`)
uses the same raw stable requests as [the coverage build](rust-coverage.md).
Keep the default switch, requested flags, Cargo unit graph and actual compiler
configuration for every dev and release build. Only a fresh linked capture
can supply evidence. Identical resolver classes, text symbols, code bytes or
successful executions do not transfer proofs.

1. Supply a locked workspace, its feature space and a request to
   `executable_matrix.capture`. Set `prime=False` and then `prime=True`.
   Both passes enable rustc incremental compilation. Only the second primes
   its private target before capturing the new compiler observations. The
   link callback receives each live profile and the exact private target.
2. Use `linked_tag.provider` to select a fieldless enum predicate on a
   shared reference. Require one public definition, one monomorphization,
   no other reachable edge or boundary, and no relocation. The Cargo
   invocation must select the archive, object and sole text section.
   Link the ordinary program with [the dynamic link checker](rust-linkage.md).
   Its harness must report the function pointer's offset in the file-backed
   executable mapping and bytes read at that address.
3. Call `loaded_tag.verify_entry` with the compiler-selected source, exact
   profile, request, specification identity and link receipt. The checker
   restricts the source to a two-variant `matches!` expression, lowers the
   actual MIR independently and translates the selected x86-64 bytes into
   a third expression. It compares the object to the linked image, the RX
   load segment, the observed function pointer and the bytes in memory.
   It rechecks the linked inputs after both kernels check the certificate.
4. For **each** distinct discriminant reported by rustc, AnTT requires
   normal MIR completion, the inline contract and identical source, MIR
   and machine results. Dev reads a u16 through RDI, adds an immediate and
   tests the low word for unsigned borrow. Its private stack byte reaches AL.
   Release masks the word and returns the equality flag in AL. The decoder
   checks both branch destinations, all operands and the final return.
   Unexpected code, effects or other enum representations block the claim.
5. `index` ties this conditional result to the exact symbol and proof.
   Every other root and emitted item stays open. Use the compiler inventory
   edges for dependencies, including indirect calls, drop glue and generated
   copies. An absent text symbol may indicate inlining or elimination and
   supplies no exclusion proof. The matrix also retains each open runtime
   obligation and counts every omitted raw request.

This is a direct semantic comparison across the compiler and linker. It
does not prove individual compiler passes or model dynamic startup. It
assumes correct typed extraction, translation, tools, standard macro
expansion, fieldless u16 representation, immutable executable mapping,
valid initialized shared input, private red zone, stack and return address,
and the observed Rust register convention. It proves the function at entry.
It does not prove that callers establish these conditions or that every
call reaches this copy. Dynamic provider resolution, FFI, the allocator,
runtime, kernel and all other program behavior remain open. A versioned
shared object must match the corresponding link input. Indirect compression
libraries loaded by OpenSSL are recorded separately as runtime dependencies.

Run `cargo test --manifest-path rust/Cargo.toml --locked -p contracts-exec -p contracts-scylla` in the
pinned proof environment. The tests alter the selected definition, copy,
branch, source variant and both profile immediates. The last two mutations
must fail the generated variant proofs.
