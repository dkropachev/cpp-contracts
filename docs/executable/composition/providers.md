# Conditional function providers

Use `cpp_contracts.executable.composition.providers.assess_providers` with
the provider kernel plan path and an independently reviewed `reviewed_sha256`.
Keep that pin with the review record. Reading the pin from a saved report
would let the report choose which execution the caller trusts.

The reader checks the frontend and independent kernel records, complete
ordered cache closure, original sixteen-crate context, source views and all
101 requested exports. It checks the exact printed types of three selected
families. Each requires the caller to establish membership of the original
function in the Program and the corresponding direct needs in the chosen
link tables. Each conclusion supplies `HoldsFunction` for its definition list.
Occurrences in the dependency listing cannot supply a statement's axiom
report. Both kernel phases must cover every input in order.

The retained historical capture printed 101 immediate axiom reports with no
axioms. In that earlier unisolated run, the whole checker exited 1 on the final
global check for `Prim.Axiom.ac` and `Prim.Axiom.lem` because
`checked_linux_logic` included unused classical lemmas from `seplogic`
(`Ra/IProd.antt`, `Ra/Constructions/Opt.antt`, `Ra/Share/Defs/PosShare.antt`).
The read-only consumer preserves that historical exit and diagnostic without
hiding it. For fresh dual-kernel runs,
`cpp_contracts.executable.constructive_logic.prepare_constructive_caches`
isolates the constructive `seplogic` subset (zero `--allow-axioms`, full global
axiom guard enabled) so both kernels exit 0 (`passed`). The selected statements
remain conditional on the original capture, publication, trusted kernels and
enabled native extensions. Host replay checks the captured image views and
locally readable inputs. It does not launch a new proof job.

After a JSON round trip, call `revalidate_providers(report, plan_path,
reviewed_sha256=pin)` with the same independent review record. A current
report still has outcome `unproved`. The concrete Program and Choices
application, arithmetic provider, source preservation, linking, loading and
runtime obligations require separate evidence. No executable is certified.

## Additional arithmetic object

Use `assess_helper` and `revalidate_helper` with the separately reviewed
helper plan digest. This capture has 85 exports in a closure of 23,218 files
across 62 input directories. Its selected statement requires the original
arithmetic function and the helper's table request. The conclusion refers
to the extended definition list. The three original object files are
unchanged. Extending their providers to this list requires separate evidence.

The helper transcript also ends with the global rejection of
`Prim.Axiom.ac` and `Prim.Axiom.lem`. A current report preserves this failure.
The new arithmetic object is a value in the model. There is no corresponding
compiler output or linked successor in this capture.

## Combining the Program and both provider captures

Pass three pairs of plan path and independently reviewed digest to
`cpp_contracts.executable.composition.application.application_inputs`.
The arguments are the original Program membership plan, the three-provider
plan and the arithmetic helper plan, in that order. Review the plan digests
and their module inventories independently of any saved result.

The reader checks the common Program, strict BOTH-kernel invocations without
relaxed axiom or force flags, requested exports, non-empty module audits,
directory contents (refusing missing directories or broken symlinks) and
whole-module identities. For each pair of consecutive directories in
each original search path, the first must precede the second in the combined
path. A cycle prevents composition. In the retained example, simply appending
previously unseen directories would change lookup precedence. The ordered
union contains 86 directories with 31,398 files and 22,122 reader views of
14,036 distinct modules.

The resulting list is suitable for preparing a new application check. It
does not transfer prior proof status to the combined inputs. Adding a reader
also changes the implementation fingerprint, so replay saved reports before
using them with the updated package.
