"""Prepare literal main/ABI goals without manufacturing compiler objects.

The public codegen reifier supplies candidates and mandatory checker goals.
This adapter binds them to the selected source and Program context. It runs no
checker and constructs neither an object-interface witness nor a link verdict.
"""

import inspect
import json
from pathlib import Path

from .capture import CompositionError
from .selected import SelectedAbi, _file, _snapshot


LINK_OBLIGATIONS = {
    "CanLink.can_lay_out": "actual ordered definitions: distinct symbols, well-formed contents/pointers, alignment, footprint and room",
    "CanLink.names_fit": "actual definition names and suffixes fit MAX_NAME_BYTES",
    "CanLink.has_start": "actual objects define Runtime Start, not merely an ELF symbol named _start",
    "CanLink.has_imports": "every complete imported Declaration equals a definition, including name and encoded interface",
    "CanLink.has_targets": "every relocation/pointer target is allowed by the actual owning object",
    "CanLink.reaches": "actual near relocations satisfy the image-size bound after as_linked",
    "IsLinkOf.has_limits/has_main": "actual Linked limits/main equal the selected compilation limits and entry identifier",
    "IsLinkOf.are_joined": "actual Pieces, origins, joined definitions and checked IsPiece relations",
    "IsLinkOf.use_none": "every actual origin has UsesNone, without discarded descriptions or assumed internal callees",
    "IsLinkOf.starts": "actual main/copies, StartsListed entry and added definitions",
    "IsLinkOf.with_runtime": "actual runtime/TLS/tables/byte routines, fills, holders and runtime configuration",
    "IsLinkOf.has_locals": "locals equal local_ids of the actual ordered object definitions",
    "IsLinkOf.is_static": "IsStaticPie for every literal byte of this ELF",
    "IsLinkOf.loads": "WhenLoaded literal bytes (HasProgram (as_linked actual objects)), including every layout/relocation/marker/entry condition",
    "IsLinked.for_any": "matching limits/main/origins plus Covers, HasAllCode and OwnsData imply IsBuiltFrom for these bytes",
}
_LITERAL_SCOPE = "source-derived typed literal main goals only; runtime/link/backend/source-MIR joins remain conditional"


def _binding(selected, model, expected_result):
    """Validate literal spans against real bytes; metadata is never a proof."""
    if type(expected_result) is not int or not 0 <= expected_result < 256:
        raise CompositionError("the requested selected main result must be unsigned8")
    signatures = {"leaf": {"parameters": [{"bits": 32}], "result": {"bits": 32}},
                  "bridge": {"parameters": [{"bits": 32}], "result": {"bits": 32}},
                  "main": {"parameters": [], "result": {"bits": 8}}}
    if selected["signatures"] != signatures or selected["abi"] != vars(SelectedAbi()):
        raise CompositionError("literal main needs the selected scalar direct-call ABI")
    identifier = selected["program"]["main"]
    if type(identifier) is not int or not 0 <= identifier < 2**64:
        raise CompositionError("actual Program main is not an unsigned64 function identifier")
    artifact = selected["artifacts"]["calls"]
    actual = _file(artifact["path"])
    if (actual != artifact or model["file"] != actual["resolved_path"]
            or model["sha256"] != actual["sha256"] or model["bytes"] != actual["size"]):
        raise CompositionError("reifier candidate differs from the actual selected ELF")
    if model["relocations"]:
        raise CompositionError("the literal scalar adapter does not support ELF relocation tables")
    symbols = model["symbols"]
    main = [item for item in symbols if item["name"] == "calls::main"]
    start = [item for item in symbols if item["name"] == "_start"]
    if len(main) != 1 or main[0]["size"] != 6 or len(start) != 1 or start[0]["address"] != model["entry"]:
        raise CompositionError("literal ELF needs one six-byte calls::main and its unique entry _start")
    data = Path(actual["resolved_path"]).read_bytes()
    for item in (main[0], start[0]):
        offset, size, address = item["offset"], item["size"], item["address"]
        if (any(type(value) is not int or value < 0 for value in (offset, size, address))
                or not size or offset + size > len(data)
                or list(data[offset:offset + size]) != item["bytes"]):
            raise CompositionError("candidate function bytes differ from the literal ELF")
        maps = [segment for segment in model["segments"] if segment["executable"]
                and segment["addr"] <= address and address + size <= segment["addr"] + segment["fileSize"]
                and segment["offset"] + address - segment["addr"] == offset]
        if len(maps) != 1:
            raise CompositionError("candidate function has no unique executable file mapping")
    return {"main": {"function_id": identifier, "symbol": "calls::main",
                     "signature": signatures["main"], "literal": main[0],
                     "requested_source_result": expected_result},
            "runtime_entry": {"literal": start[0], "scope": "ELF entry bytes only; no Runtime Start/Object/loader witness"},
            "source_callees": [{"role": role, "symbol": symbol, "signature": signatures[role],
                                "emitted_function_present": any(item["name"] == symbol for item in symbols)}
                               for role, symbol in (("bridge", "bridge::forward"), ("leaf", "leaf::verified"))],
            "objects": None, "declaration_interface": None,
            "missing_interface_binding": "actual decoded MIR PackedFunction without_body encoding; name/interface stay parameters in Object.antt",
            "scope": "typed source/Program and literal spans; no inferred compiler objects or optimized-call preservation"}


def _source_goal(expected_result):
    return ("from RattleGenerated.Prelude use ThisTarget\n"
            "mod Selected {𝓁} ⦃this_target : ThisTarget⦄ where\n"
            "from Prim.Native.Nat use ℕ\n"
            "from Rattle.leaf.specs use entry_status\n"
            "from std.Path use refl, ◌≡◌\n\n"
            f"pub source_entry_status : entry_status ≡ {expected_result}\n"
            "source_entry_status = refl\n")


def _candidate(selected, expected_result):
    # This is an installed public dependency, not a caller-supplied reifier.
    from cpp_contracts.executable.codegen import scalar_fragment_sources
    model, sources = scalar_fragment_sources(selected["artifacts"]["calls"]["path"],
                                             function_id=selected["program"]["main"],
                                             symbol="calls::main", result=expected_result)
    binding = _binding(selected, model, expected_result)
    sources["Selected.antt"] = _source_goal(expected_result)
    sources["Lib.antt"] += "pub mod Selected\n"
    module = Path(inspect.getfile(scalar_fragment_sources))
    implementation = {name: _file(module.parent / name)
                      for name in ("__init__.py", "elf.py", "certificate.py", "proofs/ScalarCpu.antt")}
    return model, sources, binding, implementation


def prepare_literal_composition(*, positive_run, kernel_audit, rattle_root, directory,
                                expected_result, abi=SelectedAbi(), external_models=None):
    """Emit unproved literal goals for this selected program, with no proof job.

    ``expected_result`` is a requested conclusion, independent of executable
    bytes. The generated source-entry and byte-encoding goals must both check.
    No saved outcome, supplied interface or invented object list is accepted.
    """
    arguments = dict(positive_run=positive_run, kernel_audit=kernel_audit, rattle_root=rattle_root,
                     abi=abi, external_models={} if external_models is None else external_models)
    before = _snapshot(**arguments)
    model, sources, binding, implementation = _candidate(before, expected_result)
    directory = Path(directory).absolute()
    protected = [Path(rattle_root).resolve(), Path(positive_run).resolve(),
                 Path(before["generated_inputs"]["src/main.rt"]["resolved_path"]).parent.parent,
                 Path(before["source_generated_inputs"]["src/main.rt"]["resolved_path"]).parent.parent]
    resolved_dir = directory.resolve()
    if any(resolved_dir.is_relative_to(path) or path.is_relative_to(resolved_dir) for path in protected):
        raise CompositionError("literal goals must be outside their producer/source workspaces")
    directory.mkdir(parents=True, exist_ok=False)
    for name, source in sources.items():
        (directory / name).write_text(source)
    report = {"kind": "selected-literal-composition-goals", "schema_version": 1,
              "outcome": "unproved", "checked_roots": [], "inputs": before,
              "binding": binding, "untrusted_elf_candidate": model,
              "codegen_implementation": implementation,
              "generated_sources": {name: _file(directory / name) for name in sources},
              "source_operand": {name: before["generated_inputs"]["leaf/specs/" + name]
                                 for name in ("Lib.antt", "Scalar.antt")},
              "obligation_gaps": dict(LINK_OBLIGATIONS),
              "scope": _LITERAL_SCOPE,
              "required_context": "complete real model producer closure plus unchanged Rattle.leaf.specs sources; own module namespace Rattle.artifact_elf.specs",
              "proof_jobs_run": False}
    if _snapshot(**arguments) != before or _candidate(before, expected_result) != (model, sources, binding, implementation):
        raise CompositionError("selected literal inputs or public generator changed during preparation")
    (directory / "report.json").write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    return report


def revalidate_literal_composition(report, *, positive_run, kernel_audit, rattle_root,
                                   expected_result, abi=SelectedAbi(), external_models=None):
    """Require current literal/source/model/generator bytes; never certify them."""
    if not isinstance(report, dict) or report.get("kind") != "selected-literal-composition-goals" or report.get("schema_version") != 1:
        raise CompositionError("unknown selected literal composition")
    try:
        if (report.get("outcome") != "unproved" or report.get("checked_roots") != []
                or report.get("proof_jobs_run") is not False or report.get("scope") != _LITERAL_SCOPE
                or report.get("obligation_gaps") != LINK_OBLIGATIONS):
            current = False
        else:
            selected = _snapshot(positive_run, kernel_audit, rattle_root, abi,
                                 {} if external_models is None else external_models)
            model, sources, binding, implementation = _candidate(selected, expected_result)
            current = (report["inputs"] == selected and report["binding"] == binding
                       and report["untrusted_elf_candidate"] == model
                       and report["codegen_implementation"] == implementation
                       and report["obligation_gaps"] == LINK_OBLIGATIONS
                       and report["source_operand"] == {
                           name: selected["generated_inputs"]["leaf/specs/" + name]
                           for name in ("Lib.antt", "Scalar.antt")}
                       and set(report["generated_sources"]) == set(sources)
                       and all(_file(item["path"]) == item and Path(item["path"]).read_text() == sources[name]
                               for name, item in report["generated_sources"].items()))
    except (CompositionError, OSError, ValueError, KeyError, ImportError, RuntimeError, TypeError):
        current = False
    return {"current": current, "outcome": "unproved", "checked_roots": [],
            "reason": "literal goal inputs current" if current else "source/ELF/MIR/runtime/ABI/model/generator inputs changed"}
