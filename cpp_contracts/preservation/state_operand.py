"""Literal generated MIR specification imports; emitted goals are not verdicts.

The original specification definitions are copied without namespace rewriting.
Only package wrappers are generated. Actual AnTT/kernel checks must establish
the source equalities; the retained byte identities establish provenance only.
"""
import json
from pathlib import Path

from cpp_contracts.verification.check import file_hash, VerificationError
from .generate import Unsupported
from .state import source_ranges


NAMESPACE = "Rattle.checked.specs"
ALIAS = "actual_mir_source"


def install(project, antt_root, *, cells):
    """Import this generated project's actual specs tree under its own name."""
    root = Path(project)
    if type(cells) is not int or not 4 <= cells < 2**64:
        raise Unsupported("literal MIR operand needs the actual finite store layout")
    specs = root / "specs"
    if specs.is_symlink() or not specs.is_dir():
        raise Unsupported("literal MIR specification directory is missing or indirect")
    sources = sorted(path for path in specs.rglob("*") if path.is_file() or path.is_symlink())
    if (not {specs / "Lib.antt", specs / "Lifetime.antt"} <= set(sources)
            or any(path.is_symlink() or path.suffix != ".antt"
                   or not path.resolve().is_relative_to(specs.resolve()) for path in sources)):
        raise Unsupported("literal MIR specification must contain regular AnTT modules")
    original = {str(path.relative_to(root)): file_hash(path) for path in sources}
    config_path = root / "antt/antt-project.json"
    config = json.loads(config_path.read_text())
    if "Rattle" in config["mounts"]:
        raise Unsupported("literal MIR namespace collides with an existing proof mount")
    package = root / "specification/inputs/literal-mir/Rattle"
    package.mkdir(parents=True, exist_ok=False)
    module = package / "src/checked/specs"
    module.mkdir(parents=True)
    (package / "src/Lib.antt").write_text("pub mod checked\n")
    (package / "src/checked/Lib.antt").write_text("pub mod specs\n")
    copied = {}
    for path in sources:
        destination = module / path.relative_to(specs)
        destination.parent.mkdir(parents=True, exist_ok=True)
        destination.write_bytes(path.read_bytes())
        if file_hash(destination) != original[str(path.relative_to(root))]:
            raise Unsupported("literal MIR specification changed during import")
        copied[str(destination.relative_to(root))] = file_hash(destination)
    if original != {str(path.relative_to(root)): file_hash(path) for path in sources}:
        raise Unsupported("literal MIR specification changed during capture")
    (package / "antt-project.json").write_text(json.dumps({"name": "Rattle", "mounts": {
        "std": str(Path(antt_root) / "lib"), "native": str(Path(antt_root) / "lib/native")},
        "native-extensions": ["nat"]}, indent=2))
    config["mounts"]["Rattle"] = "../specification/inputs/literal-mir/Rattle"
    config_path.write_text(json.dumps(config, indent=2))
    metadata = root / "specification/inputs/literal-mir-operand.json"
    metadata.write_text(json.dumps({"namespace": NAMESPACE, "operand": NAMESPACE + ".source",
        "source_operand": "cpp_contracts_checked.source", "cells": cells,
        "original_modules": original, "imported_modules": copied,
        "package_inputs": {str(path.relative_to(root)): file_hash(path)
                           for path in sorted(package.rglob("*")) if path.is_file()},
        "definition_transform": "none; original bytes under original namespace",
        "scope": "generated obligations only; no proof verdict"}, indent=2))
    return tuple(str(path.relative_to(root)) for path in sorted(package.rglob("*")) if path.is_file()) + (
        str(metadata.relative_to(root)),)


def require_current_literal_operand_inputs(project):
    """Check retained generated inputs only, never certify a semantic relation."""
    root = Path(project).resolve()
    metadata = json.loads((root / "specification/inputs/literal-mir-operand.json").read_text())
    if (metadata["namespace"] != NAMESPACE or metadata["operand"] != NAMESPACE + ".source"
            or metadata["source_operand"] != "cpp_contracts_checked.source"):
        raise VerificationError("literal MIR operand namespace or source identity changed")
    for prefix, name in (("specs", "original_modules"),
                         ("specification/inputs/literal-mir/Rattle", "package_inputs")):
        directory = root / prefix
        files = [path for path in directory.rglob("*") if path.is_file() or path.is_symlink()]
        if directory.is_symlink() or any(path.is_symlink() or not path.resolve().is_relative_to(root) for path in files):
            raise VerificationError("literal MIR operand has indirect inputs")
        if {str(path.relative_to(root)): file_hash(path) for path in files} != metadata[name]:
            raise VerificationError("literal MIR operand inputs changed")
    mount = json.loads((root / "antt/antt-project.json").read_text())["mounts"].get("Rattle")
    if mount != "../specification/inputs/literal-mir/Rattle":
        raise VerificationError("literal MIR operand proof mount changed")
    return True


def source_equalities(inputs, cells):
    """All Nat selectors, including an independently named arbitrary tail."""
    if type(cells) is not int or not 4 <= cells < 2**64:
        raise Unsupported("literal MIR operand needs the actual finite store layout")
    params = ["p" + str(i) for i in range(len(inputs))]
    bounds = source_ranges(inputs)
    hypotheses = ["h" + str(i) for i, item in enumerate(inputs) if item["kind"] == "source-parameter"]
    binders = " ".join("(" + p + " : ℕ) →" for p in params)
    prefix = " ".join(params)
    source = "source" + (" " + prefix if prefix else "")
    literal = ALIAS + (" " + prefix if prefix else "")
    all_name, tail_name = "ir_to_mir_operand", "ir_to_mir_operand_tail"
    statement = all_name + " : " + binders + " (cell_index : ℕ) → "
    statement += " → ".join([*bounds, source + " cell_index ≡ " + literal + " cell_index"]) + "\n"
    statement += all_name + " " + " ".join([*params, "cell_index", *hypotheses]) + " = refl\n\n"
    index = "(" + str(cells) + " + rest)"
    statement += tail_name + " : " + binders + " (rest : ℕ) → "
    statement += " → ".join([*bounds, source + " " + index + " ≡ " + literal + " " + index]) + "\n"
    statement += tail_name + " " + " ".join([*params, "rest", *hypotheses]) + " = "
    statement += all_name + " " + " ".join([*params, index, *hypotheses]) + "\n"
    return statement, ("obligations." + all_name, "obligations." + tail_name)
