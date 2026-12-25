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


def _check_direct_path(root, relative):
    current = root
    for part in Path(relative).parts:
        current = current / part
        if current.is_symlink():
            raise VerificationError("literal MIR operand has indirect inputs")
    if not current.resolve().is_relative_to(root):
        raise VerificationError("literal MIR operand has indirect inputs")
    return current


def require_current_literal_operand_inputs(project):
    """Check retained generated inputs only, never certify a semantic relation."""
    raw = Path(project)
    if raw.is_symlink():
        raise VerificationError("literal MIR operand has indirect inputs")
    root = raw.resolve()
    metadata_path = _check_direct_path(root, "specification/inputs/literal-mir-operand.json")
    metadata = json.loads(metadata_path.read_text())
    if (metadata.get("namespace") != NAMESPACE or metadata.get("operand") != NAMESPACE + ".source"
            or metadata.get("source_operand") != "cpp_contracts_checked.source"
            or metadata.get("definition_transform") != "none; original bytes under original namespace"
            or type(metadata.get("cells")) is not int or not 4 <= metadata["cells"] < 2**64):
        raise VerificationError("literal MIR operand namespace, transform, layout or source identity changed")
    layout_path = root / "specification/inputs/executable-layout.json"
    if layout_path.exists() or layout_path.is_symlink():
        _check_direct_path(root, "specification/inputs/executable-layout.json")
        if json.loads(layout_path.read_text()).get("cells") != metadata["cells"]:
            raise VerificationError("literal MIR operand store layout differs from executable layout")
    for prefix, name in (("specs", "original_modules"),
                         ("specification/inputs/literal-mir/Rattle", "package_inputs")):
        directory = _check_direct_path(root, prefix)
        files = [path for path in directory.rglob("*") if path.is_file() or path.is_symlink()]
        if not directory.is_dir() or any(path.is_symlink() or not path.resolve().is_relative_to(root) for path in files):
            raise VerificationError("literal MIR operand has indirect inputs")
        if {str(path.relative_to(root)): file_hash(path) for path in files} != metadata[name]:
            raise VerificationError("literal MIR operand inputs changed")
    original, imported, package_inputs = metadata["original_modules"], metadata["imported_modules"], metadata["package_inputs"]
    if not {"specs/Lib.antt", "specs/Lifetime.antt"} <= set(original):
        raise VerificationError("literal MIR operand is missing required specification modules")
    expected_imported = {
        "specification/inputs/literal-mir/Rattle/src/checked/specs/" + key.removeprefix("specs/"): value
        for key, value in original.items()
    }
    if imported != expected_imported or any(package_inputs.get(k) != v for k, v in expected_imported.items()):
        raise VerificationError("literal MIR imported modules differ from original specification bytes")
    wrappers = {
        "specification/inputs/literal-mir/Rattle/src/Lib.antt": "pub mod checked\n",
        "specification/inputs/literal-mir/Rattle/src/checked/Lib.antt": "pub mod specs\n",
    }
    expected_package_keys = {*expected_imported, *wrappers, "specification/inputs/literal-mir/Rattle/antt-project.json"}
    if set(package_inputs) != expected_package_keys:
        raise VerificationError("literal MIR operand package contains unexpected or missing files")
    for relative, expected_text in wrappers.items():
        if (root / relative).read_text() != expected_text:
            raise VerificationError("literal MIR operand wrapper module changed")
    package_config = json.loads((root / "specification/inputs/literal-mir/Rattle/antt-project.json").read_text())
    if package_config.get("name") != "Rattle" or package_config.get("native-extensions") != ["nat"]:
        raise VerificationError("literal MIR operand package configuration changed")
    config_path = _check_direct_path(root, "antt/antt-project.json")
    mount = json.loads(config_path.read_text())["mounts"].get("Rattle")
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
