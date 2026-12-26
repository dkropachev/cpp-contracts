"""Inspect independently emitted baseline objects. No optimized origin or link verdict."""

from collections import Counter
from dataclasses import asdict
import hashlib
from pathlib import Path

from .capture import _implementation
from .layout import Layout, require_declarations
from .placement import ITEMS, compare_placement
from .rto import Refusal, _read_object


# In the selected workspace the compiler records the interface versions
# first, then the corresponding codegen versions, in dependency order.
DEPENDENCIES = {
    "core": (), "os": ("core",), "access": ("core", "os"), "global": ("core",),
    "alloc": ("core", "global"), "heap": ("core", "access", "os"),
    "std": ("core", "access", "alloc", "global", "heap", "os"),
    "leaf": ("core", "std"), "bridge": ("core", "leaf", "std"),
    "calls": ("core", "bridge", "leaf", "std"),
}


def _interface(declaration):
    return bytes(declaration["name"]), bytes(declaration["interface"])


def inspect_baseline(directory, *, linked=None):
    """Resolve imports in the ten objects and optionally compare baseline ELF bytes."""
    directory = Path(directory).resolve(strict=True)
    report, selected = _inspect_objects(directory, select_items=linked is not None)
    for record in report["objects"]:
        check_path = directory / (record["crate"] + ".rto")
        if check_path.is_symlink() or not check_path.is_file():
            raise Refusal("baseline object replaced by symlink or removed during inspection")
        with check_path.open("rb") as stream:
            if hashlib.file_digest(stream, "sha256").hexdigest() != record["sha256"]:
                raise Refusal("baseline object changed during inspection")
    extra = {} if linked is None else {"placement": compare_placement(selected, linked)}
    return {**extra, **report, "implementation": _implementation()}


def _inspect_objects(directory, *, select_items):
    """Decode and check the object set independently of the linked ELF bytes."""
    definitions, imports, versions, objects = {}, [], {}, []
    targets = Counter()
    layout = Layout()
    selected = []
    compiler = None
    for crate, dependencies in DEPENDENCIES.items():
        path = directory / (crate + ".rto")
        if path.is_symlink() or not path.is_file():
            raise Refusal("missing regular baseline object for " + crate)

        declared, references = set(), Counter()

        def visit(block, index, definition):
            declaration = definition["declaration"]
            key = tuple(declaration["symbol"])
            if key in definitions:
                raise Refusal("duplicate baseline definition " + str(key))
            definitions[key] = (crate, block, index, _interface(declaration))
            if select_items and key[1] in ITEMS:
                selected.append((key[1], key[0], crate, definition))
            declared.add(key)
            layout.add(key, bytes(declaration["name"]), definition["contents"])
            for kind in ("pointers", "relocations"):
                for reference in definition["contents"].get(kind, ()):
                    references[tuple(reference["target"])] += 1

        before = len(definitions)
        record = _read_object(path, limit=16 * 1024**2, visit=visit)
        if compiler is None:
            compiler = record["compiler"]
        if not compiler or record["compiler"] != compiler or record["depth"] != 128:
            raise Refusal("mixed baseline compiler or type depth")
        own = record["versions"]["own"]
        used = record["versions"]["used"]
        if (len(own) != 2 or any(bytes(name) != crate.encode() for name, _ in own)
                or used != [versions[dep][i] for i in range(2) for dep in dependencies]):
            raise Refusal("baseline dependency versions differ for " + crate)
        versions[crate] = own
        rows = record.pop("imports")
        seen_imports = set()
        for row in rows:
            key = tuple(row["symbol"])
            if key in seen_imports:
                raise Refusal(f"duplicate baseline import {key} in {crate}")
            seen_imports.add(key)
        declared.update(seen_imports)
        require_declarations(crate, references, declared)
        targets.update(references)
        imports.extend((crate, index, item) for index, item in enumerate(rows))
        objects.append({"crate": crate, **record, "definitions": len(definitions) - before, "imports": len(rows)})

    layout.validate()
    # alloc imports allocator wrappers that the application supplies last.
    # Resolving while reading would miss these four reverse dependencies.
    edges = []
    for crate, ordinal, item in imports:
        key = tuple(item["symbol"])
        if key not in definitions:
            raise Refusal("missing baseline provider for " + str(key))
        owner, block, index, actual = definitions[key]
        if _interface(item) != actual:
            raise Refusal("baseline declaration mismatch for " + str(key))
        edges.append({"consumer": crate, "ordinal": ordinal, "provider": owner,
                      "block": block, "index": index, "declaration": item})
    missing = [{"target": list(key), "references": targets[key]}
               for key in sorted(targets.keys() - definitions.keys()) if key[0] != "Marker"]
    return {"kind": "rattle-baseline-declarations-v2", "outcome": "unproved",
            "objects": objects, "imports": edges,
            "layout_bounds": asdict(layout), "definitions": len(definitions), "references": sum(targets.values()),
            "unresolved_targets": missing, "runtime_start_defined": ("Runtime", "Start") in definitions,
            "pending": ["runtime and loader", "target placement and reachability",
                        "kernel decoder and ABI correspondence", "compiler origin and optimized linking"]}, selected
