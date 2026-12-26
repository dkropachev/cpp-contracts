"""Combine reviewed Program and provider search paths without changing lookup order."""

from graphlib import CycleError, TopologicalSorter
from pathlib import Path

from .boundaries import (
    AbiProfile,
    RATTLE_X86_64_LINUX_ABI,
    normalize_boundary_status_map,
)
from .capture import CompositionError, _digest, _encoded, _implementation
from .evidence import _kernel_invocation
from .interfaces import CORE_SHA256, IMAGE, _expect_file, _require
from .selected import _file, _read


def _merge_orders(orders):
    graph = TopologicalSorter()
    for order in orders:
        _require(order and len(set(order)) == len(order), "empty or repeated kernel input")
        graph.add(order[0])
        for first, second in zip(order, order[1:]):
            graph.add(second, first)
    try:
        return list(graph.static_order())
    except CycleError as exc:
        raise CompositionError("incompatible producer search orders") from exc


def _merge_views(audit, inventory, views, modules):
    _require(audit["all_views_retained"] is True and not audit["conflicts"]
             and not audit["missing_imports"] and not audit["part_views"]
             and audit["whole_modules"], "incomplete kernel view audit")
    files = {str(Path(root) / name): item for root, files in inventory.items() for name, item in files.items()}
    seen = set()
    for module, rows in audit["whole_modules"].items():
        _require(rows, "missing whole module")
        for row in rows:
            path = row["file"]
            _require(path not in seen and row["module"] == module and path in files
                     and files[path] == {"sha256": row["sha256"], "bytes": row["bytes"]},
                     "unbound kernel view: " + path)
            seen.add(path)
            signature = row["items"], row["kernel_bytes"], row["kernel_sha256"]
            _require(modules.setdefault(module, signature) == signature, "conflicting module: " + module)
            _require(views.setdefault(path, row) == row, "inconsistent kernel view: " + path)
    _require(len(seen) == audit["reader_files"], "kernel view count differs")


def application_inputs(program, providers, helper):
    """Each argument is a (plan path, independently reviewed SHA256) pair.

    The pins authenticate the producer audits. Recheck the complete on-disk
    inventory once per distinct directory. This issues no kernel verdict.
    """
    orders, inventory, views, modules = [], {}, {}, {}
    pins = []
    context = None
    expected = ((program, 41, 13, "Own17Program."),
                (providers, 62, 101, "Rattle-artifact_call_providers-specs."),
                (helper, 62, 85, "Rattle-artifact_added_helper-specs."))
    for (path, digest), count, exports, prefix in expected:
        _require(_file(path)["sha256"] == digest, "unreviewed application plan")
        plan = _read(path)
        _require(_file(path)["sha256"] == digest and plan["core_sha256"] == CORE_SHA256
                 and plan["resources"]["image"] == IMAGE, "application checker identity differs")
        if context is None:
            context = plan["original_context"]
        _require(context == plan["original_context"] and context["crates"] == 16, "different original Program")
        roots = plan["requested_roots" if count == 41 else "requested_kernel_roots"]
        _require(len(roots) == len(set(roots)) == exports and all(r.startswith(prefix) for r in roots),
                 "unexpected application component")
        pins.append(digest)
        kernel = plan["kernel"]
        order = kernel["inputs_existing_exact_producer_order"]
        command = kernel["command"]
        if count == 41:
            _require(command[-1] == _expect_file(plan["candidate_corefile"])["path"], "Program source differs")
            command = command[:-1]
        _require(_kernel_invocation(command, roots, "nat,char,string"), "unexpected application kernel invocation")
        files = _read(_expect_file(plan["kernel_cache_inventory"])["path"])
        _require(len(order) == count and set(files) == set(order) and command[-count:] == order,
                 "application producer order differs")
        orders.append(order)
        for directory, entries in files.items():
            _require(inventory.setdefault(directory, entries) == entries, "shared inventory differs")
        _merge_views(_read(_expect_file(plan["item_import_audit"])["path"]), files, views, modules)
    merged = _merge_orders(orders)
    for directory in merged:
        base = Path(directory)
        _require(base.is_dir(), "missing application directory: " + directory)
        current = {}
        for p in base.rglob("*"):
            if p.is_symlink() and not p.exists():
                raise CompositionError("broken symlink in application directory: " + str(p))
            if p.is_file():
                current[str(p.relative_to(base))] = p
        _require(current.keys() == inventory[directory].keys(), "changed application directory: " + directory)
        for name, path in current.items():
            _expect_file({**inventory[directory][name], "file": str(path)})
    return {"kind": "application-inputs", "outcome": "unproved", "implementation": _implementation(),
            "reviewed_plans": pins, "ordered_inputs": merged, "files": sum(map(len, inventory.values())),
            "reader_views": len(views), "modules": len(modules)}


def application_boundary_manifest(app_inputs, *, runtime_identities=(), abi=RATTLE_X86_64_LINUX_ABI):
    """Wrap ``application_inputs`` into a manifest recording inputs, runtimes, and boundaries."""
    _require(isinstance(app_inputs, dict) and app_inputs.get("kind") == "application-inputs",
             "expected application-inputs record")
    _require(app_inputs.get("outcome") == "unproved", "application inputs cannot claim proved")
    _require(isinstance(abi, AbiProfile), "application_boundary_manifest requires an AbiProfile")
    manifest = {
        "kind": "application-boundary-manifest",
        "outcome": "unproved",
        "applicability": "conditional",
        "unconditional_proved": False,
        "abi_configuration": abi.to_dict(),
        "abi_fingerprint": abi.fingerprint(),
        "reviewed_plans": list(app_inputs["reviewed_plans"]),
        "ordered_inputs": list(app_inputs["ordered_inputs"]),
        "runtime_identities": list(runtime_identities),
        "unresolved_dependencies": [
            "runtime and loader",
            "target placement and reachability",
            "kernel decoder and ABI correspondence",
            "closed executable link witness",
        ],
        "trusted_external_components": [],
        "boundaries": normalize_boundary_status_map(),
        "implementation": _implementation(),
    }
    manifest["manifest_fingerprint"] = _digest(_encoded(manifest))
    return manifest
