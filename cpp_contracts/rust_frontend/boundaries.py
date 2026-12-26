"""Unsafe and opaque obligations from locked Cargo builds.

The only positive source rule here is a checked chain of safe Rust wrappers
lending a unique slice to a pinned, trusted C ABI provider. Inventory and
finite trace replay cannot issue a source or temporal proof.
"""

from collections import defaultdict
from dataclasses import asdict, dataclass, replace
import json
import subprocess
from pathlib import Path

from .collections import Buffer
from .coverage import DependencyGraph, inventory_workspace, validate_coverage
from .extract import RustExtractionError, RustToolError
from ..verification.check import VerificationError
from ..verification.temporal import ModelClaim, verify_safety_model


@dataclass(frozen=True)
class Pointer:
    allocation: int
    epoch: int
    address: int
    extent: int
    thread: int


def check_fill(buffer: Buffer, pointer: Pointer, *, base, thread, writes, status,
               alignment=1, pointer_width=64):
    """Check one complete provider trace against a live allocation snapshot.

    A write event is (thread, allocation-relative byte offset). The contract
    permits only sequential stores followed by one normal return. Any other
    event, including a read, transfer, retention or unwind, is a violation.
    Error cleanup leaves the previously exposed prefix unchanged.
    """
    if type(buffer) is not Buffer or type(pointer) is not Pointer:
        raise ValueError("expected a buffer and pointer")
    numbers = (*asdict(pointer).values(), base, thread, alignment, pointer_width)
    if (any(type(n) is not int or n < 0 for n in numbers)
            or pointer_width not in (16, 32, 64) or type(status) is not int):
        raise ValueError("invalid pointer, target or return type")
    if (pointer.allocation, pointer.epoch) != (buffer.allocation, buffer.epoch):
        raise ValueError("stale or foreign provenance")
    if not buffer.exclusive or pointer.thread != thread:
        raise ValueError("no exclusive access on the owning thread")
    if (base == 0 or alignment == 0 or alignment & (alignment - 1)
            or pointer.address % alignment):
        raise ValueError("null or misaligned pointer")
    if (base + buffer.capacity >= 1 << pointer_width
            or buffer.capacity >= 1 << (pointer_width - 1)
            or pointer.address != base + buffer.initialized
            or pointer.extent != buffer.capacity - buffer.initialized):
        raise ValueError("invalid address or spare extent")
    written = 0
    for event in writes:
        if (type(event) is not tuple or any(type(n) is not int for n in event)
                or event != (thread, buffer.initialized + written)
                or written >= pointer.extent):
            raise ValueError("unexpected operation, thread or write offset")
        written += 1
    if status == -1:
        return buffer
    if status != written:
        raise ValueError("unpermitted error or incorrect initialized length")
    return replace(buffer, initialized=buffer.initialized + written)


class BoundaryInventory:
    """Index obligations by their owner, retaining the graph for caller queries."""

    def __init__(self, report, profile_id):
        validate_coverage(report)
        self.report = report
        self.profile = next(p for p in report["profiles"] if p["id"] == profile_id)
        self.graph = DependencyGraph(self.profile)
        self.providers = defaultdict(set)
        for artifact in self.profile["artifacts"]:
            if set(artifact["kind"]) & {"lib", "rlib", "proc-macro"}:
                self.providers[artifact["crate"]].add(artifact["package_id"])
        self.callers = defaultdict(set)
        for caller, targets in self.graph.edges.items():
            for target in targets:
                self.callers[target].add(caller)

    def _version(self, crate):
        if crate in {"alloc", "core", "std"} and crate not in self.providers:
            return self.report["compiler"]
        packages = self.providers.get(crate, ())
        return next(iter(packages)) if len(packages) == 1 else None

    def reachable(self, roots):
        """Enumerate outstanding obligations, including all calls to one target.

        Implicit trait selection can depend on marker impls even when there
        is no callable method. Conservatively expose them to every root.
        """
        roots = set(roots)
        if not roots:
            raise RustExtractionError("select at least one public operation")
        reached = self.graph.closure(roots)
        for item in self.profile["unsafe_impls"]:
            yield dict(item, kind="unsafe-impl", callers=sorted(roots),
                       provider=self._version(item["crate"]))
        definitions = self.profile["definitions"]
        for key in sorted(reached):
            callers = sorted(self.callers[key] & reached)
            if key in definitions:
                row = definitions[key]
                local = self.profile["invocations"][row["unit"]]["crate_name"]
                sites = row["boundaries"]
                if row.get("unsafe") or row.get("foreign") or row.get("ffi"):
                    yield dict(kind="declaration", owner=key, callers=callers, name=row["name"],
                               abi=row["abi"], unsafe=row["unsafe"], source=row["source"],
                               provider=None if row["foreign"] else self._version(local))
                for span in sites["unsafe_blocks"]:
                    yield dict(kind="unsafe-block", owner=key, callers=callers,
                               provider=self._version(local), source=span)
                for site in sites["raw_uses"]:
                    yield dict(site, owner=key, callers=callers, provider=self._version(local))
                for edge in row["uses"]:
                    if edge["kind"] == "function-item" and (
                            edge["target"] not in definitions or edge["foreign"] or edge["ffi"] or edge["unsafe"]):
                        yield dict(edge, name=edge["detail"], owner=key, callers=[key],
                                   provider=None if edge["foreign"] else self._version(edge["crate"]))
                for site in sites["calls"]:
                    if "indirect" in site:
                        kind = "indirect-call"
                    elif site["foreign"] or site["ffi"]:
                        kind = "ffi-call"
                    elif site["unsafe"]:
                        kind = "unsafe-call"
                    elif site["target"] not in definitions:
                        kind = "opaque-call"
                    else:
                        continue
                    yield dict(site, kind=kind, owner=key, callers=[key],
                               provider=None if site.get("foreign") else self._version(site.get("crate")))
            for kind, detail in sorted(self.graph.boundaries.get(key, ())):
                if kind not in ("call", "indirect-call", "function-item"):
                    yield dict(kind=kind, owner=key, callers=callers, name=detail, provider=None)


@dataclass(frozen=True)
class FillContract:
    """Trust a particular imported artifact to implement the borrowed fill rule."""

    package_id: str
    function: str
    artifact_sha256: str
    profile: str
    abi: str = "C"
    alignment: int = 1
    error: int = -1
    ownership: str = "borrow"
    unwind: bool = False


def _require(condition, reason):
    if not condition:
        raise RustExtractionError(reason)


def _check_root(inventory, name, contracts):
    """Consume every reachable dependency, including emitted mono items."""
    profile = inventory.profile
    definitions = profile["definitions"]
    roots = {k for k in inventory.graph.roots if k in definitions and definitions[k]["name"] == name}
    _require(len(roots) == 1, f"missing or ambiguous public root {name}")
    _require(not profile["unsafe_impls"], "unresolved unsafe trait commitments")
    key, = roots
    chain = {}
    while True:
        _require(key not in chain and key in definitions, "recursive or unresolved forwarder")
        row = definitions[key]
        sites = row["boundaries"]
        blocks = sites["adapter"]
        _require(row["kind"] == "Fn" and row["stage"] == "mir_drops_elaborated_and_const_checked"
                 and not row["unsafe"] and not row["foreign"] and row["abi"] == "Rust"
                 and not row["expansion"] and not sites["raw_uses"] and len(blocks or ()) in (1, 3),
                 f"no checked buffer adapter for {row['name']}")
        calls = {c["block"]: c for c in sites["calls"]}
        _require(len(sites["calls"]) == len(blocks) and set(calls) == set(blocks)
                 and len(sites["unsafe_blocks"]) == int(len(blocks) == 3),
                 "unexpected call or unsafe block")
        targets = {c["target"] for c in calls.values()}
        _require(all(edge["kind"] in ("call", "function-item") and edge["target"] in targets
                     for edge in row["uses"]), "additional dependency has no summary")
        local = profile["invocations"][row["unit"]]["crate_name"]
        chain[key] = dict(name=row["name"], source=row["source"], sites=sites,
                          package=inventory.report["packages"][local]["package"],
                          version=inventory.report["packages"][local]["version"])
        final = calls[blocks[-1]]
        if len(blocks) == 1:
            key = final["target"]
            continue
        break

    _require(targets.isdisjoint(definitions), "expected opaque provider outside selected packages")
    for node in inventory.graph.closure(roots) - chain.keys():
        instance = profile["instances"].get(node)
        _require(instance and instance["kind"] == "function"
                 and (instance["definition"] in chain or instance["definition"] in targets),
                 f"uncovered dependency {node}")
    package = inventory._version(final["crate"])
    artifact = final.get("artifact_sha256")
    _require(package and artifact, "unresolved provider version or library artifact")
    expected = FillContract(package, final["name"], artifact, profile["id"])
    _require(expected in contracts, f"missing or mismatched contract for {final['name']}")
    trusted = [
        {"provider": inventory.report["compiler"], "function": calls[b]["name"],
         "target": calls[b]["target"], "guarantee": guarantee}
        for b, guarantee in zip(blocks[:2], ("exact slice extent", "unique pointer to slice base"))
    ]
    trusted.append(asdict(expected))
    return dict(profile=profile["id"], root=name, chain=chain, trusted=trusted)


_PREMISES = {
    "slice": "A live unique mutable slice supplies a non-null aligned pointer and exact byte extent.",
    "provider": "The pinned C ABI implementation only writes a sequential prefix on this thread, "
                "returns its length or -1, and never retains, frees, reads or unwinds.",
    "caller": "The owner exposes only the reported prefix on success and no new bytes on error.",
}
_CLAIMS = (
    ModelClaim("preserves", "The exposed prefix fits both initialized bytes and capacity.",
               _PREMISES, {"caller": "overstate"}),
    ModelClaim("cleanup", "An error keeps the original exposed prefix.", _PREMISES,
               {"caller": "error_growth"}),
    ModelClaim("returns_owner", "Both exits restore the same allocation, epoch and thread.",
               _PREMISES, {"provider": "retained"}),
)


def verify_fill(manifest_path, *, packages, roots, contracts, toolchain_lock, output, tools,
                features=(), no_default_features=False):
    """Bind a fresh source check in both profiles to a dual-kernel model replay.

    No retained report, trace or caller-supplied success flag is proof input.
    A contract is an explicit assumption about the *external* implementation.
    """
    path = Path(output)
    path.mkdir(parents=True, exist_ok=False)
    options = dict(packages=tuple(packages), features=tuple(features),
                   no_default_features=no_default_features)
    roots = tuple(roots)
    result = dict(kind="rust-buffer-boundary", temporal="unproved", source_correspondence=None,
                  safety=None, roots=list(roots), passed=False)
    try:
        result.update(_verify(manifest_path, options, roots, tuple(contracts), path,
                              toolchain_lock, tools))
    except (RustToolError, OSError, subprocess.SubprocessError, VerificationError) as error:
        result.update(status="tool-error", reason=str(error))
    except RustExtractionError as error:
        result.update(status="unsupported", reason=str(error))
    (path / "report.json").write_text(json.dumps(result, indent=2) + "\n")
    return result


def _verify(manifest_path, options, roots, contracts, path, toolchain_lock, tools):
    _require(roots and len(set(roots)) == len(roots), "expected distinct public roots")
    _require(all(type(c) is FillContract and type(c.alignment) is int and type(c.error) is int
                 and type(c.unwind) is bool and all(type(s) is str for s in (
                     c.package_id, c.function, c.artifact_sha256, c.profile, c.abi, c.ownership,
                 )) for c in contracts), "invalid contract type")
    rules = Path(__file__).resolve().parents[1] / "verification/Boundary.antt"
    inputs = (rules, Path(toolchain_lock), Path(__file__))
    original = [p.read_bytes() for p in inputs]
    coverage = inventory_workspace(manifest_path, **options)
    matches = []
    for profile in ("dev", "release"):
        inventory = BoundaryInventory(coverage, profile)
        matches.extend(_check_root(inventory, name, contracts) for name in roots)
    binding = {
        "coverage": coverage["fingerprint"], "compiler": coverage["compiler"],
        "frontend": coverage["frontend"]["fingerprint"], "source_revision": coverage["source_revision"],
        "assumptions": _PREMISES, "operations": matches,
    }
    source = path / "source.json"
    evidence = json.dumps(binding, indent=2, sort_keys=True) + "\n"
    source.write_text(evidence)
    model = verify_safety_model(rules, _CLAIMS, toolchain_lock, path / "model", tools,
                                context=(source, __file__))
    try:
        validate_coverage(coverage, replay=inventory_workspace(manifest_path, **options))
    except RustExtractionError as error:
        # A selection that already compiled must still replay unchanged.
        raise VerificationError(f"boundary compiler replay failed: {error}") from error
    if source.read_text() != evidence or [p.read_bytes() for p in inputs] != original:
        raise VerificationError("boundary proof inputs changed during verification")
    status = "conditional" if model["passed"] else "unproved"
    if any(claim["model_status"] == "tool-error" for claim in model["claims"]):
        status = "tool-error"
    return dict(source_correspondence=binding, safety=model, status=status, passed=model["passed"])
