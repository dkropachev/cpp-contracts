"""Independent replay of Rust coverage, exit certificates and optional nested progress."""

from collections import Counter, defaultdict
import inspect
import json
import os
from pathlib import Path
import resource
import time

from ..rust_frontend.coverage import validate_coverage
from ..rust_frontend.extract import PINNED_NIGHTLY, _cargo_metadata, _git_state
from ..shared.schema import canonical_digest
from . import nested, profiles, transfer
from .check import file_hash, implementation_identity


def _read(path):
    return json.loads(path.read_text())


def _write(path, data):
    path.write_text(json.dumps(data, sort_keys=True, indent=2) + "\n")


def _node(value, dependencies=()):
    return {"digest": canonical_digest(value), "depends": sorted(dependencies)}


def invalidated(previous, current):
    """Conservative closure through both graphs, including removed dependencies."""
    reverse = defaultdict(set)
    for nodes in (previous, current):
        for key, row in nodes.items():
            for dependency in row["depends"]:
                if dependency not in nodes:
                    raise ValueError(f"missing dependency {dependency} of {key}")
                reverse[dependency].add(key)
    changed = {k for k in previous.keys() | current.keys() if previous.get(k) != current.get(k)}
    pending = list(changed)
    affected = changed.copy()
    while pending:
        for caller in reverse[pending.pop()] - affected:
            affected.add(caller)
            pending.append(caller)
    return dict(changed=sorted(changed), affected=sorted(affected))


def _coverage(manifest):
    build = manifest["profile"]
    return {
        "manifest": canonical_digest(manifest),
        "definitions": len(build["definitions"]),
        "instances": dict(Counter(row["kind"] for row in build["instances"].values())),
        "edges": build["edges"],
        "reachable_nodes": build["reachable_nodes"],
        "reachable_boundaries": build["reachable_boundaries"],
        "incremental": manifest["incremental"],
    }


def compare_coverage(first, second):
    """Diagnose two verify_profiles captures. Counts explain a difference but cannot grant credit."""
    result = {}
    for profile in profiles.PROFILES:
        a, b = (_coverage(_read(Path(root) / profile / "manifest.json")) for root in (first, second))
        result[profile] = dict(first=a, second=b, identical=a["manifest"] == b["manifest"])
    return result


def _inputs(lock, selection, progress, summaries, environment):
    return {
        "selection": selection, "toolchain_lock": file_hash(lock),
        "verifier": implementation_identity()["fingerprint"],
        "adapters": {key: [file_hash(inspect.getfile(derive)), *map(file_hash, context)]
                     for key, (derive, context) in progress.items()},
        "libraries": {name: file_hash(file) for name, file in summaries.items()},
        # Capture only digests of explicitly selected build variables.
        "environment": {key: canonical_digest(os.environ.get(key)) for key in environment},
    }


_SOURCE_FIELDS = ("crate_name", "target_triple", "pointer_width", "opt_level", "overflow_checks",
                  "debug_assertions", "features", "mir_stage", "panic", "cfg")


def _build_key(build, compiler, driver, revision, dirty, sources):
    return canonical_digest([compiler, driver, revision, dirty, sources, [build[key] for key in _SOURCE_FIELDS]])


def _current_sources(workspace, manifest):
    """Recheck the union of inputs after all profiles and adapters have finished."""
    if _git_state(workspace) != (manifest["source_revision"], manifest["source_dirty"]):
        raise ValueError("workspace state changed during replay")
    files = dict(manifest["cargo_inputs"])
    for invocation in manifest["profile"]["invocations"].values():
        for path, digest in invocation["inputs"].items():
            if path.startswith("<workspace>/"):
                files[path.removeprefix("<workspace>/")] = digest
    for path, digest in files.items():
        if file_hash(workspace / path) != digest:
            raise ValueError(f"workspace input changed during replay: {path}")


def _profile(folder, summary, nodes, builds, workspace):
    name = folder.name
    manifest, spec, proof = (_read(folder / f"{part}.json") for part in ("manifest", "spec", "report"))
    scope = _coverage(manifest)
    if (manifest["profile"]["id"] != name or not scope["incremental"]
            or not scope["manifest"] == summary["manifest"] == spec["manifest"]
            or spec["profile"] != name or summary["status"] != proof["status"]
            or proof["source_correspondence"] != "replayed"
            or proof["status"] not in ("checked", "violated")
            or proof["binding"]["spec"] != canonical_digest(spec)
            or summary["gaps"] or summary["claims"].keys() != spec["requested"].keys()):
        raise ValueError(f"incomplete {name} source evidence")
    primary = profiles._check_configuration(manifest["profile"], manifest["packages"], True)
    if workspace is not None:
        _current_sources(workspace, manifest)
    builds[name] = set()
    for unit in primary:
        invocation = manifest["profile"]["invocations"][unit]
        sources = {k.removeprefix("<workspace>/"): v for k, v in invocation["inputs"].items()
                   if k.startswith("<workspace>/")}
        builds[name].add(_build_key(invocation, manifest["compiler"],
                                    manifest["frontend"]["files"]["driver/binary"],
                                    manifest["source_revision"], manifest["source_dirty"],
                                    canonical_digest(sources)))
    # Each certificate is a group proof. Keep every definition, instance,
    # expansion, boundary and dependency edge in its key, including private
    # helpers for which there is no checked modular substitution rule.
    config = {k: manifest[k] for k in ("cargo_inputs", "compiler", "frontend", "packages", "cargo")}
    nodes[name + "/configuration"] = _node(config, ["selection", "verifier", "environment"])
    nodes[name + "/coverage"] = _node(scope, [name + "/configuration"])
    nodes[name + "/obligations"] = _node(spec, [name + "/coverage", "libraries"])
    digest = transfer.certificate_digest(folder, proof, "exits", relocated=True)
    if digest != summary["evidence"] or proof["claims"] != summary["claims"]:
        raise ValueError("profile certificate differs from its claims")
    nodes[name + "/certificate"] = _node(digest, [name + "/obligations", "toolchain_lock"])
    verdicts = {}
    for key, claim in summary["claims"].items():
        verdicts[key] = dict(claim, status=proof["status"], premises=proof["premises"],
                             source_correspondence=proof["source_correspondence"], model_validity="checked")
        nodes[name + "/claim/" + key] = _node(verdicts[key], [name + "/certificate"])
    return scope, verdicts


def _progress(folder, nodes, builds):
    report = _read(folder / "report.json")
    spec = _read(folder / "spec.json")
    if not spec["sources"]:
        raise ValueError("missing progress source")
    for source in spec["sources"].values():
        cfg = source["profile"]
        compiler = source["compiler"]
        key = _build_key(cfg, compiler["rustc"], compiler["driver_sha256"],
                         source["source_revision"], source["source_dirty"], cfg["workspace_sources"])
        if key not in builds[cfg["profile_name"]]:
            raise ValueError("progress source outside the selected build")
    # The adapter owns the compiler source binding. Do not promote a dev
    # relation to an optimized profile or to a proof of executable behavior.
    used = sorted({s["profile"]["profile_name"] for s in spec["sources"].values()})
    prefix = "progress/" + folder.name
    nodes[prefix + "/obligations"] = _node(spec, [
        "adapters", "libraries", "environment", "verifier", *(p + "/coverage" for p in used)])
    if report["status"] == "violated":
        # A fair lasso refutes the concrete model before transfer. Retain
        # the witness without attributing it to the kernels or executable.
        diagnostics = nested.diagnose(spec)
        if (report["passed"] or diagnostics["status"] != "violated"
                or canonical_digest(report["diagnostics"]) != canonical_digest(diagnostics)):
            raise ValueError("invalid progress counterexample")
        nodes[prefix] = _node(report, [prefix + "/obligations"])
        return dict(status="violated", profiles=used, premises=report["premises"],
                    source_correspondence=report["source_correspondence"],
                    model_validity="diagnostic", counterexample=report["diagnostics"]["progress"])

    cert = folder / "transfer"
    proof = report["transfer"]
    if (not report["passed"] or not proof["passed"] or report["temporal_validity"] != "checked"
            or report["source_correspondence"] != "adapter-replayed"
            or proof != _read(cert / "report.json") or spec != _read(cert / "spec.json")):
        raise ValueError("incomplete progress evidence")
    digest = transfer.certificate_digest(cert, proof, "transfer", relocated=True)
    nodes[prefix + "/certificate"] = _node(digest, [prefix + "/obligations", "toolchain_lock"])
    verdict = {k: v for k, v in report.items() if k != "transfer"}
    nodes[prefix] = _node(verdict, [prefix + "/certificate"])
    return dict(status=report["status"], profiles=used, premises=report["premises"],
                source_correspondence=report["source_correspondence"], model_validity=report["temporal_validity"],
                omitted=report["diagnostics"]["omitted"])


def _index(root, names, *, workspace=None):
    nodes = {k: _node(v) for k, v in _read(root / "inputs.json").items()}
    pair = _read(root / "profiles/pair.json")
    if (set(pair["profiles"]) != set(profiles.PROFILES) or pair["whole_driver"] != "unproved"
            or pair["executable_preservation"] != "not-claimed" or pair["incremental"] is not True):
        raise ValueError("incomplete profile pair")
    nodes["pair"] = _node(pair, [p + "/certificate" for p in profiles.PROFILES])
    coverage, claims, builds = {}, {}, {}
    for name in profiles.PROFILES:
        coverage[name], claims[name] = _profile(
            root / "profiles" / name, pair["profiles"][name], nodes, builds, workspace)
    progress = {key: _progress(root / "progress" / key, nodes, builds) for key in names}
    return dict(coverage=coverage, claims=claims, progress=progress, nodes=nodes)


def _files(root):
    # Compiler targets and private AnTT caches are neither evidence nor
    # inputs to a future proof. Only retain the generated projects and logs.
    files = {}
    for path in root.rglob("*"):
        relative = path.relative_to(root)
        if path.is_symlink():
            raise ValueError(f"unexpected link in evidence: {relative}")
        if path.is_file() and relative != Path("replay.json") and "proof-cache" not in relative.parts:
            files[str(relative)] = file_hash(path)
    return files


def _status(results):
    for status in ("tool-error", "unsupported", "unproved", "violated", "conditional"):
        if status in results.values():
            return status
    if not results or set(results.values()) != {"checked"}:
        raise ValueError("missing or unknown claim outcome")
    return "checked"


def _recheck(root, names):
    files = _files(root)
    retained = _read(root / "replay.json")
    if retained["files"] != files:
        raise ValueError("missing or altered replay files")
    index = _index(root, names)
    pair = _read(root / "profiles/pair.json")
    outcomes = {k: row["status"] for k, row in pair["profiles"].items()}
    outcomes.update({"progress/" + k: row["status"] for k, row in index["progress"].items()})
    status = _status(outcomes)
    if (retained["kind"] != "rust-workspace-replay" or retained["schema_version"] != 1
            or retained["cache"] not in ("empty", "primed")
            or retained["equivalent"] is not (True if retained["cache"] == "primed" else None)
            or retained["whole_driver"] != "unproved" or retained["executable_preservation"] != "not-claimed"
            or retained["status"] != status or retained["outcomes"] != outcomes
            or retained["passed"] is not (status in ("checked", "conditional"))
            or canonical_digest(index) != canonical_digest(retained["evidence"])):
        raise ValueError("inconsistent retained evidence")
    return index


def workspace_coverage(output, *, progress=()):
    """Export the two inventories for the complete-coverage gate without upgrading any claim."""
    root = Path(output).resolve()
    progress = tuple(progress)
    if not all(name.isidentifier() for name in progress):
        raise ValueError("use identifiers for progress cases")
    evidence = _recheck(root, progress)
    builds = []
    common = None
    for profile in profiles.PROFILES:
        manifest = _read(root / "profiles" / profile / "manifest.json")
        if canonical_digest(manifest) != evidence["coverage"][profile]["manifest"]:
            raise ValueError("changed replay inventory")
        builds.append(manifest.pop("profile"))
        if common is not None and common != manifest:
            raise ValueError("different workspace inputs across profiles")
        common = manifest
    coverage = dict(common, kind="rust-workspace-coverage", profiles=builds)
    coverage["fingerprint"] = canonical_digest(coverage)
    validate_coverage(coverage)
    return coverage


def verify_replay(manifest_path, toolchain_lock, output, tools, *, retained=None, progress=None,
                  summaries=None, environment=(), packages, contracts, features=(),
                  no_default_features=False, refute=False):
    """Record a cold baseline or compare it with a new, independently primed compiler build.

    Supply current inputs and trusted adapters on every call. Nothing in
    the retained package is executed or allowed to select the fresh claims.
    """
    start = time.monotonic()
    root = Path(output).resolve()
    root.mkdir(parents=True, exist_ok=False)
    selection = dict(packages=list(packages), contracts=contracts, features=sorted(set(features)),
                     no_default_features=no_default_features, refute=refute)
    warm = retained is not None
    report = dict(kind="rust-workspace-replay", schema_version=1, cache="primed" if warm else "empty",
                  status="unproved", passed=False, equivalent=False if warm else None, whole_driver="unproved",
                  executable_preservation="not-claimed")
    environment = tuple(environment)
    progress = progress or {}
    if not all(key.isidentifier() for key in progress):
        raise ValueError("use identifiers for progress cases")

    def inputs():
        return _inputs(toolchain_lock, selection, progress, summaries or {}, environment)

    try:
        _write(root / "inputs.json", inputs())
        before = canonical_digest(_read(root / "inputs.json"))
        pair = profiles.verify_profiles(manifest_path, toolchain_lock, root / "profiles", tools,
                                        incremental=True, prime_incremental=warm, **selection)
        results = {k: row["status"] for k, row in pair["profiles"].items()}
        for key, (derive, context) in progress.items():
            def source_adapter():
                return derive(Path(manifest_path).resolve())

            proof = nested.verify_nested(source_adapter, toolchain_lock, root / "progress" / key, tools,
                                         context=(inspect.getfile(derive), *context))
            results["progress/" + key] = proof["status"]
        report["outcomes"] = results
        status = _status(results)
        if status in ("tool-error", "unsupported", "unproved"):
            report["status"] = status
        else:
            workspace = _cargo_metadata(Path(manifest_path).resolve(), PINNED_NIGHTLY)["workspace_root"]
            evidence = _index(root, progress, workspace=Path(workspace))
            if evidence["nodes"]["pair"]["digest"] != canonical_digest(pair):
                raise ValueError("profile results changed during replay")
            if before != canonical_digest(inputs()) or before != canonical_digest(_read(root / "inputs.json")):
                raise ValueError("replay inputs changed")
            report.update(evidence=evidence, files=_files(root))
            if warm:
                old = _recheck(Path(retained).resolve(), progress)
                changes = invalidated(old["nodes"], evidence["nodes"])
                report.update(changes=changes, equivalent=not changes["affected"])
            if report["equivalent"] is not False:
                report.update(status=status, passed=status != "violated")
    except (OSError, KeyError, ValueError, IndexError, AttributeError, TypeError, RecursionError) as exc:
        report["reason"] = str(exc)
    report["cost"] = dict(worker_concurrency=1, cargo_build_jobs=os.environ.get("CARGO_BUILD_JOBS"),
                          seconds=round(time.monotonic() - start, 3),
                          process_peak_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
                          child_peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    _write(root / "replay.json", report)
    return report
