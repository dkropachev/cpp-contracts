"""Inventory the production API and its dependencies in locked Cargo builds.

Definition edges come from unoptimized MIR. Instance edges are rustc's used
mono items, including instantiated drop glue. Neither graph is proof evidence.
"""

from collections import Counter, defaultdict
import json
import os
from pathlib import Path
import secrets
import subprocess
import shutil

from ..shared.schema import canonical_digest
from .features import _normalize_package_id, _normalize_path, check_artifacts, library_command, resolve_units
from .inventory import _definition
from .rlib import workspace_archive_digest
from .extract import (
    PINNED_NIGHTLY, RustExtractionError, RustToolError, _cargo_metadata, _compiler_inputs,
    _file_sha256, _git_state, _scalar_units, _verify_driver_toolchain_match, ensure_driver_built,
    rust_frontend_identity,
)


def _classify(raw, invocation, package, profile, info, frontend, scalar_roots):
    """Only publish scalar support after the same two translations as inventory."""
    rows = raw["coverage"]["definitions"]
    raw["functions"] = []
    for row in rows:
        if (fn := row.pop("scalar")) is not None:
            raw["functions"].append(fn)
            if fn.get("exits"):
                if fn["def_hash"] != row["id"] or fn["qualified_name"] != row["name"]:
                    raise RustExtractionError("mismatched exit graph")
                row["exits"] = fn["exits"]
    args_hash = canonical_digest(invocation["rustc_args"])
    units, _ = _scalar_units(
        raw, package=package, profile=profile, profile_id="rust-" + profile,
        include_uncontracted=True, profile_input_fp=canonical_digest(invocation),
        compiler_fp=canonical_digest([info["raw_version"], args_hash, frontend["fingerprint"]]),
        source_file_digests=invocation["inputs"], dep_digests=invocation["imports"],
        frontend_id=frontend, args_hash=args_hash,
    )
    by_id = {unit["source_receipt"]["def_hash"]: unit for unit in units}
    for row in rows:
        row["annotation"] = None
        if unit := by_id.get(row["id"]):
            if row["name"] in scalar_roots:
                row["scalar_unit"] = unit
            result = _definition(unit)
            row["lowering_error"] = result["reason"]
            if result["annotation"] == "ready":
                row["annotation"] = unit["contract"]["contract_fingerprint"]
        elif not row["lowering_error"]:
            raise RustExtractionError("missing scalar candidate")
        row["outcome"] = "unsupported" if row["lowering_error"] else "unproved"


def _targets(metadata, packages):
    targets = {}
    for package in metadata["packages"]:
        if package["name"] not in packages:
            continue
        for target in package["targets"]:
            if not set(target["kind"]).intersection({"lib", "rlib", "proc-macro"}):
                continue
            crate = target["name"].replace("-", "_")
            if crate in targets:
                raise RustExtractionError(f"ambiguous Cargo library {crate}")
            targets[crate] = {
                "package": package["name"], "version": package["version"],
                "kind": target["kind"], "feature_map": package["features"],
                "manifest": package["manifest_path"],
            }
    if not packages or len(targets) != len(packages) or set(packages) != {
            t["package"] for t in targets.values()}:
        raise RustExtractionError("select each workspace library or proc macro exactly once")
    return dict(sorted(targets.items()))


def _capture(raw, root, target, info):
    paths = {Path(raw_path) for raw_path in raw["source_files"]}
    args = raw["rustc_args"]
    _, imports = _compiler_inputs(args, target, root)
    prefixes = (
        (str(target), "<target>"), (str(root), "<workspace>"),
        (info["sysroot"], "<sysroot>"),
        (str(Path(os.environ.get("CARGO_HOME", "~/.cargo")).expanduser()), "<cargo-home>"),
    )

    def normalize_arg(value):
        # Cargo passes paths as whole arguments and as values such as
        # dependency=/... and crate=/.... Do not rewrite embedded text.
        if value.startswith("/"):
            return _normalize_path(value, prefixes)
        key, separator, path = value.partition("=")
        return key + separator + _normalize_path(path, prefixes)

    inputs = {}
    for path in paths:
        source = root / path
        if not source.is_file():
            raise RustExtractionError(f"missing rustc source input {source}")
        inputs[_normalize_path(str(source), prefixes)] = _file_sha256(source)
    return {
        "crate_hash": raw["coverage"]["crate_hash"],
        "rustc_args": [normalize_arg(v) for v in args], "inputs": inputs, "imports": imports,
        **{key: raw[key] for key in ("crate_name", "target_triple", "pointer_width",
                                    "opt_level", "debug_assertions", "overflow_checks",
                                    "panic", "cfg", "features", "mir_stage")},
    }


def _external_providers(records, artifacts, info, digests):
    """Resolve actual imports, including transitive crates invisible in --extern."""
    def digest(path):
        if path not in digests:
            digests[path] = _file_sha256(path)
        return digests[path]

    providers = {}
    for key, record in records.items():
        paths = [Path(p) for p in record.pop("paths")]
        source = dict(package_id=None, features=None)
        archives = {}
        candidates = {artifacts[p] for p in paths if p in artifacts}
        if len(candidates) == 1:
            event, manifest, outputs = candidates.pop()
            artifact = json.loads(event)
            if artifact["crate"] != record["crate"]:
                raise RustExtractionError("mismatched provider artifact")
            source = dict(package_id=artifact["package_id"], features=artifact["features"],
                          profile=artifact["profile"])
            # Rustc can consume just the metadata. Bind the archive in the
            # same Cargo event as well, never a library with a similar name.
            paths.extend(outputs)
            if artifact["selected"]:
                for archive in outputs:
                    if archive.suffix == ".rlib":
                        archives[archive] = workspace_archive_digest(archive.read_bytes())
                if archives:
                    source["workspace_archives"] = sorted(p.name for p in archives)
            if source["package_id"].startswith("registry+"):
                root = manifest.parent
                sources = [manifest, *(root / "src").rglob("*.rs")]
                if (root / "build.rs").is_file():
                    sources.append(root / "build.rs")
                source["rust_sources"] = canonical_digest(
                    {str(p.relative_to(root)): digest(p) for p in sources})
        elif paths and all(p.is_relative_to(info["sysroot"]) for p in paths):
            source = dict(package_id="sysroot:" + info["raw_version"], features=None)
        providers[key] = dict(**record, **source, files={
            p.name: archives[p] if p in archives else digest(p) for p in set(paths)})
    return providers


def _build(root, manifest, targets, profile, features, defaults, env, info, frontend, work, incremental,
           unit_graph, prime_incremental, scalar_roots):
    target = work / "target"
    command = library_command(manifest, target, [t["package"] for t in targets.values()],
                              profile, features, defaults)
    if incremental and prime_incremental:
        # Prime a private Cargo target. Force fresh wrapper observations without
        # deleting rustc's incremental state or touching any workspace source.
        prime = subprocess.run(command, cwd=root, text=True, capture_output=True, env={
            **env, "CARGO_INCREMENTAL": "1", "RUSTC_WRAPPER": "",
        })
        if prime.returncode:
            raise RustToolError(f"{profile} incremental warmup failed\n{prime.stderr}")
        for selection in targets.values():
            for unit in target.glob("*/build/" + selection["package"] + "/*/fingerprint"):
                shutil.rmtree(unit)
    nonce = secrets.token_hex(16)
    run_env = {
        **env, "CARGO_INCREMENTAL": "1" if incremental else "0", "CPP_CONTRACTS_RUST_COVERAGE": "1",
        "CPP_CONTRACTS_RUST_TARGET_CRATE": ",".join(targets),
        "CPP_CONTRACTS_RUST_EXTRACT_OUT": str(work),
        "CPP_CONTRACTS_RUST_EXTRACT_NONCE": nonce,
    }
    resolution = resolve_units(command, root, run_env) if unit_graph else None
    result = subprocess.run(command, cwd=root, text=True, capture_output=True, env=run_env)
    if result.returncode:
        raise RustToolError(f"{profile} coverage build failed\n{result.stderr}")

    # Cargo's artifact stream is independent of the wrapper. A cache hit,
    # absent receipt, duplicate build or different package must be visible.
    artifacts = []
    imports, digests = {}, {}
    libraries = defaultdict(list)
    expected = {t["manifest"]: crate for crate, t in targets.items()}
    selected = defaultdict(list)
    for line in result.stdout.splitlines():
        event = json.loads(line)
        if event["reason"] != "compiler-artifact":
            continue
        crate = expected.get(event["manifest_path"])
        kind = event["target"]["kind"]
        artifacts.append({
            "selected": bool(crate and kind == targets[crate]["kind"]),
            "package_id": _normalize_package_id(event["package_id"], root),
            "crate": event["target"]["name"], "kind": kind,
            "features": sorted(event["features"]), "profile": event["profile"],
        })
        if set(kind) & {"lib", "rlib", "proc-macro", "dylib"}:
            outputs = tuple(Path(p) for p in event["filenames"])
            for path in outputs:
                imports[path] = json.dumps(artifacts[-1]), Path(event["manifest_path"]), outputs
        # An --extern argument can point at .rmeta. For calls with a
        # checked buffer adapter also pin the code in the same Cargo event.
        for filename in event["filenames"]:
            if filename.endswith(".rlib"):
                libraries[event["target"]["name"]].append((event["filenames"], filename))
        if not crate or kind != targets[crate]["kind"]:
            continue
        if event["fresh"] or event["target"]["name"] != crate:
            raise RustExtractionError(f"expected a fresh compiler invocation for {crate}")
        selected[crate].append(sorted(event["features"]))
    if selected.keys() != targets.keys():
        raise RustExtractionError("missing selected Cargo artifact")

    unsafe_impls = []
    invocations, definitions, instances, exports, declarations = {}, {}, {}, [], {}
    dispatch = {}
    providers = {}
    for path in sorted(work.glob("*.json")):
        raw = json.loads(path.read_text())
        crate = raw["crate_name"]
        if (raw.get("nonce") != nonce or crate not in selected
                or raw["features"] not in selected[crate]):
            raise RustExtractionError(f"mismatched compiler invocation for {crate}")
        selected[crate].remove(raw["features"])
        unit = path.stem
        invocations[unit] = _capture(raw, root, target, info)
        _classify(raw, invocations[unit], targets[crate]["package"], profile, info, frontend, scalar_roots)
        graph = raw["coverage"]
        providers[unit] = _external_providers(graph["providers"], imports, info, digests)
        if "CPP_CONTRACTS_RUST_DISPATCH" in env:
            if graph["dispatch"] is None:
                raise RustExtractionError(f"missing dispatch evidence for {unit}")
            dispatch[unit] = graph["dispatch"]
        unsafe_impls.extend(dict(row, unit=unit) for row in graph["unsafe_impls"])
        exports.extend(dict(export, unit=unit) for export in graph["reexports"])
        for key, declaration in graph["declarations"].items():
            if key in declarations:
                raise RustExtractionError(f"duplicate declaration {key}")
            declarations[key] = dict(declaration, unit=unit)
        for row in graph["definitions"]:
            key = row.pop("id")
            if key in definitions:
                raise RustExtractionError(f"duplicate definition {key}")
            row["unit"] = unit
            sites = row["boundaries"]
            if len(sites["adapter"] or ()) == 3:
                call = next(c for c in sites["calls"] if c["block"] == sites["adapter"][-1])
                imported = {
                    raw["rustc_args"][int(binding.split(":")[1])].split("=", 1)[-1]
                    for binding in invocations[unit]["imports"]
                    if binding.endswith(":" + call["crate"])
                }
                matches = [rlib for files, rlib in libraries[call["crate"]]
                           if imported.intersection(files)]
                if len(matches) == 1:
                    call["artifact_sha256"] = _file_sha256(Path(matches[0]))
            definitions[key] = row
        # The same symbol may be emitted by several crates. Keep all copies.
        for symbol, row in graph["instances"].items():
            key = unit + ":" + canonical_digest(symbol)
            row["uses"] = sorted(unit + ":" + canonical_digest(s) for s in row["uses"])
            instances[key] = {"unit": unit, "symbol": symbol, **row}

    if any(selected.values()):
        raise RustExtractionError("missing compiler invocation")
    profile_data = {
        "id": profile, "status": "inventoried",
        "command": ["<target>" if x == str(target) else
                    str(manifest.relative_to(root)) if x == str(manifest) else x for x in command],
        "invocations": invocations, "artifacts": sorted(artifacts, key=canonical_digest),
        "unsafe_impls": sorted(unsafe_impls, key=canonical_digest),
        "definitions": definitions, "instances": instances, "providers": providers,
        "reexports": sorted(exports, key=canonical_digest), "declarations": declarations,
    }
    if resolution is not None:
        check_artifacts(resolution, artifacts)
        profile_data["unit_graph"] = resolution
    if dispatch:
        profile_data["dispatch"] = dispatch
    profile_data.update(_summary(profile_data))
    return profile_data


class DependencyGraph:
    """A conservative union of source and emitted-instance dependencies.

    Keep adjacency shared instead of duplicating potentially cyclic subgraphs
    for every public operation. The closure includes all known impls of a trait
    method and still records the open dispatch obligation.
    """

    def __init__(self, profile):
        self.edges = defaultdict(set)
        self.boundaries = defaultdict(set)
        self.roots = set()
        definitions = profile["definitions"]
        instances = profile["instances"]
        impls = defaultdict(set)
        for key, row in definitions.items():
            if row["implements"]:
                impls[row["implements"]].add(key)
            if row["visibility"]:
                self.roots.add(key)
        for trait_item, overrides in impls.items():
            if trait_item in definitions:
                self.edges[trait_item].update(overrides)
        for export in profile["reexports"]:
            key = export["target"]
            self.roots.add(key)
            if key not in definitions:
                self.boundaries[key].add(("reexport", export["name"]))
        for key, row in definitions.items():
            for edge in row["uses"]:
                target = edge["target"]
                if target in definitions:
                    self.edges[key].add(target)
                else:
                    self.boundaries[key].add((edge["kind"], edge["detail"]))
                if target in impls:
                    self.edges[key].update(impls[target])
            for expansion in row["expansion"]:
                provider = expansion["macro"]
                if provider in definitions:
                    self.edges[key].add(provider)
                else:
                    self.boundaries[key].add(("expansion", expansion["kind"]))
        for key, row in instances.items():
            if any(target not in instances for target in row["uses"]):
                raise RustExtractionError(f"missing codegen dependency of {key}")
            self.edges[key].update(row["uses"])
            definition = row["definition"]
            if definition in definitions:
                self.edges[definition].add(key)
                self.edges[key].add(definition)
            else:
                self.boundaries[key].add((row["kind"], row["name"]))

    def closure(self, roots):
        """Return IDs in the transitive graph, including the starting roots."""
        pending = list(roots)
        if not set(pending) <= self.roots:
            raise RustExtractionError("unknown public root")
        seen = set(pending)
        while pending:
            new = self.edges.get(pending.pop(), set()) - seen
            seen.update(new)
            pending.extend(new)
        return seen


def _summary(profile):
    graph = DependencyGraph(profile)
    reached = graph.closure(graph.roots)
    counts = {unit: Counter(dict(
        definitions=0, function_bodies=0, expanded=0, public=0, reachable=0,
        unsupported=0, unproved=0, ready=0, proved=0, instances=0, drop_glue=0,
    )) for unit in profile["invocations"]}
    for key, row in profile["definitions"].items():
        tally = counts[row["unit"]]
        tally["definitions"] += 1
        tally["function_bodies"] += row["kind"] in ("Fn", "AssocFn") and row["stage"] != "declaration"
        tally["expanded"] += bool(row["expansion"])
        tally["public"] += key in graph.roots
        tally["reachable"] += key in reached
        tally["ready"] += row["annotation"] is not None
        outcome = "unsupported" if row["lowering_error"] else "unproved"
        if row["outcome"] != outcome:
            raise RustExtractionError("an inventory cannot assert a proof outcome")
        tally[outcome] += 1
    for row in profile["instances"].values():
        tally = counts[row["unit"]]
        tally["instances"] += 1
        tally["drop_glue"] += row["kind"] == "drop-glue"
    return {
        "counts": counts, "roots": sorted(graph.roots),
        "reachable_nodes": len(reached),
        "reachable_boundaries": sum(len(graph.boundaries.get(k, ())) for k in reached),
        "edges": sum(map(len, graph.edges.values())),
    }


def inventory_workspace(manifest_path, *, packages, features=(), no_default_features=False, dispatch=False,
                        cleanup_observers=None):
    """Run clean dev and release builds. Missing inputs are fatal."""
    return _inventory(manifest_path, packages, features, no_default_features, dispatch, ("dev", "release"),
                      cleanup_observers=cleanup_observers)


def _inventory(manifest_path, packages, features, no_default_features, dispatch, requested, *,
               exit_roots=(), cleanup_observers=None, incremental=False, unit_graph=False, prime_incremental=True,
               scalar_roots=(), link=None):
    features = sorted(set(features))
    manifest = Path(manifest_path).resolve(strict=True)
    metadata = _cargo_metadata(manifest, PINNED_NIGHTLY)
    root = Path(metadata["workspace_root"])
    targets = _targets(metadata, packages)
    binary, info = ensure_driver_built()
    env = _verify_driver_toolchain_match(binary, info)
    env["RUSTC_WRAPPER"] = str(binary)
    env["CPP_CONTRACTS_RUST_EXIT_ROOTS"] = "\n".join(sorted(exit_roots))
    if cleanup_observers is None:
        env.pop("CPP_CONTRACTS_RUST_CLEANUP", None)
    else:
        env["CPP_CONTRACTS_RUST_CLEANUP"] = "\n".join(sorted(cleanup_observers))
    if dispatch:
        env["CPP_CONTRACTS_RUST_DISPATCH"] = "1"
    else:
        env.pop("CPP_CONTRACTS_RUST_DISPATCH", None)
    revision, dirty = _git_state(root)
    lock = root / "Cargo.lock"
    inputs = {Path(t["manifest"]) for t in targets.values()} | {root / "Cargo.toml", lock}
    digests = {str(f.relative_to(root)): _file_sha256(f) for f in inputs}
    frontend = rust_frontend_identity(binary)
    profiles = []
    # Some rmeta files embed build paths. Use a stable path and insist on a
    # fresh directory we created ourselves, even for sequential clean replay.
    build = root / "build"
    if build.resolve() != build:
        raise RustExtractionError("workspace build directory redirects through a symlink")
    # A feature alias can spell the same compilation differently. Keep even
    # embedded target paths fixed for the independently rebuilt requests.
    work = build / (".coverage-" + canonical_digest(targets))
    for profile in requested:
        work.mkdir(parents=True)
        try:
            profiles.append(_build(root, manifest, targets, profile, features,
                                   not no_default_features, env, info, frontend, work, incremental,
                                   unit_graph, prime_incremental, scalar_roots))
            if link is not None:
                # Give the linker this exact build, before the private target
                # goes away. Never recover its libraries by searching a cache.
                link(profiles[-1], work / "target")
        finally:
            shutil.rmtree(work)
    if (revision, dirty) != _git_state(root) or any(
            _file_sha256(root / f) != digest for f, digest in digests.items()):
        raise RustExtractionError("Cargo inputs changed during coverage extraction")
    for target in targets.values():
        target["manifest"] = str(Path(target["manifest"]).relative_to(root))
    result = {
        "kind": "rust-workspace-coverage", "schema_version": 1,
        "source_revision": revision, "source_dirty": dirty, "cargo_inputs": digests,
        "compiler": info["raw_version"], "frontend": frontend,
        "packages": targets, "profiles": profiles, "whole_driver": "unproved",
        "unexamined": {
            "features": {
                "domain": "powerset",
                "axes": sorted(t["package"] + "/" + f for t in targets.values() for f in t["feature_map"]),
                "default_switch": [True, False],
                "except": {"requested": features, "default_switch": not no_default_features},
            },
            "targets": "all other targets", "profiles": "all other profiles",
            "counts": None,
        },
    }
    result["fingerprint"] = canonical_digest(result)
    return result


def validate_coverage(report, *, replay=None):
    """Check retained structure and, when supplied, an independent rebuild."""
    if report["kind"] != "rust-workspace-coverage" or report["schema_version"] != 1:
        raise RustExtractionError("expected Rust workspace coverage")
    if report["whole_driver"] != "unproved":
        raise RustExtractionError("a coverage inventory cannot establish whole-driver success")
    if [p["id"] for p in report["profiles"]] != ["dev", "release"]:
        raise RustExtractionError("missing coverage build")
    for profile in report["profiles"]:
        invocations = Counter((i["crate_name"], tuple(i["features"])) for i in profile["invocations"].values())
        artifacts = Counter((a["crate"], tuple(a["features"])) for a in profile["artifacts"] if a["selected"])
        if (not invocations or invocations != artifacts
                or {name for name, _ in invocations} != set(report["packages"])):
            raise RustExtractionError("missing compiler invocation")
        for key, value in _summary(profile).items():
            if profile[key] != value:
                raise RustExtractionError(f"inconsistent coverage {key}")
    fingerprint = canonical_digest({k: v for k, v in report.items() if k != "fingerprint"})
    if fingerprint != report["fingerprint"]:
        raise RustExtractionError("coverage fingerprint mismatch")
    if replay is not None and replay != report:
        raise RustExtractionError("coverage differs from the clean compiler replay")
