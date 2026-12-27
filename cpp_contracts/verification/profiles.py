"""Check the same requested exit laws in two independent Cargo library builds."""

from collections import defaultdict
import json
from pathlib import Path
import subprocess

from ..rust_frontend import coverage
from ..rust_frontend.exits import _derive, _validate_contracts
from ..shared.schema import canonical_digest
from . import exits, transfer
from .check import file_hash

PROFILES = ("dev", "release")


def _check_configuration(profile, packages, incremental):
    dev = profile["id"] == "dev"
    primary = set()
    for unit, inv in profile["invocations"].items():
        crate = inv["crate_name"]
        debug = inv["opt_level"] == "No"
        # Cargo can also compile an unoptimized host copy of a release proc macro.
        if debug == dev:
            primary.add(unit)
        elif dev or "proc-macro" not in packages[crate]["kind"]:
            raise ValueError(f"unexpected optimization level for {unit}")
        if (inv["target_triple"] != "x86_64-unknown-linux-gnu" or inv["pointer_width"] != 64
                or inv["panic"] != "unwind" or inv["debug_assertions"] != dev
                or inv["overflow_checks"] != dev or inv["opt_level"] not in ("No", "Aggressive")
                or (["debug_assertions", None] in inv["cfg"]) != dev
                or (["overflow_checks", None] in inv["cfg"]) != dev
                or ["panic", "unwind"] not in inv["cfg"]
                or any(arg.startswith("incremental=") for arg in inv["rustc_args"]) != incremental):
            raise ValueError(f"unexpected compiler configuration for {unit}")
    if {profile["invocations"][unit]["crate_name"] for unit in primary} != packages.keys():
        raise ValueError("missing primary compiler invocation")
    return primary


def _capture(manifest, packages, contracts, profile, incremental, root, summary, shared, features, defaults):
    _validate_contracts(contracts, "unwind")
    inventory = coverage._inventory(manifest, packages, features, not defaults, False, (profile,),
                                    exit_roots=contracts, incremental=incremental, unit_graph=True)
    build, = inventory.pop("profiles")
    inventory.pop("fingerprint")
    inventory.update(kind="rust-profile-manifest", profile=build, incremental=incremental,
                     cargo=subprocess.check_output(["cargo", "+" + coverage.PINNED_NIGHTLY,
                                                    "--version", "--verbose"], text=True))
    fingerprint = canonical_digest(inventory)
    if not summary:
        (root / "manifest.json").write_text(json.dumps(inventory, sort_keys=True) + "\n")
        summary.update(manifest=fingerprint, counts=build["counts"],
                       reachable_boundaries=build["reachable_boundaries"])
    primary = _check_configuration(build, inventory["packages"], incremental)
    # A cfg-gated module might be unique to one profile. Every shared file
    # and workspace input must agree across all four observations.
    inputs = {k: v for k, v in inventory.items() if k != "profile"}
    for inv in build["invocations"].values():
        for path, digest in inv["inputs"].items():
            if path.startswith("<workspace>/") and shared.setdefault(path, digest) != digest:
                raise ValueError(f"source changed between profile builds: {path}")
    if shared.setdefault("workspace", inputs) != inputs:
        raise ValueError("workspace or toolchain changed between profile builds")

    definitions = defaultdict(list)
    for key, row in build["definitions"].items():
        if row["unit"] in primary and row["name"] in contracts:
            definitions[row["name"]].append((key, row))
    claims, gaps = {}, {}
    for name, law in sorted(contracts.items()):
        matches = definitions[name]
        if len(matches) != 1:
            gaps[name] = "absent" if not matches else "ambiguous"
            continue
        key, row = matches[0]
        graph = row.get("exits")
        if not graph:
            gaps[name] = "unsupported MIR exit graph"
            continue
        if not graph["unwinds"]:
            raise ValueError("compiler panic strategy differs from MIR")
        try:
            claims[name] = {
                "source": key, "unit": row["unit"], "law": law, "graph": graph,
                **_derive(graph, 64, law),
            }
        except (KeyError, IndexError, TypeError, ValueError, RecursionError) as exc:
            gaps[name] = str(exc)
    summary.setdefault("gaps", gaps)
    return {"profile": profile, "manifest": fingerprint, "adapter": file_hash(Path(__file__)),
            "requested": contracts, "claims": claims, "gaps": gaps}


def verify_profiles(manifest_path, toolchain_lock, output, tools, *, packages, contracts,
                    incremental=False, refute=False, features=(), no_default_features=False):
    """Prove selected claims, re-extracting each locked build after checking both kernels."""
    root = Path(output).resolve()
    root.mkdir(parents=True, exist_ok=False)
    profiles, shared = {}, {}
    features = tuple(sorted(set(features)))
    for profile in PROFILES:
        summary = profiles[profile] = {}
        folder = root / profile

        def derive():
            return _capture(manifest_path, packages, contracts, profile, incremental, folder, summary, shared,
                            features, not no_default_features)

        proof = exits._verify(derive, toolchain_lock, folder, tools, None, refute)
        if proof["passed"]:
            try:
                summary["evidence"] = _evidence(folder, proof)
            except (OSError, ValueError, KeyError, TypeError, IndexError) as exc:
                proof.update(status="tool-error", passed=False, reason=f"profile evidence: {exc}")
                proof.pop("claims", None)
                (folder / "report.json").write_text(json.dumps(proof, indent=2) + "\n")
        status = "unproved" if proof["passed"] and summary["gaps"] else proof["status"]
        summary.update(status=status, source_correspondence=proof["source_correspondence"],
                       claims=proof.get("claims", {}), theorem=proof.get("theorem"))
        if "reason" in proof:
            summary["reason"] = proof["reason"]
    passed = all(p["status"] == "checked" for p in profiles.values())
    result = {"kind": "rust-profile-pair", "schema_version": 1, "profiles": profiles,
              "passed": passed, "incremental": incremental, "whole_driver": "unproved",
              "executable_preservation": "not-claimed"}
    (root / "pair.json").write_text(json.dumps(result, indent=2) + "\n")
    return result


def _evidence(folder, proof):
    """Check local files and remove run paths and variable log timings for replay."""
    if (not proof["passed"] or proof["source_correspondence"] != "replayed"
            or set(proof["kernels"]) != {"new", "proved"}
            or proof["generated"] != transfer._snapshot(folder)):
        raise ValueError("incomplete profile evidence")
    receipts = {"antt": proof["elaboration"], **proof["kernels"]}
    for name, receipt in receipts.items():
        log = folder / f"{name}.log"
        if (receipt["status"] != "checked" or receipt["exit_code"] != 0
                or Path(receipt["log"]) != log or Path(receipt["cwd"]) != folder
                or receipt["log_sha256"] != file_hash(log)):
            raise ValueError(f"missing or stale {name} receipt")
        if name != "antt":
            theorem = proof["theorem"] + "_" + name
            if receipt["theorem"] != theorem:
                raise ValueError(f"wrong {name} kernel theorem")
            transfer.check_kernel_log(log, name, theorem, "exits")
    stable = {k: v for k, v in proof.items() if k not in ("kernels", "elaboration")}
    stable["commands"] = {k: [arg.replace(str(folder), "<proof>") for arg in r["command"]]
                          for k, r in receipts.items()}
    return canonical_digest(stable)


def validate_profiles(output, *, replay):
    """Compare retained evidence with the result of a fresh successful verify_profiles run."""
    root = Path(output).resolve()
    try:
        retained = json.loads((root / "pair.json").read_text())
        if (not replay["passed"] or replay["whole_driver"] != "unproved"
                or set(replay["profiles"]) != set(PROFILES)
                or canonical_digest(retained) != canonical_digest(replay)):
            raise ValueError("profile pair differs from successful replay")
        for name in PROFILES:
            folder = root / name
            summary = replay["profiles"][name]
            manifest = json.loads((folder / "manifest.json").read_text())
            proof = json.loads((folder / "report.json").read_text())
            if (manifest["profile"]["id"] != name or canonical_digest(manifest) != summary["manifest"]
                    or _evidence(folder, proof) != summary["evidence"]):
                raise ValueError(f"{name} evidence differs from replay")
    except (OSError, KeyError, TypeError, IndexError) as exc:
        raise ValueError(f"incomplete profile evidence: {exc}") from exc
