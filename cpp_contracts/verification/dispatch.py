"""Prove one scalar law for every possible concrete target of each selected call."""

import json
from pathlib import Path
import subprocess

from ..rust_frontend.dispatch import derive_dispatch
from ..rust_frontend.extract import RustToolError
from ..shared import scalar
from ..shared.schema import canonical_digest
from . import trace, transfer
from .check import VerificationError, file_hash


def _obligation(lines, goals, index, site):
    models = site["models"]
    if not models:
        return  # Only an explicit external boundary may have no concrete bodies.
    labels = [f"impl{index}_{i}" for i in range(len(models))]
    domain = f"Target{index}"
    program = f"program{index}"
    lines.extend([f"pub data {domain} : Type 0 where", f"  {' '.join(labels)} : {domain}",
                  f"abbrev pub {program} : {domain} → Code"])
    for label, model in zip(labels, models):
        code = scalar.SharedSerialize(model).code(model["body"])
        lines.append(f"{program} {label} = {code}")

    # All targets were checked against precisely this call signature and law.
    unit = models[0]
    names = {p["name"]: f"p{i}" for i, p in enumerate(unit["parameters"])}
    if unit["contract"]["raw_clauses"]["requires"]:
        values = dict(zip(names, map(str, site["witness"])))
        witness = scalar._contract_boolean(unit, "requires", values, "0")
        goal = f"inhabited{index}"
        goals[goal] = f"({witness}) ≡ true"
        lines.extend([f"pub {goal} : {goals[goal]}", f"{goal} = grind"])
    pre = scalar._contract_boolean(unit, "requires", names, "0")
    post = scalar._contract_boolean(unit, "ensures", names, "result")
    env = "0"
    for i, name in reversed(list(enumerate(names.values()))):
        env = f"cond (eqb index {i}) {name} ({env})"
    binders = [f"(target : {domain})", *(f"({p} : ℕ)" for p in names.values())]
    ranges = [f"{p} < {n}" for p, n in zip(names.values(), scalar._parameter_limits(unit))]
    args = f"({program} target) (λ index. {env})"
    conclusion = f"(let result : ℕ = run {args} in (succeeds {args}) && ({post})) ≡ true"
    goal = f"allTargets{index}"
    goals[goal] = " → ".join([*binders, *ranges, f"({pre}) ≡ true", conclusion])
    lines.append(f"pub {goal} : {goals[goal]}")
    params = " ".join([*names.values(), *(f"h{i}" for i in range(len(ranges) + 1))])
    for label in labels:
        lines.append(f"{goal} {label} {params} = grind")


def _generate(spec, theorem):
    lines = ["pub mod Scalar", scalar.SCALAR_IMPORTS,
             scalar.SCALAR_RULES.replace("from Scalar use", "from dispatch.Scalar use")]
    goals = {}
    for index, site in enumerate(spec["sites"]):
        _obligation(lines, goals, index, site)
    if not goals:
        raise ValueError("no concrete targets to prove")
    return trace.render_certificate(lines, goals, theorem)


def _binding(spec, lock, tools):
    return {
        "plan": canonical_digest(spec), "lock": file_hash(lock),
        "scalar": scalar.shared_scalar_identity(),
        "implementation": {p.name: file_hash(p) for p in (
            Path(__file__), Path(transfer.__file__), Path(trace.__file__), Path(__file__).with_name("check.py"))},
        "tools": transfer._identity(lock, tools),
    }


def verify_dispatch(manifest_path, toolchain_lock, output, tools, *, expected=None, **selection):
    """Check only the selected calls. Never trust supplied proof or source evidence.

    Pass a retained spec.json as expected for strict replay. The effective
    contracts, packages and optional external assumptions come from selection.
    """
    root = Path(output).resolve()
    root.mkdir(parents=True, exist_ok=False)
    report = {
        "kind": "rust-dispatch", "schema_version": 1, "status": "unsupported", "passed": False,
        "source_correspondence": "unproved", "temporal_validity": "not-claimed",
        "rattle_correspondence": "not-run", "kernels": {},
    }
    try:
        spec = derive_dispatch(manifest_path, **selection)
        (root / "spec.json").write_text(json.dumps(spec, indent=2) + "\n")
        if expected is not None and canonical_digest(expected) != canonical_digest(spec):
            raise trace.TransferFailure("correspondence", "dispatch plan differs from fresh rustc evidence")
        blockers = [*spec["blockers"], *(f"{s['id']}: {b}" for s in spec["sites"] for b in s["blockers"])]
        if blockers:
            raise ValueError("\n".join(blockers))
        report["external"] = spec["external"]
        lock = Path(toolchain_lock)
        binding = _binding(spec, lock, tools)
        fingerprint = canonical_digest(binding)
        theorem = "checked_" + fingerprint
        report.update(fingerprint=fingerprint, binding=binding, theorem="dispatch." + theorem)
        source = _generate(spec, theorem)
        transfer.check_certificate(report, root, tools, theorem, source, project="dispatch",
                                   modules=[scalar.SCALAR_ANTT_PATH])
        replay = derive_dispatch(manifest_path, **selection)
        if (canonical_digest(_binding(replay, lock, tools)) != fingerprint
                or report["generated"] != transfer._snapshot(root)
                or any(file_hash(c["log"]) != c["log_sha256"]
                       for c in [report["elaboration"], *report["kernels"].values()])):
            raise trace.TransferFailure("freshness", "source, tools or proof receipts changed")
        report.update(
            status="conditional" if spec["external"] else "checked", passed=not spec["external"],
            source_correspondence="replayed",
            concrete_claims={s["id"]: {
                "theorem": f"dispatch.allTargets{i}",
                "models": [m["unit_fingerprint"] for m in s["models"]],
            } for i, s in enumerate(spec["sites"]) if s["models"]},
        )
    except trace.TransferFailure as exc:
        report.update(status="unproved", stage=exc.stage, reason=str(exc))
    except (VerificationError, RustToolError, OSError, subprocess.SubprocessError) as exc:
        report.update(status="tool-error", reason=str(exc))
    except (KeyError, TypeError, ValueError, RecursionError) as exc:
        report.update(reason=str(exc))
    (root / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    return report
