"""Replay exceptional descent and resource discharge in both AnTT kernels."""

import json
from pathlib import Path

from ..rust_frontend import cleanup, frame, progress, suspension
from ..shared.schema import canonical_digest
from . import trace, transfer
from .check import VerificationError, file_hash


RULES = Path(__file__).with_name("Cleanup.antt")


def _fields(values):
    term = "nil"
    for value in reversed(values):
        if isinstance(value, str):
            if value[0] not in "sc" or not value[1:].isdecimal():
                raise VerificationError("expected saved field or capture")
            value = 2 * int(value[1:]) + (value[0] == "s")
        if type(value) is not int or value < 0:
            raise VerificationError("expected field or rank")
        term = f"(add {value} {term})"
    return term


def _certificate(plan, theorem):
    lines = ["""pub mod Cleanup
from std.Bool use true
from std.Path use ◌≡◌, refl
from cleanup.Cleanup use nil, add, abort, normal, resume, branch, step, rooted, ordered, drain"""]
    checks, names = {}, {}

    def require(expression):
        # Share equal reductions, but bind each application to its own
        # compiler identity and precise block paths in the checked plan.
        return checks.setdefault(expression, "law" + str(len(checks)))

    for i, (kind, rank, children) in enumerate(plan["routes"]):
        exit_ = kind if kind in ("abort", "resume", "normal") else "branch"
        names[f"route.{i}"] = require(f"step {exit_} {rank} {_fields(children)}")
    for kind in ("frames", "glue"):
        for key, row in plan[kind].items():
            if "claim" not in row:
                continue
            claim = row["claim"]
            for name, state in claim.get("states", {"struct": claim}).items():
                used = []
                if kind == "frames":
                    values = state["values"]
                    roots = [root for value in values.values() for root, _ in value["loans"]]
                    used.append(require(f"rooted {_fields(roots)} {_fields(sorted(values))}"))
                held = _fields(state["owned"])
                for _, dropped, end in state["paths"]:
                    exit_ = {"return": "normal", "resume": "resume", "abort": "abort"}[end]
                    reduction = "ordered" if kind == "glue" else "drain"
                    used.append(require(f"{reduction} {held} {_fields(dropped)} {exit_}"))
                names[f"{key}.{name}"] = used
    if not checks:
        raise VerificationError("no cleanup obligations")
    groups = {}
    items = list(checks.items())
    for start in range(0, len(items), 24):
        members = {}
        for expression, name in items[start:start + 24]:
            sig = expression + " ≡ true"
            lines.extend([f"pub {name} : {sig}", name + " = refl"])
            members[name] = sig
        types = " →\n    ".join(f"({sig})" for sig in members.values())
        group = f"Group{start}"
        lines.extend([f"pub data {group} : Type 0 where", f"  build{start} : {types} → {group}",
                      f"pub group{start} : {group}", f"group{start} = build{start} " + " ".join(members)])
        groups[f"group{start}"] = group
    return trace.render_certificate(lines, groups, theorem), names


def verify_cleanup(profile, toolchain_lock, output, tools):
    """The caller verifies that the supplied compiler inventory matches a clean build."""
    root = Path(output).resolve()
    root.mkdir(parents=True, exist_ok=False)
    lock = Path(toolchain_lock)
    plan = cleanup.cleanup_plan(profile)

    def binding(current):
        paths = [RULES, Path(__file__), RULES.with_name("check.py"),
                 *(Path(m.__file__) for m in (cleanup, frame, progress, suspension, trace, transfer))]
        return dict(plan=canonical_digest(current), lock=file_hash(lock), tools=transfer._identity(lock, tools),
                    implementation={str(p.relative_to(RULES.parents[1])): file_hash(p) for p in paths})

    inputs = binding(plan)
    theorem = "checked_" + canonical_digest(inputs)
    source, names = _certificate(plan, theorem)
    report = dict(kind="rust-cleanup", binding=inputs, kernels={}, theorem="cleanup." + theorem, claims=names,
                  source_correspondence="relative to supplied compiler profile",
                  assumptions=["Valid rustc layouts and discriminants. Serialized polls and final destruction.",
                               "Moved arguments pass to callees. Child polls cannot retain the temporary pin.",
                               "Drops consume their field on entry. Process abort has no cleanup guarantee."],
                  service=["Synchronous calls and drops return or unwind."],
                  panic_freedom="unproved", external_effects="unproved")
    (root / "spec.json").write_text(json.dumps(plan, sort_keys=True) + "\n")
    transfer.check_certificate(report, root, tools, theorem, source, project="cleanup", modules=[RULES])
    if inputs != binding(cleanup.cleanup_plan(profile)):
        raise VerificationError("cleanup inputs changed")
    transfer.check_certificate_freshness(report, root)
    (root / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    return report
