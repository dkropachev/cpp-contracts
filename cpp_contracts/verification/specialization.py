"""Conditional specialization and exact shim forwarding, in both kernels."""

import json
from pathlib import Path

from ..rust_frontend import specialization
from ..shared.schema import canonical_digest
from . import trace, transfer
from .check import VerificationError, file_hash

RULES = Path(__file__).with_name("Specialization.antt")


def _vector(values):
    term = "empty"
    for val in reversed(values):
        term = f"(push {val} {term})"
    return term


def _generate(plan, theorem):
    lines = ["""pub mod Specialization
from Prim.Native.Nat use ℕ
from std.Bool use Bool, true, false
from std.Path use ◌≡◌, refl
from specialization.Specialization use Transfer, specialize, Args, empty, push, gather
from specialization.Specialization use Trace, direct, dropped, normal, unwind, abort, finish, propagate, release"""]
    results = {"specialize": "Transfer"}
    # One universally quantified argument equation per forwarding layout.
    # Every member has an independently checked target and exit relation.
    layouts = sorted({tuple(row["positions"]) for row in plan["shims"].values() if row.get("rule")})
    for positions in layouts:
        if not all(type(i) is int and i >= 0 for i in positions):
            raise VerificationError("invalid argument index")
        name = f"forward{len(positions)}"
        if name in results:
            raise VerificationError("ambiguous forwarding layout")
        actual = _vector(positions)
        wanted = _vector([f"(env {i})" for i in range(len(positions))])
        results[name] = (f"(target : ℕ) → (run : ℕ → Args → Trace) → (env : ℕ → ℕ) → "
                         f"run target (gather env {actual}) ≡ run target {wanted}")
        lines += [f"pub {name} : {results[name]}", f"{name} target run env = refl"]
    for policy, cases in (
        ("propagate", ("direct (normal x)", "direct (normal x)", "direct unwind", "direct unwind")),
        ("release", ("dropped (normal x)", "dropped unwind", "dropped unwind", "dropped abort")),
    ):
        for index, (out, expected) in enumerate(zip(
                ("(normal x)", "(normal x)", "unwind", "unwind", "abort", "abort"),
                (*cases, "direct abort", "direct abort"), strict=True)):
            name = policy + str(index)
            flag = ("true", "false")[index % 2]
            arg = "(x : ℕ) → " if index < 2 else ""
            results[name] = f"{arg}finish {policy} {flag} {out} ≡ {expected}"
            lines += [f"pub {name} : {results[name]}", name + (" x" if arg else "") + " = refl"]
    return trace.render_certificate(lines, results, theorem)


def verify_specializations(profile, toolchain_lock, output, tools, *, expected=None):
    """Certify the transfer rules for a single independently replayed Cargo profile."""
    root = Path(output).resolve()
    root.mkdir(parents=True, exist_ok=False)
    lock = Path(toolchain_lock)
    plan = specialization.specialization_plan(profile, expected=expected)

    def binding():
        files = (RULES, Path(__file__), Path(specialization.__file__), Path(transfer.__file__),
                 Path(trace.__file__), RULES.with_name("check.py"))
        return dict(plan=canonical_digest(plan), lock=file_hash(lock), tools=transfer._identity(lock, tools),
                    implementation={str(p.relative_to(RULES.parents[1])): file_hash(p) for p in files})

    inputs = binding()
    theorem = "checked_" + canonical_digest(inputs)
    report = dict(kind="rust-specialization", binding=inputs, kernels={}, theorem="specialization." + theorem,
                  source_correspondence="relative to supplied compiler profile",
                  assumptions=["Authentic rustc codegen partition, trait solver and normalized MIR.",
                               "The definition satisfies its law for every admitted substitution.",
                               "Valid values and receivers. Each target and destructor obeys its own contract."],
                  functional_laws="unproved", machine_code="unproved")
    (root / "spec.json").write_text(json.dumps(plan, sort_keys=True) + "\n")
    transfer.check_certificate(report, root, tools, theorem, _generate(plan, theorem),
                               project="specialization", modules=[RULES])
    if inputs != binding() or plan["compiler"] != canonical_digest(profile):
        raise VerificationError("specialization proof inputs changed")
    transfer.check_certificate_freshness(report, root)
    (root / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    return report
