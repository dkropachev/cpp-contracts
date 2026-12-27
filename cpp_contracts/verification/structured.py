"""Kernel certificates for typed transfers relative to a compiler inventory."""

import json
from pathlib import Path

from ..rust_frontend import structured
from ..shared.schema import canonical_digest
from . import trace, transfer
from .check import VerificationError, file_hash


RULES = Path(__file__).with_name("Structured.antt")


def _nat(n):
    if type(n) is not int or n < 0:
        raise VerificationError("expected a natural number")
    return str(n)


def _cells(values):
    result = "empty"
    for value in reversed(values):
        result = f"(push {value} {result})"
    return result


def _outcome(expr, tags, *, observed):
    name, *args = expr
    if name == "None":
        return "absent"
    if name == "Ok":
        variant, *args = args[0]
        tag = _nat(tags[variant])
        if not args:
            return f"(success {tag} empty)"
    kind, source, field = args[0] if name in {"Ok", "Err", "Some"} else expr
    value = f"(env {_nat(source)} {_nat(field)})"
    if name == "Ok":
        result = f"(success {tag} (push {value} empty))"
    else:
        mode = {"Err": "failure", "Some": "borrowed" if kind == "borrow" else "some", "payload": "inner"}[name]
        result = f"({mode} {value})"
    return f"(downcast active {_nat(source)} {result})" if observed else result


def _match(lines, name, proof):
    # One arm equation for each declared tag, including all cases sharing
    # the otherwise edge. Dispatch on the actual MIR switch table.
    targets = {}
    for arm in proof["arms"]:
        expr = _outcome(arm["actual"], proof["success_tags"], observed=True)
        if targets.setdefault(arm["target"], expr) != expr:
            raise VerificationError("ambiguous switch target")
    run = "run_" + name
    body = targets.get(proof["otherwise"], "invalid")
    for case in reversed(proof["cases"]):
        body = f"(cond (eqb active {_nat(case['value'])}) {targets[case['target']]} {body})"
    lines.extend([f"abbrev {run} : ℕ → (ℕ → ℕ → ℕ) → Value", f"{run} active env = {body}"])
    equations = []
    for arm in proof["arms"]:
        expected = _outcome(arm["expected"], proof["success_tags"], observed=False)
        equations.append(f"({run} {_nat(arm['tag'])} env ≡ {expected})")
    term = "refl" if len(equations) == 1 else "(" + ", ".join(["refl"] * len(equations)) + ")"
    return "(env : ℕ → ℕ → ℕ) → " + " × ".join(equations), " env = " + term


def _claim(lines, name, proof):
    kind = proof["kind"]
    if kind == "constructor":
        actual, declared = proof["actual"], proof["declared"]
        moves = _cells([_nat(n) for n in proof["moves"]])
        fields = _cells([f"(env {i + 1})" for i in range(len(proof["fields"]))])
        left = f"build env {_nat(actual['index'])} {_nat(actual['tag'] or 0)} {moves}"
        right = f"packed {_nat(declared['index'])} {_nat(declared['tag'] or 0)} {fields}"
        return f"(env : ℕ → ℕ) → {left} ≡ {right}", " env = refl"
    if kind in {"integer", "field", "discriminant"}:
        def constant(bits):
            value = _nat(bits)
            if kind == "field":
                return f"packed 0 0 (push {value} empty)"
            return ("integer " if kind == "integer" else "variant ") + value
        return constant(proof["actual"]) + " ≡ " + constant(proof["bits"]), " = refl"
    return _match(lines, name, proof)


def theorem_name(profile, invocations, key, claim):
    return "structured.transfer_" + canonical_digest([profile, invocations, key, claim])


def _generate(plan, theorem):
    lines = ["""pub mod Structured
from Prim.Native.Nat use ℕ
from native.Bool use eqb
from std.Bool use cond
from std.Path use ◌≡◌, refl
from structured.Structured use Value, empty, push, packed, integer, variant, inner, some, borrowed, failure, success, absent, invalid, build, downcast"""]
    names, groups = {}, {}
    items = list(plan["claims"].items())
    # Keep the constructor arity of every certificate bounded even in a
    # production profile containing hundreds of field transfers.
    for start in range(0, len(items), 24):
        members = {}
        for key, claim in items[start:start + 24]:
            names[key] = theorem_name(plan["profile"], plan["invocations"], key, claim)
            name = names[key].removeprefix("structured.")
            signature, term = _claim(lines, name, claim["proof"])
            lines.extend([f"pub {name} : {signature}", name + term])
            members[name] = signature
        group = f"Group{start}"
        types = " →\n    ".join(f"({sig})" for sig in members.values())
        lines.extend([f"pub data {group} : Type 0 where", f"  bundle{start} : {types} → {group}",
                      f"pub group{start} : {group}", f"group{start} = bundle{start} " + " ".join(members)])
        groups[f"group{start}"] = group
    return trace.render_certificate(lines, groups, theorem), names


def verify_structured(profile, laws, toolchain_lock, output, tools):
    """Prove transfers for the supplied profile. The caller owns clean compiler replay."""
    root = Path(output).resolve()
    root.mkdir(parents=True, exist_ok=False)
    lock = Path(toolchain_lock)
    plan = structured.structured_plan(profile, laws)

    def binding(current):
        return dict(plan=canonical_digest(current), lock=file_hash(lock), tools=transfer._identity(lock, tools),
                    implementation={str(p.relative_to(RULES.parents[1])): file_hash(p) for p in (
                        RULES, Path(__file__), Path(structured.__file__), Path(transfer.__file__),
                        Path(trace.__file__), RULES.with_name("check.py"))})

    inputs = binding(plan)
    theorem = "checked_" + canonical_digest(inputs)
    source, names = _generate(plan, theorem)
    report = dict(kind="rust-structured-transfer", binding=inputs, kernels={}, theorem="structured." + theorem,
                  claims=names, source_correspondence="relative to supplied compiler profile",
                  assumptions=["Authentic rustc receipts, declared types and evaluated constant operands.",
                               "Well-typed initialized inputs, valid discriminants and live shared references."],
                  emitted_instances="unproved")
    (root / "spec.json").write_text(json.dumps(plan, sort_keys=True, indent=2) + "\n")
    transfer.check_certificate(report, root, tools, theorem, source, project="structured", modules=[RULES])
    if inputs != binding(structured.structured_plan(profile, laws)):
        raise VerificationError("structured proof inputs changed")
    transfer.check_certificate_freshness(report, root)
    (root / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    return report
