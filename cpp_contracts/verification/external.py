"""Replay conditional Rust call rules with the exact MIR operands in both kernels."""

import json
from pathlib import Path

from ..rust_frontend import external
from ..shared.schema import canonical_digest
from . import trace, transfer
from .check import VerificationError, file_hash

RULES = Path(__file__).with_name("External.antt")


def _generate(plan, theorem):
    lines = ["""pub mod External
from Prim.Native.Nat use ℕ
from std.Path use ◌≡◌, ap
from external.External use Value, word, empty, pair, build, Run, returns, advanced, resume"""]
    tags, rules = {}, {}

    def term(value, args):
        if type(value) is int:
            return args[value]
        if "arg" in value:
            return args[value["arg"]]
        values = [term(child, args) for child in value["args"]]
        if "call" in value:
            return "(" + " ".join([rule(value["call"]), *values]) + ")"
        tag = tags.setdefault((value["type"], value["op"]), len(tags))
        fields = "empty"
        for child in reversed(values):
            fields = f"(pair {child} {fields})"
        return f"(build {tag} {fields})"

    def rule(key):
        if key not in rules:
            law = plan["assumptions"][key]
            args = [f"x{i}" for i in range(len(law["inputs"]))]
            expression = term(law["expression"], args)
            name = "provider" + str(len(rules))
            rules[key] = name
            lines.extend([f"abbrev {name} : " + " → ".join(["Value"] * (len(args) + 1)),
                          " ".join([name, *args]) + " = " + expression])
        return rules[key]

    def operand(arg):
        mode, value = arg["value"].split()
        if mode == "const":
            return f"(word {int(value.removesuffix('_u64'))})"
        return f"(env {int(value[1:])})"

    # Equal call equations may share one theorem. Each original caller and
    # site still has a separate premise set and compiler digest in the plan.
    names, equations = {}, {}
    for key, claim in sorted(plan["claims"].items()):
        site = claim["site"]["external"]
        args = [operand(op) for op in site["inputs"]]
        expression = " ".join([rule(claim["summary"]), *args])
        expected = term(claim["expected"], args)
        pc, dst = site["normal"], int(site["destination"][1:])
        signature = (f"(env : ℕ → Value) → (frame work : ℕ) → (r : Run) → "
                     f"r ≡ returns frame work ({expression}) → "
                     f"resume {pc} {dst} r ≡ advanced {pc} {dst} frame work {expected}")
        name = "site_" + canonical_digest([theorem, signature])
        names[key] = "external." + name
        if name not in equations:
            lines.extend([f"pub {name} : {signature}", f"{name} env frame work r p = ap (resume {pc} {dst}) p"])
            equations[name] = signature
    groups = {}
    for i in range(0, len(equations), 16):
        batch = list(equations)[i:i + 16]
        types = " →\n    ".join(f"({equations[k]})" for k in batch)
        lines.extend([f"pub data Group{i} : Type 0 where", f"  pack{i} : {types} → Group{i}",
                      f"pub group{i} : Group{i}", f"group{i} = pack{i} " + " ".join(batch)])
        groups[f"group{i}"] = f"Group{i}"
    return trace.render_certificate(lines, groups, theorem), names


def verify_external(profile, requirements, summaries, toolchain_lock, output, tools):
    """No implementation verdict. Every provider law remains an explicit premise."""
    root = Path(output).resolve()
    root.mkdir(parents=True, exist_ok=False)
    lock = Path(toolchain_lock)

    def binding(plan):
        return dict(plan=canonical_digest(plan), lock=file_hash(lock), tools=transfer._identity(lock, tools),
                    implementation={str(p.relative_to(RULES.parents[1])): file_hash(p) for p in (
                        RULES, Path(__file__), Path(external.__file__), Path(transfer.__file__),
                        Path(trace.__file__), RULES.with_name("check.py"))})

    plan = external.external_plan(profile, requirements, summaries)
    inputs = binding(plan)
    theorem = "checked_" + canonical_digest(inputs)
    source, names = _generate(plan, theorem)
    report = dict(kind="rust-external-calls", binding=inputs, kernels={}, theorem="external." + theorem,
                  claims=names, source_correspondence="relative to supplied compiler profile",
                  assumptions=["Authentic locked compiler inputs, valid initialized arguments and live references.",
                               "The named providers obey the scoped equations and terminate in finite work."],
                  implementations="assumed", emitted_instances="unproved")
    (root / "spec.json").write_text(json.dumps(plan, sort_keys=True, indent=2) + "\n")
    transfer.check_certificate(report, root, tools, theorem, source, project="external", modules=[RULES])
    if inputs != binding(external.external_plan(profile, requirements, summaries)):
        raise VerificationError("external proof inputs changed")
    transfer.check_certificate_freshness(report, root)
    (root / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    return report
