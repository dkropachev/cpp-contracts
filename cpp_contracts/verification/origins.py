"""Replay alias contract transport and selected macro-generated source equations."""

import json
from pathlib import Path

from ..rust_frontend import origins
from ..shared.schema import canonical_digest
from . import trace, transfer
from .check import VerificationError, file_hash


def _index(key):
    # Keep both halves, including distinct host and target compilations.
    crate, item = (int(n, 16) for n in key.split("-"))
    if not (0 <= crate < 2**64 and 0 <= item < 2**64):
        raise VerificationError("invalid compiler identity")
    return (crate << 64) | item


def _term(expr):
    if "literal" in expr:
        return str(expr["literal"]).lower()
    a, b = _term(expr["left"]), _term(expr["right"])
    return f"(eqb {a} {b})" if expr["binary"] == "==" else f"({a} - {b})"


def _generate(plan, theorem):
    lines = ["""from Prim.Native.Nat use ℕ, ◌-◌
from native.Bool use eqb
from std.Bool use true, false
from std.Path use ◌≡◌, refl"""]
    names, groups = {}, {}
    tasks = []
    for alias, claim in sorted(plan["aliases"].items()):
        # A public binding transports *any* provider summary unchanged.
        # There is no extra argument or state transition at a use item.
        actual, expected = _index(claim["target"]), _index(claim["expected"])
        signature = f"(law : ℕ → ℕ) → law {actual} ≡ law {expected}"
        tasks.append((alias, signature, " law = refl"))
    for key, claim in sorted(plan["methods"].items()):
        proof = claim["proof"]
        if proof["kind"] == "variant":
            signature = f'◌≡◌ {{A = ℕ}} {_index(proof["selected"])} {_index(proof["expected"])}'
        else:
            expr, arity = proof["expression"], proof["arity"]
            signature = f"{_term(expr)} ≡ eqb {arity} 0"
            if "left" in expr:
                signature = f'(◌≡◌ {{A = ℕ}} {_term(expr["left"])} {arity}) × ({signature})'
                tasks.append((key, signature, " = (refl, refl)"))
                continue
        tasks.append((key, signature, " = refl"))
    if not tasks:
        raise VerificationError("no selected public or generated law")
    for start in range(0, len(tasks), 24):
        group = f"Group{start}"
        members = {}
        for key, signature, term in tasks[start:start + 24]:
            name = "binding_" + canonical_digest([theorem, key])
            names[key] = "origins." + name
            lines.extend([f"pub {name} : {signature}", name + term])
            members[name] = signature
        types = " →\n    ".join(f"({s})" for s in members.values())
        lines.extend([f"pub data {group} : Type 0 where", f"  bundle{start} : {types} → {group}",
                      f"pub group{start} : {group}", f"group{start} = bundle{start} " + " ".join(members)])
        groups[f"group{start}"] = group
    return trace.render_certificate(lines, groups, theorem), names


def verify_origins(profile, aliases, laws, toolchain_lock, output, tools, *, contracts, providers):
    """Source correspondence assumes an authentic profile from a clean compiler replay."""
    lock, root = Path(toolchain_lock), Path(output).resolve()
    root.mkdir(parents=True, exist_ok=False)

    def derive():
        return origins.origin_plan(profile, aliases, laws, contracts=contracts, providers=providers)

    def binding(plan):
        return dict(plan=canonical_digest(plan), lock=file_hash(lock), tools=transfer._identity(lock, tools),
                    implementation={str(p.relative_to(Path(__file__).parents[1])): file_hash(p) for p in (
                        Path(__file__), Path(origins.__file__), Path(transfer.__file__),
                        Path(trace.__file__), Path(__file__).with_name("check.py"))})

    plan = derive()
    inputs = binding(plan)
    theorem = "checked_" + canonical_digest(inputs)
    source, names = _generate(plan, theorem)
    report = dict(kind="rust-provider-bindings", binding=inputs, kernels={}, theorem="origins." + theorem,
                  claims=names, source_correspondence="relative to supplied compiler profile",
                  assumptions=["Authentic compiler resolution, expanded HIR, MIR and typed receiver arities.",
                               "Valid Rust inputs and live shared references."],
                  generator_correctness="unproved", emitted_instances="unproved")
    (root / "spec.json").write_text(json.dumps(plan, sort_keys=True) + "\n")
    transfer.check_certificate(report, root, tools, theorem, source, project="origins", modules=[])
    if inputs != binding(derive()):
        raise VerificationError("provider proof inputs changed")
    transfer.check_certificate_freshness(report, root)
    (root / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    return report
