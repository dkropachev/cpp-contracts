"""Replay the compiler-selected intervals and Rust loan rules in both kernels."""

import json
from pathlib import Path
import re

from ..rust_frontend import loans
from ..shared.schema import canonical_digest
from . import trace, transfer
from .check import VerificationError, file_hash


RULES = Path(__file__).with_name("Loans.antt")


def loan_plan(profile, keys):
    claims, open_sites = {}, {}
    for key in sorted(keys):
        row = profile["definitions"][key]
        try:
            claims[key] = loans.check_prefix(key, row)
        except (loans.Unsupported, loans.Conflict) as error:
            open_sites[key] = dict(definition=canonical_digest(row), reason=str(error))
    if not claims:
        raise VerificationError("no supported argument accesses")
    return dict(profile=profile["id"], invocations=canonical_digest(profile["invocations"]),
                claims=claims, open_sites=open_sites, unsafe_impls=canonical_digest(profile["unsafe_impls"]))


def _tests(events):
    for i, event in enumerate(events):
        start, width, cap = (event[k] for k in ("offset", "size", "extent"))
        writable = str(event["mode"] != "shared").lower()
        exclusive = str(event["action"] in ("mut", "move", "write")).lower()
        yield f"admits {cap} {start} {width} {writable} {exclusive}"
        for offset, size in event.get("siblings", []):
            if size and width:
                yield f"apart {start} {width} {offset} {size}"
        for old in events[:i]:
            if old["argument"] != event["argument"] or not old["size"] or not width:
                continue
            if (old["action"] in ("move", "mut") or
                    (old["action"] == "ref" and exclusive == "true")):
                yield f"apart {old['offset']} {old['size']} {start} {width}"


def _generate(plan, theorem):
    source = RULES.read_text()
    lines = [source]
    results = dict(re.findall(r"^pub (\w+) : (.*?)\n\1 ", source, re.M | re.S))
    results = {key: " ".join(sig.split()) for key, sig in results.items()}
    if results.keys() != {"access", "separate", "frame", "copied", "cart", "buffer"}:
        raise VerificationError("unbound loan rule")
    # Check each distinct condition once. The certificate plan maps every use
    # to its exact proof even when many owners share an identical layout.
    conditions = {k: list(_tests(v["accesses"])) for k, v in plan["claims"].items()}
    unique = sorted({c for tests in conditions.values() for c in tests})
    names = {}
    for i in range(0, len(unique), 24):
        part = unique[i:i + 24]
        name = "geometry_" + canonical_digest(part)
        names.update(dict.fromkeys(part, "loans." + name))
        sig = "(" + " && ".join(f"({test})" for test in part) + ") ≡ true"
        lines.extend([f"pub {name} : {sig}", name + " = refl"])
        results[name] = sig
    return trace.render_certificate(lines, results, theorem), {
        k: sorted({names[c] for c in tests}) for k, tests in conditions.items()}


def verify_loans(profile, keys, toolchain_lock, output, tools):
    """Prove accesses for one supplied compiler profile. The caller owns clean replay."""
    root = Path(output).resolve()
    root.mkdir(parents=True, exist_ok=False)
    keys = set(keys)
    lock = Path(toolchain_lock)

    def inputs(plan):
        files = (RULES, Path(__file__), Path(loans.__file__), Path(transfer.__file__),
                 Path(trace.__file__), RULES.with_name("check.py"))
        return dict(plan=canonical_digest(plan), lock=file_hash(lock), tools=transfer._identity(lock, tools),
                    implementation={str(p.relative_to(RULES.parents[1])): file_hash(p) for p in files})

    plan = loan_plan(profile, keys)
    binding = inputs(plan)
    theorem = "checked_" + canonical_digest(binding)
    source, claims = _generate(plan, theorem)
    report = dict(kind="rust-loans", binding=binding, kernels={}, theorem="loans." + theorem,
                  claims=claims, source_correspondence="access prefixes of the supplied compiler profile",
                  assumptions=[
                      "Trusted rustc layout, types, place projections and MIR operations.",
                      "Arguments are live aligned typed values through the checked steps, with stable allocation, "
                      "epoch and thread. Exclusive arguments are disjoint from every competing access.",
                      "Typed initialization excludes padding. No byte view of an arbitrary Rust field is inferred.",
                  ], emitted_instances="unproved", whole_body="unproved")
    (root / "spec.json").write_text(json.dumps(plan, sort_keys=True, indent=2) + "\n")
    transfer.check_certificate(report, root, tools, theorem, source, project="loans", modules=[])
    if inputs(loan_plan(profile, keys)) != binding:
        raise VerificationError("loan proof inputs changed")
    transfer.check_certificate_freshness(report, root)
    (root / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    return report
