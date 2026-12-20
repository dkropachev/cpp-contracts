"""Proof decomposition for the shared source model; no changed propositions."""

from dataclasses import replace
import hashlib
import itertools
import json
from pathlib import Path
import re

from cpp_contracts.inventory.extract import digest
from cpp_contracts.lifetime.verification import LifetimeStrategy


def literal_choice_lemmas(script, inputs, theorem_names, *, tactic_steps=12800000):
    """Prove every literal environmental vector, then the original statements.

    Source parameters stay universally quantified. The original invalid-choice
    clauses and every original theorem signature remain byte-for-byte intact.
    An unfamiliar generator shape is an error, never an invitation to omit cases.
    """
    if type(tactic_steps) is not int or not 1 <= tactic_steps <= 12800000:
        raise ValueError("invalid bounded tactic step profile")
    choices = [i for i, item in enumerate(inputs) if item["kind"] != "source-parameter"]
    parameters = [i for i, item in enumerate(inputs) if item["kind"] == "source-parameter"]
    if not choices or len(choices) > 8:
        raise ValueError("literal proof decomposition requires one to eight environmental choices")
    names = [name.removeprefix("obligations.") for name in theorem_names]
    if any(not re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*", name) for name in names):
        raise ValueError("unexpected generated theorem name")
    lines = script.splitlines()
    signatures = {}
    replacements = {}
    auxiliaries = {}
    n = len(inputs)
    binders = " ".join(f"(p{i} : ℕ)" for i in range(n))
    for name in names:
        matches = [line for line in lines if line.startswith(name + " : ")]
        if len(matches) != 1:
            raise ValueError("expected one original theorem signature")
        signature = matches[0]
        parts = signature.split(" : ", 1)[1].split(" → ")
        if len(parts) != n + 3 or parts[0] != binders:
            raise ValueError("unrecognized shared source theorem telescope")
        signatures[name] = signature
        ranges, pre, claim = parts[1:n + 1], parts[n + 1], parts[n + 2]
        if any(ranges[i] != f"p{i} < 2" for i in choices):
            raise ValueError("environmental choice range differs from boolean profile")
        auxiliary_lines = []
        for ordinal, vector in enumerate(itertools.product((0, 1), repeat=len(choices))):
            alias = f"async_{name}_{ordinal}"
            substitution = dict(zip(choices, vector))

            def specialize(text):
                return re.sub(r"\bp(\d+)\b", lambda match: str(substitution[int(match[1])])
                              if int(match[1]) in substitution else match[0], text)

            kept_binders = " ".join(f"(p{i} : ℕ)" for i in parameters)
            telescope = ([kept_binders] if kept_binders else []) + [ranges[i] for i in parameters] + [pre, claim]
            auxiliary_lines.append(alias + " : " + " → ".join(specialize(part) for part in telescope))
            args = [f"p{i}" for i in parameters] + [f"h{i}" for i in parameters] + ["pre"]
            hypotheses = [f"h{i}" for i in parameters] + ["pre"]
            auxiliary_lines.append(alias + " " + " ".join(args) + " = grind only (" + ", ".join(hypotheses)
                                   + ") steps " + str(tactic_steps))
            auxiliary_lines.append("")
            patterns = [f"p{i}" for i in range(n)]
            for index, bit in substitution.items():
                patterns[index] = "zero" if bit == 0 else "(suc zero)"
            lhs = name + " " + " ".join(patterns + [f"h{i}" for i in range(n)] + ["pre"])
            old = lhs + " = grind"
            if lines.count(old) != 1:
                raise ValueError("missing or ambiguous complete environmental proof clause")
            replacements[old] = lhs + " = " + alias + " " + " ".join(args)
        auxiliaries[signature] = auxiliary_lines
    output = []
    for line in lines:
        output.extend(auxiliaries.get(line, ()))
        output.append(replacements.get(line, line))
    result = "\n".join(output) + "\n"
    if any(result.splitlines().count(signature) != 1 for signature in signatures.values()):
        raise ValueError("original proposition changed during proof decomposition")
    return result, {"protocol_version": 1, "tactic_steps": tactic_steps,
                    "environmental_indices": choices, "universal_source_indices": parameters,
                    "vectors": list(map(list, itertools.product((0, 1), repeat=len(choices)))),
                    "propositions_sha256": digest(signatures),
                    "original_proof_sha256": hashlib.sha256(script.encode()).hexdigest(),
                    "decomposed_proof_sha256": hashlib.sha256(result.encode()).hexdigest()}


class AsyncProofStrategy(LifetimeStrategy):
    """Installed proof-only wrapper; shared generation and checking stay intact."""

    def __init__(self, *, expected_outcomes=None, tactic_steps=12800000, literal_targets=None):
        super().__init__(expected_outcomes=expected_outcomes)
        if literal_targets is not None and (not isinstance(literal_targets, (list, tuple))
                or any(not isinstance(value, str) or not value for value in literal_targets)
                or len(set(literal_targets)) != len(literal_targets)):
            raise ValueError("literal proof targets must be distinct canonical identifiers")
        self.tactic_steps = tactic_steps
        self.literal_targets = None if literal_targets is None else tuple(sorted(literal_targets))

    def identity(self):
        data = {"lifetime_strategy": super().identity(),
                "proof_profile": {"protocol_version": 1, "tactic_steps": self.tactic_steps,
                                  "literal_targets": None if self.literal_targets is None else list(self.literal_targets),
                                  "decomposition": "every-literal-environmental-vector"},
                "module_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
        return {**data, "fingerprint": digest(data)}

    def generate_source_contracts(self, *arguments, **options):
        manifest = super().generate_source_contracts(*arguments, **options)
        if self.literal_targets is not None and arguments[2] not in self.literal_targets:
            return manifest
        project = Path(arguments[5])
        proof = project / "antt/src/Lib.antt"
        encoding = project / "specification/inputs/encoding.json"
        original = proof.read_text()
        decomposed, receipt = literal_choice_lemmas(original, json.loads(encoding.read_text())["inputs"],
            manifest.source_contracts, tactic_steps=self.tactic_steps)
        receipt["model_sha256"] = hashlib.sha256((project / "specification/src/Lib.antt").read_bytes()).hexdigest()
        receipt["strategy"] = self.identity()
        proof.write_text(decomposed)
        (project / "antt/original-obligations.antt").write_text(original)
        (project / "specification/inputs/proof-tuning.json").write_text(json.dumps(receipt, indent=2) + "\n")
        return replace(manifest, files=(*manifest.files, "antt/original-obligations.antt", "specification/inputs/proof-tuning.json"))
