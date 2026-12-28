"""Checked intermediate-state factoring of unchanged source obligations."""
from dataclasses import replace
import hashlib
import itertools
import json
from pathlib import Path
import re

from cpp_contracts.inventory.extract import digest
from cpp_contracts.lifetime.algebra import Unsupported
from cpp_contracts.lifetime.verification import LifetimeStrategy
from .stateproof import States


class AsyncProofStrategy(LifetimeStrategy):
    """Emit actual Code equalities; kernels still decide every source claim.

    Auxiliary decoder premises are discharged in every original zero/arbitrary
    successor clause. Neither source requires nor source effects are changed.
    Source-to-AST/IR and independent Rattle/MIR correspondence remain separate.
    """
    def __init__(self, *, expected_outcomes=None, factor_targets=(), adapter=None):
        super().__init__(expected_outcomes=expected_outcomes,adapter=adapter)
        if not isinstance(factor_targets, (list, tuple)) or any(
                not isinstance(value, str) or not value for value in factor_targets
        ) or len(set(factor_targets)) != len(factor_targets):
            raise ValueError("factoring targets must be distinct canonical identifiers")
        self.factor_targets = tuple(sorted(factor_targets))

    def identity(self):
        files = {name: hashlib.sha256(Path(__file__).with_name(name).read_bytes()).hexdigest()
                 for name in ("proofs.py", "stateproof.py", "StateRules.antt")}
        data = {"lifetime_strategy": super().identity(), "proof_profile": {
                "protocol_version": 3, "factor_targets": list(self.factor_targets),
                "decomposition": "checked-whole-store-intermediate-equalities"}, "files": files}
        return {**data, "fingerprint": digest(data)}

    def generate_source_contracts(self, *arguments, **options):
        manifest = super().generate_source_contracts(*arguments, **options)
        if arguments[2] not in self.factor_targets:
            return manifest
        project = Path(arguments[5])
        proof = project / "antt/src/Lib.antt"
        model = project / "specification/src/Lib.antt"
        original, original_model = proof.read_text(), model.read_text()
        encoding = json.loads((project / "specification/inputs/encoding.json").read_text())
        try:
            model_suffix, result, receipt, case_names = self.factor(original, encoding, manifest.source_contracts)
        except Unsupported as error:
            # A private proof-normalization refusal is not unsupported C++.
            # Retain the original obligations for the real checker to classify.
            path = "specification/inputs/proof-factoring-declined.json"
            (project / path).write_text(json.dumps({"scope": "proof-only", "reason": str(error),
                "original_claims_retained": True, "strategy": self.identity()}, indent=2) + "\n")
            return replace(manifest, files=(*manifest.files, path))
        rules = "specification/src/StateRules.antt"
        (project / rules).write_bytes(Path(__file__).with_name("StateRules.antt").read_bytes())
        header, declarations = model_suffix.split("\nasync_state_0_self :", 1)
        model.write_text(header + "\n" + original_model + "\nasync_state_0_self :" + declarations)
        proof.write_text(result)
        retained = "specification/inputs/original-obligations.antt"
        (project / retained).write_text(original)
        receipt.update(strategy=self.identity(), original_model_sha256=hashlib.sha256(original_model.encode()).hexdigest(),
                       original_model_bytes=len(original_model.encode()), original_model_offset=len((header + "\n").encode()),
                       original_proof_sha256=hashlib.sha256(original.encode()).hexdigest(),
                       factored_proof_sha256=hashlib.sha256(result.encode()).hexdigest())
        receipt_path = "specification/inputs/proof-factoring.json"
        (project / receipt_path).write_text(json.dumps(receipt, indent=2) + "\n")
        return replace(manifest, source_contracts=(*manifest.source_contracts, *case_names),
                       files=(*manifest.files, rules, retained, receipt_path))

    @staticmethod
    def factor(original, encoding, theorem_names):
        inputs = encoding["inputs"]
        choices = [i for i, item in enumerate(inputs) if item["kind"] != "source-parameter"]
        if not choices or len(choices) > 8:
            raise Unsupported("state proof factoring requires one through eight environmental slots")
        names = [name.removeprefix("obligations.") for name in theorem_names]
        signatures = {}
        for name in names:
            found = [line for line in original.splitlines() if line.startswith(name + " : ")]
            if len(found) != 1:
                raise ValueError("missing or ambiguous unchanged source proposition")
            signatures[name] = found[0]
        params = ["p" + str(i) for i in range(len(inputs))]
        application = "source " + " ".join(params)
        required_cells = {name: sorted({int(index) for index in re.findall(
            r"\(" + re.escape(application) + r"\) (\d+)", signature)})
            for name, signature in signatures.items()}
        if any(not cells for cells in required_cells.values()):
            raise ValueError("unrecognized source predicate observation")
        suffix = "\nfrom Prim.Native.Nat use ◌-◌\nfrom std.Path use fun_ext, ◌∙◌\n"
        suffix += "pub mod StateRules\nfrom cpp_contracts_checked.StateRules use sequence_go, sequence_stop, branch_yes, branch_no, branch_both, cleanup_go, cleanup_stop, invoke_equal, nonthrowing_equal, recover_go, recover_stop\n"
        suffix += "from cpp_contracts_checked.Lifetime use eval, bit, truth, put, control, after_cleanup\n"
        cases, coverage = [], []
        reusable = {}
        for vector in itertools.product((0, 1), repeat=len(choices)):
            case = reusable.get(vector)
            if case is None:
                label = "async_state_" + str(len(cases))
                declarations, case = States(encoding["program"], inputs, vector, label=label).generate()
                case["name"] = "async_source_case_" + str(len(cases))
                suffix += declarations
                binders = " ".join("(" + p + " : ℕ)" for p in params)
                suffix += "\npub " + case["name"] + " : " + binders + " → " + " → ".join(
                    [*case["premises"], application + " ≡ " + case["root_memory"]]) + "\n"
                suffix += case["name"] + " " + " ".join([*params, *case["hypotheses"]]) + " = " + case["root_proof"] + "\n"
                cases.append(case)
                # Each vector occurs once. Only partial decoders can match later
                # vectors, and the first matching case wins for each of the ≤256.
                decoder = case["decoder_values"]
                if len(decoder) < len(choices):
                    domains = [(decoder[i],) if i in decoder else (0, 1) for i in map(str, choices)]
                    for match in itertools.product(*domains):
                        reusable.setdefault(match, case)
            coverage.append({"vector": list(vector), "case": case["name"]})
        rewritten, observed = [], {name: set() for name in names}
        by_name = {case["name"]: case for case in cases}
        for line in original.splitlines():
            if any(line.startswith(name + " ") and " = " in line for name in names):
                left, right = line.split(" = ", 1)
                name = left.split()[0]
                patterns, bits = [], {}
                for i, item in enumerate(inputs):
                    if item["kind"] == "source-parameter": patterns.append(params[i]); continue
                    bit = int("(suc failure" + str(i) + ")" in left)
                    patterns.append("(suc failure" + str(i) + ")" if bit else "zero")
                    bits[i] = bit
                vector = tuple(bits[i] for i in choices)
                if vector in observed[name]:
                    raise ValueError("duplicate environmental proof clause")
                observed[name].add(vector)
                case = by_name[next(row["case"] for row in coverage if tuple(row["vector"]) == vector)]
                hypotheses = []
                for h in case["hypotheses"]:
                    if h.startswith("choice"):
                        i = int(h.removeprefix("choice"))
                        hypotheses.append("(failure_nonzero failure" + str(i) + ")" if bits[i] else "refl")
                    else: hypotheses.append(h)
                equality = case["name"] + " " + " ".join([*patterns, *hypotheses])
                proposition = signatures[name].split(" → ")[-1]
                if not proposition.endswith(" ≡ true"):
                    raise ValueError("unexpected unchanged source conclusion")
                predicate = proposition.removesuffix(" ≡ true").replace("(" + application + ")", "memory")
                predicate = re.sub(r"\bp(\d+)\b", lambda m: patterns[int(m[1])], predicate)
                line = left + " = claim_replace (λ memory. " + predicate + ") (" + equality + ") (" + right + ")"
            rewritten.append(line)
        all_vectors = set(itertools.product((0, 1), repeat=len(choices)))
        if any(vectors != all_vectors for vectors in observed.values()):
            raise ValueError("incomplete original natural environmental clauses")
        imports = "from cpp_contracts_checked.StateRules use claim_replace\nfrom cpp_contracts_checked use " + ", ".join(case["name"] for case in cases) + "\n"
        result = imports + "\n" + "\n".join(rewritten) + "\n"
        if any(result.splitlines().count(signature) != 1 for signature in signatures.values()):
            raise ValueError("original source proposition changed")
        receipt = {"protocol_version": 3, "scope": "unchanged source claims and checked Code states; independent full-store/MIR pending",
            "statement_required_cells": required_cells, "propositions_sha256": digest(signatures),
            "environmental_domain": "all natural numbers, zero or arbitrary successor", "coverage": coverage,
            "cases": cases, "program_sha256": digest(encoding["program"]),
            "effects": "original whole Code including every executed guard, call, allocation, cleanup and temporary-cell effect"}
        return suffix, result, receipt, tuple("cpp_contracts_checked." + case["name"] for case in cases)
