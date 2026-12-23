"""Opt-in source-loop proof strategy; no finite bound is a semantic assumption."""
import json
from pathlib import Path

from cpp_contracts.inventory.extract import digest
from cpp_contracts.lifetime.verification import LifetimeStrategy
from .generate import Unsupported
from .loop_generate import declarations, SEMANTICS
from .loops import AstLoop
from .strategy import StateCorrespondenceStrategy


class LoopCorrespondenceStrategy(StateCorrespondenceStrategy):
    external_assumptions = (*StateCorrespondenceStrategy.external_assumptions, "restricted-cpp-ast-loop-model-v1")
    def __init__(self, *inputs, loop_bounds, source_bound=2, **options):
        if options.get("builtin_targets"):
            raise ValueError("source-loop builtin composition has no independent rule")
        if type(source_bound) is not int or not 0 <= source_bound <= 8:
            raise ValueError("source proof expansion bound must be an integer from zero through eight")
        super().__init__(*inputs, **options)
        self.source_bound = source_bound
        self.delegate = LifetimeStrategy(expected_outcomes=self.delegate.expected_outcomes, loop_bounds=loop_bounds,
                                         source_evidence=self.delegate.source_evidence)
        self.extension = self.delegate.extension

    def identity(self):
        data = {**super().identity(), "source_loop_bound": self.source_bound, "source_loop_semantics": SEMANTICS}
        data.pop("fingerprint")
        return {**data, "fingerprint": digest(data)}

    def source_model(self, observation, contract):
        return AstLoop(observation, bound=self.source_bound, invariants=contract["predicates"]["loop-invariant"])

    def target_model(self, ir, profile_id, function_id, contract, contracts):
        return self._base_target(ir, profile_id, function_id, contracts, context={"loop_bounds": self.delegate.loop_bounds,
            "loop_invariants": contract["predicates"]["loop-invariant"]})

    def extra_relations(self, source, target, pairs, mapping, ordinal, root):
        if not source.loops and not target.loops:
            return (), ()
        if len(source.loops) != 1 or len(target.loops) != 1 or source.loops[0]["source"] != target.loops[0]["source"]:
            raise Unsupported("original AST while differs from the actual public V while")
        path = root / "specification/src/AstLoops.antt"
        if not path.exists():
            path.write_text(Path(__file__).with_name("AstLoops.antt").read_text().replace("preservation.", "cpp_contracts_checked."))
            specification = root / "specification/src/Lib.antt"
            specification.write_text("pub mod AstLoops\n" + specification.read_text())
        text, names = declarations(source, target, pairs, mapping, namespace="cpp_contracts_checked")
        module = "LoopRelations" + str(ordinal)
        path = "antt/src/" + module + ".antt"
        (root / path).write_text(text)
        obligations = root / "antt/src/Lib.antt"
        obligations.write_text("pub mod " + module + "\n" + obligations.read_text())
        metadata = "specification/inputs/ast-loop-context-" + str(ordinal) + ".json"
        (root / metadata).write_text(json.dumps({"source_loops": source.loops, "ir_loops": target.loops,
            "source_semantics": SEMANTICS, "same_public_operand": "cpp_contracts_checked.source",
            "source_bound": self.source_bound, "required_theorems": names}, indent=2))
        return ("specification/src/AstLoops.antt", path, metadata), tuple("obligations." + module + "." + name for name in names)
