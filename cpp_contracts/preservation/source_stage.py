"""Full generation for the shared verifier's explicitly unproved source scope.

This installed strategy keeps the literal MIR specification present during
source checks. It never runs a checker, changes proof scope, filters source
inputs, or supplies a verdict. Use assess_source_contracts for the source stage;
that driver alone owns dispatch, whole-input freshness and global classification.
"""
from cpp_contracts.inventory.extract import digest
from cpp_contracts.verification.check import snapshot
from cpp_contracts.verification.generate import Unsupported as BackendUnsupported

from .strategy import StateCorrespondenceStrategy
from .state_operand import require_current_literal_operand_inputs


class LiteralStateSourceStrategy(StateCorrespondenceStrategy):
    """Explicit source-stage selection; ordinary State component mode is unchanged."""

    def identity(self):
        identity = {**super().identity(), "source_stage": "full-generation-source-checks-v1"}
        identity.pop("fingerprint")
        return {**identity, "fingerprint": digest(identity)}

    def generate_source_contracts(self, ir, profile_id, function_id, contract, contracts,
                                  directory, rattle_root, antt_root):
        manifest = self.generate(ir, profile_id, function_id, contract, contracts,
                                 directory, rattle_root, antt_root)
        required = {"obligations.ir_to_mir_operand", "obligations.ir_to_mir_operand_tail",
                    "cpp_contracts_checked.source_form", "cpp_contracts_checked.source_zero_tail"}
        ast_contexts = {name.removeprefix("obligations.ast_to_ir_context_")
                        for name in manifest.source_contracts
                        if name.startswith("obligations.ast_to_ir_context_")}
        mir_contexts = {name.removeprefix("obligations.ast_to_mir_operand_context_")
                        for name in manifest.source_contracts
                        if name.startswith("obligations.ast_to_mir_operand_context_")}
        if not required <= set(manifest.source_contracts) or not ast_contexts or ast_contexts != mir_contexts:
            raise BackendUnsupported("source stage must retain every literal-state and full-store obligation")
        require_current_literal_operand_inputs(directory)
        if set(manifest.files) != set(snapshot(directory, proof_scope="source-contracts")):
            raise BackendUnsupported("source stage manifest must enumerate all generated and imported inputs")
        return manifest
