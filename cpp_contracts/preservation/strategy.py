"""Attach actual AST correspondence to the same lifetime source interpreter.

The full shared verifier still requires an actual universal Rattle MIR theorem.
Full generation adds the AST theorem to the lifetime delegate's actual shared
source operand. Every theorem and the independent emitter's MIR check must pass.
"""

from dataclasses import replace
import json
from pathlib import Path

from cpp_contracts.inventory.extract import digest
from cpp_contracts.lifetime.verification import LifetimeStrategy
from cpp_contracts.lifetime.algebra import Reify, Unsupported as IRUnsupported
from cpp_contracts.verification.generate import Unsupported as BackendUnsupported

from .ast import _capture
from .check import implementation_identity
from .generate import Unsupported
from .builtin import source_model, related_calls, retain_receipts
from .state_operand import install as install_literal_operand, source_equalities, NAMESPACE, ALIAS
from .state import related_objects, related_inputs, render, state_relation, source_ranges, source_proof_clauses, SEMANTICS as AST_SEMANTICS


class StateCorrespondenceStrategy:
    """Installed v1 adapter configured with original source input paths only."""
    protocol_version = 1
    semantics = LifetimeStrategy.semantics
    schema_version = LifetimeStrategy.schema_version
    extension = LifetimeStrategy.extension
    external_assumptions = (*LifetimeStrategy.external_assumptions, "restricted-cpp-ast-state-model-v5")

    def __init__(self, source_root, compilation_database, profiles, toolchain_lock, *,
                 selected_profiles=None, include_prefixes=(".",), exclude_prefixes=(),
                 parse_excluded_translation_units=False, library=None, expected_outcomes=None, builtin_targets=(),
                 source_evidence=None):
        self.inputs = tuple(Path(p).resolve() for p in (source_root, compilation_database, profiles, toolchain_lock))
        self.options = {"selected_profiles": list(selected_profiles) if selected_profiles is not None else None,
                        "include_prefixes": list(include_prefixes), "exclude_prefixes": list(exclude_prefixes),
                        "parse_excluded_translation_units": parse_excluded_translation_units, "library": library}
        self.builtin_receipts = []
        self.delegate = LifetimeStrategy(expected_outcomes=expected_outcomes, builtin_targets=builtin_targets,
                                         builtin_receipts=self.builtin_receipts, source_evidence=source_evidence)
        self.builtin_targets = self.delegate.builtin_targets
        self.extension = self.delegate.extension
        self.external_assumptions = tuple(dict.fromkeys((*self.external_assumptions, *self.delegate.external_assumptions)))

    def identity(self):
        data = {"preservation": implementation_identity(semantics=AST_SEMANTICS), "delegate": self.delegate.identity(),
                "source_request": [str(p) for p in self.inputs], "options": self.options}
        return {**data, "fingerprint": digest(data)}

    def generate(self, *arguments, **options):
        manifest = self.delegate.generate(*arguments, **options)
        return self._append(manifest, *arguments, **options)

    def generate_source_contracts(self, *arguments, **options):
        manifest = self.delegate.generate_source_contracts(*arguments, **options)
        return self._append(manifest, *arguments, **options)

    def source_model(self, observation, contract):
        return source_model(observation)

    def target_model(self, ir, profile_id, function_id, contract, contracts):
        return self._base_target(ir, profile_id, function_id, contracts)

    def _base_target(self, ir, profile_id, function_id, contracts, *, context=None):
        adapter = self.delegate.component_adapter
        options = {}
        if adapter is not None:
            if adapter.Reifier is not Reify:
                raise Unsupported("source correspondence needs the actual base Code reifier")
            options = {"validator": adapter.validate, "implementation": lambda: adapter.current_implementation(
                selected_definitions=tuple(ir.get("selected_definitions", [])),
                native_lifecycle_owners=tuple(ir.get("native_lifecycle_owners", [])))}
        return Reify(ir, profile_id, function_id, contracts, context=context, **options)

    def extra_relations(self, source, target, pairs, mapping, ordinal, root):
        return (), ()

    def _append(self, manifest, ir, profile_id, function_id, contract, contracts, directory, rattle_root, antt_root):
        try:
            return self._append_checked_inputs(manifest, ir, profile_id, function_id, contract, contracts, directory, antt_root)
        except (Unsupported, IRUnsupported) as error:
            raise BackendUnsupported(str(error)) from error

    def _append_checked_inputs(self, manifest, ir, profile_id, function_id, contract, contracts, directory, antt_root):
        from cpp_contracts.lifetime.components import IMPORTS
        source_receipts = []
        ast = _capture((profile_id, function_id), *self.inputs, builtin_targets=self.builtin_targets,
                       builtin_receipts=source_receipts, **self.options)
        actual_profile = next(p for p in ast["profiles"] if p["id"] == profile_id)
        inventory_profile = next(p for p in ast["inventory"]["profiles"] if p["id"] == profile_id)
        profile = next(p for p in ir["profiles"] if p["id"] == profile_id)
        function = next(f for f in profile["functions"] if f["id"] == function_id)
        if function["closure_status"] != "extracted":
            raise Unsupported("actual IR source closure is incomplete")
        entry = next(f for f in inventory_profile["functions"] if f["id"] == function_id)
        if (actual_profile["status"] != "inventoried" or inventory_profile["input_fingerprint"] != profile["input_fingerprint"]
                or any(entry[k] != function[k] for k in ("source_fingerprint", "dependency_fingerprint"))):
            raise Unsupported("original AST request does not match the actual IR source/profile inputs")
        observations = [o for o in actual_profile["observations"] if o["target_id"] == function_id]
        if not observations or sorted(o["context"] for o in observations) != sorted(function["observing_contexts"]):
            raise Unsupported("missing or duplicated original AST contexts")
        target = self.target_model(ir, profile_id, function_id, contract, contracts)
        root = Path(directory)
        encoding = json.loads((root / "specification/inputs/encoding.json").read_text())
        if encoding["program"] != json.loads(json.dumps(target.program)) or encoding["inputs"] != target.inputs:
            raise Unsupported("relation target differs from the actual shared public source encoding")
        specification = root / "specification/src/Lib.antt"
        obligations = root / "antt/src/Lib.antt"
        # Import the shared public source interpretation directly. No duplicate
        # IR function, encoding digest or report status stands in for it.
        additions = "\n"
        extra_imports = ["from cpp_contracts_checked.AstState use ast_failure_nonzero\n"]
        paths, theorems = [], []
        literal_operand = (root / "src/main.rt").is_file()
        if literal_operand:
            # The executable delegate uses its actual base Code reifier. The
            # independent source Action interpreter is never passed as that
            # reifier or substituted for the emitter's input semantics.
            if type(target) is not Reify:
                raise Unsupported("literal state bridge requires the actual base Code reifier")
            layout = json.loads((root / "specification/inputs/executable-layout.json").read_text())
            if layout["cells"] != target.next_address:
                raise Unsupported("literal MIR store differs from the actual base Code layout")
            paths.extend(install_literal_operand(root, antt_root, cells=target.next_address))
            extra_imports.append("from " + NAMESPACE + " use source as " + ALIAS + "\n")
            equalities, names = source_equalities(target.inputs, target.next_address)
            additions += equalities + "\n"
            theorems.extend(names)
        if self.builtin_targets:
            receipt_path = "specification/inputs/source-native-builtins.json.gz"
            retain_receipts(root, receipt_path, [source_receipts, self.builtin_receipts], ast)
            paths.append(receipt_path)
        (root / "specification/src/AstState.antt").write_bytes(Path(__file__).with_name("AstState.antt").read_bytes())
        paths.append("specification/src/AstState.antt")
        specification.write_text("pub mod AstState\n" + specification.read_text())
        terms = "ast_failure_nonzero, Term, number, argument_value, memory_value, unsigned_sum, unsigned_difference, unsigned_product, same, earlier, no_later, conjunction, disjunction, logical_inverse, to_boolean, unsigned_value, choose_value, Action, nothing, followed_by, save_value, defined_when, choose_action, exit_with, finally_do, handle_exception, noexcept_body, call_function, constructor_body, execute"
        params = ["p" + str(i) for i in range(len(target.inputs))]
        arguments = " ".join(params)
        ranges = source_ranges(target.inputs)
        binders = " ".join(f"({p} : ℕ) →" for p in params)
        for ordinal, observation in enumerate(observations):
            source = self.source_model(observation, contract)
            pairs = related_objects(source, target)
            mapping = related_inputs(source, target)
            builtin_pairs = related_calls(source, target)
            env = "0"
            for index, argument in reversed(list(enumerate(mapping))):
                env = f"cond (eqb index {index}) {params[argument]} ({env})"
            module = "ActualAst" + str(ordinal)
            name = "ast_result_" + str(ordinal)
            source_text = IMPORTS + "from cpp_contracts_checked.AstState use " + terms + "\n\n"
            source_text += "abbrev pub actual_ast : Action\nactual_ast = " + render(source.program) + "\n\n"
            source_text += "abbrev pub " + name + " : " + "ℕ → " * len(params) + "(ℕ → ℕ)\n"
            source_text += name + " " + arguments + " = execute actual_ast (λ index. " + env + ") (λ _. 0)\n"
            module_path = "specification/src/" + module + ".antt"
            (root / module_path).write_text(source_text)
            paths.append(module_path)
            specification.write_text("pub mod " + module + "\n" + specification.read_text())
            extra_imports.append("from cpp_contracts_checked." + module + " use " + name + "\n")
            theorem = "ast_to_ir_context_" + str(ordinal)
            claim = state_relation(source, target, pairs, "(" + name + " " + arguments + ")", "(source " + arguments + ")")
            additions += theorem + " : " + binders + " " + " → ".join(ranges + [claim + " ≡ true"]) + "\n"
            additions += source_proof_clauses(theorem, target.inputs) + "\n"
            theorems.append("obligations." + theorem)
            if literal_operand:
                literal_theorem = "ast_to_mir_operand_context_" + str(ordinal)
                literal_claim = state_relation(source, target, pairs, "(" + name + " " + arguments + ")",
                                               "(" + ALIAS + " " + arguments + ")")
                additions += literal_theorem + " : " + binders + " " + " → ".join(ranges + [literal_claim + " ≡ true"]) + "\n"
                additions += source_proof_clauses(literal_theorem, target.inputs) + "\n"
                theorems.append("obligations." + literal_theorem)
            metadata = "specification/inputs/ast-context-" + str(ordinal) + ".json"
            (root / metadata).write_text(json.dumps({"observation": observation, "source_program": source.program,
                "objects": source.objects, "source_calls": source.calls, "object_relation": pairs, "input_relation": mapping,
                "source_builtin_calls": getattr(source, "builtin_calls", []), "builtin_relation": builtin_pairs,
                "shared_ir_operand": "cpp_contracts_checked.source", "ast_model": AST_SEMANTICS,
                **({"literal_mir_operand": NAMESPACE + ".source",
                    "literal_state_theorem": "obligations." + literal_theorem} if literal_operand else {})}, indent=2))
            paths.append(metadata)
            extra_paths, extra_theorems = self.extra_relations(source, target, pairs, mapping, ordinal, root)
            paths.extend(extra_paths)
            theorems.extend(extra_theorems)
        obligations.write_text("".join(extra_imports) + obligations.read_text() + additions)
        return replace(manifest, files=tuple(dict.fromkeys((*manifest.files, *paths))),
                       source_contracts=(*manifest.source_contracts, *theorems))
