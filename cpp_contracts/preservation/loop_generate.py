"""Emit independent source-loop/V relations and checked unbounded adequacy."""
import json
from pathlib import Path

from cpp_contracts.lifetime.algebra import Reify, serialize, Unsupported as IRUnsupported
from .closure import ir_context
from .generate import Unsupported
from .loops import AstLoop
from .state import related_inputs, related_objects, render, source_proof_clauses, source_ranges, state_relation, term, write_state_project

SEMANTICS = "cpp-contracts.ast-loop.v1"


def models(observation, ir, profile, function, contract, contracts, *, bound, loop_bounds):
    source = AstLoop(observation, bound=bound, invariants=contract["predicates"]["loop-invariant"])
    try:
        target = Reify(ir, profile["id"], function["id"], contracts, context={
            "loop_bounds": loop_bounds, "loop_invariants": contract["predicates"]["loop-invariant"]})
    except IRUnsupported as error:
        raise Unsupported(str(error)) from error
    if len(source.loops) != 1 or len(target.loops) != 1:
        raise Unsupported("loop correspondence requires exactly one actual source and IR while")
    if source.loops[0]["source"] != target.loops[0]["source"] or ir_context(source.loops[0]["call_context"], target) != {
            "functions": [function["id"]], "sites": [None]}:
        raise Unsupported("original source while/canonical context differs from the actual IR while")
    return source, target


def declarations(source, target, pairs, mapping, *, namespace):
    """Same actual programs for outcome/entry/result, invariants and traces."""
    a, v = source.loops[0], target.loops[0]
    params = ["p" + str(i) for i in range(len(target.inputs))]
    args = " ".join(params)
    binders = " ".join("(" + p + " : ℕ) →" for p in params)
    ranges = source_ranges(target.inputs)
    hypotheses = ["h" + str(i) for i, data in enumerate(target.inputs) if data["kind"] == "source-parameter"]
    def environment(order):
        result = "0"
        for index, slot in reversed(list(enumerate(order))):
            result = f"cond (eqb index {index}) {params[slot]} ({result})"
        return "(λ index. " + result + ")"
    ae, ve = environment(mapping), environment(range(len(params)))
    pre, condition, body = (render(a[key]) for key in ("pre", "condition", "body"))
    vp, vc, vb = (serialize(v[key]) for key in ("pre", "condition", "body"))
    text = '''from Prim.Native.Nat use ℕ, zero, suc, ◌<◌
from native.Bool use eqb
from std.Bool use true, false, cond, not, ◌&&◌, ◌||◌
from std.Path use ◌≡◌, refl
from NAMESPACE.AstState use ast_failure_nonzero, Term, number, argument_value, memory_value, unsigned_sum, unsigned_difference, unsigned_product, same, earlier, no_later, conjunction, disjunction, logical_inverse, to_boolean, unsigned_value, choose_value, Action, nothing, followed_by, save_value, defined_when, choose_action, exit_with, finally_do, handle_exception, noexcept_body, call_function, constructor_body, execute, evaluate, holds
from NAMESPACE.AstLoops use source_unroll, source_step, source_test, source_adequate
from NAMESPACE.Loops use Trace, loop_step, test_condition, unroll, unroll_adequate
from NAMESPACE.Lifetime use OPERATIONS
from PROOF_NAMESPACE.ProofLemmas use equal_self, simplify_reflexivity
'''
    from cpp_contracts.lifetime.components import OPERATIONS
    proof_namespace = "obligations" if namespace == "cpp_contracts_checked" else namespace
    text = text.replace("PROOF_NAMESPACE", proof_namespace).replace("NAMESPACE", namespace).replace("OPERATIONS", OPERATIONS)
    function_type = "ℕ → " * len(params) + "(ℕ → ℕ)"
    definitions = {"source_entry": f"execute {render(a['prefix'])} {ae} (λ _. 0)",
                   "target_entry": f"run {serialize(v['prefix'])} {ve} (λ _. 0)",
                   "source_loop_result": f"execute (source_unroll {a['bound']} {pre} {condition} {body}) {ae} (source_entry {args})",
                   "target_loop_result": f"run {serialize(v['program'])} {ve} (target_entry {args})"}
    for name, value in definitions.items():
        text += f"\nabbrev pub {name} : {function_type}\n{name} {args} = {value}\n"
    invariant = a["invariants"][0]
    for value in a["invariants"][1:]:
        invariant = term("conjunction", invariant, value)
    text += "\nabbrev pub source_invariant : (ℕ → ℕ) → (ℕ → ℕ) → std.Bool.Bool\nsource_invariant inputs memory = holds (evaluate " + render(invariant) + " inputs memory)\n\n"
    reach = f"eqb (source_entry {args} 0) 0 ≡ true"
    names = []
    def claim(name, value, *, reachable=False):
        nonlocal text
        premises = ranges + ([reach] if reachable else [])
        text += "pub " + name + " : " + binders + " " + " → ".join(premises + [value]) + "\n"
        text += source_proof_clauses(name, target.inputs, ["reach"] if reachable else []) + "\n"
        names.append(name)
    claim("entry_relation", state_relation(source, target, pairs, "(source_entry " + args + ")", "(target_entry " + args + ")") + " ≡ true")
    claim("result_relation", state_relation(source, target, pairs, "(source_loop_result " + args + ")", "(target_loop_result " + args + ")") + " ≡ true", reachable=True)
    claim("invariant_entry", "source_invariant " + ae + " (source_entry " + args + ") ≡ true", reachable=True)
    claim("source_no_cutoff", f"not (eqb (source_loop_result {args} 0) 7) ≡ true", reachable=True)
    claim("target_no_cutoff", f"not (eqb (target_loop_result {args} 0) 7) ≡ true", reachable=True)
    text += "pub invariant_backedge : (inputs memory : ℕ → ℕ) → source_invariant inputs memory ≡ true → eqb (memory 0) 0 ≡ true → holds (evaluate " + condition + " inputs (execute " + pre + " inputs memory)) ≡ true → source_invariant inputs (execute " + body + " inputs (execute " + pre + " inputs memory)) ≡ true\n"
    text += "invariant_backedge inputs memory invariant running entered = simplify_reflexivity (λ witness. simp (equal_self) (grind only (invariant, running, entered)))\n\n"
    names.append("invariant_backedge")
    for name, step, test, result, proof in [
            ("source_trace", f"source_step {pre} {condition} {body} {ae}", f"source_test {pre} {condition} {ae} (source_entry {args})", "source_loop_result",
             f"source_adequate {a['bound']} {pre} {condition} {body} {ae} (source_entry {args}) (source_no_cutoff " + " ".join(params + hypotheses + ["reach"]) + ")"),
            ("target_trace", f"loop_step {vp} {vc} {vb} {ve}", f"test_condition {vp} {vc} {ve} (target_entry {args})", "target_loop_result",
             f"unroll_adequate {v['bound']} {vp} {vc} {vb} {ve} (target_entry {args}) (target_no_cutoff " + " ".join(params + hypotheses + ["reach"]) + ")")]:
        text += "pub " + name + " : " + binders + " " + " → ".join(ranges + [reach, f"Trace ({step}) ({test}) ({result} {args})"]) + "\n"
        text += name + " " + " ".join(params + hypotheses + ["reach"]) + " = " + proof + "\n\n"
        names.append(name)
    return text, tuple(names)


def generate_loop(observation, ir, profile, function, contract, contracts, directory, antt_root, *, bound=2, loop_bounds):
    source, target = models(observation, ir, profile, function, contract, contracts, bound=bound, loop_bounds=loop_bounds)
    project = write_state_project(observation, ir, profile, function, contract, contracts, source, target, directory, antt_root)
    pairs, mapping = related_objects(source, target), related_inputs(source, target)
    text, names = declarations(source, target, pairs, mapping, namespace="preservation")
    (project / "src/LoopRelations.antt").write_text(text)
    (project / "src/AstLoops.antt").write_bytes(Path(__file__).with_name("AstLoops.antt").read_bytes())
    import cpp_contracts.lifetime as lifetime
    (project / "src/Loops.antt").write_text(Path(lifetime.__file__).with_name("Loops.antt").read_text().replace("cpp_contracts_checked.", "preservation."))
    lib = project / "src/Lib.antt"
    lib.write_text("pub mod Loops\npub mod AstLoops\npub mod LoopRelations\nfrom preservation.Loops use unroll\n" + lib.read_text())
    path = project / "inputs.json"
    metadata = json.loads(path.read_text())
    metadata["coverage"]["source_loop_relation"] = SEMANTICS
    if "restricted-cpp-ast-loop-model-v1" not in metadata["external_assumptions"]:
        metadata["external_assumptions"].append("restricted-cpp-ast-loop-model-v1")
    metadata.update(relation=SEMANTICS, source_loops=source.loops, ir_loops=target.loops,
                    required_theorems=["preservation.ast_to_ir", *("preservation.LoopRelations." + name for name in names)])
    path.write_text(json.dumps(metadata, indent=2))
    return project
