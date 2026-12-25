"""Independent source rule for an explicitly observed pinned compiler primitive.

The public producer contributes facts, never a callable body or source behavior.
The source rule below evaluates the actual argument and changes its category
under the named frontend assumption. It never reads V to construct the source.
"""
import gzip
import json
from pathlib import Path

from cpp_contracts.ir import validate_builtin_call_descriptor, validate_builtin_capture_receipt
from cpp_contracts.verification.check import VerificationError, file_hash

from .generate import Unsupported
from .records import AstRecords

ASSUMPTION = "clang-ca7933-builtin-move-998-v1"


def source_span(source):
    return {edge: {key: source[edge][key] for key in ("file", "offset")} for edge in ("begin", "end")}


class AstBuiltinRecords(AstRecords):
    def __init__(self, observation):
        self.builtin_targets = tuple(observation["native_builtin_targets"])
        self.builtin_calls = []
        super().__init__(observation)

    def record_operand(self, node):
        if node["kind"] != "CallExpr" or node.get("callee") not in self.builtin_targets:
            return super().record_operand(node)
        definition = self.definitions[self.functions[-1]]
        candidates = [fact for fact in definition.get("native_builtin_calls", ())
                      if fact["callee"]["source_id"] == node["callee"]
                      and fact["source"]["begin"]["expansion"] == source_span(node["source"])["begin"]
                      and fact["source"]["end"]["expansion"] == source_span(node["source"])["end"]]
        if len(candidates) != 1 or node.get("arguments") is None or len(node["arguments"]) != 1:
            raise Unsupported("source builtin has no unique original native call/argument observation")
        fact = candidates[0]
        validate_builtin_call_descriptor(fact)
        argument = node["arguments"][0]
        span = source_span(argument["source"])
        if (fact["builtin"] != {"id": 998, "symbol": "BImove"} or fact["body_claim"] != "none"
                or fact["owner"]["source_id"] != self.functions[-1]
                or fact["source_context"]["context"] != definition["context"]
                or fact["native_call"]["value_category"] != "xvalue"
                or any(fact["source"][edge][mode] != source_span(node["source"])[edge]
                       or fact["arguments"][0]["source"][edge][mode] != span[edge]
                       for edge in ("begin", "end") for mode in ("spelling", "expansion"))):
            raise Unsupported("source builtin owner, category or exact nonmacro source spans differ")
        # Recursive source evaluation retains ordinary helper effects/throws.
        pre, binding = self.record_operand(argument)
        pointee = fact["result"].get("pointee", {})
        if (self.record_type(node["type"].get("referent", node["type"])) != binding["type"]
                or pointee.get("kind") != 105 or pointee.get("declaration_usr") != binding["type"]["usr"]
                or pointee.get("cpp") != binding["type"]["cpp"] or pointee.get("const") or pointee.get("volatile")):
            raise Unsupported("source builtin result differs from the original canonical argument record")
        self.builtin_calls.append({"descriptor": fact, "source": node["source"],
                                   "argument_source": argument["source"], "call_context": self.context()})
        return pre, binding


def source_model(observation):
    return AstBuiltinRecords(observation) if observation.get("native_builtin_targets") else AstRecords(observation)


def related_calls(source, target):
    """Join factual occurrences only AFTER both programs were built independently."""
    from cpp_contracts.ir.schema import walk_nodes
    from .closure import ir_context
    pairs = []
    for call in getattr(source, "builtin_calls", ()):
        context = ir_context(call["call_context"], target)
        nodes = [node for node in walk_nodes(target.functions[context["functions"][-1]]["body"])
                 if node["op"] == "builtin-record-alias" and node["descriptor"] == call["descriptor"]
                 and node["source"] == call["source"] and node["argument_source"] == call["argument_source"]]
        if len(nodes) != 1:
            raise Unsupported("original source builtin has no unique same-descriptor actual V occurrence")
        pairs.append({"source_descriptor": call["descriptor"]["id"], "ir_node": nodes[0]["id"], "call_context": context})
    expected = []
    for binding in target.call_bindings:
        expected.extend({"source_descriptor": node["descriptor"]["id"], "ir_node": node["id"],
                         "call_context": binding["call_context"]}
                        for node in walk_nodes(target.functions[binding["function_id"]]["body"])
                        if node["op"] == "builtin-record-alias")
    if sorted(json.dumps(item, sort_keys=True) for item in pairs) != sorted(json.dumps(item, sort_keys=True) for item in expected):
        raise Unsupported("source builtin occurrence relation does not cover every actual V invocation context")
    return pairs


def retain_receipts(directory, name, groups, ast):
    """Keep complete raw observations separate from stable source semantics."""
    path = Path(directory) / name
    with gzip.open(path, "wt") as stream:
        json.dump(groups, stream)
    entry = {"file": str(path), "sha256": file_hash(path)}
    validate_receipts(entry, ast)
    return entry


def validate_receipts(entry, ast):
    if not isinstance(entry, dict) or not isinstance(entry.get("file"), str) or not isinstance(entry.get("sha256"), str):
        raise VerificationError("independent source builtin raw receipt reference is invalid")
    path = Path(entry["file"])
    if path.is_symlink() or not path.is_file() or file_hash(path) != entry["sha256"]:
        raise VerificationError("independent source builtin raw receipts are stale")
    facts = {(fact["id"], fact["fingerprint"]): fact for profile in ast["profiles"]
             for observation in profile["observations"] for fact in observation.get("native_builtin_calls", ())}
    with gzip.open(path, "rt") as stream:
        groups = json.load(stream)
    if not isinstance(groups, list) or not groups or any(not isinstance(group, list) for group in groups):
        raise VerificationError("independent source builtin raw receipt archive is malformed")
    covered = set()
    for group in groups:
        for receipt in group:
            if not isinstance(receipt, dict) or not isinstance(receipt.get("calls"), list) or not receipt["calls"]:
                raise VerificationError("raw builtin receipt lacks call descriptors")
            for call in receipt["calls"]:
                if not isinstance(call, dict) or "id" not in call or "fingerprint" not in call:
                    raise VerificationError("raw builtin receipt call entry is malformed")
                key = (call["id"], call["fingerprint"])
                fact = facts.get(key)
                if fact is None:
                    raise VerificationError("raw builtin receipt is not bound to an original source descriptor")
                validate_builtin_capture_receipt(receipt, descriptor=fact)
                covered.add(key)
    if covered != set(facts):
        raise VerificationError("raw builtin receipts do not cover every observed source descriptor")
