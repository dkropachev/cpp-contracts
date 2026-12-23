"""A source-derived observable entry through the ordinary verification strategy.

The selected function retains its universal IR equality.  The entry supplies
explicit machine-domain arguments, checks the source precondition, and returns
the result modulo 256 as the Linux process status.  This is not a backend proof.
"""

from dataclasses import dataclass, replace
from pathlib import Path

from cpp_contracts.inventory.extract import digest
from cpp_contracts.verification import ScalarStrategy
from cpp_contracts.verification.generate import Unsupported, check_function, contract_expression, rattle_type

from .actions import sha256


@dataclass(frozen=True)
class EntryConfig:
    arguments: tuple[int, ...]

    def __post_init__(self):
        if type(self.arguments) is not tuple or any(type(v) is not int or v < 0 for v in self.arguments):
            raise ValueError("entry arguments must be an immutable tuple of natural numbers")


class ObservableScalarStrategy(ScalarStrategy):
    """Use the public adapter protocol; never replace the concrete proof driver."""

    def __init__(self, entry):
        if type(entry) is not EntryConfig:
            raise ValueError("a concrete immutable EntryConfig is required")
        entry.__post_init__()
        self.entry = entry

    def identity(self):
        self.entry.__post_init__()
        value = {"generator": "cpp_contracts.executable.codegen.observable-scalar-v1",
                 "base": ScalarStrategy.identity(), "arguments": self.entry.arguments,
                 "implementation": sha256(__file__),
                 "observation": "source result modulo 256 returned by main"}
        return {**value, "fingerprint": digest(value)}

    def generate(self, ir, profile_id, function_id, contract, contracts, directory, rattle_root, antt_root):
        self.entry.__post_init__()
        profile = next(p for p in ir["profiles"] if p["id"] == profile_id)
        function = next(f for f in profile["functions"] if f["id"] == function_id)
        check_function(function, contract)
        arguments = self.entry.arguments
        if (len(arguments) != len(function["parameters"])
                or any(value >= 2 ** parameter["type"]["bits"]
                       for value, parameter in zip(arguments, function["parameters"]))):
            raise Unsupported("entry arguments must inhabit every original unsigned parameter type")
        manifest = super().generate(ir, profile_id, function_id, contract, contracts,
                                    directory, rattle_root, antt_root)
        root = Path(directory)
        source = "source" + "".join(" " + str(value) for value in arguments)
        names = {p["name"]: str(value) for p, value in zip(function["parameters"], arguments)}
        pre = " && ".join(contract_expression(node, names, "0")
                          for node in contract["predicates"]["requires"]) or "true"
        post = " && ".join(contract_expression(node, names, "result")
                           for node in contract["predicates"]["ensures"]) or "true"
        assumptions = [f"{value} < {2 ** parameter['type']['bits']}"
                       for value, parameter in zip(arguments, function["parameters"])]
        proof_arguments = "".join(" " + str(value) for value in arguments)
        proof_arguments += "".join(" (grind)" for _ in assumptions) + " entry_precondition"
        obligations = (root / "antt/src/Lib.antt").read_text()
        obligations += (
            f"\nentry_precondition : ({pre}) ≡ true\nentry_precondition = grind\n"
            f"\nentry_contract : (let result : ℕ = {source} in {post}) ≡ true\n"
            f"entry_contract = source_contract{proof_arguments}\n"
        )
        (root / "antt/src/Lib.antt").write_text(obligations)
        # Keep both copies of the actual encoded IR identical.  Only the public
        # Rattle spec needs this additional observable-entry abbreviation.
        with (root / "specs/Lib.antt").open("a") as output:
            output.write(f"\nabbrev pub entry_status : ℕ\nentry_status = ({source}) % 256\n")
        main = root / "src/main.rt"
        program = main.read_text()
        empty_entry = "#[total]\nfn main() {}\n"
        if program.count(empty_entry) != 1 or not program.endswith(empty_entry):
            raise Unsupported("scalar generator no longer exposes the recognized entry boundary")
        call = ", ".join(str(value) + rattle_type(p["type"])
                         for value, p in zip(arguments, function["parameters"]))
        result_type = rattle_type(function["result_type"])
        observable = ("#[total]\nfn main() -> u8\n"
                      "    ensures { result ≡ specs.entry_status }\n"
                      "{\n    let observed = verified(" + call + ");\n"
                      "    return ((observed % 256" + result_type + ") as u8);\n}\n")
        main.write_text(program[:-len(empty_entry)] + observable)
        return replace(manifest, source_contracts=manifest.source_contracts +
                       ("obligations.entry_precondition", "obligations.entry_contract"))
