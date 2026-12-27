"""Dual-kernel refinement at the loaded entry of a closed Rust enum predicate."""

from hashlib import sha256
import json
import re

from ..rust_frontend import linked_tag, runtime_link
from ..rust_frontend.static_link import require
from ..shared import scalar
from ..shared.schema import canonical_digest
from . import trace, transfer
from .check import file_hash, implementation_identity

PROJECT = "loaded"
PREMISES = [
    "Pinned rustc name resolution, standard matches! expansion, typed enum projection, layout and MIR serialization.",
    "Faithful rustc and linker inventories, observed function address and process readback.",
    "Correct scalar lowering, ELF parser, restricted instruction decoder, arithmetic, AnTT elaborator and kernels.",
    "Linux x86-64. Entry at the observed immutable RX mapping with no interference or signals.",
    "RDI points to a valid shared u16 enum outside the private red zone. AL carries the bool result.",
    "Valid return address, private stack and red zone, ordinary instruction and memory service.",
]


def _source(unit, source):
    receipt = unit["source_receipt"]
    projection, = receipt["parameter_projections"]
    enum = projection["source_type"].removeprefix("&").split("::")[-1]
    name = receipt["def_path"].split("::")[-1]
    parsed = re.fullmatch(r"pub fn (\w+)\(&self\) -> bool \{\s*matches!\(self, (\w+)::(\w+) \| (\w+)::(\w+)\)\s*\}",
                          source)
    require(parsed and parsed[1] == name and parsed[2] == parsed[4] == enum
            and sha256(source.encode()).hexdigest() == unit["freshness"]["source_fingerprint"],
            "different enum predicate source")
    tags = {v["name"]: v["tag"] for v in projection["variants"]}
    require(len(set(tags.values())) == len(tags) == len(projection["variants"]) and 1 <= len(tags) <= 64
            and all(type(t) is int and 0 <= t < 65536 for t in tags.values()), "invalid fieldless tag projection")
    return dict(tags=sorted(tags.values()), accepted=[tags[parsed[3]], tags[parsed[5]]])


def _certificate(spec, theorem):
    """Finite elimination over the actual variant set. Invalid Rust values have no premise."""
    unit = spec["unit"]
    param, = unit["parameters"]
    program = scalar.SharedSerialize(unit).code(unit["body"])
    post = scalar._contract_boolean(unit, "ensures", {param["name"]: "tag"}, "result")
    first, second = spec["source"]["accepted"]
    lines = ["pub mod Scalar", scalar.SCALAR_IMPORTS,
             scalar.SCALAR_RULES.replace("from Scalar use", "from loaded.Scalar use"),
             "abbrev pub mir : Code", "mir = " + program,
             "abbrev pub source : ℕ → ℕ",
             f"source tag = cond (eqb tag {first} || eqb tag {second}) 1 0",
             "abbrev pub machine : ℕ → ℕ", "machine tag = " + spec["loaded"]["expression"],
             "abbrev pub agrees : ℕ → Bool",
             "agrees tag = let result : ℕ = run mir (λ i. cond (eqb i 0) tag 0) in "
             "succeeds mir (λ i. cond (eqb i 0) tag 0) && "
             f"({post}) && eqb result (source tag) && eqb result (machine tag)"]
    goals = {}
    for tag in spec["source"]["tags"]:
        name = "variant" + str(tag)
        goals[name] = f"agrees {tag} ≡ true"
        lines.extend([f"pub {name} : {goals[name]}", f"{name} = grind"])
    return trace.render_certificate(lines, goals, theorem)


def verify_entry(directory, profile, name, *, source, record, runtime, build, lock, tools):
    """Prove the public function at entry. This does not prove its callers or startup."""
    folder = directory / "proof"
    folder.mkdir()
    key, instance, item, unit, _ = linked_tag.predicate(profile, name)
    require(item["symbol"] == record["function"]["name"] and build["profile"] == profile["id"]
            and build["inventory"] == canonical_digest(profile), "different profile or provider")
    image = directory / "image"

    def derive():
        observed = runtime_link.observe(image, {"tag": record})
        require(observed == runtime,
                "changed linked program or provider")
        return dict(build=build, name=name, definition=key, instance=instance, symbol=item["symbol"],
                    unit=unit, source=_source(unit, source), runtime=canonical_digest(runtime),
                    executable=observed["image"]["sha256"], record=record, premises=PREMISES,
                    loaded=linked_tag.loaded(image, profile["id"], observed, record))

    def binding(spec):
        return dict(spec=canonical_digest(spec), lock=file_hash(lock), tools=transfer._identity(lock, tools),
                    implementation=implementation_identity()["fingerprint"])

    spec = derive()
    (folder / "spec.json").write_text(json.dumps(spec, sort_keys=True, indent=2) + "\n")
    inputs = binding(spec)
    fingerprint = canonical_digest(inputs)
    theorem = "checked_" + fingerprint
    proof = dict(kind="loaded-rust-predicate", binding=inputs, fingerprint=fingerprint, kernels={},
                 theorem=PROJECT + "." + theorem, premises=PREMISES, executable="unproved")
    transfer.check_certificate(proof, folder, tools, theorem, _certificate(spec, theorem),
                               project=PROJECT, modules=[scalar.SCALAR_ANTT_PATH])
    require(binding(derive()) == inputs, "changed loaded entry during proof")
    transfer.check_certificate_freshness(proof, folder)
    proof.update(entry="conditional", passed=True, definition=key, instance=instance,
                 symbol=spec["symbol"], executable_sha256=spec["executable"], variants=spec["source"]["tags"])
    (folder / "report.json").write_text(json.dumps(proof, indent=2) + "\n")
    transfer.certificate_digest(folder, proof, PROJECT)
    return proof
