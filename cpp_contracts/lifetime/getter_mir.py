"""Independent Rattle translation of a direct const unsigned getter.

The input is a reviewed member projection and a second Clang observation of
the same method. This module generates proof obligations, never a verdict.
"""
import json
from pathlib import Path

from cpp_contracts.inventory import canonical_identity
from cpp_contracts.inventory.extract import digest
from cpp_contracts.verification.backend import RATTLE_BUILD_FILE, rattle_module_file
from cpp_contracts.verification.strategy import GeneratedProject, validate_manifest
from .algebra import serialize
from .borrowed_capture import BorrowedCapture
from .member import lower_member, require
from .schema import implementation_identity

SEMANTICS = "cpp-contracts.direct-getter-component.v1"


def capture_read(clang, tu, context, method):
    """Read the target independently, without using the lifetime Code or layout."""
    c = clang
    cap = BorrowedCapture(c, tu, context)
    require(c.kind(method) == "CXXMethod" and c.isCursorDefinition(method)
            and cap.signature(method) == "unsigned long () const noexcept"
            and not c.CXXMethod_isStatic(method) and not c.CXXMethod_isVirtual(method),
            "expected a direct const unsigned long getter")
    node = method
    for kind in ("CompoundStmt", "ReturnStmt", "UnexposedExpr", "MemberRefExpr"):
        items = c.children(node)
        if kind == "CompoundStmt":
            items = [x for x in items if c.kind(x) not in {"TypeRef", "NamespaceRef"}]
        require(len(items) == 1 and c.kind(items[0]) == kind, "unsupported Rattle getter body")
        node = items[0]
    field = c.getCursorReferenced(node)
    owner = c.getCursorSemanticParent(method)
    require(not c.children(node) and c.kind(field) == "FieldDecl"
            and cap.usr(c.getCursorSemanticParent(field)) == cap.usr(owner)
            and cap.signature(node) == "const unsigned long" and cap.signature(field) == "unsigned long"
            and not c.Cursor_isBitField(field) and not c.CXXField_isMutable(field)
            and c.Type_getSizeOf(c.getCursorType(field)) == 8, "expected a direct u64 field")
    bits = c.Cursor_getOffsetOfField(field)
    require(0 <= bits and bits % 8 == 0 and bits // 8 + 8 <= c.Type_getSizeOf(c.getCursorType(owner)),
            "invalid Rattle getter offset")
    return dict(id=canonical_identity(c, method, context)[0], usr=cap.usr(method),
                source=cap._source(method), owner=cap.usr(owner), field=cap._declaration(field),
                address=8 + bits // 8)


def _rattle(address):
    return f"""#![targets("x86_64-linux")]

#[total]
pub fn verified(value: u64, framed: u64, index: u64) -> u64
    ensures {{ result ≡ specs.source value framed index }}
{{
    if index == 3u64 {{ 0u64 }}
    else if index == 1u64 {{ value }}
    else if index == 0u64 {{ 1u64 }}
    else if index == {address}u64 {{ value }}
    else {{ framed }}
}}

#[total]
fn main() {{}}
"""


def generate(projection, read, *, reviewed_digest, directory, rattle_root, antt_root):
    usr = read["usr"]
    lowered = lower_member(projection, usr, reviewed_digest=reviewed_digest)
    method = projection["methods"][usr]
    layout = projection["layout"]
    field = read["field"]
    address = read["address"]
    node = method["body"]
    for kind in ("ReturnStmt", "UnexposedExpr", "MemberRefExpr"):
        require(len(node["children"]) == 1 and node["children"][0]["kind"] == kind,
                "source projection is not a direct read")
        node = node["children"][0]
    require(not node["children"] and node["usr"] == field["usr"]
            and field["kind"] == "FieldDecl" and not field["bit_field"]
            and field["canonical_signature"] == method["result"] == "unsigned long"
            and field["size_bytes"] == 8 and method["source"]["canonical_signature"] == "unsigned long () const noexcept"
            and field["observation_id"] == digest({k: v for k, v in field.items() if k != "observation_id"})
            and not lowered["assumptions"] and read["id"] == method["id"]
            and read["source"] == method["source"]
            and read["owner"] == layout["identity"]["usr"] == field["parent_usr"]
            and field["usr"] in layout["fields"]
            and field["offset_bits"] == 8 * layout["fields"][field["usr"]]["offset"]
            and type(address) is int and 8 <= address < 2**64 and (address - 8) * 8 == field["offset_bits"],
            "getter observation does not match source")
    inputs = dict(projection=projection, read=read, implementation=implementation_identity()["fingerprint"])
    spec = f"""pub mod Lifetime
from Prim.Native.Nat use ℕ
from cpp_contracts_checked.Lifetime use Code, finish, cell, literal, run, put

abbrev pub program : Code
program = {serialize(lowered["program"])}

abbrev pub source : ℕ → ℕ → ℕ → ℕ
source value framed index = run program (λ _. 0) (put (λ _. framed) {address} value) index
"""
    obligations = f"""from Prim.Native.Nat use ℕ
from std.Path use ◌≡◌, refl
from cpp_contracts_checked use program, source
from cpp_contracts_checked.Lifetime use run, put

pub source_contract : (m : ℕ → ℕ) →
    run program (λ _. 0) m ≡ put (put (put m 0 1) 1 (m {address})) 3 0
source_contract m = refl

pub source_frame : (m : ℕ → ℕ) (value i : ℕ) →
    run program (λ _. 0) (put m {address} value) i ≡ source value (m i) i
source_frame m value i = refl
"""
    lib = Path(antt_root).resolve() / "lib"
    mounts = dict(std=str(lib), native=str(lib / "native"))

    def project(name, **extra):
        return json.dumps({"name": name, "mounts": {**mounts, **extra}, "native-extensions": ["nat"]})

    algebra = Path(__file__).with_name("Lifetime.antt").read_text()
    files = {
        "BUILD.bazel": RATTLE_BUILD_FILE, "MODULE.bazel": rattle_module_file(rattle_root),
        "src/main.rt": _rattle(address),
        "proofs/Lib.antt": "pub from Rattle.core.specs.Lemmas.Auto use auto as default_tactic\n",
        "specs/Lib.antt": spec.replace("cpp_contracts_checked.", "Rattle.checked.specs."),
        "specs/Lifetime.antt": algebra,
        "specification/inputs/getter.json": json.dumps(inputs, sort_keys=True, indent=2),
        "specification/antt-project.json": project("cpp_contracts_checked"),
        "specification/src/Lib.antt": spec, "specification/src/Lifetime.antt": algebra,
        "antt/antt-project.json": project("obligations", cpp_contracts_checked="../specification"),
        "antt/src/Lib.antt": obligations,
    }
    directory = Path(directory)
    directory.mkdir(parents=True)
    for name, content in files.items():
        path = directory / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(content)
    manifest = GeneratedProject(1, SEMANTICS, digest(inputs), tuple(files),
                                ("obligations.source_contract", "obligations.source_frame"))
    return validate_manifest(manifest, semantics=SEMANTICS, input_fingerprint=digest(inputs), project=directory)
