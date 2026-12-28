"""Provider substitution, operand multiplicity and conditional source replay."""

from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

from cpp_contracts.rust_frontend.coverage import PINNED_NIGHTLY, _external_providers, inventory_workspace
from cpp_contracts.rust_frontend.external import RustExtractionError, external_index, external_plan
from cpp_contracts.verification.external import RULES, _generate, verify_external
from cpp_contracts.verification.trace import TransferFailure
from cpp_contracts.verification.transfer import certificate_digest, check_certificate
from tests.test_rust_source_proofs import ROOT, TOOLS


def capture(provider):
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        (root / "Cargo.toml").write_text('[workspace]\nmembers=["api","dep"]\nresolver="2"\n')
        for crate, manifest, source in (
            ("dep", "[features]\nfast=[]", provider),
            ("api", '[dependencies]\ndep={path="../dep",features=["fast"]}', """
                pub fn consume(x: u64, y: u64) -> u64 {
                    let a = dep::target(x, y);
                    dep::target(a, x)
                }
                pub fn address() -> fn(u64, u64) -> u64 { dep::target }
                pub fn generic(a: u8, b: u16) -> (u8, u16) {
                    (dep::item(a), dep::item(b))
                }
            """),
        ):
            path = root / crate
            (path / "src").mkdir(parents=True)
            (path / "Cargo.toml").write_text(
                f'[package]\nname="{crate}"\nversion="1.0.0"\nedition="2021"\n{manifest}\n')
            (path / "src/lib.rs").write_text(source)
        subprocess.run(["cargo", "+" + PINNED_NIGHTLY, "generate-lockfile", "--offline"], cwd=root, check=True)
        return inventory_workspace(root / "Cargo.toml", packages=["api"])["profiles"]


def definitions(profile):
    return {v["name"]: k for k, v in profile["definitions"].items()}


def laws(profile):
    row = profile["definitions"][definitions(profile)["api::consume"]]
    call = row["boundaries"]["calls"][0]
    identity = call["external"]["identity"]
    provider = profile["providers"][row["unit"]][identity["provider"]]
    scope = {key: provider[key] for key in ("crate", "crate_hash", "features", "package_id")}
    pure = dict(scope=scope, progress="finite", errors=[], writes=[], panic=False, unwind=False, result="u64")
    inner = dict(pure, name="dep::item::<u64>", expression=0, inputs=["u64"])
    outer = dict(pure, name="dep::target", expression=dict(call="inner", args=[0]),
                 targets={call["target"]: identity["type_id"]}, inputs=["u64", "u64"],
                 substitution="[]", signature="fn(u64, u64) -> u64")
    return {("dep::target", "[]"): dict(summary="outer", premises=["inner", "outer"], result=dict(type="u64", arg=0))}, dict(inner=inner, outer=outer)


SOURCE = """
pub fn target(x: u64, y: u64) -> u64 { item(x) }
pub fn item<T>(x: T) -> T { x }
"""


class ArchiveIdentity(unittest.TestCase):
    def test_only_paired_workspace_member_names_are_normalized(self):
        def entry(label, content):
            header = label.ljust(48) + str(len(content)).encode().ljust(10) + b"`\n"
            return header + content + (b"\n" if len(content) % 2 else b"")

        def sample(suffix, *, cgu=b"a"*25, body=b"data", ref=None, tail=b""):
            name = b"api-0123456789abcdef." + cgu + b"." + suffix + b".rcgu.o"
            payload = bytes([len(name)]) + (ref or name) + tail
            return (b"!<arch>\n" + entry(b"//", name + b"/\n") + entry(b"lib.rmeta-link/", payload)
                    + entry(b"/0", body))

        def observed(data, selected):
            with tempfile.TemporaryDirectory() as temp:
                path = Path(temp) / "libapi.rlib"
                path.write_bytes(data)
                artifact = dict(selected=selected, crate="api", features=[], profile={}, package_id="path+file:///api")
                records = {"id": dict(paths=[path], crate="api")}
                event = (json.dumps(artifact), path.parent / "Cargo.toml", (path,))
                return _external_providers(records, {path: event}, {}, {})["id"]["files"][path.name]

        first = sample(b"123abcd")
        second = sample(b"765wxyz")
        digest = observed(first, True)
        self.assertEqual(digest, observed(second, True))
        self.assertEqual(sha256(first).hexdigest(), observed(first, False))
        self.assertNotEqual(observed(first, False), observed(second, False))
        for changed in (sample(b"123abcd", body=b"code"), sample(b"123abcd", cgu=b"b"*25),
                        sample(b"123abcd", tail=b"more"), sample(b"765wxyz", ref=b"x"*62)):
            self.assertNotEqual(digest, observed(changed, True))
        self.assertNotEqual(observed(sample(b"123abcd", body=b"123abcd"), True),
                            observed(sample(b"765wxyz", body=b"765wxyz"), True))


class ExternalTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.profiles = capture(SOURCE)

    def test_each_occurrence_and_substitution(self):
        for profile in self.profiles:
            groups, uses = external_index(profile)
            owners = definitions(profile)
            for kind in ("call", "function-item"):
                sites = uses[owners["api::consume"], kind, "dep::target"]
                self.assertEqual([s["position"] for s in sites], [0, 1])
                self.assertEqual(sites[0]["group"], sites[1]["group"])
            group = groups[sites[0]["group"]]
            provider = profile["providers"][group["unit"]][group["provider"]]
            self.assertEqual(provider["features"], ["fast"])
            self.assertTrue(any(k.endswith(".rlib") for k in provider["files"]))
            address, = uses[owners["api::address"], "function-item", "dep::target"]
            self.assertLess(address["position"], 0)
            generic = uses[owners["api::generic"], "call", "dep::item"]
            self.assertEqual({groups[s["group"]]["substitution"] for s in generic}, {"[u8]", "[u16]"})
            self.assertEqual(len(external_plan(profile, *laws(profile))["claims"]), 2)

    def test_recompile_same_function_name_with_different_body(self):
        for original, replaced in zip(self.profiles, capture(SOURCE.replace("item(x)", "item(y)")), strict=True):
            with self.assertRaisesRegex(RustExtractionError, "substituted provider"):
                external_plan(replaced, *laws(original))

    def test_invalid_transitive_and_call_demands(self):
        profile = self.profiles[0]
        required, trusted = laws(profile)
        for change in (dict(progress="unknown"), dict(errors=["failure"]), dict(panic=True),
                       dict(unwind=True), dict(writes=["global"])):
            with self.subTest(change=change), self.assertRaisesRegex(RustExtractionError, "insufficient"):
                external_plan(profile, required, dict(trusted, inner=dict(trusted["inner"], **change)))
        for change, error in ((dict(expression=dict(call="inner", args=[1])), "different caller"),
                              (dict(expression=0), "different provider closure"), (dict(signature="wrong"), "signature"),
                              (dict(inputs=["u64"]), "wrong external arguments")):
            with self.assertRaisesRegex(RustExtractionError, error):
                external_plan(profile, required, dict(trusted, outer=dict(trusted["outer"], **change)))
        del trusted["inner"]
        with self.assertRaisesRegex(RustExtractionError, "missing or recursive"):
            external_plan(profile, required, trusted)

    def test_reference_and_use_must_agree(self):
        profile = deepcopy(self.profiles[0])
        profile["definitions"][definitions(profile)["api::address"]]["boundaries"]["references"].clear()
        with self.assertRaisesRegex(RustExtractionError, "missing external occurrence"):
            external_index(profile)

    @unittest.skipUnless(TOOLS.antt.is_file() and TOOLS.antt_core.is_file(), "requires pinned proof image")
    def test_kernel_replay_rejects_substituted_argument(self):
        with tempfile.TemporaryDirectory() as work:
            for profile in self.profiles:
                root = Path(work) / profile["id"]
                proof = verify_external(profile, *laws(profile), ROOT / "environment/toolchain.lock.json", root, TOOLS)
                certificate_digest(root, proof, "external")
                self.assertEqual(set(proof["kernels"]), {"new", "proved"})
            plan = external_plan(profile, *laws(profile))
            plan["assumptions"]["outer"]["expression"]["args"] = [1]
            source, _ = _generate(plan, "bad")
            root = Path(work) / "bad"
            root.mkdir()
            (root / "spec.json").write_text("{}")
            with self.assertRaises(TransferFailure) as failure:
                check_certificate({"kernels": {}}, root, TOOLS, "bad", source, project="external", modules=[RULES])
            self.assertEqual(failure.exception.stage, "elaboration")
            self.assertIn("TypeMismatch", (root / "antt.log").read_text())
