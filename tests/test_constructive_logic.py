"""Unit and real-tool tests for axiom-clean constructive seplogic cache isolation."""

import copy
import json
from pathlib import Path
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

from cpp_contracts.executable import constructive_logic as cl
from cpp_contracts.executable.constructive_logic import ConstructiveIsolationError
from cpp_contracts.executable.codegen.actions import BackendError, input_snapshot, sha256
from cpp_contracts.executable.codegen import program as prog_mod
from cpp_contracts.executable.codegen.transcript import _GLOBAL


SYNTHETIC_IPROD = """\
-- seplogic.Ra.IProd
from Prim.Axiom use ac
from seplogic.Ra.Category use UraHom
from seplogic.Ra.Constructions use UEmb
use seplogic.Ra.Constructions.Opt
from std.Option use Option, none, some
from seplogic.Ra.Pcs use Pcs

mod _ where
  pub inst_ura : IsUra (IProd A) op (one ε)
  inst_ura = record {}

  mod _ (Iset : IsSet I) where
    pub le_iff : le op f g ↔ ((i : I) → le (opᵢ i) (f i) (g i))
    le_iff = ac
"""

SYNTHETIC_OPT = """\
-- seplogic.Ra.Constructions.Opt
from Prim.Axiom use lem
from seplogic.Ra.Pcs use IsPcs

mod _ where
  pub inst_pcs : IsPcs (Option A) ◌·ᵒ◌
  inst_pcs = record {}

  mod _ (𝓡 : IsRa A ◌·ᴬ◌) where
    unfoldable pub inst_ra : IsRa (Option A) ◌·ᵒ◌
    inst_ra = dite (lem HasIdem HasIdem-prop) yes' no'

  -- (the port's) Lemma 14 as the paper proves it, with no axiom:
  mod _ (𝓡 : IsRa A ◌·ᴬ◌) (dec : Dec) where
    pub inst_ra_of_Dec : IsRa (Option A) ◌·ᵒ◌
    inst_ra_of_Dec = record {}
"""

SYNTHETIC_POS_SHARE = """\
-- seplogic.Ra.Share.Defs.PosShare
from Prim.Axiom use lem
from seplogic.Ra.Pcs use IsPcs

mod _ where
  pub inst_pcs : IsPcs PosShare op
  inst_pcs = record {}

  pub le_iff_le : {s t : PosShare} → le op s t ↔ (s.0 ≤ t.0)
  le_iff_le = dite (lem (s.0 ≡ t.0) set) yes' no'

mod _ {ℓ} {S : Type ℓ} where
  pub top : PosShare
  top = tt
"""


def _write_oantt(path: Path, module: str, *, imports=(), saw=(), body=b"ITEMS", is_part=False):
    lines = [
        "--@ antt-checked 1",
        f"--@ module {module}",
    ]
    for imp in imports:
        lines.append(f"--@ import {imp} 0")
    for s in saw:
        lines.append(f"--@ saw {s} 0")
    if is_part:
        lines.append("--@ part 1")
    lines.append(f"--@ digest xxh64:{module[:16]:0<16}")
    lines.append(f"--@ body {len(body)}")
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(("\n".join(lines) + "\n").encode("utf-8") + body)
    return path


def _make_synthetic_antt_root(root: Path):
    (root / "lib").mkdir(parents=True)
    (root / "port/collections").mkdir(parents=True)
    sep = root / "port/seplogic"
    (sep / "src/Ra/Constructions").mkdir(parents=True)
    (sep / "src/Ra/Share/Defs").mkdir(parents=True)
    (sep / "antt-project.json").write_text(json.dumps({
        "name": "seplogic",
        "mounts": {"std": "../../lib", "collections": "../collections"},
        "axioms": ["Prim.Axiom.ac", "Prim.Axiom.lem"],
    }, indent=2) + "\n")
    (sep / "src/Ra/IProd.antt").write_text(SYNTHETIC_IPROD)
    (sep / "src/Ra/Constructions/Opt.antt").write_text(SYNTHETIC_OPT)
    (sep / "src/Ra/Share/Defs/PosShare.antt").write_text(SYNTHETIC_POS_SHARE)
    return root


class ConstructiveDerivationTests(unittest.TestCase):
    def test_constructive_derivers_remove_only_classical_blocks_and_axioms(self):
        iprod = cl.derive_constructive_iprod(SYNTHETIC_IPROD)
        self.assertNotIn("Prim.Axiom", iprod)
        self.assertIn("pub inst_ura : IsUra (IProd A) op (one ε)", iprod)
        self.assertNotIn("le_iff", iprod)
        self.assertNotIn("UraHom", iprod)

        opt = cl.derive_constructive_opt(SYNTHETIC_OPT)
        self.assertNotIn("Prim.Axiom", opt)
        self.assertIn("pub inst_pcs : IsPcs (Option A)", opt)
        self.assertIn("pub inst_ra_of_Dec", opt)
        self.assertNotIn("unfoldable pub inst_ra :", opt)

        ps = cl.derive_constructive_pos_share(SYNTHETIC_POS_SHARE)
        self.assertNotIn("Prim.Axiom", ps)
        self.assertIn("pub inst_pcs : IsPcs PosShare op", ps)
        self.assertIn("pub top : PosShare", ps)
        self.assertNotIn("le_iff_le", ps)

    def test_constructive_derivers_fail_closed_on_unexpected_upstream_changes(self):
        with self.assertRaises(ConstructiveIsolationError):
            cl.derive_constructive_iprod(SYNTHETIC_IPROD.replace("from Prim.Axiom use ac", ""))
        with self.assertRaises(ConstructiveIsolationError):
            cl.derive_constructive_iprod(SYNTHETIC_IPROD.replace("mod _ (Iset : IsSet I) where", "mod _ other"))
        with self.assertRaises(ConstructiveIsolationError):
            cl.derive_constructive_iprod(SYNTHETIC_IPROD.replace("inst_ura = record {}", "inst_ura = Prim.Axiom.ac"))
        with self.assertRaises(ConstructiveIsolationError):
            cl.derive_constructive_opt(SYNTHETIC_OPT.replace("from Prim.Axiom use lem", ""))
        with self.assertRaises(ConstructiveIsolationError):
            cl.derive_constructive_opt(SYNTHETIC_OPT.replace("lem HasIdem HasIdem-prop", "other"))
        with self.assertRaises(ConstructiveIsolationError):
            cl.derive_constructive_pos_share(SYNTHETIC_POS_SHARE.replace("from Prim.Axiom use lem", ""))
        with self.assertRaises(ConstructiveIsolationError):
            cl.derive_constructive_pos_share(SYNTHETIC_POS_SHARE.replace("lem (s.0 ≡ t.0)", "other"))

    def test_parse_oantt_header_accepts_valid_and_rejects_malformed(self):
        with tempfile.TemporaryDirectory() as td:
            td = Path(td)
            valid = _write_oantt(td / "A.oantt", "A.Mod", imports=("B.Mod",), saw=("C.Mod",))
            hdr = cl.parse_oantt_header(valid)
            self.assertEqual(hdr["module"], "A.Mod")
            self.assertEqual(hdr["imports"], ["B.Mod"])
            self.assertEqual(hdr["saw"], ["C.Mod"])
            self.assertFalse(hdr["is_part"])

            source_only = td / "S.oantt"
            source_only.write_text("--@ antt-source-only 1\n")
            with self.assertRaises(ConstructiveIsolationError):
                cl.parse_oantt_header(source_only)

            missing_body = td / "M.oantt"
            missing_body.write_text("--@ antt-checked 1\n--@ module M\n--@ digest xxh64:0\n")
            with self.assertRaises(ConstructiveIsolationError):
                cl.parse_oantt_header(missing_body)

            sym = td / "link.oantt"
            sym.symlink_to(valid)
            with self.assertRaises(ConstructiveIsolationError):
                cl.parse_oantt_header(sym)


class ConstructiveCacheIsolationHostTests(unittest.TestCase):
    def _fake_invoke_factory(self):
        def fake_invoke(command, cwd, log_path, *, timeout=60, environment=None, **kwargs):
            log_path = Path(log_path)
            if command[1] == "check":
                cache_dir = Path(environment["ANTT_CACHE_DIR"])
                _write_oantt(cache_dir / "seplogic.Ra.IProd.oantt", "seplogic.Ra.IProd",
                             imports=("seplogic.Ra.Pcs",), body=b"CONSTRUCTIVE_IPROD")
                _write_oantt(cache_dir / "seplogic.Ra.Constructions.Opt.oantt", "seplogic.Ra.Constructions.Opt",
                             imports=("seplogic.Ra.Pcs",), body=b"CONSTRUCTIVE_OPT")
                _write_oantt(cache_dir / "seplogic.Ra.Share.Defs.PosShare.oantt", "seplogic.Ra.Share.Defs.PosShare",
                             imports=("seplogic.Ra.Pcs",), body=b"CONSTRUCTIVE_POSSHARE")
                log_path.write_text("admitted\n")
            else:
                log_path.write_text("kernel: new\nkernel: proved\nchecked: 10 items\npassed\n")
            return {
                "command": list(command),
                "cwd": str(cwd),
                "exit_code": 0,
                "status": "checked",
                "log": str(log_path),
                "log_sha256": sha256(log_path),
            }
        return fake_invoke

    def test_prepare_and_verify_constructive_caches_and_all_negative_mutations(self):
        with tempfile.TemporaryDirectory() as td:
            td = Path(td)
            antt_root = _make_synthetic_antt_root(td / "antt")
            antt_bin = td / "bin/antt"
            core_bin = td / "bin/antt-core"
            antt_bin.parent.mkdir(parents=True)
            antt_bin.write_bytes(b"antt")
            core_bin.write_bytes(b"antt-core")
            tools = SimpleNamespace(antt_root=antt_root, antt=antt_bin, antt_core=core_bin, timeout=60)

            exec_root = td / "exec_root"
            logic = exec_root / "checked_linux_logic"
            verdict = exec_root / "checked.verdict.cache"
            _write_oantt(logic / "seplogic.Ra.Pcs.oantt", "seplogic.Ra.Pcs", body=b"PCS")
            _write_oantt(logic / "seplogic.Ra.IProd.oantt", "seplogic.Ra.IProd",
                         imports=("seplogic.Ra.Pcs", "seplogic.Ra.Category"), body=b"CLASSICAL_IPROD")
            _write_oantt(logic / "seplogic.Ra.Constructions.Opt.oantt", "seplogic.Ra.Constructions.Opt",
                         imports=("seplogic.Ra.Pcs",), body=b"CLASSICAL_OPT")
            _write_oantt(logic / "seplogic.Ra.Share.Defs.PosShare.oantt", "seplogic.Ra.Share.Defs.PosShare",
                         imports=("seplogic.Ra.Pcs",), body=b"CLASSICAL_POSSHARE")
            _write_oantt(logic / "seplogic.Ra.Category.oantt", "seplogic.Ra.Category",
                         imports=("seplogic.Ra.Share.Defs.PosShare",), body=b"UNUSED_CATEGORY")
            _write_oantt(logic / "seplogic.Util.Progress.oantt", "seplogic.Util.Progress",
                         imports=("seplogic.Ra.Pcs",), body=b"UNUSED_CLASSICAL_PROGRESS")
            _write_oantt(logic / "RattleSep.Proofs.Model.oantt", "RattleSep.Proofs.Model",
                         imports=("seplogic.Ra.IProd", "seplogic.Ra.Constructions.Opt"), body=b"MODEL")
            _write_oantt(verdict / "Program.oantt", "Program",
                         imports=("RattleSep.Proofs.Model",), body=b"PROGRAM")

            caches = ["checked_linux_logic", "checked.verdict.cache"]
            self.assertTrue(cl.has_upstream_axiom_modules(exec_root, caches))

            orig_logic_snap = input_snapshot(exec_root, {"inputs": caches})
            with patch.object(cl, "invoke", side_effect=self._fake_invoke_factory()):
                effective, record = cl.prepare_constructive_caches(
                    exec_root, caches, tools=tools, output_directory=td / "iso", roots=["Program.theorem"]
                )

            # Original Bazel caches remain 100% untouched
            self.assertEqual(input_snapshot(exec_root, {"inputs": caches}), orig_logic_snap)
            self.assertEqual(effective[1:], ["checked.verdict.cache"])
            self.assertIs(record["allow_axioms_flags_used"], False)
            self.assertEqual(record["replaced_modules_in_closure"],
                             ["seplogic.Ra.Constructions.Opt", "seplogic.Ra.IProd"])
            self.assertEqual(record["pruned_axiom_modules"], ["seplogic.Ra.Share.Defs.PosShare"])
            # Unused classical modules are pruned out of constructive-logic
            clean_dir = Path(record["constructive_logic_cache"])
            self.assertFalse((clean_dir / "seplogic.Util.Progress.oantt").exists())
            self.assertFalse((clean_dir / "seplogic.Ra.Category.oantt").exists())
            self.assertFalse((clean_dir / "seplogic.Ra.Share.Defs.PosShare.oantt").exists())
            self.assertTrue((clean_dir / "seplogic.Ra.IProd.oantt").read_bytes().endswith(b"CONSTRUCTIVE_IPROD"))
            self.assertTrue((clean_dir / "seplogic.Ra.Constructions.Opt.oantt").read_bytes().endswith(b"CONSTRUCTIVE_OPT"))
            self.assertTrue((clean_dir / "RattleSep.Proofs.Model.oantt").read_bytes().endswith(b"MODEL"))

            # Verification passes cleanly
            self.assertTrue(cl.verify_constructive_isolation(
                record, root=exec_root, original_caches=caches, antt_root=antt_root
            ))

            # Negative 1: tampering allow_axioms_flags_used or fingerprint fails closed
            bad = copy.deepcopy(record)
            bad["allow_axioms_flags_used"] = True
            with self.assertRaises(ConstructiveIsolationError):
                cl.verify_constructive_isolation(bad, root=exec_root, original_caches=caches, antt_root=antt_root)
            bad_fp = copy.deepcopy(record)
            bad_fp["isolation_fingerprint"] = "0" * 64
            with self.assertRaises(ConstructiveIsolationError):
                cl.verify_constructive_isolation(bad_fp, root=exec_root, original_caches=caches, antt_root=antt_root)

            # Negative 2: mutating upstream seplogic source fails closed
            up_iprod = antt_root / "port/seplogic/src/Ra/IProd.antt"
            orig_up = up_iprod.read_text()
            try:
                up_iprod.write_text(orig_up + "\n-- mutated\n")
                with self.assertRaisesRegex(ConstructiveIsolationError, "upstream seplogic source changed"):
                    cl.verify_constructive_isolation(record, root=exec_root, original_caches=caches, antt_root=antt_root)
            finally:
                up_iprod.write_text(orig_up)

            # Negative 3: mutating constructive .oantt on disk fails closed
            clean_iprod = clean_dir / "seplogic.Ra.IProd.oantt"
            orig_ci = clean_iprod.read_bytes()
            try:
                clean_iprod.write_bytes(orig_ci + b"X")
                with self.assertRaisesRegex(ConstructiveIsolationError, "constructive logic cache file changed"):
                    cl.verify_constructive_isolation(record, root=exec_root, original_caches=caches, antt_root=antt_root)
            finally:
                clean_iprod.write_bytes(orig_ci)

            # Negative 4: mutating unreplaced module in original checked_linux_logic fails closed
            orig_pcs = logic / "seplogic.Ra.Pcs.oantt"
            orig_pcs_bytes = orig_pcs.read_bytes()
            try:
                orig_pcs.write_bytes(orig_pcs_bytes + b"!")
                with self.assertRaisesRegex(ConstructiveIsolationError, "unreplaced logic module disagrees"):
                    cl.verify_constructive_isolation(record, root=exec_root, original_caches=caches, antt_root=antt_root)
            finally:
                orig_pcs.write_bytes(orig_pcs_bytes)

            # Negative 5: downstream cache containing an upstream classical module fails closed
            _write_oantt(verdict / "seplogic.Ra.IProd.oantt", "seplogic.Ra.IProd", body=b"SNEAKY")
            with patch.object(cl, "invoke", side_effect=self._fake_invoke_factory()):
                with self.assertRaisesRegex(ConstructiveIsolationError, "unexpectedly contains upstream axiom module"):
                    cl.prepare_constructive_caches(
                        exec_root, caches, tools=tools, output_directory=td / "iso2", roots=["Program.theorem"]
                    )

    def test_program_reader_refuses_global_axiom_rejection_exit_1(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            cache = root / "cache"
            cache.mkdir()
            item = {"name": "code", "private": False, "axiom": False, "kind": "def",
                    "kernel": {"def": "Quoted-checked.code"}}
            interface = {"exports": [{"spelling": "code", "global": 0, "pub": True}], "globals": [item]}
            (cache / "Quoted-checked.oantt").write_text(
                f"--@ module Quoted-checked\n--@ library Quoted-checked\n--@ interface {json.dumps(interface)}\n"
            )
            mir = {"main": 7, "max_type_depth": 128,
                   "layer_match": {"main": 7, "ordered_layers": [{"crate": "checked", "lower": None}]}}
            statement = prog_mod._statement(cache, mir)
            summary = ('"cache": 1 module checked; not checked: 0 files with statements alone, '
                       '0 second files with the same items; not read: 0 other files')
            census = "-- it rests on 3 other items; items that took an answer from native code: 1; axioms: none"

            # Exit 0 passes
            ok_log = root / "ok.log"
            ok_log.write_text("\n".join([
                "kernel: new", summary, "kernel: proved", summary,
                "checked: 5 items", statement, census, "passed",
            ]) + "\n")
            parsed = prog_mod._read(root, ["cache"], mir, {
                "log": str(ok_log), "log_sha256": sha256(ok_log), "exit_code": 0,
            })
            self.assertEqual(parsed["kernel_exit"], 0)
            self.assertFalse(parsed["global_rejection"])

            # Exit 1 with global axiom guard rejection MUST FAIL CLOSED in Program check!
            rej_log = root / "rej.log"
            rej_log.write_text("\n".join([
                "kernel: new", summary, "kernel: proved", summary,
                "checked: 5 items", statement, census, _GLOBAL,
            ]) + "\n")
            with self.assertRaisesRegex(BackendError, "exit 0 with zero axioms is required"):
                prog_mod._read(root, ["cache"], mir, {
                    "log": str(rej_log), "log_sha256": sha256(rej_log), "exit_code": 1,
                })


if __name__ == "__main__":
    unittest.main()
