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
from cpp_contracts.executable.codegen import check as codegen_check
from cpp_contracts.executable.codegen import program as prog_mod
from cpp_contracts.executable.codegen.transcript import _GLOBAL
from cpp_contracts.inventory.extract import digest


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
    (root / "lib/Lib.antt").write_text("-- pinned std lib\n")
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


def _rehash_isolation(record):
    updated = copy.deepcopy(record)
    updated["isolation_fingerprint"] = digest({k: v for k, v in updated.items() if k != "isolation_fingerprint"})
    return updated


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

    def test_blocking_fail_closed_guards_for_antt_root_overlay_checks_clean_logic_and_duplicates(self):
        with tempfile.TemporaryDirectory() as td:
            td = Path(td)
            repo = td / "repo"
            antt_root = _make_synthetic_antt_root(repo / "antt")
            rattle_bin = repo / "rattle/build/rattle"
            rattle_bin.parent.mkdir(parents=True)
            rattle_bin.write_bytes(b"rattle-bin")
            antt_bin = td / "bin/antt"
            core_bin = td / "bin/antt-core"
            antt_bin.parent.mkdir(parents=True)
            antt_bin.write_bytes(b"antt-bin")
            core_bin.write_bytes(b"antt-core-bin")
            tools = SimpleNamespace(antt_root=antt_root, antt=antt_bin, antt_core=core_bin, timeout=60)
            expected_lib = {"lib/Lib.antt": sha256(antt_root / "lib/Lib.antt")}
            core_ident = {"file": str(core_bin.resolve()), "sha256": sha256(core_bin)}
            antt_ident = {"file": str(antt_bin.resolve()), "sha256": sha256(antt_bin)}

            exec_root = td / "exec_root"
            logic = exec_root / "checked_linux_logic"
            verdict = exec_root / "checked.verdict.cache"
            _write_oantt(logic / "seplogic.Ra.Pcs.oantt", "seplogic.Ra.Pcs", body=b"PCS")
            _write_oantt(logic / "seplogic.Ra.IProd.oantt", "seplogic.Ra.IProd",
                         imports=("seplogic.Ra.Pcs",), body=b"CLASSICAL_IPROD")
            _write_oantt(logic / "seplogic.Ra.Constructions.Opt.oantt", "seplogic.Ra.Constructions.Opt",
                         imports=("seplogic.Ra.Pcs",), body=b"CLASSICAL_OPT")
            _write_oantt(logic / "seplogic.Ra.Share.Defs.PosShare.oantt", "seplogic.Ra.Share.Defs.PosShare",
                         imports=("seplogic.Ra.Pcs",), body=b"CLASSICAL_POSSHARE")
            _write_oantt(logic / "RattleSep.Proofs.Model.oantt", "RattleSep.Proofs.Model",
                         imports=("seplogic.Ra.IProd", "seplogic.Ra.Constructions.Opt"), body=b"MODEL")
            _write_oantt(verdict / "Program.oantt", "Program",
                         imports=("RattleSep.Proofs.Model",), body=b"PROGRAM")
            caches = ["checked_linux_logic", "checked.verdict.cache"]

            with patch.object(cl, "invoke", side_effect=self._fake_invoke_factory()):
                effective, record = cl.prepare_constructive_caches(
                    exec_root, caches, tools=tools, output_directory=td / "iso", roots=["Program.theorem"]
                )

            # Baseline valid verification with full bindings
            self.assertTrue(cl.verify_constructive_isolation(
                record, root=exec_root, original_caches=caches, antt_root=antt_root,
                core_binary=core_ident, antt_binary=antt_ident, expected_antt_library=expected_lib,
            ))

            # --- Finding 1: antt_root binding ---
            # 1a. None antt_root must fail closed (never trust overlay["antt_root"]).
            with self.assertRaisesRegex(ConstructiveIsolationError, "explicit pinned antt_root"):
                cl.verify_constructive_isolation(record, root=exec_root, original_caches=caches, antt_root=None)

            # 1b. Rogue antt_root with rehashed isolation_fingerprint fails closed through
            # verify_constructive_isolation AND _derive_pinned_antt_root -> require_current_program.
            rogue_antt = _make_synthetic_antt_root(td / "rogue_antt")
            rogue_tools = SimpleNamespace(antt_root=rogue_antt, antt=antt_bin, antt_core=core_bin, timeout=60)
            with patch.object(cl, "invoke", side_effect=self._fake_invoke_factory()):
                _, rogue_record = cl.prepare_constructive_caches(
                    exec_root, caches, tools=rogue_tools, output_directory=td / "rogue_iso", roots=["Program.theorem"]
                )
            with self.assertRaisesRegex(ConstructiveIsolationError, "differs from pinned tool root"):
                cl.verify_constructive_isolation(
                    rogue_record, root=exec_root, original_caches=caches, antt_root=antt_root,
                    core_binary=core_ident, antt_binary=antt_ident, expected_antt_library=expected_lib,
                )
            pinned_from_tools = codegen_check._derive_pinned_antt_root({
                "binaries": {"rattle": {"file": str(rattle_bin), "sha256": sha256(rattle_bin)}},
            })
            self.assertEqual(pinned_from_tools, antt_root.resolve())
            rogue_backend = {
                "execution_root": str(exec_root),
                "program": {
                    "inputs": input_snapshot(exec_root, {"inputs": caches}),
                    "run": {"command": [], "cwd": str(exec_root), "status": "checked", "exit_code": 0},
                    "constructive_isolation": rogue_record,
                },
            }
            with patch.object(prog_mod, "kernel_cache_closure", return_value={"kernel_inputs": caches}):
                with self.assertRaisesRegex(BackendError, "differs from pinned tool root"):
                    prog_mod.require_current_program(
                        rogue_backend, {}, core_ident, {},
                        antt_root=pinned_from_tools, antt_binary=antt_ident, expected_antt_library=expected_lib,
                    )
                with self.assertRaisesRegex(BackendError, "requires explicit pinned antt_root"):
                    prog_mod.require_current_program(rogue_backend, {}, core_ident, {}, antt_root=None)

            # 1b-ii. Rogue antt_root ALSO fails closed through full require_current_artifacts(report)!
            proj_dir = td / "rca_proj"
            (proj_dir / "antt").mkdir(parents=True)
            (proj_dir / "BUILD.bazel").write_text("# test\n")
            (proj_dir / "MODULE.bazel").write_text("# test\n")
            (proj_dir / "antt/antt-project.json").write_text("{}\n")
            rattle_copy = exec_root / "rattle_bin"
            rattle_copy.write_bytes(rattle_bin.read_bytes())
            graph_file = proj_dir / "rattle-actions.json"
            action_obj = {
                "arguments": [str(rattle_bin.resolve()), "verdict", "--no-fallback", "--output", "out"],
                "environment": {},
                "inputs": [],
            }
            graph_file.write_text(json.dumps({"targets": [], "actions": []}))
            mir_file = td / "verified.mir"
            mir_file.write_bytes(b"MIR")
            mir_meta = {"file": str(mir_file), "sha256": sha256(mir_file), "main": 0, "max_type_depth": 128,
                        "layer_match": {"main": 0, "ordered_layers": [], "theorems": [{"sha256": "0" * 64, "compiler": "r"}]}}
            mir_log = td / "mir.log"
            mir_log.write_text("ok\n")
            rca_report = {
                "kind": "codegen-development-assessment",
                "outcome": "unproved",
                "implementation": codegen_check.implementation_identity(),
                "configurations": [{
                    "preset": "dev",
                    "outcome": "unproved",
                    "tools": {
                        "backend": {"preset": "dev", "whole_program": False, "fallback": False},
                        "antt_library": expected_lib,
                        "binaries": {
                            "rattle": {"file": str(rattle_bin.resolve()), "sha256": sha256(rattle_bin)},
                            "antt": antt_ident,
                            "antt-core": core_ident,
                        },
                    },
                    "profiles": [{
                        "id": "c++23-dev",
                        "functions": [{
                            "target_id": "clang:" + "a" * 64,
                            "outcome": "unproved",
                            "backend": {
                                "outcome": "unproved",
                                "project": str(proj_dir),
                                "generated_inputs": codegen_check.snapshot(proj_dir),
                                "execution_root": str(exec_root),
                                "action": action_obj,
                                "compiler": {"file": str(rattle_bin.resolve()), "sha256": sha256(rattle_bin)},
                                "backend_inputs": input_snapshot(exec_root, action_obj),
                                "artifacts": {
                                    "action_graph": {"file": str(graph_file), "sha256": sha256(graph_file)},
                                    "verified_mir": mir_meta,
                                },
                                "checks": {
                                    "verified_mir_capture": {
                                        "status": "checked", "exit_code": 0,
                                        "log": str(mir_log), "log_sha256": sha256(mir_log),
                                    },
                                },
                                "program": rogue_backend["program"],
                            },
                        }],
                    }],
                }],
            }
            with (patch.object(codegen_check, "validate_verdict_action_graph"),
                  patch.object(codegen_check, "action_graph", return_value={}),
                  patch.object(codegen_check, "verdict_action", return_value=action_obj),
                  patch.object(codegen_check, "verdict_mir", return_value={k: v for k, v in mir_meta.items() if k != "file"}),
                  patch.object(prog_mod, "kernel_cache_closure", return_value={"kernel_inputs": caches})):
                with self.assertRaisesRegex(BackendError, "differs from pinned tool root"):
                    codegen_check.require_current_artifacts(rca_report)

            # 1c. Mutated antt_root/lib fails expected_antt_library check.
            (antt_root / "lib/Lib.antt").write_text("-- tampered std lib\n")
            try:
                with self.assertRaisesRegex(ConstructiveIsolationError, "disagree with tools antt_library"):
                    cl.verify_constructive_isolation(
                        record, root=exec_root, original_caches=caches, antt_root=antt_root,
                        expected_antt_library=expected_lib,
                    )
            finally:
                (antt_root / "lib/Lib.antt").write_text("-- pinned std lib\n")

            # 1d. Legitimate internal file symlink inside antt_root/lib (matching upstream
            # antt/lib/native/src/Laws.antt -> ../../../third_party/lean4/...) passes when
            # its resolved regular file stays strictly inside antt_root and digests match.
            third_party_laws = antt_root / "third_party/lean4/lib/native/src/Laws.antt"
            third_party_laws.parent.mkdir(parents=True, exist_ok=True)
            third_party_laws.write_text("-- upstream internal symlinked law\n")
            internal_link = antt_root / "lib/native/src/Laws.antt"
            internal_link.parent.mkdir(parents=True, exist_ok=True)
            internal_link.symlink_to("../../../third_party/lean4/lib/native/src/Laws.antt")
            try:
                expected_with_link = {
                    **expected_lib,
                    "lib/native/src/Laws.antt": sha256(third_party_laws),
                }
                cl.verify_constructive_isolation(
                    record, root=exec_root, original_caches=caches, antt_root=antt_root,
                    core_binary=core_ident, antt_binary=antt_ident,
                    expected_antt_library=expected_with_link,
                )
            finally:
                internal_link.unlink()

            # 1e. Escaping symlink inside antt_root/lib pointing outside antt_root fails closed.
            outside_file = td / "outside_lib.antt"
            outside_file.write_text("-- outside antt_root\n")
            escaping_link = antt_root / "lib/native/src/Escape.antt"
            escaping_link.symlink_to(outside_file)
            try:
                with self.assertRaisesRegex(ConstructiveIsolationError, "escaping or non-regular symlink inside antt_root/lib"):
                    cl.verify_constructive_isolation(
                        record, root=exec_root, original_caches=caches, antt_root=antt_root,
                        expected_antt_library={**expected_lib, "lib/native/src/Escape.antt": sha256(outside_file)},
                    )
            finally:
                escaping_link.unlink()

            # 1f. Broken symlink inside antt_root/lib fails closed.
            broken_link = antt_root / "lib/native/src/Broken.antt"
            broken_link.symlink_to("../../../third_party/does_not_exist.antt")
            try:
                with self.assertRaisesRegex(ConstructiveIsolationError, "broken symlink inside antt_root/lib"):
                    cl.verify_constructive_isolation(
                        record, root=exec_root, original_caches=caches, antt_root=antt_root,
                        expected_antt_library=expected_lib,
                    )
            finally:
                broken_link.unlink()

            # 1g. Symlinked directory inside antt_root/lib (even internal) still fails closed.
            sym_lib_dir = antt_root / "lib/native/linked_dir"
            sym_lib_dir.symlink_to(antt_root / "third_party")
            try:
                with self.assertRaisesRegex(ConstructiveIsolationError, "symlinked directory inside antt_root/lib"):
                    cl.verify_constructive_isolation(
                        record, root=exec_root, original_caches=caches, antt_root=antt_root,
                        expected_antt_library=expected_lib,
                    )
            finally:
                sym_lib_dir.unlink()

            # --- Finding 2: overlay_kernel_check, elaboration_checks, and .oantt headers ---
            # 2a. Forged overlay_kernel_check with --allow-axioms
            forged = copy.deepcopy(record)
            forged["overlay"]["overlay_kernel_check"]["command"].insert(1, "--allow-axioms=Prim.Axiom.ac")
            with self.assertRaisesRegex(ConstructiveIsolationError, "forbidden flags"):
                cl.verify_constructive_isolation(
                    _rehash_isolation(forged), root=exec_root, original_caches=caches, antt_root=antt_root
                )

            # 2b. Forged overlay_kernel_check with --kernel new
            forged = copy.deepcopy(record)
            cmd = forged["overlay"]["overlay_kernel_check"]["command"]
            cmd[cmd.index("both")] = "new"
            with self.assertRaisesRegex(ConstructiveIsolationError, "--kernel both"):
                cl.verify_constructive_isolation(
                    _rehash_isolation(forged), root=exec_root, original_caches=caches, antt_root=antt_root
                )

            # 2c. Forged overlay_kernel_check with failed log text (missing kernel: proved / rejected)
            bad_log = td / "bad-overlay.log"
            bad_log.write_text("kernel: new\nantt-core: rejected\npassed\n")
            forged = copy.deepcopy(record)
            forged["overlay"]["overlay_kernel_check"]["log"] = str(bad_log)
            forged["overlay"]["overlay_kernel_check"]["log_sha256"] = sha256(bad_log)
            with self.assertRaisesRegex(ConstructiveIsolationError, "both clean phases"):
                cl.verify_constructive_isolation(
                    _rehash_isolation(forged), root=exec_root, original_caches=caches, antt_root=antt_root
                )

            # 2d. Forged overlay_kernel_check with wrong or missing pinned core binary
            other_core = td / "bin/other-core"
            other_core.write_bytes(b"other-core")
            with self.assertRaisesRegex(ConstructiveIsolationError, "disagrees with pinned binary"):
                cl.verify_constructive_isolation(
                    record, root=exec_root, original_caches=caches, antt_root=antt_root,
                    core_binary={"file": str(other_core), "sha256": sha256(other_core)},
                )
            forged_missing_exe = copy.deepcopy(record)
            forged_missing_exe["overlay"]["overlay_kernel_check"]["command"][0] = str(td / "bin/nonexistent-core")
            with self.assertRaisesRegex(ConstructiveIsolationError, "missing or unresolvable"):
                cl.verify_constructive_isolation(
                    _rehash_isolation(forged_missing_exe), root=exec_root, original_caches=caches,
                    antt_root=antt_root, core_binary=core_ident,
                )

            # 2e. Forged elaboration check (--allow-holes or non-checked status)
            forged = copy.deepcopy(record)
            forged["overlay"]["elaboration_checks"]["driver"]["command"].append("--allow-holes")
            with self.assertRaisesRegex(ConstructiveIsolationError, "forbidden flags"):
                cl.verify_constructive_isolation(
                    _rehash_isolation(forged), root=exec_root, original_caches=caches, antt_root=antt_root
                )
            forged = copy.deepcopy(record)
            forged["overlay"]["elaboration_checks"]["driver"]["status"] = "unproved"
            with self.assertRaisesRegex(ConstructiveIsolationError, "elaboration check did not pass"):
                cl.verify_constructive_isolation(
                    _rehash_isolation(forged), root=exec_root, original_caches=caches, antt_root=antt_root
                )

            # --- Finding 3: walk EVERY entry under clean_logic + non-symlink orig_logic ---
            clean_dir = Path(record["constructive_logic_cache"])
            # 3a. records/Evil.oantt inside clean_logic
            evil_dir = clean_dir / "records"
            _write_oantt(evil_dir / "Evil.oantt", "Evil.Mod", body=b"EVIL")
            try:
                with self.assertRaisesRegex(ConstructiveIsolationError, "records directory"):
                    cl.verify_constructive_isolation(record, root=exec_root, original_caches=caches, antt_root=antt_root)
            finally:
                for p in evil_dir.rglob("*"):
                    p.unlink()
                evil_dir.rmdir()

            # 3b. Symlinked subdirectory inside clean_logic
            ext_dir = td / "ext_dir"
            ext_dir.mkdir()
            sym_sub = clean_dir / "sneaky_sub"
            sym_sub.symlink_to(ext_dir)
            try:
                with self.assertRaisesRegex(ConstructiveIsolationError, "symlinked directory"):
                    cl.verify_constructive_isolation(record, root=exec_root, original_caches=caches, antt_root=antt_root)
            finally:
                sym_sub.unlink()

            # 3c. Stray non-.oantt file inside clean_logic
            stray = clean_dir / "stray.txt"
            stray.write_text("stray")
            try:
                with self.assertRaisesRegex(ConstructiveIsolationError, "file set changed"):
                    cl.verify_constructive_isolation(record, root=exec_root, original_caches=caches, antt_root=antt_root)
            finally:
                stray.unlink()

            # 3d. Symlinked orig_logic fails closed
            sym_exec = td / "sym_exec_root"
            sym_exec.mkdir()
            (sym_exec / "checked_linux_logic").symlink_to(logic)
            with self.assertRaisesRegex(ConstructiveIsolationError, "original logic cache is missing or indirect"):
                cl.verify_constructive_isolation(record, root=sym_exec, original_caches=caches, antt_root=antt_root)

            # --- Finding 5: duplicate modules, part files on replaced modules, symlinked caches ---
            # 5a. has_upstream_axiom_modules rejects symlinked cache dir fail-closed
            with self.assertRaisesRegex(ConstructiveIsolationError, "redirect through a symlink"):
                cl.has_upstream_axiom_modules(sym_exec, caches)

            # 5b. Duplicate non-part module in logic_dir fails closed
            _write_oantt(logic / "long/dup_pcs.oantt", "seplogic.Ra.Pcs", body=b"DUP_PCS")
            try:
                with patch.object(cl, "invoke", side_effect=self._fake_invoke_factory()):
                    with self.assertRaisesRegex(ConstructiveIsolationError, "duplicate non-part checked module"):
                        cl.prepare_constructive_caches(
                            exec_root, caches, tools=tools, output_directory=td / "iso_dup", roots=["Program.theorem"]
                        )
            finally:
                (logic / "long/dup_pcs.oantt").unlink()
                (logic / "long").rmdir()

            # 5c. Part file for a replaced upstream axiom module fails closed
            _write_oantt(logic / "iprod.part.oantt", "seplogic.Ra.IProd", body=b"PART", is_part=True)
            try:
                with patch.object(cl, "invoke", side_effect=self._fake_invoke_factory()):
                    with self.assertRaisesRegex(ConstructiveIsolationError, "unexpectedly has a part file"):
                        cl.prepare_constructive_caches(
                            exec_root, caches, tools=tools, output_directory=td / "iso_part", roots=["Program.theorem"]
                        )
            finally:
                (logic / "iprod.part.oantt").unlink()


if __name__ == "__main__":
    unittest.main()
