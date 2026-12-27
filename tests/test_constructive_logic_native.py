"""Real-tool dual-kernel AnTT verification of constructive seplogic isolation."""

import json
from pathlib import Path
import subprocess
import tempfile
from types import SimpleNamespace
import unittest

from cpp_contracts.executable import constructive_logic as cl


@unittest.skipUnless(
    Path("/usr/local/bin/antt").is_file()
    and Path("/usr/local/bin/antt-core").is_file()
    and Path("/opt/rattle/antt/port/seplogic/src/Ra/IProd.antt").is_file(),
    "requires pinned AnTT and upstream seplogic in toolchain container",
)
class RealToolConstructiveSeplogicTests(unittest.TestCase):
    def test_real_constructive_overlay_exits_0_both_kernels_and_unmodified_upstream_exits_1(self):
        tools = SimpleNamespace(
            antt_root=Path("/opt/rattle/antt"),
            antt=Path("/usr/local/bin/antt"),
            antt_core=Path("/usr/local/bin/antt-core"),
            timeout=300,
        )
        with tempfile.TemporaryDirectory() as td:
            td = Path(td)
            # Positive: constructive subsets of Ra/IProd, Ra/Constructions/Opt, and
            # Ra/Share/Defs/PosShare elaborate cleanly and pass BOTH AnTT kernels
            # with ZERO --allow-axioms and full global axiom checking ENABLED (exit 0).
            overlay = cl.build_constructive_seplogic_overlay(tools, td / "overlay", jobs=4)
            self.assertEqual(overlay["overlay_kernel_check"]["exit_code"], 0)
            self.assertEqual(
                Path(overlay["overlay_kernel_check"]["log"]).read_text().splitlines()[-1],
                "passed",
            )
            for mod in cl.UPSTREAM_AXIOM_MODULES:
                self.assertTrue(Path(overlay["modules"][mod]["oantt_file"]).is_file())
                self.assertNotIn("Prim.Axiom", Path(overlay["modules"][mod]["derived_file"]).read_text())

            # Negative control: checking the UNMODIFIED upstream seplogic (retaining the
            # unused classical ac/lem lemmas) through `antt-core --kernel both` with zero
            # `--allow-axioms` MUST fail closed with exit 1 naming both axioms!
            neg_proj = td / "neg_upstream_driver"
            (neg_proj / "src").mkdir(parents=True)
            (neg_proj / "antt-project.json").write_text(json.dumps({
                "name": "UpstreamClassicalDriver",
                "mounts": {
                    "seplogic": "/opt/rattle/antt/port/seplogic",
                    "std": "/opt/rattle/antt/lib",
                    "collections": "/opt/rattle/antt/port/collections",
                },
                "axioms": ["Prim.Axiom.ac", "Prim.Axiom.lem"],
            }) + "\n")
            (neg_proj / "src/Lib.antt").write_text(
                "use seplogic.Ra.IProd\n"
                "use seplogic.Ra.Constructions.Opt\n"
                "use seplogic.Ra.Share\n"
            )
            neg_cache = td / "neg_cache"
            neg_cache.mkdir()
            subprocess.run(
                ["/usr/local/bin/antt", "check", "-j", "4", str(neg_proj / "src/Lib.antt")],
                env={"ANTT_CACHE_DIR": str(neg_cache), "PATH": "/usr/local/bin:/usr/bin:/bin"},
                check=True,
                capture_output=True,
                text=True,
            )
            neg_res = subprocess.run(
                ["/usr/local/bin/antt-core", "--kernel", "both", "-j", "4",
                 "--allow-native-ext", "nat,list,char,string", str(neg_cache)],
                capture_output=True,
                text=True,
            )
            self.assertEqual(neg_res.returncode, 1)
            self.assertIn("Prim.Axiom.ac", neg_res.stderr)
            self.assertIn("Prim.Axiom.lem", neg_res.stderr)

            # End-to-end cache materialization & verification against the REAL /opt/rattle/antt
            # (including real internal symlinks under /opt/rattle/antt/lib such as
            # lib/native/src/Laws.antt -> ../../../third_party/lean4/lib/native/src/Laws.antt).
            real_antt_root = Path("/opt/rattle/antt")
            real_antt_library = {
                str(p.relative_to(real_antt_root)): cl.sha256(p)
                for p in sorted((real_antt_root / "lib").rglob("*"))
                if p.is_file() and p.suffix in {".antt", ".json"}
            }
            self.assertIn("lib/native/src/Laws.antt", real_antt_library)
            self.assertTrue((real_antt_root / "lib/native/src/Laws.antt").is_symlink())

            core_ident = {"file": str(tools.antt_core.resolve()), "sha256": cl.sha256(tools.antt_core)}
            antt_ident = {"file": str(tools.antt.resolve()), "sha256": cl.sha256(tools.antt)}
            orig_caches = ["neg_cache"]
            rewritten, record = cl.prepare_constructive_caches(
                td,
                orig_caches,
                tools=tools,
                output_directory=td / "isolated",
                roots=(
                    "seplogic.Ra.IProd.inst_ura",
                    "seplogic.Ra.Constructions.Opt.inst_pcs",
                    "seplogic.Ra.Share.Defs.PosShare.PosShare",
                ),
                jobs=4,
            )
            self.assertEqual(len(rewritten), 1)
            cl.verify_constructive_isolation(
                record,
                root=td,
                original_caches=orig_caches,
                antt_root=real_antt_root,
                core_binary=core_ident,
                antt_binary=antt_ident,
                expected_antt_library=real_antt_library,
            )
            clean_res = subprocess.run(
                ["/usr/local/bin/antt-core", "--kernel", "both", "-j", "4",
                 "--allow-native-ext", "nat,list,char,string", str(rewritten[0])],
                capture_output=True,
                text=True,
            )
            self.assertEqual(clean_res.returncode, 0, msg=clean_res.stdout + clean_res.stderr)
            self.assertEqual(clean_res.stdout.splitlines()[-1], "passed")


if __name__ == "__main__":
    unittest.main()
