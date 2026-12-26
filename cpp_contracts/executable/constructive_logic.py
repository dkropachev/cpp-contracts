"""Sound, axiom-clean constructive cache isolation for dual-kernel AnTT verification.

Upstream pinned Rattle's ``checked_linux_logic`` bundles all of ``seplogic``,
including three separation-logic modules that declare unused classical lemmas:

- ``seplogic.Ra.IProd`` (``Prim.Axiom.ac`` in ``le_iff`` / ``LocalUpd-pointwise``)
- ``seplogic.Ra.Constructions.Opt`` (``Prim.Axiom.lem`` in ``inst_ra`` / ``inst_ura``)
- ``seplogic.Ra.Share.Defs.PosShare`` (``Prim.Axiom.lem`` in ``le_iff_le``)

None of the executable-pilot proofs or Rattle standard-library contracts use
those classical lemmas: every requested root reports ``axioms: none``.  However,
``antt-core`` runs a global axiom guard over every ``.oantt`` module loaded from
every input directory, exiting 1 whenever any loaded module references an axiom
outside ``--allow-axioms``.

Weakening ``--allow-axioms`` or ignoring kernel exit 1 is strictly forbidden.
Instead, this module deterministically derives verbatim constructive subsets of
those three upstream ``seplogic`` source files (omitting only the unused
classical lemmas and their ``from Prim.Axiom`` imports), checks them fresh with
the pinned ``antt`` and ``antt-core --kernel both`` with zero allowed axioms,
and materializes a read-only transitive-closure cache view of
``checked_linux_logic`` without mutating the pinned container image or Bazel
outputs.  Both AnTT kernels then re-verify the entire unmodified downstream
proof closure with the full global axiom guard enabled and exit 0 (``passed``).
"""

import hashlib
import json
import os
from pathlib import Path
import shutil

from cpp_contracts.inventory.extract import digest
from cpp_contracts.verification.check import invoke


class ConstructiveIsolationError(ValueError):
    """Raised when constructive seplogic derivation or cache verification fails."""


def _sha256(path):
    with Path(path).open("rb", buffering=0) as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


BackendError = ConstructiveIsolationError
sha256 = _sha256


ISOLATION_KIND = "constructive-seplogic-cache-isolation"
ISOLATION_SCHEMA_VERSION = 1

UPSTREAM_AXIOM_MODULES = (
    "seplogic.Ra.IProd",
    "seplogic.Ra.Constructions.Opt",
    "seplogic.Ra.Share.Defs.PosShare",
)

UPSTREAM_SEPLOGIC_FILES = {
    "seplogic.Ra.IProd": "src/Ra/IProd.antt",
    "seplogic.Ra.Constructions.Opt": "src/Ra/Constructions/Opt.antt",
    "seplogic.Ra.Share.Defs.PosShare": "src/Ra/Share/Defs/PosShare.antt",
}

OMITTED_CLASSICAL_ITEMS = {
    "seplogic.Ra.IProd": {
        "axiom": "Prim.Axiom.ac",
        "omitted_items": [
            "seplogic.Ra.IProd.le_iff",
            "seplogic.Ra.IProd.LocalUpd-pointwise",
            "downstream classical IProd section starting at `mod _ (Iset : IsSet I) where`",
        ],
    },
    "seplogic.Ra.Constructions.Opt": {
        "axiom": "Prim.Axiom.lem",
        "omitted_items": [
            "seplogic.Ra.Constructions.Opt.inst_ra",
            "seplogic.Ra.Constructions.Opt.inst_ura",
            "seplogic.Ra.Constructions.Opt.ura",
            "seplogic.Ra.Constructions.Opt.ucore-none",
        ],
    },
    "seplogic.Ra.Share.Defs.PosShare": {
        "axiom": "Prim.Axiom.lem",
        "omitted_items": [
            "seplogic.Ra.Share.Defs.PosShare.le_iff_le",
        ],
    },
}


def _require_regular_file(path, label):
    p = Path(path)
    if p.is_symlink() or not p.is_file():
        raise BackendError(f"{label} is missing or not a regular file: {p}")
    return p


def derive_constructive_iprod(source_text):
    """Derive the verbatim constructive prefix of upstream ``Ra/IProd.antt``."""
    if not isinstance(source_text, str) or not source_text:
        raise BackendError("empty or non-string upstream Ra/IProd.antt")
    lines = source_text.splitlines()
    axiom_lines = [i for i, line in enumerate(lines) if line.strip() == "from Prim.Axiom use ac"]
    if len(axiom_lines) != 1:
        raise BackendError("upstream Ra/IProd.antt does not contain the exact expected `from Prim.Axiom use ac` import")
    inst_ura_lines = [i for i, line in enumerate(lines) if line.strip().startswith("pub inst_ura : IsUra (IProd A) op (one ε)")]
    cut_lines = [i for i, line in enumerate(lines) if line.strip() == "mod _ (Iset : IsSet I) where"]
    if len(inst_ura_lines) != 1 or len(cut_lines) != 1 or inst_ura_lines[0] >= cut_lines[0]:
        raise BackendError("upstream Ra/IProd.antt constructive boundary markers do not match pinned revision")
    unused_classical_imports = frozenset({
        "from Prim.Axiom use ac",
        "from seplogic.Ra.Category use UraHom",
        "from seplogic.Ra.Constructions use UEmb",
        "use seplogic.Ra.Constructions.Opt",
        "from std.Option use Option, none, some",
    })
    kept = [line for line in lines[:cut_lines[0]] if line.strip() not in unused_classical_imports]
    derived = "\n".join(kept).rstrip() + "\n"
    if "Prim.Axiom" in derived:
        raise BackendError("derived constructive Ra/IProd.antt still references Prim.Axiom")
    return derived


def derive_constructive_opt(source_text):
    """Derive the verbatim constructive subset of upstream ``Ra/Constructions/Opt.antt``."""
    if not isinstance(source_text, str) or not source_text:
        raise BackendError("empty or non-string upstream Ra/Constructions/Opt.antt")
    lines = source_text.splitlines()
    axiom_lines = [i for i, line in enumerate(lines) if line.strip() == "from Prim.Axiom use lem"]
    if len(axiom_lines) != 1:
        raise BackendError("upstream Ra/Constructions/Opt.antt does not contain the exact expected `from Prim.Axiom use lem` import")
    start_lines = [i for i, line in enumerate(lines) if line == "  mod _ (𝓡 : IsRa A ◌·ᴬ◌) where"]
    end_lines = [
        i for i, line in enumerate(lines)
        if line.strip().startswith("-- (the port's) Lemma 14 as the paper proves it, with no axiom:")
    ]
    if len(start_lines) != 1 or len(end_lines) != 1 or start_lines[0] >= end_lines[0]:
        raise BackendError("upstream Ra/Constructions/Opt.antt classical block markers do not match pinned revision")
    omitted_text = "\n".join(lines[start_lines[0]:end_lines[0]])
    if "lem HasIdem HasIdem-prop" not in omitted_text:
        raise BackendError("upstream Ra/Constructions/Opt.antt omitted block does not contain expected lem use")
    kept = [
        line for i, line in enumerate(lines)
        if line.strip() != "from Prim.Axiom use lem" and not (start_lines[0] <= i < end_lines[0])
    ]
    derived = "\n".join(kept).rstrip() + "\n"
    if "Prim.Axiom" in derived:
        raise BackendError("derived constructive Ra/Constructions/Opt.antt still references Prim.Axiom")
    return derived


def derive_constructive_pos_share(source_text):
    """Derive the verbatim constructive subset of upstream ``Ra/Share/Defs/PosShare.antt``."""
    if not isinstance(source_text, str) or not source_text:
        raise BackendError("empty or non-string upstream Ra/Share/Defs/PosShare.antt")
    lines = source_text.splitlines()
    axiom_lines = [i for i, line in enumerate(lines) if line.strip() == "from Prim.Axiom use lem"]
    if len(axiom_lines) != 1:
        raise BackendError("upstream Ra/Share/Defs/PosShare.antt does not contain the exact expected `from Prim.Axiom use lem` import")
    start_lines = [
        i for i, line in enumerate(lines)
        if line.strip() == "pub le_iff_le : {s t : PosShare} → le op s t ↔ (s.0 ≤ t.0)"
    ]
    end_lines = [
        i for i, line in enumerate(lines)
        if line.startswith("mod _ {ℓ} {S : Type ℓ}")
    ]
    if len(start_lines) != 1 or len(end_lines) != 1 or start_lines[0] >= end_lines[0]:
        raise BackendError("upstream Ra/Share/Defs/PosShare.antt classical block markers do not match pinned revision")
    omitted_text = "\n".join(lines[start_lines[0]:end_lines[0]])
    if "lem (s.0 ≡ t.0)" not in omitted_text:
        raise BackendError("upstream Ra/Share/Defs/PosShare.antt omitted block does not contain expected lem use")
    kept = [
        line for i, line in enumerate(lines)
        if line.strip() != "from Prim.Axiom use lem" and not (start_lines[0] <= i < end_lines[0])
    ]
    derived = "\n".join(kept).rstrip() + "\n"
    if "Prim.Axiom" in derived:
        raise BackendError("derived constructive Ra/Share/Defs/PosShare.antt still references Prim.Axiom")
    return derived


_DERIVERS = {
    "seplogic.Ra.IProd": derive_constructive_iprod,
    "seplogic.Ra.Constructions.Opt": derive_constructive_opt,
    "seplogic.Ra.Share.Defs.PosShare": derive_constructive_pos_share,
}


def parse_oantt_header(path):
    """Parse ``--@`` header metadata from a checked ``.oantt`` artifact."""
    path = _require_regular_file(path, "checked .oantt artifact")
    module = None
    imports = []
    saw = []
    is_part = False
    header_digest = None
    seen_format = False
    seen_body = False
    with path.open("rb") as stream:
        for raw in stream:
            if not raw.startswith(b"--@ "):
                break
            try:
                line = raw[4:].decode("utf-8").rstrip("\r\n")
            except UnicodeDecodeError as error:
                raise BackendError(f"invalid UTF-8 header in {path}") from error
            key, _, value = line.partition(" ")
            if key == "antt-source-only":
                raise BackendError(f"source-only .oantt file cannot supply a checked module: {path}")
            if key == "antt-checked":
                seen_format = True
            elif key == "module":
                module = value.strip()
            elif key == "import":
                target = value.split(" ", 1)[0].strip()
                if target:
                    imports.append(target)
            elif key == "saw":
                target = value.split(" ", 1)[0].strip()
                if target:
                    saw.append(target)
            elif key == "part":
                is_part = True
            elif key == "digest":
                header_digest = value.strip()
            elif key == "body":
                seen_body = True
                break
    if not seen_format or not seen_body or not module or not header_digest:
        raise BackendError(f"malformed or incomplete .oantt header: {path}")
    return {
        "module": module,
        "imports": imports,
        "saw": saw,
        "is_part": is_part,
        "digest": header_digest,
    }


def _iter_oantt_files(directory):
    """Yield ``(relative_path, path)`` for checked ``.oantt`` files (excluding ``records/``)."""
    base = Path(directory)
    if base.is_symlink() or not base.is_dir():
        raise BackendError(f"cache directory is missing or indirect: {base}")
    for path in sorted(base.rglob("*.oantt")):
        rel = path.relative_to(base)
        if "records" in rel.parts:
            continue
        if path.is_symlink() or not path.is_file():
            raise BackendError(f"cache entry is not a regular file: {path}")
        yield rel, path


def has_upstream_axiom_modules(root, caches):
    """Return True if any cache in ``caches`` contains the pinned classical ``seplogic`` modules."""
    if not caches:
        return False
    root_path = Path(root)
    targets = {f"{mod}.oantt" for mod in UPSTREAM_AXIOM_MODULES}
    for rel_cache in caches:
        cache_dir = root_path / rel_cache
        if cache_dir.is_symlink() or not cache_dir.is_dir():
            continue
        for name in targets:
            if (cache_dir / name).is_file() or (cache_dir / "long" / name).is_file():
                return True
    return False


def _canonical_project_json(upstream_project_path, antt_root):
    raw = json.loads(_require_regular_file(upstream_project_path, "upstream seplogic antt-project.json").read_text())
    if not isinstance(raw, dict) or raw.get("name") != "seplogic":
        raise BackendError("unexpected upstream seplogic antt-project.json")
    lib_dir = (Path(antt_root) / "lib").resolve(strict=True)
    collections_dir = (Path(antt_root) / "port/collections").resolve(strict=True)
    derived = dict(raw)
    derived.pop("axioms", None)
    derived["mounts"] = {
        "std": str(lib_dir),
        "collections": str(collections_dir),
    }
    return json.dumps(derived, indent=2, sort_keys=True) + "\n"


def build_constructive_seplogic_overlay(tools, output_directory, *, jobs=4):
    """Compile the three constructive ``seplogic`` modules with zero allowed axioms.

    Verifies the compiled overlay cache directly with ``antt-core --kernel both``
    (zero ``--allow-axioms``) and requires exit code 0 with terminal ``passed``.
    """
    antt_root = Path(tools.antt_root).resolve(strict=True)
    upstream_sep = antt_root / "port/seplogic"
    if not upstream_sep.is_dir():
        raise BackendError(f"pinned upstream seplogic directory missing: {upstream_sep}")
    output_dir = Path(output_directory).resolve()
    output_dir.mkdir(parents=True, exist_ok=False)

    seplogic_src = output_dir / "seplogic-src"
    shutil.copytree(upstream_sep, seplogic_src)

    upstream_proj_path = _require_regular_file(upstream_sep / "antt-project.json", "upstream seplogic antt-project.json")
    derived_proj_text = _canonical_project_json(upstream_proj_path, antt_root)
    derived_proj_path = seplogic_src / "antt-project.json"
    derived_proj_path.write_text(derived_proj_text)

    module_records = {}
    for module_name in UPSTREAM_AXIOM_MODULES:
        rel = UPSTREAM_SEPLOGIC_FILES[module_name]
        upstream_file = _require_regular_file(upstream_sep / rel, f"upstream {module_name}")
        derived_text = _DERIVERS[module_name](upstream_file.read_text())
        derived_file = seplogic_src / rel
        derived_file.write_text(derived_text)
        module_records[module_name] = {
            "relative_path": rel,
            "upstream_file": str(upstream_file.resolve(strict=True)),
            "upstream_sha256": sha256(upstream_file),
            "derived_file": str(derived_file.resolve(strict=True)),
            "derived_sha256": sha256(derived_file),
            **OMITTED_CLASSICAL_ITEMS[module_name],
        }

    overlay_cache = output_dir / "overlay-cache"
    overlay_cache.mkdir()
    check_env = {**os.environ, "ANTT_CACHE_DIR": str(overlay_cache)}

    # `antt check FILE` emits checked `.oantt` artifacts into ANTT_CACHE_DIR for
    # every imported module.  Check a minimal driver project mounting our
    # constructive `seplogic` so all three constructive `.oantt` files are emitted.
    driver_dir = output_dir / "driver"
    (driver_dir / "src").mkdir(parents=True)
    driver_project = driver_dir / "antt-project.json"
    driver_project.write_text(json.dumps({
        "name": "ConstructiveSeplogicDriver",
        "mounts": {
            "seplogic": str(seplogic_src.resolve(strict=True)),
            "std": str((antt_root / "lib").resolve(strict=True)),
            "collections": str((antt_root / "port/collections").resolve(strict=True)),
        },
    }, indent=2, sort_keys=True) + "\n")
    driver_src = driver_dir / "src/Lib.antt"
    # `seplogic.Ra.Share` publicly imports and re-exports `seplogic.Ra.Share.Defs.PosShare`.
    driver_src.write_text(
        "use seplogic.Ra.IProd\n"
        "use seplogic.Ra.Constructions.Opt\n"
        "use seplogic.Ra.Share\n"
    )

    elab_log = output_dir / "antt-check-constructive-seplogic.log"
    elab_cmd = [str(Path(tools.antt).resolve(strict=True)), "check", "-j", str(jobs), str(driver_src)]
    elab_res = invoke(elab_cmd, driver_dir, elab_log, timeout=tools.timeout, environment=check_env)
    if elab_res["exit_code"] != 0:
        raise BackendError(
            f"constructive seplogic elaboration failed (exit {elab_res['exit_code']}): "
            f"{elab_log.read_text(errors='replace')[-400:]}"
        )

    for module_name in UPSTREAM_AXIOM_MODULES:
        oantt_path = _require_regular_file(overlay_cache / f"{module_name}.oantt", f"compiled {module_name}.oantt")
        header = parse_oantt_header(oantt_path)
        if header["module"] != module_name or header["is_part"]:
            raise BackendError(f"compiled constructive artifact header mismatch for {module_name}")
        module_records[module_name]["oantt_file"] = str(oantt_path.resolve(strict=True))
        module_records[module_name]["oantt_sha256"] = sha256(oantt_path)
        module_records[module_name]["oantt_digest"] = header["digest"]

    elab_checks = {"driver": elab_res}

    # Independently verify the entire constructive overlay cache with BOTH kernels and ZERO --allow-axioms!
    core_log = output_dir / "overlay-antt-core.log"
    core_cmd = [
        str(Path(tools.antt_core).resolve(strict=True)),
        "--kernel", "both",
        "-j", str(jobs),
        "--allow-native-ext", "nat,list,char,string",
        str(overlay_cache),
    ]
    core_res = invoke(core_cmd, output_dir, core_log, timeout=tools.timeout)
    core_text = core_log.read_text(errors="replace")
    core_lines = core_text.splitlines()
    if core_res["exit_code"] != 0 or not core_lines or core_lines[-1] != "passed":
        raise BackendError(
            f"constructive seplogic overlay failed dual-kernel check (exit {core_res['exit_code']}): "
            f"{core_text[-400:]}"
        )

    return {
        "antt_root": str(antt_root),
        "upstream_project_file": str(upstream_proj_path.resolve(strict=True)),
        "upstream_project_sha256": sha256(upstream_proj_path),
        "derived_project_file": str(derived_proj_path.resolve(strict=True)),
        "derived_project_sha256": sha256(derived_proj_path),
        "overlay_cache": str(overlay_cache.resolve(strict=True)),
        "modules": module_records,
        "elaboration_checks": elab_checks,
        "overlay_kernel_check": core_res,
    }


def _match_root_module(root_name, known_modules):
    """Find the longest module prefix in ``known_modules`` owning ``root_name``."""
    parts = root_name.split(".")
    for length in range(len(parts) - 1, 0, -1):
        candidate = ".".join(parts[:length])
        if candidate in known_modules:
            return candidate
    return None


def prepare_constructive_caches(root, caches, *, tools, output_directory, roots=(), jobs=4):
    """Build an axiom-clean constructive cache view for ``antt-core --kernel both``.

    Never mutates ``root`` or any directory in ``caches``.  Replaces only the
    three upstream ``seplogic`` modules with freshly checked constructive
    ``.oantt`` files (zero axioms) and prunes unreachable modules from the
    logic cache while keeping every downstream cache in ``caches[1:]``
    byte-for-byte identical.

    Returns ``(effective_caches, isolation_record)`` where ``effective_caches``
    is the exact ordered cache list to pass to ``antt-core --kernel both``.
    """
    if not isinstance(caches, (list, tuple)) or not caches:
        raise BackendError("prepare_constructive_caches requires a nonempty ordered cache list")
    root_path = Path(root).resolve(strict=True)
    output_dir = Path(output_directory).resolve()
    output_dir.mkdir(parents=True, exist_ok=False)

    overlay = build_constructive_seplogic_overlay(tools, output_dir / "overlay", jobs=jobs)
    replacements = {
        name: Path(info["oantt_file"])
        for name, info in overlay["modules"].items()
    }

    logic_rel = caches[0]
    logic_dir = (root_path / logic_rel).resolve(strict=True)
    downstream_rels = list(caches[1:])

    # Fail closed if any downstream cache contains one of the three classical axiom modules.
    downstream_deps = set()
    downstream_modules = set()
    for rel_cache in downstream_rels:
        cache_dir = (root_path / rel_cache).resolve(strict=True)
        for _, oantt_path in _iter_oantt_files(cache_dir):
            hdr = parse_oantt_header(oantt_path)
            if hdr["module"] in replacements:
                raise BackendError(
                    f"downstream cache {rel_cache} unexpectedly contains upstream axiom module {hdr['module']}"
                )
            downstream_modules.add(hdr["module"])
            downstream_deps.update(hdr["imports"])
            downstream_deps.update(hdr["saw"])

    # Index all checked modules in the logic cache (caches[0]).
    logic_index = {}
    part_files = {}
    for rel_path, oantt_path in _iter_oantt_files(logic_dir):
        hdr = parse_oantt_header(oantt_path)
        mod = hdr["module"]
        if hdr["is_part"]:
            part_files.setdefault(mod, []).append((rel_path, oantt_path))
            continue
        if mod in replacements:
            rep_path = replacements[mod]
            rep_hdr = parse_oantt_header(rep_path)
            logic_index[mod] = {
                "rel_path": Path(rep_path.name),
                "source_path": rep_path,
                "original_path": oantt_path,
                "imports": rep_hdr["imports"],
                "saw": rep_hdr["saw"],
                "replaced": True,
            }
        else:
            logic_index[mod] = {
                "rel_path": rel_path,
                "source_path": oantt_path,
                "original_path": oantt_path,
                "imports": hdr["imports"],
                "saw": hdr["saw"],
                "replaced": False,
            }

    # Compute exact transitive --@ import / --@ saw closure in caches[0].
    seeds = set()
    for dep in downstream_deps:
        if dep in logic_index:
            seeds.add(dep)
    for root_name in roots:
        owner = _match_root_module(root_name, logic_index)
        if owner is not None:
            seeds.add(owner)
    if not downstream_rels and not seeds:
        raise BackendError("no reachable root modules identified for single-cache constructive isolation")

    reachable = set()
    stack = sorted(seeds)
    while stack:
        mod = stack.pop()
        if mod in reachable:
            continue
        reachable.add(mod)
        entry = logic_index[mod]
        for dep in entry["imports"] + entry["saw"]:
            if dep in logic_index and dep not in reachable:
                stack.append(dep)

    clean_logic = output_dir / "constructive-logic"
    clean_logic.mkdir()
    materialized = {}
    replaced_in_closure = []
    for mod in sorted(reachable):
        entry = logic_index[mod]
        dst = clean_logic / entry["rel_path"]
        dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(entry["source_path"], dst)
        file_sha = sha256(dst)
        materialized[entry["rel_path"].as_posix()] = {
            "module": mod,
            "sha256": file_sha,
            "replaced": entry["replaced"],
            "source_file": str(entry["source_path"].resolve(strict=True)),
        }
        if entry["replaced"]:
            replaced_in_closure.append(mod)

    pruned_modules = sorted(set(logic_index) - reachable)
    effective_caches = [str(clean_logic.resolve(strict=True)), *downstream_rels]

    payload = {
        "schema_version": ISOLATION_SCHEMA_VERSION,
        "kind": ISOLATION_KIND,
        "allow_axioms_flags_used": False,
        "original_logic_cache": str(logic_rel),
        "constructive_logic_cache": str(clean_logic.resolve(strict=True)),
        "effective_caches": effective_caches,
        "overlay": overlay,
        "logic_module_count_original": len(logic_index),
        "logic_module_count_reachable": len(reachable),
        "logic_module_count_pruned": len(pruned_modules),
        "replaced_modules_in_closure": sorted(replaced_in_closure),
        "pruned_axiom_modules": sorted(m for m in UPSTREAM_AXIOM_MODULES if m in pruned_modules),
        "materialized_files": materialized,
    }
    record = {**payload, "isolation_fingerprint": digest(payload)}
    return effective_caches, record


def verify_constructive_isolation(record, *, root, original_caches, antt_root=None):
    """Fail-closed freshness & integrity check of a constructive cache isolation record."""
    if (not isinstance(record, dict)
            or record.get("kind") != ISOLATION_KIND
            or record.get("schema_version") != ISOLATION_SCHEMA_VERSION):
        raise BackendError("invalid constructive isolation record kind or schema version")
    if record.get("allow_axioms_flags_used") is not False:
        raise BackendError("constructive isolation must never use --allow-axioms")
    expected_fp = digest({k: v for k, v in record.items() if k != "isolation_fingerprint"})
    if record.get("isolation_fingerprint") != expected_fp:
        raise BackendError("constructive isolation fingerprint mismatch")
    if not original_caches or record.get("original_logic_cache") != str(original_caches[0]):
        raise BackendError("constructive isolation original logic cache disagrees with Bazel closure")

    overlay = record.get("overlay")
    if not isinstance(overlay, dict):
        raise BackendError("constructive isolation lacks overlay metadata")
    resolved_antt_root = Path(antt_root if antt_root is not None else overlay["antt_root"]).resolve(strict=True)
    if str(resolved_antt_root) != overlay.get("antt_root"):
        raise BackendError("constructive isolation antt_root differs from pinned tool root")

    upstream_sep = resolved_antt_root / "port/seplogic"
    upstream_proj = _require_regular_file(upstream_sep / "antt-project.json", "upstream seplogic antt-project.json")
    if sha256(upstream_proj) != overlay.get("upstream_project_sha256"):
        raise BackendError("upstream seplogic antt-project.json changed")
    derived_proj = _require_regular_file(overlay["derived_project_file"], "derived seplogic antt-project.json")
    if (derived_proj.read_text() != _canonical_project_json(upstream_proj, resolved_antt_root)
            or sha256(derived_proj) != overlay.get("derived_project_sha256")):
        raise BackendError("derived constructive seplogic antt-project.json changed")

    modules = overlay.get("modules")
    if not isinstance(modules, dict) or set(modules) != set(UPSTREAM_AXIOM_MODULES):
        raise BackendError("constructive isolation overlay module set is incomplete")
    for mod in UPSTREAM_AXIOM_MODULES:
        info = modules[mod]
        rel = UPSTREAM_SEPLOGIC_FILES[mod]
        up = _require_regular_file(upstream_sep / rel, f"upstream {mod}")
        if sha256(up) != info.get("upstream_sha256"):
            raise BackendError(f"upstream seplogic source changed: {mod}")
        derived = _require_regular_file(info["derived_file"], f"derived {mod}")
        expected_text = _DERIVERS[mod](up.read_text())
        if derived.read_text() != expected_text or sha256(derived) != info.get("derived_sha256"):
            raise BackendError(f"derived constructive source changed: {mod}")
        oantt = _require_regular_file(info["oantt_file"], f"compiled {mod}.oantt")
        if sha256(oantt) != info.get("oantt_sha256"):
            raise BackendError(f"compiled constructive artifact changed: {mod}")

    core_check = overlay.get("overlay_kernel_check")
    if (not isinstance(core_check, dict)
            or core_check.get("exit_code") != 0
            or sha256(_require_regular_file(core_check["log"], "overlay kernel log")) != core_check.get("log_sha256")):
        raise BackendError("constructive overlay dual-kernel check is missing, failed, or altered")

    clean_logic = Path(record["constructive_logic_cache"])
    if clean_logic.is_symlink() or not clean_logic.is_dir():
        raise BackendError("constructive logic cache directory is missing or indirect")
    expected_effective = [str(clean_logic.resolve(strict=True)), *original_caches[1:]]
    if record.get("effective_caches") != expected_effective:
        raise BackendError("constructive isolation effective cache list disagrees with Bazel closure")

    root_path = Path(root).resolve(strict=True)
    orig_logic = (root_path / original_caches[0]).resolve(strict=True)
    materialized = record.get("materialized_files")
    if not isinstance(materialized, dict) or not materialized:
        raise BackendError("constructive isolation materialized file index is missing")

    actual_files = {}
    for rel_path, path in _iter_oantt_files(clean_logic):
        actual_files[rel_path.as_posix()] = path
    if set(actual_files) != set(materialized):
        raise BackendError("constructive logic cache file set changed on disk")

    for rel_posix, meta in materialized.items():
        live_path = actual_files[rel_posix]
        live_sha = sha256(live_path)
        if live_sha != meta.get("sha256"):
            raise BackendError(f"constructive logic cache file changed on disk: {rel_posix}")
        if meta.get("replaced"):
            mod = meta.get("module")
            if mod not in modules or live_sha != modules[mod]["oantt_sha256"]:
                raise BackendError(f"replaced constructive module disagrees with overlay: {rel_posix}")
        else:
            orig_path = _require_regular_file(orig_logic / rel_posix, f"original logic module {rel_posix}")
            if sha256(orig_path) != live_sha:
                raise BackendError(f"unreplaced logic module disagrees with original Bazel cache: {rel_posix}")

    return True
