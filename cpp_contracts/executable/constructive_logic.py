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

_FORBIDDEN_CHECKER_FLAGS = (
    "--allow-axioms",
    "--allow-holes",
    "--unproved",
    "--unproved-module",
    "--force",
    "--interfaces",
    "--logic-axiom",
    "--trust",
)


def _has_forbidden_flag(command):
    if not isinstance(command, list) or not all(isinstance(word, str) for word in command):
        return True
    return any(
        word in _FORBIDDEN_CHECKER_FLAGS
        or any(word.startswith(flag + "=") for flag in _FORBIDDEN_CHECKER_FLAGS)
        or word.startswith("--kernel=")
        for word in command
    )


def _require_non_symlink_dir(path, label):
    if not isinstance(path, (str, Path)) or not str(path):
        raise BackendError(f"{label} path is missing or invalid")
    p = Path(path)
    if p.is_symlink() or not p.is_dir():
        raise BackendError(f"{label} is missing or indirect: {p}")
    return p


def _require_no_symlink_components(base, target, label):
    """Verify ``target`` lies under ``base`` with zero symlink components."""
    base_resolved = base.resolve(strict=True)
    if target.is_symlink():
        raise BackendError(f"{label} must not redirect through a symlink: {target}")
    try:
        rel = target.relative_to(base)
    except ValueError:
        try:
            rel = target.resolve(strict=True).relative_to(base_resolved)
        except (OSError, ValueError) as error:
            raise BackendError(f"{label} escapes {base}: {target}") from error
    current = base
    for part in rel.parts:
        current = current / part
        if current.is_symlink():
            raise BackendError(f"{label} traverses symlink component: {current}")
    resolved = target.resolve(strict=True)
    if not resolved.is_relative_to(base_resolved):
        raise BackendError(f"{label} escapes {base_resolved}: {target}")
    return resolved


def _verify_pinned_binary(command_exe, pinned_binary, label):
    if pinned_binary is None:
        return
    if isinstance(pinned_binary, dict):
        if not isinstance(pinned_binary.get("file"), str) or not isinstance(pinned_binary.get("sha256"), str):
            raise BackendError(f"pinned {label} identity is malformed")
        expected_path = _require_regular_file(pinned_binary["file"], f"pinned {label}").resolve(strict=True)
        if sha256(expected_path) != pinned_binary["sha256"]:
            raise BackendError(f"pinned {label} binary changed on disk")
    else:
        expected_path = _require_regular_file(pinned_binary, f"pinned {label}").resolve(strict=True)
    if not isinstance(command_exe, (str, Path)) or not str(command_exe):
        raise BackendError(f"{label} command binary is missing or invalid")
    try:
        actual_path = Path(command_exe).resolve(strict=True)
    except (OSError, RuntimeError) as error:
        raise BackendError(f"{label} command binary is missing or unresolvable: {command_exe}") from error
    if actual_path != expected_path:
        raise BackendError(f"{label} command binary disagrees with pinned binary: {command_exe}")


def _verify_antt_library(antt_root, expected_antt_library):
    if not isinstance(expected_antt_library, dict) or not expected_antt_library:
        raise BackendError("expected_antt_library must be a nonempty mapping")
    resolved_antt_root = _require_non_symlink_dir(antt_root, "pinned antt_root").resolve(strict=True)
    lib_dir = _require_non_symlink_dir(resolved_antt_root / "lib", "pinned antt_root lib directory")
    actual = {}
    for dirpath, dirnames, filenames in os.walk(lib_dir, followlinks=False):
        dp = Path(dirpath)
        for dname in sorted(dirnames):
            if (dp / dname).is_symlink():
                raise BackendError(f"symlinked directory inside antt_root/lib: {dp / dname}")
        for fname in sorted(filenames):
            fpath = dp / fname
            if fpath.is_symlink():
                try:
                    target = fpath.resolve(strict=True)
                except (OSError, RuntimeError) as error:
                    raise BackendError(f"broken symlink inside antt_root/lib: {fpath}") from error
                if not target.is_relative_to(resolved_antt_root) or not target.is_file():
                    raise BackendError(
                        f"escaping or non-regular symlink inside antt_root/lib: {fpath} -> {target}"
                    )
                if fpath.suffix in {".antt", ".json"}:
                    actual[str(fpath.relative_to(resolved_antt_root))] = sha256(target)
            elif fpath.is_file() and fpath.suffix in {".antt", ".json"}:
                actual[str(fpath.relative_to(resolved_antt_root))] = sha256(fpath)
    if actual != expected_antt_library:
        raise BackendError("pinned antt_root/lib digests disagree with tools antt_library")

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
    """Yield ``(relative_path, path)`` for checked ``.oantt`` files (excluding ``records/``).

    Walks with ``followlinks=False`` and fails closed on any symlinked directory
    (including symlinked ``records``) or symlinked ``.oantt`` file.
    """
    base = _require_non_symlink_dir(directory, "cache directory")
    entries = []
    for dirpath, dirnames, filenames in os.walk(base, followlinks=False):
        dp = Path(dirpath)
        kept_dirs = []
        for dname in sorted(dirnames):
            dpath = dp / dname
            if dpath.is_symlink():
                raise BackendError(f"cache directory must not contain symlinked subdirectory: {dpath}")
            if dname == "records":
                continue
            kept_dirs.append(dname)
        dirnames[:] = kept_dirs
        for fname in sorted(filenames):
            if not fname.endswith(".oantt"):
                continue
            fpath = dp / fname
            if fpath.is_symlink() or not fpath.is_file():
                raise BackendError(f"cache entry is not a regular file: {fpath}")
            entries.append((fpath.relative_to(base), fpath))
    entries.sort(key=lambda item: item[0].as_posix())
    yield from entries


def has_upstream_axiom_modules(root, caches):
    """Return True if any cache in ``caches`` contains the pinned classical ``seplogic`` modules.

    Fails closed on symlinks and uses the same traversal rules as ``_iter_oantt_files``.
    """
    if not caches:
        return False
    root_path = Path(root)
    target_names = {f"{mod}.oantt" for mod in UPSTREAM_AXIOM_MODULES}
    target_mods = frozenset(UPSTREAM_AXIOM_MODULES)
    for rel_cache in caches:
        cache_dir = root_path / rel_cache
        if cache_dir.is_symlink():
            raise BackendError(f"cache directory must not redirect through a symlink: {cache_dir}")
        if not cache_dir.exists():
            continue
        if not cache_dir.is_dir():
            raise BackendError(f"cache path is not a directory: {cache_dir}")
        for _, fpath in _iter_oantt_files(cache_dir):
            if fpath.name in target_names:
                return True
            if fpath.name.startswith("seplogic.") and parse_oantt_header(fpath)["module"] in target_mods:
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
    if elab_res.get("status") != "checked" or elab_res["exit_code"] != 0:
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
    if (core_res.get("status") != "checked"
            or core_res["exit_code"] != 0
            or not core_lines
            or core_lines[-1] != "passed"
            or "kernel: new" not in core_lines
            or "kernel: proved" not in core_lines
            or core_lines.index("kernel: new") >= core_lines.index("kernel: proved")
            or any(line.startswith("antt-core:") for line in core_lines)):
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
    logic_dir = _require_non_symlink_dir(root_path / logic_rel, "original logic cache").resolve(strict=True)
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
    for rel_path, oantt_path in _iter_oantt_files(logic_dir):
        hdr = parse_oantt_header(oantt_path)
        mod = hdr["module"]
        if hdr["is_part"]:
            if mod in replacements:
                raise BackendError(f"replaced upstream axiom module unexpectedly has a part file: {rel_path}")
            continue
        if mod in logic_index:
            raise BackendError(f"duplicate non-part checked module in logic cache: {mod} ({rel_path})")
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


def _walk_clean_logic_all_entries(clean_logic):
    """Walk EVERY entry under ``clean_logic`` fail-closed: zero symlinks, zero ``records/``, regular files only."""
    base = _require_non_symlink_dir(clean_logic, "constructive logic cache directory")
    actual_files = {}
    for dirpath, dirnames, filenames in os.walk(base, followlinks=False):
        dp = Path(dirpath)
        for dname in sorted(dirnames):
            dpath = dp / dname
            if dpath.is_symlink():
                raise BackendError(f"constructive logic cache contains symlinked directory: {dpath}")
            if dname == "records":
                raise BackendError(f"constructive logic cache must not contain records directory: {dpath}")
        for fname in sorted(filenames):
            fpath = dp / fname
            if fpath.is_symlink() or not fpath.is_file():
                raise BackendError(f"constructive logic cache contains symlink or non-regular entry: {fpath}")
            actual_files[fpath.relative_to(base).as_posix()] = fpath
    return actual_files


def _verify_overlay_checks(overlay, overlay_cache, *, core_binary=None, antt_binary=None):
    # 1. Verify driver elaboration check.
    elab_checks = overlay.get("elaboration_checks")
    if not isinstance(elab_checks, dict) or not isinstance(elab_checks.get("driver"), dict):
        raise BackendError("constructive overlay lacks driver elaboration check record")
    driver = elab_checks["driver"]
    if (driver.get("status") != "checked"
            or type(driver.get("exit_code")) is not int
            or driver["exit_code"] != 0):
        raise BackendError("constructive overlay elaboration check did not pass cleanly")
    elab_cmd = driver.get("command")
    if (not isinstance(elab_cmd, list) or len(elab_cmd) < 3
            or elab_cmd[1] != "check" or _has_forbidden_flag(elab_cmd)):
        raise BackendError("constructive overlay elaboration invocation is malformed or uses forbidden flags")
    _verify_pinned_binary(elab_cmd[0], antt_binary, "antt")
    elab_log = _require_regular_file(driver.get("log"), "overlay elaboration log")
    if sha256(elab_log) != driver.get("log_sha256"):
        raise BackendError("constructive overlay elaboration log changed")

    # 2. Verify dual-kernel overlay check.
    core_check = overlay.get("overlay_kernel_check")
    if (not isinstance(core_check, dict)
            or core_check.get("status") != "checked"
            or type(core_check.get("exit_code")) is not int
            or core_check["exit_code"] != 0):
        raise BackendError("constructive overlay dual-kernel check is missing, failed, or altered")
    core_cmd = core_check.get("command")
    if (not isinstance(core_cmd, list) or len(core_cmd) < 4
            or _has_forbidden_flag(core_cmd)
            or core_cmd.count("--kernel") != 1):
        raise BackendError("constructive overlay kernel invocation is malformed or uses forbidden flags")
    kernel_idx = core_cmd.index("--kernel")
    if kernel_idx + 1 >= len(core_cmd) or core_cmd[kernel_idx + 1] != "both":
        raise BackendError("constructive overlay kernel invocation must run `--kernel both`")
    _verify_pinned_binary(core_cmd[0], core_binary, "antt-core")
    target_cache = _require_non_symlink_dir(core_cmd[-1], "overlay kernel check target cache")
    if target_cache.resolve(strict=True) != overlay_cache.resolve(strict=True):
        raise BackendError("constructive overlay kernel check targeted a different cache directory")
    core_log = _require_regular_file(core_check.get("log"), "overlay kernel log")
    if sha256(core_log) != core_check.get("log_sha256"):
        raise BackendError("constructive overlay kernel log changed")
    lines = core_log.read_text(errors="strict").splitlines()
    if (not lines or lines[-1] != "passed"
            or "kernel: new" not in lines or "kernel: proved" not in lines
            or lines.index("kernel: new") >= lines.index("kernel: proved")
            or any(line.startswith("antt-core:") for line in lines)):
        raise BackendError("constructive overlay kernel log lacks both clean phases or terminal passed")


def verify_constructive_isolation(
    record,
    *,
    root,
    original_caches,
    antt_root,
    core_binary=None,
    antt_binary=None,
    expected_antt_library=None,
):
    """Fail-closed freshness & integrity check of a constructive cache isolation record.

    ``antt_root`` must be explicitly supplied from a pinned tool binding (never
    trusted from the untrusted JSON ``overlay["antt_root"]`` field).
    """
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

    if antt_root is None:
        raise BackendError("verify_constructive_isolation requires an explicit pinned antt_root")
    pinned_antt_root = _require_non_symlink_dir(antt_root, "pinned antt_root")
    resolved_antt_root = pinned_antt_root.resolve(strict=True)

    overlay = record.get("overlay")
    if not isinstance(overlay, dict):
        raise BackendError("constructive isolation lacks overlay metadata")
    if str(resolved_antt_root) != overlay.get("antt_root"):
        raise BackendError("constructive isolation antt_root differs from pinned tool root")
    if expected_antt_library is not None:
        _verify_antt_library(resolved_antt_root, expected_antt_library)

    overlay_cache = _require_non_symlink_dir(overlay.get("overlay_cache"), "constructive overlay cache")
    if str(overlay_cache.resolve(strict=True)) != overlay.get("overlay_cache"):
        raise BackendError("constructive overlay cache path is not canonical")

    upstream_sep = resolved_antt_root / "port/seplogic"
    upstream_proj = _require_regular_file(upstream_sep / "antt-project.json", "upstream seplogic antt-project.json")
    if sha256(upstream_proj) != overlay.get("upstream_project_sha256"):
        raise BackendError("upstream seplogic antt-project.json changed")
    derived_proj = _require_regular_file(overlay.get("derived_project_file"), "derived seplogic antt-project.json")
    if (derived_proj.read_text() != _canonical_project_json(upstream_proj, resolved_antt_root)
            or sha256(derived_proj) != overlay.get("derived_project_sha256")):
        raise BackendError("derived constructive seplogic antt-project.json changed")

    modules = overlay.get("modules")
    if not isinstance(modules, dict) or set(modules) != set(UPSTREAM_AXIOM_MODULES):
        raise BackendError("constructive isolation overlay module set is incomplete")
    for mod in UPSTREAM_AXIOM_MODULES:
        info = modules[mod]
        if not isinstance(info, dict):
            raise BackendError(f"malformed overlay module metadata: {mod}")
        rel = UPSTREAM_SEPLOGIC_FILES[mod]
        up = _require_regular_file(upstream_sep / rel, f"upstream {mod}")
        if sha256(up) != info.get("upstream_sha256"):
            raise BackendError(f"upstream seplogic source changed: {mod}")
        derived = _require_regular_file(info.get("derived_file"), f"derived {mod}")
        expected_text = _DERIVERS[mod](up.read_text())
        if derived.read_text() != expected_text or sha256(derived) != info.get("derived_sha256"):
            raise BackendError(f"derived constructive source changed: {mod}")
        oantt = _require_regular_file(info.get("oantt_file"), f"compiled {mod}.oantt")
        _require_no_symlink_components(overlay_cache, oantt, f"compiled {mod}.oantt")
        if sha256(oantt) != info.get("oantt_sha256"):
            raise BackendError(f"compiled constructive artifact changed: {mod}")
        oantt_hdr = parse_oantt_header(oantt)
        if (oantt_hdr["module"] != mod
                or oantt_hdr["is_part"] is not False
                or oantt_hdr["digest"] != info.get("oantt_digest")):
            raise BackendError(f"compiled constructive artifact header disagrees with metadata: {mod}")

    _verify_overlay_checks(overlay, overlay_cache, core_binary=core_binary, antt_binary=antt_binary)

    clean_logic = _require_non_symlink_dir(record.get("constructive_logic_cache"), "constructive logic cache")
    expected_effective = [str(clean_logic.resolve(strict=True)), *original_caches[1:]]
    if record.get("effective_caches") != expected_effective:
        raise BackendError("constructive isolation effective cache list disagrees with Bazel closure")

    root_path = Path(root).resolve(strict=True)
    orig_logic = _require_non_symlink_dir(root_path / original_caches[0], "original logic cache")
    materialized = record.get("materialized_files")
    if not isinstance(materialized, dict) or not materialized:
        raise BackendError("constructive isolation materialized file index is missing")

    actual_files = _walk_clean_logic_all_entries(clean_logic)
    if set(actual_files) != set(materialized):
        raise BackendError("constructive logic cache file set changed on disk")

    for rel_posix, meta in materialized.items():
        if not isinstance(meta, dict) or type(meta.get("replaced")) is not bool:
            raise BackendError(f"malformed materialized entry metadata: {rel_posix}")
        live_path = actual_files[rel_posix]
        live_sha = sha256(live_path)
        if live_sha != meta.get("sha256"):
            raise BackendError(f"constructive logic cache file changed on disk: {rel_posix}")
        live_hdr = parse_oantt_header(live_path)
        if live_hdr["module"] != meta.get("module") or live_hdr["is_part"] is not False:
            raise BackendError(f"constructive logic cache module header disagrees with metadata: {rel_posix}")
        if meta["replaced"]:
            mod = meta.get("module")
            if mod not in UPSTREAM_AXIOM_MODULES or live_sha != modules[mod]["oantt_sha256"]:
                raise BackendError(f"replaced constructive module disagrees with overlay: {rel_posix}")
        else:
            orig_path = _require_regular_file(orig_logic / rel_posix, f"original logic module {rel_posix}")
            _require_no_symlink_components(orig_logic, orig_path, f"original logic module {rel_posix}")
            if sha256(orig_path) != live_sha:
                raise BackendError(f"unreplaced logic module disagrees with original Bazel cache: {rel_posix}")

    return True
