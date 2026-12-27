"""Extract source-bound Rust contracts and scalar MIR via Cargo and pinned rustc_driver (#46).

This frontend never imports libclang or C++ tooling. It enforces explicit
package/profile selection, checks toolchain/driver alignment, and fails closed
if compiler extraction output is absent (including warm Cargo cache hits that
skip invoking RUSTC_WRAPPER).
"""

import hashlib
import json
import os
from pathlib import Path
import secrets
import subprocess
import tempfile

from cpp_contracts.shared.schema import (
    INPUT_KIND,
    SCHEMA_VERSION,
    SEMANTICS,
    canonical_digest,
    unit_fingerprint,
    validate_shared_input,
)

from .composition import expand_local_calls
from .cursor import lower_cursor
from .suspension import link_states
from .contracts import RustContractError, decode_contract_metadata, typecheck_rust_contract

RUST_FRONTEND_VERSION = "1.0.0"
PINNED_NIGHTLY = "nightly-2026-08-20"
REPO_ROOT = Path(__file__).resolve().parents[2]
DRIVER_MANIFEST = REPO_ROOT / "rust/driver/Cargo.toml"


class RustExtractionError(ValueError):
    """Driver, toolchain, selection, metadata, or warm-cache extraction failure."""


class RustToolError(RustExtractionError):
    """A compiler, build or repository command failed during extraction."""


def _file_sha256(path):
    with Path(path).open("rb", buffering=0) as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def rust_frontend_identity(driver_path=None):
    here = Path(__file__).parent
    files = {
        "rust_frontend/features.py": _file_sha256(here / "features.py"),
        "rust_frontend/coverage.py": _file_sha256(here / "coverage.py"),
        "rust_frontend/dispatch.py": _file_sha256(here / "dispatch.py"),
        "driver/src/dispatch.rs": _file_sha256(REPO_ROOT / "rust/driver/src/dispatch.rs"),
        "rust_frontend/callbacks.py": _file_sha256(here / "callbacks.py"),
        "driver/src/boundaries/callbacks.rs": _file_sha256(REPO_ROOT / "rust/driver/src/boundaries/callbacks.rs"),
        "rust_frontend/boundaries.py": _file_sha256(here / "boundaries.py"),
        "driver/src/boundaries.rs": _file_sha256(REPO_ROOT / "rust/driver/src/boundaries.rs"),
        "driver/src/structured.rs": _file_sha256(REPO_ROOT / "rust/driver/src/structured.rs"),
        "rust_frontend/specialization.py": _file_sha256(here / "specialization.py"),
        "driver/src/specialization.rs": _file_sha256(REPO_ROOT / "rust/driver/src/specialization.rs"),
        "rust_frontend/external.py": _file_sha256(here / "external.py"),
        "driver/src/external.rs": _file_sha256(REPO_ROOT / "rust/driver/src/external.rs"),
        "driver/src/coverage.rs": _file_sha256(REPO_ROOT / "rust/driver/src/coverage.rs"),
        "rust_frontend/suspension.py": _file_sha256(here / "suspension.py"),
        "rust_frontend/nested.py": _file_sha256(here / "nested.py"),
        "rust_frontend/progress.py": _file_sha256(here / "progress.py"),
        "rust_frontend/frame.py": _file_sha256(here / "frame.py"),
        "rust_frontend/refinement.py": _file_sha256(here / "refinement.py"),
        "rust_frontend/inventory.py": _file_sha256(here / "inventory.py"),
        "verification/finite.py": _file_sha256(here.parent / "verification/finite.py"),
        "rust_frontend/composition.py": _file_sha256(here / "composition.py"),
        "rust_frontend/contracts.py": _file_sha256(here / "contracts.py"),
        "rust_frontend/extract.py": _file_sha256(here / "extract.py"),
        "driver/src/sync.rs": _file_sha256(REPO_ROOT / "rust/driver/src/sync.rs"),
        "driver/src/take.rs": _file_sha256(REPO_ROOT / "rust/driver/src/take.rs"),
        "driver/src/reader.rs": _file_sha256(REPO_ROOT / "rust/driver/src/reader.rs"),
        "driver/src/effects.rs": _file_sha256(REPO_ROOT / "rust/driver/src/effects.rs"),
        "rust_frontend/collections.py": _file_sha256(here / "collections.py"),
        "driver/src/events.rs": _file_sha256(REPO_ROOT / "rust/driver/src/events.rs"),
        "driver/src/lowering.rs": _file_sha256(REPO_ROOT / "rust/driver/src/lowering.rs"),
        "rust_frontend/llvm.py": _file_sha256(here / "llvm.py"),
        "rust_frontend/rlib.py": _file_sha256(here / "rlib.py"),
        "driver/src/preservation.rs": _file_sha256(REPO_ROOT / "rust/driver/src/preservation.rs"),
        "rust_frontend/exits.py": _file_sha256(here / "exits.py"),
        "rust_frontend/effects.py": _file_sha256(here / "effects.py"),
        "rust_frontend/synchronization.py": _file_sha256(here / "synchronization.py"),
        "rust_frontend/loans.py": _file_sha256(here / "loans.py"),
        "driver/src/loans.rs": _file_sha256(REPO_ROOT / "rust/driver/src/loans.rs"),
        "rust_frontend/origins.py": _file_sha256(here / "origins.py"),
        "driver/src/origins.rs": _file_sha256(REPO_ROOT / "rust/driver/src/origins.rs"),
        "driver/src/ownership.rs": _file_sha256(REPO_ROOT / "rust/driver/src/ownership.rs"),
        "driver/src/counted.rs": _file_sha256(REPO_ROOT / "rust/driver/src/counted.rs"),
        "driver/src/cursor.rs": _file_sha256(REPO_ROOT / "rust/driver/src/cursor.rs"),
        "rust_frontend/waker.py": _file_sha256(here / "waker.py"),
        "rust_frontend/waker_paths.py": _file_sha256(here / "waker_paths.py"),
        "rust_frontend/cursor.py": _file_sha256(here / "cursor.py"),
        "driver/src/atomic.rs": _file_sha256(REPO_ROOT / "rust/driver/src/atomic.rs"),
        "driver/src/suspension.rs": _file_sha256(REPO_ROOT / "rust/driver/src/suspension.rs"),
        "driver/src/cleanup.rs": _file_sha256(REPO_ROOT / "rust/driver/src/cleanup.rs"),
        "driver/src/frame.rs": _file_sha256(REPO_ROOT / "rust/driver/src/frame.rs"),
        "driver/src/main.rs": _file_sha256(REPO_ROOT / "rust/driver/src/main.rs"),
        "driver/Cargo.toml": _file_sha256(DRIVER_MANIFEST),
        "driver/rust-toolchain.toml": _file_sha256(REPO_ROOT / "rust/driver/rust-toolchain.toml"),
    }
    if driver_path and Path(driver_path).is_file():
        files["driver/binary"] = _file_sha256(driver_path)
    return {
        "name": "rust-rustc-mir",
        "version": RUST_FRONTEND_VERSION,
        "pinned_nightly": PINNED_NIGHTLY,
        "files": files,
        "fingerprint": canonical_digest(files),
    }


def _toolchain_info(toolchain=PINNED_NIGHTLY):
    """Verify the pinned nightly and its rustc-dev sysroot library exist."""
    ver = subprocess.run(
        ["rustc", f"+{toolchain}", "--version", "--verbose"],
        capture_output=True,
        text=True,
    )
    if ver.returncode != 0:
        raise RustToolError(
            f"pinned Rust toolchain `{toolchain}` is unavailable: {ver.stderr.strip() or ver.stdout.strip()}"
        )
    sysroot_proc = subprocess.run(
        ["rustc", f"+{toolchain}", "--print", "sysroot"],
        capture_output=True,
        text=True,
        check=True,
    )
    sysroot = Path(sysroot_proc.stdout.strip())
    lib_dir = sysroot / "lib"
    if not any(lib_dir.glob("librustc_driver*.so")):
        raise RustToolError(
            f"pinned toolchain `{toolchain}` lacks `rustc-dev` (librustc_driver*.so not found in {lib_dir})"
        )
    parsed = {}
    for line in ver.stdout.splitlines():
        if ":" in line:
            k, v = line.split(":", 1)
            parsed[k.strip()] = v.strip()
        elif line.startswith("rustc "):
            parsed["rustc_version_line"] = line.strip()
    return {
        "toolchain": toolchain,
        "sysroot": str(sysroot),
        "lib_dir": str(lib_dir),
        "version_info": parsed,
        "raw_version": ver.stdout.strip(),
    }


def ensure_driver_built(*, toolchain=PINNED_NIGHTLY, driver_manifest=DRIVER_MANIFEST, target_dir=None):
    """Build or verify the pinned rustc_driver helper binary."""
    info = _toolchain_info(toolchain)
    manifest = Path(driver_manifest).resolve()
    if not manifest.is_file():
        raise RustExtractionError(f"driver manifest not found: {manifest}")
    if target_dir is None and os.environ.get("CPP_CONTRACTS_DRIVER_TARGET_DIR"):
        target_dir = Path(os.environ["CPP_CONTRACTS_DRIVER_TARGET_DIR"])
    tdir = Path(target_dir).resolve() if target_dir else manifest.parent / "target"
    binary = tdir / "debug/cpp-contracts-rustc-driver"
    cmd = [
        "cargo",
        f"+{toolchain}",
        "build",
        "--manifest-path",
        str(manifest),
        "--target-dir",
        str(tdir),
    ]
    res = subprocess.run(cmd, capture_output=True, text=True)
    if res.returncode != 0 or not binary.is_file():
        raise RustToolError(
            f"failed to build rustc_driver helper under `{toolchain}`:\n{res.stderr.strip()}"
        )
    # Cargo releases its build lock before we publish the stamp. A second
    # extractor sharing this target must see either complete version.
    with tempfile.TemporaryDirectory(dir=tdir) as temp:
        stamp = Path(temp) / ".cpp-contracts-driver-toolchain"
        stamp.write_text(info["raw_version"] + "\n")
        stamp.replace(tdir / stamp.name)
    return binary, info


def _verify_driver_toolchain_match(driver_binary, toolchain_info):
    """Fail with a clear diagnostic if a prebuilt driver does not match the selected toolchain."""
    binary = Path(driver_binary).resolve()
    if not binary.is_file():
        raise RustExtractionError(f"rustc_driver binary not found: {binary}")
    stamp_path = binary.parent.parent / ".cpp-contracts-driver-toolchain"
    if stamp_path.is_symlink() or (stamp_path.exists() and not stamp_path.is_file()):
        raise RustExtractionError("invalid driver toolchain stamp")
    if stamp_path.is_file():
        recorded = stamp_path.read_text(errors="replace")
        if recorded != toolchain_info["raw_version"] + "\n":
            raise RustExtractionError(
                f"driver/toolchain mismatch: driver was built with `{recorded}`, "
                f"but active extraction toolchain is `{toolchain_info['raw_version']}`"
            )
    # Also check ELF RPATH/dynamic dependency resolution with the target sysroot lib dir.
    env = dict(os.environ)
    ld = env.get("LD_LIBRARY_PATH", "")
    env["LD_LIBRARY_PATH"] = f"{toolchain_info['lib_dir']}:{ld}" if ld else toolchain_info["lib_dir"]
    probe = subprocess.run([str(binary), "rustc", "-vV"], capture_output=True, text=True, env=env)
    if probe.returncode != 0:
        raise RustToolError(
            f"driver/toolchain mismatch: `{binary}` failed under `{toolchain_info['toolchain']}`: "
            f"{probe.stderr.strip()}"
        )
    return env


def _cargo_metadata(manifest_path, toolchain):
    res = subprocess.run(
        [
            "cargo",
            f"+{toolchain}",
            "metadata",
            "--no-deps",
            "--format-version",
            "1",
            "--manifest-path",
            str(manifest_path),
        ],
        capture_output=True,
        text=True,
    )
    if res.returncode != 0:
        raise RustToolError(f"cargo metadata failed: {res.stderr.strip()}")
    return json.loads(res.stdout)


def _git_state(root):
    git = ["git", "-c", "safe.directory=" + str(root), "-C", str(root)]
    rev = subprocess.run([*git, "rev-parse", "HEAD"], capture_output=True, text=True)
    if rev.returncode != 0:
        return None, None
    dirty = subprocess.run([*git, "status", "--porcelain"], capture_output=True, text=True)
    if dirty.returncode != 0:
        raise RustToolError("cannot determine source tree status: " + dirty.stderr.strip())
    return rev.stdout.strip(), bool(dirty.stdout.strip())


def _resolve_source_path(raw_path, workspace_root):
    p = Path(raw_path)
    if p.is_absolute():
        return p
    return (Path(workspace_root) / p).resolve()


def _compiler_inputs(args, target_dir, workspace_root):
    """Bind effective rustc options and the artifacts Rust actually imported."""
    normalized = []
    artifacts = {}
    for i, arg in enumerate(args):
        normalized.append(arg.replace(str(target_dir), "<cargo-target>"))
        if arg.startswith("--extern="):
            binding = arg.removeprefix("--extern=")
        elif i and args[i - 1] == "--extern":
            binding = arg
        else:
            continue
        name, separator, path = binding.partition("=")
        if separator:
            artifact = _resolve_source_path(path, workspace_root)
            if not artifact.is_file():
                raise RustExtractionError(f"missing compiler-selected dependency {name!r}")
            artifacts[f"extern:{i}:{name}"] = _file_sha256(artifact)
    return canonical_digest(normalized), artifacts


def extract_rust_shared_input(
    manifest_path,
    *,
    package,
    profile="dev",
    features=(),
    no_default_features=False,
    target_crate=None,
    target_triple=None,
    declared_profiles=None,
    toolchain=PINNED_NIGHTLY,
    driver_binary=None,
    target_dir=None,
    force_rebuild=True,
    include_uncontracted=False,
    exit_roots=(),
    preservation_roots=(),
    codegen=False,
    llvm=False,
    machine=False,
    archive_log=None,
    event_instances=False,
    panic=None,
):
    """Run Cargo with our pinned rustc_driver wrapper and return a validated shared bundle.

    Explicitly requires `manifest_path`, `package`, and `profile`.
    Detects missing compiler output (including warm Cargo runs that skip the wrapper)
    and fails closed.
    """
    manifest = Path(manifest_path).resolve()
    if not manifest.is_file():
        raise RustExtractionError(f"Cargo manifest not found: {manifest}")
    if not isinstance(package, str) or not package:
        raise RustExtractionError("explicit Cargo package selection is required")
    if profile not in {"dev", "release"}:
        raise RustExtractionError(f"unsupported Cargo profile {profile!r}; expected 'dev' or 'release'")

    if driver_binary is None:
        driver_bin, tc_info = ensure_driver_built(toolchain=toolchain)
    else:
        tc_info = _toolchain_info(toolchain)
        driver_bin = Path(driver_binary).resolve()
    run_env = _verify_driver_toolchain_match(driver_bin, tc_info)

    meta = _cargo_metadata(manifest, toolchain)
    workspace_root = Path(meta["workspace_root"]).resolve()
    pkg_obj = next((p for p in meta["packages"] if p["name"] == package), None)
    if pkg_obj is None:
        available = [p["name"] for p in meta["packages"]]
        raise RustExtractionError(f"package {package!r} not found in workspace; available: {available}")

    lib_target = next(
        (t for t in pkg_obj["targets"] if "lib" in t["kind"] or "rlib" in t["kind"]),
        None,
    )
    bin_target = next((t for t in pkg_obj["targets"] if "bin" in t["kind"]), None)
    selected_target = lib_target or bin_target
    if selected_target is None:
        raise RustExtractionError(f"package {package!r} has no library or binary target")

    crate_name = target_crate or selected_target["name"].replace("-", "_")
    target_flag = ["--lib"] if selected_target is lib_target else ["--bin", selected_target["name"]]

    with tempfile.TemporaryDirectory(prefix="cpp-contracts-rust-extract-") as tmp:
        tmp_path = Path(tmp)
        effective_target_dir = Path(target_dir).resolve() if target_dir else (tmp_path / "target")
        # Cargo only authorizes package cleanup in directories it created.
        # Never tag or clean an existing user directory. Give Cargo its own
        # child so a repeated extraction can reuse dependencies safely.
        if effective_target_dir.is_dir() and not (effective_target_dir / "CACHEDIR.TAG").is_file():
            effective_target_dir /= "cpp-contracts-target"
        extract_out = tmp_path / "extraction.json"
        nonce = secrets.token_hex(16)

        if force_rebuild and effective_target_dir.is_dir() and any(effective_target_dir.iterdir()):
            # Clean ONLY the selected package so dependencies remain warm while
            # guaranteeing Cargo invokes our RUSTC_WRAPPER for the target crate.
            clean_cmd = [
                "cargo",
                f"+{toolchain}",
                "clean",
                "--manifest-path",
                str(manifest),
                "--target-dir",
                str(effective_target_dir),
                "-p",
                package,
            ]
            if profile == "release":
                clean_cmd.append("--release")
            clean = subprocess.run(clean_cmd, capture_output=True, text=True, env=run_env)
            if clean.returncode:
                raise RustToolError(f"could not refresh Cargo package {package!r}: {clean.stderr.strip()}")

        cargo_cmd = [
            "cargo",
            f"+{toolchain}",
            "build" if codegen else "check",
            "--manifest-path",
            str(manifest),
            "--target-dir",
            str(effective_target_dir),
            "-p",
            package,
            *target_flag,
        ]
        if profile == "release":
            cargo_cmd.append("--release")
        if no_default_features:
            cargo_cmd.append("--no-default-features")
        if features:
            cargo_cmd.extend(["--features", ",".join(features)])
        if target_triple:
            cargo_cmd.extend(["--target", target_triple])

        wrapper_env = {
            **run_env,
            "RUSTC_WRAPPER": str(driver_bin),
            "CPP_CONTRACTS_RUST_PRESERVATION_ROOTS": "\n".join(preservation_roots),
            "CPP_CONTRACTS_RUST_EXIT_ROOTS": "\n".join(exit_roots),
            "CPP_CONTRACTS_RUST_EXTRACT_OUT": str(extract_out),
            "CPP_CONTRACTS_RUST_TARGET_CRATE": crate_name,
            "CPP_CONTRACTS_RUST_EXTRACT_NONCE": nonce,
        }
        wrapper_env.pop("CPP_CONTRACTS_RUST_EVENTS", None)
        if event_instances:
            if not codegen or not include_uncontracted or target_dir is None:
                raise RustExtractionError("event instances need a complete codegen inventory and target directory")
            wrapper_env["CPP_CONTRACTS_RUST_EVENTS"] = "1"
        wrapper_env.pop("CPP_CONTRACTS_RUST_CODEGEN", None)
        wrapper_env.pop("CPP_CONTRACTS_RUST_LLVM", None)
        if machine and not llvm:
            raise RustExtractionError("machine observation requires selected LLVM definitions")
        if llvm:
            if not codegen or not preservation_roots:
                raise RustExtractionError("LLVM observation needs codegen MIR and selected preservation roots")
            wrapper_env["CPP_CONTRACTS_RUST_LLVM"] = "1"
        if codegen:
            wrapper_env["CPP_CONTRACTS_RUST_CODEGEN"] = "1"
        if panic is not None:
            if panic not in ("abort", "unwind"):
                raise RustExtractionError("expected abort or unwind")
            wrapper_env[f"CARGO_PROFILE_{profile.upper()}_PANIC"] = panic
        proc = subprocess.run(cargo_cmd, capture_output=True, text=True, env=wrapper_env)
        if proc.returncode != 0:
            raise RustToolError(
                f"Cargo extraction failed for package {package!r} (profile={profile}):\n{proc.stderr.strip()}"
            )
        if not extract_out.is_file():
            raise RustExtractionError(
                f"missing compiler extraction output for crate `{crate_name}` "
                f"(warm Cargo cache did not invoke the compiler wrapper; pass force_rebuild=True or a fresh target_dir)"
            )
        raw = json.loads(extract_out.read_text())
        extract_out_mtime = extract_out.stat().st_mtime_ns
        if raw.get("nonce") != nonce:
            raise RustExtractionError("stale compiler extraction output (nonce mismatch)")
        args_hash, extern_digests = _compiler_inputs(raw["rustc_args"], effective_target_dir, workspace_root)
        if llvm:
            from .llvm import observe
            if machine:
                paths = next((f["preservation"]["llvm_paths"] for f in raw["functions"] if f.get("preservation")), ())
            since = extract_out.stat().st_mtime_ns
            observe(raw, effective_target_dir, since)
            if machine:
                from .rlib import observe_objects
                observe_objects(raw, paths, effective_target_dir, since, archive_log)

    frontend_id = rust_frontend_identity(driver_bin)
    source_file_digests = {}
    for sf in raw.get("source_files", []):
        resolved = _resolve_source_path(sf, workspace_root)
        if resolved.is_file():
            try:
                rel = resolved.relative_to(workspace_root).as_posix()
            except ValueError:
                rel = str(resolved)
            source_file_digests[rel] = _file_sha256(resolved)

    dep_digests = {"Cargo.toml": _file_sha256(manifest), **extern_digests}
    pkg_manifest = Path(pkg_obj["manifest_path"]).resolve()
    if pkg_manifest != manifest and pkg_manifest.is_file():
        dep_digests[pkg_manifest.relative_to(workspace_root).as_posix()] = _file_sha256(pkg_manifest)
    lock_file = workspace_root / "Cargo.lock"
    if lock_file.is_file():
        dep_digests["Cargo.lock"] = _file_sha256(lock_file)
    for dep in pkg_obj.get("dependencies", []):
        if dep.get("path"):
            dep_manifest = Path(dep["path"]) / "Cargo.toml"
            if dep_manifest.is_file():
                dep_digests[f"dep:{dep['name']}/Cargo.toml"] = _file_sha256(dep_manifest)
                dep_lib = Path(dep["path"]) / "src/lib.rs"
                if dep_lib.is_file():
                    dep_digests[f"dep:{dep['name']}/src/lib.rs"] = _file_sha256(dep_lib)

    profile_id = f"rust-{profile}" + ("-" + "+".join(sorted(features)) if features else "")
    profile_config = {
        "rustc_args_sha256": args_hash,
        "package": package,
        "crate_name": raw["crate_name"],
        "profile_name": profile,
        "target_triple": raw["target_triple"],
        "pointer_width": raw["pointer_width"],
        "opt_level": raw["opt_level"],
        "overflow_checks": raw["overflow_checks"],
        "debug_assertions": raw["debug_assertions"],
        "features": raw["features"],
        "cfg": raw["cfg"],
        "panic": raw["panic"],
        "no_default_features": bool(no_default_features),
        "mir_stage": raw["mir_stage"],
    }
    profile_input_fp = canonical_digest({
        "config": profile_config,
        "sources": source_file_digests,
        "dependencies": dep_digests,
    })
    compiler_fp = canonical_digest({
        "rustc": tc_info["raw_version"],
        "rustc_args_sha256": args_hash,
        "driver_sha256": _file_sha256(driver_bin),
        "target_triple": raw["target_triple"],
        "pointer_width": raw["pointer_width"],
        "opt_level": raw["opt_level"],
        "overflow_checks": raw["overflow_checks"],
        "features": raw["features"],
    })

    units, macro_versions = _scalar_units(
        raw, package=package, profile=profile, profile_id=profile_id,
        include_uncontracted=include_uncontracted, profile_input_fp=profile_input_fp,
        compiler_fp=compiler_fp, source_file_digests=source_file_digests, dep_digests=dep_digests,
        frontend_id=frontend_id, args_hash=args_hash,
    )
    profiles_out = [{
        "id": profile_id,
        "status": "extracted",
        "reason": None,
        "input_fingerprint": profile_input_fp,
        "configuration": profile_config,
        "units": units,
    }]
    for extra_profile in declared_profiles or ():
        if extra_profile != profile_id:
            profiles_out.append({
                "id": extra_profile,
                "status": "unexamined",
                "reason": "profile not selected for this Cargo extraction",
                "input_fingerprint": None,
                "configuration": {"profile_id": extra_profile},
                "units": [],
            })

    revision, dirty = _git_state(workspace_root)
    bundle = {
        "schema_version": SCHEMA_VERSION,
        "kind": INPUT_KIND,
        "semantics": SEMANTICS,
        "language": "rust",
        "frontend": {
            "name": "rust-rustc-mir",
            "version": RUST_FRONTEND_VERSION,
            "stage": raw["mir_stage"],
            "implementation_fingerprint": frontend_id["fingerprint"],
            "compiler_identity": {
                "rustc": tc_info["raw_version"],
                "toolchain": toolchain,
                "driver_version": raw["driver_version"],
                "driver_sha256": _file_sha256(driver_bin),
                "target_triple": raw["target_triple"],
                "macro_versions": sorted(macro_versions),
            },
        },
        "source_root": str(workspace_root),
        "source_revision": revision,
        "source_dirty": dirty,
        "toolchain": {
            "rustc_toolchain": toolchain,
            "rustc_version": tc_info["raw_version"],
            "driver_sha256": _file_sha256(driver_bin),
            "dependency_digests": dep_digests,
        },
        "trusted_components": [
            f"pinned Rust nightly ({toolchain}) and rustc HIR/MIR extraction at {raw['mir_stage']}",
            "cpp-contracts-macros inert HIR metadata encoding",
            "cpp_contracts.rust_frontend contract type-checking and MIR lowering",
        ],
        "profiles": profiles_out,
        # Group replay needs the full source set, but an unrelated edit
        # must not change the per-function cache configuration.
        "metadata": {"workspace_sources": canonical_digest({
            k: v for k, v in source_file_digests.items() if not Path(k).is_absolute()
        })},
    }
    if any(u["source_receipt"]["cursor_split"] for u in units):
        bundle["trusted_components"].append(
            "Rust slice len and split_at semantics, typed shared prefix and exclusive cursor update"
        )
    if any(u["source_receipt"]["atomic_event"] for u in units):
        bundle["trusted_components"].append(
            "Rust core atomic word semantics at one linearization point, without cross-thread ordering guarantees"
        )
    if event_instances:
        bundle["metadata"]["events"] = dict(raw["events"], since=extract_out_mtime)
    if include_uncontracted:
        bundle["metadata"].update({
            "selection": "all-function-bodies",
            "definition_count": len(raw["functions"]),
            "cargo_command": cargo_cmd,
            "rustc_args": raw["rustc_args"],
        })
    return validate_shared_input(bundle)


def _scalar_units(raw, *, package, profile, profile_id, include_uncontracted,
                  profile_input_fp, compiler_fp, source_file_digests, dep_digests, frontend_id, args_hash):
    """Use identical projection, contract and call lowering for both inventories."""
    units = []
    macro_versions = set()
    for fn in raw.get("functions", []):
        if fn["cursor_split"]:
            lower_cursor(fn)
        decoded = decode_contract_metadata(fn.get("contract_docs", []))
        if decoded is None:
            if not include_uncontracted:
                continue
            contract = {
                "status": "pending",
                "requires": [],
                "ensures": [],
                "outcomes": {
                    "throws": [{"op": "literal", "type": {"kind": "bool", "bits": 1, "signed": False}, "value": False}],
                    "panics": "forbidden",
                },
                "modifies": [{"op": "empty-footprint"}],
                "models": {},
                "proof": None,
                "annotation_source": fn["source"]["begin"],
                "contract_fingerprint": canonical_digest({"status": "pending", "def_hash": fn["def_hash"]}),
            }
            macro_version = "none"
            metadata_sha = canonical_digest("none")
        else:
            macro_version = decoded["macro_version"]
            macro_versions.add(macro_version)
            metadata_sha = decoded["metadata_sha256"]
            contract = typecheck_rust_contract(decoded, fn["parameters"], fn["result_type"], fn["source"],
                                               pointer_width=raw["pointer_width"], atomic_event=fn["atomic_event"],
                                               cursor_split=fn["cursor_split"], projections=fn["projections"])

        target_id = "rustc:" + canonical_digest({
            "crate_name": fn["crate_name"],
            "def_path": fn["def_path"],
            "def_hash": fn["def_hash"],
        })

        deps = []
        for dep in fn.get("dependencies", []):
            dep_tid = "rustc:" + canonical_digest({
                "crate_name": dep["crate_name"],
                "def_path": dep["callee_path"],
                "def_hash": dep["def_hash"],
            })
            deps.append({
                "target_id": dep_tid,
                "qualified_name": f"{dep['crate_name']}::{dep['callee_path']}",
                "kind": dep["kind"],
                "status": "unproved",
                "used_as_axiom": False,
            })

        ext_status = fn["extraction_status"]
        closure_status = ext_status
        unsupported_reason = fn["unsupported_reason"]
        body = fn["body"]
        if ext_status == "extracted" and deps:
            closure_status = "unsupported"
            unsupported_reason = "calls/dependencies require checked callee correspondence"

        src_file_key = fn["source"]["begin"]["file"]
        # Use the compiler source map (including its normalization of CRLF),
        # never offsets into an unrelated or remapped file on disk.
        text = fn["source_text"]
        src_fp = (hashlib.sha256(text.encode()).hexdigest()
                  if text is not None else canonical_digest(source_file_digests))

        unit = {
            "target_id": target_id,
            "qualified_name": fn["qualified_name"],
            "language": "rust",
            "profile_id": profile_id,
            "source": fn["source"],
            "extraction_status": ext_status,
            "closure_status": closure_status,
            "unsupported_reason": unsupported_reason,
            "parameters": fn["parameters"],
            "result_type": fn["result_type"],
            "body": body,
            "dependencies": deps,
            "assumptions": [],
            "contract": contract,
            "freshness": {
                "source_fingerprint": src_fp,
                "dependency_fingerprint": canonical_digest({"dep_files": dep_digests, "callees": deps, "cleanups": fn["cleanups"]}),
                "ir_fingerprint": canonical_digest({
                    "extraction_status": ext_status,
                    "body": body,
                    "overflow_checks": raw["overflow_checks"],
                }),
                "contract_fingerprint": contract["contract_fingerprint"],
                "profile_input_fingerprint": profile_input_fp,
                "compiler_fingerprint": compiler_fp,
                "frontend_fingerprint": frontend_id["fingerprint"],
            },
            "source_receipt": {
                "language": "rust",
                "package": package,
                "crate_name": fn["crate_name"],
                "def_path": fn["def_path"],
                "def_hash": fn["def_hash"],
                "parameter_projections": fn["projections"],
                "result_variants": fn["result_variants"],
                "synchronization": fn["synchronization"],
                "constructor": fn["constructor"],
                "guarded_take": fn["guarded_take"],
                "reader_paths": fn["reader_paths"],
                "effects": fn["effects"],
                "is_async": fn["is_async"],
                **({"preservation": {**fn["preservation"], "text": text}} if fn.get("preservation") else {}),
                **({"exits": fn["exits"]} if fn.get("exits") else {}),
                "mutable_parameters": fn["mutable_parameters"],
                "atomic_event": fn["atomic_event"],
                "cursor_split": fn["cursor_split"],
                "cleanups": fn["cleanups"],
                "coroutines": [{**frame, "dispatch": link_states(frame)} for frame in fn["coroutines"]],
                "induction": fn["induction"],
                "unrolled_backedges": fn["unrolled_backedges"],
                "rustc_args_sha256": args_hash,
                "mir_stage": raw["mir_stage"],
                "target_triple": raw["target_triple"],
                "pointer_width": raw["pointer_width"],
                "profile_name": profile,
                "opt_level": raw["opt_level"],
                "overflow_checks": raw["overflow_checks"],
                "features": raw["features"],
                "macro_version": macro_version,
                "contract_metadata_sha256": metadata_sha,
                "source_file": src_file_key,
            },
        }
        unit["unit_fingerprint"] = unit_fingerprint(unit)
        units.append(unit)

    expand_local_calls(units)
    units.sort(key=lambda u: (u["qualified_name"], u["target_id"]))
    return units, macro_versions
