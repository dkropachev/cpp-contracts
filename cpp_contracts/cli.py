"""Run fresh source-linked checks and inspect historical reports."""

import argparse
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys

from .runs import Run, RunError, read_json


def parser():
    result = argparse.ArgumentParser(description=__doc__)
    commands = result.add_subparsers(dest="command", required=True)
    for command in ("inventory", "check", "verify"):
        sub = commands.add_parser(command, aliases=("coverage-check",)) if command == "check" else commands.add_parser(command)
        for name in ("source-root", "profiles", "toolchain-lock", "output-directory"):
            sub.add_argument("--" + name, type=Path, required=True)
        if command == "verify":
            sub.add_argument("--compilation-database", type=Path, required=True)
        else:
            databases = sub.add_mutually_exclusive_group(required=True)
            databases.add_argument("--compilation-database", type=Path)
            databases.add_argument("--configuration", action="append", help="repeat PROFILE=actual-compilation-database")
            sub.add_argument("--durable", action="store_true",
                             help="retain complete disk-backed inventory store(s); supports --compilation-database or --configuration")
        sub.add_argument("--profile", dest="selected_profiles", action="append", required=True)
        sub.add_argument("--include-prefix", action="append", default=[])
        sub.add_argument("--exclude-prefix", action="append", default=[])
        sub.add_argument("--libclang", dest="library")
        sub.add_argument("--parse-excluded-translation-units", action="store_true")
        if command == "check":
            sub.add_argument("--base-revision", required=True)
            sub.add_argument("--baseline-path", required=True)
        if command == "verify":
            for name in ("rattle-root", "antt", "antt-core", "bazel"):
                sub.add_argument("--" + name, type=Path, required=True)
            sub.add_argument("--timeout", type=int, default=1800)
            sub.add_argument("--build-jobs", type=int, default=2)
            sub.add_argument("--build-memory-mb", type=int, default=12000)
            sub.add_argument("--counterexamples", type=Path)
            sub.add_argument("--backend", choices=("dev", "o3"), default="dev")
            sub.add_argument("--whole-program", action="store_true")
            sub.add_argument("--allow-backend-fallback", action="store_true")
            sub.add_argument("--strategy", choices=("scalar", "shared", "lifetime", "async", "state-preservation"), default="scalar")
            sub.add_argument("--source-components", action="store_true",
                             help="check source components only; never returns proved or exit 0")
            sub.add_argument("--expected-outcomes", type=Path,
                             help="reviewed strategy's canonical-ID outcome map")
            sub.add_argument("--async-factor-target", action="append", default=[])
            sub.add_argument("--selected-definition", action="append", default=[],
                             help="repeat a canonical supporting definition ID; does not narrow annotation scope")
            sub.add_argument("--checked-target", action="append", default=[], metavar="PROFILE=CANONICAL_ID",
                             help="check only these targets; other input rows remain unproved")
            sub.add_argument("--native-lifecycle-owner", action="append", default=[],
                             help="repeat a canonical method ID for the installed lifetime collector")
            sub.add_argument("--builtin-target", action="append", default=[],
                             help="repeat a canonical builtin target ID for the installed lifetime collector")
            sub.add_argument("--loop-bounds", type=Path,
                             help="lifetime strategy JSON map from canonical loop IDs to bounds 0..8")
            sub.add_argument("--suite", type=Path,
                             help="declarative Suite plan; runs the installed full-verification suite API")
            sub.add_argument("--evidence-store", type=Path,
                             help="immutable checked-evidence directory separate from build artifacts (#49, #186)")
            sub.add_argument("--previous-index", type=Path,
                             help="previous incremental index.json for conservative affected-contract selection (#49, #186)")
            sub.add_argument("--max-workers", type=int, default=2,
                             help="bounded concurrent prover jobs for incremental verification (1..16)")
            sub.add_argument("--progress-premise", action="append", default=[],
                             help="explicit fairness/progress premise (or TARGET_ID=premise); bound in keys and replay bundles without discharging progress")
    for command in ("scaffold", "lint"):
        sub = commands.add_parser(command)
        inputs = sub.add_mutually_exclusive_group(required=True)
        inputs.add_argument("--inventory", type=Path)
        inputs.add_argument("--inventory-directory", type=Path,
                            help="explicit complete durable inventory directory; never loads its full JSON archive")
        inputs.add_argument("--configuration-directory", action="append", metavar="PROFILE=DIRECTORY",
                            help="repeat PROFILE=durable-inventory-directory to combine per-profile durable inventories")
        sub.add_argument("--output-directory", type=Path, required=True)
        sub.add_argument("--libclang", dest="library")
    coverage = commands.add_parser("coverage-rust", help="inventory public roots in dev and release")
    coverage.add_argument("--manifest-path", type=Path, required=True)
    coverage.add_argument("--package", dest="packages", action="append", required=True)
    coverage.add_argument("--feature", dest="features", action="append", default=[])
    coverage.add_argument("--no-default-features", action="store_true")
    coverage.add_argument("--compare-to", type=Path, help="require agreement with this coverage.json")
    coverage.add_argument("--output-directory", type=Path, required=True)
    rust = argparse.ArgumentParser(add_help=False)
    rust.add_argument("--manifest-path", type=Path, required=True)
    rust.add_argument("--package", required=True)
    rust.add_argument("--profile", choices=("dev", "release"), default="dev")
    rust.add_argument("--feature", dest="features", action="append", default=[])
    rust.add_argument("--no-default-features", action="store_true")
    rust.add_argument("--declared-profile", dest="declared_profiles", action="append", default=[])
    rust.add_argument("--target-dir", type=Path)
    rust.add_argument("--driver-binary", type=Path)
    rust.add_argument("--toolchain", default="nightly-2026-08-20")
    rust.add_argument("--output-directory", type=Path, required=True)
    commands.add_parser("inventory-rust", parents=[rust])
    sub = commands.add_parser("verify-rust", parents=[rust])
    sub.add_argument("--suite", type=Path, help="check a full Rust safety suite with concrete negative witnesses")
    sub.add_argument("--toolchain-lock", type=Path, required=True)
    for name in ("rattle-root", "antt", "antt-core", "bazel"):
        sub.add_argument("--" + name, type=Path, required=True)
    sub.add_argument("--timeout", type=int, default=1800)
    sub.add_argument("--build-jobs", type=int, default=2)
    sub.add_argument("--build-memory-mb", type=int, default=12000)
    sub.add_argument("--counterexamples", type=Path)
    sub.add_argument("--backend", choices=("dev", "o3"), default="dev")
    sub.add_argument("--whole-program", action="store_true")
    sub.add_argument("--allow-backend-fallback", action="store_true")
    sub.add_argument("--source-components", action="store_true",
                     help="check source contracts only; never returns proved or exit 0")
    sub.add_argument("--checked-target", action="append", default=[], metavar="PROFILE=CANONICAL_ID_OR_NAME",
                     help="check only these targets; other input rows remain unproved")
    sub.add_argument("--evidence-store", type=Path,
                     help="immutable checked-evidence directory separate from build artifacts (#49, #186)")
    sub.add_argument("--previous-index", type=Path,
                     help="previous incremental index.json for conservative affected-contract selection (#49, #186)")
    sub.add_argument("--max-workers", type=int, default=2,
                     help="bounded concurrent prover jobs for incremental verification (1..16)")
    sub.add_argument("--progress-premise", action="append", default=[],
                     help="explicit fairness/progress premise (or TARGET_ID=premise); bound in keys and replay bundles without discharging progress")
    sub = commands.add_parser("report")
    sub.add_argument("--run", type=Path, required=True)
    sub.add_argument("--format", choices=("text", "json"), default="text")
    sub.add_argument("--require-completed", action="store_true",
                     help="fail closed with exit 2 if the run is running, interrupted, or errored")
    sub.add_argument("--require-success", action="store_true",
                     help="fail closed with exit 2 unless the run completed with exit code 0")
    sub = commands.add_parser("replay")
    sub.add_argument("--bundle", type=Path, required=True,
                     help="replay-bundle.json file or verification run directory")
    sub.add_argument("--compare-bundle", type=Path,
                     help="reference clean run directory or replay-bundle.json for clean-vs-incremental equivalence checking")
    sub.add_argument("--evidence-store", type=Path,
                     help="immutable checked-evidence directory to cross-verify reused receipts")
    sub.add_argument("--fresh-input", type=Path,
                     help="fresh shared-input.json or input-ir.json to check source correspondence against")
    sub.add_argument("--fresh-contracts", type=Path,
                     help="fresh input-contracts.json paired with --fresh-input IR")
    sub.add_argument("--expected-strategy", choices=("scalar", "shared", "lifetime", "async", "state-preservation"))
    sub.add_argument("--expected-proof-scope", choices=("full", "source-contracts"))
    sub.add_argument("--progress-premise", action="append", default=[])
    sub.add_argument("--format", choices=("text", "json"), default="text")
    sub = commands.add_parser(
        "coverage-gate",
        aliases=("gate",),
        help="enforce complete multi-profile coverage, replay soundness, and boundary compliance (#189)",
    )
    sub.add_argument("--coverage-manifest", type=Path, required=True,
                     help="annotation-coverage, rust-workspace-coverage, or rust-function-inventory JSON")
    sub.add_argument("--replay-bundle", dest="replay_bundles", type=Path, action="append", default=[],
                     help="repeatable verification-replay-bundle JSON or run directory")
    sub.add_argument("--clean-replay-bundle", dest="clean_replay_bundles", type=Path, action="append", default=[],
                     help="repeatable clean reference replay bundle or run directory for equivalence checking")
    sub.add_argument("--verification-report", dest="verification_reports", type=Path, action="append", default=[],
                     help="optional verification report JSON to reconcile against replay bundles")
    sub.add_argument("--profile-matrix", type=Path,
                     help="profile-matrix JSON or environment/profiles.json defining required configurations")
    sub.add_argument("--boundary-registry", type=Path,
                     help="boundary registry JSON (e.g. Seastar impossible-and-trusted.json)")
    sub.add_argument("--boundary-report", type=Path,
                     help="boundary accounting report JSON matching --boundary-registry")
    sub.add_argument("--evidence-store", type=Path,
                     help="immutable checked-evidence directory to cross-verify reused receipts")
    sub.add_argument("--fresh-input", type=Path,
                     help="optional fresh shared-input.json to verify source correspondence")
    sub.add_argument("--expected-strategy", choices=("scalar", "shared", "lifetime", "async", "state-preservation"))
    sub.add_argument("--progress-premise", action="append", default=[])
    sub.add_argument("--require-clean-equivalence", action="store_true",
                     help="require clean-vs-incremental equivalence verification for every replay bundle")
    sub.add_argument("--require-boundary-registry", action="store_true",
                     help="fail closed unless --boundary-registry is provided and compliant")
    sub.add_argument("--require-unconditional-proved", action="store_true",
                     help="fail closed unless consolidated overall_verdict is unconditional 'proved'")
    sub.add_argument("--allow-dirty", action="store_true",
                     help="do not fail solely because source_dirty is true")
    sub.add_argument("--repo-root", type=Path,
                     help="optional repository root for boundary source path normalization/validation")
    sub.add_argument("--validate-boundary-paths", action="store_true",
                     help="validate non-generated boundary registry source paths exist under --repo-root")
    sub.add_argument("--write-json", type=Path,
                     help="atomically write consolidated machine-readable JSON gate report to this path")
    sub.add_argument("--write-markdown", type=Path,
                     help="atomically write consolidated Markdown gate report to this path")
    sub.add_argument("--format", choices=("text", "json", "markdown"), default="text")
    return result


def inventory_options(options):
    values = {"selected_profiles": options.selected_profiles,
              "include_prefixes": options.include_prefix or ["."],
              "exclude_prefixes": options.exclude_prefix, "library": options.library}
    if hasattr(options, "parse_excluded_translation_units"):
        values["parse_excluded_translation_units"] = options.parse_excluded_translation_units
    return values


def inventory_exit(report, selected):
    profiles = report["profiles"]
    if not selected or set(selected) - {p["id"] for p in profiles}:
        raise RunError("selected profiles are absent from the declared inventory")
    if any(p["status"] == "tool-error" for p in profiles):
        return 2
    return 0 if all(p["status"] == "inventoried" for p in profiles if p["id"] in selected) else 1


def lint_exit(report):
    if any(row["code"] == "tool-error" for row in report.get("diagnostics", [])):
        return 2
    return 0 if report["status"] == "passed" else 1


def trusted_baseline(source_root, revision, path):
    """Read policy from a caller-selected immutable base, never from PR-head bytes."""
    if not re.fullmatch(r"[0-9a-f]{40}", revision):
        raise RunError("base revision must be a full 40-character Git commit SHA")
    relative = PurePosixPath(path)
    if relative.is_absolute() or ".." in relative.parts or not relative.parts or path != relative.as_posix():
        raise RunError("baseline path must be a normalized repository-relative path")
    git = ["git", "-c", "safe.directory=" + str(source_root), "-C", str(source_root)]
    def require_commit(identifier):
        result = subprocess.run([*git, "cat-file", "-t", identifier], capture_output=True, text=True, timeout=30)
        if result.returncode or result.stdout.strip() != "commit":
            raise RunError("baseline revision must identify an available commit object")
    require_commit(revision)
    ancestor = subprocess.run([*git, "merge-base", "--is-ancestor", revision, "HEAD"], capture_output=True, timeout=30)
    if ancestor.returncode:
        raise RunError("base commit must be an available ancestor of the source checkout")
    result = subprocess.run([*git, "cat-file", "blob", revision + ":" + path], capture_output=True, check=True, timeout=30)
    value = json.loads(result.stdout)
    if not isinstance(value, dict):
        raise RunError("base annotation policy must be a JSON object")
    from .coverage.policy import digest
    if (value.get("schema_version") != 1 or value.get("kind") != "annotation-baseline"
            or value.get("baseline_fingerprint") != digest({k: v for k, v in value.items() if k != "baseline_fingerprint"})):
        raise RunError("base policy schema or fingerprint is invalid")
    for origin in (value["source_revision"], value["synchronization"]["revision"]):
        if not isinstance(origin, str) or not re.fullmatch(r"[0-9a-f]{40}", origin):
            raise RunError("base policy requires immutable source and synchronization revisions")
        require_commit(origin)
        relation = subprocess.run([*git, "merge-base", "--is-ancestor", origin, revision], capture_output=True, timeout=30)
        if relation.returncode:
            raise RunError("baseline provenance does not belong to the selected source history")
    evidence = {"schema_version": 1, "kind": "ci-baseline", "revision": revision, "path": path,
                "sha256": hashlib.sha256(result.stdout).hexdigest(),
                "trust": "caller must select the trusted PR base commit; PR-head policy bytes are ignored"}
    return value, evidence


def _parse_profile_paths(items, *, label, selected_profiles=None):
    result = {}
    for item in items:
        identifier, separator, filename = item.partition("=")
        if not separator or not identifier or not filename or identifier in result:
            raise RunError(f"{label} require distinct PROFILE=path pairs")
        result[identifier] = Path(filename)
    if selected_profiles is not None and set(result) != set(selected_profiles):
        raise RunError("configuration IDs must exactly match the explicitly selected profiles")
    return result


def run_source(options, run):
    if getattr(options, "durable", False):
        return run_durable_source(options, run)
    from .inventory import inventory
    values = inventory_options(options)
    if options.configuration:
        from .coverage import combine
        configurations = _parse_profile_paths(options.configuration, label="configurations",
                                              selected_profiles=options.selected_profiles)
        reports = {}
        for index, (identifier, database) in enumerate(sorted(configurations.items())):
            reports[identifier] = inventory(options.source_root, database, options.profiles, options.toolchain_lock,
                                            **{**values, "selected_profiles": [identifier]})
            run.add(f"inventory-profile-{index}.json", reports[identifier])
        current = combine(reports)
    else:
        current = inventory(options.source_root, options.compilation_database, options.profiles, options.toolchain_lock, **values)
    run.add("inventory.json", current)
    code = inventory_exit(current, options.selected_profiles)
    if options.command == "inventory" or code:
        return code
    from .coverage.policy import _check
    try:
        baseline, evidence = trusted_baseline(Path(options.source_root).resolve(), options.base_revision, options.baseline_path)
    except Exception:
        # Lint diagnostics still take precedence over an unusable base.
        from .contracts import lint
        checked = lint(current, library=options.library)
        run.add("lint.json", checked)
        code = lint_exit(checked)
        if code:
            return code
        raise

    # Let the policy compare its fresh lint before writing artifacts.
    # Keep the lint and base even if comparison raises.
    lint_results = []
    try:
        covered = _check(current, baseline, library=options.library, lint_results=lint_results)
    finally:
        if lint_results:
            run.add("lint.json", lint_results[0])
            run.add("baseline.json", evidence)
    run.add("coverage.json", covered)
    return lint_exit(covered)


def run_durable_source(options, run):
    from .inventory.durable import inventory_durable, open_inventories, open_inventory
    from .durable_runs import retain_inventory
    values = inventory_options(options)
    if options.configuration:
        configurations = _parse_profile_paths(options.configuration, label="configurations",
                                              selected_profiles=options.selected_profiles)
        ordered = sorted(configurations.items())
        profile_dirs = {identifier: run.directory / f"inventory-profile-{index}"
                        for index, (identifier, _) in enumerate(ordered)}
        run.manifest["durable_inventory_request"] = {
            "kind": "owned-multi",
            "profiles": {identifier: directory.name for identifier, directory in profile_dirs.items()},
        }
        run.save()
        for identifier, database in ordered:
            inventory_durable(profile_dirs[identifier], options.source_root, database,
                              options.profiles, options.toolchain_lock,
                              **{**values, "selected_profiles": [identifier]})
        with open_inventories(profile_dirs) as stored:
            code = inventory_exit(stored.report, options.selected_profiles)
            for index, (identifier, _) in enumerate(ordered):
                retain_inventory(run, profile_dirs[identifier], owned=True,
                                 artifact_name=f"durable-inventory-profile-{index}.json")
            if options.command == "inventory" or code:
                return code
            from .coverage import check
            baseline, evidence = trusted_baseline(Path(options.source_root).resolve(), options.base_revision, options.baseline_path)
            run.add("baseline.json", evidence)
            with stored._dispatch_report() as report:
                covered = check(report, baseline, library=options.library)
            run.add("coverage.json", covered)
            return lint_exit(covered)
    directory = run.directory / "inventory"
    run.manifest["durable_inventory_request"] = {"kind": "owned", "path": "inventory"}
    run.save()
    inventory_durable(directory, options.source_root, options.compilation_database,
                      options.profiles, options.toolchain_lock, **values)
    with open_inventory(directory) as stored:
        code = inventory_exit(stored.report, options.selected_profiles)
        retain_inventory(run, directory, owned=True)
        if options.command == "inventory" or code:
            return code
        # The installed check performs ordinary fresh full-source lint itself.
        # A separate lint_durable call here would repeat that expensive recovery.
        from .coverage import check
        baseline, evidence = trusted_baseline(Path(options.source_root).resolve(), options.base_revision, options.baseline_path)
        run.add("baseline.json", evidence)
        with stored._dispatch_report() as report:
            covered = check(report, baseline, library=options.library)
        run.add("coverage.json", covered)
        return lint_exit(covered)


def run_durable_contracts(options, run):
    from .contracts import lint, scaffold
    from .durable_runs import absolute_directory, retain_inventory
    from .inventory.durable import open_inventories, open_inventory
    if getattr(options, "configuration_directory", None):
        directories = _parse_profile_paths(options.configuration_directory, label="configuration directories")
        ordered = sorted(directories.items())
        run.manifest["durable_inventory_request"] = {
            "kind": "external-multi",
            "profiles": {identifier: str(absolute_directory(directory)) for identifier, directory in ordered},
        }
        run.save()
        with open_inventories(dict(ordered)) as stored:
            code = contract_inventory_exit(stored.report, run)
            for index, (_, directory) in enumerate(ordered):
                retain_inventory(run, directory, owned=False,
                                 artifact_name=f"durable-inventory-profile-{index}.json")
            if code is not None:
                return code
            with stored._dispatch_report() as report:
                if options.command == "scaffold":
                    created = scaffold(report, library=options.library)
                    result = {"schema_version": 1, "kind": "contract-scaffold", "source_root": run.manifest["source_root"],
                              "created": created, "proof_status": "unproved"}
                    code = 0
                else:
                    result = lint(report, library=options.library)
                    code = lint_exit(result)
            run.add(options.command + ".json", result)
            return code
    run.manifest["durable_inventory_request"] = {"kind": "external", "path": str(absolute_directory(options.inventory_directory))}
    run.save()
    # Hold the original reader's seal through dispatch and final output. Its
    # exit check rejects a store replaced between metadata and consumer calls.
    with open_inventory(options.inventory_directory) as stored:
        code = contract_inventory_exit(stored.report, run)
        retain_inventory(run, options.inventory_directory, owned=False)
        if code is not None:
            return code
        with stored._dispatch_report() as report:
            if options.command == "scaffold":
                created = scaffold(report, library=options.library)
                result = {"schema_version": 1, "kind": "contract-scaffold", "source_root": run.manifest["source_root"],
                          "created": created, "proof_status": "unproved"}
                code = 0
            else:
                result = lint(report, library=options.library)
                code = lint_exit(result)
        run.add(options.command + ".json", result)
        return code


def run_contracts(options, original, run):
    from .contracts import lint, scaffold
    code = contract_inventory_exit(original, run)
    if code is not None:
        return code
    if options.command == "scaffold":
        result = {"schema_version": 1, "kind": "contract-scaffold", "source_root": original["source_root"],
                  "created": scaffold(original, library=options.library), "proof_status": "unproved"}
        run.add("scaffold.json", result)
        return 0
    result = lint(original, library=options.library)
    run.add("lint.json", result)
    return lint_exit(result)


def contract_inventory_exit(original, run):
    profiles = original["profiles"]
    if not isinstance(profiles, list) or not profiles or any(not isinstance(p, dict) for p in profiles):
        raise RunError("inventory requires declared profile objects")
    if any(p["status"] not in {"inventoried", "unexamined", "unsupported", "tool-error"} for p in profiles):
        raise RunError("unknown source inventory profile status")
    if any(p["status"] == "tool-error" for p in profiles):
        run.manifest["diagnostic"] = "contract operation requires an inventory without tool errors"
        return 2
    if any(p["status"] == "unsupported" for p in profiles) or not any(p["status"] == "inventoried" for p in profiles):
        run.manifest["diagnostic"] = "contract operation requires supported inventoried source"
        return 1
    return None


def _validate_incremental_options(options, run, *, target_dir=None, cpp_mode=False):
    if options.previous_index is not None and options.evidence_store is None:
        raise RunError("--previous-index requires --evidence-store")
    if type(options.max_workers) is not int or not (1 <= options.max_workers <= 16):
        raise RunError("--max-workers must be an integer between 1 and 16")
    if options.evidence_store is None:
        return
    if cpp_mode:
        if options.strategy not in {"scalar", "shared", "lifetime", "async", "state-preservation"}:
            raise RunError("unsupported incremental verification strategy: " + str(options.strategy))
        if options.suite is not None:
            raise RunError("proof suites cannot be combined with --evidence-store")
        if options.selected_definition:
            raise RunError("--selected-definition cannot be combined with --evidence-store")
    if options.checked_target:
        raise RunError("--checked-target cannot be combined with --evidence-store")
    raw_store = Path(options.evidence_store)
    if raw_store.is_symlink():
        raise RunError("--evidence-store must not be a symlink")
    store_resolved = raw_store.resolve()
    run_dir = run.directory.resolve()
    if store_resolved == run_dir or store_resolved.is_relative_to(run_dir) or run_dir.is_relative_to(store_resolved):
        raise RunError("--evidence-store must be separate from output-directory")
    if target_dir is not None:
        td = Path(target_dir).resolve()
        if store_resolved == td or store_resolved.is_relative_to(td) or td.is_relative_to(store_resolved):
            raise RunError("--evidence-store must be separate from build target-dir")


def run_verify(options, run):
    from .contracts import lint
    from .inventory import inventory
    from .verification import BackendConfig, BuildResources, ProofTools, assess_source_contracts, verify
    if options.timeout < 1:
        raise RunError("checker timeout must be positive")
    backend = BackendConfig(options.backend, options.whole_program, options.allow_backend_fallback)
    resources = BuildResources(options.build_jobs, options.build_memory_mb)
    selection = verification_selection(options)
    suite = verification_suite(options)
    strategy = verification_strategy(options)
    _validate_incremental_options(options, run, cpp_mode=True)
    evidence = getattr(strategy, "source_evidence", None)
    if options.strategy == "shared" and (suite is not None or selection["selected_definitions"] is not None):
        raise RunError("shared scalar strategy does not accept suites or selected definitions")
    incremental_request = (
        {
            "evidence_store": str(options.evidence_store.resolve()),
            "previous_index": str(options.previous_index.resolve()) if options.previous_index else None,
            "max_workers": options.max_workers,
            "cache_policy": "immutable checked-evidence reuse bound to versioned proof_input_key; fresh extraction",
        }
        if options.evidence_store is not None
        else {"cache_policy": "fresh extraction and checker outputs; no successful-result reuse"}
    )
    run.manifest["verification_request"] = {"strategy": options.strategy,
        **({"language": "cpp"} if options.strategy == "shared" else {}),
        "proof_scope": "source-contracts" if options.source_components else "full",
        "backend": {"preset": backend.preset, "whole_program": backend.whole_program, "fallback": backend.fallback},
        "build_resources": {"jobs": resources.jobs, "memory_mb": resources.memory_mb},
        **selection, "builtin_targets": list(options.builtin_target),
        "suite": suite.name if suite else None,
        **incremental_request}
    run.save()
    # Retain ordinary source/annotation rejection before entering a backend
    # whose exceptions also cover genuine proof-tool failures. The backend
    # independently re-extracts and revalidates its inputs before checking.
    current = inventory(options.source_root, options.compilation_database, options.profiles,
                        options.toolchain_lock, **inventory_options(options))
    run.add("inventory.json", current)
    code = inventory_exit(current, options.selected_profiles)
    if code:
        return code
    checked = lint(current, library=options.library)
    run.add("lint.json", checked)
    code = lint_exit(checked)
    if code:
        return code
    tools = ProofTools(options.rattle_root.resolve(), options.antt.resolve(), options.antt_core.resolve(),
                       options.bazel.resolve(), options.timeout, backend, resources)
    # Verification always extracts current original source and requires a new
    # evidence directory. An arbitrary pre-generated program cannot enter here.
    inputs = (options.source_root, options.compilation_database, options.profiles, options.toolchain_lock)
    counterexamples = read_json(options.counterexamples) if options.counterexamples else None
    if options.evidence_store is not None:
        proof_directory = run.directory / "proofs"
        proof_scope = "source-contracts" if options.source_components else "full"
        progress_premises = options.progress_premise or None
        if options.strategy in {"scalar", "shared"}:
            from .incremental import verify_incremental
            from .shared.cpp_adapter import extract_cpp_shared_input

            def extract_fn():
                return extract_cpp_shared_input(*inputs, **inventory_options(options))

            result, index_data = verify_incremental(
                extract_fn,
                options.toolchain_lock,
                proof_directory,
                tools,
                evidence_store=options.evidence_store,
                previous_index=options.previous_index,
                max_workers=options.max_workers,
                proof_scope=proof_scope,
                counterexamples=counterexamples,
                strategy=options.strategy,
                progress_premises=progress_premises,
            )
            run.add("shared-input.json", read_json(proof_directory / "shared-input.json"))
        else:
            from .incremental import verify_strategy_incremental

            result, index_data = verify_strategy_incremental(
                *inputs,
                proof_directory,
                tools,
                strategy_name=options.strategy,
                strategy=strategy,
                evidence_store=options.evidence_store,
                previous_index=options.previous_index,
                max_workers=options.max_workers,
                proof_scope=proof_scope,
                counterexamples=counterexamples,
                source_evidence=evidence,
                native_lifecycle_owners=selection["native_lifecycle_owners"],
                progress_premises=progress_premises,
                **inventory_options(options),
            )
            run.add("ir.json", read_json(proof_directory / "input-ir.json"))
            run.add("verified-contracts.json", read_json(proof_directory / "input-contracts.json"))
        run.add("index.json", index_data)
        run.add("replay-bundle.json", read_json(proof_directory / "replay-bundle.json"))
        run.add("verification.json", result)
        if result["status"] == "tool-error" or any(
            p["status"] == "tool-error" or any(f["outcome"] == "tool-error" for f in p["functions"])
            for p in result["profiles"]
        ):
            return 2
        selected = [p for p in result["profiles"] if p["id"] in options.selected_profiles]
        return 0 if result["status"] == "proved" and selected and all(p["status"] == "checked" for p in selected) else 1

    check_options = {**inventory_options(options), **selection, "strategy": strategy, "source_evidence": evidence,
                     "counterexamples": counterexamples}
    if options.strategy == "shared":
        from .shared.cpp_adapter import extract_cpp_shared_input
        from .shared.verify import assess_shared_source, verify_shared_source
        check = assess_shared_source if options.source_components else verify_shared_source
        proof_directory = run.directory / "proofs"
        inv_opts = inventory_options(options)
        result = check(
            lambda: extract_cpp_shared_input(*inputs, **inv_opts),
            options.toolchain_lock,
            proof_directory,
            tools,
            counterexamples=counterexamples,
            checked_targets=selection["checked_targets"],
        )
        run.add("shared-input.json", read_json(proof_directory / "shared-input.json"))
        run.add("verification.json", result)
        if result["status"] == "tool-error" or any(
            p["status"] == "tool-error" or any(f["outcome"] == "tool-error" for f in p["functions"])
            for p in result["profiles"]
        ):
            return 2
        selected = [p for p in result["profiles"] if p["id"] in options.selected_profiles]
        return 0 if result["status"] == "proved" and selected and all(p["status"] == "checked" for p in selected) else 1
    if suite:
        from .suites import run_suite
        suite_result = run_suite(suite, *inputs, run.directory / "suite", tools, **check_options)
        proof_directory = run.directory / "suite/verification"
        result = read_json(proof_directory / "report.json")
        run.add("suite-plan.json", {"schema_version": 1, "kind": "source-suite-plan",
                                   "suite": read_json(run.directory / "suite/suite.json")})
        run.add("suite-report.json", suite_result)
    else:
        check = assess_source_contracts if options.source_components else verify
        proof_directory = run.directory / "proofs"
        result = check(*inputs, proof_directory, tools, **check_options)
    run.add("ir.json", read_json(proof_directory / "input-ir.json"))
    run.add("verified-contracts.json", read_json(proof_directory / "input-contracts.json"))
    run.add("verification.json", result)
    if result.get("status") == "tool-error" or any(
        p["status"] == "tool-error" or any(f["outcome"] == "tool-error" for f in p["functions"])
        for p in result["profiles"]
    ):
        return 2
    if suite:
        return 0 if suite_result["status"] == "passed" else 1
    selected = [p for p in result["profiles"] if p["id"] in options.selected_profiles]
    return 0 if result["status"] == "proved" and selected and all(p["status"] == "checked" for p in selected) else 1


def verification_selection(options):
    """Select proof work without changing the source/annotation input scope."""
    selections = {}
    for attribute, key in (("selected_definition", "selected_definitions"),
                           ("native_lifecycle_owner", "native_lifecycle_owners"),
                           ("builtin_target", "builtin_targets")):
        values = getattr(options, attribute)
        if (len(set(values)) != len(values)
                or any(not re.fullmatch(r"clang:[0-9a-f]{64}", value) for value in values)):
            raise RunError(attribute.replace("_", " ") + " requires distinct canonical IDs")
        if key != "builtin_targets":
            selections[key] = tuple(values) if values else None
    pairs = []
    for item in options.checked_target:
        profile, separator, target = item.partition("=")
        if (not separator or profile not in options.selected_profiles
                or not re.fullmatch(r"clang:[0-9a-f]{64}", target)):
            raise RunError("checked targets require selected PROFILE=canonical ID pairs")
        pairs.append((profile, target))
    if len(pairs) != len(set(pairs)):
        raise RunError("checked targets must be distinct")
    selections["checked_targets"] = tuple(pairs) if pairs else None
    if options.strategy != "lifetime" and (options.native_lifecycle_owner or options.builtin_target
                                            or options.loop_bounds):
        raise RunError("native lifecycle owners, builtin targets and loop bounds require the lifetime strategy")
    return selections


def verification_suite(options):
    """Translate data into the installed immutable suite constructors only."""
    if options.suite is None:
        return None
    if options.source_components:
        raise RunError("proof suites require full verification; source components cannot satisfy a suite")
    from .suites import Case, Suite
    rust = getattr(options, "command", None) == "verify-rust"
    value = read_json(options.suite)
    required = {"name", "required_areas", "cases"}
    optional = {"progress_premises", "require_negative_per_area"}
    if not required <= value.keys() or value.keys() - (required | optional):
        raise RunError(
            "suite plan requires name, required_areas, cases and optional progress_premises/require_negative_per_area"
        )
    def strings(values):
        if type(values) is not list or any(type(v) is not str or not v for v in values):
            raise RunError("suite collections must be arrays of nonempty strings")
        return tuple(values)
    if type(value["cases"]) is not list:
        raise RunError("suite cases must be an array")
    require_neg_per_area = value.get("require_negative_per_area", False)
    if type(require_neg_per_area) is not bool:
        raise RunError("require_negative_per_area must be a boolean")
    cases = []
    for row in value["cases"]:
        fields = {"name", "target_id", "profile_id", "areas"}
        if (type(row) is not dict or not fields <= row.keys()
                or row.keys() - (fields | {"expected_outcome", "external_assumptions"})):
            raise RunError("suite case has missing or unknown fields")
        prefix = "rustc:" if rust else "clang:"
        if (type(row["target_id"]) is not str or not re.fullmatch(prefix + r"[0-9a-f]{64}", row["target_id"])
                or (not rust and row["profile_id"] not in options.selected_profiles)):
            raise RunError("suite cases require canonical targets in explicitly selected profiles")
        cases.append(Case(row["name"], row["target_id"], row["profile_id"], strings(row["areas"]),
                          row.get("expected_outcome", "proved"), strings(row.get("external_assumptions", []))))
    suite = Suite(value["name"], strings(value["required_areas"]), tuple(cases),
                  strings(value.get("progress_premises", [])),
                  require_negative_per_area=require_neg_per_area)
    suite.validate(language="rust" if rust else "cpp")
    return suite


def verification_strategy(options):
    """Only installed, named integrations; input cannot import executable plugins."""
    outcomes = read_json(options.expected_outcomes) if options.expected_outcomes else None
    if options.strategy in {"scalar", "shared"}:
        if outcomes is not None or options.async_factor_target:
            raise RunError(f"{options.strategy} strategy accepts neither expected outcomes nor async factor targets")
        return None
    if options.strategy != "async" and options.async_factor_target:
        raise RunError("async factor targets require the async strategy")
    if options.strategy == "lifetime":
        from .lifetime.evidence import LifetimeEvidence
        from .lifetime.verification import LifetimeStrategy
        evidence = (LifetimeEvidence(native_lifecycle_owners=tuple(options.native_lifecycle_owner),
                                     builtin_targets=tuple(options.builtin_target))
                    if options.native_lifecycle_owner or options.builtin_target else None)
        return LifetimeStrategy(expected_outcomes=outcomes, source_evidence=evidence,
                                builtin_targets=tuple(options.builtin_target),
                                loop_bounds=read_json(options.loop_bounds) if options.loop_bounds else None)
    if options.strategy == "async":
        from .asynchronous.proofs import AsyncProofStrategy
        return AsyncProofStrategy(expected_outcomes=outcomes, factor_targets=options.async_factor_target)
    from .preservation.strategy import StateCorrespondenceStrategy
    return StateCorrespondenceStrategy(options.source_root, options.compilation_database,
        options.profiles, options.toolchain_lock, expected_outcomes=outcomes, **inventory_options(options))


def run_verify_rust(options, run):
    from .rust_frontend import extract_rust_shared_input
    from .shared.verify import assess_shared_source, verify_shared_source
    from .verification import BackendConfig, BuildResources, ProofTools

    if options.timeout < 1:
        raise RunError("checker timeout must be positive")
    _validate_incremental_options(options, run, target_dir=options.target_dir, cpp_mode=False)
    backend = BackendConfig(options.backend, options.whole_program, options.allow_backend_fallback)
    resources = BuildResources(options.build_jobs, options.build_memory_mb)
    incremental_request = (
        {
            "evidence_store": str(options.evidence_store.resolve()),
            "previous_index": str(options.previous_index.resolve()) if options.previous_index else None,
            "max_workers": options.max_workers,
            "cache_policy": "immutable checked-evidence reuse bound to versioned proof_input_key; fresh Rust MIR extraction",
        }
        if options.evidence_store is not None
        else {"cache_policy": "fresh Rust MIR extraction and checker outputs; no successful-result reuse"}
    )
    run.manifest["verification_request"] = {
        "language": "rust",
        "package": options.package,
        "profile": options.profile,
        "features": list(options.features),
        "proof_scope": "source-contracts" if options.source_components else "full",
        "backend": {"preset": backend.preset, "whole_program": backend.whole_program, "fallback": backend.fallback},
        "build_resources": {"jobs": resources.jobs, "memory_mb": resources.memory_mb},
        **incremental_request,
    }
    run.save()

    suite = verification_suite(options)
    if suite and (options.checked_target or options.evidence_store):
        raise RunError("a Rust suite selects its own targets and requires fresh full proofs")

    def extract_fn():
        return extract_rust_shared_input(
            options.manifest_path,
            package=options.package,
            profile=options.profile,
            features=tuple(options.features),
            no_default_features=options.no_default_features,
            declared_profiles=tuple(options.declared_profiles) or None,
            toolchain=options.toolchain,
            driver_binary=options.driver_binary,
            target_dir=options.target_dir,
            force_rebuild=True,
        )

    checked_targets = None
    if options.checked_target:
        preview = extract_fn()
        by_profile_name = {
            (p["id"], u["qualified_name"]): u["target_id"]
            for p in preview["profiles"]
            for u in p["units"]
        }
        extracted_profiles = {p["id"] for p in preview["profiles"] if p["status"] == "extracted"}
        pairs = []
        for item in options.checked_target:
            prof, sep, target = item.partition("=")
            if not sep or not prof or not target:
                raise RunError("checked targets require PROFILE=CANONICAL_ID_OR_QUALIFIED_NAME")
            if prof not in extracted_profiles:
                raise RunError(f"checked target profile {prof!r} is not extracted")
            if not re.fullmatch(r"rustc:[0-9a-f]{64}", target):
                resolved = by_profile_name.get((prof, target))
                if resolved is None:
                    raise RunError(f"unknown Rust checked target {target!r} in profile {prof!r}")
                target = resolved
            pairs.append((prof, target))
        if len(pairs) != len(set(pairs)):
            raise RunError("checked targets must be distinct")
        checked_targets = tuple(pairs)

    tools = ProofTools(
        options.rattle_root.resolve(),
        options.antt.resolve(),
        options.antt_core.resolve(),
        options.bazel.resolve(),
        options.timeout,
        backend,
        resources,
    )
    counterexamples = read_json(options.counterexamples) if options.counterexamples else None
    proof_directory = run.directory / "proofs"
    if suite:
        from .suites.rust import run_rust_suite
        result = run_rust_suite(
            suite, options.manifest_path, options.toolchain_lock, proof_directory, tools,
            counterexamples=counterexamples, package=options.package, profile=options.profile,
            features=options.features, no_default_features=options.no_default_features,
            declared_profiles=options.declared_profiles, toolchain=options.toolchain,
            driver_binary=options.driver_binary, target_dir=options.target_dir,
        )
        run.add("suite.json", result)
        run.add("shared-input.json", read_json(proof_directory / "verification/shared-input.json"))
        run.add("verification.json", read_json(proof_directory / "verification/report.json"))
        if any(c["outcome"] == "tool-error" for c in result["cases"]):
            return 2
        return 0 if result["passed"] else 1
    if options.evidence_store is not None:
        from .incremental import verify_incremental
        result, index_data = verify_incremental(
            extract_fn,
            options.toolchain_lock,
            proof_directory,
            tools,
            evidence_store=options.evidence_store,
            previous_index=options.previous_index,
            max_workers=options.max_workers,
            proof_scope="source-contracts" if options.source_components else "full",
            counterexamples=counterexamples,
            strategy="shared",
            progress_premises=options.progress_premise or None,
        )
        run.add("index.json", index_data)
        run.add("replay-bundle.json", read_json(proof_directory / "replay-bundle.json"))
    else:
        check = assess_shared_source if options.source_components else verify_shared_source
        result = check(
            extract_fn,
            options.toolchain_lock,
            proof_directory,
            tools,
            counterexamples=counterexamples,
            checked_targets=checked_targets,
        )
    run.add("shared-input.json", read_json(proof_directory / "shared-input.json"))
    run.add("verification.json", result)
    if result["status"] == "tool-error" or any(
        p["status"] == "tool-error" or any(f["outcome"] == "tool-error" for f in p["functions"])
        for p in result["profiles"]
    ):
        return 2
    return 0 if result["status"] == "proved" else 1


def run_replay(options):
    from .incremental.replay import (
        compare_clean_and_incremental,
        load_replay_bundle,
        render_replay_text,
        verify_replay_bundle,
    )

    bundle = load_replay_bundle(options.bundle)
    fresh_inputs = None
    if options.fresh_input is not None:
        raw_fresh = read_json(options.fresh_input)
        if options.fresh_contracts is not None:
            fresh_inputs = {"ir": raw_fresh, "contracts": read_json(options.fresh_contracts)}
        else:
            fresh_inputs = raw_fresh
    elif options.fresh_contracts is not None:
        raise RunError("--fresh-contracts requires --fresh-input")

    result = verify_replay_bundle(
        bundle,
        fresh_inputs=fresh_inputs,
        evidence_store=options.evidence_store,
        expected_strategy=options.expected_strategy,
        expected_proof_scope=options.expected_proof_scope,
        expected_progress_premises=options.progress_premise or None,
    )
    if options.compare_bundle is not None:
        clean_bundle = load_replay_bundle(options.compare_bundle)
        eq = compare_clean_and_incremental(clean_bundle, bundle)
        result["equivalence"] = eq

    output = json.dumps(result, indent=2, sort_keys=True) if options.format == "json" else render_replay_text(result)
    print(output, end="\n" if options.format == "json" else "")

    if (
        result["integrity"]["status"] == "failed"
        or result["source_correspondence"]["status"] == "failed"
        or result["model_proof_validity"]["status"] == "failed"
    ):
        return 2
    if options.compare_bundle is not None and not result["equivalence"]["equivalent"]:
        return 1
    return 0 if result["status"] == "passed" else 1


def run_coverage_gate(options):
    from .coverage_gate import (
        evaluate_coverage_gate,
        render_gate_markdown,
        render_gate_text,
        write_atomic_text,
    )

    report = evaluate_coverage_gate(
        coverage_manifest=options.coverage_manifest,
        replay_bundles=options.replay_bundles,
        clean_replay_bundles=options.clean_replay_bundles,
        verification_reports=options.verification_reports,
        profile_matrix=options.profile_matrix,
        boundary_registry=options.boundary_registry,
        boundary_report=options.boundary_report,
        evidence_store=options.evidence_store,
        fresh_inputs=options.fresh_input,
        expected_strategy=options.expected_strategy,
        expected_progress_premises=options.progress_premise or None,
        require_clean_equivalence=options.require_clean_equivalence,
        require_boundary_registry=options.require_boundary_registry,
        require_unconditional_proved=options.require_unconditional_proved,
        allow_dirty=options.allow_dirty,
        repo_root=options.repo_root,
        validate_boundary_paths=options.validate_boundary_paths,
    )

    json_text = json.dumps(report, indent=2, sort_keys=True) + "\n"
    md_text = render_gate_markdown(report)
    if options.write_json is not None:
        write_atomic_text(options.write_json, json_text)
    if options.write_markdown is not None:
        write_atomic_text(options.write_markdown, md_text)

    if options.format == "json":
        print(json_text, end="")
    elif options.format == "markdown":
        print(md_text, end="")
    else:
        print(render_gate_text(report), end="")

    return int(report["exit_code"])


def main(argv=None):
    options = parser().parse_args(argv)
    run = None
    try:
        if options.command == "report":
            from .reports import render_text, summarize
            result = summarize(options.run, require_completed=options.require_completed,
                               require_success=options.require_success)
            print(json.dumps(result, indent=2, sort_keys=True) if options.format == "json" else render_text(result), end="\n" if options.format == "json" else "")
            return result["run"].get("exit_code", 2)
        if options.command == "replay":
            return run_replay(options)
        if options.command in {"coverage-gate", "gate"}:
            return run_coverage_gate(options)
        original = None
        if options.command in {"lint", "scaffold"}:
            if options.inventory_directory:
                from .durable_runs import inventory_metadata
                original = inventory_metadata(options.inventory_directory)["report"]
                root = original["source_root"]
            elif options.configuration_directory:
                from .durable_runs import inventory_metadata
                directories = _parse_profile_paths(options.configuration_directory, label="configuration directories")
                roots = {inventory_metadata(directory)["report"]["source_root"] for directory in directories.values()}
                if len(roots) != 1:
                    raise RunError("durable configuration inventories belong to different source roots")
                root = next(iter(roots))
            else:
                original = read_json(options.inventory)
                if original.get("schema_version") != 1 or original.get("kind") != "source-inventory":
                    raise RunError("requires a schema-1 source-inventory")
                root = original["source_root"]
        elif options.command in {"inventory-rust", "coverage-rust", "verify-rust"}:
            root = options.manifest_path.resolve().parent
        else:
            root = options.source_root
        run = Run(options.output_directory, root, options.command)
        if options.command in {"inventory", "check", "coverage-check"}:
            code = run_source(options, run)
        elif options.command == "verify":
            code = run_verify(options, run)
        elif options.command == "coverage-rust":
            from .rust_frontend.coverage import inventory_workspace, validate_coverage
            coverage = inventory_workspace(
                options.manifest_path, packages=options.packages, features=options.features,
                no_default_features=options.no_default_features,
            )
            replay = read_json(options.compare_to) if options.compare_to else None
            validate_coverage(coverage, replay=replay)
            run.add("coverage.json", coverage)
            code = 0
        elif options.command == "inventory-rust":
            from .rust_frontend.inventory import inventory_rust
            run.add("inventory.json", inventory_rust(
                options.manifest_path, package=options.package, profile=options.profile,
                features=options.features, no_default_features=options.no_default_features,
                declared_profiles=options.declared_profiles, toolchain=options.toolchain,
                driver_binary=options.driver_binary, target_dir=options.target_dir,
            ))
            code = 0
        elif options.command == "verify-rust":
            code = run_verify_rust(options, run)
        elif options.inventory_directory or getattr(options, "configuration_directory", None):
            code = run_durable_contracts(options, run)
        else:
            run.add("inventory.json", original)
            code = run_contracts(options, original, run)
        run.finish(code)
        print(str(run.directory / "run.json"))
        return code
    except KeyboardInterrupt:
        if run:
            try:
                run.fail("invocation interrupted; no completed result", interrupted=True)
            except OSError as error:
                print("could not record interruption: " + str(error), file=sys.stderr)
        print("cpp-contracts: interrupted", file=sys.stderr)
        return 130
    except Exception as error:
        message = type(error).__name__ + ": " + str(error)
        if run:
            try:
                run.fail(message)
            except OSError as recording_error:
                print("could not record tool error: " + str(recording_error), file=sys.stderr)
        print("cpp-contracts tool-error: " + message, file=sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
