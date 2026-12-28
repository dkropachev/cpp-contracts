"""Fresh source-linked AST-model checks. Full #15 preservation remains unproved."""

from dataclasses import dataclass
import json
from pathlib import Path
import subprocess

from cpp_contracts.inventory.extract import digest
from cpp_contracts.verification.check import (file_hash, invoke, provenance, source_inputs, VerificationError,
                                            implementation_identity as verification_identity)

from .ast import capture
from .generate import generate, Unsupported


SEMANTICS = "cpp-contracts.ast-scalar.v1"
AST_FINGERPRINT_FORMAT = "cpp-contracts.ast-buffer-digests.v1"
SUMMARY_KIND = "preservation-evidence-summary"


def construct_coverage(semantics, *, builtin_targets=()):
    """Explicit supported/unsupported construct matrix across all #15 domains."""
    from .state import SEMANTICS as STATE_SEMANTICS
    from .loop_generate import SEMANTICS as LOOP_SEMANTICS
    from .operand import SEMANTICS as OPERAND_SEMANTICS
    if semantics in {SEMANTICS, OPERAND_SEMANTICS}:
        return {
            "control_flow": {
                "supported": ["if-else", "conditional-operator", "short-circuit-logical", "terminal-return"],
                "unsupported": ["fallthrough", "switch", "goto", "general-if-without-else", "calls"],
            },
            "arithmetic": {
                "supported": ["unsigned-32-64-wrapping-add-sub-mul", "unsigned-conversions", "boolean-conversions", "scalar-comparisons"],
                "unsupported": ["signed-arithmetic", "division-modulo", "bitwise-shift", "floating-point", "implicit-usual-arithmetic-promotion"],
            },
            "heap_lifetime": {
                "supported": [],
                "unsupported": ["local-objects", "heap-new-delete", "pointers", "records-raii", "implicit-destructors"],
            },
            "loops": {
                "supported": [],
                "unsupported": ["while-loops", "for-loops", "do-while-loops", "nested-loops", "break-continue"],
            },
            "exceptions": {
                "supported": [],
                "unsupported": ["throw", "try-catch", "noexcept", "stack-unwinding"],
            },
        }
    if semantics in {STATE_SEMANTICS, LOOP_SEMANTICS}:
        heap_supported = [
            "automatic-scalar-locals", "scalar-new-delete", "explicit-allocation-failure",
            "pointer-dereference-and-equality", "explicit-records-raii", "nested-record-subobjects",
            "explicit-constructors-destructors", "reverse-scope-cleanup", "reference-return-helpers",
        ]
        if semantics == STATE_SEMANTICS and builtin_targets:
            heap_supported.append("pinned-builtin-move-998")
        loops_coverage = (
            {
                "supported": ["single-lexical-root-while", "typed-loop-invariant", "bounded-unrolling-no-cutoff", "unbounded-inductive-trace"],
                "unsupported": ["callee-loops", "nested-loops", "conditional-entry-loops", "loop-local-declarations-allocations", "abrupt-loop-control"],
            }
            if semantics == LOOP_SEMANTICS
            else {
                "supported": [],
                "unsupported": ["while-loops", "for-loops", "do-while-loops", "nested-loops", "break-continue"],
            }
        )
        return {
            "control_flow": {
                "supported": ["if-else", "conditional-operator", "short-circuit-logical", "terminal-return", "general-if", "finite-internal-calls"],
                "unsupported": ["fallthrough", "switch", "goto", "recursion", "virtual-dispatch", "unsequenced-effectful-binary-operands"],
            },
            "arithmetic": {
                "supported": ["unsigned-32-64-wrapping-add-sub-mul", "unsigned-conversions", "boolean-conversions", "scalar-comparisons"],
                "unsupported": ["signed-arithmetic", "division-modulo", "bitwise-shift", "floating-point", "implicit-usual-arithmetic-promotion"],
            },
            "heap_lifetime": {
                "supported": heap_supported,
                "unsupported": ["non-automatic-storage", "array-new-delete", "placement-new", "defaulted-deleted-members", "inheritance-bases", "temporaries", "volatile-objects"],
            },
            "loops": loops_coverage,
            "exceptions": {
                "supported": ["scalar-throw", "explicit-exception-storage-failure", "typed-catch-by-value", "catch-all",
                              "noexcept-termination", "raii-unwind-cleanup", "constructor-failure-partial-unwind", "double-exception-termination"],
                "unsupported": ["rethrow-current-exception", "catch-by-reference", "record-exception-objects", "exception-inheritance-matching"],
            },
        }
    raise VerificationError("unknown preservation semantics")


def _extract_relation_observation(relation):
    project = relation.get("project")
    if not isinstance(project, str) or not project:
        return None
    inputs_file = Path(project) / "inputs.json"
    if inputs_file.is_symlink() or not inputs_file.is_file():
        return None
    try:
        data = json.loads(inputs_file.read_text())
    except (OSError, ValueError):
        return None
    obs = data.get("ast_observation")
    return obs if isinstance(obs, dict) else None


def preservation_summary(report, *, ir=None, ast=None):
    """Build a structured, fingerprinted preservation evidence packet for downstream stages.

    Retains source locations, compiler/profile inputs and flags, construct coverage,
    explicit assumptions, and unsupported constructs. Never promotes an assessment
    to proved.
    """
    from .state import SEMANTICS as STATE_SEMANTICS
    from .loop_generate import SEMANTICS as LOOP_SEMANTICS
    if not isinstance(report, dict):
        raise VerificationError("preservation report must be a mapping")
    if report.get("kind") != "preservation-development-assessment" or report.get("outcome") not in {"unproved", "tool-error"}:
        raise VerificationError("invalid preservation assessment kind or outcome")
    if report.get("ast_fingerprint_format") != AST_FINGERPRINT_FORMAT:
        raise VerificationError("unknown preservation AST fingerprint format")
    semantics = report.get("semantics")
    if semantics not in {SEMANTICS, STATE_SEMANTICS, LOOP_SEMANTICS}:
        raise VerificationError("unknown preservation semantics")
    if not isinstance(report.get("inputs_fingerprint"), str) or not report["inputs_fingerprint"]:
        raise VerificationError("preservation report lacks inputs_fingerprint")
    impl = report.get("implementation")
    if not isinstance(impl, dict) or not isinstance(impl.get("fingerprint"), str) or not impl["fingerprint"]:
        raise VerificationError("preservation report lacks implementation identity")
    if not isinstance(report.get("tools"), dict) or not isinstance(report.get("profiles"), list):
        raise VerificationError("preservation report lacks tools or profiles")
    configuration = report.get("configuration")
    builtin_targets = ()
    if semantics == STATE_SEMANTICS and isinstance(configuration, dict) and configuration.get("builtin_targets"):
        builtin_targets = tuple(configuration["builtin_targets"])
    coverage = construct_coverage(semantics, builtin_targets=builtin_targets)
    ir_profiles = {p["id"]: p for p in ir.get("profiles", ())} if isinstance(ir, dict) else {}
    ast_profiles = {p["id"]: p for p in ast.get("profiles", ())} if isinstance(ast, dict) else {}
    toolchain = ir.get("toolchain") if isinstance(ir, dict) else None
    profile_definitions = ir.get("profile_definitions") if isinstance(ir, dict) else None
    base_assumptions = list(report.get("external_assumptions") or ())
    all_assumptions = set(base_assumptions)
    function_assumptions = {}
    compiler_profiles = []
    functions_summary = []
    unsupported_constructs = []

    for profile in report["profiles"]:
        pid = profile.get("id")
        pstatus = profile.get("status")
        ir_profile = ir_profiles.get(pid)
        ast_profile = ast_profiles.get(pid)
        ir_functions = {f["id"]: f for f in ir_profile.get("functions", ())} if ir_profile else {}
        ast_obs_by_target = {}
        if ast_profile:
            for obs in ast_profile.get("observations", ()):
                ast_obs_by_target.setdefault(obs["target_id"], []).append(obs)
        profile_flags = {}
        profile_input_fp = ir_profile.get("input_fingerprint") if ir_profile else profile.get("input_fingerprint")
        if pstatus != "extracted":
            unsupported_constructs.append({
                "scope": "profile",
                "profile_id": pid,
                "target_id": None,
                "qualified_name": None,
                "outcome": pstatus,
                "reason": f"profile status is {pstatus}",
                "source_location": None,
                "unsupported_dependencies": [],
            })
        for item in profile.get("functions", ()):
            fid = item["target_id"]
            binding = item.get("binding") or {}
            ver = binding.get("verification") or {}
            if toolchain is None and "toolchain" in ver:
                toolchain = ver["toolchain"]
            if profile_definitions is None and "profile_definitions" in ver:
                profile_definitions = ver["profile_definitions"]
            if profile_input_fp is None and "profile_input_fingerprint" in ver:
                profile_input_fp = ver["profile_input_fingerprint"]
            ir_fn = ir_functions.get(fid)
            obs_list = ast_obs_by_target.get(fid, [])
            relations = item.get("relations") or []
            if obs_list:
                flags_by_ctx = {o["context"]: list(o.get("arguments", ())) for o in sorted(obs_list, key=lambda o: o["context"])}
            elif isinstance(item.get("compiler_flags"), dict):
                flags_by_ctx = {k: list(v) for k, v in sorted(item["compiler_flags"].items())}
            else:
                flags_by_ctx = {}
                for rel in relations:
                    obs_meta = _extract_relation_observation(rel)
                    if obs_meta is not None and "arguments" in obs_meta and rel.get("context") is not None:
                        flags_by_ctx[rel["context"]] = list(obs_meta["arguments"])
                flags_by_ctx = dict(sorted(flags_by_ctx.items()))
            profile_flags.update(flags_by_ctx)
            source_location = None
            if ir_fn and ir_fn.get("source") is not None:
                source_location = ir_fn["source"]
            elif item.get("source_location") is not None:
                source_location = item["source_location"]
            elif obs_list and isinstance(obs_list[0].get("tree"), dict) and obs_list[0]["tree"].get("source") is not None:
                source_location = obs_list[0]["tree"]["source"]
            fn_assumptions = sorted({
                *base_assumptions,
                *(ver.get("external_assumptions") or ()),
                *(item.get("assumptions") or ()),
                *((ir_fn.get("assumptions") or ()) if ir_fn else ()),
            })
            all_assumptions.update(fn_assumptions)
            if set(fn_assumptions) - set(base_assumptions):
                function_assumptions[f"{pid}::{fid}"] = fn_assumptions
            unsupported_deps = (list(ir_fn.get("unsupported") or ()) if ir_fn and ir_fn.get("unsupported")
                                else list(item.get("unsupported_dependencies") or ()))
            observing_contexts = sorted({
                *(r["context"] for r in relations if r.get("context") is not None),
                *flags_by_ctx.keys(),
                *((ir_fn.get("observing_contexts") or ()) if ir_fn else ()),
            })
            checked_contexts = sum(1 for r in relations if r.get("status") == "checked")
            outcome = item["outcome"]
            exec_status = ("tool-error" if outcome == "tool-error"
                           else "unsupported" if outcome in {"unsupported", "incomplete"}
                           else "unproved")
            reason = item.get("reason") if outcome in {"unsupported", "incomplete", "tool-error"} else None
            if outcome in {"unsupported", "incomplete"}:
                unsupported_constructs.append({
                    "scope": "function",
                    "profile_id": pid,
                    "target_id": fid,
                    "qualified_name": item.get("qualified_name"),
                    "outcome": outcome,
                    "reason": reason or f"function preservation outcome is {outcome}",
                    "source_location": source_location,
                    "unsupported_dependencies": unsupported_deps,
                })
            functions_summary.append({
                "profile_id": pid,
                "target_id": fid,
                "qualified_name": item.get("qualified_name"),
                "outcome": outcome,
                "executable_claim_status": exec_status,
                "source_location": source_location,
                "source_fingerprint": ver.get("source_fingerprint"),
                "dependency_fingerprint": ver.get("dependency_fingerprint"),
                "ir_fingerprint": ver.get("ir_fingerprint"),
                "contract_fingerprint": ver.get("contract_fingerprint"),
                "ast_observations_fingerprint": binding.get("ast_observations"),
                "observing_contexts": observing_contexts,
                "compiler_flags_by_context": flags_by_ctx,
                "checked_contexts": checked_contexts,
                "total_relations": len(relations),
                "unsupported_reason": reason if outcome in {"unsupported", "incomplete"} else None,
                "unsupported_dependencies": unsupported_deps,
                "assumptions": fn_assumptions,
            })
        compiler_profiles.append({
            "id": pid,
            "status": pstatus,
            "input_fingerprint": profile_input_fp,
            "compiler_flags": dict(sorted(profile_flags.items())),
        })

    counts = {
        "total_functions": len(functions_summary),
        "checked_relations": sum(f["checked_contexts"] for f in functions_summary),
        "total_relations": sum(f["total_relations"] for f in functions_summary),
        "unproved_functions": sum(1 for f in functions_summary if f["outcome"] == "unproved"),
        "unsupported_functions": sum(1 for f in functions_summary if f["outcome"] == "unsupported"),
        "incomplete_functions": sum(1 for f in functions_summary if f["outcome"] == "incomplete"),
        "tool_error_functions": sum(1 for f in functions_summary if f["outcome"] == "tool-error"),
    }
    ver_impl = report.get("verification_implementation")
    summary = {
        "schema_version": 1,
        "kind": SUMMARY_KIND,
        "semantics": semantics,
        "outcome": report["outcome"],
        "inputs_fingerprint": report["inputs_fingerprint"],
        "implementation_fingerprint": impl["fingerprint"],
        "verification_implementation_fingerprint": ver_impl.get("fingerprint") if isinstance(ver_impl, dict) else None,
        "tools": report["tools"],
        "configuration": configuration,
        "construct_coverage": coverage,
        "compiler_inputs": {
            "toolchain": toolchain,
            "profile_definitions": profile_definitions,
            "profiles": compiler_profiles,
        },
        "functions": functions_summary,
        "assumptions": {
            "external_assumptions": sorted(all_assumptions),
            "function_assumptions": dict(sorted(function_assumptions.items())),
        },
        "unsupported_constructs": unsupported_constructs,
        "trusted_bridges": list(report.get("trusted_bridges") or ()),
        "required_pending": list(report.get("required_pending") or ()),
        "counts": counts,
        "propagates_unsupported": bool(unsupported_constructs),
    }
    return {**summary, "fingerprint": digest(summary)}


def verify_preservation_summary(summary):
    """Validate structure, construct coverage, and exact content fingerprint of a summary."""
    from .state import SEMANTICS as STATE_SEMANTICS
    if not isinstance(summary, dict) or summary.get("kind") != SUMMARY_KIND or summary.get("schema_version") != 1:
        raise VerificationError("invalid preservation evidence summary kind or schema")
    if summary.get("outcome") not in {"unproved", "tool-error"}:
        raise VerificationError("invalid preservation evidence summary outcome")
    recorded = summary.get("fingerprint")
    if not isinstance(recorded, str) or not recorded:
        raise VerificationError("preservation evidence summary lacks fingerprint")
    expected = digest({k: v for k, v in summary.items() if k != "fingerprint"})
    if expected != recorded:
        raise VerificationError("preservation evidence summary fingerprint mismatch")
    configuration = summary.get("configuration")
    builtin_targets = ()
    if summary.get("semantics") == STATE_SEMANTICS and isinstance(configuration, dict) and configuration.get("builtin_targets"):
        builtin_targets = tuple(configuration["builtin_targets"])
    if summary.get("construct_coverage") != construct_coverage(summary.get("semantics"), builtin_targets=builtin_targets):
        raise VerificationError("preservation evidence summary construct coverage differs from declared semantics")
    if summary.get("propagates_unsupported") is not bool(summary.get("unsupported_constructs")):
        raise VerificationError("preservation evidence summary unsupported propagation flag is inconsistent")
    if summary.get("counts", {}).get("tool_error_functions", 0) > 0 and summary["outcome"] != "tool-error":
        raise VerificationError("preservation evidence summary hides a function tool-error")
    return True


def propagate_to_claim(summary, claim, *, target_id=None, profile_id=None):
    """Propagate preservation assumptions, unsupported constructs, and outcome into a dependent claim.

    Never promotes an outcome upward, never drops assumptions, and never silently
    accepts an unexamined target or unsupported callee dependency.
    """
    verify_preservation_summary(summary)
    if not isinstance(claim, dict):
        raise VerificationError("dependent executable claim must be a mapping")
    functions = summary["functions"]
    if profile_id is not None:
        known_profiles = {p["id"] for p in summary["compiler_inputs"]["profiles"]}
        if profile_id not in known_profiles:
            raise VerificationError("profile is absent from preservation evidence summary")
    if target_id is not None:
        selected = [f for f in functions if f["target_id"] == target_id and (profile_id is None or f["profile_id"] == profile_id)]
        if not selected:
            raise VerificationError("target is absent from preservation evidence summary")
    else:
        selected = [f for f in functions if profile_id is None or f["profile_id"] == profile_id]

    propagated_unsupported = []
    if target_id is None:
        for entry in summary["unsupported_constructs"]:
            if profile_id is None or entry.get("profile_id") == profile_id:
                propagated_unsupported.append(dict(entry))
    else:
        if profile_id is not None:
            for entry in summary["unsupported_constructs"]:
                if entry.get("scope") == "profile" and entry.get("profile_id") == profile_id:
                    propagated_unsupported.append(dict(entry))
        for fn in selected:
            if fn["outcome"] in {"unsupported", "incomplete"}:
                propagated_unsupported.append({
                    "scope": "function",
                    "profile_id": fn["profile_id"],
                    "target_id": fn["target_id"],
                    "qualified_name": fn["qualified_name"],
                    "outcome": fn["outcome"],
                    "reason": fn["unsupported_reason"] or f"function preservation outcome is {fn['outcome']}",
                    "source_location": fn["source_location"],
                    "unsupported_dependencies": list(fn["unsupported_dependencies"]),
                })

    dep_records = []
    for dep_id in claim.get("dependencies", ()):
        matches = [f for f in functions if f["target_id"] == dep_id and (profile_id is None or f["profile_id"] == profile_id)]
        if not matches:
            propagated_unsupported.append({
                "scope": "dependency",
                "profile_id": profile_id,
                "target_id": dep_id,
                "qualified_name": None,
                "outcome": "unsupported",
                "reason": "dependent callee has no preservation evidence",
                "source_location": None,
                "unsupported_dependencies": [],
            })
            continue
        dep_records.extend(matches)
        for dep in matches:
            if dep["outcome"] in {"unsupported", "incomplete"}:
                propagated_unsupported.append({
                    "scope": "dependency",
                    "profile_id": dep["profile_id"],
                    "target_id": dep["target_id"],
                    "qualified_name": dep["qualified_name"],
                    "outcome": dep["outcome"],
                    "reason": dep["unsupported_reason"] or f"dependent callee preservation outcome is {dep['outcome']}",
                    "source_location": dep["source_location"],
                    "unsupported_dependencies": list(dep["unsupported_dependencies"]),
                })

    combined = [*selected, *dep_records]
    propagated_assumptions = sorted({
        *(claim.get("assumptions") or ()),
        *summary["assumptions"]["external_assumptions"],
        *(assumption for fn in combined for assumption in fn.get("assumptions", ())),
    })
    incoming = claim.get("outcome", "unproved")
    if incoming not in {"proved", "conditional", "violated", "unproved", "unsupported", "incomplete", "tool-error"}:
        raise VerificationError("dependent claim has an unrecognized outcome")
    has_tool_error = (incoming == "tool-error" or summary["outcome"] == "tool-error"
                      or any(fn["outcome"] == "tool-error" for fn in combined))
    has_unsupported = incoming in {"unsupported", "incomplete"} or bool(propagated_unsupported)
    if has_tool_error:
        outcome = "tool-error"
    elif has_unsupported:
        outcome = "unsupported"
    elif incoming == "violated":
        outcome = "violated"
    else:
        outcome = "unproved"

    evidence = {
        "summary_fingerprint": summary["fingerprint"],
        "inputs_fingerprint": summary["inputs_fingerprint"],
        "semantics": summary["semantics"],
        "implementation_fingerprint": summary["implementation_fingerprint"],
        "construct_coverage": summary["construct_coverage"],
    }
    updated = {
        **claim,
        "outcome": outcome,
        "assumptions": propagated_assumptions,
        "unsupported_constructs": propagated_unsupported,
        "trusted_bridges": list(summary["trusted_bridges"]),
        "required_pending": list(summary["required_pending"]),
        "preservation_evidence": evidence,
    }
    updated["propagation_fingerprint"] = digest({
        "target_id": target_id,
        "profile_id": profile_id,
        "outcome": outcome,
        "assumptions": propagated_assumptions,
        "unsupported_constructs": propagated_unsupported,
        "preservation_evidence": evidence,
    })
    return updated


def _fingerprint_inputs(ir, contracts, ast):
    """Bind each shared buffer list once, keeping inline evidence for generators.

    The capture owns all lists and observations for the lifetime of these
    identity lookups. Only canonical content digests enter the fingerprints.
    """
    buffers, projected, profiles = {}, {}, []
    for profile in ast["profiles"]:
        observations = []
        for observation in profile["observations"]:
            parsed = observation["parsed_buffers"]
            key = id(parsed)
            if key not in buffers:
                buffers[key] = digest(parsed)
            view = {**observation, "parsed_buffers": buffers[key]}
            observations.append(view)
            projected[id(observation)] = view
        profiles.append({**profile, "observations": observations})
    fingerprint = digest({"format": AST_FINGERPRINT_FORMAT, "ir": ir, "contracts": contracts,
                          "ast": {**ast, "profiles": profiles}})
    return fingerprint, projected


def implementation_identity(*, semantics=SEMANTICS):
    directory = Path(__file__).parent
    files = {p.name: file_hash(p) for p in sorted(directory.iterdir()) if p.suffix in {".py", ".antt"}}
    specification = directory.parents[1] / "docs/preservation/README.md"
    files["specification"] = file_hash(specification) if specification.is_file() else "not-packaged"
    return {"semantics": semantics, "files": files, "fingerprint": digest({"semantics": semantics, "files": files})}


def _expected_assumptions(semantics, builtin_targets=()):
    from .state import SEMANTICS as STATE_SEMANTICS
    from .loop_generate import SEMANTICS as LOOP_SEMANTICS
    if semantics == SEMANTICS:
        return []
    if semantics == STATE_SEMANTICS:
        from cpp_contracts.lifetime.builtin import ASSUMPTION
        return ["standard-scalar-allocation-v1", "cxx-scalar-exception-unwinding-v1",
                "restricted-cpp-ast-state-model-v5", *((ASSUMPTION,) if builtin_targets else ())]
    if semantics == LOOP_SEMANTICS:
        return ["standard-scalar-allocation-v1", "cxx-scalar-exception-unwinding-v1",
                "restricted-cpp-ast-state-model-v5", "restricted-cpp-ast-loop-model-v1"]
    raise VerificationError("unknown preservation semantics")


def snapshot(project):
    raw = Path(project)
    if raw.is_symlink():
        raise VerificationError("preservation project must not redirect through a symlink")
    project = raw.resolve()
    src = project / "src"
    if src.is_symlink() or not src.is_dir():
        raise VerificationError("preservation project src directory is missing or indirect")
    paths = [project / "antt-project.json", project / "inputs.json",
             *sorted(p for p in src.rglob("*") if p.is_file() or p.is_symlink())]
    result = {}
    for path in paths:
        if path.is_symlink() or not path.is_file() or not path.resolve().is_relative_to(project):
            raise VerificationError("preservation project input is missing or indirect")
        result[str(path.relative_to(project))] = file_hash(path)
    return result


@dataclass(frozen=True)
class AnTTTools:
    antt_root: Path
    antt: Path
    antt_core: Path
    timeout: int = 120

    def identity(self, lock):
        root = Path(self.antt_root).resolve()
        # The locked image owns the repository, while proof CI runs as the host UID.
        git = ["git", "-c", "safe.directory=" + str(root.parent), "-C", str(root)]
        revision = subprocess.run([*git, "rev-parse", "HEAD"], check=True,
                                  capture_output=True, text=True).stdout.strip()
        dirty = subprocess.run([*git, "status", "--porcelain", "--untracked-files=no"], check=True,
                               capture_output=True, text=True).stdout
        if revision != lock["antt"]["revision"] or dirty:
            raise VerificationError("AnTT repository must be clean and match the pinned revision")
        # Include the actual mounted standard/native modules. Even an untracked
        # module that changes import resolution invalidates this observation.
        library = {str(p.relative_to(root)): file_hash(p) for p in sorted((root / "lib").rglob("*"))
                   if p.is_file() and p.suffix in {".antt", ".json"}}
        return {"revision": revision, "library": library, "binaries": {
            "antt": {"file": str(Path(self.antt).resolve()), "sha256": file_hash(self.antt)},
            "antt_core": {"file": str(Path(self.antt_core).resolve()), "sha256": file_hash(self.antt_core)}},
            "environment_acceptance": "not assessed by this component API; installed checker identities are recorded"}

    def check(self, project):
        project = Path(project).resolve()
        before = snapshot(project)
        required = json.loads((project / "inputs.json").read_text()).get("required_theorems", ["preservation.ast_to_ir"])
        if not isinstance(required, list) or not required or any(not isinstance(name, str) or not name for name in required) or len(set(required)) != len(required):
            raise VerificationError("invalid required preservation theorem set")
        cache = project / "proof-cache"
        cache.mkdir()  # A previous proof result cannot survive this operation.
        checks = {"elaboration": invoke([self.antt, "check", "src"], project, project / "antt.log",
            timeout=self.timeout, environment={"ANTT_CACHE_DIR": str(cache)})}
        if checks["elaboration"]["status"] == "checked":
            for index, theorem in enumerate(required):
                key = "both_kernels" if index == 0 else "kernel:" + theorem
                log = project / ("antt-core.log" if index == 0 else "antt-core-" + str(index) + ".log")
                checks[key] = invoke([self.antt_core, "--kernel", "both", "--allow-native-ext", "nat",
                    "--show", theorem, cache], project, log, timeout=self.timeout)
                if checks[key]["status"] == "checked":
                    text = log.read_text()
                    if '"' + theorem + '"' not in text or "axioms: none" not in text:
                        checks[key].update(status="tool-error", reason="missing exact theorem or no-axioms receipt")
        if before != snapshot(project):
            raise VerificationError("preservation inputs changed during checking")
        statuses = {entry["status"] for entry in checks.values()}
        status = "tool-error" if "tool-error" in statuses else "unproved" if "unproved" in statuses else "checked"
        return {"status": status, "scope": "AST-model-to-IR only", "project": str(project), "checks": checks, "generated_inputs": before}


def _require_scalar_model(relation, verification):
    """The generator can copy a transient edit between verifier identity scans."""
    expected = verification["files"].get("verification/Scalar.antt")
    if not expected or relation["generated_inputs"].get("src/Scalar.antt") != expected:
        raise VerificationError("generated Scalar.antt differs from the bound verifier model")


def _assess(source_root, compilation_database, profiles, toolchain_lock, output_directory, tools, *,
            relation_generator, semantics, external_assumptions=(), configuration=None,
            builtin_targets=(), builtin_ir_receipts=None, **options):
    """Re-extract original source and check every matching AST observation.

    This development API never emits a proved executable/source-preservation
    result. Its successful checks cover only the stated AST-model→IR relation.
    Source contracts are retained/bound, not established by this equality check.
    Each binding uses the report's initial verifier identity. Recheck that
    identity independently before publishing the report.
    """
    directory = Path(output_directory).resolve()
    directory.mkdir(parents=True, exist_ok=False)
    ir, contracts, joined = source_inputs(source_root, compilation_database, profiles, toolchain_lock, **options)
    initial_ast_receipts = []
    ast = capture(source_root, compilation_database, profiles, toolchain_lock,
                  builtin_targets=builtin_targets, builtin_receipts=initial_ast_receipts, **options)
    lock = json.loads(Path(toolchain_lock).read_text())
    tool_identity, implementation = tools.identity(lock), implementation_identity(semantics=semantics)
    verification = verification_identity()
    input_fingerprint, projected = _fingerprint_inputs(ir, contracts, ast)
    for name, value in (("ir", ir), ("contracts", contracts), ("ast", ast)):
        (directory / ("input-" + name + ".json")).write_text(json.dumps(value, indent=2) + "\n")
    report = {"schema_version": 1, "kind": "preservation-development-assessment", "outcome": "unproved",
              "semantics": semantics, "implementation": implementation, "tools": tool_identity,
              "verification_implementation": verification,
              "ast_fingerprint_format": AST_FINGERPRINT_FORMAT,
              "inputs_fingerprint": input_fingerprint, "profiles": [],
              "trusted_bridges": ["Clang parsing/type checking and actual AST capture", "restricted C++ AST-model adequacy",
                                  "verification-IR reification and declared verification semantics", "AnTT elaborator/kernels/native Nat",
                                  "installed checker binaries, driver, artifact publication and digest implementation"],
              "external_assumptions": list(external_assumptions),
              "configuration": configuration,
              "required_pending": ["AST model adequacy beyond declared trust", "IR-to-Rattle-MIR checked relation",
                                   "remaining source-to-MIR heap/lifetime/exception composition and unsupported language forms",
                                   "backend/executable composition"]}
    for profile in ir["profiles"]:
        result = {"id": profile["id"], "status": profile["status"], "functions": []}
        if profile["status"] == "extracted":
            result["input_fingerprint"] = profile["input_fingerprint"]
        report["profiles"].append(result)
        if profile["status"] != "extracted":
            continue
        actual = next(p for p in ast["profiles"] if p["id"] == profile["id"])
        inventory_profile = next(p for p in ast["inventory"]["profiles"] if p["id"] == profile["id"])
        if actual["status"] != "inventoried" or inventory_profile["input_fingerprint"] != profile["input_fingerprint"]:
            raise VerificationError("AST and IR parse context inputs differ")
        entries = {e["id"]: e for e in inventory_profile["functions"]}
        for function in profile["functions"]:
            contract = joined[profile["id"], function["id"]]
            observations = [o for o in actual["observations"] if o["target_id"] == function["id"]]
            entry = entries[function["id"]]
            if any(entry[key] != function[key] for key in ("source_fingerprint", "dependency_fingerprint")):
                raise VerificationError("AST and IR source identities differ")
            observation_digest = digest({"format": AST_FINGERPRINT_FORMAT,
                                         "observations": [projected[id(o)] for o in observations]})
            source_location = function.get("source")
            if source_location is None and observations and isinstance(observations[0].get("tree"), dict):
                source_location = observations[0]["tree"].get("source")
            compiler_flags = {o["context"]: list(o.get("arguments", ()))
                              for o in sorted(observations, key=lambda o: o["context"])}
            fn_assumptions = sorted(set(external_assumptions) | set(function.get("assumptions", ())))
            item = {"target_id": function["id"], "qualified_name": function["qualified_name"], "outcome": "unproved",
                    "source_location": source_location, "compiler_flags": compiler_flags, "assumptions": fn_assumptions,
                    "binding": {"verification": provenance(ir, profile, function, contract, contracts, tool_identity,
                                                           backend_snapshot=verification),
                                "preservation": implementation, "ast_observations": observation_digest}, "relations": []}
            result["functions"].append(item)
            if function["closure_status"] != "extracted":
                item.update(outcome=function["closure_status"],
                            reason="IR dependency closure is incomplete or unsupported",
                            unsupported_dependencies=list(function.get("unsupported", ())))
                continue
            contexts = sorted(o["context"] for o in observations)
            if not contexts or contexts != sorted(function["observing_contexts"]):
                raise VerificationError("missing or duplicated AST definition contexts")
            for observation in observations:
                project = directory / digest({"target": function["id"], "context": observation["context"]})
                try:
                    relation_generator(observation, ir, profile, function, contract, contracts, project, tools.antt_root)
                    relation = tools.check(project)
                    if semantics == SEMANTICS:
                        _require_scalar_model(relation, verification)
                    relation["context"] = observation["context"]
                    item["relations"].append(relation)
                    if relation["status"] == "tool-error":
                        item["outcome"] = "tool-error"
                except Unsupported as error:
                    item.update(outcome="unsupported", reason=str(error))
                    break
    current_ir, current_contracts, _ = source_inputs(source_root, compilation_database, profiles, toolchain_lock, **options)
    final_ast_receipts = []
    current_ast = capture(source_root, compilation_database, profiles, toolchain_lock,
                          builtin_targets=builtin_targets, builtin_receipts=final_ast_receipts, **options)
    if (_fingerprint_inputs(current_ir, current_contracts, current_ast)[0] != input_fingerprint
            or tools.identity(lock) != tool_identity or implementation_identity(semantics=semantics) != implementation
            or verification_identity() != verification):
        raise VerificationError("source/contract/profile/model/implementation/checker changed during preservation checking")
    if any(f["outcome"] == "tool-error" for p in report["profiles"] for f in p["functions"]):
        report["outcome"] = "tool-error"
    if builtin_targets:
        from .builtin import retain_receipts
        report["native_builtin_evidence"] = retain_receipts(directory, "native-builtin-receipts.json.gz",
            [initial_ast_receipts, final_ast_receipts, builtin_ir_receipts], ast)
    report["preservation_summary"] = preservation_summary(report, ir=ir, ast=ast)
    (directory / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    return report


def assess(source_root, compilation_database, profiles, toolchain_lock, output_directory, tools, **options):
    """Fresh actual-source scalar AST-model relation; globally unproved."""
    def scalar_generator(observation, ir, profile, function, contract, contracts, project, antt_root):
        return generate(observation, function, contract, project, antt_root)
    return _assess(source_root, compilation_database, profiles, toolchain_lock, output_directory, tools,
                   relation_generator=scalar_generator, semantics=SEMANTICS, **options)


def assess_stateful(source_root, compilation_database, profiles, toolchain_lock, output_directory, tools, *, builtin_targets=(), **options):
    """Fresh actual-source state/heap/exception relation; globally unproved."""
    from cpp_contracts.lifetime import extension
    from cpp_contracts.lifetime.builtin import targets
    from .state import generate_state, SEMANTICS as STATE_SEMANTICS
    selected = targets(builtin_targets)
    receipts = []
    return _assess(source_root, compilation_database, profiles, toolchain_lock, output_directory, tools,
                   relation_generator=generate_state, semantics=STATE_SEMANTICS,
                   extension=extension(builtin_targets=selected, builtin_receipts=receipts),
                   builtin_targets=selected, builtin_ir_receipts=receipts,
                   configuration={"builtin_targets": list(selected)} if selected else None,
                   external_assumptions=tuple(_expected_assumptions(STATE_SEMANTICS, selected)), **options)


def assess_loops(source_root, compilation_database, profiles, toolchain_lock, output_directory, tools, *, loop_bounds, source_bound=2, **options):
    """Fresh source-loop correspondence with mandatory no-cutoff/trace proofs."""
    from cpp_contracts.lifetime import extension
    from cpp_contracts.lifetime.verification import LifetimeStrategy
    from cpp_contracts.ir.schema import walk_nodes
    from .loop_generate import generate_loop, SEMANTICS as LOOP_SEMANTICS
    from .state import generate_state
    bounds = json.loads(json.dumps(LifetimeStrategy(loop_bounds=loop_bounds).loop_bounds))
    if type(source_bound) is not int or not 0 <= source_bound <= 8:
        raise ValueError("source expansion bound must be an integer from zero through eight")
    def generator(observation, ir, profile, function, contract, contracts, project, antt_root):
        known = {node["id"] for f in profile["functions"] for node in walk_nodes(f["body"]) if node["op"] == "while"}
        if set(bounds) - known:
            raise Unsupported("loop bound does not name an actual canonical source while")
        if not contract["predicates"]["loop-invariant"]:
            return generate_state(observation, ir, profile, function, contract, contracts, project, antt_root)
        return generate_loop(observation, ir, profile, function, contract, contracts, project, antt_root,
                             bound=source_bound, loop_bounds=bounds)
    return _assess(source_root, compilation_database, profiles, toolchain_lock, output_directory, tools,
        relation_generator=generator, semantics=LOOP_SEMANTICS, extension=extension(),
        configuration={"loop_bounds": bounds, "source_bound": source_bound},
        external_assumptions=tuple(_expected_assumptions(LOOP_SEMANTICS)), **options)


def require_current_inputs(report, source_root, compilation_database, profiles, toolchain_lock, tools, **options):
    """Reject stale provenance; this is not a semantic proof or receipt verifier."""
    _validated_source_inputs(report, source_root, compilation_database, profiles, toolchain_lock, tools, **options)
    return True


def _validated_source_inputs(report, source_root, compilation_database, profiles, toolchain_lock, tools, **options):
    """Return the fresh source capture only after validating all preservation evidence."""
    from .state import SEMANTICS as STATE_SEMANTICS
    from .loop_generate import SEMANTICS as LOOP_SEMANTICS
    if report.get("kind") != "preservation-development-assessment" or report.get("outcome") not in {"unproved", "tool-error"}:
        raise VerificationError("invalid preservation assessment kind or outcome")
    if report.get("ast_fingerprint_format") != AST_FINGERPRINT_FORMAT:
        raise VerificationError("unknown preservation AST fingerprint format")
    if report["semantics"] not in {SEMANTICS, STATE_SEMANTICS, LOOP_SEMANTICS}:
        raise VerificationError("unknown preservation semantics")
    if report["semantics"] == SEMANTICS and report.get("configuration") is not None:
        raise VerificationError("scalar preservation configuration must be absent")
    if report["semantics"] == LOOP_SEMANTICS:
        requested = {"loop_bounds": options.pop("loop_bounds", None), "source_bound": options.pop("source_bound", None)}
        if requested != report.get("configuration"):
            raise VerificationError("preservation loop proof configuration is stale or missing")
    builtin_targets = options.pop("builtin_targets", ())
    from cpp_contracts.lifetime.builtin import targets
    builtin_targets = targets(builtin_targets)
    if builtin_targets or report["semantics"] == STATE_SEMANTICS and report.get("configuration") is not None:
        if report["semantics"] != STATE_SEMANTICS or report.get("configuration") != {"builtin_targets": list(builtin_targets)}:
            raise VerificationError("independent source builtin configuration differs")
    if report.get("external_assumptions") != _expected_assumptions(report["semantics"], builtin_targets):
        raise VerificationError("preservation external assumptions are stale or missing")
    if report["semantics"] in {STATE_SEMANTICS, LOOP_SEMANTICS}:
        from cpp_contracts.lifetime import extension
        options = {**options, "extension": extension(builtin_targets=builtin_targets, builtin_receipts=[])}
    inputs = source_inputs(source_root, compilation_database, profiles, toolchain_lock, **options)
    ir, contracts, joined = inputs
    ast = capture(source_root, compilation_database, profiles, toolchain_lock,
                  builtin_targets=builtin_targets, builtin_receipts=[], **options)
    lock = json.loads(Path(toolchain_lock).read_text())
    fingerprint, projected = _fingerprint_inputs(ir, contracts, ast)
    if (fingerprint != report["inputs_fingerprint"]
            or implementation_identity(semantics=report["semantics"]) != report["implementation"] or tools.identity(lock) != report["tools"]
            or verification_identity() != report.get("verification_implementation")):
        raise VerificationError("preservation assessment inputs are stale")
    if builtin_targets:
        if "native_builtin_evidence" not in report:
            raise VerificationError("missing independent source builtin raw receipt evidence")
        from .builtin import validate_receipts
        validate_receipts(report["native_builtin_evidence"], ast)
    elif report.get("native_builtin_evidence") is not None:
        raise VerificationError("unexpected builtin raw receipt evidence without builtin targets")
    if not isinstance(report.get("profiles"), list) or len(report["profiles"]) != len(ir["profiles"]):
        raise VerificationError("preservation report profiles differ from fresh extraction")
    for retained_profile, profile in zip(report["profiles"], ir["profiles"]):
        if retained_profile.get("id") != profile["id"] or retained_profile.get("status") != profile["status"]:
            raise VerificationError("preservation report profile status differs from fresh extraction")
        if profile["status"] != "extracted":
            if retained_profile.get("functions"):
                raise VerificationError("non-extracted preservation profile contains functions")
            continue
        actual = next(p for p in ast["profiles"] if p["id"] == profile["id"])
        if not isinstance(retained_profile.get("functions"), list) or len(retained_profile["functions"]) != len(profile["functions"]):
            raise VerificationError("preservation report functions differ from fresh extraction")
        for item, function in zip(retained_profile["functions"], profile["functions"]):
            contract = joined[profile["id"], function["id"]]
            observations = [o for o in actual["observations"] if o["target_id"] == function["id"]]
            expected_ast = digest({"format": AST_FINGERPRINT_FORMAT,
                                   "observations": [projected[id(o)] for o in observations]})
            expected_ver = provenance(ir, profile, function, contract, contracts, report["tools"])
            if (item.get("target_id") != function["id"]
                    or item.get("binding") != {"verification": expected_ver,
                                               "preservation": report["implementation"],
                                               "ast_observations": expected_ast}):
                raise VerificationError("preservation function binding is stale")
            if function["closure_status"] != "extracted":
                if item.get("outcome") != function["closure_status"] or item.get("relations"):
                    raise VerificationError("incomplete or unsupported closure outcome differs from fresh extraction")
                continue
            if item.get("outcome") not in {"unproved", "tool-error", "unsupported"}:
                raise VerificationError("invalid preservation function outcome")
            if item["outcome"] == "unsupported":
                if not isinstance(item.get("reason"), str) or not item["reason"].strip():
                    raise VerificationError("unsupported preservation outcome lacks an explicit reason")
            if "compiler_flags" in item:
                expected_flags = {o["context"]: list(o.get("arguments", ()))
                                  for o in sorted(observations, key=lambda o: o["context"])}
                if item["compiler_flags"] != expected_flags:
                    raise VerificationError("preservation compiler flags differ from fresh extraction")
            if "assumptions" in item:
                expected_fn_assumptions = sorted(set(report["external_assumptions"]) | set(function.get("assumptions", ())))
                if item["assumptions"] != expected_fn_assumptions:
                    raise VerificationError("preservation function assumptions differ from fresh extraction")
            if item["outcome"] in {"unproved", "tool-error"}:
                if sorted(r.get("context") for r in item["relations"]) != sorted(function["observing_contexts"]):
                    raise VerificationError("preservation function relations omit observing contexts")
            for relation in item["relations"]:
                if snapshot(relation["project"]) != relation["generated_inputs"]:
                    raise VerificationError("generated preservation model or theorem inputs are stale")
                if report["semantics"] == SEMANTICS:
                    _require_scalar_model(relation, expected_ver["backend"])
                checks = relation.get("checks")
                if not isinstance(checks, dict) or not checks:
                    raise VerificationError("preservation relation lacks checker receipts")
                if "status" in relation:
                    if relation["status"] not in {"checked", "unproved", "tool-error"}:
                        raise VerificationError("invalid preservation relation status")
                    if relation["status"] == "tool-error" and item["outcome"] != "tool-error":
                        raise VerificationError("function outcome hides a relation tool-error")
                obs_meta = _extract_relation_observation(relation)
                if obs_meta is not None and "context" in obs_meta and obs_meta["context"] != relation.get("context"):
                    raise VerificationError("relation project context differs from reported context")
                for check in checks.values():
                    log = Path(check["log"])
                    if log.is_symlink() or not log.is_file() or file_hash(log) != check["log_sha256"]:
                        raise VerificationError("retained checker log changed")
    if any(f.get("outcome") == "tool-error" for p in report["profiles"] for f in p.get("functions", ())) and report["outcome"] != "tool-error":
        raise VerificationError("report outcome hides a function tool-error")
    if "preservation_summary" in report:
        verify_preservation_summary(report["preservation_summary"])
        if report["preservation_summary"] != preservation_summary(report, ir=ir, ast=ast):
            raise VerificationError("retained preservation summary differs from fresh extraction")
    return inputs
