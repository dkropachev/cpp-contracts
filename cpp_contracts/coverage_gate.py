"""Reusable complete-coverage CI gate and consolidated multi-profile assurance reporting (#189).

Joins:
  1. Inventory / coverage manifests (C++ multi-profile ``annotation-coverage``,
     Rust ``rust-workspace-coverage``, or ``rust-function-inventory``),
  2. Proof / verification and incremental replay manifests (#186), independently
     verified via ``verify_replay_bundle`` and ``compare_clean_and_incremental``,
  3. Configuration / profile matrix manifests (requiring complete profile
     coverage, zero unobserved files, and zero pending annotations for a
     whole-project complete verdict), and
  4. Optional or required boundary registry manifests (#219, 100% compatible
     with Seastar's ``impossible-and-trusted.json`` schema), failing closed if
     any cataloged boundary is silently dropped, weakened, promoted to
     unconditional ``proved``, or sets ``progress.discharged_by_safety=True``.

Strictly separates:
  - Proof outcomes: ``proved``, ``conditional``, ``violated``, ``unproved``,
    ``unsupported``, ``tool-error``
  - Annotation readiness: ``ready``, ``pending``
  - Conditional progress: ``progress.discharged_by_safety`` is always ``False``
"""

from __future__ import annotations

from dataclasses import dataclass
from fnmatch import fnmatchcase
import json
import os
from pathlib import Path
import posixpath
import re
import shlex
from typing import Any

from .incremental.replay import (
    REPLAY_BUNDLE_KIND,
    ReplayError,
    compare_clean_and_incremental,
    load_replay_bundle,
    verify_replay_bundle,
)
from .shared.schema import canonical_digest


GATE_REPORT_KIND = "complete-coverage-gate-report"
GATE_SCHEMA_VERSION = 1
PROFILE_MATRIX_KIND = "profile-matrix"

OUTCOMES = ("proved", "conditional", "violated", "unproved", "unsupported", "tool-error")
OUTCOME_SET = frozenset(OUTCOMES)
ANNOTATION_STATUSES = frozenset({"ready", "pending"})
GATE_STATUSES = frozenset({"passed", "incomplete", "failed"})

BOUNDARY_REGISTRY_KINDS = frozenset({"seastar-boundary-registry", "boundary-registry"})
BOUNDARY_KINDS = frozenset({
    "external-trusted-component",
    "impossible-unconditional-guarantee",
    "unverified-toolchain",
    "generated-code-boundary",
    "unexamined-configuration-dimension",
})
ALLOWED_BOUNDARY_VERDICTS = frozenset({"conditional", "unsupported", "unexamined"})
ALL_BOUNDARY_VERDICTS = OUTCOME_SET | {"unexamined"}
SOURCE_SCOPES = frozenset({"whole-file", "symbol-scoped"})

_HEX64_RE = re.compile(r"[0-9a-f]{64}")
_OPERATOR_ANGLE_RE = re.compile(r"\boperator\s*(?:<=>|<<=|>>=|<<|>>|<=|>=|->|<|>)")
_OPERATOR_CALL_RE = re.compile(r"\boperator\s*\(\s*\)")
_SCOPE_SEP_WS_RE = re.compile(r"\s*::\s*")

_WEAKENING_BOOL_FLAGS = (
    "weakened",
    "waived",
    "optional",
    "discharged",
    "assumed_discharged",
    "ignored",
)
_REQUIRED_TRUE_BOOL_FLAGS = ("required", "enforced", "active")
_DISALLOWED_STRENGTHS = frozenset({
    "weakened",
    "optional",
    "advisory",
    "best-effort",
    "waived",
    "informational",
})
_WEAKENED_SCOPES = frozenset({"none", "advisory", "informational", "ignored"})

_GATE_LIMITS = (
    "annotation readiness (ready/pending) is strictly separate from proof outcomes",
    "safety verification never discharges progress (progress.discharged_by_safety=False)",
    "conditional targets, active assumptions, or cataloged boundaries never promote a consolidated verdict to unconditional proved",
    "partial runs (unexamined profiles, pending annotations, unobserved files, unchecked reachable helpers, unreplayed proofs, or unverified clean-vs-incremental equivalence) block whole-project completeness",
)


class CoverageGateError(ValueError):
    """Raised on malformed, corrupt, symlinked, or missing gate inputs (CLI exit 2)."""


@dataclass(frozen=True)
class GateBlocker:
    code: str
    severity: str  # "error" | "incomplete"
    exit_class: int  # 1 (policy/coverage/proof/boundary) | 2 (tool/integrity/input)
    message: str
    profile_id: str | None = None
    target_id: str | None = None
    boundary_id: str | None = None

    def to_dict(self) -> dict[str, Any]:
        row: dict[str, Any] = {
            "code": self.code,
            "severity": self.severity,
            "exit_class": self.exit_class,
            "message": self.message,
        }
        if self.profile_id is not None:
            row["profile_id"] = self.profile_id
        if self.target_id is not None:
            row["target_id"] = self.target_id
        if self.boundary_id is not None:
            row["boundary_id"] = self.boundary_id
        return row


def _is_nonempty_str(value: Any) -> bool:
    return type(value) is str and bool(value.strip())


def _is_hex64(value: Any) -> bool:
    return type(value) is str and _HEX64_RE.fullmatch(value) is not None


def _is_normalized_relpath(value: Any) -> bool:
    if not _is_nonempty_str(value):
        return False
    if "\x00" in value or "\\" in value or value.startswith("/") or value.endswith("/"):
        return False
    path = Path(value)
    if path.is_absolute() or ".." in path.parts or path.as_posix() != value:
        return False
    return True


def _load_json_input(source: Any, label: str) -> dict[str, Any]:
    """Load a dict directly or from a non-symlink regular JSON file path."""
    if isinstance(source, dict):
        return source
    if isinstance(source, (str, Path)):
        raw = Path(source)
        if raw.is_symlink():
            raise CoverageGateError(f"refusing symlinked {label} path: {raw}")
        if not raw.exists() or not raw.is_file():
            raise CoverageGateError(f"{label} does not exist as a regular file: {raw}")
        try:
            data = json.loads(raw.read_text(encoding="utf-8"))
        except (OSError, json.JSONDecodeError) as exc:
            raise CoverageGateError(f"corrupt or unreadable {label} ({raw}): {exc}") from exc
        if type(data) is not dict:
            raise CoverageGateError(f"{label} must be a JSON object: {raw}")
        return data
    raise CoverageGateError(f"{label} must be a JSON object or file path")


def _load_replay_input(source: Any, label: str) -> dict[str, Any]:
    """Load a replay bundle from a dict, file path, or verification run directory."""
    if isinstance(source, dict):
        return source
    if isinstance(source, (str, Path)):
        try:
            return load_replay_bundle(source)
        except ReplayError as exc:
            raise CoverageGateError(f"{label}: {exc}") from exc
    raise CoverageGateError(f"{label} must be a replay bundle dict, file path, or run directory")


def write_atomic_text(path: Path | str, content: str) -> Path:
    """Atomically write a report file, refusing symlink targets."""
    target = Path(path)
    if target.is_symlink():
        raise CoverageGateError(f"refusing to write through symlink: {target}")
    if target.exists() and target.is_dir():
        raise CoverageGateError(f"report output path is a directory: {target}")
    target.parent.mkdir(parents=True, exist_ok=True)
    tmp = target.parent / f".{target.name}.tmp.{os.getpid()}"
    if tmp.is_symlink():
        raise CoverageGateError(f"refusing symlinked temporary file: {tmp}")
    tmp.write_text(content, encoding="utf-8")
    os.replace(tmp, target)
    return target


# ---------------------------------------------------------------------------
# Boundary registry validation & enforcement (100% compatible with #219)
# ---------------------------------------------------------------------------


def _strip_template_args(symbol: str) -> str:
    """Strip balanced (including nested) C++ template argument lists ``<...>``."""
    out: list[str] = []
    depth = 0
    group_stack: list[str] = []
    open_idx = -1
    i = 0
    n = len(symbol)
    matching_close = {"(": ")", "[": "]", "{": "}"}
    while i < n:
        op_match = _OPERATOR_ANGLE_RE.match(symbol, i)
        if op_match is not None:
            if depth == 0:
                out.append(op_match.group(0))
            i = op_match.end()
            continue

        ch = symbol[i]
        if depth == 0:
            if ch == "<":
                open_idx = i
                depth = 1
            else:
                out.append(ch)
            i += 1
            continue

        if ch in ("'", '"'):
            quote = ch
            i += 1
            while i < n:
                if symbol[i] == "\\" and i + 1 < n:
                    i += 2
                    continue
                if symbol[i] == quote:
                    i += 1
                    break
                i += 1
            continue

        if symbol[i : i + 2] == "->":
            i += 2
            continue

        if ch in matching_close:
            group_stack.append(matching_close[ch])
            i += 1
            continue

        if group_stack:
            if ch == group_stack[-1]:
                group_stack.pop()
            i += 1
            continue

        if ch == "<":
            depth += 1
        elif ch == ">":
            depth -= 1
        i += 1

    if depth > 0 and open_idx >= 0:
        out.append(symbol[open_idx:])
    return "".join(out)


def _strip_param_list(symbol: str) -> str:
    """Strip a C++ function parameter list ``(...)`` and trailing qualifiers (``const``, ``noexcept``, etc.).

    Preserves ``operator()`` before stripping the actual parameter list.
    """
    start = 0
    op_call = _OPERATOR_CALL_RE.search(symbol)
    if op_call is not None:
        start = op_call.end()
    idx = symbol.find("(", start)
    if idx < 0:
        return symbol.strip()
    return symbol[:idx].strip()


def _target_name_candidates(target_name: str) -> tuple[str, ...]:
    raw = target_name.strip()
    if not raw:
        return ()
    candidates: list[str] = []

    def _add(value: str) -> None:
        cleaned = value.strip()
        if cleaned and cleaned not in candidates:
            candidates.append(cleaned)

    _add(raw)
    spaced = _SCOPE_SEP_WS_RE.sub("::", raw)
    no_leading = spaced
    while no_leading.startswith("::"):
        no_leading = no_leading[2:].strip()
    _add(no_leading)

    stripped_tpl = _SCOPE_SEP_WS_RE.sub("::", _strip_template_args(no_leading))
    while stripped_tpl.startswith("::"):
        stripped_tpl = stripped_tpl[2:].strip()
    _add(stripped_tpl)

    for base in (no_leading, stripped_tpl):
        no_params = _strip_param_list(base)
        while no_params.startswith("::"):
            no_params = no_params[2:].strip()
        _add(no_params)
        no_params_tpl = _SCOPE_SEP_WS_RE.sub("::", _strip_template_args(no_params))
        while no_params_tpl.startswith("::"):
            no_params_tpl = no_params_tpl[2:].strip()
        _add(no_params_tpl)

    return tuple(candidates)


def _registry_generated_paths(registry: dict[str, Any]) -> set[str]:
    return {
        src["path"]
        for entry in registry.get("entries", ())
        if isinstance(entry, dict)
        for src in entry.get("sources", ())
        if isinstance(src, dict) and src.get("generated") is True and _is_nonempty_str(src.get("path"))
    }


def _extract_generated_relpath(rel_posix: str, generated_paths: set[str]) -> str | None:
    if rel_posix in generated_paths:
        return rel_posix
    parts = Path(rel_posix).parts
    for idx, part in enumerate(parts):
        if part == "gen":
            candidate = "/".join(parts[idx:])
            if candidate in generated_paths:
                return candidate
    return None


def _normalize_source_path(
    source_file: Any,
    *,
    repo_root: Path | None = None,
    generated_paths: set[str] | None = None,
) -> tuple[str | None, str | None]:
    if not _is_nonempty_str(source_file):
        return None, f"source file path must be a nonempty string: {source_file!r}"
    if "\x00" in source_file:
        return None, f"source file path must not contain NUL bytes: {source_file!r}"

    gen_set = generated_paths or set()
    raw = source_file.strip().replace("\\", "/")
    for token_prefix in ("<repo>/", "<workspace>/"):
        if raw.startswith(token_prefix):
            raw = raw[len(token_prefix):].lstrip("/")
            if not raw:
                return None, f"source file path resolves to empty relative path: {source_file!r}"
            break

    if repo_root is not None:
        root = Path(repo_root).resolve()
        if raw.startswith("/"):
            try:
                resolved_abs = Path(raw).resolve(strict=False)
            except (OSError, ValueError) as exc:
                return None, f"source path could not be resolved ({source_file!r}): {exc}"
            if resolved_abs.is_relative_to(root):
                rel = resolved_abs.relative_to(root).as_posix()
                if rel in ("", "."):
                    return None, f"source path resolves to repository root: {source_file!r}"
                return (_extract_generated_relpath(rel, gen_set) or rel), None
            stripped = posixpath.normpath(raw.lstrip("/"))
            if not stripped or stripped in (".", "..") or stripped.startswith("../"):
                return None, f"source path escapes repository root: {source_file!r}"
            resolved_stripped = (root / stripped).resolve(strict=False)
            if not resolved_stripped.is_relative_to(root):
                return None, f"source path escapes repository root: {source_file!r}"
            rel_stripped = resolved_stripped.relative_to(root).as_posix()
            gen_match = _extract_generated_relpath(rel_stripped, gen_set)
            if gen_match is not None:
                return gen_match, None
            if (root / rel_stripped).exists():
                return rel_stripped, None
            return None, f"absolute source path outside repository root: {source_file!r}"

        resolved_rel = (root / raw).resolve(strict=False)
        if not resolved_rel.is_relative_to(root):
            return None, f"source path escapes repository root: {source_file!r}"
        rel = resolved_rel.relative_to(root).as_posix()
        if rel in ("", "."):
            return None, f"source path resolves to repository root: {source_file!r}"
        return (_extract_generated_relpath(rel, gen_set) or rel), None

    # Pure logical POSIX normalization when repo_root is not supplied.
    cleaned = raw.lstrip("/") if raw.startswith("/") else raw
    norm = posixpath.normpath(cleaned)
    if not norm or norm in (".", "..") or norm.startswith("../"):
        return None, f"source path escapes relative root: {source_file!r}"
    return (_extract_generated_relpath(norm, gen_set) or norm), None


def _entry_matches_target_name(entry: dict[str, Any], target_name: str) -> bool:
    entry_id_lower = entry["id"].lower()
    patterns = entry.get("target_patterns") or ()
    for cand in _target_name_candidates(target_name):
        cand_lower = cand.lower()
        if cand_lower == entry_id_lower:
            return True
        for pat in patterns:
            if fnmatchcase(cand, pat) or fnmatchcase(cand_lower, pat.lower()):
                return True
    return False


def validate_boundary_registry(
    registry: Any,
    *,
    repo_root: Path | str | None = None,
    validate_paths: bool = False,
) -> dict[str, Any]:
    """Fail-closed validation of a Seastar or reusable boundary registry manifest."""
    if not isinstance(registry, dict):
        raise CoverageGateError("boundary registry must be a JSON object")
    if type(registry.get("schema_version")) is not int or registry.get("schema_version") != 1:
        raise CoverageGateError("boundary registry schema_version must be 1")
    kind = registry.get("kind")
    if kind not in BOUNDARY_REGISTRY_KINDS:
        raise CoverageGateError(
            f"unsupported boundary registry kind {kind!r}; expected one of {sorted(BOUNDARY_REGISTRY_KINDS)}"
        )
    scope = registry.get("scope")
    if not isinstance(scope, dict) or not _is_nonempty_str(scope.get("policy_statement")):
        raise CoverageGateError("boundary registry scope requires a nonempty policy_statement")

    vocab = registry.get("verdict_vocabulary")
    if vocab is not None:
        if not isinstance(vocab, dict):
            raise CoverageGateError("boundary registry verdict_vocabulary must be an object")
        forbidden_vocab = vocab.get("unconditionally_forbidden_for_boundaries")
        if not isinstance(forbidden_vocab, list) or "proved" not in forbidden_vocab:
            raise CoverageGateError("boundary registry verdict_vocabulary must unconditionally forbid 'proved'")
        allowed_vocab = vocab.get("allowed_for_boundaries")
        if (
            not isinstance(allowed_vocab, list)
            or not allowed_vocab
            or not set(allowed_vocab) <= ALLOWED_BOUNDARY_VERDICTS
        ):
            raise CoverageGateError("boundary registry verdict_vocabulary.allowed_for_boundaries has disallowed verdicts")
        ann_vocab = vocab.get("annotation_readiness_separate")
        if not isinstance(ann_vocab, list) or set(ann_vocab) != ANNOTATION_STATUSES:
            raise CoverageGateError("boundary registry must separate annotation readiness ['ready', 'pending']")

    entries = registry.get("entries")
    if not isinstance(entries, list) or not entries:
        raise CoverageGateError("boundary registry requires a nonempty entries list")

    if validate_paths and repo_root is None:
        raise CoverageGateError("validate_paths=True requires repo_root")
    root = Path(repo_root).resolve() if (validate_paths and repo_root is not None) else None
    seen_ids: set[str] = set()
    for idx, entry in enumerate(entries):
        if not isinstance(entry, dict):
            raise CoverageGateError(f"boundary registry entries[{idx}] must be an object")
        eid = entry.get("id")
        if not _is_nonempty_str(eid):
            raise CoverageGateError(f"boundary registry entries[{idx}].id must be a nonempty string")
        if eid in seen_ids:
            raise CoverageGateError(f"duplicate boundary registry entry id: {eid!r}")
        seen_ids.add(eid)

        bkind = entry.get("boundary_kind")
        if bkind not in BOUNDARY_KINDS:
            raise CoverageGateError(f"boundary {eid!r} has invalid boundary_kind: {bkind!r}")

        patterns = entry.get("target_patterns")
        if not isinstance(patterns, list) or not patterns or not all(_is_nonempty_str(p) for p in patterns):
            raise CoverageGateError(f"boundary {eid!r} requires nonempty target_patterns")

        sources = entry.get("sources")
        if not isinstance(sources, list) or not sources:
            raise CoverageGateError(f"boundary {eid!r} requires nonempty sources")
        for s_idx, src in enumerate(sources):
            if not isinstance(src, dict):
                raise CoverageGateError(f"boundary {eid!r} sources[{s_idx}] must be an object")
            if src.get("scope") not in SOURCE_SCOPES:
                raise CoverageGateError(f"boundary {eid!r} sources[{s_idx}].scope must be whole-file or symbol-scoped")
            if type(src.get("generated")) is not bool:
                raise CoverageGateError(f"boundary {eid!r} sources[{s_idx}].generated must be bool")
            if not _is_normalized_relpath(src.get("path")):
                raise CoverageGateError(f"boundary {eid!r} sources[{s_idx}].path must be a normalized relative POSIX path")
            if root is not None:
                check_rel = src.get("generator_source") if src["generated"] else src["path"]
                if not _is_normalized_relpath(check_rel):
                    raise CoverageGateError(f"boundary {eid!r} sources[{s_idx}] has invalid path on disk: {check_rel!r}")
                current = root
                for part in Path(check_rel).parts:
                    current = current / part
                    if current.is_symlink():
                        raise CoverageGateError(
                            f"boundary {eid!r} source path traverses or points to a symlink: {check_rel} "
                            f"(symlink at {current.relative_to(root).as_posix()})"
                        )
                candidate = root / check_rel
                if not candidate.is_file():
                    raise CoverageGateError(f"boundary {eid!r} missing regular source file on disk: {check_rel}")
                try:
                    resolved = candidate.resolve(strict=True)
                except (OSError, ValueError) as exc:
                    raise CoverageGateError(
                        f"boundary {eid!r} source path could not be resolved ({check_rel}): {exc}"
                    ) from exc
                if not resolved.is_relative_to(root):
                    raise CoverageGateError(
                        f"boundary {eid!r} source path resolves outside repository root: {check_rel}"
                    )

        req_assumptions = entry.get("required_assumptions")
        if not isinstance(req_assumptions, list) or not req_assumptions:
            raise CoverageGateError(f"boundary {eid!r} requires nonempty required_assumptions")
        seen_aids: set[str] = set()
        for a_idx, a in enumerate(req_assumptions):
            if not isinstance(a, dict):
                raise CoverageGateError(f"boundary {eid!r} required_assumptions[{a_idx}] must be an object")
            aid = a.get("id")
            if not _is_nonempty_str(aid) or aid in seen_aids:
                raise CoverageGateError(f"boundary {eid!r} has invalid or duplicate assumption id: {aid!r}")
            seen_aids.add(aid)
            if not _is_nonempty_str(a.get("category")) or not _is_nonempty_str(a.get("description")):
                raise CoverageGateError(f"boundary {eid!r} assumption {aid!r} requires category and description")

        allowed = entry.get("allowed_verdicts")
        forbidden = entry.get("forbidden_verdicts")
        if not isinstance(allowed, list) or not allowed or len(set(allowed)) != len(allowed):
            raise CoverageGateError(f"boundary {eid!r} requires unique nonempty allowed_verdicts")
        for v in allowed:
            if v in ANNOTATION_STATUSES:
                raise CoverageGateError(f"boundary {eid!r} cannot use annotation status {v!r} as a verdict")
            if v == "proved" or v not in ALLOWED_BOUNDARY_VERDICTS:
                raise CoverageGateError(f"boundary {eid!r} has disallowed verdict {v!r} in allowed_verdicts")
            if v == "unexamined" and bkind != "unexamined-configuration-dimension":
                raise CoverageGateError(f"boundary {eid!r} allows 'unexamined' on non-dimension boundary")

        if not isinstance(forbidden, list) or "proved" not in forbidden:
            raise CoverageGateError(f"boundary {eid!r} must explicitly forbid 'proved'")
        if set(allowed) & set(forbidden):
            raise CoverageGateError(f"boundary {eid!r} allowed_verdicts and forbidden_verdicts overlap")

        pp = entry.get("progress_policy")
        if not isinstance(pp, dict) or pp.get("discharged_by_safety") is not False:
            raise CoverageGateError(f"boundary {eid!r} must set progress_policy.discharged_by_safety to exact false")
        if type(pp.get("requires_separate_progress_premises")) is not bool:
            raise CoverageGateError(f"boundary {eid!r} progress_policy.requires_separate_progress_premises must be bool")

    return {
        "kind": kind,
        "schema_version": 1,
        "registry_sha256": canonical_digest(registry),
        "entry_count": len(entries),
    }


def match_target_boundaries(
    registry: dict[str, Any],
    *,
    target_name: str | None = None,
    target_names: list[str] | tuple[str, ...] | None = None,
    source_file: str | None = None,
    source_files: list[str] | tuple[str, ...] | None = None,
    explicit_boundary_id: str | None = None,
    repo_root: Path | None = None,
) -> list[dict[str, Any]]:
    """Return all registry entries matching a target by ID, canonical pattern, or whole-file source."""
    matched: list[dict[str, Any]] = []
    seen: set[str] = set()
    entries_by_id = {e["id"]: e for e in registry["entries"]}
    gen_paths = _registry_generated_paths(registry)

    all_names: list[str] = []
    if _is_nonempty_str(target_name):
        all_names.append(target_name)
    for name in target_names or ():
        if _is_nonempty_str(name) and name not in all_names:
            all_names.append(name)

    all_files: list[str] = []
    raw_files: list[str] = []
    if _is_nonempty_str(source_file):
        raw_files.append(source_file)
    for item in source_files or ():
        if _is_nonempty_str(item):
            raw_files.append(item)
    for raw_f in raw_files:
        norm_f, _ = _normalize_source_path(raw_f, repo_root=repo_root, generated_paths=gen_paths)
        if norm_f and norm_f not in all_files:
            all_files.append(norm_f)

    if explicit_boundary_id is not None and explicit_boundary_id in entries_by_id:
        matched.append(entries_by_id[explicit_boundary_id])
        seen.add(explicit_boundary_id)

    for entry in registry["entries"]:
        if entry["id"] in seen:
            continue
        if any(_entry_matches_target_name(entry, name) for name in all_names):
            matched.append(entry)
            seen.add(entry["id"])
        elif all_files and any(
            src["scope"] == "whole-file" and src["path"] in all_files
            for src in entry["sources"]
        ):
            matched.append(entry)
            seen.add(entry["id"])

    return matched


def _check_boundary_progress(
    progress: Any,
    *,
    boundary_id: str | None,
    target_id: str | None,
    profile_id: str | None,
    requires_separate_premises: bool,
    label: str,
    blockers: list[GateBlocker],
) -> None:
    if not isinstance(progress, dict):
        blockers.append(GateBlocker(
            code="invalid-progress-record",
            severity="error",
            exit_class=1,
            profile_id=profile_id,
            target_id=target_id,
            boundary_id=boundary_id,
            message=f"{label}: progress must be an object",
        ))
        return
    if progress.get("discharged_by_safety") is not False:
        blockers.append(GateBlocker(
            code="progress-discharged-by-safety",
            severity="error",
            exit_class=1,
            profile_id=profile_id,
            target_id=target_id,
            boundary_id=boundary_id,
            message=f"{label}: progress.discharged_by_safety must be exact false",
        ))
    outcome = progress.get("outcome")
    if outcome is not None:
        if outcome in ANNOTATION_STATUSES:
            blockers.append(GateBlocker(
                code="annotation-conflated-with-verdict",
                severity="error",
                exit_class=1,
                profile_id=profile_id,
                target_id=target_id,
                boundary_id=boundary_id,
                message=f"{label}: progress.outcome cannot be annotation status {outcome!r}",
            ))
        elif outcome not in ALL_BOUNDARY_VERDICTS:
            blockers.append(GateBlocker(
                code="invalid-progress-outcome",
                severity="error",
                exit_class=1,
                profile_id=profile_id,
                target_id=target_id,
                boundary_id=boundary_id,
                message=f"{label}: unknown progress.outcome {outcome!r}",
            ))
        elif outcome == "proved" and (requires_separate_premises or boundary_id is not None):
            blockers.append(GateBlocker(
                code="unconditional-progress-proved",
                severity="error",
                exit_class=1,
                profile_id=profile_id,
                target_id=target_id,
                boundary_id=boundary_id,
                message=f"{label}: cannot claim unconditional progress.outcome='proved'",
            ))
    if outcome == "conditional":
        premises = progress.get("premises")
        if not isinstance(premises, list) or not premises or not all(_is_nonempty_str(p) for p in premises):
            blockers.append(GateBlocker(
                code="missing-progress-premises",
                severity="error",
                exit_class=1,
                profile_id=profile_id,
                target_id=target_id,
                boundary_id=boundary_id,
                message=f"{label}: conditional progress requires nonempty progress.premises",
            ))


def _check_boundary_assumptions(
    registry_entry: dict[str, Any],
    reported_assumptions: Any,
    *,
    allow_string_ids: bool,
    profile_id: str | None,
    target_id: str | None,
    label: str,
    blockers: list[GateBlocker],
) -> None:
    bid = registry_entry["id"]
    if not isinstance(reported_assumptions, list) or not reported_assumptions:
        blockers.append(GateBlocker(
            code="weakened-boundary",
            severity="error",
            exit_class=1,
            profile_id=profile_id,
            target_id=target_id,
            boundary_id=bid,
            message=f"{label}: conditional boundary verdict requires explicit nonempty assumptions",
        ))
        return

    structured_by_id: dict[str, dict[str, Any]] = {}
    string_ids: set[str] = set()
    for idx, item in enumerate(reported_assumptions):
        if isinstance(item, dict):
            aid = item.get("id")
            if not _is_nonempty_str(aid):
                blockers.append(GateBlocker(
                    code="weakened-boundary",
                    severity="error",
                    exit_class=1,
                    profile_id=profile_id,
                    target_id=target_id,
                    boundary_id=bid,
                    message=f"{label}: assumptions[{idx}].id must be a nonempty string",
                ))
                continue
            if aid in structured_by_id or aid in string_ids:
                blockers.append(GateBlocker(
                    code="weakened-boundary",
                    severity="error",
                    exit_class=1,
                    profile_id=profile_id,
                    target_id=target_id,
                    boundary_id=bid,
                    message=f"{label}: duplicate assumption id {aid!r}",
                ))
                continue
            structured_by_id[aid] = item
        elif allow_string_ids and _is_nonempty_str(item):
            aid = item.strip()
            if aid in structured_by_id or aid in string_ids:
                blockers.append(GateBlocker(
                    code="weakened-boundary",
                    severity="error",
                    exit_class=1,
                    profile_id=profile_id,
                    target_id=target_id,
                    boundary_id=bid,
                    message=f"{label}: duplicate assumption id {aid!r}",
                ))
                continue
            string_ids.add(aid)
        else:
            blockers.append(GateBlocker(
                code="weakened-boundary",
                severity="error",
                exit_class=1,
                profile_id=profile_id,
                target_id=target_id,
                boundary_id=bid,
                message=f"{label}: assumptions[{idx}] must be a structured object with id, category, and description",
            ))

    for req in registry_entry["required_assumptions"]:
        req_id = req["id"]
        if req_id in string_ids:
            continue
        reported = structured_by_id.get(req_id)
        if reported is None:
            blockers.append(GateBlocker(
                code="weakened-boundary",
                severity="error",
                exit_class=1,
                profile_id=profile_id,
                target_id=target_id,
                boundary_id=bid,
                message=f"{label}: missing required assumption {req_id!r} for boundary {bid!r}",
            ))
            continue
        if reported.get("category") != req["category"]:
            blockers.append(GateBlocker(
                code="weakened-boundary",
                severity="error",
                exit_class=1,
                profile_id=profile_id,
                target_id=target_id,
                boundary_id=bid,
                message=(
                    f"{label}: assumption {req_id!r} category {reported.get('category')!r} "
                    f"does not match required {req['category']!r}"
                ),
            ))
        if not _is_nonempty_str(reported.get("description")):
            blockers.append(GateBlocker(
                code="weakened-boundary",
                severity="error",
                exit_class=1,
                profile_id=profile_id,
                target_id=target_id,
                boundary_id=bid,
                message=f"{label}: assumption {req_id!r} requires a nonempty description",
            ))
        for flag in _WEAKENING_BOOL_FLAGS:
            if flag in reported and reported[flag] is not False:
                blockers.append(GateBlocker(
                    code="weakened-boundary",
                    severity="error",
                    exit_class=1,
                    profile_id=profile_id,
                    target_id=target_id,
                    boundary_id=bid,
                    message=f"{label}: assumption {req_id!r} cannot set weakening flag {flag}={reported[flag]!r}",
                ))
        for flag in _REQUIRED_TRUE_BOOL_FLAGS:
            if flag in reported and reported[flag] is not True:
                blockers.append(GateBlocker(
                    code="weakened-boundary",
                    severity="error",
                    exit_class=1,
                    profile_id=profile_id,
                    target_id=target_id,
                    boundary_id=bid,
                    message=f"{label}: assumption {req_id!r} cannot weaken {flag}={reported[flag]!r}",
                ))
        strength = reported.get("strength")
        if strength is not None and (
            type(strength) is not str
            or strength.strip().lower() in _DISALLOWED_STRENGTHS
            or strength != "required"
        ):
            blockers.append(GateBlocker(
                code="weakened-boundary",
                severity="error",
                exit_class=1,
                profile_id=profile_id,
                target_id=target_id,
                boundary_id=bid,
                message=f"{label}: assumption {req_id!r} has weakened strength={strength!r}",
            ))
        scope = reported.get("scope")
        if scope is not None and (not _is_nonempty_str(scope) or scope.strip().lower() in _WEAKENED_SCOPES):
            blockers.append(GateBlocker(
                code="weakened-boundary",
                severity="error",
                exit_class=1,
                profile_id=profile_id,
                target_id=target_id,
                boundary_id=bid,
                message=f"{label}: assumption {req_id!r} has weakened scope={scope!r}",
            ))


def _check_record_against_boundary(
    registry_entry: dict[str, Any],
    *,
    verdict: Any,
    assumptions: Any,
    progress: Any,
    has_progress: bool,
    progress_premises: list[str] | None,
    allow_string_assumptions: bool,
    profile_id: str | None,
    target_id: str | None,
    label: str,
    blockers: list[GateBlocker],
) -> bool:
    """Validate one boundary or operation record against one registry entry.

    Returns True iff this record obeyed the entry without adding blockers.
    """
    before = len(blockers)
    bid = registry_entry["id"]

    if verdict in ANNOTATION_STATUSES:
        blockers.append(GateBlocker(
            code="annotation-conflated-with-verdict",
            severity="error",
            exit_class=1,
            profile_id=profile_id,
            target_id=target_id,
            boundary_id=bid,
            message=f"{label}: annotation status {verdict!r} cannot be used as a proof verdict",
        ))
        return False

    if type(verdict) is not str or verdict not in ALL_BOUNDARY_VERDICTS:
        blockers.append(GateBlocker(
            code="invalid-boundary-verdict",
            severity="error",
            exit_class=1,
            profile_id=profile_id,
            target_id=target_id,
            boundary_id=bid,
            message=f"{label}: invalid verdict {verdict!r}",
        ))
        return False

    if verdict == "proved" or verdict in registry_entry["forbidden_verdicts"]:
        blockers.append(GateBlocker(
            code="promoted-boundary-verdict",
            severity="error",
            exit_class=1,
            profile_id=profile_id,
            target_id=target_id,
            boundary_id=bid,
            message=(
                f"{label}: forbidden verdict {verdict!r} on boundary {bid!r} "
                f"(allowed={registry_entry['allowed_verdicts']})"
            ),
        ))
        return False

    if verdict not in registry_entry["allowed_verdicts"]:
        blockers.append(GateBlocker(
            code="disallowed-boundary-verdict",
            severity="error",
            exit_class=1,
            profile_id=profile_id,
            target_id=target_id,
            boundary_id=bid,
            message=(
                f"{label}: verdict {verdict!r} is outside allowed_verdicts "
                f"{registry_entry['allowed_verdicts']} for boundary {bid!r}"
            ),
        ))
        return False

    if verdict == "conditional":
        _check_boundary_assumptions(
            registry_entry,
            assumptions,
            allow_string_ids=allow_string_assumptions,
            profile_id=profile_id,
            target_id=target_id,
            label=label,
            blockers=blockers,
        )

    requires_progress = registry_entry["progress_policy"]["requires_separate_progress_premises"]
    if has_progress:
        _check_boundary_progress(
            progress,
            boundary_id=bid,
            target_id=target_id,
            profile_id=profile_id,
            requires_separate_premises=requires_progress,
            label=label,
            blockers=blockers,
        )
    elif verdict == "conditional" and requires_progress:
        if progress_premises is None or not [p for p in progress_premises if _is_nonempty_str(p)]:
            blockers.append(GateBlocker(
                code="missing-progress-separation",
                severity="error",
                exit_class=1,
                profile_id=profile_id,
                target_id=target_id,
                boundary_id=bid,
                message=(
                    f"{label}: conditional boundary {bid!r} requires explicit progress separation "
                    "with discharged_by_safety=false and nonempty progress premises"
                ),
            ))

    return len(blockers) == before


def evaluate_boundary_policy(
    registry: dict[str, Any],
    boundary_report: dict[str, Any] | None,
    *,
    operations: list[dict[str, Any]] = (),
    repo_root: Path | None = None,
    validate_registry_paths: bool = False,
) -> tuple[dict[str, Any], list[GateBlocker], dict[str, list[str]], set[str]]:
    """Enforce boundary registry against both boundary accounting report and joined operations.

    Returns ``(summary_dict, blockers, matched_boundaries_by_pt, accounted_unsupported_pts)``.
    """
    reg_info = validate_boundary_registry(
        registry, repo_root=repo_root, validate_paths=validate_registry_paths
    )
    blockers: list[GateBlocker] = []
    entries_by_id = {entry["id"]: entry for entry in registry["entries"]}
    gen_paths = _registry_generated_paths(registry)

    accounted_records: list[dict[str, Any]] = []
    active_structured_assumptions: list[dict[str, Any]] = []
    boundary_progress_premises: list[str] = []

    if boundary_report is None:
        for expected_id in sorted(entries_by_id):
            blockers.append(GateBlocker(
                code="dropped-boundary",
                severity="error",
                exit_class=1,
                boundary_id=expected_id,
                message=(
                    f"cataloged boundary {expected_id!r} has no boundary accounting report; "
                    "cannot drop cataloged boundaries silently"
                ),
            ))
    else:
        if not isinstance(boundary_report, dict):
            raise CoverageGateError("boundary_report must be a JSON object")

        if "overall_verdict" in boundary_report:
            ov = boundary_report["overall_verdict"]
            if ov in ANNOTATION_STATUSES:
                blockers.append(GateBlocker(
                    code="annotation-conflated-with-verdict",
                    severity="error",
                    exit_class=1,
                    message=f"boundary_report.overall_verdict cannot be annotation status {ov!r}",
                ))
            elif type(ov) is not str or ov not in ALL_BOUNDARY_VERDICTS:
                blockers.append(GateBlocker(
                    code="invalid-boundary-verdict",
                    severity="error",
                    exit_class=1,
                    message=f"boundary_report.overall_verdict has invalid value: {ov!r}",
                ))
            elif ov == "proved":
                blockers.append(GateBlocker(
                    code="promoted-boundary-verdict",
                    severity="error",
                    exit_class=1,
                    message="boundary_report.overall_verdict cannot claim unconditional 'proved'",
                ))

        if "progress" in boundary_report:
            _check_boundary_progress(
                boundary_report["progress"],
                boundary_id=None,
                target_id=None,
                profile_id=None,
                requires_separate_premises=True,
                label="boundary_report",
                blockers=blockers,
            )
            if isinstance(boundary_report["progress"], dict):
                for p in boundary_report["progress"].get("premises") or ():
                    if _is_nonempty_str(p):
                        boundary_progress_premises.append(p.strip())
        elif boundary_report.get("overall_verdict") == "conditional":
            blockers.append(GateBlocker(
                code="missing-progress-separation",
                severity="error",
                exit_class=1,
                message="boundary_report claiming 'conditional' requires progress.discharged_by_safety=false",
            ))

        raw_boundaries = boundary_report.get("boundaries")
        reported_by_id: dict[str, dict[str, Any]] = {}
        if not isinstance(raw_boundaries, list):
            blockers.append(GateBlocker(
                code="dropped-boundary",
                severity="error",
                exit_class=1,
                message="boundary_report must contain a 'boundaries' array accounting for every cataloged boundary",
            ))
        else:
            for idx, item in enumerate(raw_boundaries):
                if not isinstance(item, dict):
                    blockers.append(GateBlocker(
                        code="invalid-boundary-record",
                        severity="error",
                        exit_class=1,
                        message=f"boundary_report.boundaries[{idx}] must be an object",
                    ))
                    continue
                bid = item.get("id")
                if not _is_nonempty_str(bid):
                    blockers.append(GateBlocker(
                        code="invalid-boundary-record",
                        severity="error",
                        exit_class=1,
                        message=f"boundary_report.boundaries[{idx}].id must be a nonempty string",
                    ))
                    continue
                if bid not in entries_by_id:
                    blockers.append(GateBlocker(
                        code="unknown-boundary",
                        severity="error",
                        exit_class=1,
                        boundary_id=bid,
                        message=f"boundary_report references unknown boundary id not in registry: {bid!r}",
                    ))
                    continue
                if bid in reported_by_id:
                    blockers.append(GateBlocker(
                        code="duplicate-boundary",
                        severity="error",
                        exit_class=1,
                        boundary_id=bid,
                        message=f"boundary_report contains duplicate boundary entry: {bid!r}",
                    ))
                    continue
                reported_by_id[bid] = item

            for expected_id, reg_entry in entries_by_id.items():
                rec = reported_by_id.get(expected_id)
                if rec is None:
                    blockers.append(GateBlocker(
                        code="dropped-boundary",
                        severity="error",
                        exit_class=1,
                        boundary_id=expected_id,
                        message=f"cataloged boundary {expected_id!r} was silently omitted from boundary_report.boundaries",
                    ))
                    continue
                ok = _check_record_against_boundary(
                    reg_entry,
                    verdict=rec.get("verdict"),
                    assumptions=rec.get("assumptions"),
                    progress=rec.get("progress"),
                    has_progress="progress" in rec,
                    progress_premises=None,
                    allow_string_assumptions=False,
                    profile_id=None,
                    target_id=None,
                    label=f"boundary {expected_id!r}",
                    blockers=blockers,
                )
                accounted_records.append({
                    "id": expected_id,
                    "category": reg_entry["category"],
                    "boundary_kind": reg_entry["boundary_kind"],
                    "verdict": rec.get("verdict"),
                    "compliant": ok,
                    "assumption_ids": [
                        a["id"]
                        for a in (rec.get("assumptions") or ())
                        if isinstance(a, dict) and _is_nonempty_str(a.get("id"))
                    ],
                })
                if isinstance(rec.get("assumptions"), list):
                    for a in rec["assumptions"]:
                        if isinstance(a, dict) and _is_nonempty_str(a.get("id")):
                            active_structured_assumptions.append({
                                "id": a["id"],
                                "category": a.get("category"),
                                "description": a.get("description"),
                                "boundary_id": expected_id,
                            })
                if isinstance(rec.get("progress"), dict):
                    for p in rec["progress"].get("premises") or ():
                        if _is_nonempty_str(p):
                            boundary_progress_premises.append(p.strip())

        # Also validate any targets explicitly listed in boundary_report["targets"]
        raw_targets = boundary_report.get("targets", [])
        if not isinstance(raw_targets, list):
            blockers.append(GateBlocker(
                code="invalid-boundary-record",
                severity="error",
                exit_class=1,
                message="boundary_report.targets must be a list when present",
            ))
        else:
            for idx, trec in enumerate(raw_targets):
                if not isinstance(trec, dict):
                    blockers.append(GateBlocker(
                        code="invalid-boundary-record",
                        severity="error",
                        exit_class=1,
                        message=f"boundary_report.targets[{idx}] must be an object",
                    ))
                    continue

                # Inspect BOTH 'target' and 'name' aliases without shadowing
                target_aliases: dict[str, str] = {}
                for key in ("target", "name"):
                    if key in trec and trec[key] is not None:
                        if not _is_nonempty_str(trec[key]):
                            blockers.append(GateBlocker(
                                code="invalid-boundary-record",
                                severity="error",
                                exit_class=1,
                                target_id=f"targets[{idx}]",
                                message=f"boundary_report.targets[{idx}].{key} must be a nonempty string",
                            ))
                        else:
                            target_aliases[key] = trec[key].strip()

                raw_names = list(dict.fromkeys(target_aliases.values()))
                tname = raw_names[0] if raw_names else f"targets[{idx}]"

                if (
                    "target" in target_aliases
                    and "name" in target_aliases
                    and target_aliases["target"] != target_aliases["name"]
                ):
                    blockers.append(GateBlocker(
                        code="conflicting-boundary-aliases",
                        severity="error",
                        exit_class=1,
                        target_id=tname,
                        message=(
                            f"boundary_report.targets[{idx}] supplies conflicting "
                            f"target={target_aliases['target']!r} and name={target_aliases['name']!r}"
                        ),
                    ))

                # Inspect BOTH 'file' and 'source_file' aliases without shadowing
                file_aliases: dict[str, str] = {}
                for key in ("file", "source_file"):
                    if key in trec and trec[key] is not None:
                        canonical, err = _normalize_source_path(
                            trec[key], repo_root=repo_root, generated_paths=gen_paths
                        )
                        if err is not None:
                            blockers.append(GateBlocker(
                                code="invalid-boundary-source-path",
                                severity="error",
                                exit_class=1,
                                target_id=tname,
                                message=f"boundary_report.targets[{idx}].{key}: {err}",
                            ))
                        elif canonical is not None:
                            file_aliases[key] = canonical

                if (
                    "file" in file_aliases
                    and "source_file" in file_aliases
                    and file_aliases["file"] != file_aliases["source_file"]
                ):
                    blockers.append(GateBlocker(
                        code="conflicting-boundary-aliases",
                        severity="error",
                        exit_class=1,
                        target_id=tname,
                        message=(
                            f"boundary_report.targets[{idx}] supplies conflicting "
                            f"file={file_aliases['file']!r} and source_file={file_aliases['source_file']!r}"
                        ),
                    ))

                normalized_files = list(dict.fromkeys(file_aliases.values()))
                explicit_bid = trec.get("boundary_id")
                if explicit_bid is not None and (not _is_nonempty_str(explicit_bid) or explicit_bid not in entries_by_id):
                    blockers.append(GateBlocker(
                        code="unknown-boundary",
                        severity="error",
                        exit_class=1,
                        boundary_id=str(explicit_bid),
                        target_id=tname,
                        message=f"boundary_report.targets[{idx}] references unknown boundary_id {explicit_bid!r}",
                    ))
                    continue
                matched = match_target_boundaries(
                    registry,
                    target_names=raw_names,
                    source_files=normalized_files,
                    explicit_boundary_id=explicit_bid if type(explicit_bid) is str else None,
                    repo_root=repo_root,
                )
                if matched:
                    for reg_entry in matched:
                        _check_record_against_boundary(
                            reg_entry,
                            verdict=trec.get("verdict"),
                            assumptions=trec.get("assumptions"),
                            progress=trec.get("progress"),
                            has_progress="progress" in trec,
                            progress_premises=None,
                            allow_string_assumptions=False,
                            profile_id=None,
                            target_id=tname,
                            label=f"boundary target {tname!r}",
                            blockers=blockers,
                        )
                else:
                    verdict = trec.get("verdict")
                    if verdict in ANNOTATION_STATUSES:
                        blockers.append(GateBlocker(
                            code="annotation-conflated-with-verdict",
                            severity="error",
                            exit_class=1,
                            target_id=tname,
                            message=f"boundary target {tname!r} uses annotation readiness status {verdict!r} as a verdict",
                        ))
                    elif type(verdict) is not str or verdict not in ALL_BOUNDARY_VERDICTS:
                        blockers.append(GateBlocker(
                            code="invalid-boundary-verdict",
                            severity="error",
                            exit_class=1,
                            target_id=tname,
                            message=f"boundary target {tname!r} has invalid verdict: {verdict!r}",
                        ))
                    if "progress" in trec:
                        _check_boundary_progress(
                            trec["progress"],
                            boundary_id=None,
                            target_id=tname,
                            profile_id=None,
                            requires_separate_premises=False,
                            label=f"boundary target {tname!r}",
                            blockers=blockers,
                        )

    # Enforce registry against every joined operation from proof/replay manifests
    matched_by_pt: dict[str, list[str]] = {}
    accounted_unsupported_pts: set[str] = set()
    for op in operations:
        pt_key = f"{op['profile_id']}={op['target_id']}"
        src = op.get("source") if isinstance(op.get("source"), dict) else {}
        norm_op_file = None
        if "file" in src and src["file"] is not None:
            norm_op_file, src_err = _normalize_source_path(
                src["file"], repo_root=repo_root, generated_paths=gen_paths
            )
            if src_err is not None:
                blockers.append(GateBlocker(
                    code="invalid-boundary-source-path",
                    severity="error",
                    exit_class=1,
                    profile_id=op["profile_id"],
                    target_id=op["target_id"],
                    message=(
                        f"operation {op.get('qualified_name') or op['target_id']!r} ({op['profile_id']}): "
                        f"invalid source.file: {src_err}"
                    ),
                ))
        matched_entries = match_target_boundaries(
            registry,
            target_names=[n for n in (op.get("qualified_name"), op.get("target_id")) if _is_nonempty_str(n)],
            source_file=norm_op_file,
            repo_root=repo_root,
        )
        if not matched_entries:
            continue
        matched_by_pt[pt_key] = [e["id"] for e in matched_entries]
        all_ok = True
        allows_unsupported = True
        for reg_entry in matched_entries:
            ok = _check_record_against_boundary(
                reg_entry,
                verdict=op.get("outcome"),
                assumptions=op.get("assumptions", []),
                progress=None,
                has_progress=False,
                progress_premises=op.get("progress_premises", []),
                allow_string_assumptions=True,
                profile_id=op["profile_id"],
                target_id=op["target_id"],
                label=f"operation {op.get('qualified_name') or op['target_id']!r} ({op['profile_id']})",
                blockers=blockers,
            )
            if not ok:
                all_ok = False
            if "unsupported" not in reg_entry["allowed_verdicts"]:
                allows_unsupported = False
        if op.get("outcome") == "unsupported" and all_ok and allows_unsupported:
            accounted_unsupported_pts.add(pt_key)

    summary = {
        "status": "passed" if not blockers else "failed",
        "registry_kind": reg_info["kind"],
        "registry_sha256": reg_info["registry_sha256"],
        "entry_count": reg_info["entry_count"],
        "accounted_count": len(accounted_records),
        "boundaries": accounted_records,
        "matched_operation_count": len(matched_by_pt),
        "active_structured_assumptions": active_structured_assumptions,
        "progress_premises": sorted(set(boundary_progress_premises)),
        "violation_count": len(blockers),
    }
    return summary, blockers, matched_by_pt, accounted_unsupported_pts


# ---------------------------------------------------------------------------
# Profile matrix & coverage manifest normalizers
# ---------------------------------------------------------------------------


def normalize_profile_matrix(matrix: dict[str, Any]) -> dict[str, Any]:
    """Normalize either a ``profile-matrix`` manifest or ``environment/profiles.json``."""
    if not isinstance(matrix, dict):
        raise CoverageGateError("profile_matrix must be a JSON object")
    if type(matrix.get("schema_version")) is not int or matrix.get("schema_version") != 1:
        raise CoverageGateError("profile_matrix requires schema_version == 1")

    profiles: list[dict[str, Any]] = []
    seen: set[str] = set()
    language = matrix.get("language")
    source_revision = matrix.get("source_revision")
    unexamined_dimensions = list(matrix.get("unexamined_dimensions") or ())
    if any(not _is_nonempty_str(d) for d in unexamined_dimensions):
        raise CoverageGateError("profile_matrix.unexamined_dimensions must contain nonempty strings")

    if matrix.get("kind") == PROFILE_MATRIX_KIND:
        raw_profiles = matrix.get("profiles")
        if not isinstance(raw_profiles, list) or not raw_profiles:
            raise CoverageGateError("profile-matrix requires a nonempty profiles list")
        for idx, item in enumerate(raw_profiles):
            if not isinstance(item, dict) or not _is_nonempty_str(item.get("id")):
                raise CoverageGateError(f"profile-matrix profiles[{idx}] requires nonempty string id")
            pid = item["id"].strip()
            if pid in seen:
                raise CoverageGateError(f"duplicate profile id in profile-matrix: {pid!r}")
            seen.add(pid)
            req = item.get("required", True)
            if type(req) is not bool:
                raise CoverageGateError(f"profile-matrix profile {pid!r} required flag must be bool")
            cfg = item.get("configuration")
            cfg_fp = item.get("configuration_fingerprint")
            if cfg is not None and not isinstance(cfg, dict):
                raise CoverageGateError(f"profile-matrix profile {pid!r} configuration must be an object")
            if cfg_fp is not None and not _is_hex64(cfg_fp):
                raise CoverageGateError(f"profile-matrix profile {pid!r} configuration_fingerprint must be hex64")
            if cfg is not None and cfg_fp is not None and canonical_digest(cfg) != cfg_fp:
                raise CoverageGateError(
                    f"profile-matrix profile {pid!r} configuration_fingerprint does not match configuration"
                )
            if cfg is not None and cfg_fp is None:
                cfg_fp = canonical_digest(cfg)
            profiles.append({
                "id": pid,
                "required": req,
                "configuration": cfg,
                "configuration_fingerprint": cfg_fp,
                "replay_command": item.get("replay_command"),
            })
    elif "dialects" in matrix and "modes" in matrix:
        dialects = matrix.get("dialects")
        modes = matrix.get("modes")
        if not isinstance(dialects, list) or not dialects or not all(_is_nonempty_str(d) for d in dialects):
            raise CoverageGateError("profiles.json dialects must be a nonempty list of strings")
        if not isinstance(modes, dict) or not modes:
            raise CoverageGateError("profiles.json modes must be a nonempty mapping")
        language = language or "cpp"
        for dialect in dialects:
            for mode, flags in modes.items():
                pid = f"{dialect}-{mode}"
                if pid in seen:
                    raise CoverageGateError(f"duplicate expanded profile id: {pid!r}")
                seen.add(pid)
                profiles.append({
                    "id": pid,
                    "required": True,
                    "configuration": None,
                    "configuration_fingerprint": None,
                    "replay_command": None,
                })
    else:
        raise CoverageGateError(
            "profile_matrix must be kind='profile-matrix' or a dialects/modes profiles.json manifest"
        )

    return {
        "language": language,
        "source_revision": source_revision if _is_nonempty_str(source_revision) else None,
        "profiles": profiles,
        "required_profiles": [p["id"] for p in profiles if p["required"]],
        "declared_profiles": [p["id"] for p in profiles],
        "by_id": {p["id"]: p for p in profiles},
        "unexamined_dimensions": unexamined_dimensions,
    }


def normalize_coverage_manifest(manifest: dict[str, Any]) -> dict[str, Any]:
    """Normalize ``annotation-coverage``, ``rust-workspace-coverage``, or ``rust-function-inventory``."""
    if not isinstance(manifest, dict):
        raise CoverageGateError("coverage_manifest must be a JSON object")
    if type(manifest.get("schema_version")) is not int or manifest.get("schema_version") != 1:
        raise CoverageGateError("coverage_manifest requires schema_version == 1")
    kind = manifest.get("kind")

    if kind == "annotation-coverage":
        if manifest.get("proof_status", "unproved") != "unproved":
            raise CoverageGateError("annotation-coverage manifest cannot claim proved proof_status")
        raw_profiles = manifest.get("profiles")
        if not isinstance(raw_profiles, list) or not raw_profiles:
            raise CoverageGateError("annotation-coverage requires nonempty profiles list")

        profiles_by_id: dict[str, dict[str, Any]] = {}
        declared_profiles: list[str] = []
        examined_profiles: list[str] = []
        unexamined_profiles: list[str] = []
        for p in raw_profiles:
            if not isinstance(p, dict) or not _is_nonempty_str(p.get("id")):
                raise CoverageGateError("annotation-coverage profile requires nonempty string id")
            pid = p["id"]
            if pid in profiles_by_id:
                raise CoverageGateError(f"duplicate profile id in annotation-coverage: {pid!r}")
            status = p.get("status")
            declared_profiles.append(pid)
            if status == "inventoried":
                examined_profiles.append(pid)
            else:
                unexamined_profiles.append(pid)
            unobs = p.get("unobserved_source_files")
            unobs_recorded = isinstance(unobs, list)
            unobs_list = list(unobs) if unobs_recorded else []
            declared_fn_count = p.get("function_count")
            if declared_fn_count is not None and (type(declared_fn_count) is not int or declared_fn_count < 0):
                raise CoverageGateError(f"annotation-coverage profile {pid!r} function_count must be a non-negative integer")
            profiles_by_id[pid] = {
                "id": pid,
                "status": status,
                "examined": status == "inventoried",
                "declared_function_count": declared_fn_count,
                "unobserved_source_files": unobs_list,
                "unobserved_recorded": unobs_recorded,
                "targets": {},
                "reachable_helpers": [],
                "reachable_external_boundaries": [],
                "reachable_boundaries_count": 0,
            }

        for field, expected in (
            ("declared_profiles", declared_profiles),
            ("examined_profiles", examined_profiles),
            ("unexamined_profiles", unexamined_profiles),
        ):
            if field in manifest and manifest[field] != expected:
                raise CoverageGateError(f"annotation-coverage {field} disagrees with profile statuses")

        raw_functions = manifest.get("functions")
        if not isinstance(raw_functions, list):
            raise CoverageGateError("annotation-coverage requires a functions list")
        pending_count = 0
        ready_count = 0
        for fn in raw_functions:
            if not isinstance(fn, dict):
                raise CoverageGateError("annotation-coverage function row must be an object")
            pid = fn.get("profile_id")
            tid = fn.get("target_id")
            ann = fn.get("annotation_status")
            if pid not in profiles_by_id or not _is_nonempty_str(tid):
                raise CoverageGateError(f"annotation-coverage function has invalid profile/target: {pid!r}/{tid!r}")
            if tid in profiles_by_id[pid]["targets"]:
                raise CoverageGateError(
                    f"duplicate function entry ({pid!r}, {tid!r}) in annotation-coverage"
                )
            if ann not in ANNOTATION_STATUSES:
                raise CoverageGateError(f"annotation-coverage function {tid!r} has invalid annotation_status: {ann!r}")
            if fn.get("proof_status", "unproved") != "unproved":
                raise CoverageGateError(f"annotation-coverage function {tid!r} cannot claim proved status")
            if ann == "pending":
                pending_count += 1
            else:
                ready_count += 1
            profiles_by_id[pid]["targets"][tid] = {
                "target_id": tid,
                "qualified_name": fn.get("name") or fn.get("qualified_name") or tid,
                "source": fn.get("source"),
                "annotation_status": ann,
                "source_fingerprint": fn.get("source_fingerprint"),
                "dependency_fingerprint": fn.get("dependency_fingerprint"),
                "is_helper": bool(fn.get("is_helper", False)),
                "dependencies": list(fn.get("dependencies") or ()),
                "reachable_helpers": list(fn.get("reachable_helpers") or ()),
            }

        for pid, pinfo in profiles_by_id.items():
            decl_cnt = pinfo["declared_function_count"]
            actual_cnt = len(pinfo["targets"])
            if decl_cnt is not None and decl_cnt != actual_cnt:
                raise CoverageGateError(
                    f"annotation-coverage profile {pid!r} function_count ({decl_cnt}) "
                    f"differs from actual function rows ({actual_cnt})"
                )

        counts = manifest.get("counts") if isinstance(manifest.get("counts"), dict) else {}
        if counts and all(k in counts for k in ("backlog", "complete", "required")):
            if any(type(counts[k]) is not int or counts[k] < 0 for k in ("backlog", "complete", "required")):
                raise CoverageGateError("annotation-coverage counts must be non-negative integers")
            if counts["backlog"] + counts["complete"] + counts["required"] != len(raw_functions):
                raise CoverageGateError(
                    f"annotation-coverage counts ({counts}) disagree with functions length ({len(raw_functions)})"
                )
        diagnostics = manifest.get("diagnostics") if isinstance(manifest.get("diagnostics"), list) else []
        return {
            "kind": kind,
            "language": "cpp",
            "status": manifest.get("status"),
            "annotation_completeness": manifest.get("annotation_completeness"),
            "whole_library_status": manifest.get("whole_library_status"),
            "source_revision": manifest.get("source_revision"),
            "source_dirty": manifest.get("source_dirty"),
            "declared_profiles": declared_profiles,
            "examined_profiles": examined_profiles,
            "unexamined_profiles": unexamined_profiles,
            "profiles": profiles_by_id,
            "pending_count": max(
                pending_count,
                int(counts.get("backlog", 0)) + int(counts.get("required", 0)),
            ),
            "ready_count": ready_count,
            "diagnostics": diagnostics,
            "counts": counts,
            "unexamined_dimensions": [],
            "fingerprint": None,
        }

    if kind == "rust-workspace-coverage":
        from .rust_frontend.coverage import DependencyGraph, RustExtractionError, validate_coverage

        try:
            validate_coverage(manifest)
        except (RustExtractionError, KeyError, TypeError, ValueError) as exc:
            raise CoverageGateError(f"invalid rust-workspace-coverage manifest: {exc}") from exc

        profiles_by_id = {}
        declared_profiles = []
        examined_profiles = []
        unexamined_profiles = []
        pending_count = 0
        ready_count = 0

        for p in manifest["profiles"]:
            pid = p["id"]
            status = p.get("status")
            declared_profiles.append(pid)
            if status == "inventoried":
                examined_profiles.append(pid)
            else:
                unexamined_profiles.append(pid)
            graph = DependencyGraph(p)
            reached = graph.closure(graph.roots)
            defs = p["definitions"]
            targets_map: dict[str, dict[str, Any]] = {}
            helpers_list: list[dict[str, Any]] = []
            reachable_ext_boundaries: list[dict[str, Any]] = []
            for key in sorted(reached):
                for bkind, bdetail in sorted(graph.boundaries.get(key, ())):
                    reachable_ext_boundaries.append({
                        "node": key,
                        "name": defs[key].get("name") if key in defs else key,
                        "kind": str(bkind),
                        "detail": str(bdetail),
                    })
                if key not in defs:
                    continue
                row = defs[key]
                ann = "ready" if row.get("annotation") is not None else "pending"
                if ann == "pending":
                    pending_count += 1
                else:
                    ready_count += 1
                is_root = key in graph.roots
                entry = {
                    "target_id": key,
                    "def_hash": key,
                    "qualified_name": row.get("name") or key,
                    "source": row.get("source"),
                    "annotation_status": ann,
                    "lowering_error": row.get("lowering_error"),
                    "is_root": is_root,
                    "is_helper": not is_root,
                    "source_fingerprint": None,
                    "dependency_fingerprint": None,
                    "dependencies": [],
                    "reachable_helpers": [],
                }
                targets_map[key] = entry
                if not is_root:
                    helpers_list.append(entry)
            unobs = p.get("unobserved_source_files", [])
            if not isinstance(unobs, list):
                raise CoverageGateError(f"rust-workspace-coverage profile {pid!r} unobserved_source_files must be list")
            profiles_by_id[pid] = {
                "id": pid,
                "status": status,
                "examined": status == "inventoried",
                "unobserved_source_files": list(unobs),
                "unobserved_recorded": True,
                "targets": targets_map,
                "reachable_helpers": helpers_list,
                "reachable_external_boundaries": reachable_ext_boundaries,
                "reachable_boundaries_count": int(p.get("reachable_boundaries") or len(reachable_ext_boundaries)),
            }

        unexamined_dims: list[str] = []
        raw_unex = manifest.get("unexamined")
        if isinstance(raw_unex, dict):
            raw_feat = raw_unex.get("features")
            if isinstance(raw_feat, dict):
                raw_axes = raw_feat.get("axes")
                if isinstance(raw_axes, list):
                    for axis in raw_axes:
                        if _is_nonempty_str(axis) and axis.strip() not in unexamined_dims:
                            unexamined_dims.append(axis.strip())

        return {
            "kind": kind,
            "language": "rust",
            "status": "passed",
            "annotation_completeness": None,
            "whole_library_status": None,
            "source_revision": manifest.get("source_revision"),
            "source_dirty": manifest.get("source_dirty"),
            "declared_profiles": declared_profiles,
            "examined_profiles": examined_profiles,
            "unexamined_profiles": unexamined_profiles,
            "profiles": profiles_by_id,
            "pending_count": pending_count,
            "ready_count": ready_count,
            "diagnostics": [],
            "counts": {
                "pending": pending_count,
                "ready": ready_count,
                "reachable_definitions": pending_count + ready_count,
            },
            "unexamined_dimensions": unexamined_dims,
            "fingerprint": manifest.get("fingerprint"),
        }

    if kind == "rust-function-inventory":
        raw_profiles = manifest.get("profiles")
        if not isinstance(raw_profiles, list) or not raw_profiles:
            raise CoverageGateError("rust-function-inventory requires nonempty profiles list")
        profiles_by_id = {}
        declared_profiles = []
        examined_profiles = []
        unexamined_profiles = []
        pending_count = 0
        ready_count = 0
        for p in raw_profiles:
            if not isinstance(p, dict) or not _is_nonempty_str(p.get("id")):
                raise CoverageGateError("rust-function-inventory profile requires nonempty id")
            pid = p["id"]
            status = p.get("status")
            declared_profiles.append(pid)
            if status == "extracted":
                examined_profiles.append(pid)
            else:
                unexamined_profiles.append(pid)
            targets_map = {}
            for row in p.get("definitions") or ():
                tid = row["target_id"]
                ann = row.get("annotation")
                if ann not in ANNOTATION_STATUSES:
                    raise CoverageGateError(f"rust-function-inventory {tid!r} has invalid annotation: {ann!r}")
                if ann == "pending":
                    pending_count += 1
                else:
                    ready_count += 1
                fresh = row.get("freshness") if isinstance(row.get("freshness"), dict) else {}
                targets_map[tid] = {
                    "target_id": tid,
                    "def_hash": (row.get("source_receipt") or {}).get("def_hash"),
                    "qualified_name": row.get("qualified_name") or tid,
                    "source": row.get("source"),
                    "annotation_status": ann,
                    "source_fingerprint": fresh.get("source_fingerprint"),
                    "dependency_fingerprint": fresh.get("dependency_fingerprint"),
                    "is_helper": bool(row.get("is_helper", False)),
                    "dependencies": list(row.get("dependencies") or ()),
                    "reachable_helpers": [],
                }
            unobs = p.get("unobserved_source_files", [])
            if not isinstance(unobs, list):
                raise CoverageGateError(f"rust-function-inventory profile {pid!r} unobserved_source_files must be list")
            profiles_by_id[pid] = {
                "id": pid,
                "status": status,
                "examined": status == "extracted",
                "unobserved_source_files": list(unobs),
                "unobserved_recorded": True,
                "targets": targets_map,
                "reachable_helpers": [],
                "reachable_external_boundaries": [],
                "reachable_boundaries_count": 0,
            }
        return {
            "kind": kind,
            "language": "rust",
            "status": "passed",
            "annotation_completeness": None,
            "whole_library_status": None,
            "source_revision": manifest.get("source_revision"),
            "source_dirty": manifest.get("source_dirty"),
            "declared_profiles": declared_profiles,
            "examined_profiles": examined_profiles,
            "unexamined_profiles": unexamined_profiles,
            "profiles": profiles_by_id,
            "pending_count": pending_count,
            "ready_count": ready_count,
            "diagnostics": [],
            "counts": {"pending": pending_count, "ready": ready_count},
            "unexamined_dimensions": [],
            "fingerprint": None,
        }

    raise CoverageGateError(
        f"unsupported coverage_manifest kind {kind!r}; expected 'annotation-coverage', "
        "'rust-workspace-coverage', or 'rust-function-inventory'"
    )


def _remap_rust_coverage_profiles(cov: dict[str, Any], target_profile_ids: set[str]) -> dict[str, Any]:
    """Explicitly map Rust workspace coverage ``dev``/``release`` -> ``rust-dev``/``rust-release`` when needed.

    Never aliases across different profiles (e.g. ``dev`` can never map to ``release``).
    """
    if cov["kind"] != "rust-workspace-coverage":
        return cov
    alias_pairs = (("dev", "rust-dev"), ("release", "rust-release"))
    remap: dict[str, str] = {}
    for short_id, long_id in alias_pairs:
        if short_id in cov["profiles"] and short_id not in target_profile_ids and long_id in target_profile_ids:
            if long_id in cov["profiles"]:
                raise CoverageGateError(f"ambiguous Rust coverage profiles: both {short_id!r} and {long_id!r}")
            remap[short_id] = long_id
    if not remap:
        return cov

    def _tr(pid: str) -> str:
        return remap.get(pid, pid)

    new_profiles = {}
    for pid, pdata in cov["profiles"].items():
        npid = _tr(pid)
        new_profiles[npid] = {**pdata, "id": npid, "coverage_profile_id": pid}
    return {
        **cov,
        "declared_profiles": [_tr(p) for p in cov["declared_profiles"]],
        "examined_profiles": [_tr(p) for p in cov["examined_profiles"]],
        "unexamined_profiles": [_tr(p) for p in cov["unexamined_profiles"]],
        "profiles": new_profiles,
    }


# ---------------------------------------------------------------------------
# Telemetry & replay command helpers
# ---------------------------------------------------------------------------


def _aggregate_telemetry(bundles: list[dict[str, Any]], verification_reports: list[dict[str, Any]]) -> dict[str, Any]:
    extraction_wall = 0.0
    selection_wall = 0.0
    proof_wall = 0.0
    total_wall = 0.0
    peak_rss_kib = 0
    max_workers = 0
    evidence_hits = 0
    evidence_misses = 0
    evidence_stored = 0
    selected_obligations = 0
    reused_obligations = 0
    run_modes: list[str] = []
    widened_reasons: set[str] = set()
    per_bundle: list[dict[str, Any]] = []

    sources = [
        ("replay-bundle", idx, b.get("cost_telemetry"))
        for idx, b in enumerate(bundles)
        if isinstance(b.get("cost_telemetry"), dict)
    ]
    if not sources:
        sources = [
            ("verification-report", idx, vr.get("incremental"))
            for idx, vr in enumerate(verification_reports)
            if isinstance(vr.get("incremental"), dict)
        ]

    for source_kind, idx, inc in sources:
        metrics = inc.get("metrics") if isinstance(inc.get("metrics"), dict) else {}
        cache = inc.get("cache") if isinstance(inc.get("cache"), dict) else {}
        sel_cov = inc.get("selection_coverage") if isinstance(inc.get("selection_coverage"), dict) else {}

        ew = float(metrics.get("extraction_wall_seconds") or 0.0)
        sw = float(metrics.get("selection_wall_seconds") or 0.0)
        pw = float(metrics.get("proof_wall_seconds") or 0.0)
        tw = float(metrics.get("total_wall_seconds") or 0.0)
        rss = int(metrics.get("peak_rss_kib") or 0)
        workers = int(metrics.get("worker_concurrency") or inc.get("max_workers") or 0)
        hits = int(cache.get("hits", metrics.get("evidence_hits", 0)) or 0)
        misses = int(cache.get("misses", metrics.get("evidence_misses", 0)) or 0)
        stored = int(cache.get("stored", 0) or 0)
        sel_obl = int(metrics.get("selected_obligations", sel_cov.get("selected_obligations", 0)) or 0)
        reused_obl = int(metrics.get("reused_obligations", sel_cov.get("reused_obligations", 0)) or 0)
        mode = inc.get("run_mode")
        if _is_nonempty_str(mode) and mode not in run_modes:
            run_modes.append(mode)
        widened = list(sel_cov.get("all_widened_reasons") or ())
        widened_reasons.update(str(r) for r in widened)

        extraction_wall += ew
        selection_wall += sw
        proof_wall += pw
        total_wall += tw
        peak_rss_kib = max(peak_rss_kib, rss)
        max_workers = max(max_workers, workers)
        evidence_hits += hits
        evidence_misses += misses
        evidence_stored += stored
        selected_obligations += sel_obl
        reused_obligations += reused_obl

        per_bundle.append({
            "source": source_kind,
            "index": idx,
            "strategy": inc.get("strategy"),
            "run_mode": mode,
            "total_wall_seconds": round(tw, 4),
            "proof_wall_seconds": round(pw, 4),
            "peak_rss_kib": rss,
            "evidence_hits": hits,
            "evidence_misses": misses,
            "evidence_stored": stored,
            "selected_obligations": sel_obl,
            "reused_obligations": reused_obl,
            "widened_reasons": sorted(str(r) for r in widened),
        })

    return {
        "extraction_wall_seconds": round(extraction_wall, 4),
        "selection_wall_seconds": round(selection_wall, 4),
        "proof_wall_seconds": round(proof_wall, 4),
        "total_wall_seconds": round(total_wall, 4),
        "peak_rss_kib": peak_rss_kib,
        "peak_rss_mb": round(peak_rss_kib / 1024.0, 2),
        "max_workers": max_workers,
        "evidence_hits": evidence_hits,
        "evidence_misses": evidence_misses,
        "evidence_stored": evidence_stored,
        "selected_obligations": selected_obligations,
        "reused_obligations": reused_obligations,
        "run_modes": run_modes,
        "widened_reasons": sorted(widened_reasons),
        "per_bundle": per_bundle,
    }


def _checked_profiles_of_bundle(bundle: dict[str, Any]) -> tuple[str, ...]:
    source_profiles = (bundle.get("source_mappings") or {}).get("profiles")
    if not isinstance(source_profiles, dict):
        return ()
    return tuple(sorted(
        pid for pid, p in source_profiles.items()
        if isinstance(p, dict) and p.get("status") in {"checked", "extracted"}
    ))


def _bundle_used_incremental_reuse(bundle: dict[str, Any]) -> bool:
    verdicts = bundle.get("verdicts") if isinstance(bundle.get("verdicts"), dict) else {}
    if any(isinstance(v, dict) and v.get("reused") is True for v in verdicts.values()):
        return True
    telem = bundle.get("cost_telemetry") if isinstance(bundle.get("cost_telemetry"), dict) else {}
    if telem.get("run_mode") == "incremental":
        return True
    cache = telem.get("cache") if isinstance(telem.get("cache"), dict) else {}
    if int(cache.get("hits") or 0) > 0:
        return True
    return False


def _match_coverage_target(cov_target: dict[str, Any], checked_targets_by_id: dict[str, dict[str, Any]]) -> dict[str, Any] | None:
    tid = cov_target["target_id"]
    if tid in checked_targets_by_id:
        return checked_targets_by_id[tid]
    def_hash = cov_target.get("def_hash")
    if def_hash:
        by_hash = [
            op for op in checked_targets_by_id.values()
            if (op.get("source_receipt") or {}).get("def_hash") == def_hash
        ]
        if len(by_hash) == 1:
            return by_hash[0]
    qname = cov_target.get("qualified_name")
    if qname:
        by_name = [op for op in checked_targets_by_id.values() if op.get("qualified_name") == qname]
        if len(by_name) == 1:
            return by_name[0]
    return None


def _build_replay_commands(
    *,
    declared_profiles: list[str],
    profile_matrix_norm: dict[str, Any] | None,
    bundle_paths: list[str | None],
    clean_bundle_paths: list[str | None],
    coverage_path: str | None,
    matrix_path: str | None,
    boundary_registry_path: str | None,
    boundary_report_path: str | None,
    evidence_store: Path | str | None,
    explicit_replay_commands: dict[str, str] | list[str] | None,
) -> dict[str, Any]:
    per_profile: dict[str, str] = {}
    if profile_matrix_norm is not None:
        for pid, pinfo in profile_matrix_norm["by_id"].items():
            if _is_nonempty_str(pinfo.get("replay_command")):
                per_profile[pid] = pinfo["replay_command"]
    if isinstance(explicit_replay_commands, dict):
        for pid, cmd in explicit_replay_commands.items():
            if _is_nonempty_str(cmd):
                per_profile[str(pid)] = str(cmd)

    bundle_cmds: list[str] = []
    for idx, bpath in enumerate(bundle_paths):
        parts = ["python3", "-m", "cpp_contracts", "replay", "--bundle", bpath or f"<replay-bundle-{idx}.json>"]
        if idx < len(clean_bundle_paths) and clean_bundle_paths[idx]:
            parts.extend(["--compare-bundle", clean_bundle_paths[idx]])
        if evidence_store is not None:
            parts.extend(["--evidence-store", str(evidence_store)])
        bundle_cmds.append(shlex.join(parts))

    gate_parts = [
        "python3", "-m", "cpp_contracts", "coverage-gate",
        "--coverage-manifest", coverage_path or "<coverage-manifest.json>",
    ]
    for idx, bpath in enumerate(bundle_paths):
        gate_parts.extend(["--replay-bundle", bpath or f"<replay-bundle-{idx}.json>"])
    for idx, cpath in enumerate(clean_bundle_paths):
        gate_parts.extend(["--clean-replay-bundle", cpath or f"<clean-replay-bundle-{idx}.json>"])
    if matrix_path:
        gate_parts.extend(["--profile-matrix", matrix_path])
    if boundary_registry_path:
        gate_parts.extend(["--boundary-registry", boundary_registry_path])
    if boundary_report_path:
        gate_parts.extend(["--boundary-report", boundary_report_path])
    if evidence_store is not None:
        gate_parts.extend(["--evidence-store", str(evidence_store)])

    extra_cmds = list(explicit_replay_commands) if isinstance(explicit_replay_commands, list) else []
    for pid in declared_profiles:
        if pid not in per_profile:
            per_profile[pid] = f"python3 -m cpp_contracts replay --bundle <{pid}-replay-bundle.json>"

    return {
        "gate": shlex.join(gate_parts),
        "profiles": per_profile,
        "bundles": bundle_cmds,
        "additional": extra_cmds,
    }


# ---------------------------------------------------------------------------
# Main Complete-Coverage CI Gate Evaluator
# ---------------------------------------------------------------------------


def evaluate_coverage_gate(
    *,
    coverage_manifest: dict[str, Any] | Path | str,
    replay_bundles: list[dict[str, Any] | Path | str] | tuple[dict[str, Any] | Path | str, ...] = (),
    clean_replay_bundles: list[dict[str, Any] | Path | str] | tuple[dict[str, Any] | Path | str, ...] = (),
    verification_reports: list[dict[str, Any] | Path | str] | tuple[dict[str, Any] | Path | str, ...] = (),
    profile_matrix: dict[str, Any] | Path | str | None = None,
    boundary_registry: dict[str, Any] | Path | str | None = None,
    boundary_report: dict[str, Any] | Path | str | None = None,
    evidence_store: Path | str | None = None,
    fresh_inputs: dict[str, Any] | Path | str | None = None,
    expected_strategy: str | None = None,
    expected_progress_premises: list[str] | tuple[str, ...] | None = None,
    require_clean_equivalence: bool = False,
    require_boundary_registry: bool = False,
    require_unconditional_proved: bool = False,
    claimed_verdict: str | None = None,
    allow_dirty: bool = False,
    repo_root: Path | str | None = None,
    validate_boundary_paths: bool = False,
    replay_commands: dict[str, str] | list[str] | None = None,
) -> dict[str, Any]:
    """Evaluate complete functional coverage, replay soundness, and boundary compliance.

    Fails closed on every completeness, proof, soundness, staleness, tampering,
    equivalence, or boundary violation. Never conflates annotation readiness
    with proof outcomes and never allows safety to discharge progress.
    """
    coverage_path = str(coverage_manifest) if isinstance(coverage_manifest, (str, Path)) else None
    matrix_path = str(profile_matrix) if isinstance(profile_matrix, (str, Path)) else None
    reg_path = str(boundary_registry) if isinstance(boundary_registry, (str, Path)) else None
    brep_path = str(boundary_report) if isinstance(boundary_report, (str, Path)) else None

    raw_coverage = _load_json_input(coverage_manifest, "coverage_manifest")
    cov = normalize_coverage_manifest(raw_coverage)

    matrix_norm = None
    if profile_matrix is not None:
        matrix_norm = normalize_profile_matrix(_load_json_input(profile_matrix, "profile_matrix"))

    bundle_paths: list[str | None] = []
    loaded_bundles: list[dict[str, Any]] = []
    for idx, item in enumerate(replay_bundles):
        bundle_paths.append(str(item) if isinstance(item, (str, Path)) else None)
        loaded_bundles.append(_load_replay_input(item, f"replay_bundles[{idx}]"))

    clean_paths: list[str | None] = []
    loaded_clean_bundles: list[dict[str, Any]] = []
    for idx, item in enumerate(clean_replay_bundles):
        clean_paths.append(str(item) if isinstance(item, (str, Path)) else None)
        loaded_clean_bundles.append(_load_replay_input(item, f"clean_replay_bundles[{idx}]"))

    loaded_verif_reports: list[dict[str, Any]] = [
        _load_json_input(item, f"verification_reports[{idx}]")
        for idx, item in enumerate(verification_reports)
    ]

    loaded_registry = (
        _load_json_input(boundary_registry, "boundary_registry")
        if boundary_registry is not None
        else None
    )
    loaded_boundary_report = (
        _load_json_input(boundary_report, "boundary_report")
        if boundary_report is not None
        else None
    )
    if loaded_boundary_report is not None and loaded_registry is None:
        raise CoverageGateError("boundary_report requires boundary_registry")
    loaded_fresh = (
        _load_json_input(fresh_inputs, "fresh_inputs")
        if fresh_inputs is not None
        else None
    )
    resolved_root = Path(repo_root).resolve() if repo_root is not None else None

    if evidence_store is not None:
        raw_store = Path(evidence_store)
        if raw_store.is_symlink():
            raise CoverageGateError(f"refusing symlinked evidence_store path: {raw_store}")

    # Align Rust workspace coverage short profile IDs (dev/release) with rust-dev/rust-release when declared
    target_profile_ids: set[str] = set()
    if matrix_norm is not None:
        target_profile_ids.update(matrix_norm["declared_profiles"])
    for b in loaded_bundles:
        sm_profiles = (b.get("source_mappings") or {}).get("profiles")
        if isinstance(sm_profiles, dict):
            target_profile_ids.update(sm_profiles.keys())
    cov = _remap_rust_coverage_profiles(cov, target_profile_ids)

    blockers: list[GateBlocker] = []

    # Determine full declared and required profile sets
    declared_profiles: list[str] = []
    for pid in (
        (matrix_norm["declared_profiles"] if matrix_norm else [])
        + cov["declared_profiles"]
        + [
            pid
            for b in loaded_bundles
            for pid in sorted(((b.get("source_mappings") or {}).get("profiles") or {}).keys())
        ]
    ):
        if pid not in declared_profiles:
            declared_profiles.append(pid)

    required_profiles: list[str] = (
        list(matrix_norm["required_profiles"])
        if matrix_norm is not None
        else list(declared_profiles)
    )
    # Any declared profile in coverage/bundles is also required for whole-project completeness
    for pid in declared_profiles:
        if pid not in required_profiles:
            required_profiles.append(pid)

    language = (
        (matrix_norm["language"] if matrix_norm and matrix_norm["language"] else None)
        or cov["language"]
        or next((b.get("language") for b in loaded_bundles if b.get("language")), "cpp")
    )

    # 1. Coverage manifest checks: unexamined profiles, unobserved source files, pending annotations, diagnostics
    if cov["status"] != "passed":
        has_tool_diag = any(
            isinstance(d, dict) and d.get("code") == "tool-error"
            for d in cov["diagnostics"]
        )
        blockers.append(GateBlocker(
            code="coverage-policy-tool-error" if has_tool_diag else "coverage-policy-failed",
            severity="error" if has_tool_diag else "incomplete",
            exit_class=2 if has_tool_diag else 1,
            message=f"coverage manifest status is {cov['status']!r} (diagnostics={len(cov['diagnostics'])})",
        ))
    for diag in cov["diagnostics"]:
        if isinstance(diag, dict):
            dcode = str(diag.get("code") or "coverage-diagnostic")
            is_tool = dcode == "tool-error"
            blockers.append(GateBlocker(
                code=f"coverage-{dcode}",
                severity="error" if is_tool else "incomplete",
                exit_class=2 if is_tool else 1,
                profile_id=diag.get("profile_id"),
                target_id=diag.get("target_id"),
                message=str(diag.get("message") or f"coverage diagnostic: {dcode}"),
            ))

    unobserved_by_profile: dict[str, list[str]] = {}
    all_unobserved: list[dict[str, str]] = []
    for pid in declared_profiles:
        cp = cov["profiles"].get(pid)
        if cp is None or not cp["examined"]:
            blockers.append(GateBlocker(
                code="unexamined-coverage-profile",
                severity="incomplete",
                exit_class=1,
                profile_id=pid,
                message=f"profile {pid!r} is missing or unexamined in coverage manifest",
            ))
            unobserved_by_profile[pid] = []
        else:
            if not cp["unobserved_recorded"]:
                blockers.append(GateBlocker(
                    code="unobserved-source-files-unrecorded",
                    severity="incomplete",
                    exit_class=1,
                    profile_id=pid,
                    message=f"profile {pid!r} does not record unobserved_source_files",
                ))
            unobs = sorted(set(cp["unobserved_source_files"]))
            unobserved_by_profile[pid] = unobs
            for fname in unobs:
                all_unobserved.append({"profile_id": pid, "file": fname})
                blockers.append(GateBlocker(
                    code="unobserved-source-file",
                    severity="incomplete",
                    exit_class=1,
                    profile_id=pid,
                    message=f"profile {pid!r} has unobserved in-scope source file: {fname}",
                ))

    if cov["pending_count"] > 0:
        blockers.append(GateBlocker(
            code="pending-annotations",
            severity="incomplete",
            exit_class=1,
            message=f"coverage manifest has {cov['pending_count']} pending annotation(s); whole-project completeness requires pending == 0",
        ))

    if cov["kind"] == "annotation-coverage":
        ann_comp = cov.get("annotation_completeness")
        if ann_comp is not None and ann_comp != "complete-in-inventoried-inputs":
            blockers.append(GateBlocker(
                code="incomplete-annotation-completeness",
                severity="incomplete",
                exit_class=1,
                message=(
                    f"annotation-coverage annotation_completeness is {ann_comp!r}; "
                    "whole-project completeness requires 'complete-in-inventoried-inputs'"
                ),
            ))
        wls = cov.get("whole_library_status")
        if wls is not None:
            wls_low = str(wls).strip().lower()
            if not wls_low or any(
                tok in wls_low for tok in ("unexamined", "incomplete", "partial", "scoped", "unknown")
            ):
                blockers.append(GateBlocker(
                    code="incomplete-whole-library-status",
                    severity="incomplete",
                    exit_class=1,
                    message=(
                        f"annotation-coverage whole_library_status={wls!r} does not "
                        "establish whole-project scope"
                    ),
                ))

    # 2. Replay bundle verification (#186)
    if not loaded_bundles:
        if loaded_verif_reports:
            blockers.append(GateBlocker(
                code="unreplayed-proof",
                severity="incomplete",
                exit_class=1,
                message="verification reports were supplied without verified replay bundles; unreplayed proofs cannot establish completeness",
            ))
        else:
            blockers.append(GateBlocker(
                code="missing-replay-bundle",
                severity="incomplete",
                exit_class=1,
                message="no verification replay bundles supplied",
            ))

    replay_results: list[dict[str, Any]] = []
    checked_profile_bundles: dict[str, int] = {}
    checked_profile_configs: dict[str, str | None] = {}
    operations_by_pt: dict[str, dict[str, Any]] = {}
    operations_by_profile: dict[str, dict[str, dict[str, Any]]] = {pid: {} for pid in declared_profiles}
    all_external_assumptions: set[str] = set()
    all_trusted_components: set[str] = set()
    all_progress_premises: set[str] = set()
    incomplete_closures_by_profile: dict[str, list[str]] = {pid: [] for pid in declared_profiles}
    unchecked_helpers_by_profile: dict[str, list[dict[str, Any]]] = {pid: [] for pid in declared_profiles}
    any_incremental_reuse = False

    for b_idx, bundle in enumerate(loaded_bundles):
        if _bundle_used_incremental_reuse(bundle):
            any_incremental_reuse = True

        # Check expected profile configs from matrix for the checked profiles in this bundle
        checked_pids = _checked_profiles_of_bundle(bundle)
        bundle_expected_cfgs = None
        if matrix_norm is not None and checked_pids:
            cfg_map: dict[str, Any] = {}
            for pid in checked_pids:
                mp = matrix_norm["by_id"].get(pid)
                if mp is not None and mp["configuration_fingerprint"] is not None:
                    cfg_map[pid] = mp["configuration_fingerprint"]
            if cfg_map:
                bundle_expected_cfgs = cfg_map

        rep = verify_replay_bundle(
            bundle,
            fresh_inputs=loaded_fresh,
            evidence_store=evidence_store,
            expected_strategy=expected_strategy,
            expected_proof_scope="full",
            expected_profile_configs=bundle_expected_cfgs,
            expected_progress_premises=expected_progress_premises,
        )
        replay_results.append({
            "index": b_idx,
            "path": bundle_paths[b_idx],
            "status": rep["status"],
            "strategy": rep.get("strategy"),
            "proof_scope": rep.get("proof_scope"),
            "bundle_sha256": rep.get("bundle_sha256"),
            "checked_profiles": list(checked_pids),
            "integrity": rep["integrity"],
            "source_correspondence": rep["source_correspondence"],
            "model_proof_validity": rep["model_proof_validity"],
        })

        if rep["integrity"]["status"] == "failed":
            for err in rep["integrity"]["errors"]:
                blockers.append(GateBlocker(
                    code="tampered-replay-bundle",
                    severity="error",
                    exit_class=2,
                    message=f"replay_bundles[{b_idx}]: {err}",
                ))
            continue

        if bundle.get("proof_scope") != "full":
            blockers.append(GateBlocker(
                code="non-full-proof-scope",
                severity="incomplete",
                exit_class=1,
                message=f"replay_bundles[{b_idx}] has proof_scope={bundle.get('proof_scope')!r}; whole-project gate requires 'full'",
            ))

        b_prog = bundle.get("progress")
        has_bundle_prog_mismatch = any(
            "discharged_by_safety" in mm.lower()
            for mm in rep["source_correspondence"].get("mismatches", ())
        )
        if not isinstance(b_prog, dict) or b_prog.get("discharged_by_safety") is not False:
            if not has_bundle_prog_mismatch:
                blockers.append(GateBlocker(
                    code="progress-discharged-by-safety",
                    severity="error",
                    exit_class=1,
                    message=f"replay_bundles[{b_idx}] illegally sets progress.discharged_by_safety != False",
                ))
        else:
            for p in b_prog.get("premises") or ():
                if _is_nonempty_str(p):
                    all_progress_premises.add(p.strip())

        for mm in rep["source_correspondence"].get("mismatches", ()):
            low = mm.lower()
            if "discharged_by_safety" in low:
                bcode = "progress-discharged-by-safety"
                bexit = 1
            elif "cross-configuration" in low or "configuration_fingerprint" in low:
                bcode = "cross-profile-configuration-mismatch"
                bexit = 1
            elif "drifted" in low or "mismatch" in low:
                bcode = "stale-or-drifted-source-correspondence"
                bexit = 1
            else:
                bcode = "source-correspondence-failure"
                bexit = 1
            blockers.append(GateBlocker(
                code=bcode,
                severity="error",
                exit_class=bexit,
                message=f"replay_bundles[{b_idx}]: {mm}",
            ))

        for perr in rep["model_proof_validity"].get("errors", ()):
            low = perr.lower()
            is_corrupt_store = any(
                tok in low for tok in ("tamper", "corrupt", "symlink", "digest mismatch", "malformed json")
            )
            if "evidence store" in low and ("cross-" in low or "mismatch" in low or "differs" in low or "missing" in low):
                bcode = "tampered-evidence-store" if is_corrupt_store else "stale-or-cross-profile-evidence"
                bexit = 2 if is_corrupt_store else 1
            elif "report_status 'proved' is invalid" in low or "must be 'conditional', not 'proved'" in low:
                bcode = "illegal-unconditional-proved-claim"
                bexit = 1
            elif is_corrupt_store:
                bcode = "corrupt-proof-evidence"
                bexit = 2
            else:
                bcode = "proof-validity-error"
                bexit = 1
            blockers.append(GateBlocker(
                code=bcode,
                severity="error",
                exit_class=bexit,
                message=f"replay_bundles[{b_idx}]: {perr}",
            ))

        # Collect assumptions & trusted components
        b_assump = bundle.get("assumptions") if isinstance(bundle.get("assumptions"), dict) else {}
        for comp in b_assump.get("trusted_components") or ():
            if _is_nonempty_str(comp):
                all_trusted_components.add(comp.strip())
        for a in b_assump.get("external_assumptions") or ():
            if _is_nonempty_str(a):
                all_external_assumptions.add(a.strip())

        # Register checked profiles & operations
        source_profiles = (bundle.get("source_mappings") or {}).get("profiles") or {}
        verdicts = bundle.get("verdicts") or {}
        dep_profiles = (bundle.get("dependency_edges") or {}).get("profiles") or {}

        for pid in checked_pids:
            if pid in checked_profile_bundles:
                blockers.append(GateBlocker(
                    code="duplicate-checked-profile",
                    severity="error",
                    exit_class=1,
                    profile_id=pid,
                    message=f"profile {pid!r} is checked in multiple replay bundles ({checked_profile_bundles[pid]} and {b_idx})",
                ))
                continue
            checked_profile_bundles[pid] = b_idx
            sp = source_profiles.get(pid) or {}
            checked_profile_configs[pid] = sp.get("configuration_fingerprint")
            operations_by_profile.setdefault(pid, {})
            incomplete_closures_by_profile.setdefault(pid, [])
            unchecked_helpers_by_profile.setdefault(pid, [])

            # Validate dependency closure completeness and internal callee coverage
            dp = dep_profiles.get(pid)
            if isinstance(dp, dict):
                if dp.get("graph_complete") is False:
                    incomplete_closures_by_profile[pid].append("graph_complete=False")
                    blockers.append(GateBlocker(
                        code="unchecked-reachable-helper",
                        severity="incomplete",
                        exit_class=1,
                        profile_id=pid,
                        message=f"profile {pid!r} has an incomplete dependency graph closure",
                    ))
                for ucallee in dp.get("unknown_callees") or ():
                    incomplete_closures_by_profile[pid].append(f"unknown_callee:{ucallee}")
                    unchecked_helpers_by_profile[pid].append({"target_id": str(ucallee), "reason": "unknown-callee"})
                    blockers.append(GateBlocker(
                        code="unchecked-reachable-helper",
                        severity="incomplete",
                        exit_class=1,
                        profile_id=pid,
                        target_id=str(ucallee),
                        message=f"profile {pid!r} has unknown reachable callee: {ucallee}",
                    ))
                for m_edge in dp.get("missing_dependency_edges") or ():
                    incomplete_closures_by_profile[pid].append(f"missing_edge:{m_edge}")
                    blockers.append(GateBlocker(
                        code="unchecked-reachable-helper",
                        severity="incomplete",
                        exit_class=1,
                        profile_id=pid,
                        message=f"profile {pid!r} has missing dependency edge: {m_edge}",
                    ))
                for inc_u in dp.get("incomplete_units") or ():
                    incomplete_closures_by_profile[pid].append(f"incomplete_unit:{inc_u}")
                    blockers.append(GateBlocker(
                        code="unchecked-reachable-helper",
                        severity="incomplete",
                        exit_class=1,
                        profile_id=pid,
                        target_id=str(inc_u),
                        message=f"profile {pid!r} has incomplete dependency closure for unit {inc_u}",
                    ))

            targets_map = sp.get("targets") if isinstance(sp.get("targets"), dict) else {}
            for tid, b_t in sorted(targets_map.items()):
                pt_key = f"{pid}={tid}"
                v = verdicts.get(pt_key)
                if not isinstance(v, dict):
                    continue
                fn_assumptions = sorted(set(str(a) for a in (v.get("assumptions") or ()) if _is_nonempty_str(a)))
                fn_premises = sorted(set(str(p) for p in (v.get("progress_premises") or ()) if _is_nonempty_str(p)))
                all_external_assumptions.update(fn_assumptions)
                all_progress_premises.update(fn_premises)
                op_rec = {
                    "profile_id": pid,
                    "target_id": tid,
                    "qualified_name": v.get("qualified_name") or b_t.get("qualified_name") or tid,
                    "source": b_t.get("source"),
                    "source_receipt": b_t.get("source_receipt"),
                    "source_fingerprint": b_t.get("source_fingerprint"),
                    "dependency_fingerprint": b_t.get("dependency_fingerprint"),
                    "annotation_status": v.get("annotation_status"),
                    "outcome": v.get("outcome"),
                    "reason": v.get("reason"),
                    "reused": bool(v.get("reused", False)),
                    "cache_status": v.get("cache_status", "fresh"),
                    "proof_input_key": v.get("proof_input_key"),
                    "theorem_digest": v.get("theorem_digest"),
                    "assumptions": fn_assumptions,
                    "progress_premises": fn_premises,
                    "matched_boundaries": [],
                }
                operations_by_pt[pt_key] = op_rec
                operations_by_profile[pid][tid] = op_rec

            # Check every forward internal dependency edge in this profile
            if isinstance(dp, dict) and isinstance(dp.get("forward"), dict):
                for caller_id, edges in sorted(dp["forward"].items()):
                    if not isinstance(edges, list):
                        continue
                    for edge in edges:
                        if not isinstance(edge, dict):
                            continue
                        if edge.get("kind") != "internal":
                            continue
                        callee_id = edge.get("target_id")
                        if edge.get("used_as_axiom") is True:
                            blockers.append(GateBlocker(
                                code="internal-callee-used-as-axiom",
                                severity="error",
                                exit_class=1,
                                profile_id=pid,
                                target_id=str(callee_id or caller_id),
                                message=f"profile {pid!r}: internal callee {callee_id!r} of {caller_id!r} cannot be used as an axiom",
                            ))
                        if not _is_nonempty_str(callee_id) or callee_id not in operations_by_profile[pid]:
                            unchecked_helpers_by_profile[pid].append({
                                "target_id": str(callee_id),
                                "caller": caller_id,
                                "reason": "internal-callee-not-checked",
                            })
                            blockers.append(GateBlocker(
                                code="unchecked-reachable-helper",
                                severity="incomplete",
                                exit_class=1,
                                profile_id=pid,
                                target_id=str(callee_id),
                                message=(
                                    f"profile {pid!r}: reachable internal helper {callee_id!r} "
                                    f"(called by {caller_id!r}) is missing from checked proof verdicts"
                                ),
                            ))

    # 3. Clean-vs-incremental equivalence verification (#186)
    equivalence_comparisons: list[dict[str, Any]] = []
    equivalence_required = bool(require_clean_equivalence or any_incremental_reuse or loaded_clean_bundles)
    all_clean_valid = True
    if loaded_clean_bundles:
        # Independently validate EVERY clean reference bundle is genuinely clean AND valid
        clean_valid_by_idx: dict[int, bool] = {}
        clean_by_profiles: dict[tuple[str, ...], list[tuple[int, dict[str, Any]]]] = {}
        for c_idx, c_bundle in enumerate(loaded_clean_bundles):
            ckey = _checked_profiles_of_bundle(c_bundle)
            clean_by_profiles.setdefault(ckey, []).append((c_idx, c_bundle))
            c_ok = True

            if _bundle_used_incremental_reuse(c_bundle):
                c_ok = False
                blockers.append(GateBlocker(
                    code="non-clean-reference-bundle",
                    severity="error",
                    exit_class=1,
                    message=(
                        f"clean_replay_bundles[{c_idx}] exhibits incremental reuse "
                        "(reused=True, run_mode='incremental', or cache.hits > 0) and cannot serve as a clean reference"
                    ),
                ))

            c_expected_cfgs = None
            if matrix_norm is not None and ckey:
                c_cfg_map = {
                    pid: matrix_norm["by_id"][pid]["configuration_fingerprint"]
                    for pid in ckey
                    if pid in matrix_norm["by_id"] and matrix_norm["by_id"][pid]["configuration_fingerprint"] is not None
                }
                if c_cfg_map:
                    c_expected_cfgs = c_cfg_map

            c_rep = verify_replay_bundle(
                c_bundle,
                fresh_inputs=loaded_fresh,
                evidence_store=None,
                expected_strategy=expected_strategy,
                expected_proof_scope="full",
                expected_profile_configs=c_expected_cfgs,
                expected_progress_premises=expected_progress_premises,
            )
            if c_rep["integrity"]["status"] == "failed":
                c_ok = False
                for err in c_rep["integrity"]["errors"]:
                    blockers.append(GateBlocker(
                        code="tampered-clean-replay-bundle",
                        severity="error",
                        exit_class=2,
                        message=f"clean_replay_bundles[{c_idx}]: {err}",
                    ))
            else:
                if c_bundle.get("proof_scope") != "full":
                    c_ok = False
                    blockers.append(GateBlocker(
                        code="invalid-clean-replay-bundle",
                        severity="error",
                        exit_class=1,
                        message=f"clean_replay_bundles[{c_idx}] has proof_scope={c_bundle.get('proof_scope')!r}; requires 'full'",
                    ))
                c_sm = c_bundle.get("source_mappings") if isinstance(c_bundle.get("source_mappings"), dict) else {}
                if c_sm.get("source_dirty") is True and not allow_dirty:
                    c_ok = False
                    blockers.append(GateBlocker(
                        code="dirty-clean-replay-bundle",
                        severity="error",
                        exit_class=1,
                        message=f"clean_replay_bundles[{c_idx}] has source_dirty=True",
                    ))
                c_prog = c_bundle.get("progress")
                c_has_prog_mm = any(
                    "discharged_by_safety" in mm.lower()
                    for mm in c_rep["source_correspondence"].get("mismatches", ())
                )
                if not isinstance(c_prog, dict) or c_prog.get("discharged_by_safety") is not False:
                    c_ok = False
                    if not c_has_prog_mm:
                        blockers.append(GateBlocker(
                            code="progress-discharged-by-safety",
                            severity="error",
                            exit_class=1,
                            message=f"clean_replay_bundles[{c_idx}] illegally sets progress.discharged_by_safety != False",
                        ))
                for mm in c_rep["source_correspondence"].get("mismatches", ()):
                    c_ok = False
                    low = mm.lower()
                    bcode = (
                        "progress-discharged-by-safety"
                        if "discharged_by_safety" in low
                        else "invalid-clean-replay-bundle"
                    )
                    blockers.append(GateBlocker(
                        code=bcode,
                        severity="error",
                        exit_class=1,
                        message=f"clean_replay_bundles[{c_idx}]: {mm}",
                    ))
                for perr in c_rep["model_proof_validity"].get("errors", ()):
                    c_ok = False
                    blockers.append(GateBlocker(
                        code="invalid-clean-replay-bundle",
                        severity="error",
                        exit_class=1,
                        message=f"clean_replay_bundles[{c_idx}]: {perr}",
                    ))

            clean_valid_by_idx[c_idx] = c_ok
            if not c_ok:
                all_clean_valid = False

        matched_clean_indices: set[int] = set()
        for b_idx, bundle in enumerate(loaded_bundles):
            bkey = _checked_profiles_of_bundle(bundle)
            candidates = [pair for pair in clean_by_profiles.get(bkey, ()) if pair[0] not in matched_clean_indices]
            if not candidates:
                blockers.append(GateBlocker(
                    code="unverified-clean-incremental-equivalence",
                    severity="error",
                    exit_class=1,
                    message=(
                        f"replay_bundles[{b_idx}] (profiles={list(bkey)}) has no matching "
                        "clean reference replay bundle for equivalence verification"
                    ),
                ))
                continue
            c_idx, clean_bundle = candidates[0]
            matched_clean_indices.add(c_idx)
            if not clean_valid_by_idx.get(c_idx, False):
                equivalence_comparisons.append({
                    "bundle_index": b_idx,
                    "clean_index": c_idx,
                    "profiles": list(bkey),
                    "equivalent": False,
                    "status": "invalid-clean-reference",
                    "discrepancies": ["clean reference replay bundle failed independent validation"],
                })
                continue
            try:
                eq = compare_clean_and_incremental(clean_bundle, bundle)
            except ReplayError as exc:
                all_clean_valid = False
                blockers.append(GateBlocker(
                    code="tampered-clean-replay-bundle",
                    severity="error",
                    exit_class=2,
                    message=f"clean_replay_bundles[{c_idx}] failed integrity check: {exc}",
                ))
                continue
            equivalence_comparisons.append({
                "bundle_index": b_idx,
                "clean_index": c_idx,
                "profiles": list(bkey),
                **eq,
            })
            if not eq["equivalent"]:
                for disc in eq["discrepancies"]:
                    blockers.append(GateBlocker(
                        code="clean-incremental-disagreement",
                        severity="error",
                        exit_class=1,
                        message=f"clean-vs-incremental disagreement (bundle {b_idx} vs clean {c_idx}): {disc}",
                    ))
        for c_idx in range(len(loaded_clean_bundles)):
            if c_idx not in matched_clean_indices:
                all_clean_valid = False
                blockers.append(GateBlocker(
                    code="unmatched-clean-replay-bundle",
                    severity="error",
                    exit_class=1,
                    message=f"clean_replay_bundles[{c_idx}] did not match any incremental replay bundle",
                ))
    elif equivalence_required:
        blockers.append(GateBlocker(
            code="unverified-clean-incremental-equivalence",
            severity="incomplete",
            exit_class=1,
            message=(
                "incremental reuse detected or clean-vs-incremental equivalence required, "
                "but no clean reference replay bundle was supplied"
            ),
        ))

    # 4. Cross-manifest source_revision, source_dirty, and verification_reports consistency
    revisions: list[str] = []
    source_dirty: bool | None = None

    def _record_rev_dirty(rev: Any, dirty: Any) -> None:
        nonlocal source_dirty
        if _is_nonempty_str(rev) and rev.strip() not in revisions:
            revisions.append(rev.strip())
        if dirty is True:
            source_dirty = True
        elif dirty is False and source_dirty is None:
            source_dirty = False

    _record_rev_dirty(cov.get("source_revision"), cov.get("source_dirty"))
    if matrix_norm is not None:
        _record_rev_dirty(matrix_norm.get("source_revision"), None)
    for b in loaded_bundles:
        sm = b.get("source_mappings") if isinstance(b.get("source_mappings"), dict) else {}
        _record_rev_dirty(sm.get("source_revision"), sm.get("source_dirty"))
    for cb in loaded_clean_bundles:
        sm = cb.get("source_mappings") if isinstance(cb.get("source_mappings"), dict) else {}
        _record_rev_dirty(sm.get("source_revision"), sm.get("source_dirty"))
    for vr in loaded_verif_reports:
        _record_rev_dirty(vr.get("source_revision"), vr.get("source_dirty"))
        prog = vr.get("progress")
        if isinstance(prog, dict) and (
            prog.get("discharged_by_safety") is True or prog.get("discharged_by_safety_suite") is True
        ):
            blockers.append(GateBlocker(
                code="progress-discharged-by-safety",
                severity="error",
                exit_class=1,
                message="verification_report illegally claims safety discharges progress",
            ))
        if vr.get("status") == "tool-error":
            blockers.append(GateBlocker(
                code="verification-report-tool-error",
                severity="error",
                exit_class=2,
                message="verification_report status is 'tool-error'",
            ))
        for prof in vr.get("profiles") or ():
            if not isinstance(prof, dict):
                continue
            pid = prof.get("id")
            if prof.get("status") == "tool-error":
                blockers.append(GateBlocker(
                    code="verification-profile-tool-error",
                    severity="error",
                    exit_class=2,
                    profile_id=pid,
                    message=f"verification_report profile {pid!r} status is 'tool-error'",
                ))
            for fn in prof.get("functions") or ():
                if not isinstance(fn, dict):
                    continue
                tid = fn.get("target_id")
                pt_key = f"{pid}={tid}"
                if pt_key in operations_by_pt:
                    if operations_by_pt[pt_key]["outcome"] != fn.get("outcome"):
                        blockers.append(GateBlocker(
                            code="verification-replay-mismatch",
                            severity="error",
                            exit_class=1,
                            profile_id=pid,
                            target_id=tid,
                            message=(
                                f"{pt_key}: verification_report outcome {fn.get('outcome')!r} "
                                f"differs from replay bundle outcome {operations_by_pt[pt_key]['outcome']!r}"
                            ),
                        ))
                elif loaded_bundles and prof.get("status") == "checked":
                    blockers.append(GateBlocker(
                        code="unreplayed-proof",
                        severity="incomplete",
                        exit_class=1,
                        profile_id=pid,
                        target_id=tid,
                        message=f"{pt_key}: target present in verification_report is absent from verified replay bundles",
                    ))

    if len(revisions) > 1:
        blockers.append(GateBlocker(
            code="source-revision-mismatch",
            severity="error",
            exit_class=1,
            message=f"manifests disagree on source_revision: {', '.join(revisions)}",
        ))
    if source_dirty is True and not allow_dirty:
        blockers.append(GateBlocker(
            code="dirty-source-tree",
            severity="incomplete",
            exit_class=1,
            message="source_dirty=True blocks a whole-project complete CI verdict",
        ))

    # 5. Profile completeness & coverage-vs-proof target / helper / freshness join
    unexamined_profiles: list[str] = []
    examined_profiles: list[str] = []
    total_reachable_helpers = 0
    checked_reachable_helpers = 0

    for pid in declared_profiles:
        cov_p = cov["profiles"].get(pid)
        cov_ok = bool(cov_p and cov_p["examined"])
        proof_ok = pid in checked_profile_bundles
        if cov_ok and proof_ok:
            examined_profiles.append(pid)
        else:
            unexamined_profiles.append(pid)
            if not proof_ok:
                blockers.append(GateBlocker(
                    code="unexamined-proof-profile",
                    severity="incomplete",
                    exit_class=1,
                    profile_id=pid,
                    message=f"required profile {pid!r} is missing or unexamined in proof replay bundles",
                ))

        if cov_ok and proof_ok:
            checked_map = operations_by_profile.get(pid, {})
            for cov_tid, cov_t in sorted(cov_p["targets"].items()):
                if cov_t.get("lowering_error"):
                    blockers.append(GateBlocker(
                        code="reachable-definition-lowering-error",
                        severity="incomplete",
                        exit_class=1,
                        profile_id=pid,
                        target_id=cov_tid,
                        message=(
                            f"profile {pid!r}: reachable definition {cov_t['qualified_name']!r} ({cov_tid}) "
                            f"has lowering_error: {cov_t['lowering_error']}"
                        ),
                    ))
                matched_op = _match_coverage_target(cov_t, checked_map)
                is_helper = bool(cov_t.get("is_helper"))
                if is_helper:
                    total_reachable_helpers += 1
                if matched_op is None:
                    if is_helper:
                        unchecked_helpers_by_profile[pid].append({
                            "target_id": cov_tid,
                            "qualified_name": cov_t["qualified_name"],
                            "reason": "reachable-helper-not-verified",
                        })
                        blockers.append(GateBlocker(
                            code="unchecked-reachable-helper",
                            severity="incomplete",
                            exit_class=1,
                            profile_id=pid,
                            target_id=cov_tid,
                            message=(
                                f"profile {pid!r}: reachable helper {cov_t['qualified_name']!r} ({cov_tid}) "
                                "is missing from verified proof verdicts"
                            ),
                        ))
                    else:
                        blockers.append(GateBlocker(
                            code="unchecked-covered-target",
                            severity="incomplete",
                            exit_class=1,
                            profile_id=pid,
                            target_id=cov_tid,
                            message=(
                                f"profile {pid!r}: covered operation {cov_t['qualified_name']!r} ({cov_tid}) "
                                "is missing from verified proof verdicts"
                            ),
                        ))
                    continue

                if is_helper:
                    checked_reachable_helpers += 1

                # Freshness check between coverage manifest and replay bundle
                for fp_field in ("source_fingerprint", "dependency_fingerprint"):
                    cov_fp = cov_t.get(fp_field)
                    rep_fp = matched_op.get(fp_field)
                    if _is_hex64(cov_fp) and _is_hex64(rep_fp) and cov_fp != rep_fp:
                        blockers.append(GateBlocker(
                            code="stale-proof-evidence",
                            severity="error",
                            exit_class=1,
                            profile_id=pid,
                            target_id=matched_op["target_id"],
                            message=(
                                f"profile {pid!r} target {matched_op['qualified_name']!r}: "
                                f"coverage {fp_field} differs from replay bundle {fp_field} (stale proof)"
                            ),
                        ))

                # Explicit reachable_helpers / dependencies declared on coverage rows
                for helper in cov_t.get("reachable_helpers") or ():
                    total_reachable_helpers += 1
                    h_id = helper["target_id"] if isinstance(helper, dict) else str(helper)
                    if h_id not in checked_map:
                        unchecked_helpers_by_profile[pid].append({
                            "target_id": h_id,
                            "caller": cov_tid,
                            "reason": "declared-reachable-helper-not-verified",
                        })
                        blockers.append(GateBlocker(
                            code="unchecked-reachable-helper",
                            severity="incomplete",
                            exit_class=1,
                            profile_id=pid,
                            target_id=h_id,
                            message=(
                                f"profile {pid!r}: reachable helper {h_id!r} of {cov_t['qualified_name']!r} "
                                "is not verified"
                            ),
                        ))
                    else:
                        checked_reachable_helpers += 1

                for dep in cov_t.get("dependencies") or ():
                    if isinstance(dep, dict) and dep.get("kind") == "internal":
                        d_id = dep.get("target_id")
                        if dep.get("used_as_axiom") is True:
                            blockers.append(GateBlocker(
                                code="internal-callee-used-as-axiom",
                                severity="error",
                                exit_class=1,
                                profile_id=pid,
                                target_id=str(d_id),
                                message=f"profile {pid!r}: internal dependency {d_id!r} cannot be used as an axiom",
                            ))
                        if not _is_nonempty_str(d_id) or d_id not in checked_map:
                            unchecked_helpers_by_profile[pid].append({
                                "target_id": str(d_id),
                                "caller": cov_tid,
                                "reason": "internal-dependency-not-verified",
                            })
                            blockers.append(GateBlocker(
                                code="unchecked-reachable-helper",
                                severity="incomplete",
                                exit_class=1,
                                profile_id=pid,
                                target_id=str(d_id),
                                message=(
                                    f"profile {pid!r}: internal helper {d_id!r} required by "
                                    f"{cov_t['qualified_name']!r} is missing from verified proof verdicts"
                                ),
                            ))

    # 6. Boundary registry enforcement (#219)
    operations_list = sorted(
        operations_by_pt.values(),
        key=lambda op: (op["profile_id"], op["qualified_name"], op["target_id"]),
    )
    boundary_summary = None
    accounted_unsupported_pts: set[str] = set()
    active_structured_assumptions: list[dict[str, Any]] = []

    if require_boundary_registry and loaded_registry is None:
        blockers.append(GateBlocker(
            code="missing-boundary-registry",
            severity="error",
            exit_class=1,
            message="boundary_registry is required by policy but was not provided",
        ))

    if loaded_registry is not None:
        boundary_summary, b_blockers, matched_by_pt, accounted_unsupported_pts = evaluate_boundary_policy(
            loaded_registry,
            loaded_boundary_report,
            operations=operations_list,
            repo_root=resolved_root,
            validate_registry_paths=validate_boundary_paths,
        )
        blockers.extend(b_blockers)
        active_structured_assumptions.extend(boundary_summary.get("active_structured_assumptions", ()))
        for item in active_structured_assumptions:
            if _is_nonempty_str(item.get("id")):
                all_external_assumptions.add(item["id"])
        for p in boundary_summary.get("progress_premises", ()):
            all_progress_premises.add(p)
        for op in operations_list:
            pt_key = f"{op['profile_id']}={op['target_id']}"
            op["matched_boundaries"] = matched_by_pt.get(pt_key, [])

    # 7. Strict per-operation outcome and annotation enforcement
    outcome_totals = {o: 0 for o in OUTCOMES}
    annotation_totals = {"ready": 0, "pending": 0}

    if not operations_list:
        blockers.append(GateBlocker(
            code="empty-verification-scope",
            severity="incomplete",
            exit_class=1,
            message="no verified operations recorded across profiles",
        ))

    for op in operations_list:
        pid = op["profile_id"]
        tid = op["target_id"]
        pt_key = f"{pid}={tid}"
        ann = op.get("annotation_status")
        out = op.get("outcome")

        if ann in ANNOTATION_STATUSES:
            annotation_totals[ann] += 1
        if ann == "pending":
            blockers.append(GateBlocker(
                code="pending-annotations",
                severity="incomplete",
                exit_class=1,
                profile_id=pid,
                target_id=tid,
                message=f"{pid}: operation {op['qualified_name']!r} still has pending annotation",
            ))

        if out in OUTCOME_SET:
            outcome_totals[out] += 1
        else:
            blockers.append(GateBlocker(
                code="invalid-outcome",
                severity="error",
                exit_class=2,
                profile_id=pid,
                target_id=tid,
                message=f"{pid}: operation {op['qualified_name']!r} has unknown outcome {out!r}",
            ))
            continue

        if out == "tool-error":
            blockers.append(GateBlocker(
                code="target-tool-error",
                severity="error",
                exit_class=2,
                profile_id=pid,
                target_id=tid,
                message=f"{pid}: operation {op['qualified_name']!r} ended in tool-error ({op.get('reason') or 'checker error'})",
            ))
        elif out == "violated":
            blockers.append(GateBlocker(
                code="target-violated",
                severity="error",
                exit_class=1,
                profile_id=pid,
                target_id=tid,
                message=f"{pid}: operation {op['qualified_name']!r} violated its contract ({op.get('reason') or 'counterexample'})",
            ))
        elif out == "unproved":
            blockers.append(GateBlocker(
                code="target-unproved",
                severity="incomplete",
                exit_class=1,
                profile_id=pid,
                target_id=tid,
                message=f"{pid}: operation {op['qualified_name']!r} is unproved ({op.get('reason') or 'not proved'})",
            ))
        elif out == "unsupported":
            if pt_key not in accounted_unsupported_pts:
                blockers.append(GateBlocker(
                    code="target-unsupported-outside-boundary",
                    severity="incomplete",
                    exit_class=1,
                    profile_id=pid,
                    target_id=tid,
                    message=(
                        f"{pid}: operation {op['qualified_name']!r} is unsupported outside "
                        f"any cataloged boundary ({op.get('reason') or 'unsupported'})"
                    ),
                ))
        elif out == "conditional":
            if not op["assumptions"] and not op["progress_premises"]:
                blockers.append(GateBlocker(
                    code="conditional-missing-assumptions",
                    severity="error",
                    exit_class=1,
                    profile_id=pid,
                    target_id=tid,
                    message=f"{pid}: conditional operation {op['qualified_name']!r} must retain explicit assumptions or premises",
                ))
        elif out == "proved":
            if op["assumptions"]:
                blockers.append(GateBlocker(
                    code="illegal-unconditional-proved-claim",
                    severity="error",
                    exit_class=1,
                    profile_id=pid,
                    target_id=tid,
                    message=f"{pid}: operation {op['qualified_name']!r} cannot claim 'proved' with active assumptions {op['assumptions']}",
                ))

    # Surface Rust workspace reachable external boundaries (graph.boundaries / reachable_boundaries > 0)
    any_reachable_external_boundaries = False
    compliant_boundary_ids = (
        {b["id"] for b in boundary_summary["boundaries"] if b.get("compliant") is True}
        if boundary_summary is not None
        else set()
    )
    for pid in declared_profiles:
        cov_p = cov["profiles"].get(pid)
        if not cov_p:
            continue
        ext_bounds = list(cov_p.get("reachable_external_boundaries") or ())
        rb_count = int(cov_p.get("reachable_boundaries_count") or 0)
        if rb_count > 0 or ext_bounds:
            any_reachable_external_boundaries = True
            if not ext_bounds and rb_count > 0:
                blockers.append(GateBlocker(
                    code="unaccounted-reachable-boundary",
                    severity="incomplete",
                    exit_class=1,
                    profile_id=pid,
                    message=f"profile {pid!r} reports {rb_count} reachable external boundary(ies) without itemized accounting",
                ))
            checked_map = operations_by_profile.get(pid, {})
            for rb in ext_bounds:
                candidates = [
                    rb["detail"],
                    f"{rb['kind']}:{rb['detail']}",
                    rb["name"],
                    rb["node"],
                ]
                accounted = False
                if loaded_registry is not None and boundary_summary is not None:
                    matched_reg = match_target_boundaries(
                        loaded_registry,
                        target_names=candidates,
                        repo_root=resolved_root,
                    )
                    if any(e["id"] in compliant_boundary_ids for e in matched_reg):
                        accounted = True
                if not accounted:
                    # Also allow explicit operation-level conditional assumption naming the boundary detail
                    cov_t = cov_p["targets"].get(rb["node"])
                    matched_op = _match_coverage_target(cov_t, checked_map) if cov_t else None
                    if (
                        matched_op is not None
                        and matched_op.get("outcome") == "conditional"
                        and (
                            rb["detail"] in matched_op.get("assumptions", ())
                            or f"{rb['kind']}:{rb['detail']}" in matched_op.get("assumptions", ())
                        )
                    ):
                        accounted = True
                if not accounted:
                    blockers.append(GateBlocker(
                        code="unaccounted-reachable-boundary",
                        severity="incomplete",
                        exit_class=1,
                        profile_id=pid,
                        target_id=rb["node"],
                        message=(
                            f"profile {pid!r}: reachable external boundary ({rb['kind']}: {rb['detail']}) "
                            f"on {rb['name']!r} is not accounted for by a compliant boundary entry or conditional assumption"
                        ),
                    ))

    # Unexamined configuration dimensions from profile matrix AND coverage manifest (e.g. Cargo feature axes)
    unexamined_dimensions: list[str] = []
    for dim in (
        (matrix_norm["unexamined_dimensions"] if matrix_norm else [])
        + list(cov.get("unexamined_dimensions") or ())
    ):
        if dim not in unexamined_dimensions:
            unexamined_dimensions.append(dim)

    if unexamined_dimensions:
        unexamined_boundary_by_id = (
            {
                b["id"]: b
                for b in boundary_summary["boundaries"]
                if b.get("compliant") is True
                and b.get("boundary_kind") == "unexamined-configuration-dimension"
                and b.get("verdict") == "unexamined"
            }
            if boundary_summary is not None
            else {}
        )
        for dim in unexamined_dimensions:
            if loaded_registry is None or boundary_summary is None:
                blockers.append(GateBlocker(
                    code="unexamined-configuration-dimensions",
                    severity="incomplete",
                    exit_class=1,
                    message=f"unexamined configuration dimension {dim!r} lacks boundary registry/report accounting",
                ))
                continue
            dim_candidates = [
                dim,
                f"dimension::{dim}",
                f"dimension/{dim}",
                f"cargo-feature::{dim}",
                f"cargo-feature:{dim}",
            ]
            matched_dim_entries = [
                e
                for e in match_target_boundaries(loaded_registry, target_names=dim_candidates, repo_root=resolved_root)
                if e.get("boundary_kind") == "unexamined-configuration-dimension"
                and e["id"] in unexamined_boundary_by_id
            ]
            if not matched_dim_entries:
                blockers.append(GateBlocker(
                    code="unexamined-configuration-dimensions",
                    severity="incomplete",
                    exit_class=1,
                    message=(
                        f"unexamined configuration dimension {dim!r} is not accounted for by any compliant "
                        "'unexamined-configuration-dimension' entry with verdict 'unexamined'"
                    ),
                ))

    # 8. Determine conservative overall verdict, unconditional_proved guard, status, and exit code
    has_tool_error = any(b.exit_class == 2 for b in blockers) or outcome_totals["tool-error"] > 0
    has_unsupported_outside = any(b.code == "target-unsupported-outside-boundary" for b in blockers)
    has_active_conditions = bool(
        outcome_totals["conditional"] > 0
        or all_external_assumptions
        or loaded_registry is not None
        or unexamined_dimensions
        or any_reachable_external_boundaries
    )

    if has_tool_error:
        overall_verdict = "tool-error"
    elif outcome_totals["violated"] > 0:
        overall_verdict = "violated"
    elif has_unsupported_outside:
        overall_verdict = "unsupported"
    elif blockers:
        overall_verdict = "unproved"
    elif has_active_conditions:
        overall_verdict = "conditional"
    else:
        overall_verdict = "proved"

    if (require_unconditional_proved or claimed_verdict == "proved") and overall_verdict != "proved":
        blockers.append(GateBlocker(
            code="illegal-unconditional-proved-claim",
            severity="error",
            exit_class=1,
            message=(
                f"cannot claim whole-project unconditional 'proved': consolidated verdict is "
                f"{overall_verdict!r} (conditional_targets={outcome_totals['conditional']}, "
                f"active_assumptions={len(all_external_assumptions)}, "
                f"boundary_registry={loaded_registry is not None})"
            ),
        ))
        if overall_verdict == "conditional":
            overall_verdict = "unproved"

    has_tool_error = any(b.exit_class == 2 for b in blockers) or outcome_totals["tool-error"] > 0
    has_hard_error = any(b.severity == "error" for b in blockers)

    if not blockers:
        status = "passed"
        exit_code = 0
    elif has_hard_error:
        status = "failed"
        exit_code = 2 if has_tool_error else 1
    else:
        status = "incomplete"
        exit_code = 2 if has_tool_error else 1

    unconditional_proved = bool(status == "passed" and overall_verdict == "proved")

    # 9. Build per-profile consolidated summary & replay commands & telemetry
    replay_cmds = _build_replay_commands(
        declared_profiles=declared_profiles,
        profile_matrix_norm=matrix_norm,
        bundle_paths=bundle_paths,
        clean_bundle_paths=clean_paths,
        coverage_path=coverage_path,
        matrix_path=matrix_path,
        boundary_registry_path=reg_path,
        boundary_report_path=brep_path,
        evidence_store=evidence_store,
        explicit_replay_commands=replay_commands,
    )

    profile_rows: list[dict[str, Any]] = []
    for pid in declared_profiles:
        cov_p = cov["profiles"].get(pid)
        ops_p = list(operations_by_profile.get(pid, {}).values())
        p_outcomes = {o: 0 for o in OUTCOMES}
        p_anns = {"ready": 0, "pending": 0}
        for op in ops_p:
            if op["outcome"] in p_outcomes:
                p_outcomes[op["outcome"]] += 1
            if op["annotation_status"] in p_anns:
                p_anns[op["annotation_status"]] += 1
        p_status = "checked" if pid in examined_profiles else "unexamined"
        profile_rows.append({
            "id": pid,
            "status": p_status,
            "coverage_status": cov_p["status"] if cov_p else "unexamined",
            "proof_status": "checked" if pid in checked_profile_bundles else "unexamined",
            "configuration_fingerprint": checked_profile_configs.get(pid),
            "function_count": len(ops_p),
            "annotations": p_anns,
            "proof_outcomes": p_outcomes,
            "unobserved_source_files": unobserved_by_profile.get(pid, []),
            "incomplete_closures": incomplete_closures_by_profile.get(pid, []),
            "unchecked_helpers": unchecked_helpers_by_profile.get(pid, []),
            "replay_command": replay_cmds["profiles"].get(pid),
        })

    telemetry = _aggregate_telemetry(loaded_bundles, loaded_verif_reports)

    serialized_blockers = [b.to_dict() for b in blockers]
    unchecked_helper_total = sum(len(v) for v in unchecked_helpers_by_profile.values())
    helper_total = max(total_reachable_helpers, checked_reachable_helpers + unchecked_helper_total)

    clean_eq_section = {
        "required": equivalence_required,
        "checked": bool(equivalence_comparisons),
        "all_equivalent": bool(equivalence_comparisons) and all_clean_valid and all(c["equivalent"] for c in equivalence_comparisons),
        "comparisons": equivalence_comparisons,
    }

    report_body: dict[str, Any] = {
        "schema_version": GATE_SCHEMA_VERSION,
        "kind": GATE_REPORT_KIND,
        "status": status,
        "overall_verdict": overall_verdict,
        "unconditional_proved": unconditional_proved,
        "exit_code": exit_code,
        "language": language,
        "source_revision": revisions[0] if len(revisions) == 1 else (revisions if revisions else None),
        "source_dirty": source_dirty,
        "scope": {
            "whole_project_complete": status == "passed",
            "declared_profiles": declared_profiles,
            "examined_profiles": examined_profiles,
            "unexamined_profiles": unexamined_profiles,
            "unobserved_source_files": all_unobserved,
            "unexamined_dimensions": unexamined_dimensions,
        },
        "coverage": {
            "coverage_manifest_kind": cov["kind"],
            "declared_profile_count": len(declared_profiles),
            "examined_profile_count": len(examined_profiles),
            "unexamined_profile_count": len(unexamined_profiles),
            "total_operations": len(operations_list),
            "annotations": {
                "ready": annotation_totals["ready"],
                "pending": max(annotation_totals["pending"], cov["pending_count"]),
            },
            "proof_outcomes": outcome_totals,
            "unobserved_source_file_count": len(all_unobserved),
            "reachable_helpers": {
                "total": helper_total,
                "checked": checked_reachable_helpers,
                "unchecked": unchecked_helper_total,
            },
            "boundaries": {
                "registry_present": loaded_registry is not None,
                "total": boundary_summary["entry_count"] if boundary_summary else 0,
                "accounted": boundary_summary["accounted_count"] if boundary_summary else 0,
                "violations": boundary_summary["violation_count"] if boundary_summary else 0,
            },
        },
        "profiles": profile_rows,
        "operations": [
            {k: op[k] for k in (
                "profile_id", "target_id", "qualified_name", "source",
                "annotation_status", "outcome", "reason", "reused", "cache_status",
                "proof_input_key", "theorem_digest", "assumptions",
                "progress_premises", "matched_boundaries",
            )}
            for op in operations_list
        ],
        "active_assumptions": {
            "ids": sorted(all_external_assumptions),
            "structured": active_structured_assumptions,
            "trusted_components": sorted(all_trusted_components),
        },
        "progress": {
            "status": "unproved",
            "discharged_by_safety": False,
            "premises": sorted(all_progress_premises),
        },
        "boundaries": (
            {
                k: boundary_summary[k]
                for k in (
                    "status", "registry_kind", "registry_sha256",
                    "entry_count", "accounted_count", "matched_operation_count",
                    "violation_count", "boundaries",
                )
            }
            if boundary_summary is not None
            else None
        ),
        "replay_verification": replay_results,
        "clean_incremental_equivalence": clean_eq_section,
        "telemetry": telemetry,
        "replay_commands": replay_cmds,
        "blockers": serialized_blockers,
        "limits": list(_GATE_LIMITS),
    }
    report_body["report_sha256"] = canonical_digest(report_body)
    return report_body


# ---------------------------------------------------------------------------
# Report validation & human-readable Markdown / text renderers
# ---------------------------------------------------------------------------


def validate_gate_report(report: Any) -> dict[str, Any]:
    """Validate a retained ``complete-coverage-gate-report`` fail-closed."""
    if not isinstance(report, dict):
        raise CoverageGateError("gate report must be a JSON object")
    if report.get("schema_version") != GATE_SCHEMA_VERSION or report.get("kind") != GATE_REPORT_KIND:
        raise CoverageGateError("unsupported complete-coverage-gate-report schema_version or kind")
    expected_sha = report.get("report_sha256")
    body = {k: v for k, v in report.items() if k != "report_sha256"}
    if not _is_hex64(expected_sha) or canonical_digest(body) != expected_sha:
        raise CoverageGateError("complete-coverage-gate-report integrity digest mismatch")
    status = report.get("status")
    verdict = report.get("overall_verdict")
    exit_code = report.get("exit_code")
    if status not in GATE_STATUSES:
        raise CoverageGateError(f"invalid gate report status: {status!r}")
    if verdict not in OUTCOME_SET:
        raise CoverageGateError(f"invalid gate report overall_verdict: {verdict!r}")
    if type(exit_code) is not int or exit_code not in {0, 1, 2}:
        raise CoverageGateError(f"invalid gate report exit_code: {exit_code!r}")
    progress = report.get("progress")
    if not isinstance(progress, dict) or progress.get("discharged_by_safety") is not False:
        raise CoverageGateError("gate report cannot claim safety discharges progress")
    if progress.get("status") == "proved":
        raise CoverageGateError("gate report cannot claim unconditional progress status='proved'")
    uncond = report.get("unconditional_proved")
    if type(uncond) is not bool:
        raise CoverageGateError("gate report unconditional_proved must be bool")
    scope = report.get("scope")
    cov = report.get("coverage")
    assump = report.get("active_assumptions")
    blockers = report.get("blockers")
    if not isinstance(scope, dict) or not isinstance(cov, dict) or not isinstance(assump, dict):
        raise CoverageGateError("gate report requires scope, coverage, and active_assumptions objects")
    if not isinstance(blockers, list):
        raise CoverageGateError("gate report blockers must be a list")

    anns = cov.get("annotations") if isinstance(cov.get("annotations"), dict) else {}
    outcomes = cov.get("proof_outcomes") if isinstance(cov.get("proof_outcomes"), dict) else {}
    helpers = cov.get("reachable_helpers") if isinstance(cov.get("reachable_helpers"), dict) else {}
    boundaries = report.get("boundaries")
    eq = report.get("clean_incremental_equivalence")

    if status == "passed":
        if verdict not in {"proved", "conditional"}:
            raise CoverageGateError(f"passed gate report cannot have overall_verdict={verdict!r}")
        if exit_code != 0:
            raise CoverageGateError(f"passed gate report must have exit_code=0, got {exit_code!r}")
        if scope.get("whole_project_complete") is not True:
            raise CoverageGateError("passed gate report must have scope.whole_project_complete=True")
        if scope.get("unexamined_profiles") != []:
            raise CoverageGateError("passed gate report must have empty unexamined_profiles")
        if scope.get("unobserved_source_files") != [] or cov.get("unobserved_source_file_count", 0) != 0:
            raise CoverageGateError("passed gate report must have empty unobserved_source_files")
        if type(anns.get("pending")) is not int or anns["pending"] != 0:
            raise CoverageGateError("passed gate report must have annotations.pending == 0")
        if helpers.get("unchecked", 0) != 0:
            raise CoverageGateError("passed gate report cannot have unchecked reachable helpers")
        if blockers != []:
            raise CoverageGateError("passed gate report cannot have non-empty blockers")
        if any(type(outcomes.get(k)) is not int or outcomes[k] < 0 for k in OUTCOMES):
            raise CoverageGateError("passed gate report requires integer non-negative proof_outcomes counts")
        for bad_out in ("violated", "unproved", "tool-error"):
            if outcomes[bad_out] > 0:
                raise CoverageGateError(f"passed gate report cannot have {bad_out} outcomes")
        if boundaries is None:
            if outcomes["unsupported"] > 0:
                raise CoverageGateError("passed gate report without boundary registry cannot have unsupported outcomes")
        else:
            if (
                not isinstance(boundaries, dict)
                or boundaries.get("status") != "passed"
                or boundaries.get("violation_count", 1) != 0
                or type(boundaries.get("entry_count")) is not int
                or boundaries["entry_count"] <= 0
                or boundaries.get("accounted_count") != boundaries["entry_count"]
            ):
                raise CoverageGateError("passed gate report requires compliant, fully accounted boundaries")
        if isinstance(eq, dict) and eq.get("required") is True:
            if eq.get("checked") is not True or eq.get("all_equivalent") is not True:
                raise CoverageGateError("passed gate report with required equivalence must have checked=True and all_equivalent=True")
        if verdict == "proved" and uncond is not True:
            raise CoverageGateError("passed gate report with overall_verdict='proved' must set unconditional_proved=True")
    else:
        if exit_code == 0:
            raise CoverageGateError(f"non-passed gate report (status={status!r}) cannot have exit_code=0")
        if scope.get("whole_project_complete") is not False:
            raise CoverageGateError(f"non-passed gate report (status={status!r}) cannot claim whole_project_complete=True")
        if uncond is not False:
            raise CoverageGateError(f"non-passed gate report (status={status!r}) cannot claim unconditional_proved=True")

    if uncond:
        if status != "passed" or verdict != "proved":
            raise CoverageGateError("unconditional_proved=True requires status='passed' and overall_verdict='proved'")
        if outcomes.get("conditional", 0) > 0 or outcomes.get("unsupported", 0) > 0:
            raise CoverageGateError("unconditional_proved=True is invalid with conditional or unsupported outcomes")
        if scope.get("unexamined_dimensions") != []:
            raise CoverageGateError("unconditional_proved=True requires empty unexamined_dimensions")
        if assump.get("ids") or assump.get("structured") or boundaries is not None:
            raise CoverageGateError("unconditional_proved=True is invalid with active assumptions or cataloged boundaries")
    return report


def render_gate_text(report: dict[str, Any]) -> str:
    """Render a concise plain-text summary of a complete-coverage-gate-report."""
    scope = report.get("scope") or {}
    cov = report.get("coverage") or {}
    anns = cov.get("annotations") or {}
    outs = cov.get("proof_outcomes") or {}
    helpers = cov.get("reachable_helpers") or {}
    prog = report.get("progress") or {}
    telem = report.get("telemetry") or {}
    assump = report.get("active_assumptions") or {}

    lines = [
        f"Complete-coverage CI gate: {report.get('status')} (verdict={report.get('overall_verdict')}, "
        f"unconditional_proved={report.get('unconditional_proved')}, exit={report.get('exit_code')})",
        f"  language: {report.get('language')}, revision: {report.get('source_revision')}, dirty={report.get('source_dirty')}",
        f"  profiles: examined={len(scope.get('examined_profiles', ()))}/{len(scope.get('declared_profiles', ()))}, "
        f"unexamined={', '.join(scope.get('unexamined_profiles', ())) or 'none'}",
        f"  annotations (separate from proof): ready={anns.get('ready', 0)}, pending={anns.get('pending', 0)}",
        "  proof outcomes: " + ", ".join(f"{k}={outs.get(k, 0)}" for k in OUTCOMES),
        f"  unobserved files: {cov.get('unobserved_source_file_count', 0)}, "
        f"reachable helpers: checked={helpers.get('checked', 0)}/{helpers.get('total', 0)} (unchecked={helpers.get('unchecked', 0)})",
        f"  progress: {prog.get('status', 'unproved')} (discharged_by_safety={prog.get('discharged_by_safety')})",
        f"  telemetry: total={telem.get('total_wall_seconds', 0.0)}s, proof={telem.get('proof_wall_seconds', 0.0)}s, "
        f"peak_rss={telem.get('peak_rss_kib', 0)}KiB, hits={telem.get('evidence_hits', 0)}, misses={telem.get('evidence_misses', 0)}",
    ]
    if assump.get("ids"):
        lines.append("  active assumptions: " + ", ".join(assump["ids"]))
    if report.get("boundaries"):
        b = report["boundaries"]
        lines.append(
            f"  boundaries: {b.get('status')} (accounted={b.get('accounted_count')}/{b.get('entry_count')}, "
            f"violations={b.get('violation_count')})"
        )
    eq = report.get("clean_incremental_equivalence") or {}
    if eq.get("required") or eq.get("checked"):
        lines.append(
            f"  clean-vs-incremental equivalence: checked={eq.get('checked')}, all_equivalent={eq.get('all_equivalent')}"
        )
    blockers = report.get("blockers") or []
    if blockers:
        lines.append(f"  blockers ({len(blockers)}):")
        for blk in blockers:
            loc = []
            if blk.get("profile_id"):
                loc.append(f"profile={blk['profile_id']}")
            if blk.get("target_id"):
                loc.append(f"target={blk['target_id']}")
            if blk.get("boundary_id"):
                loc.append(f"boundary={blk['boundary_id']}")
            prefix = f" [{', '.join(loc)}]" if loc else ""
            lines.append(f"    - {blk['code']} ({blk['severity']}, exit={blk['exit_class']}){prefix}: {blk['message']}")
    return "\n".join(lines) + "\n"


def _md_escape(value: Any) -> str:
    return str(value if value is not None else "").replace("|", "\\|").replace("\n", " ")


def render_gate_markdown(report: dict[str, Any]) -> str:
    """Render a consolidated multi-profile assurance report in GitHub-Flavored Markdown."""
    scope = report.get("scope") or {}
    cov = report.get("coverage") or {}
    anns = cov.get("annotations") or {}
    outs = cov.get("proof_outcomes") or {}
    helpers = cov.get("reachable_helpers") or {}
    prog = report.get("progress") or {}
    telem = report.get("telemetry") or {}
    assump = report.get("active_assumptions") or {}
    eq = report.get("clean_incremental_equivalence") or {}
    replay_cmds = report.get("replay_commands") or {}

    lines = [
        "# Complete-Coverage Verification Gate Report",
        "",
        "| Field | Value |",
        "| --- | --- |",
        f"| Gate status | `{_md_escape(report.get('status'))}` |",
        f"| Overall verdict | `{_md_escape(report.get('overall_verdict'))}` |",
        f"| Unconditional proved | `{report.get('unconditional_proved')}` |",
        f"| Exit code | `{report.get('exit_code')}` |",
        f"| Language | `{_md_escape(report.get('language'))}` |",
        f"| Source revision | `{_md_escape(report.get('source_revision'))}` (dirty=`{report.get('source_dirty')}`) |",
        f"| Whole-project complete | `{scope.get('whole_project_complete')}` |",
        f"| Progress discharged by safety | `{prog.get('discharged_by_safety')}` (progress status: `{_md_escape(prog.get('status', 'unproved'))}`) |",
        f"| Report SHA-256 | `{_md_escape(report.get('report_sha256'))}` |",
        "",
        "## Coverage & Strict Outcome Taxonomy",
        "",
        "Annotation readiness (`ready`/`pending`) is strictly separate from proof outcomes.",
        "",
        "| Metric | Count |",
        "| --- | ---: |",
        f"| Profiles examined / declared | {cov.get('examined_profile_count', 0)} / {cov.get('declared_profile_count', 0)} |",
        f"| Unexamined profiles | {cov.get('unexamined_profile_count', 0)} |",
        f"| Unobserved source files | {cov.get('unobserved_source_file_count', 0)} |",
        f"| Annotations `ready` | {anns.get('ready', 0)} |",
        f"| Annotations `pending` | {anns.get('pending', 0)} |",
        f"| Reachable helpers checked / total (unchecked) | {helpers.get('checked', 0)} / {helpers.get('total', 0)} ({helpers.get('unchecked', 0)}) |",
    ]
    for outcome in OUTCOMES:
        lines.append(f"| Proof outcome `{outcome}` | {outs.get(outcome, 0)} |")

    lines.extend([
        "",
        "## Per-Profile / Configuration Matrix",
        "",
        "| Profile | Status | Coverage | Proof | Operations | Ready / Pending | Proved / Cond / Viol / Unpr / Unsup / Err | Unobserved Files | Unchecked Helpers |",
        "| --- | --- | --- | --- | ---: | --- | --- | ---: | ---: |",
    ])
    for prof in report.get("profiles") or ():
        pa = prof.get("annotations") or {}
        po = prof.get("proof_outcomes") or {}
        outcome_str = "/".join(str(po.get(o, 0)) for o in OUTCOMES)
        lines.append(
            f"| `{_md_escape(prof.get('id'))}` | `{_md_escape(prof.get('status'))}` | "
            f"`{_md_escape(prof.get('coverage_status'))}` | `{_md_escape(prof.get('proof_status'))}` | "
            f"{prof.get('function_count', 0)} | {pa.get('ready', 0)} / {pa.get('pending', 0)} | "
            f"{outcome_str} | {len(prof.get('unobserved_source_files') or ())} | "
            f"{len(prof.get('unchecked_helpers') or ())} |"
        )

    lines.extend([
        "",
        "## Per-Operation Outcomes",
        "",
        "| Profile | Operation | Annotation | Outcome | Cache / Reuse | Assumptions | Boundaries |",
        "| --- | --- | --- | --- | --- | --- | --- |",
    ])
    for op in report.get("operations") or ():
        a_str = ", ".join(f"`{a}`" for a in (op.get("assumptions") or ())) or "—"
        b_str = ", ".join(f"`{b}`" for b in (op.get("matched_boundaries") or ())) or "—"
        reuse_str = f"`{op.get('cache_status')}`" + (" (reused)" if op.get("reused") else "")
        lines.append(
            f"| `{_md_escape(op.get('profile_id'))}` | `{_md_escape(op.get('qualified_name'))}` | "
            f"`{_md_escape(op.get('annotation_status'))}` | `{_md_escape(op.get('outcome'))}` | "
            f"{reuse_str} | {a_str} | {b_str} |"
        )

    lines.extend([
        "",
        "## Active Assumptions & Conditional Progress Premises",
        "",
        f"- **Progress status**: `{_md_escape(prog.get('status', 'unproved'))}` (`discharged_by_safety={prog.get('discharged_by_safety')}`)",
    ])
    if assump.get("ids"):
        lines.append("- **Active external assumptions**: " + ", ".join(f"`{a}`" for a in assump["ids"]))
    else:
        lines.append("- **Active external assumptions**: none")
    if assump.get("trusted_components"):
        lines.append("- **Trusted components**: " + ", ".join(f"`{c}`" for c in assump["trusted_components"]))
    if prog.get("premises"):
        lines.append("- **Progress premises**: " + "; ".join(f"`{p}`" for p in prog["premises"]))

    if report.get("boundaries"):
        b = report["boundaries"]
        lines.extend([
            "",
            "## Boundary Registry Compliance",
            "",
            f"- Registry: `{_md_escape(b.get('registry_kind'))}` (`{_md_escape(b.get('registry_sha256'))}`)",
            f"- Status: `{_md_escape(b.get('status'))}` (accounted `{b.get('accounted_count')}/{b.get('entry_count')}`, violations `{b.get('violation_count')}`)",
        ])

    lines.extend([
        "",
        "## Runtime & Verification Cost Telemetry",
        "",
        "| Metric | Value |",
        "| --- | ---: |",
        f"| Total wall time (s) | {telem.get('total_wall_seconds', 0.0)} |",
        f"| Extraction wall time (s) | {telem.get('extraction_wall_seconds', 0.0)} |",
        f"| Proof wall time (s) | {telem.get('proof_wall_seconds', 0.0)} |",
        f"| Peak RSS (KiB / MiB) | {telem.get('peak_rss_kib', 0)} KiB ({telem.get('peak_rss_mb', 0.0)} MiB) |",
        f"| Evidence hits / misses / stored | {telem.get('evidence_hits', 0)} / {telem.get('evidence_misses', 0)} / {telem.get('evidence_stored', 0)} |",
        f"| Obligations selected / reused | {telem.get('selected_obligations', 0)} / {telem.get('reused_obligations', 0)} |",
        f"| Clean-vs-incremental equivalence | required=`{eq.get('required')}`, checked=`{eq.get('checked')}`, all_equivalent=`{eq.get('all_equivalent')}` |",
    ])
    if telem.get("widened_reasons"):
        lines.append(f"| Widened reasons | {_md_escape(', '.join(telem['widened_reasons']))} |")

    blockers = report.get("blockers") or []
    lines.extend(["", "## Blockers", ""])
    if not blockers:
        lines.append("None.")
    else:
        lines.extend([
            "| Code | Severity | Exit | Scope | Message |",
            "| --- | --- | ---: | --- | --- |",
        ])
        for blk in blockers:
            scope_parts = [
                f"{k}={blk[k]}"
                for k in ("profile_id", "target_id", "boundary_id")
                if blk.get(k)
            ]
            scope_str = ", ".join(scope_parts) or "project"
            lines.append(
                f"| `{_md_escape(blk['code'])}` | `{_md_escape(blk['severity'])}` | "
                f"{blk['exit_class']} | `{_md_escape(scope_str)}` | {_md_escape(blk['message'])} |"
            )

    lines.extend([
        "",
        "## Exact Replay Commands",
        "",
        "```sh",
        replay_cmds.get("gate") or "",
    ])
    for cmd in replay_cmds.get("bundles") or ():
        lines.append(cmd)
    for pid, cmd in sorted((replay_cmds.get("profiles") or {}).items()):
        lines.append(f"# {pid}")
        lines.append(cmd)
    lines.extend(["```", ""])

    return "\n".join(lines)
