"""Extract source identities and conservative invalidation inputs, never proofs."""

import hashlib
from functools import lru_cache
import json
import os
from pathlib import Path
import shlex
import subprocess

from .clang import Clang


FUNCTION_KINDS = {"FunctionDecl", "CXXMethod", "CXXConstructor", "CXXDestructor",
                  "ConversionFunction", "FunctionTemplate"}
TEMPLATE_KINDS = {"ClassTemplate", "ClassTemplatePartialSpecialization", "FunctionTemplate"}
PARAMETER_KINDS = {"TemplateTypeParameter", "NonTypeTemplateParameter", "TemplateTemplateParameter"}
EXCLUDED_PARTS = {"test", "tests", "app", "apps", "vendor", "vendored", "third_party",
                  "third-party", "external", "generated", "build", "_build", ".git"}


class InventoryError(ValueError):
    """Invalid inventory input or an ambiguous canonical identity."""


def digest(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


class Source:
    def __init__(self, root, include_prefixes, working_directory=None, exclude_prefixes=()):
        self.root = Path(root).resolve(strict=True)
        self.working_directory = Path(working_directory or self.root)
        self.constraint_cache = {}
        self.prefixes = [Path(prefix) for prefix in include_prefixes]
        self.excludes = [Path(prefix) for prefix in exclude_prefixes]
        if not self.prefixes or any(prefix.is_absolute() or ".." in prefix.parts for prefix in [*self.prefixes, *self.excludes]):
            raise InventoryError("include prefixes must be nonempty root-relative paths without '..'")

    def path(self, filename):
        path = self.absolute(filename)
        return path.relative_to(self.root).as_posix() if path.is_relative_to(self.root) else path.as_posix()

    def absolute(self, filename):
        path = Path(filename)
        return (path if path.is_absolute() else self.working_directory / path).resolve()

    def normalize(self, value):
        # Normalize Clang's anonymous-type location decorations, not arbitrary
        # command defines or template string values which can affect semantics.
        for decoration in ("lambda", "unnamed struct", "unnamed class", "unnamed union",
                           "anonymous struct", "anonymous class", "anonymous union"):
            value = value.replace(f"({decoration} at {self.root}/", f"({decoration} at ")
        return value

    def location(self, location):
        return {**location, "file": self.path(location["file"]) if location["file"] else None}

    def exclusion(self, filename):
        if not filename:
            return "no-source-location"
        path = self.absolute(filename)
        if not path.is_relative_to(self.root):
            return "outside-source-root"
        relative = path.relative_to(self.root)
        if EXCLUDED_PARTS.intersection(relative.parts):
            return "tests-apps-vendored-generated"
        if relative.name.endswith(".contracts.hpp"):
            return "contract-sidecar"
        if any(relative.is_relative_to(prefix) for prefix in self.excludes):
            return "configured-exclusion"
        if not any(relative.is_relative_to(prefix) for prefix in self.prefixes):
            return "outside-library-prefixes"
        return None

    def file(self, filename):
        path = self.absolute(filename).resolve(strict=True)
        return {"path": self.path(path), "sha256": hashlib.sha256(path.read_bytes()).hexdigest()}

    def extent(self, clang, cursor):
        extent = clang.getCursorExtent(cursor)
        return {"begin": self.location(clang.location(clang.getRangeStart(extent))),
                "end": self.location(clang.location(clang.getRangeEnd(extent)))}


def _constraint_key(clang, cursor, source):
    """Token identity of canonical constraints, with bound names normalized.

    libclang USRs and function types omit associated constraints. The canonical
    declaration supplies the shared spelling for all its redeclarations.
    """
    cache_key = (cursor.kind, cursor.xdata, *cursor.data)
    if cache_key in source.constraint_cache:
        return source.constraint_cache[cache_key]
    extent = clang.getCursorExtent(cursor)
    children = clang.children(cursor)
    body = next((child for child in children if clang.kind(child) in {"CompoundStmt", "CXXTryStmt"}), None)
    if body is not None:
        extent = clang.getRange(clang.getRangeStart(extent), clang.getRangeStart(clang.getCursorExtent(body)))
    begin = clang.location(clang.getRangeStart(extent))
    end = clang.location(clang.getRangeEnd(extent))
    if begin["file"] and begin["file"] == end["file"]:
        head = clang.file_contents(clang.Cursor_getTranslationUnit(cursor), begin["file"])[begin["offset"]:end["offset"]]
        if b"requires" not in head:
            source.constraint_cache[cache_key] = []
            return []
    tokens = clang.tokens(cursor, extent)
    if clang.kind(cursor) in {"ClassTemplate", "ClassTemplatePartialSpecialization"}:
        name_offset = clang.location(clang.getCursorLocation(cursor))["offset"]
        cutoff = next((index for index, token in enumerate(tokens)
                       if token["location"]["offset"] > name_offset and token["spelling"] == "{"), len(tokens))
        tokens = tokens[:cutoff]
    spellings = [token["spelling"] for token in tokens]
    if "requires" not in spellings:
        source.constraint_cache[cache_key] = []
        return []
    names, template_index, parameter_index = {}, 0, 0
    for child in children:
        kind = clang.kind(child)
        name = clang.string(clang.getCursorSpelling(child))
        if kind in PARAMETER_KINDS:
            names[name] = "$T" + str(template_index)
            template_index += 1
        elif kind == "ParmDecl":
            names[name] = "$P" + str(parameter_index)
            parameter_index += 1
    result = [names.get(token, token) for token in spellings[spellings.index("requires"):]]
    source.constraint_cache[cache_key] = result
    return result


def _contexts(clang, cursor, source):
    contexts, parent = [], clang.getCursorSemanticParent(cursor)
    while parent.kind and clang.kind(parent) not in {"TranslationUnit", "InvalidFile", "NoDeclFound"}:
        name = clang.string(clang.getCursorSpelling(parent))
        item = {"kind": clang.kind(parent), "name": source.normalize(name),
                "display_name": source.normalize(clang.string(clang.getCursorDisplayName(parent))),
                "usr": source.normalize(clang.string(clang.getCursorUSR(parent)))}
        if item["kind"] in TEMPLATE_KINDS:
            item["constraints"] = _constraint_key(clang, clang.getCanonicalCursor(parent), source)
        # libclang gives distinct lambda classes the same @Sa USR. Anonymous
        # contexts require a physical source anchor in addition to that USR.
        if not name or "(lambda at " in name or "(unnamed " in name or "(anonymous " in name:
            item["anonymous_anchor"] = source.location(clang.location(clang.getCursorLocation(parent)))
        contexts.append(item)
        parent = clang.getCursorSemanticParent(parent)
    return list(reversed(contexts))


def _identity(clang, cursor, source):
    canonical = clang.getCanonicalCursor(cursor)
    specialized = clang.getSpecializedCursorTemplate(canonical)
    if specialized.kind and clang.kind(specialized) not in {"InvalidFile", "NoDeclFound"}:
        location = source.location(clang.location(clang.getCursorLocation(canonical)))
        origin = source.location(clang.location(clang.getCursorLocation(specialized)))
        # An implicitly instantiated callable lives at its template definition.
        # An explicit specialization has its own source declaration and remains
        # a separate contract owner.
        if location == origin:
            canonical = clang.getCanonicalCursor(specialized)
    usr = source.normalize(clang.string(clang.getCursorUSR(canonical)))
    if not usr:
        raise InventoryError("function cursor has no canonical Clang USR")
    contexts = _contexts(clang, canonical, source)
    anchors = [item["anonymous_anchor"] for item in contexts if "anonymous_anchor" in item]
    # Clang USRs also collide for certain dependent member-pointer overloads.
    # Canonical type spelling retains their const/ref/type distinctions.
    canonical_type = clang.getCanonicalType(clang.getCursorType(canonical))
    key = {"usr": usr, "canonical_type": source.normalize(clang.string(clang.getTypeSpelling(canonical_type))),
           "constraints": _constraint_key(clang, canonical, source),
           "template_constraints": [item["constraints"] for item in contexts if "constraints" in item],
           "anonymous_contexts": anchors}
    if clang.getCursorLinkage(canonical) in {1, 2}:  # NoLinkage / Internal
        location = source.location(clang.location(clang.getCursorLocation(canonical)))
        key["internal_source"] = location["file"]
    return "clang:" + digest(key), usr, contexts


def _function(clang, cursor, source, macros, is_lambda=False):
    identifier, usr, contexts = _identity(clang, cursor, source)
    kind = clang.kind(cursor)
    name = clang.string(clang.getCursorSpelling(cursor))
    location = source.location(clang.location(clang.getCursorLocation(cursor)))
    spelling = source.location(clang.location(clang.getCursorLocation(cursor), spelling=True))
    extent = source.extent(clang, cursor)
    type_ = clang.getCursorType(cursor)
    parameters = []
    template_parameters = []
    for child in clang.children(cursor):
        child_kind = clang.kind(child)
        if child_kind == "ParmDecl":
            child_type = clang.getCursorType(child)
            parameters.append({"name": clang.string(clang.getCursorSpelling(child)),
                               "type": source.normalize(clang.string(clang.getTypeSpelling(child_type))),
                               "canonical_type": source.normalize(clang.string(clang.getTypeSpelling(
                                   clang.getCanonicalType(child_type))))})
        elif child_kind in PARAMETER_KINDS:
            template_parameters.append({"kind": child_kind,
                                        "name": clang.string(clang.getCursorSpelling(child)),
                                        "extent": source.extent(clang, child)})
    qualified = "::".join([item["name"] or "(anonymous)" for item in contexts] + [name])
    if clang.CXXMethod_isDeleted(cursor):
        classification = "deleted"
    elif clang.CXXMethod_isDefaulted(cursor):
        classification = "defaulted"
    else:
        classification = "definition" if clang.isCursorDefinition(cursor) else "declaration-only"
    # Physical ranges preserve redeclaration ownership even when spelling and
    # expansion locations differ for a macro-generated declaration.
    declaration = {"location": location, "spelling_location": spelling, "extent": extent,
                   "is_definition": bool(clang.isCursorDefinition(cursor)),
                   "classification": classification}
    provenance = [macro for macro in macros if macro["expansion"]["file"] == location["file"]
                  and macro["begin"] <= location["offset"] <= macro["end"]]
    return {"id": identifier, "usr": usr, "kind": "LambdaCallOperator" if is_lambda else kind,
            "qualified_name": source.normalize(qualified),
            "display_name": source.normalize(clang.string(clang.getCursorDisplayName(cursor))),
            "signature": source.normalize(clang.string(clang.getTypeSpelling(type_))),
            "canonical_signature": source.normalize(clang.string(clang.getTypeSpelling(clang.getCanonicalType(type_)))),
            "result_type": source.normalize(clang.string(clang.getTypeSpelling(clang.getCursorResultType(cursor)))),
            "parameters": parameters, "template_parameters": template_parameters,
            "template_context": [item for item in contexts if item["kind"] in TEMPLATE_KINDS],
            "contexts": contexts, "classification": classification,
            "qualifiers": {"const": bool(clang.CXXMethod_isConst(cursor)),
                           "static": bool(clang.CXXMethod_isStatic(cursor)),
                           "ref": {0: "none", 1: "&", 2: "&&"}[clang.Type_getCXXRefQualifier(type_)],
                           "exception_specification": clang.getCursorExceptionSpecificationType(cursor)},
            "access": {0: "none", 1: "public", 2: "protected", 3: "private"}[clang.getCXXAccessSpecifier(cursor)],
            "annotation_required": True, "declarations": [declaration],
            "macro_provenance": provenance, "references": []}


def _merge(entries, incoming):
    previous = entries.get(incoming["id"])
    if previous is None:
        entries[incoming["id"]] = incoming
        return
    for key in ("qualified_name", "canonical_signature", "kind", "qualifiers"):
        if previous[key] != incoming[key]:
            raise InventoryError(f"conflicting canonical identity {incoming['usr']}: {key}")
    for key in ("declarations", "macro_provenance", "references", "translation_units"):
        for item in incoming[key]:
            if item not in previous[key]:
                previous[key].append(item)
    # Prefer definition-owned parameter names and source spelling.
    if incoming["classification"] != "declaration-only":
        for key in ("classification", "parameters", "template_parameters", "signature", "result_type"):
            previous[key] = incoming[key]


def _extract(clang, tu, source, translation_unit):
    root = clang.getTranslationUnitCursor(tu.handle)
    macros, entries, excluded = [], {}, {}
    for cursor in clang.children(root):
        if clang.kind(cursor) == "macro expansion":
            location = clang.location(clang.getCursorLocation(cursor))
            if source.exclusion(location["file"]):
                continue
            extent = source.extent(clang, cursor)
            referenced = clang.getCursorReferenced(cursor)
            macros.append({"name": clang.string(clang.getCursorSpelling(cursor)),
                           "expansion": source.location(location),
                           "definition": source.location(clang.location(clang.getCursorLocation(referenced))),
                           "begin": extent["begin"]["offset"], "end": extent["end"]["offset"]})

    def walk(cursor, owner=None, is_lambda=False):
        kind = clang.kind(cursor)
        location = clang.getCursorLocation(cursor)
        physical = clang.location(location)
        if clang.Location_isInSystemHeader(location):
            return
        exclusion = source.exclusion(physical["file"])
        if kind in FUNCTION_KINDS:
            if exclusion:
                excluded[exclusion] = excluded.get(exclusion, 0) + 1
                return
            entry = _function(clang, cursor, source, macros, is_lambda)
            entry["translation_units"] = [translation_unit]
            _merge(entries, entry)
            owner = entries[entry["id"]]
        elif kind == "LambdaExpr" and not exclusion:
            # Lambda call operators are not children of LambdaExpr in libclang.
            # They ARE children of its actual closure type declaration.
            closure = clang.getTypeDeclaration(clang.getCursorType(cursor))
            for child in clang.children(closure):
                if clang.kind(child) in FUNCTION_KINDS and clang.string(clang.getCursorSpelling(child)) == "operator()":
                    walk(child, None, True)
            return
        if owner is not None and kind in {"CallExpr", "DeclRefExpr", "MemberRefExpr"}:
            referenced = clang.getCursorReferenced(cursor)
            if clang.kind(referenced) in FUNCTION_KINDS:
                identifier, usr, _ = _identity(clang, referenced, source)
                reference = {"id": identifier, "usr": usr, "location": source.location(physical),
                             "external": bool(source.exclusion(clang.location(clang.getCursorLocation(referenced))["file"]))}
                if reference not in owner["references"]:
                    owner["references"].append(reference)
        for child in clang.children(cursor):
            # Preprocessor records are handled above, avoiding predefined macros.
            if clang.kind(child) not in {"macro definition", "macro expansion", "inclusion directive"}:
                walk(child, owner)

    for cursor in clang.children(root):
        if clang.kind(cursor) not in {"macro definition", "macro expansion", "inclusion directive"}:
            walk(cursor)
    return entries, excluded


@lru_cache(maxsize=8)
def _resource_directory(compiler):
    result = subprocess.run([compiler, "-print-resource-dir"], capture_output=True, text=True, check=True)
    directory = Path(result.stdout.strip()).resolve(strict=True)
    if not (directory / "include/stddef.h").is_file():
        raise InventoryError(f"Clang resource directory has no builtin stddef.h: {directory}")
    return str(directory)


def _arguments(command, root, profile, mode_flags, target, cpu, resource_directory=None):
    directory = Path(command["directory"])
    directory = (root / directory).resolve() if not directory.is_absolute() else directory.resolve()
    filename = Path(command["file"])
    filename = (directory / filename).resolve() if not filename.is_absolute() else filename.resolve()
    arguments = command.get("arguments") or shlex.split(command["command"])
    if not arguments or Path(arguments[0]).name in {"ccache", "sccache", "env"}:
        raise InventoryError("compilation database needs an unwrapped compiler command")
    cleaned, skip = [], False
    for argument in arguments[1:]:
        if skip:
            skip = False
            continue
        if argument in {"-o", "-MF", "-MT", "-MQ", "-MJ"}:
            skip = True
            continue
        if argument in {"-c", "-S", "-E", "-M", "-MM", "-MD", "-MMD", "-MP", "-MG"}:
            continue
        if argument.startswith(("-o", "-MF", "-MT", "-MQ", "-MJ", "-std=")):
            continue
        if not argument.startswith("-") and (directory / argument).resolve() == filename:
            continue
        if argument.startswith(("-fmodules", "-fmodule-", "-include-pch")) or argument.startswith("@"):
            raise InventoryError("modules, PCH and response files require an expanded compilation database")
        cleaned.append(argument)
    resource_directory = resource_directory or _resource_directory(os.environ.get("CLANGXX", "clang++"))
    cleaned += ["-resource-dir=" + resource_directory, "-working-directory=" + str(directory), "-x", "c++", "-std=" + profile,
                "--target=" + target, "-march=" + cpu, *mode_flags]
    return filename, cleaned, directory


def _finish(entries, dependencies, source):
    snapshots = {}
    for files in dependencies.values():
        for file in files:
            if file["path"] in snapshots and snapshots[file["path"]] != file["sha256"]:
                raise InventoryError(f"source changed between translation units: {file['path']}")
            snapshots[file["path"]] = file["sha256"]
    for entry in entries.values():
        entry["declarations"].sort(key=lambda item: (item["location"]["file"] or "", item["location"]["offset"]))
        definitions = [item for item in entry["declarations"] if item["is_definition"]]
        entry["owner"] = (definitions or entry["declarations"])[0]["location"]
        entry["ownership"] = "definition" if definitions else "declaration"
        files = {item["location"]["file"] for item in entry["declarations"]}
        entry["source_fingerprint"] = digest([{"path": filename, "sha256": snapshots[filename]} for filename in sorted(files)])
        entry["dependencies"] = sorted({dep["path"] for tu in entry["translation_units"] for dep in dependencies[tu]})
        entry["dependency_fingerprint"] = digest([
            {"translation_unit": tu, "files": dependencies[tu]} for tu in sorted(entry["translation_units"])])
        entry["translation_units"].sort()


def inventory(source_root, compilation_database, profiles, toolchain_lock, *, selected_profiles=None,
              include_prefixes=(".",), exclude_prefixes=(), library=None):
    """Return a JSON-compatible report. Failed profiles never expose partial entries.

    Unselected declared profiles remain explicit ``unexamined`` results. Source
    fingerprints conservatively cover whole files; dependency fingerprints cover
    each observing translation unit's entire transitive include closure.
    """
    source = Source(source_root, include_prefixes, exclude_prefixes=exclude_prefixes)
    commands = json.loads(Path(compilation_database).read_text())
    profile_data = json.loads(Path(profiles).read_text())
    lock = json.loads(Path(toolchain_lock).read_text())
    if not isinstance(commands, list) or not commands:
        raise InventoryError("compilation database must contain at least one translation unit")
    if profile_data.get("schema_version") != 1 or lock.get("schema_version") != 1:
        raise InventoryError("unsupported profile/toolchain schema version")
    if (profile_data["os"], profile_data["architecture"], profile_data["target"]) != (
            "linux", "x86_64", "x86_64-unknown-linux-gnu"):
        raise InventoryError("this inventory schema supports Linux x86-64 GNU profiles")
    declared = {f"{dialect}-{mode}": (dialect, flags)
                for dialect in profile_data["dialects"] for mode, flags in profile_data["modes"].items()}
    selected = set(declared) if selected_profiles is None else set(selected_profiles)
    if not selected <= declared.keys():
        raise InventoryError("unknown profile(s): " + ", ".join(sorted(selected - declared.keys())))
    clang = Clang(library)
    clang_version = clang.string(clang.getClangVersion())
    if lock["clang_version"] not in clang_version.split():
        raise InventoryError(f"libclang version {clang_version!r} differs from lock {lock['clang_version']}")
    driver = os.environ.get("CLANGXX", "clang++")
    driver_version = subprocess.run([driver, "--version"], capture_output=True, text=True, check=True).stdout.splitlines()[0]
    if lock["clang_version"] not in driver_version.split():
        raise InventoryError(f"Clang driver version {driver_version!r} differs from lock {lock['clang_version']}")
    git = ["git", "--no-optional-locks", "-c", "safe.directory=" + str(source.root), "-C", str(source.root)]
    revision = subprocess.run([*git, "rev-parse", "HEAD"],
                              capture_output=True, text=True, check=False)
    dirty = subprocess.run([*git, "status", "--porcelain", "--", "."],
                           capture_output=True, text=True, check=False)
    report = {"schema_version": 1, "kind": "source-inventory", "source_root": str(source.root),
              "source_revision": revision.stdout.strip() if revision.returncode == 0 else None,
              "source_dirty": bool(dirty.stdout.strip()) if dirty.returncode == 0 else None,
              "toolchain": {"libclang": clang_version, "driver": driver_version,
                            "resource_directory": _resource_directory(driver), "lock_fingerprint": digest(lock)},
              "profile_definitions": profile_data,
              "scope": {"include_prefixes": list(include_prefixes), "exclude_prefixes": list(exclude_prefixes),
                        "whole_library_status": "unexamined; only supplied translation units and their includes are inventoried",
                        "excluded_path_components": sorted(EXCLUDED_PARTS),
                        "compiler_implicit_functions": "excluded by libclang declaration traversal; lambda call operators recovered explicitly"},
              "profiles": []}
    for profile_id, (dialect, flags) in declared.items():
        result = {"id": profile_id, "status": "unexamined", "reason": "not selected", "functions": [],
                  "translation_units": [], "excluded": {}}
        report["profiles"].append(result)
        if profile_id not in selected:
            continue
        entries, dependencies = {}, {}
        result.update(status="inventoried", reason=None)
        try:
            for command in commands:
                filename, arguments, directory = _arguments(command, source.root, dialect, flags,
                                                             profile_data["target"], profile_data["cpu"])
                tu_source = Source(source.root, include_prefixes, directory, exclude_prefixes)
                exclusion = source.exclusion(filename)
                if exclusion:
                    result["translation_units"].append({"file": source.path(filename), "status": "excluded", "reason": exclusion})
                    continue
                name = source.path(filename)
                # A compile database may parse one file under several sets of
                # defines/includes. Preserve every observing command context.
                context = name + "#" + digest(arguments)[:16]
                with clang.parse(filename, arguments) as tu:
                    diagnostics = [{**item, "location": tu_source.location(item["location"])} for item in tu.diagnostics()]
                    evidence = {"file": name, "context": context, "arguments": arguments,
                                "diagnostics": diagnostics, "status": "parsed"}
                    result["translation_units"].append(evidence)
                    if any(item["severity"] >= 3 for item in diagnostics):
                        result.update(status="unsupported", reason="Clang rejected a translation unit; no partial inventory")
                        break
                    dependencies[context] = sorted((
                        {"path": tu_source.path(path), "sha256": hashlib.sha256(clang.file_contents(tu.handle, path)).hexdigest()}
                        for path in tu.includes()), key=lambda item: item["path"])
                    evidence["dependencies"] = dependencies[context]
                    extracted, excluded = _extract(clang, tu, tu_source, context)
                    for entry in extracted.values():
                        _merge(entries, entry)
                    for reason, count in excluded.items():
                        result["excluded"][reason] = result["excluded"].get(reason, 0) + count
            if result["status"] == "inventoried":
                if not dependencies:
                    result.update(status="unexamined", reason="no in-scope translation units")
                else:
                    _finish(entries, dependencies, source)
                    result["functions"] = sorted(entries.values(), key=lambda item: item["id"])
                    result["input_fingerprint"] = digest({"profile": profile_data, "lock": lock,
                                                          "translation_units": result["translation_units"]})
        except InventoryError as error:
            result.update(status="unsupported", reason=str(error), functions=[])
        except (OSError, RuntimeError) as error:
            result.update(status="tool-error", reason=str(error), functions=[])
    visibility = {}
    for result in report["profiles"]:
        for entry in result["functions"]:
            visibility.setdefault(entry["id"], set()).add(result["id"])
    for result in report["profiles"]:
        for entry in result["functions"]:
            entry["profile_visibility"] = {other["id"]: ("visible" if other["id"] in visibility[entry["id"]]
                                           else "absent" if other["status"] == "inventoried" else other["status"])
                                           for other in report["profiles"]}
    return report
