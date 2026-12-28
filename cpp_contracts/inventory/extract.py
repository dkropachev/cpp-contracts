"""Extract source identities and conservative invalidation inputs, never proofs."""

from collections import defaultdict
import hashlib
from functools import cache, lru_cache
import json
import os
from pathlib import Path
import re
import shlex
import subprocess

from .clang import Clang
from .toolchain import driver_identity
from . import native_roles


FUNCTION_KINDS = {"FunctionDecl", "CXXMethod", "CXXConstructor", "CXXDestructor",
                  "CXXConversion", "FunctionTemplate"}
TEMPLATE_KINDS = {"ClassTemplate", "ClassTemplatePartialSpecialization", "FunctionTemplate"}
PARAMETER_KINDS = {"TemplateTypeParameter", "NonTypeTemplateParameter", "TemplateTemplateParameter"}
EXCLUDED_PARTS = {"test", "tests", "app", "apps", "vendor", "vendored", "third_party",
                  "third-party", "external", "generated", "build", "_build", ".git"}
ANONYMOUS_LOCATION = re.compile(
    r'''"(?:\\.|[^"\\])*"|'(?:\\.|[^'\\])*'|\((?P<decoration>lambda|unnamed struct|unnamed class|unnamed union|anonymous struct|anonymous class|anonymous union) at (?P<filename>.*?):(?P<line>[0-9]+):(?P<column>[0-9]+)\)''')
PRINTED_TOKEN = re.compile(r'''"(?:\\.|[^"\\])*"|'(?:\\.|[^'\\])*'|[A-Za-z_][A-Za-z_0-9]*|[0-9]+|::|->|\.\.\.|[^\s]''')


class InventoryError(ValueError):
    """Invalid inventory input or an ambiguous canonical identity."""


class _Entries(dict):
    def __init__(self):
        super().__init__()
        self.defaulted_declarations = {}


def digest(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


class Source:
    def __init__(self, root, include_prefixes, working_directory=None, exclude_prefixes=()):
        self.root = Path(root).resolve(strict=True)
        self.working_directory = Path(working_directory or self.root)
        self.constraint_cache = {}
        self.constraint_epoch = None
        self.type_cache = {}
        self.type_epoch = None
        self.type_macros = {}
        self.type_macros_loaded = False
        self.identity_epoch = None
        self.identities = {}
        self.specialization_epoch = None
        self.source_specializations = set()
        self.system_specialization_parents = set()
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
        def location(match):
            if match["filename"] is None or not Path(match["filename"]).is_absolute():
                return match[0]
            physical = self.absolute(match["filename"])
            if not physical.is_relative_to(self.root):
                return match[0]
            return f"({match['decoration']} at {self.path(physical)}:{match['line']}:{match['column']})"

        return ANONYMOUS_LOCATION.sub(location, value)

    def location(self, location, *, paths=None):
        filename = location["file"]
        if not filename:
            return {**location, "file": None}
        if paths is None:
            return {**location, "file": self.path(filename)}
        if filename not in paths:
            paths[filename] = self.path(filename)
        return {**location, "file": paths[filename]}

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

    def extent(self, clang, cursor, *, paths=None):
        extent = clang.getCursorExtent(cursor)
        return {"begin": self.location(clang.location(clang.getRangeStart(extent)), paths=paths),
                "end": self.location(clang.location(clang.getRangeEnd(extent)), paths=paths)}


def _constraint_key(clang, cursor, source):
    """Native constraint expression identity, with bound declarations normalized.

    libclang USRs and function types omit associated constraints. The canonical
    declaration supplies the shared spelling for all its redeclarations.
    """
    epoch = clang._unit_epochs[clang.Cursor_getTranslationUnit(cursor)]
    if source.constraint_epoch != epoch:
        source.constraint_cache.clear()
        source.constraint_epoch = epoch
    cache_key = (cursor.kind, cursor.xdata, *cursor.data)
    if cache_key in source.constraint_cache:
        return source.constraint_cache[cache_key]
    children = clang.children(cursor)
    expressions = [child for child in children if clang.isExpression(child.kind) or clang.isReference(child.kind)]
    declaration = clang.declaration(cursor)
    # This is only a capture trigger. Native AST ownership below decides roles;
    # source spelling or the compiler printer never classifies an expression.
    try:
        outcomes = native_roles.for_cursor(clang, cursor, source, expressions) if expressions or "requires" in declaration else []
    except native_roles.NativeReplayError as error:
        raise InventoryError(str(error)) from error

    def key(declaration):
        canonical = clang.getCanonicalCursor(declaration)
        return (canonical.kind, canonical.xdata, *canonical.data)

    bindings = {}
    binding_names = {}

    def collect(nodes, prefix, recurse=False):
        index = 0
        for child in nodes:
            kind = clang.kind(child)
            if kind in PARAMETER_KINDS or kind == "ParmDecl":
                bindings[key(child)] = prefix + str(index)
                name = clang.string(clang.getCursorSpelling(child))
                if name:
                    binding_names.setdefault(name, set()).add(prefix + str(index))
                index += 1
            elif recurse and kind not in {"CompoundStmt", "CXXTryStmt"}:
                collect(clang.children(child), prefix + str(index) + ".", True)
                index += 1

    bindings_ready = False

    def ensure_bindings():
        # Avoid walking every sibling of each unconstrained method.
        nonlocal bindings_ready
        if bindings_ready:
            return
        collect(children, "$B", True)
        parent, depth = clang.getCursorSemanticParent(cursor), 0
        while parent.kind and (kind := clang.kind(parent)) not in {"TranslationUnit", "InvalidFile", "NoDeclFound"}:
            # Namespace children declare functions and templates, never their parameters.
            if kind != "Namespace":
                collect(clang.children(parent), "$C" + str(depth) + ".")
            parent, depth = clang.getCursorSemanticParent(parent), depth + 1
        bindings_ready = True

    def normalize(token):
        referenced = clang.getCursorReferenced(token["cursor"])
        # Replace only AST-bound parameter occurrences. A dependent member with
        # the same text as its base parameter is a different identifier role.
        return bindings.get(key(referenced), token["spelling"])

    # CINDEX can flatten RequiresExpr and omit dependent member names. Its
    # semantic declaration printer retains the body after macro expansion.
    # Tokenize only this compiler-produced text, never source discovery.
    def requirement_fragments(printed):
        tokens = PRINTED_TOKEN.findall(printed)
        fragments, index = [], 0
        while index < len(tokens):
            start, probe = index, index + 1
            if tokens[index] != "requires":
                index += 1
                continue
            if probe < len(tokens) and tokens[probe] == "(":
                depth = 1
                probe += 1
                while probe < len(tokens) and depth:
                    depth += (tokens[probe] == "(") - (tokens[probe] == ")")
                    probe += 1
            if probe >= len(tokens) or tokens[probe] != "{":
                index += 1
                continue
            depth, end = 1, probe + 1
            while end < len(tokens) and depth:
                depth += (tokens[end] == "{") - (tokens[end] == "}")
                end += 1
            if depth:
                raise InventoryError("Clang associated requires-expression print is incomplete")
            fragments.append(tokens[start:end])
            index = end
        return fragments

    candidates = []
    declaration_tokens = PRINTED_TOKEN.findall(declaration)
    for outcome in outcomes:
        fragments, valid = [], True
        opaque_roots = set()
        for index, root in enumerate(outcome["roots"]):
            native_fragments = requirement_fragments(root["printed"])
            if native_fragments:
                opaque_roots.add(index)
            # Every native associated root needs an original CINDEX expression
            # or the native RequiresExpr print omitted by CINDEX. No unknown
            # expression role becomes an empty successful constraint key.
            if not native_fragments and not any(index in membership for membership in outcome["memberships"]):
                valid = False
                break
            for fragment in native_fragments:
                if not any(declaration_tokens[start:start + len(fragment)] == fragment
                           for start in range(len(declaration_tokens) - len(fragment) + 1)):
                    valid = False
            fragments.extend(native_fragments)
        exposed_roots = set().union(*(membership for child, membership in zip(expressions, outcome["memberships"])
                                      if clang.isExpression(child.kind))) if expressions else set()
        # Preserve the existing exposed-expression and opaque RequiresExpr
        # keys. Native reference children fill only roots CINDEX flattened;
        # they do not duplicate references already represented by that key.
        selected = tuple(bool(membership) and (bool(clang.isExpression(child.kind))
                         or bool(membership - exposed_roots - opaque_roots))
                         for child, membership in zip(expressions, outcome["memberships"]))
        candidate = fragments, selected
        if valid and candidate not in candidates:
            candidates.append(candidate)
    if outcomes and len(candidates) != 1:
        raise InventoryError("native associated requires-expression join is incomplete or ambiguous")
    requires_fragments, selected = candidates[0] if candidates else ([], ())
    requires_fragments = list(requires_fragments)
    referenced_bindings = {}

    def opaque_requires(allow_empty=False):
        if not requires_fragments:
            if allow_empty:
                return None
            raise InventoryError("Clang did not expose a requires-expression spelling")
        fragment = requires_fragments.pop(0)
        normalized = []
        for index, token in enumerate(fragment):
            candidates = referenced_bindings.get(token, binding_names.get(token, set())) if index == 0 or fragment[index - 1] not in {".", "->", "::"} else set()
            if len(candidates) > 1:
                raise InventoryError("ambiguous bound name in Clang requires-expression spelling")
            normalized.append(next(iter(candidates)) if candidates else token)
        return normalized

    def expression(node, *, flat_reference=False):
        kind = clang.kind(node)
        referenced = clang.getCursorReferenced(node)
        binding = bindings.get(key(referenced), bindings.get(key(node)))
        nested = clang.children(node)
        item = {"kind": kind, "type": source.normalize(clang.string(clang.getTypeSpelling(
            clang.getCanonicalType(clang.getCursorType(node)))))}
        if kind == "RequiresExpr" and not nested:
            item["requires"] = opaque_requires()
        if binding is not None:
            item["binding"] = binding
            name = clang.string(clang.getCursorSpelling(referenced))
            if name:
                referenced_bindings.setdefault(name, set()).add(binding)
        else:
            spelling = clang.string(clang.getCursorSpelling(node))
            if spelling:
                item["spelling"] = source.normalize(spelling)
            usr = clang.string(clang.getCursorUSR(clang.getCanonicalCursor(referenced)))
            if usr:
                item["referenced"] = source.normalize(usr)
        if kind == "OverloadedDeclRef" and flat_reference:
            candidates = [clang.string(clang.getCursorUSR(clang.getCanonicalCursor(
                clang.getOverloadedDecl(node, index)))) for index in range(clang.getNumOverloadedDecls(node))]
            if len(candidates) != 1 or any(not candidate for candidate in candidates):
                raise InventoryError("Clang did not expose associated-constraint reference candidates")
            item["overloads"] = sorted({source.normalize(candidate) for candidate in candidates})
        if kind.endswith("Literal") or kind in {"CXXBoolLiteralExpr", "CXXNullPtrLiteralExpr"}:
            literal_tokens = clang.tokens(node)
            if not literal_tokens:
                raise InventoryError("Clang did not expose a constraint literal")
            item["literal"] = [literal_tokens[0]["spelling"]]
            if kind == "StringLiteral":
                for token in literal_tokens[1:]:
                    if token["kind"] != 3:  # CXToken_Literal; adjacent string tokens concatenate.
                        break
                    item["literal"].append(token["spelling"])
        elif kind == "UnaryExpr":
            # The trait keyword comes from the native expression's spelling
            # range, including its macro definition rather than call-site text.
            native_tokens = clang.tokens(node)
            if not native_tokens:
                raise InventoryError("Clang did not expose a constraint unary trait")
            item["trait"] = native_tokens[0]["spelling"]
        elif kind == "UnexposedExpr" and not nested and binding is None and not item.get("referenced"):
            raise InventoryError("Clang did not expose a constraint expression")
        item["children"] = [expression(child) for child in nested]
        return item

    constraint_nodes = [child for child, is_constraint in zip(expressions, selected) if is_constraint]
    if constraint_nodes or requires_fragments:
        ensure_bindings()
    result = [{"kind": "expression", "ast": expression(child, flat_reference=bool(clang.isReference(child.kind)))}
              for child in constraint_nodes]
    # CINDEX can flatten a requires-expression into references while omitting
    # dependent member names. Preserve the compiler-rendered requirement body
    # as well as its exposed native children.
    while True:
        requirement = opaque_requires(allow_empty=True)
        if requirement is None:
            break
        result.append({"kind": "requires-expression", "tokens": requirement})
    for child in children:
        if clang.kind(child) not in PARAMETER_KINDS | {"ParmDecl"}:
            continue
        concept_refs = []
        parameter_extent = source.extent(clang, child)
        bound_offset = clang.location(clang.getCursorLocation(child))["offset"]

        def concepts(node):
            location = source.location(clang.location(clang.getCursorLocation(node)))
            if location["file"] == parameter_extent["begin"]["file"] and not (
                    parameter_extent["begin"]["offset"] <= location["offset"] <= bound_offset):
                return
            referenced = clang.getCursorReferenced(node)
            if clang.kind(referenced) == "ConceptDecl":
                usr = clang.string(clang.getCursorUSR(clang.getCanonicalCursor(referenced)))
                if usr not in concept_refs:
                    concept_refs.append(usr)
            for nested in clang.children(node):
                concepts(nested)

        concepts(child)
        if concept_refs:
            ensure_bindings()
            constraint_tokens = clang.tokens(child, annotate=True)
            # Source before the bound name contains the concept and its args,
            # but not the parameter name or its default initializer.
            head_tokens = [token for token in constraint_tokens if token["location"]["offset"] < bound_offset]
            result.append({"kind": "type-constraint", "concepts": concept_refs,
                           "tokens": [normalize(token) for token in head_tokens]})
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
            spelling_anchor = source.location(clang.location(clang.getCursorLocation(parent), spelling=True))
            if spelling_anchor != item["anonymous_anchor"]:
                item["spelling_anchor"] = spelling_anchor
        contexts.append(item)
        parent = clang.getCursorSemanticParent(parent)
    return list(reversed(contexts))


def _source_pattern(clang, cursor, source):
    unit = clang.Cursor_getTranslationUnit(cursor)
    epoch = clang._unit_epochs[unit]
    if source.specialization_epoch != epoch:
        source.source_specializations.clear()
        source.system_specialization_parents.clear()
        # Native declaration traversal exposes explicit specializations, while
        # implicit callable instances are reached through references or hidden
        # lambda classes. Record genuine source declarations before resolving
        # any reference, even when macros give every location the same anchor.
        pending = clang.children(clang.getTranslationUnitCursor(unit))
        while pending:
            node = pending.pop()
            if clang.Location_isInSystemHeader(clang.getCursorLocation(node)):
                continue
            kind = clang.kind(node)
            if kind in {"CompoundStmt", "CXXTryStmt"}:
                continue
            if kind in FUNCTION_KINDS:
                origin = clang.getSpecializedCursorTemplate(node)
                if origin.kind and clang.kind(origin) not in {"InvalidFile", "NoDeclFound"}:
                    canonical = clang.getCanonicalCursor(node)
                    source.source_specializations.add((canonical.kind, canonical.xdata, *canonical.data))
            pending.extend(clang.children(node))
        source.specialization_epoch = epoch
    def same_source_name(left, right):
        return all(source.location(clang.location(clang.getCursorLocation(left), spelling=spelling)) ==
                   source.location(clang.location(clang.getCursorLocation(right), spelling=spelling))
                   for spelling in (False, True))

    def anchored(left, right):
        if same_source_name(left, right):
            return True
        definition, source_definition = clang.getCursorDefinition(left), clang.getCursorDefinition(right)
        if clang.kind(definition) not in FUNCTION_KINDS or clang.kind(source_definition) not in FUNCTION_KINDS:
            return False
        # An out-of-line instance can canonicalize at its definition while the
        # source template canonicalizes at an earlier declaration. Definition
        # names, including spelling locations, must still match natively.
        return bool(clang.location(clang.getCursorLocation(definition))["file"]
                    and clang.location(clang.getCursorLocation(definition), spelling=True)["file"]
                    and same_source_name(definition, source_definition))

    seen = set()
    while (cursor.kind, cursor.xdata, *cursor.data) not in seen:
        seen.add((cursor.kind, cursor.xdata, *cursor.data))
        canonical = clang.getCanonicalCursor(cursor)
        # System headers are excluded from ordinary source traversal, but may
        # declare explicit specializations referenced by first-party code.
        # Visit only this actual namespace occurrence, never the canonical
        # namespace shared by separate blocks or an instantiated record.
        parent = clang.getCursorSemanticParent(canonical)
        parent_key = (parent.kind, parent.xdata, *parent.data)
        if (clang.Location_isInSystemHeader(clang.getCursorLocation(canonical))
                and clang.kind(parent) in {"Namespace", "TranslationUnit"}
                and parent_key not in source.system_specialization_parents):
            source.system_specialization_parents.add(parent_key)
            for declaration in clang.children(parent):
                if clang.kind(declaration) not in FUNCTION_KINDS:
                    continue
                origin = clang.getSpecializedCursorTemplate(declaration)
                if origin.kind and clang.kind(origin) not in {"InvalidFile", "NoDeclFound"}:
                    declared = clang.getCanonicalCursor(declaration)
                    source.source_specializations.add((declared.kind, declared.xdata, *declared.data))
        if (canonical.kind, canonical.xdata, *canonical.data) in source.source_specializations:
            break
        specialized = clang.getSpecializedCursorTemplate(canonical)
        candidates, matched, followed_chain, explicit_source = set(), False, False, False
        while specialized.kind and clang.kind(specialized) not in {"InvalidFile", "NoDeclFound"}:
            if len(candidates) >= 64:
                raise InventoryError("native source-specialization chain exceeds its 64-candidate bound")
            candidate = clang.getCanonicalCursor(specialized)
            native = candidate.kind, candidate.xdata, *candidate.data
            if native in candidates:
                raise InventoryError("native source-specialization chain contains a cycle")
            if native in source.source_specializations:
                explicit_source = True
                break
            candidates.add(native)
            if anchored(canonical, specialized):
                cursor, matched = specialized, True
                break
            # A member-template instance first points to the FunctionTemplate
            # of an instantiated class. It may have no definition. Follow its
            # native member-template origin, but never adopt an intermediate
            # cursor without the original declaration/definition-name anchors.
            if clang.kind(specialized) != "FunctionTemplate":
                break
            followed_chain = True
            specialized = clang.getSpecializedCursorTemplate(specialized)
        if not matched:
            if followed_chain and not explicit_source:
                raise InventoryError("native source-specialization chain has no anchored original declaration or definition")
            break
    return cursor


def _identity(clang, cursor, source):
    canonical = clang.getCanonicalCursor(_source_pattern(clang, cursor, source))
    usr = source.normalize(clang.string(clang.getCursorUSR(canonical)))
    if not usr:
        raise InventoryError("function cursor has no canonical Clang USR")
    contexts = _contexts(clang, canonical, source)
    anchors = [({"expansion": item["anonymous_anchor"], "spelling": item["spelling_anchor"]}
                if "spelling_anchor" in item else item["anonymous_anchor"])
               for item in contexts if "anonymous_anchor" in item]
    # Clang USRs also collide for certain dependent member-pointer overloads.
    # Canonical type spelling retains their const/ref/type distinctions.
    type_information = _source_type(clang, canonical, source)
    key = {"usr": usr, "canonical_type": type_information["canonical_signature"],
           "constraints": _constraint_key(clang, canonical, source),
           "template_constraints": [item["constraints"] for item in contexts if "constraints" in item],
           "anonymous_contexts": anchors}
    if clang.getCursorLinkage(canonical) in {1, 2}:  # NoLinkage / Internal
        location = source.location(clang.location(clang.getCursorLocation(canonical)))
        key["internal_source"] = location["file"]
    identifier = "clang:" + digest(key)
    epoch = clang._unit_epochs[clang.Cursor_getTranslationUnit(canonical)]
    if source.identity_epoch != epoch:
        source.identities.clear()
        source.identity_epoch = epoch
    native = (canonical.kind, canonical.xdata, *canonical.data)
    previous = source.identities.setdefault(identifier, native)
    if previous != native:
        raise InventoryError(f"distinct canonical Clang declarations share an inventory identity: {usr}")
    return identifier, usr, contexts


def _source_type(clang, cursor, source):
    """Keep directly spelled defaulted declarations independent of lazy inference.

    Clang evaluates an implicit special-member exception specification on use.
    Source tokens and preprocessing ranges establish that no explicit exception
    specification was supplied; macro-obscured declarations remain strict.
    """
    unit = clang.Cursor_getTranslationUnit(cursor)
    epoch = clang._unit_epochs[unit]
    if source.type_epoch != epoch:
        source.type_cache.clear()
        source.type_macros.clear()
        source.type_macros_loaded = False
        source.type_epoch = epoch
    key = (cursor.kind, cursor.xdata, *cursor.data)
    if key in source.type_cache:
        return source.type_cache[key]
    type_ = clang.getCursorType(cursor)
    signature = source.normalize(clang.string(clang.getTypeSpelling(type_)))
    canonical = source.normalize(clang.string(clang.getTypeSpelling(clang.getCanonicalType(type_))))
    specification = clang.getCursorExceptionSpecificationType(cursor)
    implicit = False
    if specification in {4, 5, 6, 7} and (clang.CXXMethod_isDefaulted(cursor)
                                          or clang.declaration(cursor).endswith("= default")):
        tokens = [token["spelling"] for token in clang.tokens(cursor)]
        extent = source.extent(clang, cursor)
        begin, end = extent["begin"], extent["end"]
        filename = begin["file"]
        if not source.type_macros_loaded:
            for node in clang.children(clang.getTranslationUnitCursor(unit)):
                if clang.kind(node) == "macro expansion":
                    expansion = source.extent(clang, node)
                    source.type_macros.setdefault(expansion["begin"]["file"], []).append(
                        (expansion["begin"]["offset"], expansion["end"]["offset"]))
            source.type_macros_loaded = True
        macro_overlap = any(left < end["offset"] and right >= begin["offset"]
                            for left, right in source.type_macros.get(filename, []))
        implicit = (tokens[-2:] == ["=", "default"] and "noexcept" not in tokens
                    and "throw" not in tokens and not macro_overlap)
    if implicit:
        for suffix in (" noexcept", " noexcept(false)", " noexcept(true)"):
            signature = signature.removesuffix(suffix)
            canonical = canonical.removesuffix(suffix)
    result = {"signature": signature, "canonical_signature": canonical,
              "implicit_defaulted_exception": implicit}
    source.type_cache[key] = result
    return result


def source_function_type(clang, cursor, source):
    """Return source-level type spellings, excluding lazy defaulted inference.

    The cursor must belong to a live translation unit. Raw evaluated types stay
    available through the native API and report ``type_observations`` records.
    """
    return dict(_source_type(clang, _source_pattern(clang, cursor, source), source))


def _function(clang, cursor, source, macros_by_file, is_lambda=False):
    identifier, usr, contexts = _identity(clang, cursor, source)
    kind = clang.kind(cursor)
    name = clang.string(clang.getCursorSpelling(cursor))
    # Share only display paths within this declaration. A later cursor can see a retargeted symlink.
    paths = {}
    location = source.location(clang.location(clang.getCursorLocation(cursor)), paths=paths)
    spelling = source.location(clang.location(clang.getCursorLocation(cursor), spelling=True), paths=paths)
    extent = source.extent(clang, cursor, paths=paths)
    type_ = clang.getCursorType(cursor)
    source_type = _source_type(clang, cursor, source)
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
    observed_parents, parent = [], clang.getCursorSemanticParent(cursor)
    while parent.kind and clang.kind(parent) not in {"TranslationUnit", "InvalidFile", "NoDeclFound"}:
        observed_parents.append(clang.string(clang.getCursorSpelling(parent)) or "(anonymous)")
        parent = clang.getCursorSemanticParent(parent)
    observed_qualified = "::".join([*reversed(observed_parents), name])
    # The public deleted predicate applies only to CXXMethodDecl. Clang's
    # semantic declaration printer also retains deletion of a free function,
    # including deletion introduced by a macro or a C++26 diagnostic reason.
    printed = clang.declaration(cursor)
    deleted_free = bool(re.search(r'= delete(?:\("(?:\\.|[^"\\])*"\))?$', printed))
    if clang.CXXMethod_isDeleted(cursor) or deleted_free:
        classification = "deleted"
    elif clang.CXXMethod_isDefaulted(cursor) or printed.endswith("= default"):
        classification = "defaulted"
    else:
        classification = "definition" if clang.isCursorDefinition(cursor) else "declaration-only"
    # Physical ranges preserve redeclaration ownership even when spelling and
    # expansion locations differ for a macro-generated declaration.
    declaration = {"location": location, "spelling_location": spelling, "extent": extent,
                   "is_definition": bool(clang.isCursorDefinition(cursor)) or classification in {"defaulted", "deleted"},
                   "classification": classification}
    provenance = [macro for macro in macros_by_file.get(location["file"], ())
                  if macro["begin"] <= location["offset"] <= macro["end"]]
    return {"id": identifier, "usr": usr, "kind": "LambdaCallOperator" if is_lambda else kind,
            "qualified_name": source.normalize(qualified),
            "display_name": source.normalize(clang.string(clang.getCursorDisplayName(cursor))),
            "signature": source_type["signature"],
            "canonical_signature": source_type["canonical_signature"],
            "result_type": source.normalize(clang.string(clang.getTypeSpelling(clang.getCursorResultType(cursor)))),
            "parameters": parameters, "template_parameters": template_parameters,
            "template_context": [item for item in contexts if item["kind"] in TEMPLATE_KINDS],
            "contexts": contexts, "classification": classification,
            "qualifiers": {"const": bool(clang.CXXMethod_isConst(cursor)),
                           "static": bool(clang.CXXMethod_isStatic(cursor)),
                           "ref": {0: "none", 1: "&", 2: "&&"}[clang.Type_getCXXRefQualifier(type_)],
                           "exception_specification": (6 if source_type["implicit_defaulted_exception"]
                                                       else clang.getCursorExceptionSpecificationType(cursor))},
            "implicit_defaulted_exception": source_type["implicit_defaulted_exception"],
            "type_observations": [{"signature": source.normalize(clang.string(clang.getTypeSpelling(type_))),
                                   "canonical_signature": source.normalize(clang.string(clang.getTypeSpelling(clang.getCanonicalType(type_)))),
                                   "qualified_name": observed_qualified,
                                   "display_name": clang.string(clang.getCursorDisplayName(cursor)),
                                   "exception_specification": clang.getCursorExceptionSpecificationType(cursor)}],
            "access": {0: "none", 1: "public", 2: "protected", 3: "private"}[clang.getCXXAccessSpecifier(cursor)],
            "annotation_required": True, "declarations": [declaration],
            "macro_provenance": provenance, "references": []}


def _merge(entries, incoming):
    if incoming["classification"] == "defaulted":
        for declaration in incoming["declarations"]:
            location = declaration["location"]
            key = (incoming["usr"], incoming["kind"], location["file"], location["offset"])
            previous_id = entries.defaulted_declarations.setdefault(key, incoming["id"])
            if previous_id != incoming["id"]:
                raise InventoryError(f"conflicting defaulted declaration type {incoming['usr']}")
    previous = entries.get(incoming["id"])
    if previous is None:
        entries[incoming["id"]] = incoming
        return
    for key in ("qualified_name", "canonical_signature", "kind", "qualifiers", "implicit_defaulted_exception"):
        if previous[key] != incoming[key]:
            raise InventoryError(f"conflicting canonical identity {incoming['usr']}: {key}")
    if incoming["implicit_defaulted_exception"]:
        evaluated = {item["canonical_signature"] for item in [*previous["type_observations"], *incoming["type_observations"]]
                     if item["exception_specification"] not in {6, 7, 8}}
        if len(evaluated) > 1:
            raise InventoryError(f"conflicting inferred exception specification {incoming['usr']}")
    for key in ("declarations", "macro_provenance", "references", "translation_units", "type_observations"):
        for item in incoming[key]:
            if item not in previous[key]:
                previous[key].append(item)
    # Prefer definition-owned parameter names and source spelling.
    if incoming["classification"] != "declaration-only":
        for key in ("classification", "parameters", "template_parameters", "signature", "result_type"):
            previous[key] = incoming[key]
    entries[incoming["id"]] = previous


def _source_nodes(clang, tu, source, *, child_replay=None):
    """Yield actual source AST nodes with their callable owner and lambda flag."""
    root = clang.getTranslationUnitCursor(tu.handle)
    visited_lambdas, visited_functions = set(), set()

    def walk(cursor, owner=None, is_lambda=False):
        kind = clang.kind(cursor)
        if kind in FUNCTION_KINDS:
            cursor = _source_pattern(clang, cursor, source)
            kind = clang.kind(cursor)
            cursor_key = (cursor.kind, cursor.xdata, *cursor.data)
            if cursor_key in visited_functions:
                return
            visited_functions.add(cursor_key)
        location = clang.getCursorLocation(cursor)
        if clang.Location_isInSystemHeader(location):
            return
        if kind in FUNCTION_KINDS:
            if source.exclusion(clang.location(location)["file"]):
                yield cursor, None, is_lambda
                return
            owner = cursor
        elif kind == "LambdaExpr" and not source.exclusion(clang.location(location)["file"]):
            lambda_key = (cursor.kind, cursor.xdata, *cursor.data)
            if lambda_key in visited_lambdas:
                return
            visited_lambdas.add(lambda_key)
            # Lambda call operators are not children of LambdaExpr in libclang.
            # They ARE children of its actual closure type declaration.
            closure = clang.getTypeDeclaration(clang.getCursorType(cursor))
            for child in clang.children(closure):
                if clang.kind(child) in FUNCTION_KINDS and clang.string(clang.getCursorSpelling(child)) == "operator()":
                    yield from walk(child, None, True)
                    body = next((node for node in clang.children(child) if clang.kind(node) == "CompoundStmt"), None)
                    if body is not None:
                        captures = clang.getRange(clang.getRangeStart(clang.getCursorExtent(cursor)),
                                                  clang.getRangeStart(clang.getCursorExtent(body)))
                        # libclang can flatten a capture-initializer LambdaExpr
                        # into its body during child visitation. AST annotations
                        # on its capture tokens still expose the actual cursor.
                        for token in clang.tokens(cursor, captures, annotate=True):
                            if clang.kind(token["cursor"]) == "LambdaExpr":
                                yield from walk(token["cursor"], owner)
            for child in clang.children(cursor):
                if clang.kind(child) not in {"ParmDecl", "CompoundStmt"}:
                    yield from walk(child, owner)
            return
        yield cursor, owner, is_lambda
        # Different pruning or a nested callable can break preorder alignment.
        # Only the very same parent object can supply this expansion.
        if child_replay and child_replay[0][0] is not cursor:
            child_replay.clear()
        children = child_replay.popleft()[1] if child_replay else clang.children(cursor)
        for child in children:
            # Preprocessor records are handled above, avoiding predefined macros.
            if clang.kind(child) not in {"macro definition", "macro expansion", "inclusion directive"}:
                yield from walk(child, owner)

    for cursor in clang.children(root):
        if clang.kind(cursor) not in {"macro definition", "macro expansion", "inclusion directive"}:
            yield from walk(cursor)


def function_cursors(clang, tu, source, *, child_replay=None):
    """Yield (cursor, is_lambda) under the same source policy as the inventory.

    Use only while ``tu`` is live. This includes hidden capture-initializer
    lambdas and never generates a parallel identity/traversal interpretation.
    Type recovery can supply a TU-local deque of (parent, children) pairs
    from its preorder loop walk while this iterator is suspended at a yield.
    """
    for cursor, owner, is_lambda in _source_nodes(clang, tu, source, child_replay=child_replay):
        if clang.kind(cursor) in FUNCTION_KINDS and not source.exclusion(clang.location(clang.getCursorLocation(cursor))["file"]):
            yield cursor, is_lambda


def _definition_selection(selected_definitions):
    if (not isinstance(selected_definitions, tuple) or len(selected_definitions) > 128
            or any(not isinstance(item, str) or not re.fullmatch(r"clang:[0-9a-f]{64}", item)
                   for item in selected_definitions)
            or len(set(selected_definitions)) != len(selected_definitions)):
        raise InventoryError("selected definitions must be a tuple of distinct canonical function IDs")
    return selected_definitions


def selected_definition_cursors(clang, tu, source, selected_definitions):
    """Resolve explicitly selected supporting definitions through native references.

    This does not expand annotation scope. Only references in inventoried source
    functions and selected supporting definitions can introduce a candidate.
    Cursors are valid only during the original TU lifetime; persistent records
    retain source identities and actual instantiation facts, never pointers.
    """
    _definition_selection(selected_definitions)
    if not tu.handle or tu.handle.value not in clang._unit_epochs:
        raise InventoryError("selected definitions require the original live translation unit")
    if not selected_definitions:
        return []
    wanted, found, visited, pending = set(selected_definitions), {}, set(), []
    for cursor, _ in function_cursors(clang, tu, source):
        pending.append(cursor)
    while pending:
        node = pending.pop()
        native = (node.kind, node.xdata, *node.data)
        if native in visited:
            continue
        visited.add(native)
        if len(visited) > 200000:
            raise InventoryError("selected definition reference closure exceeds its node bound")
        referenced = clang.getCursorReferenced(node)
        if clang.kind(referenced) in FUNCTION_KINDS:
            identifier, usr, _ = _identity(clang, referenced, source)
            if identifier in wanted:
                definition = clang.getCursorDefinition(referenced)
                if clang.kind(definition) not in FUNCTION_KINDS or not clang.isCursorDefinition(definition):
                    if (clang.CXXMethod_isDefaulted(referenced) and not clang.CXXMethod_isDeleted(referenced)):
                        definition = referenced
                    else:
                        raise InventoryError("selected callable has no authoritative native definition: " + identifier)
                if _identity(clang, definition, source)[0] != identifier:
                    raise InventoryError("selected native declaration and definition identities differ")
                location = clang.getCursorLocation(definition)
                exclusion = ("system-header" if clang.Location_isInSystemHeader(location)
                             else source.exclusion(clang.location(location)["file"]))
                if not exclusion:
                    raise InventoryError("selected supporting definition is already in annotation scope")
                canonical = clang.getCanonicalCursor(definition)
                key = (canonical.kind, canonical.xdata, *canonical.data)
                if identifier in found and found[identifier][2] != key:
                    raise InventoryError("selected source identity has ambiguous native instantiations: " + identifier)
                if identifier not in found:
                    specialized = clang.getSpecializedCursorTemplate(definition)
                    record = {"id": identifier, "usr": usr, "kind": clang.kind(definition),
                              "selected_usr": clang.string(clang.getCursorUSR(definition)),
                              "canonical_selected_usr": clang.string(clang.getCursorUSR(canonical)),
                              "specialized_template_usr": clang.string(clang.getCursorUSR(specialized)),
                              "signature": clang.string(clang.getTypeSpelling(clang.getCursorType(definition))),
                              "canonical_signature": clang.string(clang.getTypeSpelling(
                                  clang.getCanonicalType(clang.getCursorType(definition)))),
                              "location": source.location(clang.location(location)),
                              "spelling_location": source.location(clang.location(location, spelling=True)),
                              "extent": source.extent(clang, definition), "annotation_exclusion": exclusion,
                              "is_definition": bool(clang.isCursorDefinition(definition)),
                              "defaulted": bool(clang.CXXMethod_isDefaulted(definition)),
                              "deleted": bool(clang.CXXMethod_isDeleted(definition))}
                    if not record["selected_usr"] or not record["location"]["file"]:
                        raise InventoryError("selected definition has no native USR/source anchor")
                    filename = source.absolute(record["location"]["file"])
                    record["definition_buffer"] = {"path": source.path(filename), "sha256": hashlib.sha256(
                        clang.file_contents(tu.handle, filename)).hexdigest()}
                    found[identifier] = (definition, record, key)
                    pending.append(definition)
        pending.extend(child for child in clang.children(node)
                       if clang.kind(child) not in {"macro definition", "macro expansion", "inclusion directive"})
    if wanted != set(found):
        raise InventoryError("selected definitions are not uniquely referenced in this TU: " + ", ".join(sorted(wanted - set(found))))
    return [(found[identifier][0], found[identifier][1]) for identifier in sorted(found)]


def _extract(clang, tu, source, translation_unit):
    root = clang.getTranslationUnitCursor(tu.handle)
    entries, excluded, owners = _Entries(), {}, {}
    seen_references = set()
    macros_by_file = defaultdict(list)
    macro_exclusion = cache(source.exclusion)
    for cursor in clang.children(root):
        if clang.kind(cursor) == "macro expansion":
            location = clang.location(clang.getCursorLocation(cursor))
            if macro_exclusion(location["file"]):
                continue
            extent = source.extent(clang, cursor)
            referenced = clang.getCursorReferenced(cursor)
            macro = {"name": clang.string(clang.getCursorSpelling(cursor)),
                     "expansion": source.location(location),
                     "definition": source.location(clang.location(clang.getCursorLocation(referenced))),
                     "begin": extent["begin"]["offset"], "end": extent["end"]["offset"]}
            macros_by_file[macro["expansion"]["file"]].append(macro)
    for cursor, owner, is_lambda in _source_nodes(clang, tu, source):
        kind = clang.kind(cursor)
        if kind in FUNCTION_KINDS:
            physical = clang.location(clang.getCursorLocation(cursor))
            exclusion = source.exclusion(physical["file"])
            if exclusion:
                excluded[exclusion] = excluded.get(exclusion, 0) + 1
                continue
            entry = _function(clang, cursor, source, macros_by_file, is_lambda)
            entry["translation_units"] = [translation_unit]
            for observation in entry["type_observations"]:
                observation["translation_unit"] = translation_unit
            _merge(entries, entry)
            owners[(cursor.kind, cursor.xdata, *cursor.data)] = entries[entry["id"]]
        elif owner is not None and kind in {"CallExpr", "DeclRefExpr", "MemberRefExpr"}:
            referenced = clang.getCursorReferenced(cursor)
            if clang.kind(referenced) in FUNCTION_KINDS:
                physical = clang.location(clang.getCursorLocation(cursor))
                identifier, usr, _ = _identity(clang, referenced, source)
                location = source.location(physical)
                external = bool(source.exclusion(clang.location(clang.getCursorLocation(referenced))["file"]))
                entry = owners[(owner.kind, owner.xdata, *owner.data)]
                # Match full reference equality within the merged owner, even at shared macro locations.
                key = (entry["id"], identifier, usr, location["file"], location["line"],
                       location["column"], location["offset"], external)
                if key not in seen_references:
                    seen_references.add(key)
                    entry["references"].append({"id": identifier, "usr": usr, "location": location, "external": external})
    return entries, excluded


@lru_cache(maxsize=8)
def _resource_directory(compiler, executable_sha256):
    result = subprocess.run([compiler, "-print-resource-dir"], capture_output=True, text=True, check=True)
    directory = Path(result.stdout.strip()).resolve(strict=True)
    if not (directory / "include/stddef.h").is_file():
        raise InventoryError(f"Clang resource directory has no builtin stddef.h: {directory}")
    return str(directory)


def _raw_arguments(command):
    if not isinstance(command, dict) or not all(isinstance(command.get(key), str) and command[key]
                                               for key in ("directory", "file")):
        raise InventoryError("each compilation command needs nonempty directory and file strings")
    if "arguments" in command:
        arguments = command["arguments"]
    else:
        if not isinstance(command.get("command"), str):
            raise InventoryError("compilation command needs arguments or a command string")
        try:
            arguments = shlex.split(command["command"])
        except ValueError as error:
            raise InventoryError("invalid compilation command quoting: " + str(error)) from error
    if not isinstance(arguments, list) or not arguments or not all(isinstance(arg, str) for arg in arguments):
        raise InventoryError("compilation arguments must be a nonempty array of strings")
    if any("\0" in value for value in [command["directory"], command["file"], *arguments]):
        raise InventoryError("compilation command paths and arguments must not contain NUL bytes")
    return arguments


_SANITIZED_DEBUG = ("-g", "-fsanitize=address", "-fsanitize=undefined", "-fsanitize=vptr")
_RELWITHDEBINFO = ("-O2", "-g", "-DNDEBUG")


def _configured_mode(flags, mode_flags):
    """Validate the declared mode without synthesizing flags for the driver."""
    mode = tuple(mode_flags)
    if len(mode) == 1 and re.fullmatch(r"-O[0-3]", mode[0]):
        # Optimization-only manifests historically leave debug info and macros to CMake.
        selected = tuple(f for f in flags if f.startswith(("-O", "-fsanitize")))
    elif mode in (_SANITIZED_DEBUG, _RELWITHDEBINFO):
        selected = tuple(f for f in flags if f == "-g" or f.startswith(("-O", "-fsanitize"))
                         or re.match(r"-[DU]\s*NDEBUG\b", f))
    else:
        raise InventoryError("unsupported configured mode flags")
    if selected != mode:
        raise InventoryError("configured command disagrees with profile mode")


def _configured_flags(arguments, filename, directory, profile, mode_flags, target, cpu, driver):
    """Replay a single CMake C++ configuration without applying smoke overrides."""
    compiler = Path(arguments[0])
    if not compiler.is_absolute() or compiler.name != "clang++" or compiler.resolve() != Path(driver):
        raise InventoryError("configured command needs the pinned absolute clang++ driver")
    if (len(arguments) < 3 or arguments[-2] != "-c"
            or (directory / arguments[-1]).resolve() != filename):
        raise InventoryError("configured command must end in -c and the named source")
    flags = arguments[1:-2]
    if len(flags) >= 2 and flags[-2] == "-o" and not flags[-1].startswith("-"):
        flags = flags[:-2]
    _configured_mode(flags, mode_flags)
    for prefix, expected in (("-std=", profile), ("--target=", target), ("-march=", cpu)):
        if [flag for flag in flags if flag.startswith(prefix)] != [prefix + expected]:
            raise InventoryError("configured command disagrees with profile for " + prefix)
    # Restrict this route to plain CMake flags. In particular, do not strip
    # unknown options or let another input, config file or language override in.
    for i, flag in enumerate(flags):
        if flag == "-isystem" and i + 1 < len(flags) and Path(flags[i + 1]).is_absolute():
            continue
        if i and flags[i - 1] == "-isystem" and Path(flag).is_absolute():
            continue
        if len(flag) > 2 and flag.startswith(("-D", "-U", "-I")):
            continue
        if re.fullmatch(r"-W[\w=#-]+", flag) or flag.startswith(("-std=", "--target=", "-march=", "-O")):
            continue
        if flag not in mode_flags and flag not in {
                "-fstack-clash-protection", "-fno-semantic-interposition", "-fvisibility=hidden", "-gz", "-g"}:
            raise InventoryError("unsupported configured compiler argument: " + flag)
    return flags


def _arguments(command, root, profile, mode_flags, target, cpu, resource_directory=None, *,
               configured_driver=None):
    arguments = _raw_arguments(command)
    directory = Path(command["directory"])
    directory = (root / directory).resolve() if not directory.is_absolute() else directory.resolve()
    filename = Path(command["file"])
    filename = (directory / filename).resolve() if not filename.is_absolute() else filename.resolve()
    if not arguments or Path(arguments[0]).name in {"ccache", "sccache", "env"}:
        raise InventoryError("compilation database needs an unwrapped compiler command")
    if configured_driver is not None:
        if resource_directory is None:
            raise InventoryError("configured command requires the pinned Clang resource directory")
        flags = _configured_flags(arguments, filename, directory, profile, mode_flags, target, cpu,
                                  configured_driver)
        return filename, [*flags, "-resource-dir=" + resource_directory,
                          "-working-directory=" + str(directory), "-x", "c++"], directory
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
    if resource_directory is None:
        driver = driver_identity()
        resource_directory = _resource_directory(driver["path"], driver["sha256"])
    cleaned += ["-resource-dir=" + resource_directory, "-working-directory=" + str(directory), "-x", "c++", "-std=" + profile,
                "--target=" + target, "-march=" + cpu, *mode_flags]
    return filename, cleaned, directory


def _finish(entries, dependencies, source, *, stream_digest=None):
    snapshots = {}
    for files in dependencies.values():
        for file in files:
            if file["path"] in snapshots and snapshots[file["path"]] != file["sha256"]:
                raise InventoryError(f"source changed between translation units: {file['path']}")
            snapshots[file["path"]] = file["sha256"]

    # Context rows are complete for this profile. Keep only a few path unions
    # and fingerprints so durable inventory can still stream the file records.
    @lru_cache(maxsize=8)
    def dependency_summary(contexts):
        paths = set()

        def records():
            for context in contexts:
                files = dependencies[context]
                paths.update(file["path"] for file in files)
                yield {"translation_unit": context, "files": files}

        fingerprint = digest(list(records())) if stream_digest is None else stream_digest(records())
        return sorted(paths), fingerprint

    for entry in entries.values():
        entry["declarations"].sort(key=lambda item: (item["location"]["file"] or "", item["location"]["offset"]))
        definitions = [item for item in entry["declarations"] if item["is_definition"]]
        entry["owner"] = (definitions or entry["declarations"])[0]["location"]
        entry["ownership"] = "definition" if definitions else "declaration"
        files = {item["location"]["file"] for item in entry["declarations"]}
        entry["source_fingerprint"] = digest([{"path": filename, "sha256": snapshots[filename]} for filename in sorted(files)])
        entry["translation_units"].sort()
        paths, fingerprint = dependency_summary(tuple(entry["translation_units"]))
        entry["dependencies"] = paths.copy()
        entry["dependency_fingerprint"] = fingerprint
        entries[entry["id"]] = entry


def inventory(source_root, compilation_database, profiles, toolchain_lock, *, selected_profiles=None,
              include_prefixes=(".",), exclude_prefixes=(), parse_excluded_translation_units=False, library=None):
    """Inventory supplied translation units; failed profiles expose no partial functions."""
    return _inventory(source_root, compilation_database, profiles, toolchain_lock,
                      selected_profiles=selected_profiles, include_prefixes=include_prefixes,
                      exclude_prefixes=exclude_prefixes,
                      parse_excluded_translation_units=parse_excluded_translation_units, library=library)


class _InventoryChanged(InventoryError):
    """A capture-local inventory no longer matches the requested inputs."""


def _check_inventory_plan(linted, report, commands, declared, selected, command_plan):
    """Compare the ordered request after lint. IR must still check each parsed TU."""
    if (digest(report) != digest({**linted, "profiles": []})
            or list(declared) != [p["id"] for p in linted["profiles"]]
            or selected != {p["id"] for p in linted["profiles"] if p["status"] == "inventoried"}):
        raise _InventoryChanged("source, profiles, scope or toolchain changed after inventory")
    for profile in linted["profiles"]:
        if profile["id"] not in selected:
            continue
        if len(profile["translation_units"]) != len(commands):
            raise _InventoryChanged("compilation commands changed after inventory")
        for command, evidence in zip(commands, profile["translation_units"]):
            _, _, plan = command_plan(command, *declared[profile["id"]])
            if any(key not in evidence or evidence[key] != value for key, value in plan.items()):
                raise _InventoryChanged("compilation commands changed after inventory")


def _check_toolchain(clang, toolchain):
    driver = toolchain["driver_executable"]
    if (driver_identity(driver["path"]) != driver or clang.library_identity() != toolchain["libclang_library"]
            or native_roles.backend_identity() != toolchain["native_role_backend"]):
        raise InventoryError("Clang driver or loaded-library file changed during inventory")


def _inventory(source_root, compilation_database, profiles, toolchain_lock, linted=None, /, *, selected_profiles=None,
               include_prefixes=(".",), exclude_prefixes=(), parse_excluded_translation_units=False,
               library=None, _storage=None):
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
    for command in commands:
        _raw_arguments(command)
    if not isinstance(profile_data, dict) or not isinstance(lock, dict):
        raise InventoryError("profile and toolchain manifests must be JSON objects")
    if profile_data.get("schema_version") != 1 or lock.get("schema_version") != 1:
        raise InventoryError("unsupported profile/toolchain schema version")
    dialects, modes = profile_data.get("dialects"), profile_data.get("modes")
    if (not isinstance(dialects, list) or not dialects or not all(isinstance(value, str) and value for value in dialects)
            or len(set(dialects)) != len(dialects)):
        raise InventoryError("profile dialects must be a nonempty array of distinct strings")
    if (not isinstance(modes, dict) or not modes or not all(isinstance(name, str) and name
            and isinstance(flags, list) and all(isinstance(flag, str) for flag in flags)
            for name, flags in modes.items())):
        raise InventoryError("profile modes must map nonempty names to arrays of argument strings")
    if not isinstance(profile_data.get("cpu"), str) or not isinstance(lock.get("clang_version"), str):
        raise InventoryError("profile cpu and toolchain clang_version must be strings")
    if (profile_data["os"], profile_data["architecture"], profile_data["target"]) != (
            "linux", "x86_64", "x86_64-unknown-linux-gnu"):
        raise InventoryError("this inventory schema supports Linux x86-64 GNU profiles")
    declared = {f"{dialect}-{mode}": (dialect, flags)
                for dialect in profile_data["dialects"] for mode, flags in profile_data["modes"].items()}
    configured = profile_data.get("preserve_compilation_flags", False)
    if type(configured) is not bool or (configured and len(declared) != 1):
        raise InventoryError("preserve_compilation_flags requires a boolean and a single configured profile")
    selected = set(declared) if selected_profiles is None else set(selected_profiles)
    if not selected <= declared.keys():
        raise InventoryError("unknown profile(s): " + ", ".join(sorted(selected - declared.keys())))
    clang = Clang(library)
    library_receipt = clang.library_identity()
    clang_version = clang.string(clang.getClangVersion())
    if lock["clang_version"] not in clang_version.split():
        raise InventoryError(f"libclang version {clang_version!r} differs from lock {lock['clang_version']}")
    driver = driver_identity()
    version_lines = subprocess.run([driver["path"], "--version"], capture_output=True, text=True, check=True).stdout.splitlines()
    if not version_lines:
        raise InventoryError("Clang driver --version returned no version output")
    driver_version = version_lines[0]
    if lock["clang_version"] not in driver_version.split():
        raise InventoryError(f"Clang driver version {driver_version!r} differs from lock {lock['clang_version']}")
    git = ["git", "--no-optional-locks", "-c", "safe.directory=" + str(source.root), "-C", str(source.root)]
    revision = subprocess.run([*git, "rev-parse", "HEAD"],
                              capture_output=True, text=True, check=False)
    dirty = subprocess.run([*git, "status", "--porcelain", "--", "."],
                           capture_output=True, text=True, check=False)
    toolchain = {"libclang": clang_version, "driver": driver_version,
                 "driver_executable": driver, "libclang_library": library_receipt,
                 "resource_directory": _resource_directory(driver["path"], driver["sha256"]),
                 "lock_fingerprint": digest(lock), "native_role_backend": native_roles.backend_identity()}
    report = {"schema_version": 1, "kind": "source-inventory", "source_root": str(source.root),
              "source_revision": revision.stdout.strip() if revision.returncode == 0 else None,
              "source_dirty": bool(dirty.stdout.strip()) if dirty.returncode == 0 else None,
              "toolchain": toolchain,
              "profile_definitions": profile_data,
              "scope": {"include_prefixes": list(include_prefixes), "exclude_prefixes": list(exclude_prefixes),
                        "parse_excluded_translation_units": parse_excluded_translation_units,
                        "whole_library_status": "unexamined; only supplied translation units and their includes are inventoried",
                        "excluded_path_components": sorted(EXCLUDED_PARTS),
                        "compiler_implicit_functions": "excluded by libclang declaration traversal; lambda call operators recovered explicitly"},
              "profiles": []}

    def command_plan(command, dialect, flags):
        filename, arguments, directory = _arguments(
            command, source.root, dialect, flags, profile_data["target"], profile_data["cpu"],
            toolchain["resource_directory"], configured_driver=driver["path"] if configured else None)
        tu_source = Source(source.root, include_prefixes, directory, exclude_prefixes)
        tu_source.native_role_backend = toolchain["native_role_backend"]
        exclusion = source.exclusion(filename)
        name = source.path(filename)
        if exclusion and not parse_excluded_translation_units:
            return filename, tu_source, {"file": name, "status": "excluded", "reason": exclusion}
        # A file can have multiple observing commands with distinct defines/includes.
        return filename, tu_source, {"file": name, "context": name + "#" + digest(arguments)[:16],
                                     "arguments": arguments, "status": "parsed",
                                     "translation_unit_annotation_exclusion": exclusion}

    if linted is not None:
        _check_inventory_plan(linted, report, commands, declared, selected, command_plan)
        return linted

    for profile_id, (dialect, flags) in declared.items():
        result = {"id": profile_id, "status": "unexamined", "reason": "not selected", "functions": [],
                  "translation_units": [], "excluded": {}}
        report["profiles"].append(result)
        if profile_id not in selected:
            continue
        entries, dependencies = (_Entries(), {}) if _storage is None else _storage.profile(profile_id, result)
        result.update(status="inventoried", reason=None)
        try:
            for command in commands:
                filename, tu_source, evidence = command_plan(command, dialect, flags)
                if evidence["status"] == "excluded":
                    result["translation_units"].append(evidence)
                    continue
                context = evidence["context"]
                with clang.parse(filename, evidence["arguments"]) as tu:
                    diagnostics = [{**item, "location": tu_source.location(item["location"])} for item in tu.diagnostics()]
                    evidence["diagnostics"] = diagnostics
                    result["translation_units"].append(evidence)
                    if any(item["severity"] >= 3 for item in diagnostics):
                        result.update(status="unsupported", reason="Clang rejected a translation unit; no partial inventory")
                        break
                    dependencies[context] = sorted((
                        {"path": tu_source.path(path), "sha256": hashlib.sha256(clang.file_contents(tu.handle, path)).hexdigest()}
                        for path in tu.includes()), key=lambda item: item["path"])
                    evidence["dependencies"] = dependencies[context]
                    # Every parsed TU needs the same native read/probe guards,
                    # including wrappers with no role-sensitive declarations.
                    try:
                        tu._native_role_facts = native_roles.capture(clang, tu, tu_source)
                    except native_roles.NativeReplayError as error:
                        raise InventoryError(str(error)) from error
                    extracted, excluded = _extract(clang, tu, tu_source, context)
                    evidence["native_roles"] = tu.native_role_receipt
                    dependencies[context] = sorted([*dependencies[context],
                        *evidence["native_roles"].get("driver_only_dependencies", [])], key=lambda item: item["path"])
                    for entry in extracted.values():
                        _merge(entries, entry)
                    for reason, count in excluded.items():
                        result["excluded"][reason] = result["excluded"].get(reason, 0) + count
                    if _storage is not None:
                        _storage.checkpoint()
            if result["status"] == "inventoried":
                if not dependencies:
                    result.update(status="unexamined", reason="no in-scope translation units")
                else:
                    _finish(entries, dependencies, source, stream_digest=None if _storage is None else _storage.array_digest)
                    result["functions"] = (sorted(entries.values(), key=lambda item: item["id"])
                                           if _storage is None else _storage.functions(profile_id, entries))
                    result["input_fingerprint"] = (digest if _storage is None else _storage.digest)({"profile": profile_data, "lock": lock, "toolchain": toolchain,
                                                          "translation_units": result["translation_units"]})
        except InventoryError as error:
            result.update(status="unsupported", reason=str(error), functions=[])
        except (OSError, RuntimeError) as error:
            result.update(status="tool-error", reason=str(error), functions=[])
    _check_toolchain(clang, toolchain)
    visibility = {}
    for result in report["profiles"]:
        for entry in result["functions"]:
            visibility.setdefault(entry["id"], set()).add(result["id"])
    for result in report["profiles"]:
        for index, entry in enumerate(result["functions"]):
            entry["profile_visibility"] = {other["id"]: ("visible" if other["id"] in visibility[entry["id"]]
                                           else "absent" if other["status"] == "inventoried" else other["status"])
                                           for other in report["profiles"]}
            if _storage is not None:
                result["functions"][index] = entry
    return report
