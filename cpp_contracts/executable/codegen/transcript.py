"""Cross-check retained AnTT BOTH output. No trust in a successful process is inferred."""

import hashlib
import re

from .actions import BackendError

_GLOBAL = ('antt-core: these have no proof, and --allow-axioms (names with no quotes, a comma between two) '
           'does not name them: "Prim.Axiom.ac", "Prim.Axiom.lem"')
_SUMMARY = re.compile(
    r'"([^"\n]+)": ([0-9]+) modules? checked; (?:left for last: [0-9]+ large proofs?; )?'
    r'not checked: 0 files with statements alone, [0-9]+ second files? with the same items; '
    r'not read: [0-9]+ other files?(?:, the folder "[^"\n]+")*'
)
_STATEMENT = re.compile(r'(?:sealed )?"([^"\n]+)"(?: \{[^{}\n]+\})? : (\S.*)')
_CENSUS = re.compile(r'-- it rests on ([0-9]+) other items; '
                     r'items that took an answer from native code: ([0-9]+); axioms: none')


def _require(condition, message):
    if not condition:
        raise BackendError(message)


def _names(values):
    return (isinstance(values, list) and values
            and all(isinstance(v, str) and v and not any(c in v for c in '\n\r"') for v in values)
            and len(set(values)) == len(values))


def _phases(lines, directories):
    """The pinned checker prints a summary per cache, in lookup order."""
    width = len(directories)
    end = 2 * (width + 1)
    _require(len(lines) > end and lines[0] == "kernel: new" and lines[width + 1] == "kernel: proved",
             "missing or reordered BOTH phases")
    first = lines[1:width + 1]
    _require(first == lines[width + 2:end], "kernel input summaries disagree")
    modules = 0
    for path, line in zip(directories, first, strict=True):
        summary = _SUMMARY.fullmatch(line)
        _require(summary and summary[1] == path, "incomplete or different kernel inputs")
        modules += int(summary[2])
    total = re.fullmatch(r"checked: ([1-9][0-9]*) items", lines[end])
    _require(total and modules, "missing checked item total or empty module set")
    return end, int(total[1])


def _sealed_dependency(name, statement):
    """Build the exact Sub view emitted when a later root uses a sealed theorem."""
    module, dot, local = name.rpartition(".")
    head, _, body = statement.partition(" : ")
    if not dot or head != f'"{name}" {{𝓁}}':
        return None
    return (f'sealed {head} : Sub ({body}) '
            f'[Υ "{module}.@{{{local}}}" ↦ "{name}.@unfolding" {{𝓁}} *]')


def kernel_observations(raw, *, directories, roots, whole_exit):
    """Read raw UTF-8 log bytes against independently selected directory and root lists.

    The exit belongs to antt-core, not a launcher. This function does not authenticate
    the log, process, expected statements, or cache contents.
    """
    _require(_names(directories) and _names(roots), "distinct ordered inputs and roots required")
    _require(type(whole_exit) is int and whole_exit in (0, 1), "unrecognized kernel termination")
    _require(isinstance(raw, bytes) and raw.endswith(b"\n") and b"\r" not in raw and b"\0" not in raw,
             "invalid kernel transcript framing")
    try:
        lines = raw.decode("utf-8").split("\n")[:-1]
    except UnicodeDecodeError as exc:
        raise BackendError("invalid kernel transcript encoding") from exc
    end, checked = _phases(lines, directories)
    requested = set(roots)
    declarations, records, diagnostics = {}, [], []
    last_census_index = -1
    for index in range(end + 1, len(lines)):
        line = lines[index]
        _require(not line.startswith(("kernel:", "checked:")) and not re.match(r'^"[^"]+": ', line),
                 "unexpected extra input or kernel phase")
        if line.startswith("antt-core:"):
            diagnostics.append(line)
        match = _STATEMENT.fullmatch(line)
        if match and match[1] in requested:
            name = match[1]
            following = lines[index + 1] if index + 1 < len(lines) else ""
            if line.startswith("sealed ") and following == "" and name in roots[:len(records)]:
                _require(line == _sealed_dependency(name, declarations[name]),
                         "conflicting sealed dependency")
                continue
            _require(declarations.setdefault(name, line) == line, "conflicting requested statement")
            # An earlier or later root can depend on this definition. Such
            # entries print its body instead of a census and do not count.
            definition = following.removeprefix(f'"{name}" = ')
            if definition != following and definition.strip():
                continue
            _require(_CENSUS.fullmatch(following), "missing adjacent axiom-free census")
        if line.startswith("-- it rests on"):
            census = _CENSUS.fullmatch(line)
            statement = _STATEMENT.fullmatch(lines[index - 1])
            _require(census and statement and len(records) < len(roots)
                     and statement[1] == roots[len(records)], "unexpected or reordered theorem census")
            last_census_index = index
            records.append({"name": statement[1], "raw_statement_line": index,
                            "statement": lines[index - 1], "census": line,
                            "dependencies": int(census[1]), "native_dependencies": int(census[2])})
    _require(len(records) == len(roots), "missing requested theorem census")
    _require(diagnostics == ([_GLOBAL] if whole_exit else []), "kernel diagnostics contradict exit")
    trailing = lines[last_census_index + 1:]
    if whole_exit:
        _require(lines[-1] == _GLOBAL and all(line == "" for line in trailing[:-1]),
                 "unexpected terminal kernel output")
    else:
        _require((not trailing and lines[-1] == records[-1]["census"])
                 or (lines[-1] == "passed" and all(line == "" for line in trailing[:-1])),
                 "unexpected terminal kernel output")
    return {"outcome": "unproved", "kernel_exit": whole_exit, "global_rejection": bool(whole_exit),
            "raw_log_sha256": hashlib.sha256(raw).hexdigest(), "checked_items": checked,
            "input_directories": list(directories), "root_records": records}
