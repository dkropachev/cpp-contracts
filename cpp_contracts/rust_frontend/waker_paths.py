"""Interpret normal MIR for a guarded Waiting(Option<Waker>) / Ready slot."""

from .effects import at, result, trace_effects
from .frame import check_frame
from .memory import guarded_paths
from .refinement import rust_source


def _require(condition, reason):
    if not condition:
        raise ValueError(reason)


def _ref(place):
    return ("ref", place)


def _mut(place):
    return ("mut", place)


def _core(name, *args):
    return ("call", "core", "std::" + name, *args)


def _deref(place):
    return _core("ops::DerefMut::deref_mut", _mut(place))


def _some(value):
    return ("construct", "std::option::Option", "Some", value)


def _local(caller, callee, *args):
    _require(any(d["kind"] == "internal" and d["target_id"] == callee["target_id"]
                 for d in caller["dependencies"]), "missing selected local call")
    receipt = callee["source_receipt"]
    return ("call", receipt["crate_name"], receipt["def_path"], *args)


def _poll(frame, poll, register, field, release):
    checked = check_frame(frame)
    _require(checked["status"] == "checked", "frame: " + str(checked.get("reason")))
    name = poll["source_receipt"]["def_path"]

    def matches(site):
        trait, method = frame["poll_blocks"][site["repoll"]]["callee"].rsplit("::", 1)
        return method == "poll" and name == f"<{site['lowered_type']} as {trait}>::poll"

    selected, = filter(matches, checked["awaits"].values())
    variant = selected["variant"]
    for key, row in checked["states"].items():
        if row["phase"] != "waiting" or row["variant"] != variant:
            continue
        saved = row["values"][f"s{selected['pin']['saved']}"]
        _require(saved["owned"] and saved["origin"] == selected["producer"], "wrong saved waiter")
        targets = [checked["states"][e["target"]] for e in checked["transitions"] if e["source"] == key]
        _require({(s["phase"], s["variant"]) for s in targets} == {("poll", variant), ("cancel", variant)},
                 "resume or drop reaches another suspension")

    pin = ("arg", 1)
    ticket = result(2)
    common = (_deref(pin),
              _core("option::Option::<T>::take", _mut(at(result(0), "*", field))),
              _core("option::Option::<T>::expect", result(1), _ref(at("string-literal", "*"))),
              _local(poll, register, _ref(ticket), _mut(at(("arg", 2), "*"))),
              _core("task::Poll::<T>::is_pending", _ref(result(3))))
    restore = at(result(6), "*", field)
    finish = _local(poll, release, ticket) if release else _core("mem::drop", ticket)
    expected = {
        common + (("branch", result(4), True), _deref(pin), ("drop", restore),
                  ("write", restore, _some(ticket)), ("return", result(3))),
        common + (("branch", result(4), False), finish, ("return", result(3))),
    }
    paths = trace_effects(poll["source_receipt"]["effects"])["paths"]
    _require({p["events"] for p in paths} == expected, "wrong context, Pending restore or Ready release")
    return selected


def _paths(unit, prefix, receiver, kind):
    """Check exactly the selected location and remove contradictory tag tests.

    A live owner can encounter only Waiting or Ready. After a Ready test
    the second read through the *same* still-held guard must also be Ready.
    """
    graph = unit["source_receipt"]["effects"]
    i = len(prefix)
    guard = result(i + 1)
    head = prefix + (("call", "std", "std::sync::Mutex::<T>::lock", receiver),
                     _core("result::Result::<T, E>::unwrap", result(i)), _deref(guard))
    value = at(result(i + 2), "*")
    if kind == "resolve":
        head += (_core("mem::take", _mut(value)),)
        value = result(i + 3)
    j = len(head)

    def exclude(path):
        events = path["events"]
        # Indexed callers prove which lookup succeeds and which item the
        # shutdown iterator yields. The local rule starts at that item.
        if prefix and kind in ("resolve", "shutdown") and events[:i] != prefix:
            end = (("return", "unit"),) if kind == "shutdown" else (("drop", ("arg", 3)), ("return", False))
            _require(prefix[-1] == ("branch", prefix[-1][1], "Some")
                     and events == prefix[:-1] + (("branch", prefix[-1][1], "None"),) + end,
                     "unsupported lookup or shutdown exit")
            return True
        if events[:j] != head or events[j][:2] != ("branch", value):
            raise ValueError(f"{kind} does not inspect the selected guarded slot")
        tag = events[j][2]
        if tag not in ("Ready", "Waiting"):
            return True
        if kind == "register" and tag == "Ready":
            take = (_deref(guard), _core("mem::take", _mut(at(result(j + 1), "*"))))
            if events[j + 1:j + 3] == take and events[j + 3][:2] == ("branch", result(j + 2)):
                return events[j + 3][2] != tag
        return False

    for path in guarded_paths(graph, exclude=exclude):
        held, = path["guards"]
        _require(held["mutex"] == receiver and held["acquired"] == i + 1 and held["uses"][0] == i + 2,
                 "guard handoff differs from the selected location")
        events = path["events"]
        yield path, events[j][2], events[j + 1:], j + 1, guard, value


def _registration(paths, report):
    seen = set()
    for path, tag, events, index, guard, value in paths:
        release = ("drop", guard)
        if tag == "Ready":
            taken = result(index + 1)
            expected = (_deref(guard), _core("mem::take", _mut(at(result(index), "*"))),
                        ("branch", taken, "Ready"), release,
                        ("return", ("construct", "std::task::Poll", "Ready", at(taken, "Ready", 0))))
            _require(events == expected, "Ready must consume the visible result directly")
            key = "ready"
        else:
            slot = at(value, "Waiting", 0)
            _require(events[0][:2] == ("branch", slot), "wrong registration field")
            get = _core("task::Context::<'a>::waker", _ref(at(("arg", 2), "*")))
            waker = _ref(at(result(index + 1), "*"))
            finish = (release, ("return", ("construct", "std::task::Poll", "Pending")))
            if events[0][2] == "Some":
                key = "replace"
                if events[1:] == finish:
                    report["obsolete"] = True
                else:
                    replace = _core("clone::Clone::clone_from", _mut(at(slot, "Some", 0)), waker)
                    _require(events[1:] == (get, replace) + finish, "unsupported replacement")
            else:
                key = "register"
                store = ("write", slot, _some(result(index + 2)))
                _require(events == (("branch", slot, "None"), get, _core("clone::Clone::clone", waker),
                                    ("drop", slot), store) + finish, "unsupported initial registration")
        report[key] = path["blocks"]
        seen.add(key)
    _require(seen == {"register", "replace", "ready"}, "missing guarded poll arm")


def _notification(paths, report, source, enum, indexed):
    shutdown = source == "shutdown"
    seen = set()
    for path, tag, events, index, guard, value in paths:
        if shutdown:
            _require(("backedge" in path) == indexed, "unexpected shutdown exit")
            if not indexed:
                _require(events[-1] == ("return", "unit"), "missing shutdown return")
                events = events[:-1]
        if tag == "Ready":
            receiver = at(result(index), "*")
            expected = (("drop", guard),) if shutdown else (
                _deref(guard), ("drop", receiver), ("write", receiver, value),
                ("drop", guard), ("drop", ("arg", 3 if indexed else 2)), ("return", False))
            _require(events == expected, "duplicate completion changed the result or notified twice")
            seen.add("duplicate")
            continue

        saved = at(value, "Waiting", 0)
        if shutdown:
            error = result(0) if indexed else ("arg", 2)
            take = _core("option::Option::<T>::take", _mut(saved))
            clone = _core("clone::Clone::clone", _ref(at(error, "*")))
            _require(events[:2] == (take, clone), "shutdown must take the registered waker")
            events = events[2:]
            saved = result(index)
            payload = ("construct", "std::result::Result", "Err", result(index + 1))
            index += 2
        else:
            payload = ("construct", "std::result::Result", "Ok", ("arg", 3 if indexed else 2))
        receiver = at(result(index), "*")
        write = ("write", receiver, ("construct", enum, "Ready", payload))
        _require(events[:4] == (_deref(guard), ("drop", receiver), write, _core("mem::drop", guard)),
                 "resolution must publish Ready on the original guard and unlock")
        events = events[4:]
        _require(events[0][:2] == ("branch", saved), "expected the extracted Option<Waker>")
        arm = events[0][2]
        events = events[1:]
        if arm == "Some":
            target = at(saved, "Some", 0)
            if events[0] in (_core("mem::drop", target), ("drop", target)):
                if source not in report["dropped"]:
                    report["dropped"].append(source)
            else:
                _require(events[0] == _core("task::Waker::wake", target), "wrong notification target")
            events = events[1:]
        if not shutdown:
            # A drop flag switch on the already matched enum may retain
            # syntactic alternatives that cannot execute for Waiting.
            if events[0][:2] == ("branch", value):
                if events[0][2] != "Waiting":
                    continue
                events = events[1:]
            _require(events == (("return", True),), "resolution did not accept the response")
        else:
            _require(not events, "extra operations after shutdown notification")
        seen.add(arm)
        report[source + "." + arm] = path["blocks"]
    _require(seen == {"Some", "None", "duplicate"}, "incomplete notification paths")


def check_paths(bundle, unit, frame, poll, register, resolve, shutdown, default, binding):
    """Bind a single owned slot, either direct or selected by a caller's checked lookup."""
    indexed = binding is not None
    if not indexed:
        slot = _ref(at(("arg", 1), "*"))
        binding = dict(field=0, release=None, prefixes=dict(register=(), resolve=(), shutdown=()),
                       receivers=dict(register=_ref(at(("arg", 1), "*", 0, "*")), resolve=slot, shutdown=slot))
    units = dict(poll=poll, register=register, resolve=resolve, shutdown=shutdown, default=default)
    if indexed:
        units["release"] = binding["release"]
    sources = {name: rust_source(bundle, definition) for name, definition in units.items()}
    sources["frame"] = rust_source(bundle, unit, frame)
    _require(len({s["profile_id"] for s in sources.values()}) == 1
             and len({s["def_hash"] for s in sources.values()}) == len(sources),
             "expected distinct definitions from one Rust profile")
    enum = resolve["source_receipt"]["guarded_take"]["enum"]
    if not indexed:
        _require(all(u["parameters"][0]["type"]["source_type"] == f"&std::sync::Mutex<{enum}>"
                     for u in (resolve, shutdown)), "wrong mutex type")
    _require(default["source_receipt"]["constructor"] == {"enum": enum, "variant": "Free"},
             "mem::take must reset to the empty slot")

    def paths(name):
        return _paths(units[name], binding["prefixes"][name], binding["receivers"][name], name)

    report = dict(obsolete=False, dropped=[],
                  selected=_poll(frame, poll, register, binding["field"], binding["release"]))
    _registration(paths("register"), report)
    for source in ("resolve", "shutdown"):
        _notification(paths(source), report, source, enum, indexed)
    return sources, report
