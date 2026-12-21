"""Bounded ownership-checked container supervision for preservation components.

Container receipts are runtime observations, never semantic proof verdicts.
Cleanup requires the exact name, nonce, plan label, image and full container ID.
An ambiguous creation followed by missing-name diagnostics remains unresolved.
"""
import hashlib
import json
import os
from pathlib import Path
import re
import secrets
import signal
import subprocess
import time
import traceback


OWNER = "issue15-wrap-source-v2"
NAME_PREFIX = "cpp-contracts-issue15-wrap-v2"
CID_PATTERN = re.compile(r"[0-9a-f]{64}")


class Interrupted(BaseException):
    def __init__(self, number):
        self.number = number


class Deadline(BaseException):
    pass


def file_hash(path, *, check=lambda: None):
    value = hashlib.sha256()
    with Path(path).open("rb") as stream:
        while True:
            check()
            block = stream.read(1024 * 1024)
            if not block:
                return value.hexdigest()
            value.update(block)


def write(path, value):
    path = Path(path)
    temporary = path.with_suffix(path.suffix + ".new")
    with temporary.open("w") as stream:
        json.dump(value, stream, indent=2)
        stream.write("\n")
        stream.flush()
        os.fsync(stream.fileno())
    temporary.replace(path)


def docker_call(argv, timeout, *, log=None):
    """Bound the CLI and reap its process group on timeout or interruption."""
    process = None
    started = time.monotonic()
    reap_budget = min(.25, timeout / 4)
    output = error = b""
    result = {"argv": argv, "timeout_seconds": timeout, "exit_code": None,
              "stdout": "", "stderr": "", "client_reaped": True}
    try:
        process = subprocess.Popen(argv, stdout=log if log else subprocess.PIPE,
                                   stderr=subprocess.STDOUT if log else subprocess.PIPE,
                                   start_new_session=True)
        result["client_pid"] = process.pid
        try:
            output, error = process.communicate(timeout=max(.001, timeout - reap_budget))
        except BaseException as failure:
            try:
                os.killpg(process.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            except OSError as kill_error:
                result["client_kill_error"] = repr(kill_error)
            try:
                output, error = process.communicate(timeout=reap_budget)
            except subprocess.TimeoutExpired:
                result["client_reaped"] = False
            if not isinstance(failure, subprocess.TimeoutExpired):
                failure.launch_action = result
                raise
            result["timeout"] = True
        else:
            result["exit_code"] = process.returncode
    except OSError as failure:
        result["error"] = repr(failure)
    finally:
        result["elapsed_seconds"] = time.monotonic() - started
        result["stdout"] = (output or b"").decode(errors="replace")
        result["stderr"] = (error or b"").decode(errors="replace")
    return result


def missing(result, selector):
    diagnostic = result.get("stderr", "").strip().casefold()
    pattern = r"(?:error(?::| response from daemon:)\s*)?no such (?:object|container):\s*" + re.escape(selector.casefold())
    return (result.get("exit_code") == 1 and result.get("stdout", "").strip() in {"", "[]"}
            and re.fullmatch(pattern, diagnostic) is not None)


def owned(result, request, cid=None):
    if result.get("exit_code") != 0:
        raise ValueError("container inspection failed")
    rows = json.loads(result["stdout"])
    if not isinstance(rows, list) or len(rows) != 1:
        raise ValueError("container inspection is not a single object")
    item = rows[0]
    actual = item["Id"]
    if (not isinstance(actual, str) or not CID_PATTERN.fullmatch(actual)
            or (cid is not None and actual != cid) or item["Name"] != "/" + request["name"]
            or item["Image"] != request["image"]
            or any((item.get("Config", {}).get("Labels") or {}).get(key) != value
                   for key, value in request["labels"].items())
            or type(item["State"]["Running"]) is not bool
            or type(item["State"]["Pid"]) is not int or item["State"]["Pid"] < 0):
        raise ValueError("container identity or state mismatch; no mutation")
    return item


def cleanup_owned(request, state, output, *, deadline, invoke=docker_call,
                  clock=time.monotonic, sleep=time.sleep):
    receipt = {"absent": False, "status": "cleanup started", "actions": [], "terminal": None}
    cid = state.get("cid")
    unknown = bool(state.get("creation_requested")) and not state.get("creation_confirmed", False)
    if cid is not None and (not isinstance(cid, str) or not CID_PATTERN.fullmatch(cid)):
        receipt["malformed_state_cid"] = cid
        cid = None
        unknown = True
    if state.get("creation_confirmed") and cid is None:
        unknown = True
    cidfile = Path(output) / "container.cid"
    if cidfile.is_file():
        value = cidfile.read_text().strip()
        if CID_PATTERN.fullmatch(value):
            if cid is not None and cid != value:
                return {**receipt, "status": "conflicting CID receipts; no mutation"}, 2
            cid = value
        else:
            unknown = True
            receipt["malformed_cid_file"] = value
    receipt["creation_outcome_unknown"] = unknown
    while clock() < deadline:
        selector = cid or request["name"]
        left = deadline - clock()
        if left <= 0:
            break
        result = invoke(["docker", "inspect", "--type", "container", selector], min(2.5, left))
        receipt["actions"].append(result)
        if missing(result, selector):
            if cid is not None or not unknown:
                receipt.update(absent=True, status="absence verified", cid=cid)
                return receipt, 0 if all(row.get("client_reaped", True) for row in receipt["actions"]) else 2
            receipt["missing_name_but_creation_unknown"] = True
        elif result.get("exit_code") == 0:
            try:
                item = owned(result, request, cid)
            except (ValueError, KeyError, TypeError) as failure:
                return {**receipt, "status": "ownership mismatch; no mutation", "error": str(failure)}, 2
            cid = item["Id"]
            receipt["verified_identity"] = {"cid": cid, "name": item["Name"], "labels": request["labels"]}
            if not item["State"]["Running"] and item["State"]["Pid"] == 0:
                receipt["terminal"] = item
                argv = ["docker", "rm", cid]
            else:
                argv = ["docker", "kill", "--signal", "KILL", cid]
            left = deadline - clock()
            if left > 0:
                receipt["actions"].append(invoke(argv, min(2.5, left)))
        else:
            receipt["last_inspect_error"] = result
        sleep(min(.1, max(0, deadline - clock())))
    receipt.update(status="cleanup unresolved at total deadline", cid=cid)
    return receipt, 2


def supervise(config, output, *, validate=lambda check: None, invoke=docker_call,
              clock=time.monotonic, sleep=time.sleep, nonce=None, install_signals=True):
    """One total deadline, durable intent, separate primary/cleanup outcomes."""
    output = Path(output)
    if (output / "supervisor.json").exists() or (output / "container.cid").exists():
        raise ValueError("launcher output already contains an invocation")
    if (not 0 < config["cleanup_seconds"] < config["total_seconds"]
            or config["api_seconds"] <= 0 or config["run_seconds"] <= 0):
        raise ValueError("launcher deadlines must have a positive cleanup reserve")
    started = clock()
    deadline = started + config["total_seconds"]
    operation_deadline = deadline - config["cleanup_seconds"]
    nonce = secrets.token_hex(16) if nonce is None else nonce
    if not re.fullmatch(r"[0-9a-f]{32}", nonce):
        raise ValueError("launcher nonce must be 32 lowercase hex digits")
    request = {"name": NAME_PREFIX + "-" + nonce, "image": config["image"],
               "labels": {"cpp-contracts.owner": OWNER, "cpp-contracts.nonce": nonce,
                          "cpp-contracts.plan": config["plan_sha256"]}}
    state = {"request": request, "creation_requested": False, "creation_confirmed": False,
             "phase": "preflight", "actions": [], "total_seconds": config["total_seconds"],
             "scope": "runtime supervision only; no proof verdict", "primary_exit_code": 1}
    previous = {}
    primary = 1
    cleanup_code = 2
    def check():
        if clock() >= operation_deadline:
            raise Deadline()
    def stop(number, frame):
        if number == signal.SIGALRM:
            raise Deadline()
        raise Interrupted(number)
    def call(argv, *, log=None, duration=None):
        check()
        timeout = min(duration or config["api_seconds"], operation_deadline - clock())
        try:
            result = invoke(argv, timeout, **({"log": log} if log else {}))
        except (Interrupted, Deadline) as failure:
            state["actions"].append(getattr(failure, "launch_action", {"argv": argv, "interrupted": True}))
            raise
        state["actions"].append(result)
        return result
    try:
        if install_signals:
            previous = {number: signal.getsignal(number) for number in (signal.SIGTERM, signal.SIGINT, signal.SIGALRM)}
            for number in previous:
                signal.signal(number, stop)
            signal.setitimer(signal.ITIMER_REAL, max(.001, operation_deadline - clock()))
        validate(check)
        write(output / "supervisor.json", state)
        preflight = call(["docker", "inspect", "--type", "container", request["name"]])
        if not missing(preflight, request["name"]):
            raise ValueError("fresh owned name absence was not established")
        arguments = ["docker", "create", "--name", request["name"], "--cidfile", str(output / "container.cid")]
        for key, value in request["labels"].items():
            arguments.extend(["--label", key + "=" + value])
        arguments.extend(config["create_arguments"])
        state.update(phase="create-requested", creation_requested=True, create_argv=arguments)
        write(output / "supervisor.json", state)
        result = call(arguments)
        write(output / "create-result.json", result)
        cid = result.get("stdout", "").strip()
        if result.get("exit_code") != 0 or not CID_PATTERN.fullmatch(cid):
            raise ValueError("create failed or returned no full CID; creation may be ambiguous")
        state.update(cid=cid, creation_confirmed=True, phase="create-confirmed")
        write(output / "supervisor.json", state)
        inspected = call(["docker", "inspect", "--type", "container", cid])
        item = owned(inspected, request, cid)
        write(output / "container-inspect.json", [item])
        host = item["HostConfig"]
        if (any(host.get(key) != value for key, value in config["host_config"].items())
                or sorted((row["Source"], row["Destination"]) for row in item["Mounts"] if row["RW"])
                != sorted(tuple(row) for row in config["writable_mounts"])
                or sorted((row["Source"], row["Destination"], row["RW"]) for row in item["Mounts"] if row["Type"] == "bind")
                != sorted(tuple(row) for row in config["bind_mounts"])):
            raise ValueError("actual runtime limits or writable mounts differ from the frozen selection")
        image = call(["docker", "image", "inspect", request["image"]])
        if image.get("exit_code") != 0 or json.loads(image["stdout"])[0]["Id"] != request["image"]:
            raise ValueError("actual immutable image inspection failed")
        (output / "image-inspect.json").write_text(image["stdout"])
        state["phase"] = "running"
        write(output / "supervisor.json", state)
        with (output / "container.log").open("wb") as log:
            result = call(["docker", "start", "--attach", cid], log=log, duration=config["run_seconds"])
        primary = result.get("exit_code")
        primary = 124 if result.get("timeout") else 1 if primary is None else primary
        terminal = call(["docker", "inspect", "--type", "container", cid])
        write(output / "terminal-inspect-result.json", terminal)
        item = owned(terminal, request, cid)
        if item["State"]["Running"] or item["State"]["Pid"] != 0 or item["State"]["ExitCode"] != primary:
            raise ValueError("actual terminal state does not match the attached process result")
    except Interrupted as failure:
        primary = 128 + failure.number
        state["stop_signal"] = failure.number
        state["primary_error"] = "launcher interrupted"
    except Deadline:
        primary = 124
        state["primary_error"] = "launcher total operation deadline"
    except BaseException:
        if primary == 0:
            primary = 1
        state["primary_error"] = traceback.format_exc()
    finally:
        state["primary_exit_code"] = primary
        cleanup_deadline = min(deadline, clock() + config["cleanup_seconds"])
        if install_signals:
            for number in (signal.SIGTERM, signal.SIGINT):
                signal.signal(number, signal.SIG_IGN)
            signal.setitimer(signal.ITIMER_REAL, max(.001, cleanup_deadline - clock()))
        try:
            # Persist the primary result before cleanup can consume its whole
            # reserve. These conservative receipts remain valid if the cleanup
            # alarm interrupts the final write; they never establish absence.
            state.update(cleanup_exit_code=2, cleanup_absent=False,
                         cleanup_status="incomplete; final receipt not yet recorded",
                         cleanup_deadline=cleanup_deadline,
                         exit_code=primary if primary != 0 else 2)
            write(output / "supervisor.json", state)
            write(output / "cleanup.json", {
                "status": state["cleanup_status"], "absent": False,
                "request": request, "primary_exit_code": primary,
                "cleanup_exit_code": 2, "cleanup_deadline": cleanup_deadline})
            receipt, cleanup_code = cleanup_owned(request, state, output, deadline=cleanup_deadline,
                                                  invoke=invoke, clock=clock, sleep=sleep)
            if any(not row.get("client_reaped", True) for row in state["actions"]):
                cleanup_code = 2
            receipt.update(primary_exit_code=primary, cleanup_exit_code=cleanup_code)
            write(output / "cleanup.json", receipt)
            state.update(cleanup_exit_code=cleanup_code, cleanup_absent=receipt["absent"],
                         cleanup_status=receipt["status"], elapsed_seconds=clock() - started)
            state["exit_code"] = primary if primary != 0 else cleanup_code
            write(output / "supervisor.json", state)
        except BaseException:
            cleanup_code = 2
            state.update(cleanup_exit_code=2, cleanup_absent=False, cleanup_error=traceback.format_exc())
            state["exit_code"] = primary if primary != 0 else 2
            if clock() < cleanup_deadline:
                try:
                    write(output / "supervisor.json", state)
                except BaseException:
                    state["receipt_error"] = traceback.format_exc()
        finally:
            if install_signals:
                signal.setitimer(signal.ITIMER_REAL, 0)
                for number, handler in previous.items():
                    signal.signal(number, handler)
    return state["exit_code"], state
