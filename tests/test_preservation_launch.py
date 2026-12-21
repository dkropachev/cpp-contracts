"""Launcher failure-path mocks only; no Docker or proof process is started."""
import hashlib
import io
import json
from pathlib import Path
import signal
import subprocess
import tempfile
import unittest
from unittest.mock import Mock, patch

from cpp_contracts.preservation import launch


CID = "a" * 64
NONCE = "b" * 32
IMAGE = "sha256:" + "c" * 64
REQUEST = {"name": launch.NAME_PREFIX + "-" + NONCE, "image": IMAGE,
           "labels": {"cpp-contracts.owner": launch.OWNER, "cpp-contracts.nonce": NONCE,
                      "cpp-contracts.plan": "d" * 64}}
CONFIG = {"total_seconds": 2, "cleanup_seconds": .5, "api_seconds": .2, "run_seconds": .5,
          "image": IMAGE, "plan_sha256": "d" * 64, "create_arguments": [IMAGE, "python3", "unit-only.py"],
          "host_config": {"Memory": 4 * 1024**3, "ReadonlyRootfs": True},
          "writable_mounts": [["/own/output", "/own/output"]],
          "bind_mounts": [["/own/input", "/own/input", False], ["/own/output", "/own/output", True]]}


class Clock:
    def __init__(self): self.now = 0
    def __call__(self): return self.now
    def sleep(self, seconds): self.now += seconds


def result(code=0, stdout="", stderr=""):
    return {"exit_code": code, "stdout": stdout, "stderr": stderr, "client_reaped": True}


def absent(selector):
    return result(1, "[]\n", "ERROR: NO SUCH CONTAINER: " + selector.upper())


def item(*, running=False):
    return {"Id": CID, "Name": "/" + REQUEST["name"], "Image": IMAGE,
            "Config": {"Labels": dict(REQUEST["labels"])}, "HostConfig": CONFIG["host_config"],
            "Mounts": [{"Type": "bind", "Source": source, "Destination": destination, "RW": writable}
                       for source, destination, writable in CONFIG["bind_mounts"]],
            "State": {"Running": running, "Pid": 314 if running else 0, "ExitCode": 0}}


class Docker:
    def __init__(self, clock, *, create="ok", daemon_cleanup=False):
        self.clock = clock; self.create = create; self.daemon_cleanup = daemon_cleanup
        self.created = False; self.removed = False; self.calls = []; self.inspections = 0
    def __call__(self, argv, timeout, **options):
        assert timeout > 0
        self.calls.append((list(argv), timeout))
        self.clock.now += min(timeout, .01)
        operation = argv[1]
        if operation == "create":
            if self.create == "unknown-missing": return {**result(None), "timeout": True}
            self.created = True
            if self.create == "signal": raise launch.Interrupted(signal.SIGTERM)
            if self.create == "unknown-present": return {**result(None), "timeout": True}
            return result(stdout=CID)
        if operation == "inspect":
            if not self.created or self.removed: return absent(argv[-1])
            self.inspections += 1
            if self.daemon_cleanup and self.inspections >= 3:
                return result(1, stderr="Cannot connect to daemon; permission denied")
            return result(stdout=json.dumps([item()]))
        if operation == "image": return result(stdout=json.dumps([{"Id": IMAGE}]))
        if operation == "start": return result()
        if operation == "rm": self.removed = True; return result()
        raise AssertionError(argv)


class LaunchTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory(); self.addCleanup(temporary.cleanup)
        self.output = Path(temporary.name)
        self.clock = Clock()

    def supervise(self, docker, **options):
        return launch.supervise(CONFIG, self.output, invoke=docker, clock=self.clock, sleep=self.clock.sleep,
                                nonce=NONCE, install_signals=False, **options)

    def test_success_requires_terminal_pid_zero_and_actual_absence(self):
        docker = Docker(self.clock)
        code, state = self.supervise(docker)
        self.assertEqual(code, 0)
        self.assertTrue(state["cleanup_absent"])
        cleanup = json.loads((self.output / "cleanup.json").read_text())
        self.assertEqual(cleanup["terminal"]["State"]["Pid"], 0)
        self.assertEqual(cleanup["actions"][-1]["exit_code"], 1)
        self.assertEqual(docker.calls[-1][0], ["docker", "inspect", "--type", "container", CID])
        self.assertLessEqual(self.clock.now, CONFIG["total_seconds"])

    def test_ambiguous_create_recovers_only_exact_name_nonce_and_cid(self):
        docker = Docker(self.clock, create="unknown-present")
        code, state = self.supervise(docker)
        self.assertEqual(code, 1)
        self.assertEqual(state["cleanup_exit_code"], 0)
        self.assertTrue(docker.removed)
        self.assertFalse(any(argv[1] == "start" for argv, _ in docker.calls))
        self.assertIn(["docker", "rm", CID], [argv for argv, _ in docker.calls])

    def test_unknown_create_missing_name_remains_unresolved_with_finite_calls(self):
        docker = Docker(self.clock, create="unknown-missing")
        code, state = self.supervise(docker)
        self.assertEqual(code, 1)
        self.assertEqual(state["cleanup_exit_code"], 2)
        self.assertFalse(state["cleanup_absent"])
        self.assertFalse(any(argv[1] in {"kill", "rm", "start"} for argv, _ in docker.calls))
        self.assertLessEqual(self.clock.now, CONFIG["total_seconds"] + 1e-9)

    def test_sigterm_during_ambiguous_create_preserves_primary_and_cleans(self):
        docker = Docker(self.clock, create="signal")
        code, state = self.supervise(docker)
        self.assertEqual(code, 143)
        self.assertEqual(state["stop_signal"], signal.SIGTERM)
        self.assertEqual(state["cleanup_exit_code"], 0)
        self.assertTrue(state["creation_requested"])
        self.assertFalse(state["creation_confirmed"])
        self.assertTrue(docker.removed)

    def test_daemon_failure_is_not_absence_and_prevents_success(self):
        docker = Docker(self.clock, daemon_cleanup=True)
        code, state = self.supervise(docker)
        self.assertEqual(state["primary_exit_code"], 0)
        self.assertEqual(code, 2)
        self.assertFalse(state["cleanup_absent"])
        self.assertFalse(docker.removed)
        self.assertLessEqual(self.clock.now, CONFIG["total_seconds"] + 1e-9)

    def test_cleanup_exception_retains_primary_signal_and_secondary_failure(self):
        docker = Docker(self.clock, create="signal")
        with patch.object(launch, "cleanup_owned", side_effect=RuntimeError("daemon failure during cleanup")):
            code, state = self.supervise(docker)
        saved = json.loads((self.output / "supervisor.json").read_text())
        self.assertEqual(code, 143)
        self.assertEqual(saved["primary_exit_code"], 143)
        self.assertEqual(saved["cleanup_exit_code"], 2)
        self.assertFalse(saved["cleanup_absent"])
        self.assertIn("daemon failure", saved["cleanup_error"])

    def test_cleanup_deadline_retains_primary_and_incomplete_cleanup_receipts(self):
        docker = Docker(self.clock, create="signal")
        def exhausted(request, state, output, *, deadline, **options):
            self.clock.now = deadline
            raise launch.Deadline()
        with patch.object(launch, "cleanup_owned", side_effect=exhausted):
            code, state = self.supervise(docker)
        saved = json.loads((self.output / "supervisor.json").read_text())
        cleanup = json.loads((self.output / "cleanup.json").read_text())
        self.assertEqual(code, 143)
        self.assertEqual(saved["primary_exit_code"], 143)
        self.assertEqual(saved["stop_signal"], signal.SIGTERM)
        self.assertEqual(saved["cleanup_exit_code"], 2)
        self.assertFalse(saved["cleanup_absent"])
        self.assertEqual(cleanup["primary_exit_code"], 143)
        self.assertEqual(cleanup["cleanup_exit_code"], 2)
        self.assertEqual(cleanup["request"], REQUEST)
        self.assertFalse(cleanup["absent"])
        self.assertIn("incomplete", cleanup["status"])
        self.assertIn("Deadline", state["cleanup_error"])
        self.assertEqual(self.clock.now, saved["cleanup_deadline"])
        self.assertLessEqual(self.clock.now, CONFIG["total_seconds"])

    def test_unexpected_writable_mount_refuses_start_but_cleans_owned_object(self):
        docker = Docker(self.clock)
        def altered(argv, timeout, **options):
            value = docker(argv, timeout, **options)
            if argv[1] == "inspect" and value["exit_code"] == 0:
                rows = json.loads(value["stdout"])
                rows[0]["Mounts"][0]["RW"] = True
                value["stdout"] = json.dumps(rows)
            return value
        code, state = self.supervise(altered)
        self.assertEqual(code, 1)
        self.assertTrue(state["cleanup_absent"])
        self.assertFalse(any(argv[1] == "start" for argv, _ in docker.calls))

    def test_deadline_in_stream_validation_preserves_cleanup_reserve(self):
        docker = Docker(self.clock)
        def slow(check):
            self.clock.now = 1.6
            check()
        code, state = self.supervise(docker, validate=slow)
        self.assertEqual(code, 124)
        self.assertTrue(state["cleanup_absent"])
        self.assertFalse(any(argv[1] == "create" for argv, _ in docker.calls))

    def test_previous_invocation_is_not_overwritten_or_touched(self):
        path = self.output / "supervisor.json"; path.write_text("prior invocation")
        docker = Docker(self.clock)
        with self.assertRaisesRegex(ValueError, "already contains"):
            self.supervise(docker)
        self.assertEqual(path.read_text(), "prior invocation")
        self.assertFalse(docker.calls)

    def test_real_signal_handler_path_restores_handlers_and_bounds_cleanup(self):
        docker = Docker(self.clock); handlers = {}; alarms = []
        def assign(number, handler): handlers[number] = handler
        def interrupted(check): handlers[signal.SIGTERM](signal.SIGTERM, None)
        with patch.object(launch.signal, "getsignal", return_value="previous"), \
             patch.object(launch.signal, "signal", side_effect=assign), \
             patch.object(launch.signal, "setitimer", side_effect=lambda kind, value: alarms.append(value)):
            code, state = launch.supervise(CONFIG, self.output, invoke=docker, clock=self.clock,
                sleep=self.clock.sleep, nonce=NONCE, validate=interrupted)
        self.assertEqual(code, 143)
        self.assertEqual(state["cleanup_exit_code"], 0)
        self.assertEqual(alarms[-1], 0)
        self.assertEqual(set(handlers.values()), {"previous"})


class CleanupTests(unittest.TestCase):
    def test_not_found_requires_exact_selected_diagnostic(self):
        self.assertTrue(launch.missing(absent(CID), CID))
        self.assertFalse(launch.missing(absent("other"), CID))
        self.assertFalse(launch.missing(result(1, stderr="No such container: " + CID + "\nDaemon failed"), CID))

    def test_foreign_nonce_name_image_or_cid_never_mutates(self):
        for field in ("nonce", "name", "image", "cid"):
            with self.subTest(field=field), tempfile.TemporaryDirectory() as folder:
                clock = Clock(); calls = []; value = item()
                if field == "nonce": value["Config"]["Labels"]["cpp-contracts.nonce"] = "foreign"
                elif field == "name": value["Name"] = "/foreign"
                elif field == "image": value["Image"] = "foreign"
                else: value["Id"] = "f" * 64
                def invoke(argv, timeout): calls.append(argv); return result(stdout=json.dumps([value]))
                receipt, code = launch.cleanup_owned(REQUEST, {"cid": CID}, Path(folder), deadline=1,
                                                      invoke=invoke, clock=clock, sleep=clock.sleep)
                self.assertEqual(code, 2)
                self.assertFalse(receipt["absent"])
                self.assertEqual(len(calls), 1)

    def test_running_owned_object_is_killed_then_terminal_verified_before_remove(self):
        with tempfile.TemporaryDirectory() as folder:
            clock = Clock(); calls = []; responses = iter([result(stdout=json.dumps([item(running=True)])), result(),
                result(stdout=json.dumps([item()])), result(), absent(CID)])
            def invoke(argv, timeout): calls.append(argv); return next(responses)
            receipt, code = launch.cleanup_owned(REQUEST, {"creation_requested": True}, Path(folder), deadline=1,
                                                  invoke=invoke, clock=clock, sleep=clock.sleep)
            self.assertEqual(code, 0)
            self.assertEqual(calls[1], ["docker", "kill", "--signal", "KILL", CID])
            self.assertEqual(calls[3], ["docker", "rm", CID])
            self.assertEqual(receipt["terminal"]["State"]["Pid"], 0)

    def test_malformed_cid_recovers_by_name_and_nonce_instead_of_short_id(self):
        with tempfile.TemporaryDirectory() as folder:
            output = Path(folder); (output / "container.cid").write_text("partial")
            clock = Clock(); calls = []; responses = iter([result(stdout=json.dumps([item()])), result(), absent(CID)])
            def invoke(argv, timeout): calls.append(argv); return next(responses)
            receipt, code = launch.cleanup_owned(REQUEST, {"creation_requested": True}, output, deadline=1,
                                                  invoke=invoke, clock=clock, sleep=clock.sleep)
            self.assertEqual(code, 0)
            self.assertEqual(calls[0][-1], REQUEST["name"])
            self.assertEqual(calls[1], ["docker", "rm", CID])
            self.assertEqual(receipt["malformed_cid_file"], "partial")


class PrimitiveTests(unittest.TestCase):
    def test_file_hash_reads_fixed_one_mib_blocks(self):
        data = b"a" * (2 * 1024 * 1024 + 3); stream = io.BytesIO(data)
        reader = Mock(wraps=stream)
        context = Mock(); context.__enter__ = Mock(return_value=reader); context.__exit__ = Mock(return_value=False)
        with patch.object(Path, "open", return_value=context):
            self.assertEqual(launch.file_hash("unit"), hashlib.sha256(data).hexdigest())
        self.assertTrue(all(call.args == (1024 * 1024,) for call in reader.read.call_args_list))

    def test_docker_client_interruption_kills_own_group_and_reraises_signal(self):
        process = Mock(pid=12345)
        process.communicate.side_effect = [launch.Interrupted(signal.SIGTERM), (b"", b"")]
        with patch.object(launch.subprocess, "Popen", return_value=process), patch.object(launch.os, "killpg") as kill:
            with self.assertRaises(launch.Interrupted) as raised:
                launch.docker_call(["docker", "create"], .2)
        kill.assert_called_once_with(12345, signal.SIGKILL)
        self.assertTrue(raised.exception.launch_action["client_reaped"])

    def test_docker_client_timeout_is_bounded_and_not_a_success(self):
        process = Mock(pid=12345)
        process.communicate.side_effect = [subprocess.TimeoutExpired("docker", .1), (b"", b"")]
        with patch.object(launch.subprocess, "Popen", return_value=process), patch.object(launch.os, "killpg"):
            value = launch.docker_call(["docker", "inspect"], .2)
        self.assertTrue(value["timeout"])
        self.assertIsNone(value["exit_code"])
