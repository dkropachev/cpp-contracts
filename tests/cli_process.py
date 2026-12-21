"""Linux-only test supervisor for a CLI whose checkers create new sessions.

The isolated supervisor becomes a child subreaper before spawning the CLI. It
kills and reaps only its own children, including adopted checker descendants,
on timeout, interruption, and normal CLI exit. No host-wide process matching is
used. The parent does not terminate this supervisor at the CLI deadline.
"""

import argparse
import ctypes
import json
import math
import os
from pathlib import Path
import signal
import subprocess
import sys
import time


CLEANUP_SECONDS = 10


def children():
    return [int(pid) for pid in Path(f"/proc/self/task/{os.getpid()}/children").read_text().split()]


def cleanup():
    deadline = time.monotonic() + CLEANUP_SECONDS
    while True:
        for pid in children():
            try:
                # A direct child cannot have its PID reused before we reap it;
                # pidfd also binds the signal to that exact process instance.
                descriptor = os.pidfd_open(pid)
                try:
                    signal.pidfd_send_signal(descriptor, signal.SIGKILL)
                finally:
                    os.close(descriptor)
            except ProcessLookupError:
                pass
        while True:
            try:
                reaped, _ = os.waitpid(-1, os.WNOHANG)
            except ChildProcessError:
                return
            if not reaped:
                break
        if time.monotonic() >= deadline:
            raise RuntimeError("owned CLI descendant cleanup exceeded 10 seconds")
        time.sleep(0.01)


def supervise(arguments, timeout):
    libc = ctypes.CDLL(None, use_errno=True)
    if libc.prctl(36, 1, 0, 0, 0) != 0:  # PR_SET_CHILD_SUBREAPER
        raise OSError(ctypes.get_errno(), "cannot establish owned descendant supervision")
    def interrupted(signum, frame):
        raise KeyboardInterrupt("CLI supervisor interrupted")
    signal.signal(signal.SIGTERM, interrupted)
    child = subprocess.Popen(arguments, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    result = None
    try:
        try:
            stdout, stderr = child.communicate(timeout=timeout)
            result = {"returncode": child.returncode, "stdout": stdout, "stderr": stderr, "timed_out": False}
        except subprocess.TimeoutExpired as error:
            result = {"returncode": None, "stdout": error.stdout, "stderr": error.stderr, "timed_out": True}
    finally:
        # Ignore further cancellation while bounded cleanup owns the descendants.
        signal.signal(signal.SIGTERM, signal.SIG_IGN)
        signal.signal(signal.SIGINT, signal.SIG_IGN)
        cleanup()
        child.wait()
        stdout, stderr = child.communicate()
        if result is not None:
            result.update(stdout=stdout, stderr=stderr, cleanup="completed")
    return result


def run_owned(arguments, *, timeout, env=None):
    """Return CompletedProcess or TimeoutExpired only after descendant cleanup."""
    supervisor = subprocess.Popen([sys.executable, str(Path(__file__).resolve()),
        "--timeout", str(timeout), "--", *map(str, arguments)],
        stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, env=env)
    try:
        stdout, stderr = supervisor.communicate()
    except BaseException:
        if supervisor.poll() is None:
            supervisor.terminate()
        try:
            supervisor.communicate(timeout=CLEANUP_SECONDS + 5)
        except subprocess.TimeoutExpired as error:
            supervisor.kill()
            supervisor.communicate(timeout=5)
            raise RuntimeError("CLI supervisor cleanup unresolved after cancellation") from error
        raise
    if supervisor.returncode:
        raise RuntimeError("CLI supervisor failed; descendant cleanup may be unresolved: " + stderr)
    result = json.loads(stdout)
    if result.get("cleanup") != "completed":
        raise RuntimeError("CLI supervisor did not confirm descendant cleanup")
    if result["timed_out"]:
        raise subprocess.TimeoutExpired(arguments, timeout, output=result["stdout"], stderr=result["stderr"])
    return subprocess.CompletedProcess(arguments, result["returncode"], result["stdout"], result["stderr"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--timeout", required=True, type=float)
    parser.add_argument("arguments", nargs=argparse.REMAINDER)
    options = parser.parse_args()
    if (not math.isfinite(options.timeout) or options.timeout <= 0
            or len(options.arguments) < 2 or options.arguments[0] != "--"):
        parser.error("a positive timeout and explicit -- command are required")
    print(json.dumps(supervise(options.arguments[1:], options.timeout)))
