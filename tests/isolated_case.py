"""Test-only process ownership; native compiler groups remain independently owned."""

import ctypes
import json
import os
from pathlib import Path
import select
import signal
import subprocess
import sys
import time


CASE_ENV = 'CPP_CONTRACTS_ISOLATED_CASE'
_ADOPTED_PARENT = None


def is_child(case):
    return os.environ.get(CASE_ENV) == case


def _record(pid):
    try:
        fields = Path('/proc', str(pid), 'stat').read_text().rsplit(')', 1)[1].split()
    except (FileNotFoundError, ProcessLookupError):
        return None
    return {'pid': pid, 'parent': int(fields[1]), 'group': int(fields[2]),
            'start': int(fields[19]), 'state': fields[0]}


def _alive(value):
    return not select.select([value['fd']], [], [], 0)[0]


def _hold(record):
    try:
        fd = os.pidfd_open(record['pid'])
    except ProcessLookupError:
        return None
    try:
        current = _record(record['pid'])
    except BaseException:
        os.close(fd)
        raise
    if current is None or current['start'] != record['start']:
        os.close(fd)
        return None
    return {**current, 'fd': fd}


def _observe(known):
    parents = {value['pid'] for value in known.values() if _alive(value)}
    if _ADOPTED_PARENT is not None:
        parents.add(_ADOPTED_PARENT)
    records = {}
    for path in Path('/proc').iterdir():
        if path.name.isdigit():
            value = _record(int(path.name))
            if value is not None:
                records[value['pid']] = value
    uncertain = False
    added = True
    while added:
        added = False
        for value in records.values():
            if value['parent'] in parents and value['pid'] not in parents:
                key = (value['pid'], value['start'])
                if key not in known:
                    held = _hold(value)
                    if held is not None:
                        known[key] = held
                    else:
                        uncertain = True
                if key in known and _alive(known[key]):
                    parents.add(value['pid'])
                    added = True
                elif value['state'] != 'Z':
                    uncertain = True
    return uncertain


def _signal(value, number):
    if _alive(value):
        try:
            signal.pidfd_send_signal(value['fd'], number)
        except ProcessLookupError:
            pass


def _cleanup(process, known, seconds):
    deadline = time.monotonic() + seconds
    freeze_deadline = time.monotonic() + seconds / 2
    failure = None
    # Stop the actual child and recursively discovered descendants before
    # termination. Independent native process groups are not assumed covered
    # by the child's group; every signal uses its own retained PIDFD.
    try:
        while True:
            before = set(known)
            for value in known.values():
                _signal(value, signal.SIGSTOP)
            uncertain = _observe(known)
            stopped = all(not _alive(value) or (_record(value['pid']) or {}).get('state') in {'T', 't', 'Z'}
                          for value in known.values())
            if set(known) == before and stopped and not uncertain:
                break
            if time.monotonic() >= freeze_deadline:
                raise TimeoutError('owned test descendants could not be frozen for cleanup')
            time.sleep(.01)
    except BaseException as error:
        failure = error
    for value in known.values():
        _signal(value, signal.SIGTERM)
    grace = min(deadline, time.monotonic() + .25)
    while any(_alive(value) for value in known.values()) and time.monotonic() < grace:
        time.sleep(.01)
    for value in known.values():
        _signal(value, signal.SIGKILL)
    while any(_alive(value) for value in known.values()):
        if time.monotonic() >= deadline:
            raise TimeoutError('owned test descendants did not terminate')
        time.sleep(.01)
    process.wait(timeout=max(.001, deadline - time.monotonic()))
    if _ADOPTED_PARENT is not None:
        while True:
            try:
                if os.waitpid(-1, os.WNOHANG)[0] == 0:
                    break
            except ChildProcessError:
                break
    if failure is not None:
        raise failure


def run_command(arguments, *, timeout, environment=None, cleanup_seconds=5):
    """Bound one test process and settle exact observed descendants in finally."""
    # Refuse unavailable PIDFD operations before any child exists.
    fd = os.pidfd_open(os.getpid())
    try:
        signal.pidfd_send_signal(fd, 0)
    finally:
        os.close(fd)
    process = subprocess.Popen(arguments, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                               env=environment, start_new_session=True)
    known, primary = {}, None
    try:
        record = _record(process.pid)
        held = _hold(record) if record else None
        if held is None:
            raise RuntimeError('could not retain owned test process identity')
        known[(held['pid'], held['start'])] = held
        deadline = time.monotonic() + timeout
        while True:
            _observe(known)
            remaining = deadline - time.monotonic()
            if remaining <= 0:
                raise TimeoutError('isolated test exceeded its execution bound')
            try:
                output, error = process.communicate(timeout=min(.05, remaining))
                break
            except subprocess.TimeoutExpired:
                continue
        if process.returncode:
            raise AssertionError('isolated test failed:\n' + output.decode(errors='replace')
                                 + error.decode(errors='replace'))
        return {'stdout': output.decode(), 'stderr': error.decode(), 'returncode': process.returncode}
    except BaseException as error:
        primary = error
        error.add_note('owned test identities: ' + json.dumps([
            {key: value[key] for key in ('pid', 'parent', 'group', 'start')} for value in known.values()]))
        raise
    finally:
        try:
            if known:
                _cleanup(process, known, cleanup_seconds)
            else:
                # Popen alone still owns this unreaped direct child. Its
                # signal methods poll under their wait lock before targeting
                # the PID, rather than acting on a possibly reused PID.
                deadline = time.monotonic() + cleanup_seconds
                process.terminate()
                try:
                    process.wait(timeout=min(.25, cleanup_seconds / 2))
                except subprocess.TimeoutExpired:
                    process.kill()
                    process.wait(timeout=max(.001, deadline - time.monotonic()))
        except BaseException as error:
            if primary is not None:
                primary.add_note('isolated test cleanup failed: ' + str(error))
            else:
                raise
        finally:
            if primary is not None:
                try:
                    output, error = process.communicate(timeout=.1)
                    primary.add_note('isolated stdout:\n' + output.decode(errors='replace'))
                    primary.add_note('isolated stderr:\n' + error.decode(errors='replace'))
                except BaseException as capture:
                    primary.add_note('isolated failure-output collection failed: ' + str(capture))
            for value in known.values():
                os.close(value['fd'])
            process.stdout.close()
            process.stderr.close()


def run_case(case, *, timeout):
    environment = {**os.environ, CASE_ENV: case}
    # A new process owns its measurement state; leave an outer profiler intact.
    environment.pop('PYTHONTRACEMALLOC', None)
    root = Path(__file__).resolve().parents[1]
    environment['PYTHONPATH'] = os.pathsep.join((str(root), str(root / 'tests'), environment.get('PYTHONPATH', '')))
    return run_supervised([sys.executable, '-B', '-m', 'unittest', '-v', case],
                          timeout=timeout, environment=environment)


def run_supervised(arguments, *, timeout, environment=None):
    return run_command([sys.executable, '-B', str(Path(__file__).resolve()),
                        '--supervise', str(timeout), json.dumps(arguments)],
                       timeout=timeout, environment=environment)


def _main():
    global _ADOPTED_PARENT
    if len(sys.argv) != 4 or sys.argv[1] != '--supervise':
        raise ValueError('owned test supervisor invocation required')
    timeout = float(sys.argv[2])
    arguments = json.loads(sys.argv[3])
    if not 0 < timeout <= 180 or not isinstance(arguments, list) or not all(isinstance(a, str) for a in arguments):
        raise ValueError('finite test command required')
    # Only this dedicated supervisor changes adoption state, never the test
    # runner. Adopted children are necessarily descendants of its sole worker.
    libc = ctypes.CDLL(None, use_errno=True)
    prctl = libc.prctl
    prctl.argtypes = [ctypes.c_int, ctypes.c_ulong, ctypes.c_ulong, ctypes.c_ulong, ctypes.c_ulong]
    prctl.restype = ctypes.c_int
    if prctl(36, 1, 0, 0, 0) != 0:
        raise OSError(ctypes.get_errno(), 'could not establish owned test subreaper')
    _ADOPTED_PARENT = os.getpid()
    cleanup = min(5, timeout / 2)
    result = run_command(arguments, timeout=timeout - cleanup, cleanup_seconds=cleanup)
    sys.stdout.write(result['stdout'])
    sys.stderr.write(result['stderr'])


if __name__ == '__main__':
    _main()
