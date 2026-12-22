"""Exercise the direct child, its process group, and its parent-death hook on Linux."""

from contextlib import ExitStack, contextmanager
import ctypes
import errno
import fcntl
import os
from pathlib import Path
import re
import select
import signal
import socket
import subprocess
import sys
from tempfile import TemporaryDirectory
import termios
import time


TIMEOUT = 8
PR_SET_CHILD_SUBREAPER = 36


def reraising(probe, *, musl):
    with TemporaryDirectory() as directory:
        trace = Path(directory) / "trace"
        def run(mode, raw, *flags):
            result = subprocess.run(
                ["strace", "-qq", "-e", "trace=rt_sigprocmask,tkill,tgkill", "-o", trace,
                 *flags, probe, mode, str(raw)],
                check=False, timeout=TIMEOUT, cwd=directory,
            )
            return result.returncode, trace.read_text()

        for number in [32, 33, 65, 126] + ([34] if musl else []):
            code, log = run("exit-status", number)
            assert code == 128 + number and "kill(" not in log, (number, code, log)
        code, log = run("exit-status", signal.SIGWINCH)
        assert code == 128 + signal.SIGWINCH and "kill(" in log, (code, log)
        if musl:
            # Locate raise's final mask restoration independently of runtime startup.
            before, after = log.split("tkill(")
            restore = before.count("rt_sigprocmask(") + 1
            assert "rt_sigprocmask(SIG_SETMASK," in after, log
        for mode in ["exit-status-blocked", "exit-status-pending"]:
            code, log = run(mode, signal.SIGUSR1)
            assert code == -signal.SIGUSR1 and log.count("kill(") == 1, (mode, code, log)
            mask = log.index("SIG_UNBLOCK, [USR1]")
            sent = log.index("kill(")
            assert (mask < sent) == (mode == "exit-status-blocked"), (mode, log)

        if musl:
            # The probe also checks pending membership and both USR bits on return.
            code, log = run("exit-status-held", signal.SIGUSR1, "-e",
                            f"inject=rt_sigprocmask:error=EPERM:when={restore}")
            assert re.search(r"tkill\(\d+, SIGUSR1\)\s+= 0\nrt_sigprocmask\(SIG_SETMASK, .*EPERM", log), log
            assert code == 128 + signal.SIGUSR1, (code, log)
            code, log = run("exit-status", signal.SIGABRT)
            assert code == -signal.SIGABRT, (code, log)
            prefix = log.split("SIG_UNBLOCK, [ABRT]")[0]
            assert re.search(r"SIG_BLOCK, ~\[\].*= 0\nrt_sigprocmask\(SIG_SETMASK, .*= 0", prefix), log
            assert "SIG_UNBLOCK, [ABRT]" in log, log
            return

        code, log = run("exit-status", 34)
        assert code == -34 and "tgkill(" in log, (code, log)
        # The GNU probe first saves the mask around the SIGABRT reset.
        # A failed private restore is recoverable by the public unblock.
        for when, expected in [("2", -signal.SIGABRT), ("2+1", 128 + signal.SIGABRT)]:
            code, log = run("exit-status", signal.SIGABRT, "-e",
                            f"inject=rt_sigprocmask:error=EPERM:when={when}")
            calls = [line for line in log.splitlines() if line.startswith("rt_sigprocmask(")]
            save, restore, unblock = calls
            assert "SIG_BLOCK, ~[]" in save and "= 0" in save, log
            assert "SIG_SETMASK" in restore and "EPERM" in restore, log
            assert "SIG_UNBLOCK, [ABRT]" in unblock, log
            assert ("EPERM" in unblock) == (expected > 0), log
            assert re.search(r"tgkill\(\d+, \d+, SIGABRT\)\s+= 0", log), log
            assert code == expected, (code, log)


def children(pid):
    path = Path(f"/proc/{pid}/task/{pid}/children")
    return [int(child) for child in path.read_text().split()]


@contextmanager
def launch(args, terminal=False):
    with ExitStack() as stack:
        options = {}
        master = None
        if terminal:
            master_fd, slave = os.openpty()
            master = stack.enter_context(os.fdopen(master_fd, "rb", buffering=0))
            stack.callback(os.close, slave)
            # A new foreground job with its own controlling terminal. Keep
            # stdin and stdout as separate pipes for the barriers below.
            options = dict(
                pass_fds=(slave,), preexec_fn=lambda: fcntl.ioctl(slave, termios.TIOCSCTTY, 0)
            )
        wrapper = stack.enter_context(subprocess.Popen(
            args, stdin=subprocess.PIPE,
            stdout=subprocess.PIPE, start_new_session=True, **options,
        ))
        try:
            yield wrapper, master
        finally:
            # On failure reap the wrapper first, then each generation adopted
            # by this isolated subreaper. No other thread can reap these PIDs.
            wrapper.kill()
            wrapper.wait(timeout=TIMEOUT)
            while orphans := children(os.getpid()):
                for orphan in orphans:
                    os.kill(orphan, signal.SIGKILL)
                    os.waitpid(orphan, 0)


def expect(pipe, marker):
    assert select.select([pipe], [], [], TIMEOUT)[0], f"timed out waiting for {marker!r}"
    received = pipe.read(1)
    assert received == marker, (received, marker)


def watched_mask(probe):
    # Keep one receipt observable even if the child is already waitable.
    run = subprocess.run(
        ["strace", "--kill-on-exit", "-qq", "-X", "raw", "-e",
         "trace=getpid,rt_sigprocmask,rt_sigtimedwait,wait4",
         "-e", "inject=wait4:retval=0:when=1",
         probe, "supervise-child", sys.executable, "-IS", "-c",
         "import os; print(os.getppid(), flush=True)"],
        check=True, capture_output=True, text=True, timeout=TIMEOUT,
    )
    parent = int(run.stdout)
    expected = "[1 2 3 10 12 15 17 18 20 21 22]"
    trace = run.stderr.splitlines()
    pid_queries = [i for i, call in enumerate(trace)
                   if call.startswith("getpid() ") and call.endswith(f" = {parent}")]
    block, = [i for i, call in enumerate(trace)
              if call.startswith(f"rt_sigprocmask(0, {expected}, ")
              and call.endswith(", 8) = 0")]
    receive, = [i for i, call in enumerate(trace)
                if call.startswith(f"rt_sigtimedwait({expected}, ")
                and ", NULL, 8) = 17" in call]
    assert pid_queries and pid_queries[0] < block < receive, trace


def interrupted_receive(probe, *, musl):
    run = subprocess.run(
        ["strace", "--kill-on-exit", "-qq", "-X", "raw", "-e", "trace=wait4,rt_sigtimedwait",
         "-e", "inject=wait4:retval=0:when=1", "-e", "inject=rt_sigtimedwait:error=EINTR:when=1",
         probe, "supervise-child", sys.executable, "-IS", "-c", "pass"],
        check=True, capture_output=True, text=True, timeout=TIMEOUT,
    )
    trace = run.stderr.splitlines()
    interrupted, = [i for i, call in enumerate(trace)
                    if call.startswith("rt_sigtimedwait(") and "EINTR" in call and "(INJECTED)" in call]
    next_call = trace[interrupted + 1]
    if musl:
        expected_mask = trace[interrupted].split(",", 1)[0]
        assert next_call.startswith(expected_mask + ",") and next_call.endswith("= 17 (SIGCHLD)"), trace
    else:
        assert next_call.startswith("wait4("), trace


def interrupted_wait(probe):
    # Follow the returned stdin writer and the same child into the first wait.
    vendor = """
import os, select
assert select.select([0], [], [], 2)[0] and os.read(0, 1) == b""
print(os.getpid(), flush=True)
os._exit(43)
"""
    run = subprocess.run(
        ["strace", "--kill-on-exit", "-qq", "-X", "raw",
         "-e", "trace=pipe2,socketpair,clone,clone3,fork,vfork,recvfrom,close,wait4",
         "-e", "inject=wait4:error=EINTR:when=1", probe, "stdin", sys.executable, "-IS", "-c", vendor],
        capture_output=True, text=True, timeout=TIMEOUT,
    )
    trace = run.stderr.splitlines()
    pipe, writer = next((i, m[1]) for i, line in enumerate(trace) if (m := re.fullmatch(
        rf"pipe2\(\[\d+, (\d+)\], {os.O_CLOEXEC:#x}\)\s+= 0", line)))
    channel, reader = next((i, m[1]) for i, line in enumerate(trace) if (m := re.fullmatch(
        rf"socketpair\({socket.AF_UNIX:#x}, {socket.SOCK_SEQPACKET:#x}\|{socket.SOCK_CLOEXEC:#x}, "
        r"0, \[(\d+), \d+\]\)\s+= 0", line)))
    fork, pid = next((i, m[1]) for i, line in enumerate(trace) if (m := re.fullmatch(
        r"(?:clone3?|fork|vfork)\(.*\)\s+= ([1-9]\d*)", line)))
    eof = next(i for i, line in enumerate(trace) if re.fullmatch(
        rf'recvfrom\({reader}, "", 8, 0, NULL, NULL\)\s+= 0', line))
    retire = next(i for i, line in enumerate(trace) if i > eof and re.fullmatch(
        rf"close\({writer}\)\s+= 0", line))
    first = next(i for i, line in enumerate(trace) if line.startswith("wait4("))
    assert pipe < channel < fork < eof < retire < first, trace
    assert run.returncode == 43 and run.stdout.strip() == pid, run
    flags = os.WNOHANG | os.WUNTRACED | os.WCONTINUED
    waits = [line for line in trace[first:] if line.startswith("wait4(")]
    assert len(waits) >= 2, waits
    for line in waits:
        assert line.startswith(f"wait4({pid}, ") and f", {flags:#x}, NULL)" in line, line
    assert " = -1 EINTR " in waits[0] and "(INJECTED)" in waits[0], waits
    assert waits[-1].endswith(f" = {pid}"), waits


def pipe_admission(probe):
    # Normal supervision polls for stops and continues. Cleanup waits only for exit.
    flags = os.WNOHANG | os.WUNTRACED | os.WCONTINUED
    for mode in ("report", "stdout", "stderr", "both"):
        run = subprocess.run(
            ["strace", "--kill-on-exit", "-qq", "-X", "raw", "-e", "trace=wait4,waitid",
             probe, mode, sys.executable, "-IS", "-c", "raise SystemExit(43)"],
            check=True, capture_output=True, text=True, timeout=TIMEOUT,
        )
        normal_wait = any(
            line.startswith("wait4(") and f", {flags:#x}, NULL)" in line
            for line in run.stderr.splitlines()
        )
        assert normal_wait == (mode == "report"), (mode, run)
        if mode == "report":
            assert run.stdout.splitlines() == ["restored 0 0", f"wait {43 << 8}"], run

    # A later allocation failure must retire the first pipe before returning.
    run = subprocess.run(
        ["strace", "--kill-on-exit", "-qq", "-e", "trace=pipe2,close,clone,clone3,fork,vfork",
         "-e", "inject=pipe2:error=EMFILE:when=2", probe, "pipe-setup-failure", sys.executable],
        check=True, capture_output=True, text=True, timeout=TIMEOUT,
    )
    trace = run.stderr.splitlines()
    (opened, success), (failed, rejection) = [
        (i, line) for i, line in enumerate(trace) if line.startswith("pipe2(")
    ]
    pair = re.fullmatch(r"pipe2\(\[(\d+), (\d+)\], O_CLOEXEC\)\s+= 0", success)
    assert pair is not None and opened < failed and "EMFILE" in rejection, trace
    assert not any(line.startswith(("clone(", "clone3(", "fork(", "vfork(")) for line in trace), trace
    for fd in pair.groups():
        assert int(fd) >= 3 and any(line.startswith(f"close({fd}) ") for line in trace[failed + 1:]), trace


def nofollow_sample(line, path):
    # On x86-64 musl can use lstat directly. The *at calls need the flag.
    return (line.startswith(f'lstat("{path}",') or
            (line.startswith(("statx(", "newfstatat(")) and
             f'"{path}"' in line and "AT_SYMLINK_NOFOLLOW" in line))


def scratch_release(probe):
    with TemporaryDirectory() as directory:
        outside = Path(directory) / "keep"
        outside.write_bytes(b"untouched")
        root = Path(directory) / "scratch"
        command = [probe, "scratch-release", root]
        trace = ["strace", "--kill-on-exit", "-qq", "-s", "256",
                 "-e", "trace=statx,newfstatat,?lstat,unlink,unlinkat"]
        success = subprocess.run([*trace, *command], check=True, capture_output=True,
                                 text=True, timeout=TIMEOUT)
        assert success.stdout == "removed\n" and not root.exists(), success

        ordinals = {}
        samples = []
        for line in success.stderr.splitlines():
            syscall = line.split("(", 1)[0]
            ordinals[syscall] = ordinals.get(syscall, 0) + 1
            if nofollow_sample(line, root):
                samples.append((syscall, ordinals[syscall]))
        assert len(samples) >= 2, success.stderr
        for report, (syscall, ordinal) in zip(("unexamined", "removal failed"), samples[-2:], strict=True):
            attempt = root.with_name(report.replace(" ", "-"))
            failed_status = subprocess.run(
                [*trace, "-e", f"inject={syscall}:error=EACCES:when={ordinal}", *command[:-1], attempt],
                check=True, capture_output=True, text=True, timeout=TIMEOUT,
            )
            assert failed_status.stdout == f"{report} {errno.EACCES}\n", failed_status
            assert "(INJECTED)" in failed_status.stderr, failed_status
            assert not any(line.startswith(("unlink(", "unlinkat("))
                           for line in failed_status.stderr.splitlines()), failed_status
            assert (attempt / "marker").is_file() and (attempt / "middle/leaf/link").is_symlink(), failed_status

        # The first unlink removes either the marker or the nested symlink.
        failed = subprocess.run(
            ["strace", "--kill-on-exit", "-qq", "-e", "trace=unlinkat",
             "-e", "inject=unlinkat:error=EACCES:when=2", *command],
            check=True, capture_output=True, text=True, timeout=TIMEOUT,
        )
        assert failed.stdout == f"removal failed {errno.EACCES}\n", failed
        assert any("EACCES" in line and "(INJECTED)" in line for line in failed.stderr.splitlines()), failed
        leaf = root / "middle" / "leaf"
        assert leaf.is_dir() and (root / "marker").exists() != (leaf / "link").is_symlink(), failed
        assert outside.read_bytes() == b"untouched"


def scratch_preparation_failure(probe):
    with TemporaryDirectory() as directory:
        parent = Path(directory)
        root = parent / "work"
        root.mkdir(mode=0o700)
        (root / "marker").touch()
        outside = parent / "keep"
        outside.write_bytes(b"untouched")
        stale = root / "stale"
        stale.mkdir()
        (stale / "link").symlink_to(outside)
        (stale / "file").touch()

        run = subprocess.run(
            ["strace", "--kill-on-exit", "-qq", "-yy", "-s", "256",
             "-e", "trace=open,openat,flock,close,getdents64,statx,newfstatat,?lstat,unlink,unlinkat",
             "-e", "inject=unlinkat:error=EACCES:when=2", probe, "scratch-prepare-failure", root],
            check=True, capture_output=True, text=True, timeout=TIMEOUT,
        )
        assert run.stdout == f"prepare failed {errno.EACCES}\n", run
        trace = run.stderr.splitlines()
        opened = next(i for i, line in enumerate(trace)
                      if line.startswith("openat(") and f'"{root}"' in line and "O_NOFOLLOW" in line)
        lease = re.search(r"= (\d+)<", trace[opened])[1]
        locked = next(i for i, line in enumerate(trace) if line.startswith(f"flock({lease}<{root}>, LOCK_EX)"))
        proc = f"/proc/self/fd/{lease}"
        reading = next(i for i, line in enumerate(trace)
                       if line.startswith(("open(", "openat(")) and f'"{proc}"' in line and "O_DIRECTORY" in line)
        stream = re.search(r"= (\d+)<", trace[reading])[1]
        marker = next(i for i, line in enumerate(trace)
                      if nofollow_sample(line, f"{proc}/marker"))
        visit = next(i for i, line in enumerate(trace) if line.startswith(f"getdents64({stream}<{root}>,"))
        clears = [i for i, line in enumerate(trace) if line.startswith(("unlink(", "unlinkat("))]
        retired = next(i for i, line in enumerate(trace) if line.startswith(f"close({stream}<{root}>)"))
        released = next(i for i, line in enumerate(trace) if line.startswith(f"close({lease}<{root}>)"))
        assert len(clears) == 2 and all(f"<{stale}>" in trace[i] for i in clears), trace
        first, failure = clears
        assert opened < locked < reading < marker < visit < first < failure < retired < released, trace
        assert trace[first].endswith("= 0") and "EACCES" in trace[failure] and "(INJECTED)" in trace[failure], trace
        assert (root / "marker").is_file() and len(list(stale.iterdir())) == 1, run
        assert outside.read_bytes() == b"untouched"


def scratch_callback_order(probe):
    with TemporaryDirectory() as directory:
        for mode, expected in (("scratch-wrapper-error", 0), ("scratch-child-error", 43)):
            root = Path(directory) / mode
            run = subprocess.run([probe, mode, str(root), sys.executable], capture_output=True,
                                 timeout=TIMEOUT)
            assert run.returncode == expected, run
            assert (root / "replacement").read_bytes() == b"untouched", run
            assert not (root / "original").exists(), run
            # The callback capture renames a surviving directory on drop.
            assert not root.with_suffix(".moved").exists(), run


def single_fork(directory):
    """Split the parent's trace at the birth of the one traced child."""
    logs = {path.suffix[1:]: path.read_text() for path in directory.glob("trace.*")}
    fork = re.compile(r"(?:clone3?\(|v?fork\(|<\.\.\. (?:clone3?|v?fork) resumed>).* = ([1-9]\d*)$")
    (parent, index, child), = [(pid, i, match[1]) for pid, log in logs.items()
                               for i, line in enumerate(log.splitlines()) if (match := fork.match(line))]
    assert set(logs) == {parent, child}, logs
    calls = logs[parent].splitlines()
    return parent, child, calls[:index], calls[index + 1:], logs[child]


def channel_endpoints(lines):
    (i, call), = [(i, line) for i, line in enumerate(lines) if line.startswith("socketpair(")]
    pair = re.fullmatch(r"socketpair\(AF_UNIX, SOCK_SEQPACKET\|SOCK_CLOEXEC, 0, \[(\d+), (\d+)\]\)\s+= 0", call)
    assert pair is not None, lines
    reader, writer = pair.groups()
    assert reader != writer and min(int(reader), int(writer)) >= 3, lines
    return i, reader, writer


def failure_packet(code):
    return "".join(f"\\x{byte:02x}" for byte in code.to_bytes(4, "big") + b"NOEX")


def launch_channel(probe):
    trace = ["strace", "--kill-on-exit", "-qq", "-xx", "-e",
             "trace=socketpair,close,clone,clone3,fork,vfork,recvfrom,wait4"]
    command = [probe, "spawn-closed-stdio", probe, "reject"]

    def run(injections, expected):
        checks = [item for value in injections for item in ("-e", "inject=" + value)]
        trial = subprocess.run(trace + checks + command, capture_output=True,
                               text=True, timeout=TIMEOUT)
        if expected is None:
            assert trial.returncode == 101 and trial.stdout == "", trial
        else:
            assert trial.returncode == 0 and trial.stdout.strip() == f"launch {expected}", trial
        return trial.stderr.splitlines()

    failed_pair = run(("socketpair:error=EMFILE:when=1",), errno.EMFILE)
    assert any(line.startswith("socketpair(") and "= -1 EMFILE" in line for line in failed_pair)
    assert not any(line.startswith(("clone", "fork", "vfork", "recvfrom(", "wait4("))
                   for line in failed_pair), failed_pair

    def closed(lines, start, fd):
        return next(i for i, line in enumerate(lines) if i > start and line.startswith(f"close({fd}) "))

    failed_fork = run(("clone,clone3,fork,vfork:error=EAGAIN:when=1",), errno.EAGAIN)
    start, incoming, outgoing = channel_endpoints(failed_fork)
    fork_failed, = [i for i, line in enumerate(failed_fork) if i > start
                    and line.startswith(("clone", "fork", "vfork")) and "= -1 EAGAIN" in line]
    assert fork_failed < closed(failed_fork, start, outgoing) < closed(failed_fork, start, incoming)
    assert not any(line.startswith(("recvfrom(", "wait4(")) for line in failed_fork), failed_fork

    report = run(("recvfrom:error=EINTR:when=1", "wait4:error=EINTR:when=1"), errno.EACCES)
    start, incoming, outgoing = channel_endpoints(report)
    forked, = [(i, line.rsplit(" = ", 1)[-1]) for i, line in enumerate(report) if i > start
               and line.startswith(("clone", "fork", "vfork")) and line.rsplit(" = ", 1)[-1].isdigit()]
    fork_index, child = forked
    receives = [(i, line) for i, line in enumerate(report) if line.startswith(f"recvfrom({incoming},")]
    waits = [(i, line) for i, line in enumerate(report) if line.startswith(f"wait4({child},")]
    (interrupted_recv, first_recv), (settled_recv, last_recv) = receives
    (interrupted_wait, first_wait), (settled_wait, last_wait) = waits
    body = failure_packet(errno.EACCES)
    assert "= -1 EINTR" in first_recv and f'"{body}", 8, 0, NULL, NULL) = 8' in last_recv, report
    assert "= -1 EINTR" in first_wait and last_wait.endswith(f" = {child}"), report
    assert ", 0, NULL)" in first_wait and ", 0, NULL)" in last_wait, report
    assert fork_index < closed(report, start, outgoing) < interrupted_recv < settled_recv, report
    receiver_closed = closed(report, start, incoming)
    assert settled_recv < interrupted_wait < settled_wait < receiver_closed, report
    assert receiver_closed < closed(report, start, "2") < closed(report, start, "0"), report

    hard_read = run(("recvfrom:error=EIO:when=1",), None)
    assert any(line.startswith("recvfrom(") and "= -1 EIO" in line for line in hard_read), hard_read


def fork_masks(probe, *, musl):
    mask = "rt_sigprocmask"
    calls = f"{mask},clone,fork"
    birth_call = "fork(" if musl and os.uname().machine == "x86_64" else "clone("
    for rejected in (False, True):
        faults = ["-e", "inject=clone,fork:error=EAGAIN:when=1"] if rejected else []
        run = subprocess.run(
            ["strace", "--kill-on-exit", "-qq", "-e", f"trace={calls}", *faults,
             probe, "spawn-closed-stdio", probe, "reject"],
            check=True, capture_output=True, text=True, timeout=TIMEOUT,
        )
        expected = errno.EAGAIN if rejected else errno.EACCES
        assert run.stdout.splitlines() == [f"launch {expected}"], run
        lines = run.stderr.splitlines()
        (index, birth), = [(i, line) for i, line in enumerate(lines) if line.startswith(birth_call)]
        save, restore = lines[index - 1], lines[index + 1]
        assert save.startswith(f"{mask}(SIG_BLOCK, ~[], "), lines
        assert save.endswith(", 8) = 0"), lines
        saved = save.removeprefix(f"{mask}(SIG_BLOCK, ~[], ").removesuffix(", 8) = 0")
        assert restore == f"{mask}(SIG_SETMASK, {saved}, NULL, 8) = 0", lines
        if musl:
            assert "flags=SIGCHLD" in birth or birth.startswith("fork()"), lines
            outer = f"{mask}(SIG_BLOCK, ~[RTMIN RT_1 RT_2], "
            assert lines[index - 2].startswith(outer), lines
            assert lines[index - 2].endswith(", 8) = 0"), lines
            saved = lines[index - 2].removeprefix(outer).removesuffix(", 8) = 0")
            assert lines[index + 2] == f"{mask}(SIG_SETMASK, {saved}, NULL, 8) = 0", lines
        else:
            assert "flags=CLONE_CHILD_CLEARTID|CLONE_CHILD_SETTID|SIGCHLD" in birth, lines
        assert "CHLD" in saved, lines
        assert ("= -1 EAGAIN" in birth) == rejected, lines


def closed_stdio_spawn(probe):
    # The parent closes two slots after startup. A spawned child's library
    # hook must preserve the error channel while withholding those slots at exec.
    for args, expected in [
        ([Path(probe).with_name("no-such-vendor")], f"launch {errno.ENOENT}"),
        ([probe, "reject"], f"launch {errno.EACCES}"),
        ([probe, "reject-kind"], f"launch {errno.EINVAL}"),
        ([probe, "exit"], f"wait {127 << 8}"),
        ([probe], f"wait {127 << 8}"),
    ]:
        run = subprocess.run(
            [probe, "spawn-closed-stdio", *args],
            check=True, capture_output=True, text=True, timeout=TIMEOUT,
        )
        assert run.stdout.strip() == expected, run

    command = [probe, "spawn-closed-stdio", probe, "reject"]

    def trace(expected, fault=None):
        inject = ["-e", f"inject={fault}"] if fault else []
        run = subprocess.run(
            ["strace", "--kill-on-exit", "-qq", "-e", "raw=fcntl", "-e",
             "trace=fcntl,open,openat,close,socketpair,clone,clone3,fork,vfork", *inject, *command],
            check=True, capture_output=True, text=True, timeout=TIMEOUT,
        )
        assert run.stdout.strip() == f"launch {expected}", run
        return run.stderr.splitlines()

    lines = trace(errno.EACCES)
    placeholders = [(i, line) for i, line in enumerate(lines)
                    if line.startswith(("open(", "openat(")) and '"/",' in line
                    and "O_PATH" in line]
    (first_index, first), (second_index, second) = placeholders
    assert "O_CLOEXEC" in first and first.endswith(" = 0"), lines
    assert "O_CLOEXEC" in second and second.endswith(" = 2"), lines
    # The raw form checks the F_GETFD command and the zero variadic word.
    assert lines[first_index - 1].startswith("fcntl(0, 0x1, 0)") and "EBADF" in lines[first_index - 1], lines
    assert lines[second_index - 2].startswith("fcntl(0x1, 0x1, 0)") and lines[second_index - 2].endswith(" = 0"), lines
    assert lines[second_index - 1].startswith("fcntl(0x2, 0x1, 0)") and "EBADF" in lines[second_index - 1], lines
    (channel,) = [i for i, line in enumerate(lines) if line.startswith("socketpair(")]
    assert second_index < channel, lines

    def closed_placeholders(trace):
        return [int(line.removeprefix("close(").split(")", 1)[0])
                for line in trace if line.startswith(("close(0)", "close(2)"))]

    assert closed_placeholders(lines[channel:]) == [2, 0], lines

    for index in (second_index - 1, second_index):
        call = lines[index].split("(", 1)[0]
        ordinal = sum(line.startswith(f"{call}(") for line in lines[:index + 1])
        failed = trace(errno.EIO, f"{call}:error=EIO:when={ordinal}")
        assert "(INJECTED)" in failed[index] and "EIO" in failed[index], failed
        assert closed_placeholders(failed[index + 1:]) == [0], failed
        assert not any(line.startswith(("socketpair(", "clone", "fork", "vfork")) for line in failed), failed


def cleanup_report(probe):
    def run(mode, inject=()):
        return subprocess.run(
            ["strace", "-qq", "-e", "trace=wait4,waitid,kill,pidfd_send_signal", *inject,
             probe, mode, sys.executable], check=True, capture_output=True, text=True, timeout=TIMEOUT,
        )

    base = run("cleanup-report")
    assert base.stdout.splitlines() == ["accounted true", f"reaped {signal.SIGKILL}"], base
    # Locate the syscall flavor used by this Rust standard library.
    calls = [line.split("(", 1)[0] for line in base.stderr.splitlines()]
    waits = [call for call in calls if call in ("wait4", "waitid")]
    (kill,) = [call for call in calls if call in ("kill", "pidfd_send_signal")]
    for call, nth, error, state in (
        (waits[0], 1, errno.ECHILD, "probe"),
        (waits[0], 1, errno.EINTR, "probe"),
        (kill, 1, errno.EPERM, "kill"),
        (waits[1], 1 + (waits[0] == waits[1]), errno.EIO, "wait"),
    ):
        detail = run("cleanup-report", ["-e", f"inject={call}:error={errno.errorcode[error]}:when={nth}"])
        assert detail.stdout.splitlines() == ["accounted false", f"{state} {error}"], detail
        assert "(INJECTED)" in detail.stderr, detail

    blocking = waits[1]
    nth = 1 + (waits[0] == blocking)
    interrupted = run("cleanup-report", ["-e", f"inject={blocking}:error=EINTR:when={nth}"])
    assert interrupted.stdout == base.stdout, interrupted
    attempts = [line for line in interrupted.stderr.splitlines() if line.startswith(f"{blocking}(")]
    pid_call = attempts[nth - 1].split(",", 1)[0] + ","
    failed, retried = [line for line in attempts[nth - 1:] if line.startswith(pid_call)]
    assert "EINTR" in failed and failed.endswith("(INJECTED)"), interrupted
    assert "EINTR" not in retried, interrupted

    lost = run("cleanup-lost", ["-e", "inject=wait4:error=ECHILD:when=1"])
    assert lost.stdout.splitlines() == ["accounted false", "lost"], lost


def restoration(probe):
    def trace(mode, command, injections=()):
        flags = [item for rule in injections for item in ("-e", f"inject={rule}")]
        return subprocess.run(
            ["strace", "--kill-on-exit", "-qq", "-e", "trace=rt_sigaction,rt_sigprocmask,getpid,gettid,tgkill,wait4", *flags, probe, mode, *command],
            capture_output=True, text=True, timeout=TIMEOUT,
        )

    def ordinals(run, call, prefix):
        calls = [line for line in run.stderr.splitlines() if line.startswith(call + "(")]
        return [i for i, line in enumerate(calls, 1) if line.startswith(f"{call}({prefix},")]

    # strace counts all calls of each type in the wrapper. Locate the actual
    # SIGCHLD and SIG_SETMASK operations independently of libc startup calls.
    act, mask = "rt_sigaction", "rt_sigprocmask"
    for command, primary, projected, primary_rules in [
        ([sys.executable, "-c", "pass"], "wait 0", 0, ()),
        ([sys.executable, "-c", "raise SystemExit(37)"], f"wait {37 << 8}", 37, ()),
        ([sys.executable, "-c", "import os, signal; os.kill(os.getpid(), signal.SIGTERM)"],
         f"wait {int(signal.SIGTERM)}", -signal.SIGTERM, ()),
        (["/no-such-tool-wrapper-fixture"], f"launch {errno.ENOENT}", 127, ()),
        ([sys.executable, "-c", "pass"], f"error {errno.ENOMEM}", 1, ("wait4:error=ENOMEM:when=1",)),
    ]:
        base = trace("report", command, primary_rules)
        assert base.stdout.splitlines() == ["restored 0 0", primary], base
        actions = ordinals(base, act, "SIGCHLD")
        masks = ordinals(base, mask, "SIG_SETMASK")
        action_fail = f"{act}:error=EPERM:when={actions[-1]}"
        mask_fail = f"{mask}:error=EIO:when={masks[-1]}"
        for rules, a, m in [((), 0, 0), ((action_fail,), errno.EPERM, 0),
                            ((mask_fail,), 0, errno.EIO), ((action_fail, mask_fail), errno.EPERM, errno.EIO)]:
            detail = trace("report", command, primary_rules + rules)
            assert (detail.returncode, detail.stdout.splitlines()) == (0, [f"restored {a} {m}", primary]), detail
            cli = trace("completion", command, primary_rules + rules)
            failure = errno.ENOMEM if primary_rules else ((a or m) if projected == 0 else 0)
            assert cli.returncode == (1 if failure else projected), cli
            expected = [f"errno={failure}"] if failure else (["completed"] if projected == 0 else [])
            assert cli.stdout.splitlines() == expected, cli

    # Failing the initial disposition change produces a separate mask rollback.
    setup_fail = f"{act}:error=EPERM:when={actions[-2]}"
    command = [sys.executable, "-c", "pass"]
    rollback = trace("report", command, (setup_fail,))
    assert rollback.stdout.splitlines() == ["rollback 0", f"error {errno.EPERM}"], rollback
    rollback_mask = ordinals(rollback, mask, "SIG_SETMASK")[-1]
    both = trace("report", command, (setup_fail, f"{mask}:error=EIO:when={rollback_mask}"))
    assert both.stdout.splitlines() == [f"rollback {errno.EIO}", f"error {errno.EPERM}"], both

    # The wrapper forwards TSTP to its child and observes the matching stop.
    # Denying its self-raise avoids suspending the tracer's caller. The saved
    # stop disposition must still be reinstalled even though the raise failed.
    vendor = "import os,signal; signal.signal(signal.SIGTSTP, signal.SIG_DFL); os.kill(os.getppid(), signal.SIGTSTP); signal.pause()"
    command = [sys.executable, "-c", vendor]
    raise_fail = "tgkill:error=EBUSY:when=1"
    before = trace("report", command, (raise_fail,))
    assert before.stdout.splitlines() == ["restored 0 0", f"error {errno.EBUSY}"], before
    lines = before.stderr.splitlines()
    queued = next(index for index, line in enumerate(lines) if line.startswith("tgkill("))
    pid = int(lines[queued - 2].split("=")[1])
    tid = int(lines[queued - 1].split("=")[1])
    assert lines[queued - 2].startswith("getpid()") and lines[queued - 1].startswith("gettid()"), before
    assert lines[queued].startswith(f"tgkill({pid}, {tid}, SIGTSTP)"), before
    tid_attempt = sum(line.startswith("gettid()") for line in lines[:queued])
    unavailable = trace("report", command, (f"gettid:error=EACCES:when={tid_attempt}",))
    assert unavailable.stdout.splitlines() == ["restored 0 0", f"error {errno.EACCES}"], unavailable
    assert not any(line.startswith("tgkill(") for line in unavailable.stderr.splitlines()), unavailable
    stop_action = ordinals(before, act, "SIGTSTP")[-1]
    both = trace("report", command, (raise_fail, f"{act}:error=EIO:when={stop_action}"))
    assert both.stdout.splitlines() == [
        f"stop {int(signal.SIGTSTP)} {errno.EIO}", "restored 0 0", f"error {errno.EBUSY}"
    ], both


def parent_hook_abi(probe, *, musl):
    # Follow the actual fork, preserving each PID's syscall order. Compare
    # only the library's operations before exec and ignore vendor startup.
    trace = ("trace=clone,clone3,fork,vfork,prctl,getppid,rt_sigaction,rt_sigprocmask,execve,"
             "exit,exit_group,wait4,socketpair,pipe2,close,dup2,dup3")
    for mode, injection, action_errno, mask_errno, outcome in (
        ("report", None, 0, 0, f"wait {43 << 8}"),
        ("both", None, 0, 0, None),
        ("report", "prctl:error=EPERM:when=1", 0, 0, f"launch {errno.EPERM}"),
        ("report", "getppid:retval=0:when=1", 0, 0, f"wait {127 << 8}"),
        ("child-restore-action", None, errno.EACCES, 0, f"launch {errno.EACCES}"),
        ("child-restore-mask", None, 0, errno.EIO, f"launch {errno.EIO}"),
        ("child-restore-both", None, errno.EACCES, errno.EIO, f"launch {errno.EACCES}"),
    ):
        flags = [] if injection is None else ["-e", f"inject={injection}"]
        with TemporaryDirectory() as tmp:
            run = subprocess.run(
                ["strace", "-ff", "-qq", "--kill-on-exit", "-e", trace, *flags,
                 "-o", Path(tmp) / "trace", probe, mode, sys.executable, "-IS", "-c",
                 "raise SystemExit(43)"],
                check=True, capture_output=True, text=True, timeout=TIMEOUT,
            )
            parent, child_pid, before, after, child = single_fork(Path(tmp))
        assert before[0].startswith(f'execve("{probe}",'), before
        assert any(line.startswith(f"wait4({child_pid},") and line.endswith(f"= {child_pid}")
                   for line in after), after
        prefix, execve, _ = child.partition("execve(")
        calls = [line for line in prefix.splitlines() if line.startswith((
            "prctl(", "getppid(", "rt_sigaction(SIGCHLD,", "rt_sigprocmask(SIG_SETMASK,",
            "exit(", "exit_group(",
        )) and not line.startswith(("prctl(PR_SET_NO_NEW_PRIVS,", "prctl(PR_SET_SECCOMP,"))]
        # musl restores the mask from its inner fork guard first. Rust then
        # restores the mask saved at the outer fork.
        if musl:
            assert calls[0].startswith("rt_sigprocmask(SIG_SETMASK, ~[") and calls[0].endswith("= 0"), calls
            calls = calls[1:]
        if calls and calls[0].startswith("rt_sigprocmask(SIG_SETMASK,"):
            calls = calls[1:]
        arm, *rest = calls
        assert arm.startswith("prctl(PR_SET_PDEATHSIG, SIGKILL)"), calls
        if mode == "both":
            # The supervisor rejects implicit output peers after launch.
            # Match the sources and channel on this exact fork.
            index, reader, writer = channel_endpoints(before)
            out, err = re.findall(r"^pipe2\(\[\d+, (\d+)\], O_CLOEXEC\)\s+= 0$", "\n".join(before[:index]), re.M)
            assert len({out, err, reader, writer}) == 4 and min(map(int, (out, err, reader, writer))) >= 3
            setup, _ = prefix.split(arm)
            closed, stdout, stderr = [line for line in setup.splitlines() if line.startswith(("dup", "close("))]
            assert re.fullmatch(rf"close\({reader}\)\s+= 0", closed), prefix
            for call, source, target in ((stdout, out, 1), (stderr, err, 2)):
                assert re.fullmatch(rf"(dup2\({source}, {target}\)|dup3\({source}, {target}, 0\))\s+= {target}", call), prefix
            assert f"close({writer})" not in prefix, prefix
        else:
            assert run.stdout.splitlines() == ["restored 0 0", outcome], run
        if injection is None:
            parent_read, action, mask, *ending = rest
            assert arm.endswith("= 0") and parent_read.startswith("getppid()"), calls
            assert parent_read.endswith(f"= {parent}"), calls
            assert action.startswith("rt_sigaction(SIGCHLD, {"), calls
            assert mask.startswith("rt_sigprocmask(SIG_SETMASK, ["), calls
            for line, error in ((action, action_errno), (mask, mask_errno)):
                if error:
                    assert f"= -1 {errno.errorcode[error]} " in line, calls
                else:
                    assert line.endswith("= 0"), calls
            if action_errno or mask_errno:
                exit_call, = ending
                assert exit_call.startswith(("exit_group(", "exit(")), calls
                assert not execve, child
                assert not any("WNOHANG" in line for line in after), after
            else:
                assert execve and not ending, child
        else:
            assert not execve, child
            if injection.startswith("prctl:"):
                exit_call, = rest
                assert "= -1 EPERM " in arm and arm.endswith("(INJECTED)"), calls
            else:
                parent_read, exit_call = rest
                assert arm.endswith("= 0"), calls
                assert parent_read.startswith("getppid()") and parent_read.endswith("= 0 (INJECTED)"), calls
                assert exit_call.startswith(("exit_group(127)", "exit(127)")), calls
            assert exit_call.startswith(("exit_group(", "exit(")), calls


def parent_death(probe, early):
    # The early case must exit inside the hook before the vendor executes.
    vendor = "raise SystemExit(42)" if early else "import os; os.write(1, b'V'); os.read(0, 1)"
    mode = "gate-before-exec" if early else "supervise-child"
    with launch([probe, mode, sys.executable, "-IS", "-c", vendor]) as (wrapper, _):
        expect(wrapper.stdout, b"R" if early else b"V")
        # Only one direct child exists and it is blocked on our input.
        child, = children(wrapper.pid)
        child_fd = os.pidfd_open(child)
        try:
            wrapper.kill()
            assert wrapper.wait(timeout=TIMEOUT) == -signal.SIGKILL
            if early:
                # Reparenting is complete before the library installs
                # PDEATHSIG and compares getppid() with the saved parent.
                os.write(wrapper.stdin.fileno(), b"G")
            assert select.select([child_fd], [], [], TIMEOUT)[0], "direct child survived"
            status = os.waitid(os.P_PIDFD, child_fd, os.WEXITED)
            expected = (os.CLD_EXITED, 127) if early else (os.CLD_KILLED, signal.SIGKILL)
            assert (status.si_code, status.si_status) == expected, status
        finally:
            os.close(child_fd)


def group_member(terminal):
    # Block before forking so both members can observe their own signal
    # without a handler or a race with a default disposition.
    signal.pthread_sigmask(signal.SIG_BLOCK, {signal.SIGUSR1, signal.SIGUSR2})
    assert (os.getpgrp() == os.getpgid(os.getppid())) == terminal
    reader, writer = os.pipe()
    peer = os.fork()
    if peer == 0:
        os.close(writer)
        if os.read(reader, 1) != b"G":
            os._exit(2)
        os._exit(int(signal.SIGUSR1 in signal.sigpending()))
    os.close(reader)
    try:
        assert os.getpgid(peer) == os.getpgrp()
        os.write(1, b"R")
        signal.sigwait({signal.SIGUSR1})
        os.write(1, b"A")
        signal.sigwait({signal.SIGUSR2})
        # The shim completed the first send before it could handle the second.
        os.write(writer, b"G")
    finally:
        os.close(writer)
    _, raw = os.waitpid(peer, 0)
    seen = os.waitstatus_to_exitcode(raw)
    assert seen in (0, 1), raw
    os.write(1, b"G" if seen else b"P")


def forwarding(probe, terminal):
    vendor = [sys.executable, "-IS", __file__, "--vendor", str(int(terminal))]
    with launch([probe, "supervise-child", *vendor], terminal) as (wrapper, _):
        expect(wrapper.stdout, b"R")
        wrapper.send_signal(signal.SIGUSR1)
        expect(wrapper.stdout, b"A")
        wrapper.send_signal(signal.SIGUSR2)
        expect(wrapper.stdout, b"P" if terminal else b"G")
        assert wrapper.wait(timeout=TIMEOUT) == 0


def hangup_vendor(mode):
    parent = os.getppid()
    assert os.getpgid(parent) == os.getpgrp()
    assert (os.getsid(0) == parent) == (mode != "foreground")
    signal.pthread_sigmask(signal.SIG_BLOCK, {signal.SIGHUP, signal.SIGCONT})
    os.write(1, b"R")
    if mode == "stopped":
        os.kill(os.getpid(), signal.SIGSTOP)
    if mode != "foreground":
        # Closing the master sent this pair only to our session-leading
        # wrapper. A running signal consumer can observe CONT as well.
        for signum in (signal.SIGHUP, signal.SIGCONT):
            notice = signal.sigwaitinfo({signum})
            assert notice.si_pid == parent, (signum, notice)
    else:
        # On session-leader exit Linux sent HUP to the foreground group,
        # which includes us. Our stopped wrapper cannot have forwarded it.
        notice = signal.sigwaitinfo({signal.SIGHUP})
        assert notice.si_pid == 0, notice
    os.write(1, b"H")


def master_hangup(probe, mode):
    vendor = [sys.executable, "-IS", __file__, "--hangup-vendor", mode]
    with launch([probe, "supervise-child", *vendor], terminal=True) as (wrapper, master):
        expect(wrapper.stdout, b"R")
        child, = children(wrapper.pid)
        deadline = time.monotonic() + TIMEOUT
        # After the barrier the next blocking operation is SIGSTOP or
        # sigwaitinfo. Leave the latter vendor asleep in its synchronous wait.
        state = "T" if mode == "stopped" else "S"
        while Path(f"/proc/{child}/status").read_text().split("State:\t", 1)[1][0] != state:
            assert time.monotonic() < deadline, ("vendor did not reach expected state", state)
            time.sleep(0.01)
        master.close()
        expect(wrapper.stdout, b"H")
        assert wrapper.wait(timeout=TIMEOUT) == 0


def session_leader(probe):
    vendor = [sys.executable, "-IS", __file__, "--hangup-vendor", "foreground"]
    with subprocess.Popen([probe, "supervise-child", *vendor]) as wrapper:
        stopped = os.waitid(os.P_PID, wrapper.pid, os.WSTOPPED)
        assert stopped.si_status == signal.SIGSTOP, stopped
        os.write(1, b"S")
        wrapper.wait()


def foreground_hangup(probe):
    with launch([sys.executable, "-IS", __file__, "--session-leader", probe], terminal=True) as (leader, _):
        expect(leader.stdout, b"R")
        wrapper, = children(leader.pid)
        wrapper_fd = os.pidfd_open(wrapper)
        try:
            signal.pidfd_send_signal(wrapper_fd, signal.SIGSTOP)
            expect(leader.stdout, b"S")
            leader.kill()
            assert leader.wait(timeout=TIMEOUT) == -signal.SIGKILL
            expect(leader.stdout, b"H")
            status = Path(f"/proc/{wrapper}/status").read_text()
            pending = int(status.split("ShdPnd:\t", 1)[1].splitlines()[0], 16)
            assert pending & (1 << (signal.SIGHUP - 1)), "wrapper did not receive group hangup"
            signal.pidfd_send_signal(wrapper_fd, signal.SIGCONT)
            assert select.select([wrapper_fd], [], [], TIMEOUT)[0], "wrapper did not exit"
            status = os.waitid(os.P_PIDFD, wrapper_fd, os.WEXITED)
            assert (status.si_code, status.si_status) == (os.CLD_EXITED, 0), status
        finally:
            os.close(wrapper_fd)


def background_job(probe, *, musl):
    # This session leader stays foreground, like a shell launching a job.
    # The shim has pipes on fd 0/1 and closes fd 2 before group selection.
    # Its temporary /dev/tty open will occupy that otherwise free slot.
    vendor = """
import os
tty = os.open("/dev/tty", os.O_RDONLY)
assert os.tcgetpgrp(tty) != os.getpgid(os.getppid())
os.write(1, b"G" if os.getpgrp() == os.getpid() else b"P")
"""
    flags = r"O_RDONLY\|O_NOCTTY\|" + (r"O_LARGEFILE\|" if musl else "") + "O_CLOEXEC"
    request = rf'open(?:at\(AT_FDCWD, |\()"/dev/tty", {flags}\)'

    def tty_opens(lines):
        return [i for i, line in enumerate(lines)
                if line.startswith(("open(", "openat(")) and '"/dev/tty"' in line]

    with TemporaryDirectory() as directory:
        trace = Path(directory) / "tty"

        def run(*faults):
            result = subprocess.run(
                ["strace", "--kill-on-exit", "-qq", "-e", "trace=open,openat,close,fcntl,ioctl,getpgrp,getpgid",
                 "-o", trace, *faults, probe, "close-stderr", sys.executable, "-IS", "-c", vendor],
                process_group=0, check=True, timeout=TIMEOUT, stdout=subprocess.PIPE,
            )
            assert result.stdout == b"G", result.stdout
            return trace.read_text().splitlines()

        normal = run()
        opened, = tty_opens(normal)
        syscall = normal[opened].split("(", 1)[0]
        ordinal = sum(line.startswith(syscall + "(") for line in normal[:opened + 1])
        retry = run("-e", f"inject={syscall}:error=EINTR:when={ordinal}")
        interrupted, retried = tty_opens(retry)
        assert retried == interrupted + 1, retry
        assert re.fullmatch(rf"{request}\s+= -1 EINTR .* \(INJECTED\)", retry[interrupted]), retry

        for lines, start in ((normal, opened), (retry, retried)):
            assert re.fullmatch(rf"{request}\s+= 2", lines[start]), lines
            group = start + 1
            if musl:
                assert re.fullmatch(r"fcntl\(2, F_SETFD, FD_CLOEXEC\)\s+= 0", lines[group]), lines
                group += 1
            assert re.fullmatch(r"(getpgid\(0\)|getpgrp\(\))\s+= [1-9]\d*", lines[group]), lines
            calls = [(i, int(match[1]), line) for i, line in enumerate(lines[group + 1:], group + 1)
                     if (match := re.match(r"ioctl\((\d+), TIOCGPGRP,", line))]
            assert [fd for _, fd, _ in calls] == [2, 2, 0, 1], lines
            owner, stderr, stdin, stdout = calls
            assert owner[0] == group + 1 and owner[2].endswith(" = 0"), lines
            assert any(re.fullmatch(r"close\(2\)\s+= 0", line) for line in lines[owner[0] + 1:stderr[0]]), lines
            assert " = -1 EBADF " in stderr[2] and all(" = -1 ENOTTY " in c[2] for c in (stdin, stdout)), lines


if __name__ == "__main__":
    if sys.argv[1] == "--vendor":
        group_member(bool(int(sys.argv[2])))
        sys.exit(0)
    if sys.argv[1] == "--hangup-vendor":
        hangup_vendor(sys.argv[2])
        sys.exit(0)
    if sys.argv[1] == "--session-leader":
        session_leader(sys.argv[2])
        sys.exit(0)
    if sys.argv[1] == "--background-job":
        background_job(sys.argv[2], musl=sys.argv[3] == "musl")
        sys.exit(0)
    signal.signal(signal.SIGCHLD, signal.SIG_DFL)
    libc = ctypes.CDLL(None, use_errno=True)
    libc.prctl.argtypes = [ctypes.c_int] + [ctypes.c_ulong] * 4
    if libc.prctl(PR_SET_CHILD_SUBREAPER, 1, 0, 0, 0) != 0:
        raise OSError(ctypes.get_errno(), "PR_SET_CHILD_SUBREAPER")
    reraising(sys.argv[1], musl=False)
    reraising(sys.argv[2], musl=True)
    cleanup_report(sys.argv[1])
    closed_stdio_spawn(sys.argv[1])
    launch_channel(sys.argv[1])
    fork_masks(sys.argv[1], musl=False)
    fork_masks(sys.argv[2], musl=True)
    watched_mask(sys.argv[1])
    interrupted_receive(sys.argv[1], musl=False)
    interrupted_receive(sys.argv[2], musl=True)
    interrupted_wait(sys.argv[1])
    pipe_admission(sys.argv[1])
    scratch_release(sys.argv[1])
    scratch_release(sys.argv[2])
    scratch_preparation_failure(sys.argv[1])
    scratch_preparation_failure(sys.argv[2])
    scratch_callback_order(sys.argv[1])
    restoration(sys.argv[1])
    parent_hook_abi(sys.argv[1], musl=False)
    parent_hook_abi(sys.argv[2], musl=True)
    parent_death(sys.argv[1], early=True)
    parent_death(sys.argv[1], early=False)
    forwarding(sys.argv[1], terminal=True)
    forwarding(sys.argv[1], terminal=False)
    for probe, libc_name in zip(sys.argv[1:3], ("gnu", "musl"), strict=True):
        with launch([sys.executable, "-IS", __file__, "--background-job", probe, libc_name],
                    terminal=True) as (job, _):
            assert job.wait(timeout=TIMEOUT) == 0
    foreground_hangup(sys.argv[1])
    master_hangup(sys.argv[1], "running")
    master_hangup(sys.argv[1], "stopped")
