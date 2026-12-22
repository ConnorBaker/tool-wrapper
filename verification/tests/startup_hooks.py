"""Exercise the ELF initializer and the caller-state hook across real execs."""

import errno
import os
from pathlib import Path
import resource
import shutil
import signal
import subprocess
import sys
import tempfile


def inherited_states(shim, probe, directory):
    wrapper = directory / "tool"
    shutil.copyfile(shim, wrapper)
    wrapper.chmod(0o755)
    (directory / ".tool-wrapped").symlink_to(probe)
    for mask in range(16):
        def prepare():
            for fd in range(3):
                if mask & (1 << fd):
                    os.close(fd)
            signal.signal(signal.SIGPIPE, signal.SIG_IGN if mask & 8 else signal.SIG_DFL)

        # First observe the constructor alone, then the packaged shim's whole
        # capture/restore/exec path. Exit status works with every stdio slot closed.
        for command in (probe, wrapper):
            status = subprocess.run(
                [command, "captured-state", "_"], preexec_fn=prepare,
                stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
                timeout=10,
            ).returncode
            assert status == 16 + mask, (command, mask, status)

    # Arbitrary Unix word bytes survive the same-PID transfer, and the shim
    # inherits its process context even when started from an unrelated cwd.
    cwd = directory / "unrelated"
    cwd.mkdir()
    variable = b"raw-\xff-value"
    for zero, blocked, mask in ((b"", signal.SIGUSR1, b"10"), (b"caller-\xfe", signal.SIGUSR2, b"01")):
        words = [zero, b"transferred-image", b"", b"tail-\xff", b"with spaces"]
        env = {**os.environb, b"TOOL_WRAPPER_STARTUP_TEST": variable}
        with subprocess.Popen(words, executable=wrapper, env=env, cwd=cwd,
                              preexec_fn=lambda: signal.pthread_sigmask(signal.SIG_SETMASK, {blocked}),
                              stdout=subprocess.PIPE) as vendor:
            output, _ = vendor.communicate(timeout=10)
            expected = [str(vendor.pid).encode(), os.fsencode(cwd), variable, mask, *words, b""]
            assert (vendor.returncode, output.split(b"\0")) == (0, expected), output


def hook_errors(probe, directory):
    path = directory / "syscalls"

    def trace(*faults, already_closed=False, force_closed=False):
        argv = ["strace", "-qq", "-e", "trace=fcntl,rt_sigaction,close,execve", "-o", path]
        for fault in faults:
            argv.extend(["-e", "inject=" + fault])
        # Python ignores SIGPIPE. Pass that disposition through strace.
        argv.extend([probe, "restore-with-closed" if force_closed else "restore-caller", probe])
        if already_closed:
            argv.append("already-closed")
        status = subprocess.run(
            argv, restore_signals=False, timeout=10,
            stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE,
        ).returncode
        lines = path.read_text().splitlines()
        execs = [i for i, line in enumerate(lines) if line.startswith("execve(")]
        assert len(execs) in (1, 2), lines
        return status, lines[execs[0] + 1:execs[1] if len(execs) == 2 else None], len(execs)

    def ordinal(lines, prefix):
        calls = [s for s in lines if s.startswith(prefix.split("(")[0] + "(")]
        return next(i for i, s in enumerate(calls, 1) if s.startswith(prefix))

    status, lines, execs = trace()
    assert (status, execs) == (24, 2), lines
    fd = ordinal(lines, "fcntl(1, F_GETFD)")
    pipe = ordinal(lines, "rt_sigaction(SIGPIPE, NULL")
    for call, start, prefix in [
        ("fcntl", fd, "fcntl(1, F_GETFD)"),
        ("rt_sigaction", pipe, "rt_sigaction(SIGPIPE, NULL"),
    ]:
        status, lines, execs = trace(f"{call}:error=EINTR:when={start}")
        first = next(i for i, s in enumerate(lines) if s.startswith(prefix))
        assert (status, execs) == (24, 2) and "EINTR" in lines[first], lines
        assert lines[first + 1].startswith(prefix) and "(INJECTED)" not in lines[first + 1], lines

    status, lines, execs = trace(f"rt_sigaction:error=EACCES:when={pipe}")
    assert (status, execs) == (16, 2), lines  # A terminal query failure clears the ignored bit.

    # Terminal F_GETFD failures cause both slots to be marked before restoring SIGPIPE.
    closed = f"fcntl:error=EPERM:when={fd}..{fd + 1}"
    status, lines, execs = trace(closed)
    assert (status, execs) == (30, 2), lines
    marks = tuple(f"fcntl({fd}, F_SETFD, FD_CLOEXEC)" for fd in (1, 2))
    mark = ordinal(lines, marks[0])
    start = next(i for i, s in enumerate(lines) if s.startswith(marks[0]))
    assert lines[start + 1].startswith(marks[1]), lines
    ignore = "rt_sigaction(SIGPIPE, {sa_handler=SIG_IGN"
    assert lines[start + 2].startswith(ignore), lines
    action = sum(s.startswith("rt_sigaction(") for s in lines[:start + 3])
    # Use an explicit state for flag faults, leaving one injection per syscall.
    status, lines, execs = trace(force_closed=True)
    assert (status, execs) == (30, 2) and ordinal(lines, marks[0]) == mark, lines
    for error in ("EPERM", "EINTR"):
        status, lines, execs = trace(f"fcntl:error={error}:when={mark}", force_closed=True)
        assert (status, execs) == (64 + getattr(errno, error), 1), lines
        first = next(i for i, s in enumerate(lines) if s.startswith(marks[0]))
        assert error in lines[first], lines
        assert not any(s.startswith((*marks, ignore)) for s in lines[first + 1:]), lines

    # Use the observed ordinal, since libc and Rust also install signal actions.
    status, lines, execs = trace(closed, f"rt_sigaction:error=EIO:when={action}")
    assert (status, execs) == (64 + errno.EIO, 1), lines
    assert any(s.startswith(ignore) and "EIO" in s for s in lines[start:]), lines

    # Close stderr before the restore hook runs. Its second mark gets a real EBADF.
    status, lines, execs = trace(closed, already_closed=True)
    assert (status, execs) == (30, 2), lines
    assert any(s.startswith(marks[1]) and "EBADF" in s and "(INJECTED)" not in s for s in lines), lines


def long_installed_path(shim, probe, directory):
    nested = directory.joinpath(*(f"component-{index}-" + "x" * 45 for index in range(6)))
    nested.mkdir(parents=True)
    wrapper = nested / "tool"
    shutil.copyfile(shim, wrapper)
    wrapper.chmod(0o755)
    (nested / ".tool-wrapped").symlink_to(probe)
    trace = directory / "executable-lookups"

    def run(*options, stderr_target=subprocess.PIPE, close_stdout=False):
        result = subprocess.run(
            ["strace", "-qq", "-s", "1024", "-e",
             "trace=poll,ppoll,readlink,readlinkat,execve,rt_sigaction,fcntl,write,writev,exit,exit_group",
             "-o", trace, *options, wrapper, "captured-state", "_"],
            preexec_fn=(lambda: os.close(1)) if close_stdout else None,
            stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=stderr_target, timeout=10,
            env={**os.environ, "LC_ALL": "C"},
        )
        lines = trace.read_text().splitlines()
        execs = [line for line in lines if line.startswith("execve(")]
        cutoff = lines.index(execs[1]) if len(execs) > 1 else len(lines)
        reads = [line for line in lines[:cutoff] if '"/proc/self/exe"' in line]
        return result, reads, execs, lines

    result, reads, execs, lines = run()
    assert result.returncode == 16 and not result.stderr and len(reads) >= 2 and len(execs) == 2, lines
    assert reads[0].endswith(", 256) = 256"), reads
    assert str(wrapper) in reads[-1], reads
    assert str(nested / ".tool-wrapped") in execs[-1], execs

    call = reads[1].split("(", 1)[0]
    count = sum(line.startswith(call + "(") for line in lines[:lines.index(reads[1]) + 1])
    result, reads, execs, lines = run("-e", f"inject={call}:error=EIO:when={count}")
    assert result.returncode == 1 and len(reads) == 2 and len(execs) == 1, lines
    assert "EIO" in reads[-1], reads
    assert result.stderr == b"tool wrapper: error: I/O error (os error 5)\n", result.stderr
    assert [line.split(" ", 1)[0] for line in lines if line.startswith(("exit(", "exit_group("))] == ["exit_group(1)"], lines

    # Deliver a lookup reply with no basename through the packaged startup path.
    buffer_operand = 3 if call == "readlinkat" else 2
    result, reads, execs, lines = run(
        "-e", f"inject={call}:retval=1:poke_exit=@arg{buffer_operand}=2f:when={count}"
    )
    assert result.returncode == 1 and len(reads) == 2 and len(execs) == 1, lines
    assert result.stderr == b"tool wrapper: error: invalid installed wrapper name\n", result.stderr

    poll = next(line.split("(", 1)[0] for line in lines if line.startswith(("poll(", "ppoll(")))
    result, reads, execs, lines = run("-e", f"inject={poll}:error=EIO:when=1")
    assert result.returncode == -signal.SIGABRT and not reads and len(execs) == 1, lines
    assert not any(line.startswith(("exit(", "exit_group(")) for line in lines), lines

    # The packaged shim resets SIGPIPE and marks the repaired stdout before lookup.
    result, reads, execs, lines = run(close_stdout=True)
    assert result.returncode == 18 and not result.stderr and len(execs) == 2, lines
    mark = "fcntl(1, F_SETFD, FD_CLOEXEC)"
    index, = (i for i, line in enumerate(lines[:lines.index(execs[-1])]) if line.startswith(mark))
    assert any(line.startswith("fcntl(1, F_GETFD)") and "EBADF" in line
               for line in lines[:index]), lines
    reset = "rt_sigaction(SIGPIPE, {sa_handler=SIG_DFL"
    assert any(line.startswith(reset) and line.endswith(" = 0")
               for line in lines[lines.index(reads[-1]) + 1:index]), lines
    ordinal = sum(line.startswith("fcntl(") for line in lines[:index + 1])
    result, _, execs, lines = run("-e", f"inject=fcntl:error=EPERM:when={ordinal}", close_stdout=True)
    injected, = (line for line in lines if "(INJECTED)" in line)
    assert injected.startswith(mark) and "EPERM" in injected, lines
    assert result.returncode == 127 and len(execs) == 1, lines
    assert not any(line.startswith("fcntl(") for line in lines[lines.index(injected) + 1:]), lines
    exits = [line.split(" ", 1)[0] for line in lines if line.startswith(("exit(", "exit_group("))]
    assert exits == ["exit_group(127)"], lines
    diagnostic = b"tool wrapper: error: exec " + os.fsencode(nested / ".tool-wrapped")
    assert result.stderr == diagnostic + b": Operation not permitted (os error 1)\n", result.stderr

    (nested / ".tool-wrapped").unlink()
    result, reads, execs, lines = run()
    assert result.returncode == 127 and len(execs) == 2 and "ENOENT" in execs[-1], lines
    assert [line.split(" ", 1)[0] for line in lines if line.startswith(("exit(", "exit_group("))] == ["exit_group(127)"], lines

    # Isolate the guard after the failed vendor exec from startup and restoration.
    def guard_index(lines, execs):
        tail = range(lines.index(execs[-1]) + 1, len(lines))
        guard, = (i for i in tail if lines[i].startswith("rt_sigaction(SIGPIPE, {sa_handler=SIG_IGN"))
        return guard

    guard = guard_index(lines, execs)
    assert lines[guard].endswith(" = 0") and b"(os error 2)" in result.stderr, lines
    stderr = ("write(2,", "writev(2,")
    first_write = next(i for i, line in enumerate(lines) if line.startswith(stderr))
    assert guard < first_write, lines
    formatted = (b"tool wrapper: error: exec " + os.fsencode(nested / ".tool-wrapped")
                 + b": No such file or directory (os error 2)\n")
    assert result.stderr == formatted, (result.stderr, formatted)
    syscall = lines[first_write].split("(", 1)[0]
    written = int(lines[first_write].rsplit(" = ", 1)[1])
    assert 0 < written < len(formatted), lines
    write_ordinal = sum(line.startswith(syscall + "(") for line in lines[:first_write + 1])

    for error, expected in (
        ("EINTR", formatted),
        ("EBADF", formatted[written:]),
        ("EIO", b""),
    ):
        fault = f"inject={syscall}:error={error}:when={write_ordinal}"
        failed, _, _, failed_lines = run("-e", fault)
        injected = [line for line in failed_lines if line.startswith(stderr) and "(INJECTED)" in line]
        assert len(injected) == 1 and error in injected[0], failed_lines
        assert (failed.returncode, failed.stderr) == (127, expected), failed_lines

    second_write = next(i for i, line in enumerate(lines) if i > first_write and line.startswith(stderr))
    syscall = lines[second_write].split("(", 1)[0]
    write_ordinal = sum(line.startswith(syscall + "(") for line in lines[:second_write + 1])
    failed, _, _, failed_lines = run("-e", f"inject={syscall}:error=EIO:when={write_ordinal}")
    assert any(line.startswith(stderr) and "EIO" in line and "(INJECTED)" in line for line in failed_lines)
    assert (failed.returncode, failed.stderr) == (127, formatted[:written]), failed_lines

    reader, writer = os.pipe()
    os.close(reader)
    try:
        broken, _, execs_with_broken_pipe, broken_lines = run(stderr_target=writer)
    finally:
        os.close(writer)
    assert broken.returncode == 127 and len(execs_with_broken_pipe) == 2, broken_lines
    assert any(line.startswith(stderr) and "EPIPE" in line for line in broken_lines), broken_lines

    count = sum(line.startswith("rt_sigaction(") for line in lines[:guard + 1])
    result, reads, execs, lines = run("-e", f"inject=rt_sigaction:error=EACCES:when={count}")
    assert result.returncode == 127 and len(execs) == 2 and "ENOENT" in execs[-1], lines
    assert "EACCES" in lines[guard_index(lines, execs)] and not result.stderr, lines
    assert not any(line.startswith(stderr) for line in lines), lines



if __name__ == "__main__":
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    with tempfile.TemporaryDirectory() as tmp:
        probe = Path(sys.argv[2]).resolve()
        inherited_states(sys.argv[1], probe, Path(tmp))
        hook_errors(probe, Path(tmp))
        long_installed_path(sys.argv[1], probe, Path(tmp))
