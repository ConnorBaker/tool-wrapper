from contextlib import closing, suppress
import os
from pathlib import Path
import resource
import select
import shlex
import shutil
import signal
import subprocess
import sys
import tempfile
import time

TIMEOUT = 8
PROBES = (signal.SIGUSR1, signal.SIGUSR2)
PROBE_BITS = sum(1 << (signum - 1) for signum in PROBES)


def vendor(mode):
    if mode == "exit-code":
        sys.exit(128 + signal.SIGTERM)
    if mode == "exit-signal":
        signal.signal(signal.SIGTERM, signal.SIG_DFL)
        signal.pthread_sigmask(signal.SIG_UNBLOCK, {signal.SIGTERM})
        signal.raise_signal(signal.SIGTERM)
        raise AssertionError("vendor survived SIGTERM")

    def handle_once(signum, _frame):
        signal.signal(signum, signal.SIG_DFL)
        Path("handled").touch()

    watched = {signal.SIGINT, *PROBES}
    if mode != "read":
        signal.pthread_sigmask(signal.SIG_BLOCK, watched)
    if mode == "handle-stop":
        signal.signal(signal.SIGTSTP, handle_once)
    pid, parent = os.getpid(), os.getppid()
    Path("ready.tmp").write_text(
        f"{pid} {parent} {os.getpgrp()} {os.getpgid(parent)}"
    )
    Path("ready.tmp").rename("ready")
    if mode == "read":
        sys.stdout.buffer.write(b"received:" + sys.stdin.buffer.readline())
        sys.stdout.buffer.flush()
        return
    count = 0
    while event := signal.sigtimedwait(watched, TIMEOUT):
        if event.si_signo == signal.SIGINT:
            count += 1
            Path("interrupts").write_text(str(count))
        elif event.si_signo == signal.SIGUSR1 and count:
            sys.exit(130)
    raise AssertionError("vendor timed out waiting for a signal")


def until(condition, description):
    deadline = time.monotonic() + TIMEOUT
    while time.monotonic() < deadline:
        if result := condition():
            return result
        time.sleep(0.02)
    raise AssertionError(f"Timed out waiting for {description}")


def child():
    until(Path("ready").exists, "vendor startup")
    return [int(field) for field in Path("ready").read_text().split()]


def stopped(pid):
    return Path(f"/proc/{pid}/status").read_text().split("State:\t", 1)[1][0] == "T"


class Terminal:
    def __init__(self, args, **env):
        self.fd, slave = os.openpty()
        try:
            # This single-threaded driver starts a fresh session on the slave.
            self.command = subprocess.Popen(
                args, pass_fds=(slave,), preexec_fn=lambda: os.login_tty(slave), env=os.environ | env
            )
        except BaseException:
            os.close(self.fd)
            raise
        finally:
            os.close(slave)
        self.output = b""
        self.wrapper = None

    def child(self):
        pid, parent, group, parent_group = child()
        self.wrapper = os.pidfd_open(parent)
        return pid, parent, group, parent_group

    def send(self, data):
        os.write(self.fd, data)

    def read(self, expected):
        deadline = time.monotonic() + TIMEOUT
        while expected not in self.output:
            left = max(0, deadline - time.monotonic())
            assert left and select.select([self.fd], [], [], left)[0], (expected, self.output)
            data = os.read(self.fd, 4096)
            if not data:
                raise EOFError((expected, self.output))
            self.output += data
        self.output = self.output.split(expected, 1)[1]

    def close(self):
        os.close(self.fd)
        if self.wrapper is not None:
            with suppress(ProcessLookupError):
                signal.pidfd_send_signal(self.wrapper, signal.SIGKILL)
            os.close(self.wrapper)
        self.command.kill()
        self.command.wait(timeout=TIMEOUT)


def shell_job(shell):
    with closing(Terminal(
        [shell, "--noprofile", "--norc", "-i"], PS1="test-prompt> ", HISTFILE="/dev/null"
    )) as terminal:
        terminal.read(b"test-prompt> ")
        terminal.send(b"../shim read &\n")
        pid, parent, group, parent_group = terminal.child()
        assert group == parent_group, (group, parent_group)
        until(lambda: stopped(pid) and stopped(parent), "background read to stop the job")
        terminal.send(b"fg\n")
        until(
            lambda: os.tcgetpgrp(terminal.fd) == group
            and not stopped(pid)
            and not stopped(parent),
            "fg to resume the job",
        )
        terminal.send(b"\x1a")
        until(lambda: stopped(pid) and stopped(parent), "Ctrl-Z to stop the job")
        terminal.send(b"fg\n")
        until(lambda: os.tcgetpgrp(terminal.fd) == group, "job to regain the foreground")
        terminal.send(b"test-input\n")
        terminal.read(b"received:test-input")
        terminal.send(b"exit\n")
        assert terminal.command.wait(timeout=TIMEOUT) == 0, terminal.output


def finish_interrupt(send_signal):
    # A round trip through the supervisor lets it process the interrupt before
    # the vendor exits. Linux prioritizes pending INT ahead of USR1.
    until(Path("interrupts").exists, "vendor to receive SIGINT")
    send_signal(signal.SIGUSR1)


def build_terminal(args, shared_group):
    with closing(Terminal(args)) as terminal:
        _, _, group, parent_group = terminal.child()
        assert (group == parent_group) == shared_group, (group, parent_group)
        terminal.send(b"\x03")
        finish_interrupt(lambda signum: signal.pidfd_send_signal(terminal.wrapper, signum))
        assert terminal.command.wait(timeout=TIMEOUT) != 0, terminal.output
        assert Path("interrupts").read_text() == "1"


def pending_probes(pid):
    status = Path(f"/proc/{pid}/status").read_text()
    return int(status.split("ShdPnd:\t", 1)[1].splitlines()[0], 16) & PROBE_BITS


def child_only_stop(pid, parent, signum):
    os.kill(pid, signum)
    until(lambda: stopped(pid), "child-only stop")
    # While stopped, the vendor cannot consume these signals. Forwarding both
    # requires the wrapper to poll the child's status between the two sends.
    for probe in PROBES:
        os.kill(parent, probe)

    def both_forwarded():
        event = os.waitid(os.P_PID, parent, os.WSTOPPED | os.WNOHANG | os.WNOWAIT)
        assert event is None, event
        return pending_probes(pid) == PROBE_BITS

    until(both_forwarded, "wrapper to forward both signals while the child is stopped")


def no_terminal(handled):
    mode = "handle-stop" if handled else "interrupt"
    # A parent in another group in the same session keeps TSTP effective.
    with subprocess.Popen(
        ["../shim", mode], start_new_session=not handled, process_group=0 if handled else None,
        stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
    ) as process:
        try:
            pid, parent, group, parent_group = child()
            assert parent == process.pid and group != parent_group
            if handled:
                process.send_signal(signal.SIGTSTP)
                until(Path("handled").exists, "vendor to handle the forwarded TSTP")
            child_only_stop(pid, parent, signal.SIGSTOP)
            os.kill(pid, signal.SIGCONT)
            if handled:
                until(lambda: not pending_probes(pid), "resumed vendor to consume both signals")
                child_only_stop(pid, parent, signal.SIGTSTP)
                process.send_signal(signal.SIGTSTP)
                event = until(
                    lambda: os.waitid(os.P_PID, parent, os.WSTOPPED | os.WNOHANG | os.WNOWAIT),
                    "wrapper to stop for the matching request",
                )
                assert event.si_status == signal.SIGTSTP, event
                process.send_signal(signal.SIGCONT)
            until(lambda: not pending_probes(pid), "continued vendor to consume both signals")
            process.send_signal(signal.SIGINT)
            finish_interrupt(process.send_signal)
            assert process.wait(timeout=TIMEOUT) == 130
            assert Path("interrupts").read_text() == "1"
        finally:
            if process.poll() is None:
                process.kill()


def failed_exec(shim, directory):
    missing = directory / "missing"
    shutil.copy2(shim, missing)
    result = subprocess.run([missing], stderr=subprocess.PIPE, timeout=TIMEOUT)
    assert result.returncode == 127 and b"wrapper: error: exec" in result.stderr, result
    with open("/dev/full", "wb") as full:
        result = subprocess.run([missing], stderr=full, timeout=TIMEOUT)
        assert result.returncode == 127, result
    reader, writer = os.pipe()
    os.close(reader)
    with os.fdopen(writer, "wb") as broken:
        for restore_signals in (True, False):
            result = subprocess.run(
                [missing], stderr=broken, restore_signals=restore_signals, timeout=TIMEOUT
            )
            assert result.returncode == 127, result


def launcher_entry(probe, directory):
    # Exercise the same public entry with a caller-provided argv[0].
    def run(*args, close_stdin=False):
        return subprocess.run(
            ["launcher-fixture", "--private", *args], executable=probe,
            stderr=subprocess.PIPE, timeout=TIMEOUT,
            stdin=subprocess.DEVNULL,
            preexec_fn=(lambda: os.close(0)) if close_stdin else None,
        )

    bad_path = run("relative")
    assert bad_path.returncode == 1 and bad_path.stderr.startswith(b"tool wrapper: error:"), bad_path
    public_path = directory / "my-tool"
    failure = run(public_path, "error")
    assert (failure.returncode, failure.stderr) == (1, b"my-tool wrapper: error: injected adapter error\n"), failure
    # Neither selecting a launcher path nor rejecting it may query the shim.
    trace = directory / "launcher-lookups"
    for args, expected in [(("relative",), bad_path), ((public_path, "error"), failure)]:
        result = subprocess.run(
            ["strace", "-qq", "--argv0=launcher-fixture", "-e", "trace=readlink,readlinkat",
             "-o", trace, probe, "--private", *args],
            stdin=subprocess.DEVNULL, stderr=subprocess.PIPE, timeout=TIMEOUT,
        )
        assert (result.returncode, result.stderr) == (expected.returncode, expected.stderr), result
        assert '"/proc/self/exe"' not in trace.read_text(), trace.read_text()
    effect = run(public_path, "effect")
    assert (effect.returncode, effect.stderr) == (
        1, b"my-tool wrapper: error: adapter formatter effect\ninjected adapter error\n"
    ), effect
    returned = run(public_path, bytes([0xff]))
    assert (returned.returncode, returned.stderr) == (255, b""), returned
    captured = run(public_path, "capture", close_stdin=True)
    assert (captured.returncode, captured.stderr) == (1, b""), captured


def child_exit_wakeup():
    # Hold the target alive through a nonblocking poll and put a sibling's
    # SIGCHLD in the pending set. WNOWAIT leaves both notification and status
    # available. Both orderings below use process gates instead of sleeps.
    watched = {signal.SIGCHLD}
    original = signal.pthread_sigmask(signal.SIG_BLOCK, watched)
    try:
        for coalesced in (True, False):
            with subprocess.Popen(
                [sys.executable, "-c", "import sys; sys.stdin.buffer.read(); sys.exit(37)"],
                stdin=subprocess.PIPE,
            ) as target, subprocess.Popen([sys.executable, "-c", "pass"]) as sibling:
                try:
                    flags = os.WEXITED | os.WNOWAIT | os.WNOHANG
                    until(lambda: os.waitid(os.P_PID, sibling.pid, flags), "sibling exit")
                    assert target.poll() is None
                    if coalesced:
                        target.stdin.close()
                        until(lambda: os.waitid(os.P_PID, target.pid, flags), "target exit")
                    info = signal.sigtimedwait(watched, TIMEOUT)
                    assert info and info.si_pid == sibling.pid, info
                    if not coalesced:
                        # The stale wake was consumed before the target exits.
                        assert target.poll() is None
                        target.stdin.close()
                        info = signal.sigtimedwait(watched, TIMEOUT)
                        assert info and info.si_pid == target.pid, info
                    # Even a coalesced wake carrying the sibling's PID is
                    # sufficient when the supervisor polls its own target.
                    assert target.poll() == 37
                    assert not signal.sigpending() & watched
                finally:
                    target.stdin.close()
    finally:
        signal.pthread_sigmask(signal.SIG_SETMASK, original)


def process_and_file_contracts(probe, directory):
    child_exit_wakeup()
    subprocess.run(
        [probe, "sigchld-siblings", sys.executable, __file__], check=True, timeout=TIMEOUT,
    )
    missing = directory / "missing command"
    for mode in ("missing-exec", "missing-run"):
        result = subprocess.run(
            [probe, mode, missing], stderr=subprocess.PIPE, timeout=TIMEOUT
        )
        assert result.returncode == 127 and os.fsencode(missing) in result.stderr, result

    for stream, code in [
        ("stdin", "assert sys.stdin.buffer.read() == b''"),
        ("stdout", "sys.stdout.buffer.write(b'x' * (1 << 20))"),
        ("stderr", "sys.stderr.buffer.write(b'x' * (1 << 20))"),
    ]:
        subprocess.run(
            [probe, stream, sys.executable, "-c", f"import sys; {code}"],
            check=True, timeout=TIMEOUT,
        )

    # Linux can commit part of a buffered pwrite on a pre-existing file
    # before the next pwrite reaches RLIMIT_FSIZE and fails with EFBIG.
    partial = directory / "partial"
    partial.write_bytes(b"0123456789")

    def limit_file_size():
        signal.pthread_sigmask(signal.SIG_BLOCK, [signal.SIGXFSZ])
        resource.setrlimit(resource.RLIMIT_FSIZE, (5, 5))

    subprocess.run(
        [probe, "partial-write", partial], preexec_fn=limit_file_size,
        check=True, timeout=TIMEOUT,
    )
    assert partial.read_bytes() == b"012WX56789"

    sparse = directory / "sparse"
    with sparse.open("wb") as file:
        file.truncate(256 * 1024**2)

    def limit_address_space():
        limit = 96 * 1024**2
        resource.setrlimit(resource.RLIMIT_AS, (limit, limit))

    subprocess.run(
        [probe, "allocate", sparse], preexec_fn=limit_address_space,
        check=True, timeout=TIMEOUT,
    )


def main(shim, shell, passthrough, probe, launcher):
    with tempfile.TemporaryDirectory(prefix="supervision-") as directory:
        root = Path(directory)
        launcher_entry(launcher, root)
        failed_exec(passthrough, root)
        process_and_file_contracts(probe, root)
        script = shlex.join([sys.executable, __file__, "--vendor"])
        wrapped = root / ".shim-wrapped"
        wrapped.write_text(f'#!{shell}\nexec {script} "$@"\n')
        wrapped.chmod(0o755)
        shutil.copy2(shim, root / "shim")
        # Force the supervisor to reset and unblock TERM to reproduce a signal death.
        def ignore_and_block_term():
            signal.signal(signal.SIGTERM, signal.SIG_IGN)
            signal.pthread_sigmask(signal.SIG_BLOCK, {signal.SIGTERM})

        for mode, expected in [("exit-code", 128 + signal.SIGTERM), ("exit-signal", -signal.SIGTERM)]:
            result = subprocess.run(
                [root / "shim", mode], preexec_fn=ignore_and_block_term, timeout=TIMEOUT,
            )
            assert result.returncode == expected, (mode, result)
        for name in (
            "shell", "foreground", "preconfigured-group", "ninja", "ninja-console",
            "make", "no-terminal", "handled-stop"
        ):
            case = root / name
            case.mkdir()
            os.chdir(case)
            print(f"supervision: {name}", flush=True)
            if name == "shell":
                shell_job(shell)
            elif name == "foreground":
                build_terminal(["../shim", "interrupt"], shared_group=True)
            elif name == "preconfigured-group":
                build_terminal([probe, name, wrapped, "interrupt"], shared_group=True)
            elif name in ("no-terminal", "handled-stop"):
                no_terminal(name == "handled-stop")
            elif name == "make":
                Path("Makefile").write_text("all:\n\t../shim interrupt\n")
                build_terminal(["make", "-j2"], shared_group=True)
            else:
                pool = "  pool = console\n" if name == "ninja-console" else ""
                Path("build.ninja").write_text(
                    f"rule wrapped\n  command = ../shim interrupt\n{pool}"
                    "build all: wrapped\n"
                )
                build_terminal(["ninja"], shared_group=bool(pool))


if __name__ == "__main__":
    if sys.argv[1] == "--vendor":
        vendor(sys.argv[2])
    elif sys.argv[1] == "--release-sibling":
        # Our supervisor's other child stays alive on a pipe until we release
        # it. Hold the supervisor inside run_command until that child has exited.
        with os.fdopen(os.pidfd_open(int(sys.argv[2])), "rb", buffering=0) as sibling:
            poller = select.poll()
            poller.register(sibling, select.POLLIN)
            os.write(1, b"G")
            assert poller.poll(TIMEOUT * 1000) == [(sibling.fileno(), select.POLLIN)]
    else:
        main(*sys.argv[1:])
