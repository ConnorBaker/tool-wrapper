import errno
import os
from pathlib import Path
import pty
import select
import shlex
import shutil
import signal
import subprocess
import sys
import tempfile
import time


def vendor(mode):
    interrupted = []

    def record_interrupt(signum, _frame):
        interrupted.append(signum)

    def handle_once(signum, _frame):
        signal.signal(signum, signal.SIG_DFL)
        Path("handled").touch()

    signal.signal(signal.SIGINT, record_interrupt)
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
    until(lambda: interrupted, "vendor interrupt")
    time.sleep(0.2)
    Path("interrupts").write_text(str(len(interrupted)))
    sys.exit(130)


def until(condition, description):
    deadline = time.monotonic() + 8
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
        self.pid, self.fd = pty.fork()
        if self.pid == 0:
            os.execvpe(args[0], args, os.environ | env)
        self.output = b""
        self.status = None
        self.wrapper = None

    def child(self):
        pid, parent, group, parent_group = child()
        if parent != self.pid:
            self.wrapper = os.pidfd_open(parent)
        return pid, parent, group, parent_group

    def send(self, data):
        os.write(self.fd, data)

    def read(self, expected):
        def receive():
            if select.select([self.fd], [], [], 0.05)[0]:
                try:
                    self.output += os.read(self.fd, 4096)
                except OSError as error:
                    if error.errno != errno.EIO:
                        raise
            if expected in self.output:
                self.output = self.output.split(expected, 1)[1]
                return True
            return False

        until(receive, repr(expected))

    def wait(self):
        def reap():
            pid, status = os.waitpid(self.pid, os.WNOHANG)
            if pid:
                self.status = os.waitstatus_to_exitcode(status)
                return True
            return False

        until(reap, "terminal command to exit")
        return self.status

    def close(self):
        os.close(self.fd)
        if self.wrapper is not None:
            if self.status is None:
                try:
                    signal.pidfd_send_signal(self.wrapper, signal.SIGKILL)
                except ProcessLookupError:
                    pass
            os.close(self.wrapper)
        if self.status is None:
            os.kill(self.pid, signal.SIGKILL)
            os.waitpid(self.pid, 0)


def shell_job(shell):
    terminal = Terminal(
        [shell, "--noprofile", "--norc", "-i"], PS1="test-prompt> ", HISTFILE="/dev/null"
    )
    try:
        terminal.read(b"test-prompt> ")
        terminal.send(b"./shim read &\n")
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
        assert terminal.wait() == 0, terminal.output
    finally:
        terminal.close()


def build_terminal(args, shared_group):
    terminal = Terminal(args)
    try:
        _, _, group, parent_group = terminal.child()
        assert (group == parent_group) == shared_group, (group, parent_group)
        terminal.send(b"\x03")
        assert terminal.wait() != 0, terminal.output
        assert Path("interrupts").read_text() == "1"
    finally:
        terminal.close()


def child_only_stop(pid, parent, signum):
    os.kill(pid, signum)
    until(lambda: stopped(pid), "child-only stop")
    for _ in range(10):
        event = os.waitid(os.P_PID, parent, os.WSTOPPED | os.WNOHANG | os.WNOWAIT)
        assert event is None, event
        time.sleep(0.02)


def no_terminal(handled):
    if handled:
        # A parent in another group in the same session keeps TSTP effective.
        options = dict(
            process_group=0,
            stdin=subprocess.DEVNULL,
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
        )
    else:
        options = dict(start_new_session=True)
    mode = "handle-stop" if handled else "interrupt"
    with subprocess.Popen(["./shim", mode], **options) as process:
        try:
            pid, parent, group, parent_group = child()
            assert parent == process.pid and group != parent_group
            if handled:
                process.send_signal(signal.SIGTSTP)
                until(Path("handled").exists, "vendor to handle the forwarded TSTP")
            child_only_stop(pid, parent, signal.SIGSTOP)
            os.kill(pid, signal.SIGCONT)
            if handled:
                until(lambda: not stopped(pid), "child to resume")
                child_only_stop(pid, parent, signal.SIGTSTP)
                process.send_signal(signal.SIGTSTP)
                event = until(
                    lambda: os.waitid(os.P_PID, parent, os.WSTOPPED | os.WNOHANG | os.WNOWAIT),
                    "wrapper to stop for the matching request",
                )
                assert event.si_status == signal.SIGTSTP, event
                process.send_signal(signal.SIGCONT)
                until(lambda: not stopped(pid), "forwarded continue")
            process.send_signal(signal.SIGINT)
            assert process.wait(timeout=8) == 130
            assert Path("interrupts").read_text() == "1"
        finally:
            if process.poll() is None:
                process.kill()


def main(shim, shell):
    with tempfile.TemporaryDirectory(prefix="supervision-") as directory:
        root = Path(directory)
        script = " ".join(map(shlex.quote, [sys.executable, __file__, "--vendor"]))
        wrapped = root / ".shim-wrapped"
        wrapped.write_text(f'#!{shell}\nexec {script} "$@"\n')
        wrapped.chmod(0o755)
        for name in (
            "shell", "foreground", "ninja", "ninja-console", "make", "no-terminal", "handled-stop"
        ):
            case = root / name
            case.mkdir()
            shutil.copy2(shim, case / "shim")
            (case / ".shim-wrapped").symlink_to(wrapped)
            os.chdir(case)
            print(f"supervision: {name}", flush=True)
            if name == "shell":
                shell_job(shell)
            elif name == "foreground":
                build_terminal(["./shim", "interrupt"], shared_group=True)
            elif name in ("no-terminal", "handled-stop"):
                no_terminal(name == "handled-stop")
            elif name == "make":
                Path("Makefile").write_text("all:\n\t./shim interrupt\n")
                build_terminal(["make", "-j2"], shared_group=True)
            else:
                pool = "  pool = console\n" if name == "ninja-console" else ""
                Path("build.ninja").write_text(
                    f"rule wrapped\n  command = ./shim interrupt\n{pool}"
                    "build all: wrapped\n"
                )
                build_terminal(["ninja"], shared_group=bool(pool))


if __name__ == "__main__":
    if sys.argv[1] == "--vendor":
        vendor(sys.argv[2])
    else:
        main(*sys.argv[1:])
