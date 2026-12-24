"""Compare actual descriptor syscalls and errno propagation with the hook contract."""

from collections import Counter
import errno
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile


def trace(probe, directory, inject=None):
    path = directory / "trace"
    observer = ["strace", "-qq", "-e", "trace=memfd_create,fcntl,close", "-o", str(path)]
    if inject:
        observer.extend(["-e", f"inject={inject}"])
    run = subprocess.run(
        [*observer, probe, "descriptor-hooks", directory / "missing-vendor"],
        check=True, capture_output=True, text=True, timeout=20,
        env={**os.environ, "LC_ALL": "C"},
    )
    counts = Counter()
    effects = []
    lines = path.read_text().splitlines()
    for line in lines:
        match = re.match(r"^(memfd_create|fcntl)\((.*?)\)\s+=\s+(\S+)(?: ([A-Z]\w+))?", line)
        if match:
            syscall, args, result, error = match.groups()
            counts[syscall] += 1  # strace injects by syscall ordinal, including F_GETFD.
            if syscall == "memfd_create" or "F_GETFD" not in args:
                effects.append((syscall, args, int(result, 0), error, counts[syscall]))
    last_mark = max((i for i, line in enumerate(lines) if "F_SETFD" in line), default=-1)
    closes = [int(match[1]) for line in lines[last_mark + 1:]
              if (match := re.match(r"^close\((\d+)\)\s+=\s+0", line))]
    return effects, run.stdout.strip(), closes


def check(probe, directory):
    events, output, closes = trace(probe, directory)
    assert output == f"exec {errno.ENOENT} 7", output
    assert len(events) == 9, events
    slots = []
    for i, name in enumerate(["hook-a", "hook-b", "hook-c"]):
        create, duplicate = events[2*i:2*i + 2]
        assert create[:2] == ("memfd_create", f'"{name}", MFD_CLOEXEC'), create
        assert create[2] >= 0 and create[3] is None, create
        assert duplicate[:2] == ("fcntl", f"{create[2]}, F_DUPFD_CLOEXEC, 3"), duplicate
        assert duplicate[2] >= 3 and duplicate[2] != create[2] and duplicate[3] is None, duplicate
        slots.append(duplicate[2])
    assert len(set(slots)) == 3, slots
    assert [fd for fd in closes if fd in slots] == slots, closes
    expected = [("fcntl", f"{fd}, F_SETFD, 0", 0, None) for fd in slots]
    assert [event[:4] for event in events[6:]] == expected, events

    # A failed reserve stops before another owner or hook can be registered.
    # The same errno can arise on either operation.
    # Inspect the exact inheritable prefix before drop and all three closes after.
    for index, error, kept, reply in [
        (2, "ENOMEM", range(3), f"reserve Create {errno.ENOMEM}"),
        (2, "EMFILE", range(3), f"reserve Create {errno.EMFILE}"),
        (3, "EMFILE", range(4), f"reserve Duplicate {errno.EMFILE}"),
        (3, "EINTR", range(4), f"reserve Duplicate {errno.EINTR}"),
        (6, "EPERM", range(7), f"exec {errno.EPERM} 0"),
        (7, "EACCES", range(8), f"exec {errno.EACCES} 1"),
        (8, "EIO", range(9), f"exec {errno.EIO} 3"),
    ]:
        syscall, _, _, _, ordinal = events[index]
        observed, output, closes = trace(probe, directory, f"{syscall}:error={error}:when={ordinal}")
        wanted = [(*events[j][:2], -1, error) if j == index else events[j][:4] for j in kept]
        assert [e[:4] for e in observed] == wanted, (error, observed, wanted)
        assert output == reply, (error, output, reply)
        if reply.startswith("exec"):
            assert [fd for fd in closes if fd in slots] == slots, closes


def check_lease_launch(probe, directory):
    path = directory / "lease-trace"

    def launch(*options):
        result = subprocess.run(
            ["strace", "-qq", "-e", "trace=%process,fcntl", "-o", str(path), *options,
             probe, "lease-launch", directory / "missing-vendor"],
            check=True, capture_output=True, text=True, timeout=20,
            env={**os.environ, "LC_ALL": "C"},
        )
        lines = path.read_text().splitlines()
        fcntls = [line for line in lines if line.startswith("fcntl(")]
        [(ordinal, duplicate)] = [(i, line) for i, line in enumerate(fcntls, 1)
                                  if "F_DUPFD_CLOEXEC" in line]
        spawned = any(re.match(r"^(clone3?|fork|vfork)\(", line) for line in lines)
        return ordinal, duplicate, spawned, result.stdout.strip()

    ordinal, duplicate, spawned, output = launch()
    slot = re.search(r"F_DUPFD_CLOEXEC, 3\)\s+= (\d+)", duplicate)
    assert slot and int(slot[1]) >= 3, duplicate
    assert spawned and output == f"launch {errno.ENOENT}", (spawned, output)
    for error in ["EMFILE", "EINTR"]:
        _, duplicate, spawned, output = launch("-e", f"inject=fcntl:error={error}:when={ordinal}")
        assert "= -1 " + error in duplicate and "INJECTED" in duplicate, duplicate
        assert not spawned and output == f"launch {getattr(errno, error)}", (spawned, output)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as root:
        source = Path(root) / "input"
        source.write_bytes(b"input")
        subprocess.run([sys.argv[1], "rewrite-slot", source], timeout=10, check=True)
        check(sys.argv[1], Path(root))
        check_lease_launch(sys.argv[1], Path(root))
