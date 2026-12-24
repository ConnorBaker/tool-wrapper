"""Compare nested response-file replay with a direct GNU ar invocation."""

import errno
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path


def traced_directory(entry):
    # strace escapes the same temporary directory in pathnames and fd labels.
    prefix, separator, _ = entry.partition('/ar", [')
    assert separator and prefix.startswith('execve("'), entry
    return prefix.removeprefix('execve("')


def check(directory, wrapper, ar):
    shim = directory / "ar"
    shutil.copy(wrapper, shim)
    (directory / ".ar-wrapped").symlink_to(ar)
    members = [b"member one", b'quote"slash\\', b"raw-\xc3\xa9"]
    for i, name in enumerate(members):
        path = directory / os.fsdecode(name)
        path.write_bytes(bytes([i]))
        os.utime(path, (42, 42))
    subprocess.run([ar, "crD", "direct.a", *members], cwd=directory, check=True)

    (directory / "outer").write_bytes(
        b'@operation "wrapped.a" "member one" quote\\"slash\\\\ raw-\xc3\xa9\n'
    )
    archive = directory / "wrapped.a"
    expected = (directory / "direct.a").read_bytes()

    def read_counts(events, name="operation"):
        remaining = (directory / name).stat().st_size + 1
        label = f"<{root}/{name}>"
        observed = [line for line in events if line.startswith("read(") and label in line]
        replies = []
        for line in observed:
            args, reply = line.rsplit(" = ", 1)
            count = int(args.rsplit(", ", 1)[1].removesuffix(")"))
            sent = int(reply)
            assert 0 <= sent <= count <= remaining and count > 0, observed
            remaining -= sent
            replies.append(sent)
        assert replies and replies[-1] == 0 and all(n > 0 for n in replies[:-1]), observed
        assert remaining == 1, observed

    def traced(injection=None, *, limit_write=False):
        archive.unlink(missing_ok=True)
        trace = directory / "trace"
        flags = [] if injection is None else ["-e", f"inject={injection}"]
        command = [shim, "@outer"]
        if limit_write:
            command = [sys.executable, "-c", """
import os
import resource
import signal
import sys

signal.signal(signal.SIGXFSZ, signal.SIG_IGN)
resource.setrlimit(resource.RLIMIT_FSIZE, (2, 2))
os.execv(sys.argv[1], sys.argv[1:])
""", *command]
        result = subprocess.run(
            ["strace", "-qq", "-y", "-s", str(max(32, len(os.fsencode(shim)))),
             "-e", "trace=open,openat,statx,newfstatat,fstat,lseek,read,pwrite64,close,memfd_create,execve", *flags,
             "-o", trace, *command],
            cwd=directory, capture_output=True, timeout=10,
        )
        return result, trace.read_text().splitlines()

    # An unchanged walk reads both files but hands the original @ argument
    # to ar. Flattening it can produce the same archive, so check both.
    (directory / "operation").write_bytes(b"crD\n")
    result, unchanged = traced()
    entry, vendor = [line for line in unchanged if line.startswith("execve(")]
    root = traced_directory(entry)
    assert vendor.startswith(f'execve("{root}/.ar-wrapped", ["{root}/ar", "@outer"], '), vendor
    result.check_returncode()
    before_exec = unchanged[:unchanged.index(vendor)]
    read_counts(before_exec, "outer")
    read_counts(before_exec)
    assert not any(line.startswith("memfd_create(") for line in before_exec), before_exec
    assert archive.read_bytes() == expected

    # The nested edit stages both the operation file and its parent. GNU ar
    # must resolve their inherited descriptors and decode the untouched names.
    (directory / "operation").write_bytes(b"crU\n")
    result, events = traced()
    result.check_returncode()
    assert archive.read_bytes() == expected
    child = f"<{root}/operation>"
    seeks = [line for line in events if line.startswith("lseek(")]
    child_seeks = [(i, line) for i, line in enumerate(seeks, 1) if child in line]
    assert len(child_seeks) == 2, child_seeks
    (end_number, measured), (rewind_number, rewound) = child_seeks
    descriptor = measured.split(",", 1)[0].removeprefix("lseek(")
    assert measured.split("=", 1)[0].strip() == f"lseek({descriptor}, 0, SEEK_END)"
    assert measured.rsplit("=", 1)[1].strip() == "4", events
    assert rewound.split("=", 1)[0].strip() == f"lseek({descriptor}, 0, SEEK_SET)"
    assert rewound.rsplit("=", 1)[1].strip() == "0", events
    first_read = next(line for line in events if line.startswith("read(") and child in line)
    assert first_read.startswith(f"read({descriptor},"), events
    assert events.index(measured) < events.index(rewound) < events.index(first_read), events
    read_counts(events)

    stat_names = ("statx(", "newfstatat(", "fstat(")
    path_status, = [
        line for line in events if line.startswith(stat_names) and '"operation"' in line
        and line.endswith(" = 0")
    ]
    opened, = [line for line in events if line.startswith(("open(", "openat(")) and child in line]
    handle_status, = [
        line for line in events if line.startswith(stat_names) and child in line and line.endswith(" = 0")
    ]
    assert path_status.startswith((
        'newfstatat(AT_FDCWD, "operation",',
        f'newfstatat(AT_FDCWD<{root}>, "operation",',
    )), events
    assert ', 0) = 0' in path_status, events
    assert handle_status.startswith(f"fstat({descriptor},"), events
    assert 'S_IFREG' in path_status and 'S_IFREG' in handle_status, events
    for flag in ("O_RDONLY", "O_NOCTTY", "O_NONBLOCK", "O_CLOEXEC"):
        assert flag in opened, events
    assert opened.rsplit("=", 1)[1].strip() == descriptor, events
    assert handle_status.split("(", 1)[1].startswith(f"{descriptor},"), events
    assert events.index(path_status) < events.index(opened) < events.index(handle_status) < events.index(measured), events

    open_call = opened.split("(", 1)[0]
    open_request = opened.split(" = ", 1)[0]
    open_number = [line for line in events if line.startswith(f"{open_call}(")].index(opened) + 1
    for code in (errno.EINTR, errno.EIO):
        label = errno.errorcode[code]
        attempt, sampled = traced(f"{open_call}:error={label}:when={open_number}")
        child_opens = [line for line in sampled if line.startswith(f"{open_request} = ")]
        assert f"= -1 {label} " in child_opens[0] and child_opens[0].endswith("(INJECTED)"), sampled
        if code == errno.EINTR:
            attempt.check_returncode()
            assert archive.read_bytes() == expected
            assert len(child_opens) == 2 and child in child_opens[1], sampled
        else:
            assert attempt.returncode == 1 and not attempt.stdout, attempt
            assert b"operation" in attempt.stderr and f"(os error {code})".encode() in attempt.stderr, attempt
            assert len(child_opens) == 1 and not any(child in line for line in sampled), sampled
            assert sum(line.startswith("execve(") for line in sampled) == 1, sampled
            assert not archive.exists()

    child_stage, parent_stage = [line for line in events if line.startswith("memfd_create(")]
    assert child_stage.startswith('memfd_create("gnu-response", MFD_CLOEXEC)'), child_stage
    candidate = child_stage.rsplit("=", 1)[1].strip()
    request = rf'pwrite64({candidate}, "\"crD\"\n", 6, 0)'
    child_write, parent_write = [line for line in events if line.startswith("pwrite64(")]
    assert child_write == f"{request} = 6", child_write
    assert events.index(child_stage) < events.index(child_write) < events.index(parent_stage) < events.index(parent_write)

    result, staged_events = traced("pwrite64:error=EINTR:when=1")
    result.check_returncode()
    assert archive.read_bytes() == expected
    interrupted, retried, _ = [line for line in staged_events if line.startswith("pwrite64(")]
    assert interrupted.startswith(request) and "= -1 EINTR " in interrupted, staged_events
    assert interrupted.endswith("(INJECTED)") and retried == f"{request} = 6", staged_events

    result, staged_events = traced(limit_write=True)
    assert result.returncode == 1 and f"(os error {errno.EFBIG})".encode() in result.stderr, result
    assert not archive.exists()
    first, suffix = [line for line in staged_events if line.startswith("pwrite64(")]
    partial = first.split(",", 1)[0].removeprefix("pwrite64(")
    assert first == rf'pwrite64({partial}, "\"crD\"\n", 6, 0) = 2', first
    assert suffix.startswith(rf'pwrite64({partial}, "rD\"\n", 4, 2) = -1 EFBIG '), suffix
    closed, = [line for line in staged_events if line.startswith(f"close({partial})")]
    assert staged_events.index(first) < staged_events.index(suffix) < staged_events.index(closed), staged_events

    for injection, diagnostic in (
        ("memfd_create:error=ENOMEM", f"(os error {errno.ENOMEM})".encode()),
        ("memfd_create:error=EINTR", f"(os error {errno.EINTR})".encode()),
        ("pwrite64:error=EIO", f"(os error {errno.EIO})".encode()),
        ("pwrite64:retval=0", b"failed to write whole buffer"),
    ):
        result, staged_events = traced(f"{injection}:when=1")
        assert result.returncode == 1 and b"operation" in result.stderr and diagnostic in result.stderr, result
        assert sum(line.startswith("execve(") for line in staged_events) == 1, staged_events
        assert not archive.exists()
        creation, = [line for line in staged_events if line.startswith("memfd_create(")]
        writes = [line for line in staged_events if line.startswith("pwrite64(")]
        if injection.startswith("memfd_create"):
            assert creation.endswith("(INJECTED)") and not writes, staged_events
        else:
            write, = writes
            assert write.startswith(request) and write.endswith("(INJECTED)"), staged_events
            close, = [line for line in staged_events if line.startswith(f"close({candidate})")]
            assert staged_events.index(creation) < staged_events.index(write) < staged_events.index(close), staged_events

    def failed_response(result, events, descriptor, diagnostic):
        assert result.returncode == 1 and not result.stdout, result
        assert b"operation" in result.stderr and diagnostic in result.stderr, result
        assert any(line.startswith(f"close({descriptor})") for line in events), events
        assert sum(line.startswith("execve(") for line in events) == 1, events
        assert not any(line.startswith("memfd_create(") for line in events), events
        assert not archive.exists()

    # A failed descriptor stat must release the opened slot before returning.
    stat_call = handle_status.split("(", 1)[0]
    attempts = [line for line in events if line.startswith(f"{stat_call}(")]
    number = attempts.index(handle_status) + 1
    result, failed_events = traced(f"{stat_call}:error=EIO:when={number}")
    failed_stat, = [line for line in failed_events if line.startswith(f"{stat_call}(") and child in line]
    assert "= -1 EIO " in failed_stat and failed_stat.endswith("(INJECTED)"), failed_events
    failed_handle = failed_stat.split("(", 1)[1].split(",", 1)[0]
    assert not any(line.startswith((f"lseek({failed_handle},", f"read({failed_handle},")) for line in failed_events), failed_events
    failed_response(result, failed_events, failed_handle, f"(os error {errno.EIO})".encode())

    # A seek error is terminal even when errno is EINTR. The failed attempt
    # must be the last operation on this file before the descriptor closes.
    for number, mode, code, measured_first in (
        (end_number, "SEEK_END", errno.EIO, False),
        (rewind_number, "SEEK_SET", errno.EINTR, True),
    ):
        label = errno.errorcode[code]
        result, failed_events = traced(f"lseek:error={label}:when={number}")
        child_calls = [
            line for line in failed_events if child in line and line.startswith(("lseek(", "close(", "read("))
        ]
        *seen, failure, closed = child_calls
        descriptor = failure.split(",", 1)[0].removeprefix("lseek(")
        assert len(seen) == measured_first, failed_events
        if measured_first:
            assert seen[0].startswith(f"lseek({descriptor}, 0, SEEK_END)"), failed_events
            assert seen[0].rsplit("=", 1)[1].strip() == "4", failed_events
        assert failure.startswith(f"lseek({descriptor}, 0, {mode})"), failed_events
        assert f"= -1 {label} " in failure and failure.endswith("(INJECTED)"), failed_events
        assert closed.startswith(f"close({descriptor})"), failed_events
        failed_response(result, failed_events, descriptor, f"(os error {code})".encode())

    reads = [line for line in events if line.startswith("read(")]
    ordinal = next(i for i, line in enumerate(reads, 1) if child in line)

    result, events = traced(f"read:error=EINTR:when={ordinal}")
    result.check_returncode()
    assert archive.read_bytes() == expected
    failed, retried, *_ = [line for line in events if line.startswith("read(") and child in line]
    assert "= -1 EINTR " in failed and failed.endswith("(INJECTED)"), events
    assert failed.split(",", 1)[0] == retried.split(",", 1)[0], events

    for injection, syscall_result, diagnostic in (
        ("error=EIO", "= -1 EIO ", f"(os error {errno.EIO})".encode()),
        ("retval=0", "= 0 ", b"input length differs from its contents"),
    ):
        result, events = traced(f"read:{injection}:when={ordinal}")
        failure, = [line for line in events if line.startswith("read(") and child in line]
        assert syscall_result in failure and failure.endswith("(INJECTED)"), events
        descriptor = failure.split(",", 1)[0].removeprefix("read(")
        failed_response(result, events, descriptor, diagnostic)


    # A longer child supplies bytes in both the stack probe and the backing
    # vector. Fault the second read after the first prefix has been consumed.
    (directory / "operation").write_bytes(b"crU\n" + b" " * 100)
    result, events = traced()
    result.check_returncode()
    assert archive.read_bytes() == expected
    read_counts(events)
    reads = [line for line in events if line.startswith("read(")]
    (probe_number, probe), (buffered_number, buffered), *_ = [
        (number, line) for number, line in enumerate(reads, 1) if child in line
    ]
    assert probe_number < buffered_number, events
    assert all(int(line.rsplit("=", 1)[1]) > 0 for line in (probe, buffered)), events

    result, events = traced(f"read:error=EINTR:when={buffered_number}")
    result.check_returncode()
    assert archive.read_bytes() == expected
    _, interrupted, retried, *_ = [line for line in events if line.startswith("read(") and child in line]
    assert "= -1 EINTR " in interrupted and interrupted.endswith("(INJECTED)"), events
    assert interrupted.split(",", 1)[0] == retried.split(",", 1)[0], events

    result, events = traced(f"read:error=EIO:when={buffered_number}")
    completed_probe, failure = [line for line in events if line.startswith("read(") and child in line]
    assert int(completed_probe.rsplit("=", 1)[1]) > 0, events
    assert "= -1 EIO " in failure and failure.endswith("(INJECTED)"), events
    descriptor = failure.split(",", 1)[0].removeprefix("read(")
    failed_response(result, events, descriptor, f"(os error {errno.EIO})".encode())


def check_expansion_bound(directory, ar):
    (directory / "empty").write_bytes(b"")
    (directory / "@").write_bytes(b"bare at sign")
    response = directory / "budget"
    archive = directory / "budget.a"
    trace = directory / "budget.trace"
    shim = directory / "ar"

    # 1 root and 1,998 empty reads exhaust all successful attempts. The
    # bare @ still denotes an ordinary word but consumes the next attempt.
    accepted = b"crU budget.a " + b"@empty " * 1998 + b'"member one"'
    for contents, status in ((accepted, 0), (accepted + b" @", 1)):
        for command in ([ar, "@budget"], [shim, "@budget"]):
            archive.unlink(missing_ok=True)
            response.write_bytes(contents)
            result = subprocess.run(
                ["strace", "-qq", "-e", "trace=execve", "-o", trace, *command],
                cwd=directory, env=dict(os.environ, LC_ALL="C"),
                capture_output=True, timeout=10,
            )
            assert result.returncode == status, result
            assert archive.exists() == (status == 0), result
            if status:
                assert b"too many @-files" in result.stderr, result
            if command[0] == shim:
                events = trace.read_text().splitlines()
                assert len(events) == 2, events
                root = traced_directory(events[0])
                assert events[-1].startswith(f'execve("{root}/.ar-wrapped",'), events
                assert "@/proc/self/fd/" in events[-1], events


with tempfile.TemporaryDirectory() as scratch:
    directory = Path(scratch)
    check(directory, *sys.argv[1:])
    check_expansion_bound(directory, sys.argv[2])
