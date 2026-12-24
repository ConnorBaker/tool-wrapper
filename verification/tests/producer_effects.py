"""Check the public output examples against the Linux effects of their actual editors."""

import errno
import os
from pathlib import Path
import re
import resource
import shutil
import signal
import struct
import subprocess
import sys
import tempfile


ARCHIVE = b"!<arch>\nmember/         123         12    12    100644  0         `\n"
FIELD = b"0           0     0     "
EDITED = ARCHIVE[:24] + FIELD + ARCHIVE[48:]


def close_for_open(trace, before, handle):
    opened = max(i for i, line in enumerate(trace[:before])
                 if line.startswith(("open(", "openat(", "openat2(")) and line.endswith(f" = {handle}"))
    fd = handle.split("<", 1)[0]
    reused = next((i for i, line in enumerate(trace) if i > opened
                   and line.startswith(("open(", "openat(", "openat2("))
                   and re.search(rf" = {fd}(?:<|$)", line)), len(trace))
    closed, = [i for i in range(opened + 1, reused) if re.match(rf"^close\({fd}(?=[<)])", trace[i])]
    return closed


def check_creation_refusal(root, shim):
    target = root / "output"
    target.write_bytes(b"previous")
    trace = root / "trace"
    result = subprocess.run(
        ["strace", "-f", "-qq", "-e", "trace=/^mkdir,execve", "-e", "inject=/^mkdir:error=ENOSPC",
         "-o", trace, shim, "input", "output"],
        cwd=root, capture_output=True, text=True, timeout=10,
    )
    events = trace.read_text().splitlines()
    assert result.returncode == 1 and not result.stdout, result
    assert "create staging directory" in result.stderr and f"os error {errno.ENOSPC}" in result.stderr, result
    attempt, = [event for event in events if re.search(r"\bmkdir(?:at)?\(", event)]
    assert "ENOSPC" in attempt and attempt.endswith("(INJECTED)"), events
    assert sum("execve(" in event for event in events) == 1, events
    assert target.read_bytes() == b"previous"
    assert not list(root.glob(".tool-wrapper-*"))


def check(root, shim, status=0, inject=None, error=errno.EIO, initial="existing", unlink_error=False,
          interrupt_syncs=False, interrupt_closes=(), retry_creation=None):
    destination = root / "output"
    if initial == "existing":
        destination.write_bytes(b"previous")
        original = destination.stat()
    else:
        destination.unlink(missing_ok=True)
        original = (root / "competitor").stat()
    collision = initial == "competing"
    publish = shim.name == "cp"
    args = ["input", "output"] if publish else ["crU", "output", "input"]
    observer = ["strace", "-qq", "-y", "-s", "4096", "-e",
                "trace=wait4,fcntl,pwrite64,fsync,fdatasync,/^mkdir,/^rename,/^open,/^unlink,/stat,close", "-o", root / "trace"]
    if inject:
        observer += ["-e", f"inject={inject}:error={errno.errorcode[error]}"]
    if unlink_error:
        observer += ["-e", "inject=/^unlink:error=EPERM"]
    if interrupt_syncs:
        observer += ["-e", "inject=fsync:error=EINTR:when=1+2"]
    if interrupt_closes:
        first, last = interrupt_closes[0], interrupt_closes[-1]
        when = str(first) if first == last else f"{first}..{last}+{last - first}"
        observer += ["-e", f"inject=close:error=EINTR:when={when}"]
    if retry_creation:
        observer += ["-e", f"inject=/^mkdir:error={errno.errorcode[retry_creation]}:when=1"]
    result = subprocess.run([*observer, shim, *args], cwd=root, capture_output=True, text=True,
                            env={**os.environ, "PRODUCER_EXIT": str(status),
                                 "CREATE_COMPETITOR": str(int(collision))}, timeout=10)
    assert result.returncode == (1 if inject or collision else status), result
    if collision:
        assert "destination already exists" in result.stderr, result.stderr
    if inject:
        assert f"(os error {error})" in result.stderr, result.stderr
    name, dev, ino, child = result.stdout.strip().rsplit(" ", 3)
    produced = Path(name)
    if publish:
        assert produced.parent.parent == root and produced.name == destination.name, produced
        assert not produced.parent.exists()
    else:
        assert produced == destination, produced

    trace = (root / "trace").read_text().splitlines()
    if publish:
        attempts = [line for line in trace if line.startswith(("mkdir(", "mkdirat("))]
        assert len(attempts) == (2 if retry_creation else 1), attempts
        for line in attempts:
            candidate, = re.findall(r'"([^"]+)"', line)
            assert Path(candidate).parent == root, line
            assert re.fullmatch(r"\.tool-wrapper-[A-Za-z0-9]{6}", Path(candidate).name), line
            assert ", 0700)" in line, line
        assert f'"{produced.parent}"' in attempts[-1] and attempts[-1].endswith(" = 0"), attempts
        if retry_creation:
            assert f" = -1 {errno.errorcode[retry_creation]} " in attempts[0], attempts
    reap, = [i for i, line in enumerate(trace)
             if line.startswith(f"wait4({child}, ") and line.endswith(f" = {child}")]
    effects = [(i, line) for i, line in enumerate(trace)
               if line.startswith(("pwrite64(", "fsync(", "fdatasync(", "rename"))]
    if interrupt_syncs:
        interrupts = [i for i, (_, call) in enumerate(effects)
                      if call.startswith("fsync(") and " = -1 EINTR " in call]
        assert len(interrupts) == 2, effects
        for i in interrupts:
            request = effects[i][1].split(" = ", 1)[0]
            assert effects[i + 1][1] == f"{request} = 0", effects
        effects = [call for i, call in enumerate(effects) if i not in interrupts]
    inspect_error = inject and inject.startswith("fstat:")
    prep_error = inject and (inspect_error or inject.startswith("fcntl:"))
    edit_called = not (status or prep_error)
    write_error = inject == "pwrite64"
    close_error = inject and inject.startswith("close:")
    directory_error = inject == "fsync:when=2"
    retirement = ()
    if interrupt_closes:
        assert f"(os error {errno.EINTR})" not in result.stderr, result.stderr
    if publish and (inject or collision):
        if directory_error:
            diagnostic = "output published, durability unknown"
        elif inject and inject.startswith("rename"):
            diagnostic = "output publication unknown"
        elif prep_error:
            diagnostic = "output not published: prepare staged artifact"
        elif write_error:
            diagnostic = "output not published: edit staged artifact"
        elif inject == "fsync":
            diagnostic = "output not published: sync staged file"
        else:
            diagnostic = "output not published"
        assert diagnostic in result.stderr, result.stderr
    expected = ["pwrite64"] if edit_called else []
    if publish and edit_called and not write_error:
        expected += ["fsync"] if inject == "fsync" or collision else ["fsync", "rename"]
        if not (inject or collision) or directory_error:
            expected.append("fsync")
    assert ["rename" if s.startswith("rename") else s.split("(", 1)[0] for _, s in effects] == expected, effects
    if inspect_error:
        inspected, = [i for i, line in enumerate(trace)
                      if line.startswith("fstat(") and f"<{produced}>, " in line and "(INJECTED)" in line]
        fd = trace[inspected].split("(", 1)[1].split("<", 1)[0]
        opened, = [i for i, line in enumerate(trace[:inspected])
                   if i > reap and line.startswith(("open(", "openat("))
                   and line.endswith(f" = {fd}<{produced}>")]
        closed, = [i for i, line in enumerate(trace[inspected + 1:], inspected + 1)
                   if line.startswith(f"close({fd}<{produced}>)")]
        assert reap < opened < inspected < closed, trace
        assert all(flag in trace[opened] for flag in
                   ("O_RDWR", "O_NONBLOCK", "O_NOFOLLOW", "O_NOCTTY", "O_CLOEXEC")), trace[opened]
        assert f" = -1 {errno.errorcode[error]} " in trace[inspected], trace[inspected]
        assert "cannot prepare direct output" in result.stderr, result.stderr
        assert not any(line.startswith("unlink") for line in trace), trace
    elif prep_error:
        query, = [line for line in trace if f"<{produced}>, F_GETFL)" in line]
        assert " = -1 EIO " in query, query
    if status:
        assert not any(f"<{produced}>, F_GETFL)" in line for line in trace), trace
    if edit_called:
        i, write = effects[0]
        assert i > reap and f'<{produced}>, "{FIELD.decode()}", 24, 24)' in write, write
        if not publish:
            fd = write.split("(", 1)[1].split("<", 1)[0]
            closed, = [j for j, line in enumerate(trace) if j > i and
                       re.match(rf"^close\({fd}(?=[<)])", line)]
        if write_error:
            assert " = -1 EIO " in write, write
            if not publish:
                lookup, = [j for j, line in enumerate(trace) if j > i and "AT_SYMLINK_NOFOLLOW" in line
                           and "stat" in line and ('"output"' in line or f'"{produced}"' in line)]
                unlink, = [j for j, line in enumerate(trace) if line.startswith("unlink")]
                assert i < lookup < unlink < closed, trace
        else:
            assert write.endswith(" = 24"), write
        if close_error:
            assert " = -1 EIO " in trace[closed], trace[closed]
            assert "output close failed" in result.stderr, result.stderr
            assert not any(line.startswith("unlink") or 'AT_SYMLINK_NOFOLLOW' in line
                           for line in trace[closed+1:]), trace
        if publish and not write_error:
            fd = write.split("(", 1)[1].split(",", 1)[0]
            assert effects[1][1].startswith(f"fsync({fd})"), effects
            staged_closed = close_for_open(trace, i, fd)
            closes = (staged_closed,)
            if len(effects) >= 3:
                assert effects[1][1].endswith(" = 0"), effects
                rename = effects[2][1]
                assert re.findall(r'"([^"]*)"', rename) == [name, destination.name], effects
                parent = re.search(r', (\d+<[^>]+>), "output"', rename)[1]
                assert parent.endswith(f"<{root}>"), rename
                opens = [line for line in trace[effects[1][0]+1:effects[2][0]]
                         if line.startswith(("open(", "openat(", "openat2(")) and line.endswith(f" = {parent}")]
                assert len(opens) == 1 and "O_DIRECTORY" in opens[0], opens
                lookup, = [line for line in trace[trace.index(opens[0])+1:effects[2][0]]
                           if f'({parent}, "{destination.name}",' in line]
                assert "stat" in lookup and "AT_SYMLINK_NOFOLLOW" in lookup, lookup
                if initial != "existing":
                    assert rename.startswith("renameat2(") and ", RENAME_NOREPLACE)" in rename, effects
                if len(effects) == 4:
                    assert rename.endswith(" = 0") and effects[3][1].startswith(f"fsync({parent})"), effects
                parent_closed = close_for_open(trace, effects[2][0], parent)
                assert parent_closed < staged_closed, trace
                closes = (parent_closed, staged_closed)
            assert effects[-1][0] < closes[0], trace
            cleanup, = [j for j, line in enumerate(trace)
                        if line.startswith("unlinkat(") and "AT_REMOVEDIR" in line
                        and any(Path(path).name == produced.parent.name for path in re.findall(r'"([^"]*)"', line))]
            assert closes[-1] < cleanup, trace
            retirement = tuple(sum(line.startswith("close(") for line in trace[:closed + 1])
                               for closed in closes)
            reply = " = -1 EINTR " if interrupt_closes else " = 0"
            assert all(reply in trace[closed] for closed in closes), trace
            if interrupt_closes:
                assert retirement == interrupt_closes, trace
            if inject:
                assert f" = -1 {errno.errorcode[error]} " in effects[-1][1], effects

    if initial == "absent" and inject:
        assert not destination.exists()
    elif publish and (inject or status or collision) and not directory_error:
        assert os.path.samestat(original, destination.stat()) and destination.read_bytes() == b"previous"
    elif unlink_error:
        assert "cleanup unlink failed" in result.stderr and f"(os error {errno.EPERM})" in result.stderr, result.stderr
        attempt, = [line for line in trace if line.startswith("unlink")]
        assert " = -1 EPERM " in attempt and '"output"' in attempt, attempt
        assert destination.read_bytes() == ARCHIVE
    elif write_error:
        assert "output path was unlinked" in result.stderr, result.stderr
        assert not destination.exists()
    else:
        info = destination.stat()
        assert (info.st_dev, info.st_ino) == (int(dev), int(ino))
        assert destination.read_bytes() == (EDITED if edit_called else ARCHIVE)
    # strace fault ordinals include the startup F_GETFD calls on standard streams.
    if not (inject or status or collision):
        target = next(i for i, line in enumerate(trace) if f"<{produced}>, F_GETFL)" in line)
        ordinal = sum(line.startswith("fcntl(") for line in trace[:target + 1])
        terminal = effects[2][1].split("(", 1)[0] if publish else (
            f"close:when={sum(line.startswith('close(') for line in trace[:closed+1])}"
        )
        inspect = None
        if not publish:
            inspected = next(i for i, line in enumerate(trace[:target])
                             if i > reap and line.startswith(f"fstat({fd}<{produced}>, "))
            inspect = sum(line.startswith("fstat(") for line in trace[:inspected + 1])
        return ordinal, terminal, inspect, retirement
    return retirement


def trace_edit(artifact, editor, mode, ordinal=None, error=None, allocation=None, setup=None, syscall="pread64"):
    path = re.escape(str(artifact))
    operation = re.compile(rf"p(read|write)64\((\d+)<{path}>, .*, (\d+), (\d+)\)")
    opened = re.compile(rf"open(?:at2?)?\(.* = (\d+)<{path}>$")
    trace = artifact.parent / "trace"
    command = ["strace", "-qq", "-y", "-e", "trace=pread64,pwrite64,/^open,close", "-o", trace]
    if ordinal is not None:
        command += ["-e", f"inject={syscall}:error={errno.errorcode[error]}:when={ordinal}"]
    allocation_arg = [] if allocation is None else [str(allocation)]
    result = subprocess.run([*command, editor, mode, artifact, *allocation_arg], capture_output=True,
                            text=True, timeout=10,
                            preexec_fn=setup)
    events = trace.read_text().splitlines()
    (opened_at, owner), = [(i, m[1]) for i, event in enumerate(events) if (m := opened.match(event))]
    closed_at, = [i for i, event in enumerate(events) if event.startswith(f"close({owner}<{artifact}>)")]
    ordinals, effects = [], []
    reads = 0
    for i, line in enumerate(events):
        reads += line.startswith("pread64(")
        if (match := operation.match(line)) is not None:
            kind, fd, count, offset = match.groups()
            assert fd == owner and opened_at < i < closed_at, events
            effects.append((kind, int(offset), int(count)))
            if kind == "read":
                ordinals.append(reads)
    return result, ordinals, effects


def check_archive(root, editor):
    artifact = root / "members.a"
    image = ARCHIVE + ARCHIVE[8:] * 2
    reads = [("read", 0, 8)] + [("read", at, 60) for at in (8, 68, 128)]
    writes = [("write", at, 24) for at in (24, 84, 144)]

    def run(data, **fault):
        artifact.write_bytes(data)
        return trace_edit(artifact, editor, "archive-edit", **fault)

    result, ordinals, effects = run(image)
    assert result.returncode == 0 and effects == reads + writes, (result, effects)
    expected = EDITED + EDITED[8:] * 2
    assert artifact.read_bytes() == expected
    result, _, effects = run(expected)
    assert result.returncode == 0 and effects == reads, (result, effects)

    # A failed reservation at the first changed field preempts a later read error.
    error = dict(ordinal=ordinals[-1], error=errno.EIO)
    data = EDITED + image[68:]
    result, _, effects = run(data, allocation=1, **error)
    assert result.returncode == 0 and result.stdout == "allocation failed\n", result
    assert effects == reads[:-1] and artifact.read_bytes() == data, effects
    result, _, effects = run(image, **error)
    assert result.returncode == 1 and f"os error {errno.EIO}" in result.stderr, result
    assert effects == reads and artifact.read_bytes() == image, effects
    result, _, effects = run(image[:-1])
    assert result.returncode == 1 and "malformed ar archive" in result.stderr, result
    assert effects == reads[:-1] and artifact.read_bytes() == image[:-1], effects

    result, _, effects = run(image, syscall="pwrite64", ordinal=2, error=errno.ENOSPC)
    assert result.returncode == 1 and f"os error {errno.ENOSPC}" in result.stderr, result
    assert effects == reads + writes[:2] and artifact.read_bytes() == EDITED + image[68:], effects

    artifact.write_bytes(image)
    limited_edit([editor, "archive-edit", artifact], 85)
    assert artifact.read_bytes() == expected[:85] + image[85:]


def limited_edit(command, limit):
    def stop_at_limit():
        signal.signal(signal.SIGXFSZ, signal.SIG_IGN)
        resource.setrlimit(resource.RLIMIT_FSIZE, (limit, limit))

    result = subprocess.run(command, capture_output=True, text=True, timeout=10, preexec_fn=stop_at_limit)
    assert result.returncode == 1 and f"os error {errno.EFBIG}" in result.stderr, result
    return result


def check_elf_write_prefix(root, editor):
    """The first match ends above the file limit. The second lies entirely below it."""
    artifact = root / "reversed.elf"
    high, low = 480, 400
    image = bytearray(512)
    struct.pack_into("<16sHHIQQQIHHHHHH", image, 0, b"\x7fELF\x02\x01\x01",
                     1, 62, 1, 0, 0, 64, 0, 64, 0, 0, 64, 4, 1)
    section = struct.Struct("<IIQQQQIIQQ")
    section.pack_into(image, 128, 0, 3, 0, 0, 320, 7, 0, 0, 1, 0)
    image[320:327] = b"\0.edit\0"
    for row, offset in [(192, high), (256, low)]:
        section.pack_into(image, row, 1, 1, 0, 0, offset, 3, 0, 0, 1, 0)
        image[offset:offset + 3] = b"old"

    command = [editor, "elf-edit", artifact]
    artifact.write_bytes(image)
    result = limited_edit(command, high + 1)
    assert result.stdout == "edit\n", result
    assert artifact.read_bytes() == image[:high] + b"n" + image[high + 1:]

    # Establish that both sections really are matches in this image.
    artifact.write_bytes(image)
    result = subprocess.run(command, capture_output=True, text=True, timeout=10, check=True)
    assert result.stdout == "edit\nedit\n", result
    assert artifact.read_bytes() == image[:low] + b"new" + image[low + 3:high] + b"new" + image[high + 3:]


def check_elf(root, editor, extended_count, extended_names, program_count, *, aliases=False,
              base=0, program_rows=1):
    artifact = root / "module.elf"
    section_table, payload = 128, 420
    names = 312 if aliases else 384
    programs = (160 if aliases else 448) if program_count else 0
    image = bytearray(512)
    header = struct.Struct("<16sHHIQQQIHHHHHH")
    section = struct.Struct("<IIQQQQIIQQ")
    header.pack_into(image, 0, b"\x7fELF\x02\x01\x01", 1, 62, 1, 0,
                     base + programs if programs else 0, base + section_table, 0, 64, 56, program_count,
                     64, 0 if extended_count else 3, 0xffff if extended_names else 1)
    section.pack_into(image, section_table, 0, 0, 0, 0, 0, 3, 1, program_rows, 0, 0)
    section.pack_into(image, section_table + 64, 0, 3, 0, 0, base + names, 7, 0, 0, 1, 0)
    section.pack_into(image, section_table + 128, 1, 1, 0, 0, base + payload, 3, 0, 0, 1, 0)
    image[names:names + 7] = b"\0.edit\0"
    image[payload:payload + 3] = b"old"
    updated = image[:payload] + b"new" + image[payload + 3:]
    size = base + max(len(image), programs + 56 * program_rows if programs else 0)

    def limit_address_space():
        limit = 128 * 1024 * 1024
        resource.setrlimit(resource.RLIMIT_AS, (limit, limit))

    def bytes_after_edit():
        assert artifact.stat().st_size == size
        with artifact.open("rb") as file:
            header_bytes = file.read(64)
            file.seek(base + 64)
            return header_bytes + file.read(len(image) - 64)

    def run(ordinal=None, error=None, allocation=None, *, mode="elf-edit"):
        with artifact.open("wb") as file:
            file.write(image[:64])
            file.seek(base + 64)
            file.write(image[64:])
            file.truncate(size)
        result, ordinals, effects = trace_edit(artifact, editor, mode, ordinal, error, allocation,
                                               limit_address_space if program_rows > 1 else None)
        if allocation is not None or mode == "retire-policy":
            assert result.returncode == 0 and result.stdout == "allocation failed\n", result
            assert bytes_after_edit() == image
        elif error in (None, errno.EINTR):
            assert result.returncode == 0 and result.stdout == "edit\n", result
            assert bytes_after_edit() == updated
        else:
            assert result.returncode == 1 and not result.stdout, result
            assert f"(os error {error})" in result.stderr, result
            assert bytes_after_edit() == image
        return ordinals, effects

    # An extended count needs row zero first. The complete table and its
    # strings are independently requested, even for overlapping ranges.
    reads = [("read", 0, 64)]
    if extended_count:
        reads.append(("read", base + section_table, 64))
    reads.append(("read", base + section_table, 192))
    reads.append(("read", base + names, 7))
    reads.append(("read", base + payload, 3))
    write = ("write", base + payload, 3)
    ordinals, observed = run()
    assert observed == [*reads, write], observed
    if program_rows > 1:
        return
    for count, ordinal in enumerate(ordinals, 1):
        for error in (errno.EIO, errno.ENOSPC):
            _, observed = run(ordinal, error)
            assert observed == reads[:count], observed
        _, observed = run(ordinal, errno.EINTR)
        assert observed == [*reads[:count], *reads[count - 1:], write], observed
    if extended_count and extended_names and program_count == 0xffff:
        # The unused version policy must retire after all metadata reads,
        # but before planning can allocate even the first protected region.
        _, observed = run(mode="retire-policy")
        assert observed == reads[:-1], observed
        for count in range(len(reads)):
            _, observed = run(allocation=count + 1)
            assert observed == reads[:count], observed


with tempfile.TemporaryDirectory() as scratch:
    root = Path(scratch).resolve()
    check_archive(root, sys.argv[3])
    check_elf_write_prefix(root, sys.argv[3])
    for extended_count in (False, True):
        for extended_names in (False, True):
            for program_count in (0, 1, 0xffff):
                check_elf(root, sys.argv[3], extended_count, extended_names, program_count)
    check_elf(root, sys.argv[3], True, True, 0xffff, aliases=True)
    check_elf(root, sys.argv[3], True, True, 0xffff, base=1 << 32)
    check_elf(root, sys.argv[3], True, True, 0xffff, program_rows=4_000_000)
    (root / "input").write_bytes(ARCHIVE)
    (root / "competitor").write_bytes(b"previous")
    for wrapper, binary in zip(["ar", "cp"], sys.argv[1:3], strict=True):
        shim = root / wrapper
        shutil.copy(binary, shim)
        # Both example command forms pass the output at argv[2]. Report the
        # inode actually written before the supervisor has a chance to edit it.
        vendor = root / f".{wrapper}-wrapped"
        vendor.write_text(f"#!{sys.executable}\n" + """
import os, sys
from pathlib import Path
output = Path(sys.argv[2]).resolve()
with output.open("wb") as file:
    file.write(Path("input").read_bytes())
    info = os.fstat(file.fileno())
if os.environ["CREATE_COMPETITOR"] == "1":
    os.link("competitor", "output")
print(output, info.st_dev, info.st_ino, os.getpid())
sys.exit(int(os.environ["PRODUCER_EXIT"]))
""")
        vendor.chmod(0o755)
        ordinal, commit_call, inspect, retirement = check(root, shim)
        check(root, shim, status=23)
        check(root, shim, inject=f"fcntl:when={ordinal}")
        check(root, shim, inject="pwrite64")
        if wrapper == "ar":
            check(root, shim, inject=f"fstat:when={inspect}", error=errno.EINTR)
            check(root, shim, inject="pwrite64", unlink_error=True)
            check(root, shim, inject=commit_call)
        if wrapper == "cp":
            check_creation_refusal(root, shim)
            check(root, shim, retry_creation=errno.EEXIST)
            check(root, shim, retry_creation=errno.EADDRINUSE)
            staged_only = check(root, shim, inject="fsync")
            check(root, shim, inject="fsync", interrupt_closes=staged_only)
            check(root, shim, interrupt_syncs=True)
            check(root, shim, inject=commit_call, interrupt_closes=retirement)
            check(root, shim, interrupt_closes=retirement)
            check(root, shim, inject="fsync:when=2", interrupt_closes=retirement)
            check(root, shim, initial="absent")
            check(root, shim, initial="competing")
            check(root, shim, initial="absent", inject="renameat2", error=errno.EEXIST)
            check(root, shim, initial="absent", inject="renameat2", error=errno.ENOSYS)
