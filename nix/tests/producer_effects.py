"""Check the public output examples against the Linux effects of their actual editors."""

import errno
import os
from pathlib import Path
import re
import shutil
import struct
import subprocess
import sys
import tempfile


ARCHIVE = b"!<arch>\nmember/         123         12    12    100644  0         `\n"
FIELD = b"0           0     0     "
EDITED = ARCHIVE[:24] + FIELD + ARCHIVE[48:]


def check(root, shim, status=0, inject=None, error=errno.EIO, initial="existing", unlink_error=False):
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
                "trace=wait4,fcntl,pwrite64,fsync,fdatasync,/^rename,/^open,/^unlink,/stat,close", "-o", root / "trace"]
    if inject:
        observer += ["-e", f"inject={inject}:error={errno.errorcode[error]}"]
    if unlink_error:
        observer += ["-e", "inject=/^unlink:error=EPERM"]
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
    reap, = [i for i, line in enumerate(trace)
             if line.startswith(f"wait4({child}, ") and line.endswith(f" = {child}")]
    effects = [(i, line) for i, line in enumerate(trace)
               if line.startswith(("pwrite64(", "fsync(", "fdatasync(", "rename"))]
    prep_error = inject and inject.startswith("fcntl:")
    edit_called = not (status or prep_error)
    write_error = inject == "pwrite64"
    close_error = inject and inject.startswith("close:")
    directory_error = inject == "fsync:when=2"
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
    if prep_error:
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
                    assert not any(line.startswith(f"close({parent})") for line in trace[effects[2][0]:effects[3][0]])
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
        return ordinal, terminal


def check_elf(root, editor, extended_count, extended_names, program_count, *, aliases=False):
    artifact = root / "module.elf"
    section_table, payload = 128, 420
    names = 312 if aliases else 384
    programs = (160 if aliases else 448) if program_count else 0
    image = bytearray(512)
    header = struct.Struct("<16sHHIQQQIHHHHHH")
    section = struct.Struct("<IIQQQQIIQQ")
    header.pack_into(image, 0, b"\x7fELF\x02\x01\x01", 1, 62, 1, 0,
                     programs, section_table, 0, 64, 56, program_count,
                     64, 0 if extended_count else 3, 0xffff if extended_names else 1)
    section.pack_into(image, section_table, 0, 0, 0, 0, 0, 3, 1, 1, 0, 0)
    section.pack_into(image, section_table + 64, 0, 3, 0, 0, names, 7, 0, 0, 1, 0)
    section.pack_into(image, section_table + 128, 1, 1, 0, 0, payload, 3, 0, 0, 1, 0)
    image[names:names + 7] = b"\0.edit\0"
    image[payload:payload + 3] = b"old"
    updated = image[:payload] + b"new" + image[payload + 3:]
    path = re.escape(str(artifact))
    operation = re.compile(rf"p(read|write)64\((\d+)<{path}>, .*, (\d+), (\d+)\)")
    opened = re.compile(rf"open(?:at2?)?\(.* = (\d+)<{path}>$")

    def run(ordinal=None, error=None):
        artifact.write_bytes(image)
        trace = root / "trace"
        command = ["strace", "-qq", "-y", "-e", "trace=pread64,pwrite64,/^open,close", "-o", trace]
        if ordinal is not None:
            command += ["-e", f"inject=pread64:error={errno.errorcode[error]}:when={ordinal}"]
        result = subprocess.run([*command, editor, "elf-edit", artifact], capture_output=True,
                                text=True, timeout=10)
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
        if error in (None, errno.EINTR):
            assert result.returncode == 0 and result.stdout == "edit\n", result
            assert artifact.read_bytes() == updated
        else:
            assert result.returncode == 1 and not result.stdout, result
            assert f"(os error {error})" in result.stderr, result
            assert artifact.read_bytes() == image
        return ordinals, effects

    # The section table subsumes any later section-zero request. In the alias
    # layout it also contains the names and program headers. An extended section
    # count is the only request for section zero before the full table.
    reads = [("read", 0, 64)]
    if extended_count:
        reads.append(("read", section_table, 64))
    reads.append(("read", section_table, 192))
    if not aliases:
        reads.append(("read", names, 7))
        if program_count:
            reads.append(("read", programs, 56))
    reads.append(("read", payload, 3))
    write = ("write", payload, 3)
    ordinals, observed = run()
    assert observed == [*reads, write], observed
    for count, ordinal in enumerate(ordinals, 1):
        for error in (errno.EIO, errno.ENOSPC):
            _, observed = run(ordinal, error)
            assert observed == reads[:count], observed
        _, observed = run(ordinal, errno.EINTR)
        assert observed == [*reads[:count], *reads[count - 1:], write], observed


with tempfile.TemporaryDirectory() as scratch:
    root = Path(scratch).resolve()
    for extended_count in (False, True):
        for extended_names in (False, True):
            for program_count in (0, 1, 0xffff):
                check_elf(root, sys.argv[3], extended_count, extended_names, program_count)
    check_elf(root, sys.argv[3], True, True, 0xffff, aliases=True)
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
        ordinal, commit_call = check(root, shim)
        check(root, shim, status=23)
        check(root, shim, inject=f"fcntl:when={ordinal}")
        check(root, shim, inject="pwrite64")
        if wrapper == "ar":
            check(root, shim, inject="pwrite64", unlink_error=True)
            check(root, shim, inject=commit_call)
        if wrapper == "cp":
            check(root, shim, inject="fsync")
            check(root, shim, inject=commit_call)
            check(root, shim, inject="fsync:when=2")
            check(root, shim, initial="absent")
            check(root, shim, initial="competing")
            check(root, shim, initial="absent", inject="renameat2", error=errno.EEXIST)
            check(root, shim, initial="absent", inject="renameat2", error=errno.ENOSYS)
