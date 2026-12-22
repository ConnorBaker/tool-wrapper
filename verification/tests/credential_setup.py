"""Follow the first child preparation failure through the private channel."""

import errno
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

from process_lifecycle import channel_endpoints, failure_packet, single_fork


def check(probe, directory, choices, injected, expected, failure=None):
    trace = directory / "trace"
    fault = ["-e", f"inject={injected}:when=1"] if injected else []
    if choices == "lost":
        fault.extend(["-e", "inject=write:error=EIO:when=1"])
    result = subprocess.run(
        ["strace", "--kill-on-exit", "-ff", "-qq", "-xx", "-o", trace,
         "-e", "trace=clone,clone3,fork,vfork,prctl,setgid,setgroups,setuid,"
         "pipe2,dup2,dup3,chdir,setpgid,socketpair,close,write,recvfrom,exit,exit_group,wait4", *fault,
         probe, "credential-setup", sys.executable, choices],
        check=True, capture_output=True, text=True, timeout=8, start_new_session=True,
    )
    _, pid, before, after, child = single_fork(directory)
    for path in directory.glob("trace.*"):
        path.unlink()
    prefix = child.partition("prctl(PR_SET_PDEATHSIG, SIGKILL)")[0]
    calls = [line.split(")", 1)[0] + ")" for line in prefix.splitlines()
             if line.startswith(("dup2(", "dup3(", "setgid(", "setgroups(", "setuid(", "chdir(", "setpgid("))]
    if choices == "streams":
        # The ABI can implement dup2 through dup3. Discover it on the
        # unmodified run and match the exact pipe end in every trial.
        source, = re.findall(r"^pipe2\(\[(\d+), \d+\], O_CLOEXEC\)\s+= 0$", "\n".join(before), re.M)
        move = calls[0].partition("(")[0]
        assert move in ("dup2", "dup3")
        expected = [f"dup2({source}, 0)" if move == "dup2" else f"dup3({source}, 0, 0)", *expected]
    if failure is None:
        expected = [*expected, "setpgid(0, 0)"]
    assert calls == expected, (calls, expected, child)
    assert ("prctl(PR_SET_PDEATHSIG, SIGKILL)" in child) == (failure is None), child
    if failure is not None:
        # Follow the failed call on this child to the packet the parent
        # actually receives, before it waits for that PID.
        _, reader, writer = channel_endpoints(before)
        packet = re.escape(failure_packet(failure))
        close, *steps = child.splitlines()
        assert re.fullmatch(rf"close\({reader}\)\s+= 0", close), child
        if choices == "lost":
            # A failed send leaves EOF. The parent closes its reader
            # before supervising the child that aborted in std.
            assert re.match(r"setpgid\(0, 0\)\s+= -1 EPERM ", steps[0]), child
            assert re.match(rf'write\({writer}, "{packet}", 8\)\s+= -1 EIO ', steps[1]), child
            eof, = [i for i, line in enumerate(after) if re.fullmatch(
                rf'recvfrom\({reader}, "", 8, 0, NULL, NULL\)\s+= 0', line)]
            retired = next(i for i, line in enumerate(after) if line.startswith(f"close({reader})"))
            waited, = [i for i, line in enumerate(after) if re.fullmatch(
                rf"wait4\({pid}, .*WTERMSIG\(s\) == SIGABRT.*\)\s+= {pid}", line)]
            assert eof < retired < waited and not result.stdout, after
            return
        *steps, write, stop = steps
        if choices == "streams":
            assert source not in (reader, writer) and int(source) >= 3
            assert re.fullmatch(rf"close\({source}\)\s+= 0", steps.pop()), child
        assert len(steps) == len(expected), steps
        assert re.match(rf"{re.escape(expected[-1])}\s+= -1 {errno.errorcode[failure]} ", steps[-1]), child
        assert re.fullmatch(rf'write\({writer}, "{packet}", 8\)\s+= 8', write), child
        assert stop.startswith(("exit(1)", "exit_group(1)")), child
        read, wait = [line for line in after if line.startswith(("recvfrom(", "wait4("))]
        assert re.fullmatch(rf'recvfrom\({reader}, "{packet}", 8, 0, NULL, NULL\)\s+= 8', read), after
        assert re.fullmatch(rf"wait4\({pid}, .*WEXITSTATUS\(s\) == 1.*\)\s+= {pid}", wait), after
        assert after.index(wait) < next(i for i, call in enumerate(after) if call.startswith(f"close({reader})")), after
    output = "vendor reached\n" if failure is None else f"launch {failure}\n"
    assert result.stdout == output, (result.stdout, output, child)
    if choices == "streams":
        return move


with TemporaryDirectory() as temporary:
    directory = Path(temporary)
    probe = sys.argv[1]
    gid, uid = f"setgid({os.getegid()})", f"setuid({os.geteuid()})"
    groups = "setgroups(0, NULL)"
    check(probe, directory, "none", None, [])
    check(probe, directory, "gid", None, [gid])
    check(probe, directory, "uid", "setgroups:error=EPERM", [groups, uid])
    check(probe, directory, "both", "setgid:error=EACCES", [gid], errno.EACCES)
    check(probe, directory, "both", "setgroups:error=EIO", [gid, groups], errno.EIO)
    check(probe, directory, "both", "setuid:error=EAGAIN", [gid, groups, uid], errno.EAGAIN)
    cwd = r'chdir("\x2e")'
    move = check(probe, directory, "streams", None, [cwd])
    check(probe, directory, "streams", f"{move}:error=EIO", [], errno.EIO)
    check(probe, directory, "streams", "chdir:error=EACCES", [cwd], errno.EACCES)
    check(probe, directory, "streams", "setpgid:error=EPERM", [cwd, "setpgid(0, 0)"], errno.EPERM)
    check(probe, directory, "lost", "setpgid:error=EPERM", ["setpgid(0, 0)"], errno.EPERM)
