"""Trace the stable credential prefix and its first returning launch error."""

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
    result = subprocess.run(
        ["strace", "--kill-on-exit", "-ff", "-qq", "-xx", "-o", trace,
         "-e", "trace=clone,clone3,fork,vfork,prctl,setgid,setgroups,setuid,"
         "socketpair,close,write,recvfrom,exit,exit_group,wait4", *fault,
         probe, "credential-setup", sys.executable, choices],
        check=True, capture_output=True, text=True, timeout=8,
    )
    _, pid, before, after, child = single_fork(directory)
    calls = [line.split(")", 1)[0] + ")" for line in child.splitlines()
             if line.startswith(("setgid(", "setgroups(", "setuid("))]
    assert calls == expected, (calls, expected, child)
    assert ("prctl(PR_SET_PDEATHSIG, SIGKILL)" in child) == (failure is None), child
    if failure is not None:
        # Follow the failed call on this child to the packet the parent
        # actually receives, before it waits for that PID.
        _, reader, writer = channel_endpoints(before)
        packet = re.escape(failure_packet(failure))
        close, *steps, write, stop = child.splitlines()
        assert re.fullmatch(rf"close\({reader}\)\s+= 0", close), child
        assert re.match(rf"{re.escape(expected[-1])}\s+= -1 {errno.errorcode[failure]} ", steps[-1]), child
        assert re.fullmatch(rf'write\({writer}, "{packet}", 8\)\s+= 8', write), child
        assert stop.startswith(("exit(1)", "exit_group(1)")), child
        read, wait = [line for line in after if line.startswith(("recvfrom(", "wait4("))]
        assert re.fullmatch(rf'recvfrom\({reader}, "{packet}", 8, 0, NULL, NULL\)\s+= 8', read), after
        assert re.fullmatch(rf"wait4\({pid}, .*WEXITSTATUS\(s\) == 1.*\)\s+= {pid}", wait), after
    output = "vendor reached\n" if failure is None else f"launch {failure}\n"
    assert result.stdout == output, (result.stdout, output, child)
    for path in directory.glob("trace.*"):
        path.unlink()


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
