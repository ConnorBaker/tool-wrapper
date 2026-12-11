"""Trace the stable credential prefix and its first returning launch error."""

import errno
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory


def check(probe, directory, choices, injected, expected, failure=None):
    trace = directory / "trace"
    fault = ["-e", f"inject={injected}:when=1"] if injected else []
    result = subprocess.run(
        ["strace", "--kill-on-exit", "-ff", "-qq", "-o", trace,
         "-e", "trace=clone,clone3,fork,vfork,prctl,setgid,setgroups,setuid", *fault,
         probe, "credential-setup", sys.executable, choices],
        check=True, capture_output=True, text=True, timeout=8,
    )
    traces = [path.read_text() for path in directory.glob("trace.*")]
    parent, = (log for log in traces if re.search(r"^(clone3?|fork)\(", log, re.M))
    child, = (log for log in traces if log != parent)
    calls = [line.split(")", 1)[0] + ")" for line in child.splitlines()
             if line.startswith(("setgid(", "setgroups(", "setuid("))]
    assert calls == expected, (calls, expected, child)
    assert ("prctl(PR_SET_PDEATHSIG, SIGKILL)" in child) == (failure is None), child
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
