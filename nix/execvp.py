"""Lower pinned C blocks, replacing native pointers by byte offsets."""
from hashlib import sha256
from pathlib import Path
import sys


def checked(root, file, digest):
    data = (root / file).read_bytes()
    assert sha256(data).hexdigest() == digest, file
    return data.decode().splitlines()


gnu, musl, out = map(Path, sys.argv[1:])
g = checked(gnu, "posix/execvpe.c",
            "f997156fa11093ef698e4e981767b72b71731a6f4ea91c20a80e6edd0ed3d4c7")
m = checked(musl, "src/process/execvp.c",
            "7598e894f65360b1a01e00c12d630e2b6c85147f923027fc032ab55cb9c34d78")
wrapper = checked(gnu, "posix/execvp.c",
                  "3557b52c5dbd581f18c23e8185b54a7de8c15763b17f47e4a09b7831add27117")
assert wrapper[25].strip() == "return __execvpe (file, argv, __environ);"
assert g[194].strip() == "return __execvpe_common (file, argv, envp, true);"
assert m[56].strip() == "return __execvpe(file, argv, __environ);"
assert '#define\t_PATH_BSHELL\t"/bin/sh"' in (gnu / "sysdeps/unix/sysv/linux/paths.h").read_text().splitlines()
assert '#define\tCS_PATH\t"/run/current-system/sw/bin:/bin:/usr/bin:/nix/var/nix/profiles/default/bin"' in (gnu / "sysdeps/unix/confstr.h").read_text().splitlines()
assert 'execve\t\t-\texecve\t\ti:spp\t__execve\texecve' in (
    gnu / "sysdeps/unix/sysv/linux/syscalls.list").read_text().splitlines()
assert '\treturn syscall(SYS_execve, path, argv, envp);' in (
    musl / "src/process/execve.c").read_text().splitlines()
limits = (musl / "include/limits.h").read_text().splitlines()
assert '#define NAME_MAX 255' in limits and '#define PATH_MAX 4096' in limits
for target, number in (("aarch64", "221"), ("x86_64", "59")):
    table = (musl / f"arch/{target}/bits/syscall.h.in").read_text().splitlines()
    assert any(line.split() == ["#define", "__NR_execve", number] for line in table)
out.mkdir()


def emit(file, source, first, last, translations, extra=""):
    fragment = "\n".join(source[first - 1:last])
    for old, new in translations:
        assert fragment.count(old) == 1, (file, old)
        fragment = fragment.replace(old, new)
    (out / (file + ".rs")).write_text("{\n" + fragment + "\n" + extra + "\n}\n")


emit("gnu-admit", g, 98, 108, [
    ("size_t file_len = __strnlen (file, NAME_MAX) + 1;",
     "let file_len = min(file.len(),NAME_MAX) + 1;"),
    ("size_t path_len = __strnlen (path, PATH_MAX - 1) + 1;",
     "let path_len = min(path.len(),PATH_MAX - 1) + 1;"),
    ("if ((file_len - 1 == NAME_MAX && file[NAME_MAX] != '\\0')\n      || !__libc_alloca_cutoff (path_len + file_len + 1))",
     "if (file_len - 1 == NAME_MAX && file.len() > NAME_MAX)\n      || path_len + file_len + 1 > cutoff"),
    ("errno = ENAMETOOLONG;\n      return -1;", "return Err(ENAMETOOLONG);"),
], "Ok(path_len)")
emit("musl-admit", m, 22, 27, [
    ("k = strnlen(file, NAME_MAX+1);", "let k = min(file.len(),NAME_MAX + 1);"),
    ("if (k > NAME_MAX) {", "if k > NAME_MAX {"),
    ("errno = ENAMETOOLONG;\n\t\treturn -1;", "return Err(ENAMETOOLONG);"),
    ("l = strnlen(path, PATH_MAX-1)+1;", "Ok(min(path.len(),PATH_MAX - 1) + 1)"),
])

# The pointer comparisons preserve GNU's colon revisit on the skip path.
emit("gnu-position", g, 118, 129, [
    ("subp = __strchrnul (p, ':');", "let subp = colon(path,p);"),
    ("if (subp - p >= path_len)", "if subp - p >= bound"),
    ("if (*subp == '\\0')\n\t    break;\n\t  /* Otherwise skip to next one.  */\n\t  continue;",
     "return Step::Skip(if subp == path.len() { None } else { Some(subp) });"),
], "candidate(path,file,p,subp)")
emit("musl-position", m, 30, 35, [
    ("char b[l+k+1];", ""),
    ("z = __strchrnul(p, ':');", "let z = colon(path,p);"),
    ("if (z-p >= l)", "if z - p >= bound"),
    ("if (!*z++) break;\n\t\t\tcontinue;", "return Step::Skip(after_colon(path,z));"),
], "candidate(path,file,p,z)")
emit("musl-next", m, 49, 49, [
    ("if (!*z++) break;", "if z == path.len() { None } else { Some(z + 1) }"),
])
assert [line.strip() for line in g[176:178]] == ["if (*subp++ == '\\0')", "break;"]

for tag, source, lo, hi in (("gnu", g, 146, 175), ("musl", m, 40, 48)):
    clauses = source[lo - 1:hi]
    cases = [line.strip()[len("case "):-1] for line in clauses if line.strip().startswith("case ")]
    assert cases[0] == "EACCES" and clauses[-2].strip() == "return -1;"
    (out / (tag + "-continue.rs")).write_text(
        "{ match error { " + " | ".join(cases) + " => true, _ => false }\n}\n")

# A nonempty field gets a separating slash. With an empty field the first
# byte of file replaces the slash because the C destination is not advanced.
assert g[132:137] == [
    "      char *pend = mempcpy (buffer, p, subp - p);", "      *pend = '/';",
    "      memcpy (pend + (p < subp), file, file_len);", "",
    "      __execve (buffer, argv, envp);",
]
assert [line.strip() for line in m[35:39]] == [
    "memcpy(b, p, z-p);", "b[z-p] = '/';",
    "memcpy(b+(z-p)+(z>p), file, k+1);", "execve(b, argv, envp);",
]
assert g[85].strip() == g[138].strip() == "if (errno == ENOEXEC && exec_script)"
assert g[86].strip() == "maybe_script_execute (file, argv, envp);"
assert g[143].strip() == "maybe_script_execute (buffer, argv, envp);"
assert [line.strip() for line in g[57:67] if line.strip() and "/*" not in line] == [
    "char *new_argv[argc > 1 ? 2 + argc : 3];",
    "new_argv[0] = (char *) _PATH_BSHELL;", "new_argv[1] = (char *) file;",
    "if (argc > 1)", "memcpy (new_argv + 2, argv + 1, argc * sizeof (char *));",
    "else", "new_argv[2] = NULL;", "__execve (new_argv[0], new_argv, envp);",
]
emit("gnu-shell-limit", g, 44, 48, [
    ("if (argc == INT_MAX - 1)", "if argc >= i32::MAX as usize"),
    ("errno = E2BIG;\n\t  return;", "return Err(E2BIG);"),
])
assert "if (got_eacces)" in g[181] and "__set_errno (EACCES);" in g[184]
assert "if (seen_eacces) errno = EACCES;" in m[50]
assert "errno = ENOENT;" in m[14]
assert 'const char *path = getenv ("PATH");' in g[91]
assert 'const char *p, *z, *path = getenv("PATH");' in m[10]
assert [line.strip() for line in g[74:79]] == [
    "if (*file == '\\0')", "{", "__set_errno (ENOENT);", "return -1;", "}",
]
assert [line.strip() for line in g[81:85]] == [
    "if (strchr (file, '/') != NULL)", "{", "__execve (file, argv, envp);", "",
]
assert m[15].strip() == "if (!*file) return -1;"
assert [line.strip() for line in m[17:21]] == [
    "if (strchr(file, '/'))", "return execve(file, argv, envp);", "",
    'if (!path) path = "/usr/local/bin:/bin:/usr/bin";',
]

cutoff = checked(gnu, "nptl/alloca_cutoff.c",
                 "4719a3f1a4812d5e25ab2b24febd4fbaf82da93668ca95edb27874254723ee2a")
assert "#define __MAX_ALLOCA_CUTOFF\t65536" in (gnu / "include/alloca.h").read_text().splitlines()
emit("gnu-cutoff", cutoff, 28, 34, [
    ("return size <= (MIN (__MAX_ALLOCA_CUTOFF,", "min(65536,"),
    ("THREAD_GETMEM (THREAD_SELF, stackblock_size) / 4", "thread_stack_pages"),
    ("?: __MAX_ALLOCA_CUTOFF * 4));", " )"),
], "")
