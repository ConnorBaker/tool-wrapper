"""Lower the pinned GNU cmp -s decisions consumed by the inductive proof."""
import hashlib
import re
import sys
from pathlib import Path

source, output, hook = map(Path, sys.argv[1:])
for file, digest in {
    "src/system.h": "ed972f299bcadbed22884426a1e56acc55e57efc02c7a0ca1385eadd71b5555b",
    "src/system.c": "b8ca3588733791519d21ca051888c6457bc4e6eb69d14ee3dcbc6d1edac32f11",
    "src/cmp.c": "9fc2b64cecfaa008fde27ec0ee177b8a17ac3b05d851e06e40f6db62e276d42c",
    "lib/cmpbuf.c": "d66604a83e56b1d2441e545dd8535346335eaf73b04684d8da7ce1ae99a398eb",
}.items():
    assert hashlib.sha256((source / file).read_bytes()).hexdigest() == digest, file
assert '[[ $wrapper != - ]] || wrapper=./-' in hook.read_text()
assert '! install -T -- "$wrapper" "$staged" || ! cmp -s -- "$wrapper" "$staged" ||' in hook.read_text()
cmp = (source / "src/cmp.c").read_text()
read = (source / "lib/cmpbuf.c").read_text()
system = (source / "src/system.h").read_text()


def capture(body, pattern):
    matches = re.findall(pattern, body, flags=re.S)
    assert len(matches) == 1, pattern
    return matches[0]


def emit(name, expression):
    (output / (name + ".rs")).write_text(expression + "\n")


def status(value):
    return {"EXIT_FAILURE": "Status::Different", "EXIT_SUCCESS": "Status::Match",
            "EXIT_TROUBLE": "Status::Trouble"}[value]


def bound(name, text, pattern, operands):
    left, op, right = capture(text, pattern)
    emit(name, operands[left] + " " + op + " " + operands[right])


# File limits, block pointer accounting and GNU's EINVAL retry threshold.
assert "typedef struct incomplete *word;" in system and "# define file_name_cmp strcmp" in system
assert "static intmax_t bytes = INTMAX_MAX;" in cmp
assert "idx_t bytes_remaining = buflim - bp;" in read
assert "idx_t bytes_to_read = MIN (bytes_remaining, readlim);" in read
assert "ssize_t nread = read (fd, bp, bytes_to_read);" in read
assert "return bp - buf;" in read
emit("advance-read", "got " + capture(read, r"bp ([+-])= nread;") + " n")
bound("minimum-read", read, r"if \((bytes_to_read) (<=|<|>=|>) (1)\)", {"bytes_to_read":"room","1":"1"})
shift = capture(read, r"readlim = MIN \(bytes_to_read >> ([0-9]+), INT_MAX / 2 \+ 1\);")
emit("retry-limit", f"core::cmp::min(room / {1 << int(shift)}, 1073741824)")
assert "if (! SA_RESTART && errno == EINTR)" in read
assert "if (lseek (fd, 0, SEEK_CUR) == TYPE_MAXIMUM (off_t))" in read
assert "idx_t bytes_to_read = MIN (buf_size, remaining);" in cmp
emit("budget", "remaining " + capture(cmp, r"remaining ([+-])= bytes_to_read;") + " want")

# GNU performs left then right block_read. The options do not skip bytes.
assert "intmax_t ig = ignore_initial[f];\n      if (ig == 0)\n\tcontinue;" in cmp
for i in (0,1):
    side, buf = capture(cmp, rf"ptrdiff_t read{i} = \(eof\[{i}\] \? 0\s*: block_read \(file_desc\[(\d)\], (buf[01]), bytes_to_read\)\);")
    assert buf == f"buf{i}"
    emit(f"read{i}", f'fill(io,{["l","r"][int(side)]},pos,want)')
    err = capture(cmp, rf'if \(read{i} < 0\)\s*error \((EXIT_[A-Z]+),')
    emit(f"error{i}", status(err))
assert "idx_t smaller = MIN (read0, read1);" in cmp
assert re.search(r"if \(memcmp \(buf0, buf1, smaller\) == 0\)\s*first_diff = smaller;\s*else", cmp)
assert "first_diff = block_compare (buffer0, buffer1);" in cmp
assert re.search(r"\*l0 == \*l1;  l0\+\+, l1\+\+",cmp)
assert re.search(r"\*c0 == \*c1;\s*c0\+\+, c1\+\+",cmp)
assert "return c0 - (char const *) p0;" in cmp
bound("different-byte",cmp,r"if \((first_diff) (<|<=|==|!=) (smaller)\)",{"first_diff":"first","smaller":"smaller"})
emit("byte-result",status(capture(cmp,r"case -type_status:\s*return (EXIT_[A-Z]+);")))
bound("different-length",cmp,r"if \((read0) (==|!=) (read1)\)",{"read0":"n","read1":"m"})
emit("length-result",status(capture(cmp,r"if \(read0 != read1\).*?return (EXIT_[A-Z]+);")))
bound("final-block",cmp,r"if \(0 < differing \|\| (read0) (==|!=) (buf_size)\)",{"read0":"n","buf_size":"cap"})
emit("final-result",status(capture(cmp,r"return differing == 0 \? (EXIT_[A-Z]+) : EXIT_FAILURE;")))

# Fresh regular-file opens, metadata shortcuts, finalization and quiet status.
assert "case 's':\n        specify_comparison_type (type_status);" in cmp
assert 'file[0] = argv[optind++];' in cmp and 'file[1] = optind < argc ? argv[optind++] : "-";' in cmp
assert 'if (STREQ (file[f], "-"))' in cmp
assert "open (file[f], O_RDONLY | O_BINARY | O_CLOEXEC)" in cmp
emit("open-error", status(capture(cmp, r"if \(file_desc\[f\] < 0\).*?exit \((EXIT_[A-Z]+)\);")))
emit("same-name", status(capture(cmp, r"file_name_cmp \(file\[0\], file\[1\]\) == 0\)\s*return (EXIT_[A-Z]+);")))
assert "if (fstat (file_desc[f], stat_buf + f) < 0)" in cmp and "stat_buf[f].st_size = -2;" in cmp
identity = (source / "src/system.c").read_text()
assert "if (! SAME_INODE (*s, *t))" in identity
assert "return false;" in identity[:identity.index("/* Although POSIX")]
assert "&& same_file (&stat_buf[0], &stat_buf[1])" in cmp
emit("same-file", status(capture(cmp,r"&& file_position \(0\) == file_position \(1\)\)\s*return (EXIT_[A-Z]+);")))
bound("unequal-size",cmp,r"if \((s0) (!=|==) (s1) && MIN \(s0, s1\) < bytes\)",{"s0":"n","s1":"m"})
emit("size-result", status(capture(cmp,r"MIN \(s0, s1\) < bytes\)\s*exit \((EXIT_[A-Z]+)\);")))
assert "buffer[1] = buffer[0] + words_per_buffer;" in cmp
assert "for (int f = 0; f < 2; f++)\n    if (close (file_desc[f]) != 0)" in cmp
emit("close-error",status(capture(cmp,r"if \(close \(file_desc\[f\]\) != 0\)\s*error \((EXIT_[A-Z]+),")))
assert "exit (exit_status);" in cmp
# Each sentinel write starts at read0 or read1, both outside [0, smaller).
assert re.findall(r"buf[01]\[(read[01])\] =", cmp) == ["read0", "read1", "read0", "read1"]
for i in (0,1):
    assert f"memset (buf{i} + read{i} + 1, 0," in cmp
assert "off_t pos = ignore_initial[f];" in cmp and "lseek (file_desc[f], pos, SEEK_CUR)" in cmp
assert "char *buf0 = (char *) buffer0;" in cmp and "char *buf1 = (char *) buffer1;" in cmp
assert "off_t size = s->st_size;" in identity and "return size;" in identity
