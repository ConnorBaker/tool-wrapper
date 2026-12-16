#define _GNU_SOURCE
#include <assert.h>
#include <errno.h>
#include <fcntl.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>

static FILE output_stream, diagnostic_stream;
#undef stdout
#undef stderr
#define stdout (&output_stream)
#define stderr (&diagnostic_stream)
enum { GT_FILE, GT_DIR, GT_NOCREATE, AGAIN = -3 };
#define __GT_FILE GT_FILE
#define __GT_DIR GT_DIR
#define __GT_NOCREATE GT_NOCREATE
#define __set_errno(e) (errno = (e))
static unsigned attempt;
static size_t logical_length, witness;
static unsigned char choices[8];
static char *candidate, *input;
static char prior;
static struct { int fd, create_errno; bool close_ok, pending, previous_error, stderr_error, cleanup_ok; int stdout_errno; } r;
static bool opened, closed, printed, flushed, cleaned, stdout_closed, exists;
static void forbidden(void) { __CPROVER_assert(0, "only regular exclusive file allocation"); }
static int try_dir(char *p, void *a) { forbidden(); return -1; }
static int try_nocreate(char *p, void *a) { forbidden(); return -1; }
static int open_candidate(char *p, int flags, mode_t mode) {
  assert(!opened && p == candidate && flags == (O_EXCL | O_RDWR | O_CREAT) && mode == 0600);
  assert(p[witness] == prior && p[logical_length] == 0);
  for (size_t i = 0; i < 8; i++) {
    char c = p[logical_length - 8 + i];
    assert((c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9'));
  }
  opened = true;
  exists = !r.create_errno;
  errno = r.create_errno;
  return exists ? r.fd : -1;
}
static int close_file(int fd) { assert(exists && fd == r.fd && !closed); closed = true; return r.close_ok ? 0 : -1; }
static int emit_path(char *p) { assert(closed && r.close_ok && p == candidate && !printed); printed = true; return 0; }
static int close_stdio(FILE *f) {
  if (f == stderr) { errno = EIO; return r.stderr_error ? -1 : 0; }
  assert(printed && f == stdout && !flushed); flushed = true; errno = r.stdout_errno;
  return errno ? -1 : 0;
}
static void (*finalize)(void);
static int final_status;
#define atexit(f) (finalize = (f))
#define _exit(s) (final_status = (s))
#define close_stdout() ((void)0)
#define __fpending(f) ((f) == stdout && r.pending)
#define ferror(f) ((f) == stdout && r.previous_error)
#define fclose close_stdio
static int remove_private(char *p) { assert(flushed && p == candidate && !cleaned); cleaned = true; if (r.cleanup_ok) exists = false; return r.cleanup_ok ? 0 : -1; }
static int bad_rmdir(char *p) { forbidden(); return -1; }
// Abstract identical-content xstrdup, strrchr and strlen for a valid shell
// template ending in .XXXXXXXX. Only the last nine bytes are inspected.
#define xstrdup(p) (assert((p) == input || (p) == candidate), candidate)
#define strrchr(p,c) (assert((p) == candidate && (c) == 'X'), candidate + logical_length - 1)
#define strlen(p) (assert((p) == candidate + logical_length), (size_t)0)
#define __open open_candidate
#define close close_file
#define puts emit_path
#define rmdir bad_rmdir
#define unlink remove_private
#define error(...) ((void)0)
#define main_exit(s) return (s)
enum { CTLESC = 1, CTLNUL = 127, Q_DOUBLE_QUOTES = 1, Q_HERE_DOCUMENT = 8, PF_ASSIGNRHS = 2 };
static char *ifs_value;
#define whitespace(c) ((c) == ' ' || (c) == '\t')
#include "mktemp.inc"

int main(void) {
  __CPROVER_havoc_object(&r);
  __CPROVER_assume(r.fd >= 0 && r.create_errno >= 0);
  size_t length, i;
  __CPROVER_havoc_object(&length);
  __CPROVER_havoc_object(&i);
  __CPROVER_assume(length >= 9 && i < 8);
  assert(suffix_origin(length, 8, 0) + i >= length - 8 && suffix_origin(length, 8, 0) + i < length);
  // After the quoted literal directory and basename prefix, all eight
  // candidate characters are single ASCII bytes. The pipe supplies a prefix
  // of those bytes and its newline. Trimming may shorten an incomplete read.
  unsigned available; bool quoted;
  __CPROVER_havoc_object(&available);
  __CPROVER_havoc_object(&quoted);
  __CPROVER_assume(available <= 9);
  char output[21], tail[] = ".XXXXXXXX\n";
  // Every candidate digit is identical on the selected Bash tests (ASCII,
  // non-newline, non-escape, non-space). The period protects earlier bytes.
  int width = quoted ? 2 : 1;
  captured_tail(output, tail, available + 1, quoted ? Q_DOUBLE_QUOTES : 0);
  unsigned namesize = available < 8 ? available : 8;
  assert(output[width * (1 + namesize)] == 0);
  for (unsigned j = 0; j <= namesize; j++) {
    if (quoted) assert(output[2*j] == CTLESC);
    assert(output[width * (j+1) - 1] == tail[j]);
  }
  assert((namesize == GUARD_WIDTH) == (available >= 8));
  // All prefix lengths have the same suffix writes by the frame above.
  char sample[] = ".XXXXXXXX";
  candidate = input = sample;
  logical_length = sizeof(sample) - 1;
  witness = 0;
  prior = candidate[witness];
  // Each source write indexes by a uint64 modulo 62: all 62 classes are
  // represented by one byte, independent of entropy and previous collisions.
  uint_fast64_t arbitrary;
  __CPROVER_havoc_object(&arbitrary);
  assert(arbitrary % 62 < sizeof(letters) - 1);
  __CPROVER_havoc_object(&choices);
  __CPROVER_havoc_object(&attempt);
  unsigned limit = TMP_MAX > ATTEMPTS_MIN ? TMP_MAX : ATTEMPTS_MIN;
  __CPROVER_assume(attempt < limit);
  // Check the retry and exhaustion cases independently of the shell report.
  if (r.create_errno == EEXIST && attempt + 1 < limit) {
    int result = mkstemp_len(candidate, 0, 8, false);
    assert(opened && !exists && !closed && !printed);
    assert(result == AGAIN);
    assert(errno == EEXIST);
    return 0;
  }
  char *argv[] = {"mktemp", "--", input, NULL};
  int code = installed_mktemp(3, argv);
  bool created = !r.create_errno, wrote = created && r.close_ok;
  assert(opened && (!closed) == (!created) && (!printed) == (!wrote) && (!flushed) == (!wrote));
  bool output_ok = !r.previous_error && (!r.stdout_errno || (!r.pending && r.stdout_errno == EBADF));
  final_status = code;
  finalize();
  assert((final_status == EXIT_SUCCESS) == (wrote && output_ok && !r.stderr_error));
  assert(cleaned == (wrote && !output_ok));
  assert(exists == (created && !(cleaned && r.cleanup_ok)));
}
