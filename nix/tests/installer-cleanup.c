#define _GNU_SOURCE
#include <assert.h>
#include <stdbool.h>
#include <errno.h>
#include <fcntl.h>
#include <stdint.h>
#include <stdlib.h>
#include <sys/stat.h>

typedef struct { int fts_cwd_fd; } FTS;
typedef struct { int fts_info, fts_number, fts_errno; const char *fts_accpath; } FTSENT;
enum { FTS_F, FTS_NS, FTS_SL, FTS_SLNONE, FTS_NSOK, FTS_DEFAULT, FTS_DP, FTS_DNR };
enum { FTS_CWDFD = 1, FTS_NOSTAT = 2, FTS_PHYSICAL = 4, FTS_XDEV = 8, RMI_NEVER = 2, DS_UNKNOWN, PA_REMOVE_DIR };
enum Prompt_action { prompting };
struct rm_options { bool verbose, one_file_system, ignore_missing_files; int interactive; };
static void forbidden(void) { __CPROVER_assert(0, "only one non-directory cleanup operand"); }
// FTS maps the requested operand to a root coordinate. The argument
// forwarded to unlinkat must be that exact coordinate.
static char operand[] = "./entry", root_access_path[] = "entry";
static FTS stream;
static FTSENT entry;
static struct { bool entered, read_error, close_error; int unlink_errno, stat_errno; } reply;
static int reads, opens, closes, unlinks, stats;
static FTS *xfts_open(char *const *names, int flags, void *cmp) {
  assert(opens++ == 0 && names[0] == operand && names[1] == NULL);
  assert(flags == (FTS_PHYSICAL | FTS_NOSTAT | FTS_CWDFD) && cmp == NULL);
  return &stream;
}
static FTSENT *fts_read(FTS *f) {
  assert(f == &stream && reads < 2);
  if (reads++ == 0 && reply.entered) return &entry;
  errno = reply.read_error ? EIO : 0;
  return NULL;
}
static int fts_close(FTS *f) { assert(f == &stream && closes++ == 0); return reply.close_error ? -1 : 0; }
static int remove_entry(int fd, const char *p, int flags) {
  assert(fd == stream.fts_cwd_fd && p == root_access_path && flags == 0 && unlinks++ == 0);
  errno = reply.unlink_errno;
  return errno ? -1 : 0;
}
static int inspect(int fd, const char *p, int flags) {
  assert(fd == stream.fts_cwd_fd && p == root_access_path && flags == AT_SYMLINK_NOFOLLOW && stats++ == 0);
  errno = reply.stat_errno;
  return errno ? -1 : 0;
}
#define unlinkat remove_entry
#define fstatat(fd,p,st,f) inspect(fd,p,f)
#define printf(...) forbidden()
#define mark_ancestor_dirs(ent) ((void)0)
#define error(...) ((void)0)
#define affirm assert
#include "cleanup.inc"

enum { AND_AND, OR_OR, EXECUTION_SUCCESS = 0, EX_USAGE = 2 };
typedef struct { char *word; } WORD_DESC;
typedef struct words { WORD_DESC *word; struct words *next; } WORD_LIST;
typedef struct cmd COMMAND;
struct connection { COMMAND *first, *second; int connector; };
struct cmd { union { struct connection *Connection; } value; };
static int last_command_exit_value, colon_calls, rm_calls;
static COMMAND cleanup, colon;
static int colon_builtin(WORD_LIST *);
static int execute_command(COMMAND *cmd) {
  if (cmd == &cleanup) { assert(rm_calls++ == 0); return last_command_exit_value; }
  assert(cmd == &colon && colon_calls++ == 0);
  return colon_builtin(NULL);
}
#define ISOPTION(s,c) false
#define valid_number(s,out) (assert((s)[0] == '1' && (s)[1] == 0), *(out) = 1, true)
#define sh_neednumarg(...) forbidden()
#define no_args(next,ignored) assert(!(next))
#include "cleanup-status.inc"

int main(void) {
  __CPROVER_havoc_object(&reply);
  __CPROVER_assume(reply.unlink_errno >= 0 && reply.stat_errno >= 0);
  __CPROVER_havoc_object(&entry.fts_info);
  __CPROVER_assume(entry.fts_info >= FTS_F && entry.fts_info <= FTS_DEFAULT);
  __CPROVER_havoc_object(&stream.fts_cwd_fd);
  entry.fts_accpath = root_access_path;
  entry.fts_number = 0;
  char *argv[] = {"rm", "-f", "--", operand, NULL};
  int status = installed_rm(4, argv);
  int e = reply.unlink_errno;
  bool missing = e == EILSEQ || e == EINVAL || e == ENOENT || e == ENOTDIR ||
    (e == EROFS && reply.stat_errno == ENOENT);
  assert(opens == 1 && closes == 1 && unlinks == (reply.entered ? 1 : 0));
  assert(stats == (reply.entered && e == EROFS));
  assert((status == EXIT_SUCCESS) == (!reply.read_error && !reply.close_error && (!reply.entered || !e || missing)));

  // A helper can be interrupted after a committed unlink. The shell consumes
  // its actual reported status even when that differs from the utility return.
  unsigned char reported;
  __CPROVER_havoc_object(&reported);
  last_command_exit_value = reported;
  struct connection alternatives = {&cleanup, &colon, OR_OR};
  COMMAND command = {.value.Connection = &alternatives};
  last_command_exit_value = cleanup_or_colon(&command);
  assert(last_command_exit_value == 0 && rm_calls == 1 && colon_calls == (reported != 0));
  WORD_DESC one = {"1"};
  WORD_LIST literal = {&one, NULL};
  assert(installed_return(&literal) == 1);
}
