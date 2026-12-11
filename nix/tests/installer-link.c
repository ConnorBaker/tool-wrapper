// Observable law for the installer's pinned Coreutils hard-link invocation.
// File operands denote arbitrary distinct stable names. Diagnostics use their
// text but do not change the directory. Linux supplies linkat and fstatat.
#define _GNU_SOURCE
#include <assert.h>
#include <errno.h>
#include <fcntl.h>
#include <stdbool.h>
#include <stddef.h>
#include <sys/stat.h>

static int any_int(void) {
  int value;
  __CPROVER_havoc_object(&value);
  return value;
}
static bool any_bool(void) { return any_int() != 0; }

static char private_name, hidden_name;
static bool existed, linked, attempted;
#define forbidden() __CPROVER_assert(0, "no replacement or other utility mode is reachable")
#define errnoize(x) ((x) == 0 ? 0 : errno)
#define symlinkat(...) (forbidden(), -1)
#define force_symlinkat(...) (forbidden(), -1)
#define convert_abs_rel(...) (forbidden(), (char *)0)
#define error(...) ((void)0)
#define xget_version(...) (forbidden(), 1)
#define record_file(set, ...) __CPROVER_assert(!(set), "no destination-tracking effect")
#define main_exit(code) return (code)

static int observe_link(int from, char const *source, int to, char const *dest, int flags) {
  assert(!attempted);
  attempted = true;
  assert(from == AT_FDCWD && to == AT_FDCWD && flags == 0);
  assert(source == &private_name && dest == &hidden_name);
  if (existed || any_bool()) {
    errno = existed ? EEXIST : any_int();
    __CPROVER_assume(errno > 0);
    return -1;
  }
  linked = true;
  return 0;
}
#define linkat observe_link

static int observe_stat(int fd, char const *path, struct stat *st, int flags) {
  assert(fd == AT_FDCWD && path == &private_name && flags == AT_SYMLINK_NOFOLLOW);
  st->st_mode = S_IFREG;
  return any_bool() ? 0 : -1;
}
#define fstatat observe_stat
static int backup_type;
enum { no_backups, EXIT_SUCCESS = 0, EXIT_FAILURE = 1 };
static void *dest_set;
#include "link.inc"

int main(void) {
  char *argv[] = {"ln", "-PT", "--", &private_name, &hidden_name, NULL};
  existed = any_bool();
  int status = installed_ln(5, argv);
  assert((status == 0) == linked);
  assert(!existed || !linked);
}
