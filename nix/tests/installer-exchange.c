// One returning Linux effect per admitted GNU command. Arbitrary positive
// errnos include unsupported exchanges. Termination and lost replies are
// separate, explicit outcomes of the installer's prefix law.
#define _GNU_SOURCE
#include <assert.h>
#include <errno.h>
#include <fcntl.h>
#include <stdbool.h>
#include <stdlib.h>
#include <sys/syscall.h>
#include <linux/fs.h>

struct cp_options { bool move_mode, exchange, no_copy, last_file, verbose; void *set_security_context; int rename_errno; };
struct dir_list;
struct stat;
// Only the first byte of the public spelling is inspected. All commands and
// syscall observers pass the three distinct, nonempty names by pointer.
static char vendor[2], program[2], staged[2];
static int exchange_errno, unlink_errno, exchange_calls, unlink_calls;
static void forbidden(void) { __CPROVER_assert(0, "no replacement, copy, removal, or extra operation"); }

static int kernel_exchange(int from, const char *src, int to, const char *dst, unsigned flags) {
  assert(exchange_calls++ == 0 && from == AT_FDCWD && to == AT_FDCWD);
  assert(src == vendor && dst == program && flags == RENAME_EXCHANGE);
  errno = exchange_errno;
  return exchange_errno ? -1 : 0;
}
static int kernel_unlink(const char *path) {
  assert(unlink_calls++ == 0 && path == staged);
  errno = unlink_errno;
  return unlink_errno ? -1 : 0;
}
#define HAVE_RENAMEAT 1
#define renameat2 __renameat2
#define __renameat(...) (forbidden(), -1)
#define __set_errno(e) (errno = (e))
#define INLINE_SYSCALL_CALL(name,...) (assert(SYS_##name == SYS_renameat2), kernel_exchange(__VA_ARGS__))
#define syscall(n,...) (assert((n) == SYS_renameat2), kernel_exchange(__VA_ARGS__))
#define errno_fail(e) (errno = (e), -1)
#define emit_verbose(...) forbidden()
#define set_file_security_ctx(...) forbidden()
#define record_file(...) forbidden()
#define error(status,...) do { if (status) return status; } while (0)
#define usage(status) return status
#define main_exit(status) return status
#define unlink kernel_unlink
#include "exchange.inc"

int main(void) {
  __CPROVER_havoc_object(&exchange_errno);
  __CPROVER_havoc_object(&unlink_errno);
  __CPROVER_assume(exchange_errno >= 0 && unlink_errno >= 0);
  __CPROVER_havoc_object(&program[0]);
  __CPROVER_assume(program[0] != 0);
  program[1] = 0;
  vendor[0] = staged[0] = '.';
  char *release[] = {"unlink", "--", staged, NULL};
  char *exchange[] = {"mv", "-T", "--exchange", "--no-copy", "--", vendor, program, NULL};
  assert((installed_unlink(3, release) == EXIT_SUCCESS) == (unlink_errno == 0));
  assert(unlink_calls == 1 && exchange_calls == 0);
  assert((installed_mv(7, exchange) == EXIT_SUCCESS) == (exchange_errno == 0));
  assert(exchange_calls == 1 && unlink_calls == 1);
}
