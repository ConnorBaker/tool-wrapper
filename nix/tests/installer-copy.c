#define _GNU_SOURCE
#include <assert.h>
#include <errno.h>
#include <fcntl.h>
#include <linux/fs.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <sys/types.h>

enum Reflink_type { REFLINK_AUTO = 1, REFLINK_ALWAYS };
enum { SPARSE_AUTO, COPY_DEBUG_YES };
struct cp_options { bool preserve_timestamps, preserve_mode, preserve_ownership, require_preserve, set_mode,
  data_copy_required, move_mode, debug, copy_as_regular, verbose; int sparse_mode; mode_t mode; enum Reflink_type reflink_mode; };
struct dir_list;
static struct { int reflink; } copy_debug;
static const char *owner_name, *group_name;
struct selabel_handle { int id; };
static struct selabel_handle handle;
static char label;
static bool label_stat, label_lookup, label_set;
static struct { bool enabled, stat, handle, lookup, set; } security;
static char wrapper[] = "wrapper", staged[] = "staged";
static int source_fd, dest_fd, close_count;
static bool admitted, cloned, transferred, file_data, set_acl, changed, unlinked, inspected, private_present;
static struct { bool admit, stat, transfer, acl, dst_close, src_close, chmod; int clone_errno, unlink_errno; } r;
static void forbidden(void) { __CPROVER_assert(0, "only regular-file installation"); }
static bool admit(const char *src, int dirfd, const char *dst) {
  assert(!admitted && src == wrapper && dirfd == AT_FDCWD && dst == staged);
  admitted = true;
  private_present = r.admit ? 1 : 0;
  return r.admit;
}
static int clone(int d, unsigned long command, int s) {
  assert(admitted && r.admit && !cloned && d == dest_fd && s == source_fd && command == FICLONE);
  cloned = true; errno = r.clone_errno; file_data = !errno;
  return errno ? -1 : 0;
}
static int transfer(int s, int d, const char *src, const char *dst, int64_t bytes) {
  assert(cloned && r.clone_errno && r.clone_errno != EIO && s == source_fd && d == dest_fd && src == wrapper && dst == staged);
  assert(!transferred && bytes == INT64_MAX && inspected && r.stat);
  transferred = true;
  file_data = r.transfer;
  return file_data ? 0 : -1;
}
static int inspect(int d) { assert(cloned && !inspected && d == dest_fd); inspected = true; return r.stat ? 0 : -1; }
static int release(int fd) {
  assert(cloned && close_count < 2 && fd == (close_count ? source_fd : dest_fd));
  return (close_count++ ? r.src_close : r.dst_close) ? 0 : -1;
}
static int private_acl(const char *p, int fd, mode_t m) {
  assert(file_data && !set_acl && p == staged && fd == dest_fd && m == 0600);
  set_acl = true; return r.acl ? 0 : -1;
}
static int public_mode(int d, const char *p, mode_t m) {
  assert(d == AT_FDCWD && p == staged && m == 0755 && !changed && close_count == 2 && file_data && set_acl);
  changed = true; return r.chmod ? 0 : -1;
}
static int private_unlink(int d, const char *p, int f) {
  assert(cloned && r.clone_errno == EIO && !unlinked && d == AT_FDCWD && p == staged && f == 0);
  unlinked = true;
  errno = r.unlink_errno;
  if (!errno) private_present = false;
  return errno ? -1 : 0;
}
#define MAYBE_UNUSED
#define ioctl clone
#define unlinkat private_unlink
#define fstat(d,s) inspect(d)
#define close release
#define COUNT_MAX INT64_MAX
#define copy_file_data(s,ss,sp,sn,d,ds,dp,dn,n,x,dd) (assert(!(sp) && !(dp)), transfer(s,d,sn,dn,n))
#define xset_acl private_acl
#define chmodat public_mode
#define lchownat(...) (forbidden(),-1)
#define xcopy_acl(...) (forbidden(),-1)
#define is_selinux_enabled() security.enabled
#define lstat(p,s) (assert(changed && (p) == staged && !label_stat), label_stat = true, security.stat ? 0 : -1)
#define get_labeling_handle() (security.handle ? &handle : NULL)
#define selabel_lookup_raw(h,out,p,m) (assert((h) == &handle && (p) == staged && !label_lookup), label_lookup = true, *(out) = &label, security.lookup ? 0 : -1)
#define ignorable_ctx_err(e) false
#define lsetfilecon_raw(p,ctx) (assert((p) == staged && (ctx) == &label && !label_set), label_set = true, security.set ? 0 : -1)
#define freecon(p) assert((p) == &label)
#define need_copy(...) (forbidden(),false)
#define stat(p,s) (forbidden(),-1)
#define strip(...) (forbidden(),false)
#define change_timestamps(...) (forbidden(),false)
#define install_file_in_file_parents(...) (forbidden(),false)
#define error(...) ((void)0)
#define usage(s) forbidden()
#define emit_debug(x) forbidden()
#define main_exit(s) return (s)
#define S_IRWXUGO 0777
#include "install.inc"

int main(void) {
  __CPROVER_havoc_object(&r);
  __CPROVER_havoc_object(&security);
  __CPROVER_assume(r.clone_errno >= 0 && r.unlink_errno >= 0);
  __CPROVER_havoc_object(&source_fd);
  __CPROVER_havoc_object(&dest_fd);
  __CPROVER_assume(source_fd >= 0 && dest_fd >= 0 && source_fd != dest_fd);
  char *argv[] = {"install", "-T", "--", wrapper, staged, NULL};
  int status = installed(5, argv);
  bool fallback = r.admit && r.clone_errno && r.clone_errno != EIO;
  bool bytes = (r.admit && !r.clone_errno) || (fallback && r.stat && r.transfer);
  bool ready = bytes && r.acl && r.dst_close && r.src_close;
  assert(admitted && (!cloned) == (!r.admit) && close_count == (r.admit ? 2 : 0));
  assert(unlinked == (r.admit && r.clone_errno == EIO) && inspected == fallback);
  if (r.admit) assert(private_present == !(unlinked && !r.unlink_errno));
  assert(transferred == (fallback && r.stat) && set_acl == bytes && changed == ready);
  assert(label_stat == (ready && security.enabled));
  assert(label_lookup == (label_stat && security.stat && security.handle));
  assert(label_set == (label_lookup && security.lookup));
  assert((status == EXIT_SUCCESS) == (ready && r.chmod));
}
