// Exact returning sync -- FILE protocol. The byte spelling is opaque to
// Coreutils on this path. Linux owns the file description and storage effects.
#define _GNU_SOURCE
#include <assert.h>
#include <errno.h>
#include <fcntl.h>
#include <stdbool.h>
#include <stdlib.h>

static char operand;
static struct {
  bool first, second, get, set, sync, close;
  int fd, flags;
} reply;
static unsigned opens;
static bool got, set, synced, closed;
#define miss() __CPROVER_assert(0, "only explicit file fsync is reachable")
#define sync() miss()
#define syncfs(fd) (miss(), -1)
#define fdatasync(fd) (miss(), -1)
#define affirm(e) assert(e)
#define error(...) ((void)0)
#define HAVE_SYNCFS 1

static int observe_open(char const *path, int flags) {
  assert(path == &operand && opens < 2);
  bool first = opens++ == 0;
  assert(first || !reply.first);
  assert(flags == ((first ? O_RDONLY : O_WRONLY) | O_NONBLOCK));
  return (first ? reply.first : reply.second) ? reply.fd : -1;
}
static int observe_get(int fd, int cmd) {
  assert((reply.first || reply.second) && fd == reply.fd && cmd == F_GETFL && !got && !closed);
  got = true;
  return reply.get ? reply.flags : -1;
}
static int observe_set(int fd, int cmd, int flags) {
  assert(got && reply.get && !set && !closed && fd == reply.fd && cmd == F_SETFL);
  assert(flags == (reply.flags & ~O_NONBLOCK));
  set = true;
  return reply.set ? 0 : -1;
}
static int observe_fsync(int fd) {
  assert(set && reply.set && !synced && !closed && fd == reply.fd);
  synced = true;
  return reply.sync ? 0 : -1;
}
static int observe_close(int fd) {
  assert(got && !closed && fd == reply.fd);
  closed = true;
  return reply.close ? 0 : -1;
}
#define open observe_open
#define choose_fcntl(a,b,c,leaf,...) leaf
#define fcntl(...) choose_fcntl(__VA_ARGS__, observe_set, observe_get)(__VA_ARGS__)
#define fsync observe_fsync
#define close(fd) observe_close(fd)
#include "sync.inc"

int main(void) {
  __CPROVER_havoc_object(&reply);
  __CPROVER_assume(reply.fd >= 0 && reply.flags >= 0);
  char *argv[] = {"sync", "--", &operand, NULL};
  int status = installed_sync(3, argv);
  bool opened = reply.first || reply.second;
  assert(opens == (reply.first ? 1 : 2));
  assert(got == opened && set == (opened && reply.get));
  assert(synced == (set && reply.set) && closed == opened);
  assert((status == EXIT_SUCCESS) == (synced && reply.sync && reply.close));
}
