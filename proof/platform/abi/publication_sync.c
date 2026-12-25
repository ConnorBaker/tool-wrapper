/* Script fsync below the real File::sync_all retry loop. */
#include <errno.h>
#include <unistd.h>

static int expected, terminal, thread_errno;
static unsigned interrupts, calls, errno_samples;

unsigned publication_sync_script(int fd, unsigned interrupted, int result) {
    expected = fd;
    interrupts = interrupted;
    terminal = result;
    return 0;
}

int fsync(int fd) {
    __CPROVER_assert(fd == expected, "sync the same borrowed descriptor");
    __CPROVER_assert(calls <= interrupts, "stop after the first terminal reply");
    __CPROVER_assert(errno_samples == calls, "sample EINTR before retrying");
    thread_errno = calls++ < interrupts ? EINTR : terminal;
    return thread_errno ? -1 : 0;
}

int *__errno_location(void) {
    __CPROVER_assert(thread_errno != 0, "sample errno only after failed fsync");
    __CPROVER_assert(errno_samples + 1 == calls, "sample each failed fsync once");
    ++errno_samples;
    return &thread_errno;
}

unsigned publication_sync_finished(void) {
    __CPROVER_assert(calls == interrupts + 1, "report only after the terminal reply");
    __CPROVER_assert(errno_samples == interrupts + (terminal != 0), "sample every failed reply");
    return 0;
}
