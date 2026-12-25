/* One close on a slot supplied by the caller and the resulting errno. */
#include <unistd.h>

static int expected_fd, raw_result, thread_errno;
static unsigned calls, samples;

size_t close_script(int fd, int result, int error) {
    expected_fd = fd;
    raw_result = result;
    thread_errno = error;
    return sizeof(fd);
}

int close(int fd) {
    __CPROVER_assert(fd == expected_fd, "close the descriptor owned by the editor");
    __CPROVER_assert(calls == 0, "no retry or destructor close after consuming the owner");
    ++calls;
    return raw_result;
}

int *__errno_location(void) {
    __CPROVER_assert(calls == 1 && raw_result == -1 && samples == 0,
                     "read errno once after a failed close");
    ++samples;
    return &thread_errno;
}

unsigned close_errno_samples(void) {
    __CPROVER_assert(calls == 1, "exactly one close consumes the owner");
    return samples;
}
