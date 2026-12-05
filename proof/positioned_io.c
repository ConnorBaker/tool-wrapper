/* One Linux positioned I/O call and its errno accessor in the Kani GNU ABI. */
#define _LARGEFILE64_SOURCE
#include <stdint.h>
#include <unistd.h>

static int expected_fd, expected_write, thread_errno;
static unsigned calls, samples;
static const void *expected_ptr;
static size_t expected_len;
static off64_t expected_offset;
static ssize_t raw_result;

size_t positioned_script(int fd, const void *ptr, size_t len, int64_t offset, int write,
                         ssize_t result, int error) {
    expected_fd = fd;
    expected_ptr = ptr;
    expected_len = len;
    expected_offset = offset;
    expected_write = write;
    raw_result = result;
    thread_errno = error;
    return sizeof(off64_t);
}

static void record(int fd, const void *ptr, size_t len, off64_t offset, int write) {
    __CPROVER_assert(calls == 0 && samples == 0, "one positioned call before reading errno");
    __CPROVER_assert(write == expected_write && fd == expected_fd, "exact operation and file descriptor");
    __CPROVER_assert(ptr == expected_ptr && len == expected_len, "exact slice pointer and length");
    __CPROVER_assert(offset == expected_offset, "offset preserves signed bit pattern");
    ++calls;
}

ssize_t pread64(int fd, void *ptr, size_t len, off64_t offset) {
    record(fd, ptr, len, offset, 0);
    if (raw_result > 0) ((unsigned char *)ptr)[0] = 42;
    return raw_result;
}

ssize_t pwrite64(int fd, const void *ptr, size_t len, off64_t offset) {
    record(fd, ptr, len, offset, 1);
    if (raw_result > 0) __CPROVER_assert(((const unsigned char *)ptr)[0] == 31, "write source is readable");
    return raw_result;
}

int *__errno_location(void) {
    __CPROVER_assert(calls == 1 && raw_result == -1 && samples == 0, "read errno only once after failure");
    ++samples;
    return &thread_errno;
}

unsigned positioned_errno_samples(void) {
    __CPROVER_assert(calls == 1, "exactly one positioned call");
    return samples;
}
