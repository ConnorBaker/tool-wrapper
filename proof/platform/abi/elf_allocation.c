/* The pinned Kani runtime implements __rust_alloc through malloc. */
#define _LARGEFILE64_SOURCE
#include <stdbool.h>
#include <stdlib.h>
#include <unistd.h>

extern void *__CPROVER_allocate(size_t, bool);

static size_t requested;
static bool armed;
static unsigned attempts;

int fail_artifact_reservation(size_t count) {
    requested = count;
    armed = true;
    return 0;
}

void *malloc(size_t count) {
    if (armed) {
        __CPROVER_assert(count == requested, "reserve the requested byte count");
        ++attempts;
        return NULL;
    }
    return __CPROVER_allocate(count, false);
}

ssize_t pread64(int fd, void *buffer, size_t count, off64_t offset) {
    __CPROVER_assert(false, "a failed reservation must prevent positioned reads");
    return -1;
}

unsigned artifact_reservation_attempts(void) {
    armed = false;
    return attempts;
}
