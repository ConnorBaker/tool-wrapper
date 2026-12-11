#define _GNU_SOURCE
#include <assert.h>
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

extern int __real_closedir(DIR *);
extern int __real_unlinkat(int, const char *, int);

int __wrap_closedir(DIR *dir)
{
    int fd = dirfd(dir);
    char link[64];
    int length = snprintf(link, sizeof link, "/proc/self/fd/%d", fd);
    assert(length > 0 && (size_t)length < sizeof link);
    char path[4096];
    ssize_t count = readlink(link, path, sizeof path - 1);
    assert(count > 0);
    path[count] = 0;
    const char *name = strrchr(path, '/');
    assert(name != NULL);
    name++;

    // The real close must release its slot before Rust sees our error.
    int result = __real_closedir(dir);
    assert(result == 0);
    assert(fcntl(fd, F_GETFD) == -1 && errno == EBADF);
    fprintf(stderr, "closed %s\n", name);

    const char *first = getenv("FAIL_FIRST");
    const char *second = getenv("FAIL_SECOND");
    const char *interrupted = getenv("INTERRUPT_CLOSE");
    if ((first && strcmp(first, name) == 0) ||
        (second && strcmp(second, name) == 0)) {
        errno = EIO;
        return -1;
    }
    if (interrupted && strcmp(interrupted, name) == 0) {
        errno = EINTR;
        return -1;
    }
    return 0;
}

int __wrap_unlinkat(int parent, const char *name, int flags)
{
    const char *component = strrchr(name, '/');
    component = component ? component + 1 : name;
    fprintf(stderr, "%s %s\n", flags == AT_REMOVEDIR ? "rmdir" : "unlink", component);
    if (getenv("FAIL_UNLINK") && flags == 0 && strcmp(component, "payload") == 0) {
        errno = EACCES;
        return -1;
    }
    return __real_unlinkat(parent, name, flags);
}
