/* Each capture and any invocation of its selected restoration hook.
 * A failure publishes this thread's errno. A successful call can leave it stale. */
#include <errno.h>
#include <fcntl.h>
/* Rust libc declares signal's handler argument and return as usize. Match
 * that signature at the CBMC call site, retaining the C header's actual
 * handler constants and sigaction layout below. */
#define signal libc_header_signal
#include <signal.h>
#undef signal
#include <stdint.h>
#include <unistd.h>

static const uint16_t *query_errors, *restore_errors;
static unsigned slot, interrupts, flags, disposition, marked, signaled;
static int thread_errno, unread_errno;

size_t caller_script(const uint16_t *queries, const uint16_t *restores, unsigned interruptions,
                     unsigned fd_flags, unsigned handler) {
    __CPROVER_assert((slot == 0 || slot == 4) && !unread_errno,
                     "begin the next capture after finishing the previous one");
    slot = marked = signaled = 0;
    query_errors = queries;
    restore_errors = restores;
    interrupts = interruptions;
    flags = fd_flags;
    disposition = handler;
    return sizeof(struct sigaction);
}

static int result(int error, int success) {
    __CPROVER_assert(!unread_errno, "read the previous failure's errno before another call");
    if (error) {
        unread_errno = 1;
        thread_errno = error;
        return -1;
    }
    __CPROVER_havoc_object(&thread_errno);
    return success;
}

int *__errno_location(void) {
    __CPROVER_assert(unread_errno, "read errno exactly once for a failed call");
    unread_errno = 0;
    return &thread_errno;
}

static int query(int success) {
    unsigned bit = 1u << slot;
    if (interrupts & bit) {
        interrupts &= ~bit;
        return result(EINTR, success);
    }
    return result(query_errors[slot++], success);
}

int fcntl(int fd, int command, ...) {
    __CPROVER_assert(slot < 3 && fd == (int)slot && command == F_GETFD,
                     "query the descriptor flags for the next standard slot");
    return query(flags & (1u << slot) ? FD_CLOEXEC : 0);
}

int caller_descriptor_control(int fd, int command, int new_flags) {
    if (command == F_GETFD) {
        __CPROVER_assert(new_flags == 0, "use an empty word for the descriptor query");
        return fcntl(fd, command, new_flags);
    }
    __CPROVER_assert(command == F_SETFD, "set only the descriptor flags");
    __CPROVER_assert(slot == 4 && !signaled && 0 <= fd && fd < 3,
                     "set the flags of a standard slot before SIGPIPE restoration");
    __CPROVER_assert(new_flags == FD_CLOEXEC, "defer slot closure until exec");
    unsigned bit = 1u << fd;
    __CPROVER_assert(marked < bit, "attempt each mark once, in strictly increasing slot order");
    marked |= bit;
    return result(restore_errors[fd], 0);
}

typedef void (*handler_t)(int);
static void handler(int sig) { (void)sig; }
static handler_t previous(void) {
    return disposition == 0 ? SIG_DFL : disposition == 1 ? SIG_IGN : handler;
}

int sigaction(int sig, const struct sigaction *action, struct sigaction *old) {
    __CPROVER_assert(slot == 3 && sig == SIGPIPE && !action && __CPROVER_w_ok(old, sizeof *old),
                     "query SIGPIPE with writable output and no new disposition");
    int rc = query(0);
    if (rc == 0) {
        __CPROVER_havoc_object(old);
        old->sa_handler = previous();
    }
    return rc;
}

uintptr_t signal(int sig, uintptr_t action) {
    _Static_assert(sizeof(handler_t) == sizeof(uintptr_t), "handler and Rust's usize match in size");
    __CPROVER_assert((uintptr_t)SIG_ERR == UINTPTR_MAX, "SIG_ERR is all ones in the integer ABI");
    __CPROVER_assert(slot == 4 && !signaled && sig == SIGPIPE && action == (uintptr_t)SIG_IGN,
                     "request SIG_IGN for SIGPIPE once");
    signaled = 1;
    return result(restore_errors[3], 0) < 0 ? (uintptr_t)SIG_ERR : (uintptr_t)previous();
}

unsigned caller_effects(void) {
    __CPROVER_assert(slot == 4 && !unread_errno, "finish all capture probes and consume the final errno");
    return marked | (signaled << 3);
}
