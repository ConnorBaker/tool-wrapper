#include <signal.h>
#include <errno.h>
#include <stdint.h>
#include <string.h>

static int outcome, origin, failure_errno, thread_errno;
static unsigned calls, errno_reads;

#define BIT(n) (UINT64_C(1) << ((n) - 1))
static const uint64_t expected = BIT(SIGCHLD) | BIT(SIGCONT) | BIT(SIGTSTP) |
    BIT(SIGTTIN) | BIT(SIGTTOU) | BIT(SIGINT) | BIT(SIGQUIT) | BIT(SIGHUP) |
    BIT(SIGTERM) | BIT(SIGUSR1) | BIT(SIGUSR2);

size_t receipt_script(int number, int code, int error, int interrupted, int kernel_origin) {
    __CPROVER_assert(interrupted == EINTR && kernel_origin == SI_KERNEL, "use the target errno and signal-origin constants");
    __CPROVER_assume(number == -1 || (number > 0 && number <= 64 && (expected & BIT(number))));
    outcome = number;
    origin = code;
    failure_errno = error;
    __CPROVER_havoc_object(&thread_errno);
    return sizeof(siginfo_t);
}

unsigned receipt_calls(void) { return calls; }
unsigned receipt_errno_reads(void) { return errno_reads; }

int *__errno_location(void) {
    __CPROVER_assert(calls == 1 && outcome == -1, "read thread errno only after sigwaitinfo failed");
    ++errno_reads;
    return &thread_errno;
}

/* The set representation is private to this model. The supervisor copies it
 * by value between construction and the sigwaitinfo call. */
int sigemptyset(sigset_t *set) {
    memset(set, 0, sizeof *set);
    return 0;
}
int sigaddset(sigset_t *set, int number) {
    __CPROVER_assert(number > 0 && number <= 64, "add a Linux signal");
    uint64_t bits;
    memcpy(&bits, set, sizeof bits);
    bits |= BIT(number);
    memcpy(set, &bits, sizeof bits);
    return 0;
}
int sigwaitinfo(const sigset_t *set, siginfo_t *info) {
    uint64_t bits;
    memcpy(&bits, set, sizeof bits);
    __CPROVER_assert(bits == expected, "wait for the exact watched signal set");
    __CPROVER_assert(__CPROVER_w_ok(info, sizeof *info), "supply full writable siginfo_t storage");
    ++calls;
    __CPROVER_havoc_object(info);
    if (outcome != -1) {
        info->si_signo = outcome;
        info->si_code = origin;
    } else {
        thread_errno = failure_errno;
    }
    return outcome;
}
