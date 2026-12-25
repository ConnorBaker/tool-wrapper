/* Observe calls at the libc ABI. A successful returning raise models a process
 * that survived signal delivery. No kernel signal state is simulated. */
#include <signal.h>

static unsigned calls, outcomes;
static int expected, raise_error;
static size_t witness;
static unsigned char expected_byte;
static const sigset_t *mask;

size_t exit_script(int signal, unsigned char script, int raise_failure,
                   size_t observed_byte) {
    expected = signal;
    outcomes = script;
    raise_error = raise_failure;
    witness = observed_byte;
    return sizeof(sigset_t);
}

unsigned exit_calls(void) { return calls; }

static int result(unsigned step) {
    __CPROVER_assert(calls == step, "signal calls follow the required order");
    ++calls;
    return (outcomes & (1u << step)) ? -1 : 0;
}

typedef void (*handler_t)(int);

static void previous_handler(int sig) { (void)sig; }

handler_t signal(int sig, handler_t handler) {
    __CPROVER_assert(sig == expected && handler == SIG_DFL, "restore the terminating signal to default");
    if (result(0)) return SIG_ERR;
    switch (outcomes >> 5) {
    case 0: return SIG_DFL;
    case 1: return SIG_IGN;
    default: return previous_handler;
    }
}

/* Each returning libc call may leave arbitrary bytes, including on failure.
 * An arbitrary index checks that all bytes survive until the next call. */
static void write_set(sigset_t *set) {
    __CPROVER_havoc_object(set);
    expected_byte = ((const unsigned char *)set)[witness];
}

int sigemptyset(sigset_t *set) {
    __CPROVER_assert(__CPROVER_w_ok(set, sizeof *set), "supply writable storage for the signal set");
    mask = set;
    write_set(set);
    return result(1);
}

int sigaddset(sigset_t *set, int sig) {
    __CPROVER_assert(set == mask && sig == expected, "add only the terminating signal to the same set");
    __CPROVER_assert(((unsigned char *)set)[witness] == expected_byte, "preserve the emptied set until sigaddset");
    write_set(set);
    return result(2);
}

int sigprocmask(int how, const sigset_t *set, sigset_t *old) {
    __CPROVER_assert(!(outcomes & 4), "only apply an admitted signal set");
    __CPROVER_assert(how == SIG_UNBLOCK && set == mask && !old, "unblock the prepared set");
    __CPROVER_assert(((const unsigned char *)set)[witness] == expected_byte, "preserve the prepared set until sigprocmask");
    return result(3);
}

int raise(int sig) {
    __CPROVER_assert(!(outcomes & 4), "only re-raise an admitted signal");
    __CPROVER_assert(sig == expected, "re-raise the terminating signal");
    return result(4) ? raise_error : 0;
}
