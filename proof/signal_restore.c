/* Isolated model for one returning setup and restoration on one thread.
 * A symbolic byte position compares complete opaque sets without relying on
 * their bit layout. Struct padding is outside the sigaction field contract. */
#include <signal.h>
#include <stdint.h>

static const uint16_t *errors;
static size_t index_byte;
static unsigned calls;
static unsigned char watched_byte, empty_byte, saved_mask_byte, handlers;
static struct sigaction saved_action;
static int thread_errno, pending_errno;

static void fill(sigset_t *set) {
    sigset_t fresh;
    __CPROVER_havoc_object(&fresh);
    *set = fresh;
}

static unsigned char observed(const sigset_t *set) {
    return ((const unsigned char *)set)[index_byte];
}

size_t setup_script(sigset_t *watched, const uint16_t *outcomes, size_t set_size, size_t witness, unsigned char choices) {
    __CPROVER_assert(set_size == sizeof(sigset_t), "use the target signal set size");
    errors = outcomes;
    index_byte = witness;
    handlers = choices;
    fill(watched);
    watched_byte = observed(watched);
    return sizeof(struct sigaction);
}

static void expect(unsigned step) {
    __CPROVER_assert(!pending_errno && calls == step, "signal operations follow the required order");
    ++calls;
}

static int result(unsigned index) {
    pending_errno = errors[index];
    if (!pending_errno) {
        __CPROVER_havoc_object(&thread_errno);
        return 0;
    }
    thread_errno = pending_errno;
    return -1;
}

int *__errno_location(void) {
    __CPROVER_assert(pending_errno != 0, "sample errno only after a failed call");
    pending_errno = 0;
    return &thread_errno;
}

unsigned setup_calls(void) {
    __CPROVER_assert(!pending_errno, "the last failed call's errno was sampled");
    return calls;
}

int sigprocmask(int how, const sigset_t *set, sigset_t *old) {
    if (calls == 0) {
        expect(0);
        __CPROVER_assert(how == SIG_BLOCK && old && set != old, "block using disjoint input and saved-mask storage");
        __CPROVER_assert(observed(set) == watched_byte, "block the supplied watched set");
        fill(old);
        saved_mask_byte = observed(old);
        return result(0);
    }
    expect(errors[1] ? 3 : 4);
    __CPROVER_assert(!errors[0] && how == SIG_SETMASK && !old, "restore the mask using SIG_SETMASK");
    __CPROVER_assert(observed(set) == saved_mask_byte, "restore the mask returned by the block call");
    return result(3);
}

int sigemptyset(sigset_t *set) {
    expect(1);
    __CPROVER_assert(!errors[0], "prepare the default action only after blocking");
    fill(set);
    empty_byte = observed(set);
    return 0;
}

static void handler(int sig) { (void)sig; }
static void info_handler(int sig, siginfo_t *info, void *context) { (void)sig; (void)info; (void)context; }
static void restorer(void) {}

int sigaction(int sig, const struct sigaction *action, struct sigaction *old) {
    __CPROVER_assert(sig == SIGCHLD, "target SIGCHLD");
    if (calls == 2) {
        expect(2);
        __CPROVER_assert(old && old != action, "supply separate saved-action storage");
        __CPROVER_assert(action->sa_handler == SIG_DFL && !action->sa_flags && !action->sa_restorer,
                         "install the default child disposition and zero flags");
        __CPROVER_assert(observed(&action->sa_mask) == empty_byte, "install the empty action mask");
        int flags;
        __CPROVER_havoc_object(&flags);
        saved_action.sa_flags = flags;
        fill(&saved_action.sa_mask);
        switch (handlers & 3) {
        case 0: saved_action.sa_handler = SIG_DFL; break;
        case 1: saved_action.sa_handler = SIG_IGN; break;
        default:
            if (flags & SA_SIGINFO) saved_action.sa_sigaction = info_handler;
            else saved_action.sa_handler = handler;
        }
        saved_action.sa_restorer = (handlers & 4) ? restorer : 0;
        *old = saved_action;
        return result(1);
    }
    expect(3);
    __CPROVER_assert(!errors[1] && !old, "restore the action only after successful setup");
    if ((handlers & 3) >= 2 && (saved_action.sa_flags & SA_SIGINFO))
        __CPROVER_assert(action->sa_sigaction == saved_action.sa_sigaction, "restore the saved SA_SIGINFO handler");
    else
        __CPROVER_assert(action->sa_handler == saved_action.sa_handler, "restore the saved signal handler");
    __CPROVER_assert(action->sa_flags == saved_action.sa_flags && action->sa_restorer == saved_action.sa_restorer,
                     "restore the saved flags and restorer");
    __CPROVER_assert(observed(&action->sa_mask) == observed(&saved_action.sa_mask), "restore the saved action mask");
    return result(2);
}
