// The observations are independent of the evaluator. Successful Linux mode
// words and all errors are represented. An inaccessible name may still exist.
#define _GNU_SOURCE
#include <assert.h>
#include <errno.h>
#include <fcntl.h>
#include <string.h>
#include <stdbool.h>
#include <stdlib.h>
#include <sys/stat.h>
#include <unistd.h>

enum { WORD, END, BANG, OR_OR, AND_AND, COND_TERM, COND_UNARY, COND_EXPR, COND_OR, COND_AND };
enum { EXECUTION_SUCCESS = 0, EXECUTION_FAILURE = 1, CMD_INVERT_RETURN = 4 };
typedef struct { char *word; } WORD_DESC;
typedef struct cond_com {
  int type, flags, line;
  WORD_DESC *op;
  struct cond_com *left, *right;
} COND_COM;
struct token { int kind; WORD_DESC value; };
static char program[9], wrapper[9], vendor[9];
#include "admission-tokens.inc"
static struct token *tokens;
static size_t pos, count;
static struct { WORD_DESC *word; } yylval;
static int cond_token, line_number;
static void forbidden(void) { __CPROVER_assert(0, "only installer condition syntax and operations"); }
static int read_token(int ignored) {
  assert(pos < count);
  yylval.word = &tokens[pos].value;
  return cond_token = tokens[pos++].kind;
}
#define READ 0
#define cond_skip_newlines() read_token(READ)
#define dispose_word(w) ((void)0)
static COND_COM *cond_and(void), *cond_term(void);
static COND_COM nodes[16];
static unsigned used;
static void *xmalloc(size_t size) {
  assert(size == sizeof(COND_COM) && used < 16);
  return &nodes[used++];
}

enum { FOLLOW, ACCESS, LINK };
static const int expected_kind[] = {FOLLOW, ACCESS, FOLLOW, ACCESS, FOLLOW, LINK};
static char *const expected_path[] = {program, program, wrapper, wrapper, vendor, vendor};
static struct observation { bool ok; mode_t mode; } replies[6];
static unsigned calls;
static int observe(int kind, const char *name, struct stat *st) {
  assert(calls < 6 && kind == expected_kind[calls] && name == expected_path[calls]);
  struct observation r = replies[calls++];
  if (st) st->st_mode = r.mode;
  return r.ok ? 0 : -1;
}
#define stat(p,st) observe(FOLLOW,p,st)
#define faccessat(fd,p,m,f) (assert((fd) == AT_FDCWD && (m) == X_OK && (f) == AT_EACCESS), observe(ACCESS,p,NULL))
#define sh_stataccess(...) (forbidden(), -1)
#define STREQN(a,b,n) (strncmp(a,b,n) == 0)
#define lstat(p,st) observe(LINK,p,st)
#define HAVE_LSTAT 1
#define FALSE 0
#define cond_expand_word(op,flags) ((op)->word)
#define varop 0
#define varflag 0
#define nullstr ""
#define binary_test(...) (forbidden(),0)
typedef struct { COND_COM *condition; int selected; } COMMAND;
typedef struct { COMMAND *test, *true_case, *false_case; } IF_COM;
static int execute_cond_node(COND_COM *);
static int execute_command(COMMAND *cmd) {
  return cmd->condition ? execute_cond_node(cmd->condition) : cmd->selected;
}
#define QUIT ((void)0)
#include "admission.inc"

static int run(struct token *clause, size_t size) {
  pos = used = 0;
  count = size;
  tokens = clause;
  COND_COM *condition = cond_or();
  assert(cond_token == END && pos == size);
  COMMAND test = {.condition = condition}, reject = {.selected = 1}, proceed = {.selected = 0};
  IF_COM command = {&test, &reject, &proceed};
  return execute_if_command(&command);
}

// The suffix of an ordinary name is opaque to Bash on these paths. Model
// every inspected prefix and use the original operand identity at the leaf.
static void ordinary(char (*path)[9]) {
  __CPROVER_havoc_object(path);
  (*path)[8] = 0;
  __CPROVER_assume((*path)[0] && strncmp(*path, "/dev/fd/", 8) != 0 && strncmp(*path, "/dev/std", 8) != 0);
}

int main(void) {
  ordinary(&program);
  ordinary(&wrapper);
  ordinary(&vendor);
  __CPROVER_havoc_object(&replies);
  bool expected[4];
  for (int i = 0; i < 4; i++) {
    mode_t type = replies[i].mode & S_IFMT;
    expected[i] = replies[i].ok && (i % 2 || type == S_IFREG || type == 0);
  }
  unsigned first = 0;
  while (first < 4 && expected[first]) ++first;
  assert((run(clause0, sizeof(clause0)/sizeof(*clause0)) == 1) == (first < 4));
  assert(calls == (first == 4 ? 4 : first + 1));
  if (first == 4) {
    bool occupied = replies[4].ok || (replies[5].ok && S_ISLNK(replies[5].mode));
    assert((run(clause1, sizeof(clause1)/sizeof(*clause1)) == 1) == occupied);
    assert(calls == (replies[4].ok ? 5 : 6));
  }
}
