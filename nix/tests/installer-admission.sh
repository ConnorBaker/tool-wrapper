# Extract the patched Bash parser and evaluator for the two shipping
# file-test clauses. Word expansion supplies the value of one quoted variable.
set -euo pipefail
bash_src=$1
hook=$2
harness=$3
(
  cd "$bash_src"
  sha256sum --check --strict <<'HASHES'
fa588387ffcf7347c95e9ea119f479cf3769a2fd7df84950eb605ee9cde645e1  test.c
5b7da1b3c61225fdf726929ffbc4f89f7068cbe83d2060b6ad1509c2feb9a032  execute_cmd.c
076a16d00c5b065137b3d2730d2b94a1f6c89a1bbb5d2f4bd72d31e00947e27f  parse.y
28ac7f8ea09e23a80e316339845d398511555539e176c994a14e96cfa4dd5ff1  make_cmd.c
e74417efcb72d73d5454e72652c68bc0d22c2268a46a1dfa0c6cc3734e770f5c  lib/sh/eaccess.c
HASHES
) >&2
(
  cd "$bash_src"
  # Ordinary pathname projection. Only the first eight bytes determine whether
  # Bash selects its special /dev/fd or /dev/std handling.
  sed -n '61,66p' lib/sh/eaccess.c
  echo '{ forbidden(); return 0; }'
  sed -n '73,75p;79,90p' lib/sh/eaccess.c
  echo 'forbidden(); }'
  sed -n '129,130p;193,199p;203p;211p;235p' lib/sh/eaccess.c
  sed -n '413,427p' make_cmd.c
  sed -n '759,777p' test.c
  sed -n '5037,5063p;5079,5090p' parse.y
  echo 'if (false) forbidden();'
  sed -n '5117,5133p;5147,5148p' parse.y
  echo 'else forbidden();'
  sed -n '/^  return (term);$/,+1p' parse.y
  sed -n '537,539p;541p;546,550p;558,559p;576,585p;613,620p' test.c
  echo '} forbidden(); return 0; }'
  sed -n '884,887p;894,897p' test.c
  sed -n '3974,3978p;3983p;3993,4008p;4019p;4022,4023p;4030p' execute_cmd.c
  echo '} else forbidden();'
  sed -n '4125,4129p' execute_cmd.c
  sed -n '3861,3866p;3868p;3871,3872p;3878,3882p;3887,3889p' execute_cmd.c
) > admission.inc
# The lexer boundary admits only !, ||, these unary operators, and quoted
# single-variable words. Bash's own cond_or/cond_term constructs the tree.
python3 - "$hook" > admission-tokens.inc <<'PY'
import re, sys
from pathlib import Path
clauses = re.findall(r'^    if \[\[ (.+) \]\]; then$', Path(sys.argv[1]).read_text(), re.M)
assert len(clauses) == 2
for i, clause in enumerate(clauses):
    tokens = []
    for word in clause.split(" "):
        if word in ("!", "||"):
            tokens.append("{"+{"!": "BANG", "||": "OR_OR"}[word]+", 0}")
        elif re.fullmatch(r"-[fxeL]", word):
            tokens.append('{WORD, {"'+word+'"}}')
        else:
            path = re.fullmatch(r'"\$(program|wrapper|vendor)"', word)
            assert path, word
            tokens.append('{WORD, {'+path[1]+'}}')
    print(f"static struct token clause{i}[] = {{" + ", ".join(tokens) + ", {END, 0}};")
PY
cp "$harness" installer-admission.c
cbmc installer-admission.c --function main --unwind 16 --unwinding-assertions --bounds-check --pointer-check
