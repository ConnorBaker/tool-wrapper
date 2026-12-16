#!/usr/bin/env bash
set -euo pipefail

tests=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/tests" && pwd)
wrapper=$SHIM
headers=$(readelf -lW -dW "$wrapper")
if grep -Eq '^[[:space:]]+INTERP[[:space:]]|\(NEEDED\)' <<< "$headers"; then
  echo "Expected a static executable: $wrapper" >&2
  exit 1
fi
"$PROBES"/bin/linked-startup "$wrapper" "$SHIM_SYMBOLS"
"$PROBES"/bin/contracts path-coordinates unused
"$MUSL_PROBES"/bin/contracts path-coordinates unused
for utility in mktemp install sync ln unlink rm mv; do
  test "$(type -t "$utility")" = file
  test "$(type -P "$utility")" = "$COREUTILS/bin/$utility"
done
test "$(type -t cmp)" = file
test "$(type -P cmp)" = "$DIFFUTILS/bin/cmp"
cmp -- "$INSTALLED_HOOK" "$HOOK_SOURCE"
(
  source "$INSTALLED_HOOK"
  source "$tests/install-adjacent-wrapper.sh" "$wrapper" "$RUNTIME_SHELL"
)
python3 -E "$tests/supervision.py" "$PROBES"/bin/supervise "$RUNTIME_SHELL" "$wrapper" "$PROBES"/bin/contracts "$PROBES"/bin/launcher-entry
python3 -E "$tests/process_lifecycle.py" "$PROBES"/bin/contracts "$MUSL_PROBES"/bin/contracts
python3 -E "$tests/credential_setup.py" "$PROBES"/bin/contracts
python3 -E "$tests/descriptor_effects.py" "$PROBES"/bin/contracts
python3 -E "$tests/startup_hooks.py" "$wrapper" "$PROBES"/bin/contracts
python3 -E "$tests/inherited-environment.py" check "$wrapper" "$COREUTILS/bin/env" "$PROBES"/bin/contracts
python3 -E "$tests/exec-lookup.py" "$PROBES"/bin/contracts "$MUSL_PROBES"/bin/contracts "$RUNTIME_SHELL"
python3 -E "$tests/response.py" "$PROBES"/bin/rewrite-ar "$ARCHIVER"
python3 -E "$tests/producer_effects.py" "$PROBES"/bin/normalize-ar "$PROBES"/bin/publish-output "$PROBES"/bin/contracts
python3 -E "$tests/clang_config.py" "$PROBES"/bin/rewrite-clang-config "$CLANG"
"$PROBES"/bin/contracts 2>&-
