#!/usr/bin/env bash
tests=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/tests" && pwd)
wrapper=$SHIM
installedHook=$INSTALLED_HOOK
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
cmp -- "$installedHook" "$HOOK_SOURCE"
test "$(declare -f installAdjacentWrapper)" = "$(source "$installedHook"; declare -f installAdjacentWrapper)"
python3 "$tests/installer-proof.py" "$installedHook"
source "$tests/install-adjacent-wrapper.sh" "$wrapper" "$RUNTIME_SHELL"
python3 "$tests/supervision.py" "$PROBES"/bin/supervise "$RUNTIME_SHELL" "$wrapper" "$PROBES"/bin/contracts "$PROBES"/bin/launcher-entry
python3 "$tests/process_lifecycle.py" "$PROBES"/bin/contracts "$MUSL_PROBES"/bin/contracts
python3 "$tests/credential_setup.py" "$PROBES"/bin/contracts
python3 "$tests/descriptor_effects.py" "$PROBES"/bin/contracts
python3 "$tests/startup_hooks.py" "$wrapper" "$PROBES"/bin/contracts
python3 "$tests/inherited-environment.py" check "$wrapper" "$COREUTILS/bin/env" "$PROBES"/bin/contracts
python3 "$tests/exec-lookup.py" "$PROBES"/bin/contracts "$MUSL_PROBES"/bin/contracts "$RUNTIME_SHELL"
python3 "$tests/response.py" "$PROBES"/bin/rewrite-ar "$ARCHIVER"
python3 "$tests/producer_effects.py" "$PROBES"/bin/normalize-ar "$PROBES"/bin/publish-output "$PROBES"/bin/contracts
python3 "$tests/clang_config.py" "$PROBES"/bin/rewrite-clang-config "$CLANG"
"$PROBES"/bin/contracts 2>&-
