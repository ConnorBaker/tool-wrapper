# The FTS interface supplies the single operand's observed root entry or an
# enumeration error. Normal non-directory entries may have failed metadata.
set -euo pipefail
tar -xJf "$1" coreutils-9.12/src/{rm.c,remove.c,remove.h}
(
  cd coreutils-9.12/src
  sha256sum --check --strict <<'HASHES'
eee2565550d7e979bc731097df2586c50503a4054fca9a3041a88228ece35fc1  remove.c
6457866b92f80c01929361938639b62228c528a06a6bfed1cc9d18661b1f8a29  remove.h
5dfec16626dbb975fc5c8df0c75a73a3ebb2e7bcba8b9e2f44a4de45b7fe856a  rm.c
HASHES
) >&2
# The parser in installer-proof.py associates each cleanup with its triggering
# failure. Both shell sites must project an arbitrary cleanup reply to return 1.
for name in staged vendor; do
  grep -FA1 "        rm -f -- \"\$$name\" || :" "$2" | grep -Fxq '        return 1'
done
(
  cd coreutils-9.12/src
  sed -n '78,100p' remove.h
  sed -n '188,192p;206,210p' remove.c
  echo 'forbidden(); return RM_ERROR; }'
  sed -n '329,361p;390,433p;441,447p;544,552p;567,573p' remove.c
  echo 'default: forbidden(); return RM_ERROR; }}'
  sed -n '600,645p' remove.c
  echo 'static int installed_rm(int argc, char **argv) { struct rm_options x = {0}; int optind = 3; bool prompt_once;'
  sed -n '263,265p;375,376p;393,396p' rm.c
) > cleanup.inc
(
  cd "$4"
  sha256sum --check --strict <<'HASHES'
bf1f441b65be74d6fa63c552368c9f39c8b30a069d58431c64f7102d0eca3596  builtins/return.def
979a0c3d1a77d4b33a9e27a68992f584d1b3ca6e6754c3d052ac30bec45e186d  builtins/common.c
0e1ddd24cfe7e9eda3b37a0331ab6043e90d315a420051068a4f478d18b08d6e  builtins/colon.def
HASHES
) >&2
(
  cd "$4"
  sed -n '63,67p' builtins/colon.def
  sed -n '518,528p' builtins/common.c
  echo '{ return last_command_exit_value; }'
  sed -n '547,557p' builtins/common.c
  echo 'static int installed_return(WORD_LIST *list) { int return_catch_value;'
  sed -n '61p' builtins/return.def
  echo 'return return_catch_value; }'
  echo 'static int cleanup_or_colon(COMMAND *command) { int exec_result; COMMAND *second;'
  sed -n '2946p;2951,2955p;2958p;2962,2963p;2973,2974p' execute_cmd.c
) > cleanup-status.inc
cp "$3" installer-cleanup.c
cbmc installer-cleanup.c --function main --unwind 4 --bounds-check --pointer-check --unwinding-assertions
