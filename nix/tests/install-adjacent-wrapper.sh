# Run with the setup hook already loaded.
(
    set -eu
    wrapper=$1
    vendor_executable=$2
    fixture=$(mktemp -d -- "$TMPDIR/adjacent-wrapper-test.XXXXXXXX")
    trap 'rm -rf -- "$fixture"' EXIT
    cd -- "$fixture"
    shopt -s nullglob
    export -f installAdjacentWrapper

    program=$'probe with spaces\n'
    ln -s -- "$vendor_executable" "$program"
    installAdjacentWrapper "$program" "$wrapper"
    script='IFS= read -r line && printf "%s\n" "$line"'
    test "$(printf '%s\n' 'passed through' | "./$program" -c "$script")" = 'passed through'
    if installAdjacentWrapper "$program" "$wrapper"; then exit 1; fi
    cmp -- "$wrapper" "$program"
    test "$(readlink -- ".$program-wrapped")" = "$vendor_executable"

    # Observe the Linux operations of an unmodified invocation, including
    # what was synced and which two names participated in the atomic change.
    mkdir traced
    (
        cd traced
        cp -- "$vendor_executable" program
        strace -f -qq -yy -s 1024 -e trace=fsync,rename,renameat,renameat2 -o calls \
            bash -eu -c 'installAdjacentWrapper program "$1"' bash "$wrapper"
        awk '
            / = 0$/ && /fsync\(/ { events[++n] = /\/\.tool-wrapper\./ ? "shim" : /\/traced>/ ? "directory" : "unexpected" }
            / = 0$/ && /rename(at2?)?\(/ {
                if (/\.tool-wrapper\./ && /"\.\/\.program-wrapped", RENAME_NOREPLACE/) events[++n] = "reserve"
                else if (/"\.\/\.program-wrapped", AT_FDCWD[^,]*, "\.\/program", RENAME_EXCHANGE/) events[++n] = "exchange"
                else events[++n] = "unexpected"
            }
            END { exit !(n == 5 && events[1] == "shim" && events[2] == "reserve" &&
                events[3] == "directory" && events[4] == "exchange" && events[5] == "directory") }
        ' calls || { cat calls >&2; exit 1; }
        cmp -- "$wrapper" program
        cmp -- "$vendor_executable" .program-wrapped
    )

    # Deny the actual kernel exchange in Coreutils. Each mv runs in a new
    # process, so intercept the exchange invocation after its reservation.
    (
        mkdir unsupported
        cd unsupported
        ln -s -- "$vendor_executable" program
        mv() {
            if [[ $2 == --exchange ]]; then
                strace -qq -e inject=renameat2:error=EOPNOTSUPP -o denied "$(type -P mv)" "$@"
            else
                command mv "$@"
            fi
        }
        if installAdjacentWrapper program "$wrapper"; then exit 1; fi
        grep -Eq 'RENAME_EXCHANGE.*EOPNOTSUPP.*INJECTED' denied
        test "$(readlink -- program)" = "$vendor_executable"
        cmp -- "$wrapper" .program-wrapped
    )

    # Failure or SIGKILL at each boundary leaves the public name executable.
    # A failed final directory sync reports failure with the installed pair visible.
    for fault in copy file-sync collision before-exchange cleanup final-sync \
        kill-copy kill-reserve kill-exchange lost-allocation lost-reserve lost-exchange lost-final-sync; do (
        mkdir -- "$fault"
        cd -- "$fault"
        ln -s -- "$vendor_executable" program
        export fault
        mktemp() {
            command mktemp "$@" || return
            if [[ $fault == lost-allocation ]]; then kill -KILL "$BASHPID"; fi
        }
        install() {
            if [[ $fault == copy ]]; then return 9; fi
            command install "$@" || return
            if [[ $fault == kill-copy ]]; then kill -KILL "$BASHPID"; fi
        }
        mv() {
            local phase=exchange
            if [[ ${@: -2:1} == ./.tool-wrapper.* ]]; then
                phase=reserve
                if [[ $fault == collision ]]; then ln -s -- competing .program-wrapped; fi
            fi
            # The subprocess can commit even when the installer receives failure.
            if [[ $fault == lost-$phase ]]; then
                (command mv "$@" && kill -KILL "$BASHPID")
                return
            fi
            command mv "$@" || return
            if [[ $fault == kill-$phase ]]; then kill -KILL "$BASHPID"; fi
        }
        sync() {
            case "$fault" in
                file-sync) [[ ${!#} != ./.tool-wrapper.* ]] || return 18 ;;
                before-exchange|cleanup) [[ ${!#} != . ]] || return 19 ;;
                final-sync) [[ -L program || ${!#} != . ]] || return 20 ;;
            esac
            if [[ $fault == lost-final-sync && ${!#} == . && ! -L program ]]; then
                (command sync "$@" && kill -KILL "$BASHPID")
                return
            fi
            command sync "$@"
        }
        rm() {
            if [[ $fault == cleanup ]]; then return 17; fi
            command rm "$@"
        }
        export -f mktemp install mv sync rm
        status=0
        bash -eu -c 'installAdjacentWrapper program "$1"' bash "$wrapper" || status=$?
        case $fault in
            kill-*|lost-allocation|lost-final-sync) test "$status" -eq 137 ;;
            final-sync) test "$status" -eq 20 ;;
            *) test "$status" -eq 1 ;;
        esac

        if [[ $fault == *final-sync || $fault == kill-exchange || $fault == lost-exchange ]]; then
            cmp -- "$wrapper" program
            test "$(readlink -- .program-wrapped)" = "$vendor_executable"
        else
            test "$(readlink -- program)" = "$vendor_executable"
            case $fault in
                collision) test "$(readlink -- .program-wrapped)" = competing ;;
                cleanup|kill-reserve|lost-reserve) cmp -- "$wrapper" .program-wrapped ;;
                *) [[ ! -e .program-wrapped && ! -L .program-wrapped ]] ;;
            esac
        fi
        staged=(.tool-wrapper.*)
        if [[ $fault == kill-copy ]]; then
            test "${#staged[@]}" -eq 1
            cmp -- "$wrapper" "${staged[0]}"
        elif [[ $fault == lost-allocation ]]; then
            test "${#staged[@]}" -eq 1
            [[ -f ${staged[0]} && ! -s ${staged[0]} ]]
        else
            test "${#staged[@]}" -eq 0
        fi
    ); done
)
