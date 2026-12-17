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

    # A dangling hidden symlink fails preflight before any temporary file.
    (
        mkdir metadata
        cd metadata
        ln -s -- "$vendor_executable" program
        ln -s -- missing .program-wrapped
        mktemp() { touch allocation-attempted; return 75; }
        status=0
        installAdjacentWrapper program "$wrapper" 2>diagnostic || status=$?
        test "$status" -eq 1
        printf '%s\n' 'installAdjacentWrapper: ./.program-wrapped already exists' | cmp - diagnostic
        test "$(readlink -- .program-wrapped)" = missing
        command unlink -- .program-wrapped
        installAdjacentWrapper program ./missing 2>diagnostic && exit 1
        printf '%s\n' 'installAdjacentWrapper: expected executables at ./program and ./missing' | cmp - diagnostic
        test ! -e allocation-attempted
    )

    # A named input "-" is a file, including during the byte comparison.
    (
        mkdir dash
        cd dash
        cp -- "$wrapper" ./-
        ln -s -- "$vendor_executable" program
        installAdjacentWrapper program - </dev/null
        cmp -s -- ./- program
    )

    # Coreutils 9.12 may diagnose a hole-creation failure but still report a
    # successful copy. Only the uncommitted private entry may receive its data.
    (
        mkdir sparse
        cd sparse
        truncate -s 2097152 payload
        printf data >>payload
        chmod 0755 payload
        ln -s -- "$vendor_executable" program
        install() {
            local status=0
            strace -qq -o transfer -e trace=lseek,ioctl -e inject=lseek:error=EINVAL \
                -e inject=ioctl:error=EOPNOTSUPP "$(type -P install)" "$@" || status=$?
            printf '%s' "$status" > copy-status
            return "$status"
        }
        status=0
        installAdjacentWrapper program ./payload || status=$?
        test "$status" -eq 1
        test "$(cat copy-status)" = 0
        test "$(readlink program)" = "$vendor_executable"
        [[ ! -e .program-wrapped && ! -L .program-wrapped ]]
        private=(.tool-wrapper.*)
        test "${#private[@]}" -eq 0
    )

    # A failed copy can leave data at the private name. Even when cleanup
    # fails, the original inode stays public and comparison is never reached.
    (
        mkdir partial-copy
        cd partial-copy
        cp -- "$vendor_executable" program
        ln -- program original
        head -c 4194304 /dev/zero | tr '\000' x >payload
        chmod 0755 payload
        install() {
            strace -qq -yy -s 32 -o transfer -e trace=ioctl,copy_file_range,write \
                -e inject=ioctl:error=EOPNOTSUPP -e inject=copy_file_range:error=ENOSYS \
                -e inject=write:error=ENOSPC:when=2 "$(type -P install)" "$@"
        }
        rm() {
            strace -qq -o cleanup -e trace=unlinkat -e inject=unlinkat:error=EACCES \
                "$(type -P rm)" "$@"
        }
        cmp() { : > compared; command cmp "$@"; }
        status=0
        installAdjacentWrapper program ./payload || status=$?
        test "$status" -eq 1
        test program -ef original
        [[ ! -e .program-wrapped && ! -L .program-wrapped && ! -e compared ]]
        private=(.tool-wrapper.*)
        test "${#private[@]}" -eq 1
        size=$(stat -c %s -- "${private[0]}")
        test "$size" -gt 0
        test "$size" -lt "$(stat -c %s -- payload)"
        command cmp -n "$size" -- payload "${private[0]}"
        grep -Eq 'write\([^>]*\.tool-wrapper\..*ENOSPC.*INJECTED' transfer
        grep -Eq 'unlinkat\(.*\.tool-wrapper\..*EACCES.*INJECTED' cleanup
    )

    # Observe the Linux operations of an unmodified invocation, including
    # what was synced and which two names participated in the atomic change.
    mkdir traced
    (
        cd traced
        cp -- "$vendor_executable" program
        umask 077
        strace -f -qq -yy -s 1024 -e trace=fsync,link,linkat,unlink,unlinkat,rename,renameat,renameat2 -o calls \
            bash -eu -c 'installAdjacentWrapper program "$1"' bash "$wrapper"
        awk '
            / = 0$/ && /fsync\(/ { events[++n] = /\/\.tool-wrapper\./ ? "shim" : /\/traced>/ ? "directory" : "unexpected" }
            / = 0$/ && /linkat\(AT_FDCWD[^,]*, "\.\/\.tool-wrapper\.[^"]+", AT_FDCWD[^,]*, "\.\/\.program-wrapped", 0\)/ { events[++n] = "reserve" }
            n >= 2 && / = 0$/ && /unlink(at)?\(/ && /\.tool-wrapper\./ { events[++n] = "release" }
            / = 0$/ && /rename(at2?)?\(/ {
                if (/"\.\/\.program-wrapped", AT_FDCWD[^,]*, "\.\/program", RENAME_EXCHANGE/) events[++n] = "exchange"
                else events[++n] = "unexpected"
            }
            END { exit !(n == 6 && events[1] == "shim" && events[2] == "reserve" && events[3] == "release" &&
                events[4] == "directory" && events[5] == "exchange" && events[6] == "directory") }
        ' calls || { cat calls >&2; exit 1; }
        cmp -- "$wrapper" program
        test "$(stat -c %a -- program)" = 755
        cmp -- "$vendor_executable" .program-wrapped
    )

    # Deny the actual kernel exchange after the hard-link claim.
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
    for fault in short-allocation failed-allocation-output copy corrupt compare-read compare-close \
        file-sync collision release-private absent-private before-exchange cleanup final-sync \
        kill-copy kill-reserve kill-before-exchange kill-exchange lost-allocation lost-copy \
        lost-file-sync lost-reserve lost-release lost-before-exchange lost-exchange lost-final-sync; do (
        mkdir -- "$fault"
        cd -- "$fault"
        ln -s -- "$vendor_executable" program
        export fault wrapper
        mktemp() {
            if [[ $fault == failed-allocation-output ]]; then command mktemp "$@" >/dev/full; return; fi
            if [[ $fault == short-allocation ]]; then
                local name
                name=$(command mktemp "$@") || return
                printf '%s' "${name%?}"
                return
            fi
            command mktemp "$@" || return
            if [[ $fault == lost-allocation ]]; then kill -KILL "$BASHPID"; fi
        }
        after_call() {
            local phase=$1
            shift
            if [[ $fault == lost-$phase ]]; then
                (command "$@" && printf '%s\n' "$phase" > completed && kill -KILL "$BASHPID")
                return
            fi
            command "$@" || return
            if [[ $fault == kill-$phase ]]; then
                printf '%s\n' "$phase" > completed
                kill -KILL "$BASHPID"
            fi
        }
        install() {
            if [[ $fault == copy ]]; then return 9; fi
            after_call copy install "$@" || return
            if [[ $fault == corrupt ]]; then
                printf '%s\n' "${!#}" > corrupt-stage
                printf '\0' | dd of="${!#}" conv=notrunc status=none
            fi
        }
        ln() {
            if [[ $fault == collision ]]; then command ln -s -- competing .program-wrapped; fi
            after_call reserve ln "$@"
        }
        cmp() {
            if [[ $fault == corrupt && $1 == -s ]]; then
                [[ $# == 4 && $2 == -- && $3 == "$wrapper" && $4 == "$(cat corrupt-stage)" ]] || return 99
                test "$(stat -c %s -- "$3")" = "$(stat -c %s -- "$4")" || return 99
                local result=0
                command cmp "$@" || result=$?
                printf '%s' "$result" > compare-status
                return "$result"
            fi
            if [[ $fault == compare-* && $1 == -s ]]; then
                local op=${fault#compare-} result=0
                strace -qq -o comparison -P "$3" -e trace="$op" -e inject="$op":error=EIO \
                    "$(type -P cmp)" "$@" || result=$?
                printf '%s' "$result" > compare-status
                return "$result"
            fi
            command cmp "$@"
        }
        mv() { after_call exchange mv "$@"; }
        sync() {
            local phase=before-exchange
            if [[ ${!#} == ./.tool-wrapper.* ]]; then
                phase=file-sync
            elif [[ ! -L program ]]; then
                phase=final-sync
            fi
            case "$fault:$phase" in
                file-sync:file-sync) return 18 ;;
                before-exchange:before-exchange|cleanup:before-exchange) return 19 ;;
                final-sync:final-sync) return 20 ;;
            esac
            after_call "$phase" sync "$@"
        }
        unlink() {
            if [[ $fault == release-private ]]; then return 18; fi
            if [[ $fault == absent-private ]]; then command unlink -- "${!#}"; fi
            after_call release unlink "$@"
        }
        rm() {
            if [[ $fault == cleanup && ${!#} == ./.program-wrapped ]]; then return 17; fi
            command rm "$@"
        }
        export -f mktemp install cmp ln mv sync unlink rm after_call
        status=0
        bash -eu -c 'installAdjacentWrapper program "$1"' bash "$wrapper" || status=$?
        case $fault in
            kill-*|lost-allocation|lost-final-sync) test "$status" -eq 137 ;;
            final-sync) test "$status" -eq 20 ;;
            *) test "$status" -eq 1 ;;
        esac
        case $fault in
            lost-allocation) ;;
            kill-*|lost-*) test "$(cat completed)" = "${fault#*-}" ;;
        esac

        if [[ $fault == corrupt ]]; then
            test "$(cat compare-status)" = 1
        elif [[ $fault == compare-* ]]; then
            test "$(cat compare-status)" = 2
            grep -q 'INJECTED' comparison
        fi
        if [[ $fault == *final-sync || $fault == kill-exchange || $fault == lost-exchange ]]; then
            cmp -- "$wrapper" program
            test "$(readlink -- .program-wrapped)" = "$vendor_executable"
        else
            test "$(readlink -- program)" = "$vendor_executable"
            case $fault in
                collision) test "$(readlink -- .program-wrapped)" = competing ;;
                cleanup|kill-reserve|lost-reserve|kill-before-exchange) cmp -- "$wrapper" .program-wrapped ;;
                *) [[ ! -e .program-wrapped && ! -L .program-wrapped ]] ;;
            esac
        fi
        staged=(.tool-wrapper.*)
        if [[ $fault == kill-copy || $fault == kill-reserve || $fault == release-private ]]; then
            test "${#staged[@]}" -eq 1
            cmp -- "$wrapper" "${staged[0]}"
            if [[ $fault == kill-reserve ]]; then test "${staged[0]}" -ef .program-wrapped; fi
        elif [[ $fault == lost-allocation || $fault == short-allocation ]]; then
            test "${#staged[@]}" -eq 1
            [[ -f ${staged[0]} && ! -s ${staged[0]} ]]
        else
            test "${#staged[@]}" -eq 0
        fi
    ); done
)
