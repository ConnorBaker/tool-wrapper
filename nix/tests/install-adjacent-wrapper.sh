# Run with the setup hook already loaded.
(
    set -e
    wrapper=$1
    vendor_executable=$2
    fixture=$(mktemp -d -- "$TMPDIR/adjacent-wrapper-test.XXXXXXXX")
    trap 'rm -rf -- "$fixture"' EXIT
    install_dir="$fixture/"$'path with spaces\n'
    mkdir -- "$install_dir"
    cd -- "$install_dir"

    expect_failure() {
        if installAdjacentWrapper "$program" "$wrapper"; then
            echo "Expected installation of $program to fail" >&2
            exit 1
        fi
    }

    program=$'probe\n'
    ln -s -- "$vendor_executable" "$program"
    installAdjacentWrapper "$program" "$wrapper"
    script='IFS= read -r line && printf "%s\n" "$line"'
    test "$(printf '%s\n' 'passed through' | "./$program" -c "$script")" = 'passed through'
    expect_failure
    cmp -- "$wrapper" "$program"
    test "$(readlink -- ".$program-wrapped")" = "$vendor_executable"

    (
        program="$install_dir/copy-error"
        ln -s -- "$vendor_executable" "$program"
        install() { return 1; }
        expect_failure
        test "$(readlink -- "$program")" = "$vendor_executable"
        test ! -e "$install_dir/.copy-error-wrapped"
        test ! -L "$install_dir/.copy-error-wrapped"
    )

    (
        program="$install_dir/collision"
        ln -s -- "$vendor_executable" "$program"
        mv() {
            # Another entry claims the hidden name after preflight.
            if [[ ${@: -2:1} == "$program" ]]; then
                ln -s -- competing-target "${@: -1}"
            fi
            command mv "$@"
        }
        expect_failure
        test "$(readlink -- "$program")" = "$vendor_executable"
        test "$(readlink -- "$install_dir/.collision-wrapped")" = competing-target
    )

    for rollback in success error collision; do (
        program="$install_dir/rollback-$rollback"
        saved="$install_dir/.rollback-$rollback-wrapped"
        ln -s -- "$vendor_executable" "$program"
        mv() {
            if [[ ${@: -2:1} == "$install_dir"/.tool-wrapper.* ]]; then
                if [[ $rollback == collision ]]; then
                    ln -s -- competing-target "$program"
                    # Exercise the actual no-clobber move for both attempts.
                else
                    return 1
                fi
            elif [[ ${@: -2:1} == "$saved" && $rollback == error ]]; then
                return 1
            fi
            command mv "$@"
        }
        expect_failure
        case $rollback in
            success)
                test "$(readlink -- "$program")" = "$vendor_executable"
                [[ ! -e $saved && ! -L $saved ]]
                ;;
            error)
                [[ ! -e $program && ! -L $program ]]
                test "$(readlink -- "$saved")" = "$vendor_executable"
                ;;
            collision)
                test "$(readlink -- "$program")" = competing-target
                test "$(readlink -- "$saved")" = "$vendor_executable"
                ;;
        esac
    ); done

    shopt -s nullglob
    staged=("$install_dir"/.tool-wrapper.*)
    test "${#staged[@]}" -eq 0

    # A builder can call the hook under errexit without testing its status.
    # Fail both the public move and removal of the staged shim. Rollback
    # still has to put the vendor back at its public name.
    program="$install_dir/cleanup-error"
    ln -s -- "$vendor_executable" "$program"
    export -f installAdjacentWrapper
    if bash -eu -c '
        mv() {
            [[ ${@: -2:1} != */.tool-wrapper.* ]] || return 9
            command mv "$@"
        }
        rm() { return 17; }
        installAdjacentWrapper "$1" "$2"
    ' bash "$program" "$wrapper"; then
        echo 'Expected the public move to fail' >&2
        exit 1
    else
        test "$?" -eq 1
    fi
    test "$(readlink -- "$program")" = "$vendor_executable"
    [[ ! -e "$install_dir/.cleanup-error-wrapped" && ! -L "$install_dir/.cleanup-error-wrapped" ]]
    staged=("$install_dir"/.tool-wrapper.*)
    test "${#staged[@]}" -eq 1
    cmp -- "$wrapper" "${staged[0]}"
    rm -- "${staged[0]}"

    # Interrupt the actual hook after each completed namespace change.
    for phase in copy hide publish; do
        program="$install_dir/interrupted-$phase"
        saved="$install_dir/.interrupted-$phase-wrapped"
        ln -s -- "$vendor_executable" "$program"
        if (
            install() {
                command install "$@" || return
                if [[ $phase == copy ]]; then kill -KILL "$BASHPID"; fi
            }
            mv() {
                command mv "$@" || return
                if [[ $phase == hide && ${@: -1} == "$saved" ||
                      $phase == publish && ${@: -1} == "$program" ]]; then
                    kill -KILL "$BASHPID"
                fi
            }
            installAdjacentWrapper "$program" "$wrapper"
        ); then
            echo "Expected interruption after $phase" >&2
            exit 1
        else
            test "$?" -eq 137
        fi
        if [[ $phase == copy ]]; then
            test "$(readlink -- "$program")" = "$vendor_executable"
            [[ ! -e $saved && ! -L $saved ]]
        else
            test "$(readlink -- "$saved")" = "$vendor_executable"
        fi
        staged=("$install_dir"/.tool-wrapper.*)
        if [[ $phase == publish ]]; then
            cmp -- "$wrapper" "$program"
            test "${#staged[@]}" -eq 0
        else
            if [[ $phase == hide ]]; then [[ ! -e $program && ! -L $program ]]; fi
            test "${#staged[@]}" -eq 1
            cmp -- "$wrapper" "${staged[0]}"
            rm -- "${staged[0]}"
        fi
    done
)
