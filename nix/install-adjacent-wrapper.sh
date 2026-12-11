# Install a prebuilt shim at PROGRAM and keep the executable beside it.
installAdjacentWrapper() {
    local program=$1 wrapper=$2
    [[ $program == */* ]] || program=./$program
    local directory=${program%/*} name=${program##*/}
    local vendor="$directory/.$name-wrapped" staged

    if [[ ! -f "$program" || ! -x "$program" || ! -f "$wrapper" || ! -x "$wrapper" ]]; then
        printf 'installAdjacentWrapper: expected executables at %s and %s\n' "$program" "$wrapper" >&2
        return 1
    fi
    if [[ -e "$vendor" || -L "$vendor" ]]; then
        printf 'installAdjacentWrapper: %s already exists\n' "$vendor" >&2
        return 1
    fi

    [[ $wrapper != - ]] || wrapper=./-
    staged=$(mktemp -- "$directory/.tool-wrapper.XXXXXXXX") || return
    [[ $staged == "$directory/.tool-wrapper."???????? ]] || return 1
    if ! install -T -- "$wrapper" "$staged" || ! cmp -s -- "$wrapper" "$staged" ||
        ! sync -- "$staged" ||
        ! ln -PT -- "$staged" "$vendor"; then
        rm -f -- "$staged" || :
        return 1
    fi

    # Keep the original public until the two final names can switch together.
    if ! unlink -- "$staged" || ! sync -- "${directory:-/}"; then
        rm -f -- "$vendor" || :
        return 1
    fi
    # A lost exchange reply can leave the original at the hidden name.
    mv -T --exchange --no-copy -- "$vendor" "$program" || return 1
    sync -- "${directory:-/}"
}
