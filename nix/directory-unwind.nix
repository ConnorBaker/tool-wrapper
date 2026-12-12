{ pkgs }:
let
  inherit (pkgs) lib;
  buildArgs =
    platform:
    let
      inherit (platform.stdenv) cc hostPlatform;
    in
    lib.escapeShellArgs [
      hostPlatform.rust.rustcTarget
      "${platform.rustPlatform.rustLibSrc}"
      "${platform.buildPackages.rustc}/bin/rustc"
      "${cc}/bin/${cc.targetPrefix}cc"
    ];
in
pkgs.runCommand "tool-wrapper-recursive-directory-unwind"
  {
    nativeBuildInputs = [
      pkgs.binutils
      pkgs.python3
      pkgs.stdenv.cc
    ];
  }
  ''
    set -euo pipefail
    ulimit -c 0
    mkdir "$out"

    cat > rustc-mir <<'SCRIPT'
    #!${pkgs.runtimeShell}
    for ((i=1; i<$#; i++)); do
      next=$((i+1))
      if [[ ''${!i} == --crate-name && ''${!next} == std ]]; then
        exec "$@" "-Cpanic=$STRATEGY" '-Zdump-mir=remove_dir_all_recursive & runtime-optimized' \
          "-Zdump-mir-dir=$MIR" -Zalways-encode-mir
      fi
    done
    exec "$@"
    SCRIPT
    chmod +x rustc-mir
    export RUSTC_WRAPPER="$PWD/rustc-mir" CARGO_INCREMENTAL=0
    export RUSTC_BOOTSTRAP=1 CARGO_HOME="$PWD/cargo-home"

    check() (
      local target=$1 rust_source=$2 compiler=$3 cc=$4
      mkdir "$target"
      cd "$target"
      mkdir .cargo src
      cat > Cargo.toml <<'TOML'
    [package]
    name = "recursive-directory-mir"
    version = "0.0.0"
    edition = "2024"
    TOML
      echo 'pub use std::fs::remove_dir_all;' > src/lib.rs

      # Pin the owner and runtime premises used to interpret the MIR edges.
      (cd "$rust_source"; sha256sum --check --strict) <<'SOURCES'
    61f4ef3a4b679a38182e76634f96e551ef0b21b06c5695f36187f557d1efc232  std/src/sys/fs/unix.rs
    b2f806b0f696a181018072625dceed25304aa97dfef6a79bac9800d529afdd0e  alloc/src/sync.rs
    081682fb78841132b5d7a44ccaecbfe0f3c03869ac59226751d8d9d3de9457a5  core/src/panicking.rs
    4c80db47c81f4fcb30f7dc1cdf4431335b9e152ad48f464c31daf4874b97b44e  panic_abort/src/lib.rs
    SOURCES
      cat > .cargo/config.toml <<TOML
    [source.crates-io]
    replace-with = "vendor"
    [source.vendor]
    directory = "$rust_source/vendor"
    TOML

      "$cc" -std=c11 -Wall -Wextra -Werror -fPIC -c ${./tests/directory-unwind.c} -o observe.o
      ar rcs libdirectory_observe.a observe.o
      for strategy in unwind abort; do
        export STRATEGY="$strategy" MIR="$PWD/$strategy-mir"
        export RUSTC="$compiler" __CARGO_TESTS_ONLY_SRC_ROOT="$rust_source"
        ${pkgs.cargo}/bin/cargo check --offline --target "$target" \
          --target-dir "$PWD/$strategy-target" --jobs "$NIX_BUILD_CORES" -Zbuild-std=std
        mir=("$MIR"/std.sys-fs-unix-remove_dir_impl-remove_dir_all_recursive.*.runtime-optimized.after.mir)
        test "''${#mir[@]}" -eq 1
        cp "''${mir[0]}" "$out/$target-$strategy.mir"
        python3 -E ${./tests/directory-unwind-mir.py} "''${mir[0]}" ${./tests/editor-unwind.py} "$strategy"

        "$compiler" --crate-name directory_unwind --edition 2024 --target "$target" \
          -C "panic=$strategy" -C "linker=$cc" -L "native=$PWD" \
          -C link-arg=-Wl,--wrap=closedir -C link-arg=-Wl,--wrap=unlinkat \
          ${./tests/directory-unwind.rs} -o "$strategy"
      done
      python3 -E ${./tests/directory-unwind.py} ./unwind ./abort
    )
    for target in gnu musl; do
      printf '%s\n' "$target" | tee -a "$out/receipt"
      case "$target" in
        gnu) check ${buildArgs pkgs} ;;
        musl) check ${buildArgs pkgs.pkgsStatic} ;;
      esac | tee -a "$out/receipt"
    done
  ''
