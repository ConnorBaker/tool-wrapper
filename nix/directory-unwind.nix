{ pkgs }:
let
  probes =
    platform:
    let
      inherit (platform.stdenv) cc hostPlatform;
      target = hostPlatform.rust.rustcTarget;
      linker = "${cc}/bin/${cc.targetPrefix}cc";
      rustc = "${platform.buildPackages.rustc}/bin/rustc";
    in
    pkgs.runCommand "tool-wrapper-directory-probes-${target}" { } ''
      mkdir "$out"
      ${linker} -std=c11 -Wall -Wextra -Werror -fPIC \
        -c ${../verification/tests/directory-unwind.c} -o observe.o
      ${pkgs.binutils}/bin/ar rcs libdirectory_observe.a observe.o
      for strategy in unwind abort; do
        ${rustc} --crate-name directory_unwind --edition 2024 --target ${target} \
          -C "panic=$strategy" -C linker=${linker} -L "native=$PWD" \
          -C link-arg=-Wl,--wrap=closedir -C link-arg=-Wl,--wrap=unlinkat \
          ${../verification/tests/directory-unwind.rs} -o "$out/$strategy"
      done
    '';
  gnu = probes pkgs;
  musl = probes pkgs.pkgsStatic;
in
pkgs.runCommand "tool-wrapper-recursive-directory-unwind" { nativeBuildInputs = [ pkgs.python3 ]; }
  ''
    ulimit -c 0
    mkdir "$out"
    {
      echo gnu
      python3 -E ${../verification/tests/directory-unwind.py} ${gnu}/unwind ${gnu}/abort
      echo musl
      python3 -E ${../verification/tests/directory-unwind.py} ${musl}/unwind ${musl}/abort
    } > "$out/receipt"
  ''
