{
  pkgs,
  install-adjacent-wrapper-hook,
  formalTests,
}:
let
  inherit (pkgs) lib;
  cargoSource = lib.fileset.unions [
    ../Cargo.lock
    ../Cargo.toml
    ../examples
    ../src
  ];
  cargoArgs = {
    version = (lib.importTOML ../Cargo.toml).package.version;
    cargoLock.lockFile = ../Cargo.lock;
  };

  # The process and descriptor proofs assume Rustix's Linux syscall backend.
  checkRustixBackend = ''
    mapfile -t rustixBuilds < <(find "''${CARGO_TARGET_DIR:-target}" -type f -path '*/build/rustix-*/output')
    test "''${#rustixBuilds[@]}" -gt 0
    for receipt in "''${rustixBuilds[@]}"; do
      if ! grep -Fxq 'cargo:rustc-cfg=linux_raw' "$receipt" || grep -Fxq 'cargo:rustc-cfg=libc' "$receipt"; then
        echo "Expected the modeled rustix Linux backend in $receipt" >&2
        exit 1
      fi
    done
  '';
in
pkgs.pkgsStatic.rustPlatform.buildRustPackage (
  finalAttrs:
  cargoArgs
  // {
    pname = "tool-wrapper";
    src = lib.fileset.toSource {
      root = ../.;
      fileset = cargoSource;
    };
    buildFeatures = [ "wrapper" ];
    doCheck = false;
    postBuild = checkRustixBackend;
    passthru.tests =
      formalTests
      // import ./native-tests.nix {
        inherit
          pkgs
          cargoArgs
          cargoSource
          checkRustixBackend
          install-adjacent-wrapper-hook
          ;
        tool-wrapper = finalAttrs.finalPackage;
      };
    allowedReferences = [ ];
    # Both images need the same RPATH fixup before the release image is stripped.
    outputs = [
      "out"
      "symbols"
    ];
    preFixup = ''
      install -Dm644 "$out/bin/tool-wrapper" "$symbols/tool-wrapper"
    '';
    stripDebugFlags = [
      "--strip-all"
      "-p"
    ];
    env = {
      CARGO_PROFILE_RELEASE_LTO = "fat";
      CARGO_PROFILE_RELEASE_CODEGEN_UNITS = "1";
      CARGO_PROFILE_RELEASE_OPT_LEVEL = "z";
    };
    meta = {
      description = "Pass-through Linux executable shim";
      mainProgram = "tool-wrapper";
      license = lib.licenses.mit;
      platforms = lib.platforms.linux;
    };
  }
)
