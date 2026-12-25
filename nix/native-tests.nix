{
  pkgs,
  tool-wrapper,
  install-adjacent-wrapper-hook,
  cargoArgs,
  cargoSource,
  checkRustixBackend,
}:
let
  inherit (pkgs) lib;
  probeSrc = lib.fileset.toSource {
    root = ../.;
    fileset = lib.fileset.unions [
      cargoSource
      ../verification/tests/contracts.rs
      ../verification/tests/descriptor_hooks.rs
      ../verification/tests/launcher-entry.rs
      ../verification/tests/linked-startup.rs
      ../proof/process/initializer_table.rs
    ];
  };
  examples = [
    "supervise"
    "contracts"
    "launcher-entry"
    "rewrite-ar"
    "rewrite-clang-config"
    "normalize-ar"
    "publish-output"
    "linked-startup"
  ];
  buildProbes =
    platform: selected:
    let
      target = platform.stdenv.targetPlatform.rust.cargoShortTarget;
    in
    platform.rustPlatform.buildRustPackage (
      cargoArgs
      // {
        pname = "tool-wrapper-supervisor-test";
        src = probeSrc;
        buildFeatures = [ "publish" ];
        cargoBuildFlags = lib.concatMap (example: [
          "--example"
          example
        ]) selected;
        doCheck = false;
        postBuild = checkRustixBackend;
        installPhase = ''
          runHook preInstall
          mkdir -p "$out/bin"
          for example in ${lib.escapeShellArgs selected}; do
            install "''${CARGO_TARGET_DIR:-target}/${target}/release/examples/$example" "$out/bin/"
          done
          runHook postInstall
        '';
      }
    );
in
{
  rust = pkgs.rustPlatform.buildRustPackage (
    cargoArgs
    // {
      pname = "tool-wrapper-rust-check";
      src = probeSrc;
      dontBuild = true;
      checkType = "debug";
      nativeCheckInputs = [
        pkgs.clippy
        pkgs.python3
      ];
      cargoTestFlags = [
        "--locked"
        "--all-features"
        "--all-targets"
      ];
      postCheck = ''
        cargo test --locked --offline --no-default-features --lib
        cargo clippy --locked --offline --no-default-features --all-targets -- -D warnings
        cargo clippy --locked --offline --features wrapper --all-targets -- -D warnings
        cargo clippy --locked --offline --all-features --all-targets -- -D warnings
        RUSTDOCFLAGS="-D warnings" cargo doc --locked --offline --all-features --no-deps
        for strategy in unwind abort; do
          cargo rustc --locked --offline --all-features --lib -- \
            --emit=mir="$TMPDIR/editor-$strategy.mir" -C panic="$strategy"
        done
        ${checkRustixBackend}
        python3 -E ${../verification/tests/editor-unwind.py} \
          "$TMPDIR/editor-unwind.mir" "$TMPDIR/editor-abort.mir"
      '';
      installPhase = ''
        touch "$out"
      '';
    }
  );

  process =
    pkgs.runCommand "tool-wrapper-process-check"
      {
        SHIM = lib.getExe tool-wrapper;
        SHIM_SYMBOLS = "${tool-wrapper.symbols}/tool-wrapper";
        PROBES = buildProbes pkgs examples;
        MUSL_PROBES = buildProbes pkgs.pkgsStatic [ "contracts" ];
        COREUTILS = pkgs.coreutils;
        DIFFUTILS = pkgs.diffutils;
        RUNTIME_SHELL = pkgs.runtimeShell;
        INSTALLED_HOOK = "${install-adjacent-wrapper-hook}/nix-support/setup-hook";
        HOOK_SOURCE = ./install-adjacent-wrapper.sh;
        ARCHIVER = "${pkgs.binutils-unwrapped}/bin/ar";
        CLANG = "${pkgs.llvmPackages.clang-unwrapped}/bin/clang";
        nativeBuildInputs = [
          pkgs.coreutils
          pkgs.diffutils
          pkgs.gawk
          pkgs.gnumake
          pkgs.ninja
          pkgs.python3
          pkgs.strace
        ];
      }
      ''
        bash ${../verification}/check-process.sh
        touch "$out"
      '';
}
