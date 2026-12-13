{
  description = "Linux executable wrappers and reproducible artifact editing";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";
    rust-overlay = {
      url = "github:oxalica/rust-overlay";
      inputs.nixpkgs.follows = "nixpkgs";
    };
    flake-parts = {
      url = "github:hercules-ci/flake-parts";
      inputs.nixpkgs-lib.follows = "nixpkgs";
    };
    git-hooks-nix = {
      url = "github:cachix/git-hooks.nix";
      inputs.nixpkgs.follows = "nixpkgs";
    };
    treefmt-nix = {
      url = "github:numtide/treefmt-nix";
      inputs.nixpkgs.follows = "nixpkgs";
    };
  };

  outputs =
    inputs:
    inputs.flake-parts.lib.mkFlake { inherit inputs; } {
      systems = [
        "aarch64-linux"
        "x86_64-linux"
      ];

      imports = [
        inputs.treefmt-nix.flakeModule
        inputs.git-hooks-nix.flakeModule
      ];

      perSystem =
        {
          config,
          lib,
          pkgs,
          ...
        }:
        let
          proofChecks = import ./nix/proof.nix {
            inherit pkgs;
            inherit (pkgs.extend inputs.rust-overlay.overlays.default) rust-bin;
            src = lib.fileset.toSource {
              root = ./.;
              fileset = lib.fileset.unions [
                ./proof
                ./src
              ];
            };
          };
          cargoArgs = {
            version = (lib.importTOML ./Cargo.toml).package.version;
            src = lib.fileset.toSource {
              root = ./.;
              fileset = lib.fileset.unions [
                ./Cargo.lock
                ./Cargo.toml
                ./examples
                ./src
              ];
            };
            cargoLock.lockFile = ./Cargo.lock;
            buildFeatures = [ "wrapper" ];
          };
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
        {
          packages = {
            default = config.packages.tool-wrapper;
            install-adjacent-wrapper-hook = pkgs.makeSetupHook {
              name = "install-adjacent-wrapper-hook";
              propagatedBuildInputs = [ pkgs.diffutils ];
            } ./nix/install-adjacent-wrapper.sh;
            tool-wrapper = pkgs.pkgsStatic.rustPlatform.buildRustPackage (
              cargoArgs
              // {
                pname = "tool-wrapper";
                doCheck = false;
                postBuild = checkRustixBackend;
                allowedReferences = [ ];
                # Keep the input to strip from this very link for the startup check.
                outputs = [
                  "out"
                  "symbols"
                ];
                preFixup = ''
                  install -Dm444 "$out/bin/tool-wrapper" "$symbols/tool-wrapper"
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
            );
          };

          checks = {
            inherit (proofChecks) verus kani;
            rust = pkgs.rustPlatform.buildRustPackage (
              cargoArgs
              // {
                pname = "tool-wrapper-rust-check";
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
                  python3 -E ${./nix/tests/editor-unwind.py} \
                    "$TMPDIR/editor-unwind.mir" "$TMPDIR/editor-abort.mir" \
                    ${pkgs.rustPlatform.rustLibSrc} ${pkgs.pkgsStatic.rustPlatform.rustLibSrc}
                '';
              }
            );

            process =
              let
                examples = [
                  "supervise"
                  "contracts"
                  "rewrite-ar"
                  "rewrite-clang-config"
                  "normalize-ar"
                  "publish-output"
                  "linked-startup"
                ];
                buildProbes =
                  platform: selected:
                  platform.buildRustPackage (
                    cargoArgs
                    // {
                      pname = "tool-wrapper-supervisor-test";
                      buildFeatures = [ "publish" ];
                      cargoBuildFlags = lib.concatMap (example: [
                        "--example"
                        example
                      ]) selected;
                      postPatch = ''
                        cp ${./nix/tests/contracts.rs} examples/contracts.rs
                        cp ${./nix/tests/linked-startup.rs} examples/linked-startup.rs
                        mkdir -p examples/contracts proof
                        cp ${./proof/initializer_table.rs} proof/initializer_table.rs
                        cp ${./nix/tests/descriptor_hooks.rs} examples/contracts/descriptor_hooks.rs
                      '';
                      doCheck = false;
                      postBuild = checkRustixBackend;
                      installPhase = ''
                        mkdir -p "$out/bin"
                        for example in ${lib.escapeShellArgs selected}; do
                          install "$(find target -path "*/release/examples/$example" -type f -print -quit)" "$out/bin/"
                        done
                      '';
                    }
                  );
                supervisor = buildProbes pkgs.rustPlatform examples;
                musl = buildProbes pkgs.pkgsStatic.rustPlatform [ "contracts" ];
              in
              pkgs.runCommand "tool-wrapper-process-check"
                {
                  nativeBuildInputs = [
                    pkgs.binutils
                    pkgs.coreutils
                    pkgs.gnumake
                    pkgs.ninja
                    pkgs.python3
                    pkgs.strace
                    config.packages.install-adjacent-wrapper-hook
                  ];
                }
                ''
                  cat ${import ./nix/directory-unwind.nix { inherit pkgs; }}/receipt
                  wrapper=${lib.getExe config.packages.tool-wrapper}
                  headers=$(readelf -lW -dW "$wrapper")
                  if grep -Eq '^[[:space:]]+INTERP[[:space:]]|\(NEEDED\)' <<< "$headers"; then
                    echo "Expected a static executable: $wrapper" >&2
                    exit 1
                  fi
                  ${supervisor}/bin/linked-startup "$wrapper" ${config.packages.tool-wrapper.symbols}/tool-wrapper
                  for utility in mktemp install sync ln unlink rm mv; do
                    test "$(type -t "$utility")" = file
                    test "$(type -P "$utility")" = "${pkgs.coreutils}/bin/$utility"
                  done
                  test "$(type -t cmp)" = file
                  test "$(type -P cmp)" = "${pkgs.diffutils}/bin/cmp"
                  installedHook=${config.packages.install-adjacent-wrapper-hook}/nix-support/setup-hook
                  cmp -- "$installedHook" ${./nix/install-adjacent-wrapper.sh}
                  test "$(declare -f installAdjacentWrapper)" = "$(source "$installedHook"; declare -f installAdjacentWrapper)"
                  python3 ${./nix/tests/installer-proof.py} "$installedHook"
                  source ${./nix/tests/install-adjacent-wrapper.sh} "$wrapper" ${pkgs.runtimeShell}
                  python3 ${./nix/tests/supervision.py} ${supervisor}/bin/supervise ${pkgs.runtimeShell} "$wrapper" ${supervisor}/bin/contracts
                  python3 ${./nix/tests/process_lifecycle.py} ${supervisor}/bin/contracts ${musl}/bin/contracts
                  python3 ${./nix/tests/credential_setup.py} ${supervisor}/bin/contracts
                  python3 ${./nix/tests/descriptor_effects.py} ${supervisor}/bin/contracts
                  python3 ${./nix/tests/startup_hooks.py} "$wrapper" ${supervisor}/bin/contracts
                  python3 ${./nix/tests/inherited-environment.py} check "$wrapper" ${pkgs.coreutils}/bin/env ${supervisor}/bin/contracts
                  python3 ${./nix/tests/response.py} ${supervisor}/bin/rewrite-ar ${pkgs.binutils-unwrapped}/bin/ar
                  python3 ${./nix/tests/producer_effects.py} ${supervisor}/bin/normalize-ar ${supervisor}/bin/publish-output ${supervisor}/bin/contracts
                  python3 ${./nix/tests/clang_config.py} ${supervisor}/bin/rewrite-clang-config ${pkgs.llvmPackages.clang-unwrapped}/bin/clang
                  ${supervisor}/bin/contracts 2>&-
                  touch "$out"
                '';
          };

          devShells.default = pkgs.mkShell {
            inputsFrom = [ config.pre-commit.devShell ];
            packages = [
              pkgs.cargo
              pkgs.clippy
              pkgs.rustc
              pkgs.rustfmt
            ];
          };

          pre-commit.settings.hooks = {
            treefmt = {
              enable = true;
              package = config.treefmt.build.wrapper;
            };
            deadnix.enable = true;
            nil.enable = true;
            statix.enable = true;
          };

          treefmt = {
            projectRootFile = "flake.nix";
            settings.excludes = [
              ".direnv/**"
              "**/target/**"
              "result"
              "result-*"
            ];
            programs = {
              nixfmt.enable = true;
              rustfmt.enable = true;
            };
          };
        };
    };
}
