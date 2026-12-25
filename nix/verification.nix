{ pkgs }:
let
  inherit (pkgs.stdenv.hostPlatform) system;
  platform = pkgs.stdenv.hostPlatform.rust.rustcTarget;

  # The pinned Nixpkgs bootstrap recipe installs rustc, rust-std, and cargo.
  rustToolchain =
    {
      channel,
      date,
      hashes,
    }:
    (pkgs.callPackage (pkgs.path + "/pkgs/development/compilers/rust/binary.nix") {
      inherit platform;
      version = "${channel}-${date}";
      versionType = "bootstrap";
      src = pkgs.fetchurl {
        url = "https://static.rust-lang.org/dist/${date}/rust-${channel}-${platform}.tar.xz";
        sha256 = hashes.${system};
      };
    }).rustc-unwrapped;

  verusVersion = "0.2026.11.29.f823b28";
  verusRust = rustToolchain {
    channel = "1.100.0";
    date = "2026-11-12";
    hashes = {
      aarch64-linux = "a21f6a21818df07c1e2e7addb570af5444b3fa9dd61e3a207f4fb1c5a5e665c9";
      x86_64-linux = "98ee6bec240e1cfe944f17e7092412dc5ef6e008484bb668c6936d35a7d15acd";
    };
  };
  verusRelease =
    {
      aarch64-linux = {
        arch = "arm64";
        sha256 = "04d4734090552428266cf1b15435f0b604603c4b9ec02dbb1dd1120e62bc3e09";
      };
      x86_64-linux = {
        arch = "x86";
        sha256 = "1cb9ec46bb68674a46697f1abb50b2471eda7bd91604cc5fca616821678acb16";
      };
    }
    .${system};
  verus = pkgs.stdenvNoCC.mkDerivation {
    pname = "verus";
    version = verusVersion;
    src = pkgs.fetchurl {
      url = "https://github.com/verus-lang/verus/releases/download/release/${verusVersion}/verus-${verusVersion}-${verusRelease.arch}-linux.zip";
      inherit (verusRelease) sha256;
    };
    nativeBuildInputs = [
      pkgs.autoPatchelfHook
      pkgs.unzip
    ];
    buildInputs = [
      pkgs.stdenv.cc.cc.lib
      verusRust
    ];
    dontStrip = true;
    installPhase = ''
      mkdir -p "$out"
      cp -r . "$out"
    '';
  };
  kaniVersion = "0.68.0";
  kaniRust = rustToolchain {
    channel = "nightly";
    date = "2026-08-21";
    hashes = {
      aarch64-linux = "dd5dd77d8a3fad31d7bb54de5f43529386bb2c9907f8df95293e5aed05c6978a";
      x86_64-linux = "5f4f6ace67a5ae8bf312753cbcc24b69439b1fa19b0cffb52cb04ad851bff6d5";
    };
  };
  kaniArchive = "kani-${kaniVersion}-${pkgs.stdenv.hostPlatform.config}.tar.gz";
  kani = pkgs.stdenvNoCC.mkDerivation {
    pname = "kani";
    version = kaniVersion;
    src = pkgs.fetchurl {
      url = "https://github.com/model-checking/kani/releases/download/kani-${kaniVersion}/${kaniArchive}";
      hash =
        {
          aarch64-linux = "sha256-AELSaIvxVQJw3vSnnJaq7qE4YxgYy0q1SAEg8tUalCw=";
          x86_64-linux = "sha256-MuK0hNc+3gu/ZKLPCHnEJZQiSX2K7E7mfUSN6a54Q9M=";
        }
        .${system};
    };
    nativeBuildInputs = [ pkgs.autoPatchelfHook ];
    buildInputs = [
      pkgs.stdenv.cc.cc.lib
      kaniRust
    ];
    dontStrip = true;
    installPhase = ''
      mkdir -p "$out"
      cp -r . "$out"
      ln -s kani-driver "$out/bin/kani"
      ln -s ${kaniRust} "$out/toolchain"
    '';
  };
  tools = with pkgs; [
    bash
    binutils
    coreutils
    jq
    python3
    stdenv.cc
  ];
  environment = {
    VENDOR = pkgs.rustPlatform.importCargoLock { lockFile = ../Cargo.lock; };
    VERUS_VENDOR = pkgs.rustPlatform.importCargoLock { lockFile = ../proof/Cargo.lock; };
  };
  verusCommands =
    map
      (
        name:
        pkgs.writeShellScriptBin name ''
          export PATH="${verusRust}/bin:$PATH" VERUS_USE_RUSTUP=0 CARGO=${verusRust}/bin/cargo
          exec ${verus}/${name} "$@"
        ''
      )
      [
        "verus"
        "cargo-verus"
      ];
  kaniCommand =
    name: executable:
    pkgs.writeShellScriptBin name ''
      export PATH="${kaniRust}/bin:${kani}/bin:$PATH"
      exec ${kani}/bin/${executable} "$@"
    '';
  kaniCommands = [
    (kaniCommand "kani" "kani")
    (kaniCommand "cargo-kani" "kani-driver")
  ];
  proofSources = [
    (pkgs.lib.fileset.fileFilter (file: !file.hasExt "md") ../proof)
    ../src
  ];
  source =
    paths:
    pkgs.lib.fileset.toSource {
      root = ../.;
      fileset = pkgs.lib.fileset.unions (proofSources ++ paths);
    };
  verusSource = source [ ];
  kaniSource = source [
    ../Cargo.lock
    ../Cargo.toml
    ../examples
    ../verification/check-kani.sh
    ../verification/kani-results.jq
  ];
in
{
  inherit environment;
  shellTools = tools ++ kaniCommands ++ verusCommands;
  tests = {
    verus =
      pkgs.runCommand "tool-wrapper-verus"
        {
          nativeBuildInputs = verusCommands ++ [
            verusRust
            pkgs.stdenv.cc
          ];
        }
        ''
          set -o pipefail
          mkdir -- "$out"
          export CARGO_HOME="$TMPDIR/cargo-home"
          cores="''${NIX_BUILD_CORES:-2}"
          cargo verus verify --manifest-path ${verusSource}/proof/Cargo.toml \
            --target-dir "$TMPDIR/target" --frozen \
            --config 'source.crates-io.replace-with="vendored"' \
            --config 'source.vendored.directory="${environment.VERUS_VENDOR}"' \
            --fwd-verus-args-to roots -j "$cores" -- --no-cheating --num-threads "$cores" 2>&1 |
            tee "$out/verus.txt"
        '';
    kani =
      pkgs.runCommand "tool-wrapper-kani"
        {
          inherit (environment) VENDOR;
          nativeBuildInputs = kaniCommands ++ [
            kaniRust
            pkgs.jq
            pkgs.stdenv.cc
          ];
        }
        ''
          bash ${kaniSource}/verification/check-kani.sh "$out"
        '';
  };
}
