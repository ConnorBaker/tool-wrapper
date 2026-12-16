{ pkgs, rust-bin }:
let
  inherit (pkgs.stdenv.hostPlatform) system;
  verusVersion = "0.2026.11.29.f823b28";
  verusRust = rust-bin.stable."1.100.0".minimal;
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
  kaniRust = rust-bin.nightly."2026-08-21".minimal;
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
  environment.VENDOR = pkgs.rustPlatform.importCargoLock { lockFile = ../Cargo.lock; };
  verusCommand = pkgs.writeShellScriptBin "verus" ''
    export PATH="${verusRust}/bin:$PATH" VERUS_USE_RUSTUP=0
    exec ${verus}/verus "$@"
  '';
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
    ../proof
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
  shellTools = tools ++ kaniCommands ++ [ verusCommand ];
  tests = {
    verus = pkgs.runCommand "tool-wrapper-verus" { nativeBuildInputs = [ verusCommand ]; } ''
      set -o pipefail
      mkdir -- "$out"
      verus --crate-type lib --edition 2024 --no-cheating --num-threads "''${NIX_BUILD_CORES:-2}" \
        ${verusSource}/proof/lib.rs 2>&1 |
        tee "$out/verus.txt"
    '';
    kani =
      pkgs.runCommand "tool-wrapper-kani"
        (
          environment
          // {
            nativeBuildInputs = kaniCommands ++ [
              kaniRust
              pkgs.jq
              pkgs.stdenv.cc
            ];
          }
        )
        ''
          bash ${kaniSource}/verification/check-kani.sh "$out"
        '';
  };
}
