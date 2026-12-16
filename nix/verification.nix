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
    gawk
    gnugrep
    gnused
    gnutar
    jq
    python3
    stdenv.cc
    xz
  ];
  environment = {
    TARGET_ARCH = pkgs.stdenv.hostPlatform.parsed.cpu.name;
    VENDOR = pkgs.rustPlatform.importCargoLock { lockFile = ../Cargo.lock; };
    RUST_SOURCE_GNU = pkgs.rustPlatform.rustLibSrc;
    RUST_SOURCE_MUSL = pkgs.pkgsStatic.rustPlatform.rustLibSrc;
    GLIBC_SOURCE = pkgs.glibc.src;
    PATCHED_GLIBC_SOURCE = pkgs.applyPatches { inherit (pkgs.glibc) src patches; };
    MUSL_SOURCE = pkgs.applyPatches { inherit (pkgs.pkgsStatic.musl) src patches; };
    LINUX_SOURCE = pkgs.fetchurl {
      url = "mirror://kernel/linux/kernel/v7.x/linux-7.3.tar.xz";
      hash = "sha256-hzY8JPEOBjIes2J2VSEJTpRHH2v/i84taz5A858ASVM=";
    };
    RUST_LIBC_SOURCE = pkgs.fetchurl {
      url = "https://static.crates.io/crates/libc/libc-0.2.189.crate";
      hash = "sha256-Pq8+3j/ubbGkwu4JG/iotNzNxtF/ZW+weJbucoZ2EvI=";
    };
    INSTALLER_BASH_SOURCE = pkgs.applyPatches {
      name = "installer-bash-source";
      inherit (pkgs.bash) src patches;
      patchFlags = pkgs.bash.patchFlags or [ "-p1" ];
    };
    DIFFUTILS_SOURCE = pkgs.applyPatches {
      name = "installer-diffutils-source";
      inherit (pkgs.diffutils) src patches;
      patchFlags = pkgs.diffutils.patchFlags or [ "-p1" ];
    };
    COREUTILS_SOURCE = pkgs.coreutils.src;
    VERUS_BIN = "${verus}/verus";
    VERUS_TOOLCHAIN = "${verusRust}";
    KANI_BIN = "${kani}/bin";
    KANI_TOOLCHAIN = "${kaniRust}";
  };
  verificationSource = pkgs.lib.fileset.toSource {
    root = ../.;
    fileset = pkgs.lib.fileset.unions [
      ../Cargo.lock
      ../Cargo.toml
      ../examples
      ../nix/install-adjacent-wrapper.sh
      ../proof
      ../src
      ../verification
    ];
  };
  test =
    suite:
    pkgs.runCommand "tool-wrapper-${suite}" (environment // { nativeBuildInputs = tools; }) ''
      bash ${verificationSource}/verification/check.sh ${suite} "$out"
    '';
in
assert builtins.elem "--enable-kernel=3.10.0" pkgs.glibc.configureFlags;
{
  inherit environment;
  shellTools = tools ++ [
    (pkgs.writeShellScriptBin "verus" ''
      export PATH="${verusRust}/bin:$PATH" VERUS_USE_RUSTUP=0
      exec ${verus}/verus "$@"
    '')
    (pkgs.writeShellScriptBin "kani" ''
      export PATH="${kaniRust}/bin:${kani}/bin:$PATH"
      exec ${kani}/bin/kani "$@"
    '')
  ];
  tests = {
    verus = test "verus";
    kani = test "kani";
  };
}
