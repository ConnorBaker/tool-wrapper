{
  pkgs,
  rust-bin,
  src,
}:

let
  inherit (pkgs.stdenv.hostPlatform) system;
  vendor = pkgs.rustPlatform.importCargoLock { lockFile = ../Cargo.lock; };
  # Verify verbatim blocks from the locked archive reader. Changed offsets or
  # surrounding control flow require reviewing the entire source hash.
  archiveBranches = pkgs.runCommand "object-0.41.0-archive-branches" { } ''
    reader=${vendor}/object-0.41.0/src/read/archive.rs
    echo "08d1a86570bc6a8a3c18b578ce39c096b6e5a2e1116911814aa4e4014aa9584a  $reader" | sha256sum --check
    mkdir -p "$out"
    block() { { echo '{'; sed -n "$1" "$reader"; echo '}'; } > "$out/$2.rs"; }
    block '123,127p' probe
    block '145,213p' admission
    block '352,356p' lookup
    block '492,495p' inline
    block '498,522p' member_storage
    block '739,743p' data
    sed -n '998,1014p' "$reader" > "$out/decimal.rs"
    # Ordinary inline names have an exhaustive 16-byte Kani proof. Use that
    # result for this leaf when compiling the common-header routing in Verus.
    {
      echo '{'
      sed -n '468,491p' "$reader"
      echo 'inline_name(header.name)'
      sed -n '496p' "$reader"
      echo 'Ok(Decoded {name,header_file_size,file_offset,file_size}) }'
    } > "$out/fields.rs"
    block '1052,1064p' sysv_full
    block '1076,1083p' bsd_name
    sed -n '1051,1065p' "$reader" > "$out/extended_name.rs"
    reader=${vendor}/object-0.41.0/src/read/read_ref.rs
    echo "a184ec6e27b724e4ad7f93ca8a174efce2057f6878c9f664f19882a2c458ed02  $reader" | sha256sum --check
    block '70,72p' advance
  '';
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
in
{
  verus = pkgs.runCommand "tool-wrapper-verus-check" { nativeBuildInputs = [ verusRust ]; } ''
    cd ${src}
    OBJECT_ARCHIVE_FIELDS=${archiveBranches} VERUS_USE_RUSTUP=0 \
      ${verus}/verus --cfg pinned_archive --crate-type lib --edition 2024 --no-cheating proof/lib.rs
    touch "$out"
  '';
  kani =
    pkgs.runCommand "tool-wrapper-kani-check"
      {
        nativeBuildInputs = [
          kani
          kaniRust
          pkgs.stdenv.cc
        ];
      }
      ''
        mkdir -p "$out"
        RUSTFLAGS='--edition=2024 --cfg=feature="wrapper"' kani \
          --target-dir "$TMPDIR/standalone" -Z unstable-options --export-json "$out/standalone.json" \
          --output-format terse --solver kissat ${src}/proof/kani.rs
        export CARGO_HOME="$TMPDIR/cargo-home"
        mkdir -p .cargo
        cat ${../Cargo.toml} - > Cargo.toml <<'EOF'

        [[bin]]
        name = "verify-exit-status"
        path = "proof/exit_status.rs"

        [[bin]]
        name = "verify-archive-fields"
        path = "proof/archive_fields.rs"

        [[bin]]
        name = "verify-sigwaitinfo"
        path = "proof/check_sigwaitinfo.rs"

        [[bin]]
        name = "verify-signal-restore"
        path = "proof/signal_restore.rs"

        [[bin]]
        name = "verify-caller-state"
        path = "proof/caller_state.rs"
        EOF
        cp ${../Cargo.lock} Cargo.lock
        ln -s ${src}/src src
        ln -s ${src}/proof proof
        ln -s ${../examples} examples
        cat > .cargo/config.toml <<'EOF'
        [net]
        offline = true
        [source.crates-io]
        replace-with = "vendored"
        [source.vendored]
        directory = "${vendor}"
        EOF
        # Comparing eight bytes of archive magic needs nine loop heads in CBMC's memcmp.
        kani-driver kani --lib --features wrapper -Z stubbing -Z unstable-options \
          --export-json "$out/dependencies.json" --solver kissat --output-format terse --jobs 2 \
          --cbmc-args --unwindset memcmp.0:9
        OBJECT_ARCHIVE_FIELDS=${archiveBranches} \
          kani-driver kani --bin verify-archive-fields -Z stubbing -Z unstable-options \
          --export-json "$out/archive-fields.json" --solver kissat --output-format terse
        # Each binary links only its own libc model.
        for boundary in exit-status sigwaitinfo signal-restore caller-state; do
          kani-driver kani --bin "verify-$boundary" --features wrapper -Z stubbing -Z c-ffi \
            -Z unstable-options --c-lib "proof/''${boundary//-/_}.c" --export-json "$out/$boundary.json" \
            --solver kissat --output-format terse
        done
        ${pkgs.jq}/bin/jq -se --slurpfile expected ${./kani-cases.json} -f ${./kani-results.jq} "$out"/*.json
      '';
}
