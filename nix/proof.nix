{
  pkgs,
  rust-bin,
  src,
}:

let
  inherit (pkgs.stdenv.hostPlatform) system;
  vendor = pkgs.rustPlatform.importCargoLock { lockFile = ../Cargo.lock; };
  # The line ranges select expressions in ArchiveMember::parse and
  # parse_sysv_extended_name, and the entire decimal helper they call.
  # A change anywhere in the reader requires review.
  archiveBranches = pkgs.runCommand "object-0.41.0-archive-name-branches" { } ''
    reader=${vendor}/object-0.41.0/src/read/archive.rs
    echo "08d1a86570bc6a8a3c18b578ce39c096b6e5a2e1116911814aa4e4014aa9584a  $reader" | sha256sum --check
    mkdir -p "$out"
    { echo '{'; sed -n '492,495p' "$reader"; echo '}'; } > "$out/inline.rs"
    sed -n '998,1014p' "$reader" > "$out/decimal.rs"
    { echo '{'; sed -n '1056,1064p' "$reader"; echo '}'; } > "$out/sysv.rs"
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
    VERUS_USE_RUSTUP=0 ${verus}/verus --crate-type lib --edition 2024 --no-cheating proof/lib.rs
    OBJECT_ARCHIVE_SYSV=${archiveBranches}/sysv.rs VERUS_USE_RUSTUP=0 \
      ${verus}/verus --crate-type lib --edition 2024 --no-cheating proof/archive_sysv.rs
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
          --export-json "$out/dependencies.json" --solver kissat --output-format terse \
          --cbmc-args --unwindset memcmp.0:9
        OBJECT_ARCHIVE_FIELDS=${archiveBranches} \
          kani-driver kani --bin verify-archive-fields -Z stubbing -Z unstable-options \
          --export-json "$out/archive-fields.json" --solver kissat --output-format terse
        # Each binary links only its own libc model.
        for boundary in exit-status sigwaitinfo signal-restore; do
          kani-driver kani --bin "verify-$boundary" --features wrapper -Z stubbing -Z c-ffi \
            -Z unstable-options --c-lib "proof/''${boundary//-/_}.c" --export-json "$out/$boundary.json" \
            --solver kissat --output-format terse
        done
        # A satisfied cover elsewhere cannot substitute for a missing application outcome.
        ${pkgs.jq}/bin/jq -se '
          [.[].verification_results.results[] | {
            key: .harness_id, value: [.checks[] | select(.category == "cover")]
          }] | from_entries |
          def covers(h; cases): (cases - [.[h][]? | .description]) == [];
          def owner_case(name; case): covers("files::response_owners::public_rewrite_owners_" + name; [case]);
          all(.[][]; .status == "Satisfied") and
          covers("artifact::object_elf::kani_proofs::object_elf64_table_extents_and_row_origins"; [
            "extended section table above 65535 rows", "extended program table above 65535 rows"
          ]) and
          covers("artifact::object_elf::kani_proofs::object_elf64_native_name_origin"; ["name index above 65535"]) and
          covers("artifact::object_elf::kani_proofs::native_cache_maps_absolute_file_coordinates"; ["cache hit above i64::MAX"]) and
          covers("artifact::object_elf::kani_proofs::native_tables_from_symbolic_sized_image"; ["maximum counts and final string-table index"]) and
          covers("pinned_inline_name_borrows_the_first_delimited_prefix"; [
            "empty inline name", "full sixteen-byte inline name", "slash preserves an embedded space", "inline candidate contains NUL"
          ]) and
          covers("pinned_size_and_name_offset_decimal"; ["fifteen-digit offset", "invalid decimal field"]) and
          covers("supervised_result_at_wrapper_entry"; [
            "launch failure", "wait failure", "wrong child", "callback error", "callback success",
            "unknown wait status", "nonzero wait word with zero exit code", "child failure", "child exited 127",
            "signal fallback", "child continued", "child stopped", "no state change"
          ]) and covers("command_closure_retains_and_releases_its_files"; [
            "failure at first descriptor", "failure at second descriptor", "uncalled hook dropped",
            "second restore succeeds after first fails"
          ]) and covers("public_exit_requests_signal_and_returns_the_fallback"; [
            "all five signal calls return errors", "all five signal calls succeed and return",
            "nonterminal status", "normal exit status"
          ]) and covers("signal_receipt_matches_linux_abi"; [
            "non-EINTR errno preserved", "EINTR ignores stale siginfo", "child change wakes the waiter",
            "SI_KERNEL job-control stop", "non-SI_KERNEL interrupt", "continue delivery", "ordinary signal delivery"
          ]) and covers("signal_setup_and_restore_match_linux_abi"; [
            "block failure", "setup failure with successful rollback", "setup error beats rollback error",
            "both restorations succeed", "mask restored after action failure", "mask restoration error",
            "action error beats mask error"
          ]) and
          owner_case("unchanged"; "unchanged rewrite releases tentative owners") and
          owner_case("both"; "both callback owners reach PreparedArgs") and
          owner_case("break"; "break releases a previously accepted owner") and
          owner_case("callback_error"; "callback error releases a previously accepted owner") and
          owner_case("validation_error"; "validation error releases accepted owners") and
          owner_case("first"; "only the first owner reaches PreparedArgs") and
          owner_case("second"; "only the second owner reaches PreparedArgs")
        ' "$out/standalone.json" "$out/dependencies.json" "$out/archive-fields.json" "$out/exit-status.json" "$out/sigwaitinfo.json" "$out/signal-restore.json"
      '';
}
