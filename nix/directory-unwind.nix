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
    RUNTIME_SHELL = pkgs.runtimeShell;
    CARGO_BIN = "${pkgs.cargo}/bin/cargo";
    nativeBuildInputs = [
      pkgs.binutils
      pkgs.python3
      pkgs.stdenv.cc
    ];
  }
  ''
    bash ${../verification}/check-directory-unwind.sh ${buildArgs pkgs} ${buildArgs pkgs.pkgsStatic}
  ''
