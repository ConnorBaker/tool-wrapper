{
  description = "Linux executable wrappers and reproducible artifact editing";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";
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
          pkgs,
          ...
        }:
        let
          verification = import ./nix/verification.nix { inherit pkgs; };
        in
        {
          packages = rec {
            default = tool-wrapper;
            install-adjacent-wrapper-hook = pkgs.makeSetupHook {
              name = "install-adjacent-wrapper-hook";
              propagatedBuildInputs = [ pkgs.diffutils ];
            } ./nix/install-adjacent-wrapper.sh;
            tool-wrapper = pkgs.callPackage ./nix/package.nix {
              inherit install-adjacent-wrapper-hook;
              formalTests = verification.tests;
            };
          };

          devShells.default = pkgs.mkShell (
            verification.environment
            // {
              inputsFrom = [ config.pre-commit.devShell ];
              packages = verification.shellTools ++ [
                pkgs.cargo
                pkgs.clippy
                pkgs.rustc
                pkgs.rustfmt
              ];
            }
          );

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
