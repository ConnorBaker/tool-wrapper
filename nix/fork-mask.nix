{
  runCommand,
  gnuSrc,
  muslSrc,
  xz,
}:
runCommand "native-fork-mask" { nativeBuildInputs = [ xz ]; } ''
  mkdir -p "$out"
  bash ${./fork-mask.sh} ${gnuSrc} ${muslSrc} "$out"
''
