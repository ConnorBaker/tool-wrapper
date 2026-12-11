{
  runCommand,
  gnuSrc,
  muslSrc,
  staticRustLibSrc,
  vendor,
  xz,
}:
runCommand "native-unlink-branches" { nativeBuildInputs = [ xz ]; } ''
  mkdir -p "$out"
  bash ${./native-unlink.sh} ${gnuSrc} ${muslSrc} ${staticRustLibSrc}/std/src ${vendor} "$out"
''
