{
  runCommand,
  gnuSrc,
  muslSrc,
  rustLibSrc,
  vendor,
  xz,
}:
runCommand "native-unlink-branches" { nativeBuildInputs = [ xz ]; } ''
  mkdir -p "$out"
  bash ${./native-unlink.sh} ${gnuSrc} ${muslSrc} ${rustLibSrc}/std/src ${vendor} "$out"
''
