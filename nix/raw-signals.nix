{
  runCommand,
  gnuSrc,
  muslSrc,
  linuxSrc,
  vendor,
  xz,
}:
runCommand "native-raw-signals" { nativeBuildInputs = [ xz ]; } ''
  mkdir -p "$out"
  bash ${./raw-signals.sh} ${gnuSrc} ${muslSrc} ${linuxSrc} ${vendor} "$out"
''
