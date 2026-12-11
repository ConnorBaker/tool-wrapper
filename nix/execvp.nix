{
  gnuSrc,
  muslSrc,
  python3,
  runCommand,
}:
runCommand "pinned-execvp" { nativeBuildInputs = [ python3 ]; } ''
  python3 ${./execvp.py} ${gnuSrc} ${muslSrc} "$out"
''
