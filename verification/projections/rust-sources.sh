mkdir "$out"
cd ${RUST_SOURCE_GNU}
manifest=${VERIFICATION}/rust-sources.sha256
while read -r _ file; do
  [[ $file != /* && /$file/ != */../* ]]
  cmp -- "$file" ${RUST_SOURCE_MUSL}/"$file"
  install -Dm444 -- "$file" "$out/$file"
  sha256sum -- "$file"
done < "$manifest" > "$TMPDIR/checked"
cmp "$manifest" "$TMPDIR/checked"
