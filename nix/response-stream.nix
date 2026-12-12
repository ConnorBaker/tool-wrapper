{ runCommand, rustPlatform }:
runCommand "rust-response-stream" { } ''
  cd ${rustPlatform.rustLibSrc}
  sha256sum --check --strict <<'EOF'
  41822cb262712d9657e6d600b1eda8b6203fabf051e9a468440c34312a6f6ccc  alloc/src/io/error.rs
  84931b2d0951b296805b6eb26c7c8d414796aacff32018fae8062c4c85dbfef2  alloc/src/io/read.rs
  f5a6965c6de65d94de0aed8848d3e02e5d6f05d8b1245f31d1c8c19ec24a82c0  alloc/src/io/util.rs
  9b645a64c42cf560e8ce58e7861c46424264a72cd9f441e080850757631ca93d  core/src/io/util.rs
  EOF
  sed -n '244p' alloc/src/io/error.rs | grep -Fq 'ErrorKind::OutOfMemory.into()'
  mkdir -p "$out"
  read=alloc/src/io/read.rs
  util=alloc/src/io/util.rs

  # Bind Take's borrowed reader as an explicit argument and retain its cap.
  sed -n '593p' "$read" | grep -Fq 'take(self, limit)'
  sed -n '689p' core/src/io/util.rs | sed 's/inner, limit, len: limit/limit/' > "$out/take.rs"
  sed -n '291p' "$read" | sed 's/self, buf, None/\&mut take, source, buf/' > "$out/read_to_end.rs"
  sed -n '780s/.*{ \(.*\) }.*/\1/p' "$read" > "$out/default_buffer_size.rs"
  sed -n '852s/.*= \(.*\);/\1/p' "$read" > "$out/probe_size.rs"

  {
    echo '{'
    sed -n '237,246p' "$util" | sed \
      -e 's/cmp::min/std::cmp::min/' \
      -e 's/self.inner.read(\&mut buf\[\.\.max\])/inner.read(buf, max)/'
    echo '}'
  } > "$out/take_read.rs"
  {
    echo '{'
    sed -n '250,303p' "$util" | sed \
      -e 's/BorrowedBuf::from(unsafe { \&mut buf.as_mut()\[\.\.limit\] })/buf.subcursor(limit)/' \
      -e 's/unsafe { sliced_buf.set_init() }/sliced_buf.set_init()/' \
      -e 's/self.inner.read_buf/inner.read_buf/' \
      -e 's/sliced_buf.unfilled()/\&mut sliced_buf/' \
      -e 's/let unfilled_before_advance = unsafe { buf.as_mut() };/buf.initialize_tail(limit);/' \
      -e '/unfilled_before_advance\[limit\.\.\].write_filled(0);/d' \
      -e 's/unsafe { buf.set_init() }/buf.set_init()/' \
      -e '/^[[:space:]]*unsafe {$/d' \
      -e 's/buf.advance(filled);/buf.advance(filled, verus_exec_expr!(Ghost(sliced_buf.bytes@)));/' \
      -e '/buf.advance(filled/ { n; d; }' \
      -e 's/buf.reborrow()/buf/'
    echo '}'
  } > "$out/take_read_buf.rs"

  # Select the standard Linux build with the global allocation handler. The
  # allocator and the borrowed cursor operations supply the memory facts.
  {
    echo 'verus_exec_expr!({'
    sed -n '855,857p' "$read" | sed 's/loop {/loop/'
    cat <<'EOF'
      invariant
        pending(history,source), source.fd()==old(source).fd(), !buf.reservation_failed(),
      source.scope() == scope,
        old_contents == buf.bytes(), old_room == buf.room(), valid(buf), r.limit == old_limit,
        collected(source.reads()) == before_reads,
      decreases source.interruptions_left(),
    {
  EOF
    echo '            let ghost before=*source;'
    sed -n '867p' "$read" | sed 's/match r.read(\&mut probe) {/let status=r.read(source, \&mut probe);/'
    echo '            proof {advance(history,&before,source);} match status {'
    sed -n '868p' "$read"
    sed -n '878p' "$read" | sed 's/buf.extend_from_slice(\&probe\[\.\.n\])/buf.extend(\&probe, n)/'
    echo '          proof { assert(collected(source.reads()) =~= collected(history)+buf.bytes()); }'
    sed -n '881,886p' "$read" | sed 's/e.is_interrupted()/R::interrupted(e)/'
    echo '})'
  } > "$out/small_probe.rs"

  # Check the inner retry loop at a fresh cursor, keeping it independent
  # of allocation and growth of the enclosing vector.
  {
    echo 'verus_exec_expr!({'
    sed -n '946p' "$read" | sed 's/let result = loop {/loop/'
    cat <<'EOF'
      invariant
        pending(history,source), source.scope()==old(source).scope(), source.fd()==old(source).fd(),
        cursor.valid(), cursor.used==0, cursor.available==old(cursor).available,
        collected(source.reads())==collected(old(source).reads()), r.limit==old(r).limit,
      decreases source.interruptions_left(),
    {
      let ghost before=*source;
  EOF
    sed -n '947p' "$read" | sed 's/match r.read_buf(cursor.reborrow()) {/let status = r.read_buf(source, cursor);/'
    echo '      proof { advance(history,&before,source); } match status {'
    sed -n '948,953p' "$read" | sed -e 's/e.is_interrupted()/R::interrupted(\&e)/' -e 's/break res/return res/'
    echo '})'
  } > "$out/retry.rs"

  # The pinned Read default passes no size hint. Keep its probe, reserve,
  # retry, commit and return branches, and add invariants at the two loops.
  {
    echo 'verus_exec_expr!({'
    sed -n '841,842p' "$read"
    printf '%s\n' '    let size_hint: Option<usize> = None;' '    let mut max_read_size: usize = DEFAULT_BUF_SIZE;'
    sed -n '850,852p;889,898p' "$read" | sed \
      -e 's/small_probe_read(r, buf)/small_probe_read(r, source, buf, Ghost(history), Ghost(original_limit))/' \
      -e 's/^    loop {/    loop/'
    cat <<'EOF'
      invariant
        pending(history,source), source.fd()==old(source).fd(), !buf.reservation_failed(), max_read_size > 0,
      source.scope() == scope,
        valid(buf), start_len == 0,
        initialized(buf, init_until),
        accounts(r, source, buf, prior, original_limit),
      decreases r.limit,
  {
  EOF
    sed -n '899,904p' "$read" | sed \
      -e 's/buf.spare_capacity_mut().len()/buf.capacity() - buf.len()/' \
      -e 's/small_probe_read(r, buf)/small_probe_read(r, source, buf, Ghost(history), Ghost(original_limit))/'
    sed -n '905,944p' "$read" | sed \
      -e 's/buf.spare_capacity_mut().len()/buf.capacity() - buf.len()/' \
      -e 's/const { assert!(PROBE_SIZE >= char::MAX_LEN_UTF8) }/assert!(PROBE_SIZE >= 4);/' \
      -e '/let mut spare = buf.spare_capacity_mut();/d' \
      -e '/spare = \&mut spare\[/d' \
      -e "s/let mut read_buf: BorrowedBuf<'_, u8> = spare.into();/let mut cursor = Cursor::empty(buf_len);/" \
      -e 's/unsafe { read_buf.set_init() }/cursor.set_init()/'
    echo '        let result = retry(r,source,&mut cursor,Ghost(history));'
    sed -n '954,961p' "$read" | sed 's/read_buf.is_init()/cursor.is_init()/'
    sed -n '962p;964p' "$read"
    sed -n '965p' "$read" | sed 's/buf.set_len(new_len);/buf.set_len(new_len, \&cursor);/'
    cat <<'EOF'
            proof {
                assert(collected(source.reads()) =~= prior+buf.bytes());
                assert(accounts(r,source,buf,prior,original_limit));
            }
  EOF
    sed -n '967,994p' "$read"
    echo '})'
  } > "$out/default_read_to_end.rs"
''
