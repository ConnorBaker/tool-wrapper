{ runCommand, rustLibSrc }:
runCommand "rust-response-stream" { } ''
  cd ${rustLibSrc}
  mkdir -p "$out"

  # The Result residual applies From. The conversion ignores the allocation
  # details and routes the selected kind through Repr::new_simple.
  sed -n '2193p' core/src/result.rs | grep -Fq 'Err(e) => Err(From::from(e))'
  sed -n '242p' alloc/src/io/error.rs | grep -Fq 'from(_: crate::collections::TryReserveError)'
  sed -n '244s/ErrorKind::\(.*\)\.into()/Category::\1/p' alloc/src/io/error.rs > "$out/reserve_kind.rs"
  sed -n '219s/Error { repr: Repr::\(.*\) }/E::\1/p' core/src/io/error.rs > "$out/new_simple.rs"

  # The packed branch specializes usize to u64. Keep both its shifts
  # and the preceding OS tag. NonNull preserves the nonzero address.
  sed -n '11p' core/src/io/error.rs | grep -Fq 'target_pointer_width = "64"'
  {
    echo 'verus_proof_expr!({'
    sed -n '112p;115,116p;185p;251s/ptr.as_ptr().addr()/utagged/p;252s/match \(.*\) {/let tag = \1;/p;258p' \
      core/src/io/error/repr_bitpacked.rs | sed 's/const /let /;s/usize/u64/g'
    echo 'bits!=0 && tag!=TAG_OS && tag==TAG_SIMPLE && kind_bits==kind'
    echo '})'
  } > "$out/simple_bits.rs"

  # Project successful Box and CustomOwner transfers to the fields they
  # preserve. Type identity and validity of live pointers remain external.
  sed -n '557p' alloc/src/boxed/convert.rs | grep -Fq 'Box::new(err)'
  sed -n '49p' alloc/src/io/error.rs | grep -Fq 'Self::from_custom_owner(custom)'
  {
    echo '{'
    sed -n '46s/custom_owner_from_box(\(.*\), \(.*\)\.into())/(\1, \2)/p' alloc/src/io/error.rs
    sed -n '232s/Error { repr: Repr::\(.*\) }/E::\1/p' core/src/io/error.rs
    echo '}'
  } > "$out/new_custom.rs"

  # Error::new(kind, &str) owns a StringError. Its Display delegates to str, as
  # does const_error!'s SimpleMessage. With no width or precision the only
  # formatting call writes the unchanged string.
  sed -n '639p' alloc/src/boxed/convert.rs | grep -Fq 'From::from(String::from(err))'
  sed -n '3151p' alloc/src/string.rs | grep -Fq 's.to_owned()'
  sed -n '251p' alloc/src/str.rs | grep -Fq 'String::from_utf8_unchecked(self.as_bytes().to_owned())'
  sed -n '595s/Box::new(\(.*\)(err))/Payload::\1(text)/p' alloc/src/boxed/convert.rs > "$out/string.rs"
  sed -n '584p' alloc/src/boxed/convert.rs | grep -Fq 'fmt::Display::fmt(&self.0, f)'
  sed -n '2749p' alloc/src/string.rs | grep -Fq 'fmt::Display::fmt(&**self, f)'
  sed -n '2967p' core/src/fmt/mod.rs | grep -Fq 'f.pad(self)'
  sed -n '1912p' core/src/fmt/mod.rs | grep -Fq '(flags::WIDTH_FLAG | flags::PRECISION_FLAG) == 0'
  sed -n '1913p' core/src/fmt/mod.rs | grep -Fq 'return self.buf.write_str(s);'
  sed -n '195p' core/src/io/error.rs | grep -Fq 'Error::from_static_message('
  sed -n '196p' core/src/io/error.rs | grep -Fq 'SimpleMessage { kind: $kind, message: $message }'
  sed -n '265s/Self { repr: Repr::\(.*\) }/Self::\1/p' core/src/io/error.rs > "$out/constant.rs"

  # Wrapping byte offsets act modulo 2^64. The static message pointer is
  # untagged. Retain both declared alignments and the shared decoder.
  {
    echo 'verus_proof_expr!({'
    sed -n '165s/.*align(\([0-9]*\)).*/let static_align = \1u64;/p;584s/.*align(\([0-9]*\)).*/let align = \1u64;/p' core/src/io/error.rs
    sed -n -e '112,116p' -e '148s/p\.wrapping_add(\(.*\))\.cast::<()>()/(p + \1) as u64/p' \
      -e '202s/unsafe { NonNull::new_unchecked(m as \*const _ as \*mut ()) }/p/p' \
      -e '251s/ptr.as_ptr().addr()/if boxed { tagged } else { ptr }/p;252s/match \(.*\) {/let tag = \1;/p' \
      -e '279s/ptr.as_ptr().wrapping_byte_sub(\(.*\)).cast::<Custom>()/(bits - \1) as u64/p' \
      core/src/io/error/repr_bitpacked.rs | sed 's/const /let /;s/usize/u64/g'
    echo 'if boxed { p % align == 0 ==> bits!=0 && tag!=TAG_OS && tag!=TAG_SIMPLE && tag!=TAG_SIMPLE_MESSAGE && tag==TAG_CUSTOM && custom==p }'
    echo 'else { p!=0 && p % static_align == 0 ==> tag!=TAG_OS && tag!=TAG_SIMPLE && tag==TAG_SIMPLE_MESSAGE && bits==p }'
    echo '})'
  } > "$out/pointer_bits.rs"

  # Project raw_os_error, get_ref, kind and the literal Display observations.
  sed -n '322p' core/src/io/error.rs | grep -Fq 'ErrorData::Os(i) => Some(i),'
  sed -n '361p' core/src/io/error.rs | grep -Fq 'ErrorData::Os(..) => None,'
  sed -n '1074p' core/src/io/error.rs | grep -Fq 'v == ($Enum::$Variant as _) => Some($Enum::$Variant)'
  for arm in Simple Custom SimpleMessage; do
    {
      echo '('
      sed -n '323,325p;362,364p;476,478p;528p;530p' core/src/io/error.rs | \
        sed -n "s/^ *ErrorData::$arm(.*) => //p" | \
        sed -e 's/c\.error_ref()/custom.1/;s/c\.kind/custom.0/;s/m\.kind/msg.0/' \
          -e 's/fmt::Display::fmt(custom\.1, fmt)/string_bytes(custom.1)/;s/msg\.message\.fmt(fmt)/Some(msg.1)/'
      if test "$arm" = Simple; then echo None; fi
      echo ')'
    } > "$out/$(echo "$arm" | tr A-Z a-z).rs"
  done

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
      -e 's/buf.try_reserve(PROBE_SIZE)?/buf.try_reserve(PROBE_SIZE).map_err(reserve_error::<R::Error,_>)?/' \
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
