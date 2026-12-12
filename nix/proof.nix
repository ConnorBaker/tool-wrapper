{
  pkgs,
  rust-bin,
  src,
}:

let
  inherit (pkgs.stdenv.hostPlatform) system;
  vendor = pkgs.rustPlatform.importCargoLock { lockFile = ../Cargo.lock; };
  # Verify verbatim blocks from the locked archive reader. Changed offsets or
  # surrounding control flow require reviewing the entire source hash.
  archiveBranches = pkgs.runCommand "object-0.41.0-archive-branches" { } ''
    reader=${vendor}/object-0.41.0/src/read/archive.rs
    echo "08d1a86570bc6a8a3c18b578ce39c096b6e5a2e1116911814aa4e4014aa9584a  $reader" | sha256sum --check --strict
    mkdir -p "$out"
    block() { { echo '{'; sed -n "$1" "$reader"; echo '}'; } > "$out/$2.rs"; }
    sha256sum --check --strict <<'EOF'
    3b54fde7851f3bc39a17866d3ef7230bb7591d465cdf1c2d63019ece8e8ca983  ${vendor}/object-0.41.0/src/archive.rs
    051704ef1f34f6dd31616289053f936e454a2ca7a4322a0e82b870bafb8efcdf  ${vendor}/object-0.41.0/src/ebcdic.rs
    EOF
    {
      echo '{'
      sed -n '87,105p' "$reader" | sed 's/archive:://g;s/Self::parse_aixbig(data)/outside_thin()/;s/Self::parse_zos(data)/outside_thin()/'
      echo 'Ok((len,tail,thin)) }'
    } > "$out/prefix.rs"
    block '123,127p' probe
    block '145,213p' admission
    block '352,356p' lookup
    block '492,495p' inline
    block '498,522p' member_storage
    {
      echo '{'
      sed -n '465,467p' "$reader" |
        sed 's/let header = data/data/;s/read::<archive::Header>(offset)/read_header(at)/;s/read_error("Invalid archive member header")?;/read_error("Invalid archive member header")/'
      echo '}'
    } > "$out/header_member.rs"
    block '739,743p' data
    sed -n '998,1014p' "$reader" > "$out/decimal.rs"
    # Ordinary inline names have an exhaustive 16-byte Kani proof. Use that
    # result for this leaf when compiling the common-header routing in Verus.
    {
      echo '{'
      sed -n '468,491p' "$reader"
      echo 'inline_name(header.name)'
      sed -n '496p' "$reader"
      echo 'Ok(Decoded {name,header_file_size,file_offset,file_size}) }'
    } > "$out/fields.rs"
    block '1052,1064p' sysv_full
    block '1076,1083p' bsd_name
    sed -n '1051,1065p' "$reader" > "$out/extended_name.rs"
    reader=${vendor}/object-0.41.0/src/read/read_ref.rs
    echo "a184ec6e27b724e4ad7f93ca8a174efce2057f6878c9f664f19882a2c458ed02  $reader" | sha256sum --check --strict
    block '70,72p' advance
    {
      echo '{'
      sed -n '86,89p' "$reader" |
        sed 's/mem::size_of::<T>()/crate::header::LENGTH/;s/from_bytes(bytes)/header_from_bytes(bytes, 0)/'
      echo '}'
    } > "$out/header_read_ref.rs"
    reader=${vendor}/object-0.41.0/src/pod.rs
    echo "824c596f33ba4c19c2bba92d5de48a72748e32143e22e963a831541a7a4c6e42  $reader" | sha256sum --check --strict
    {
      echo '{'
      sed -n '34,44p' "$reader" |
        sed 's/mem::size_of::<T>()/crate::header::LENGTH/;s/data.as_ptr()/address/;s/mem::align_of::<T>()/1/;s/let val = unsafe { \&\*ptr.cast() };/let val = data.get(..size).ok_or(())?;/'
      echo '}'
    } > "$out/header_pod.rs"
  '';
  elfFields = pkgs.runCommand "object-0.41.0-elf-fields" { } ''
    cd ${vendor}/object-0.41.0/src
    sha256sum --check --strict <<'EOF'
    824c596f33ba4c19c2bba92d5de48a72748e32143e22e963a831541a7a4c6e42  pod.rs
    b66d30772f2fc1959d99356e013bc334435bef91a6157f782244ca6e411975cd  read/elf/file.rs
    42eec2c733405b8e50fb48141591ad76c9667173581e6e67e2b0a5348d48ada5  read/elf/section.rs
    9ad01048a772ab526f6d4d27436b9ddeb4ce07ea541bf5f327619d4d076bb92b  read/util.rs
    a184ec6e27b724e4ad7f93ca8a174efce2057f6878c9f664f19882a2c458ed02  read/read_ref.rs
    11aa14d819cdffea5620e639453276ba826f285018cfce8b079ea0d149d68bc1  elf.rs
    e0f3ae7d66cefccace217bc7e4de02ffd3697c5d66be118f108f283a3fabe6cc  endian.rs
    6ae9620401e973778ade017bc00edfbdd41659bf550d7a6587212c085d0da6af  constants.rs
    EOF
    mkdir -p "$out"
    block() { { echo '{'; sed -n "$1" "$reader"; echo '}'; } > "$out/$2.rs"; }
    reader=read/read_ref.rs
    { echo '{'; sed -n '143,152p' "$reader" | sed '
      s/range\.\(start\|end\)\.try_into().map_err(|_| ())?/coordinate(range.\1)?/;
      s/self\.get(start\.\.end)/slice_get(data,start,end)/;
      s/bytes\.get(\.\.len)/slice_get(bytes,0,len)/'; echo '}'; } > "$out/slice_read_until.rs"
    reader=read/elf/file.rs
    # Replace generic POD dispatch by its exact ELF64 positioned-read contract.
    { echo '{'; sed -n '595,602p' "$reader" | sed 's/\.read_at::<Self>(0)/.read_header_at(0, state)/'; echo '}'; } > "$out/header_parse.rs"
    block '609,615p' header_supported
    { echo '{'; sed -n '635p' "$reader" | sed 's/Self::Endian/LittleEndian/'; echo '}'; } > "$out/header_endian.rs"
    block '619p' is_class_32
    block '623p' is_class_64
    block '627p' is_little_endian
    block '631p' is_big_endian
    block '943p' is_type_64
    { echo '{'; sed -n '956p' "$reader" | sed 's/\&self.e_ident/self/'; echo '}'; } > "$out/e_ident.rs"
    # The native Rust compiler checks these offsets against the actual POD fields.
    {
      echo 'verus! { #[allow(non_upper_case_globals)] pub(super) mod layout {'
      sed -nE '/^    field_layout!/,/^    \);$/{
        /field_layout!|\);/d; s/[[:space:]]+//g; s/,/\n/g;
        s/([a-z_]+):([0-9]+)/pub const \1: usize = \2;/g; p;
      }' ${../src/artifact/object_elf.rs}
      sed -nE 's/^    (ELFCLASS32|ELFCLASS64|ELFDATA2LSB|ELFDATA2MSB|EV_CURRENT) = ([0-9]+),/pub const \1: u8 = \2;/p' elf.rs
      test "$(sed -n '/^pub const ELFMAG:/p' elf.rs)" = "pub const ELFMAG: [u8; 4] = [0x7f, b'E', b'L', b'F'];"
      echo '} }'
    } > "$out/layout.rs"
    getter() {
      awk -v method="    fn $1(" '
        index($0, method) == 1 { active=1; next }
        active && /^    }/ { exit }
        active { print }
        END { if (!active) exit 1 }
      ' "$2"
    }
    raw_getter() {
      getter "$1" "$2" |
        sed -E 's/self\.([a-z_]+)\.get\(endian\)/read_value!('"$3"', layout::\1, '"$4"')/'
    }
    sed -n '931,$p' read/elf/file.rs > "$TMPDIR/header_fields"
    sed -n '1262,$p' read/elf/section.rs > "$TMPDIR/row_fields"
    decoded_getters() {
      local receiver="$1" source="$2"
      shift 2
      echo "impl $receiver {"
      for pair; do
        local field="''${pair%:*}" type="''${pair#*:}"
        echo "fn $field(&self, _: LittleEndian) -> (r: $type) ensures r == self.$field, {"
        getter "$field" "$source" | sed 's/\.get(endian)//'
        echo '}'
      done
      echo '}'
    }
    {
      echo 'verus! {'
      decoded_getters Header "$TMPDIR/header_fields" e_shoff:u64 e_phoff:u64 e_shentsize:u16 \
        e_phentsize:u16 e_shnum:u16 e_phnum:u16 e_shstrndx:u16
      decoded_getters Zero "$TMPDIR/row_fields" sh_size:u64 sh_link:u32 sh_info:u32
      echo '}'
    } > "$out/table_fields.rs"
    for pair in e_type:u16 e_machine:u16 e_version:u32 e_ehsize:u16; do
      field=''${pair%:*}
      { echo '{'; raw_getter "$field" "$TMPDIR/header_fields" 'bytes' "''${pair#*:}"; echo '}'; } > "$out/$field.rs"
    done
    {
      echo 'verus! { impl WireRow {'
      for pair in sh_name:32 sh_type:32 sh_flags:64 sh_offset:64 sh_size:64; do
        field=''${pair%:*}
        width=''${pair#*:}
        echo "pub(crate) fn $field(&self, _: LittleEndian) -> (r: u$width)"
        echo "ensures r == vstd::bytes::spec_u''${width}_from_le_bytes(self.0@.subrange(layout::$field as int, layout::$field + $((width / 8)))), {"
        raw_getter "$field" "$TMPDIR/row_fields" '\&self.0' "u$width"
        echo '}'
      done
      echo '} }'
    } > "$out/row_fields.rs"
    # Pass the same verification state through positioned reads, including
    # calls from one locked dependency method into another.
    state() {
      sed -e 's/(endian, data)/(endian, data, state)/g' \
        -e 's/\.read_at(shoff)/.read_at(shoff, state)/' \
        -e 's/\.read_slice_at(\([^)]*\))/.read_slice_at(\1, state)/' \
        -e 's/\.read_bytes_at(offset, size)/.read_bytes_at(offset, size, state)/'
    }
    body() {
      {
        echo '{'
        sed -n "$1" "$reader" | sed \
          -e 's/mem::size_of::<Self::SectionHeader>()/SECTION_WIDTH/g' \
          -e 's/Ok(\&\[\])/Ok(None)/g; s/\.map(Some)/.map(some)/; /^[[:space:]]*\.into()$/d' \
          -e 's/self\.0/self/g; s/SHN_HIRESERVE, !0/SHN_HIRESERVE, u16::MAX/'
        echo '}'
      } > "$out/$2.rs"
    }
    body '647,659p' section_zero
    block '666,674p' program_count
    body '681,694p' section_count
    block '705,719p' name_index
    # The proof uses the exact byte borrow behind the typed slice. A
    # successful empty slice requests no file bytes in these object methods.
    body '759,775p' section_table
    { echo '{'; sed -n '786,787p' "$reader" |
      sed 's/|index| SectionIndex(index as usize)/to_section_index/'; echo '}'; } > "$out/section_strings_index.rs"
    reader=elf.rs
    body '974,978p' direct_index
    body '983p' special_index
    body '988,989p' reserved_index
    reader=read/elf/section.rs
    block '722,724p' row_name
    block '751,755p' row_file_range
    block '767,772p' row_data
    sed -i 's/\.read_error("Invalid ELF section size or offset")/.map(Slice::bytes).read_error("Invalid ELF section size or offset")/' "$out/row_data.rs"
    for fragment in section_zero program_count section_count name_index section_table section_strings_index row_data; do
      state < "$out/$fragment.rs" > "$out/$fragment.tmp"
      mv "$out/$fragment.tmp" "$out/$fragment.rs"
    done
    reader=read/util.rs
    { echo '{'; sed -n '311,317p' "$reader" |
        sed '/data: StringTableData::Lazy {/d; /^            },$/d; s/SkipDebugList(\(.*\))/\1/'; echo '}'; } > "$out/string_table_lazy.rs"
    { echo '{'; sed -n '325,326p' "$reader" | sed 's/data\.read_bytes_at_until(/read_slice_until(data, /'; echo '}'; } > "$out/lazy_name.rs"
    reader=read/read_ref.rs
    { echo '{'; sed -n '70,72p' "$reader" | sed 's/self\.read_bytes_at(\*offset, size)/self.0.read_bytes_at(*offset, size, state)/'; echo '}'; } > "$out/typed_read_bytes.rs"
    { echo '{'; sed -n '98p' "$reader" | sed 's/\.read(\&mut offset)/.read(\&mut offset, state)/'; echo '}'; } > "$out/typed_read_at.rs"
    { echo '{'; sed -n '123p' "$reader" | sed 's/\.read_slice(\&mut offset, count)/.read_slice(\&mut offset, count, state)/'; echo '}'; } > "$out/typed_read_slice_at.rs"
    # Specialize the ReadRef wire widths and delegate to the POD guards below.
    typed() {
      {
        echo '{'
        sed -n "$1" "$reader" | sed \
          -e 's/mem::size_of::<T>()/WIDTH/g' \
          -e 's/WIDTH\.try_into().map_err(|_| ())?/WIDTH as u64/' \
          -e '/\.try_into()/d; s/\.ok_or(())?$/.ok_or(Error::Malformed)? as u64;/; /\.map_err(|_| ())?;/d' \
          -e 's/\.read_bytes(offset, size)/.read_bytes(offset, size, state)/' \
          -e 's/from_bytes(bytes)/Self::cast_one(bytes)/; s/slice_from_bytes(bytes, count)/Self::cast_slice(bytes, count)/'
        echo '}'
      } > "$out/$2.rs"
    }
    typed '86,89p' typed_read
    typed '107,114p' typed_read_slice
    reader=pod.rs
    # Keep the size, checked multiplication, tail lookup and alignment guards.
    # The source slice supplies the raw base. Interpret &* and from_raw_parts
    # with the same typed prefix constructor and a modeled thin-pointer cast.
    pod() {
      {
        echo '{'
        echo 'let data = source.bytes();'
        sed -n "$1" "$reader" | sed \
          -e 's/mem::size_of::<T>()/WIDTH/g; s/mem::align_of::<T>()/ALIGN/g' \
          -e 's/let ptr = data.as_ptr();/let ptr = R::byte_base(source);/' \
          -e 's/unsafe { \&\*ptr.cast() }/R::borrow_prefix::<WIDTH,ALIGN>(source, ptr as *const [u8; WIDTH], 1)/' \
          -e 's/unsafe { slice::from_raw_parts(ptr.cast(), count) }/R::borrow_prefix::<WIDTH,ALIGN>(source, ptr as *const [u8; WIDTH], count)/'
        echo '}'
      } > "$out/$2.rs"
    }
    pod '34,44p' pod_single
    pod '77,87p' pod_slice
    reader=endian.rs
    block '218p' little_endian
    block '223p' little_endian_is_big
    # Each Wrap specialization preserves the inner scalar on projection.
    test "$(sed -n '35p;46p' constants.rs | tr -d '[:space:]')" = 'Self(inner)inner'
    {
      echo 'verus! { impl LittleEndian {'
      for pair in 16:41,45p 32:51,55p 64:61,65p; do
        width=''${pair%:*}
        params="(self, n: [u8; $((width / 8))]) -> (r: u$width)"
        law="ensures r == vstd::bytes::spec_u''${width}_from_le_bytes(n@), {"
        echo "fn read_u$width$params $law"
        # The unselected primitive must remain unreachable on LittleEndian.
        sed -n "''${pair#*:}" "$reader" |
          sed 's/u'"$width"'::from_be_bytes(n)/{ proof { assert(false); } 0 }/'
        echo '}'
        echo "pub(super) fn get_u$width$params $law"
        sed -n '/pub fn get(self, e: E) -> T {/{ n; /e\.read_u'"$width"'(/p; }' "$reader" |
          sed 's/T::from_inner(\(.*\))/\1/; s/e\./self./; s/self\.0/n/'
        echo '}'
      done
      echo '} }'
    } > "$out/scalars.rs"
  '';
  memchrSearch = pkgs.callPackage ./memchr-search.nix { inherit vendor; };
  nativeArtifactMutation = pkgs.callPackage ./artifact-mutation.nix { inherit vendor; };
  archiveApi = pkgs.callPackage ./archive-api.nix {
    staticRustLibSrc = pkgs.pkgsStatic.rustPlatform.rustLibSrc;
  };
  archiveMetadata = pkgs.callPackage ./archive-metadata.nix { inherit vendor; };
  nativeElfEditor = pkgs.callPackage ./elf-editor.nix {
    staticRustLibSrc = pkgs.pkgsStatic.rustPlatform.rustLibSrc;
  };
  nativeArtifactRead = pkgs.callPackage ./artifact-read.nix { inherit vendor; };
  unixFileExt = pkgs.callPackage ./exact-read.nix { };
  responseStream = pkgs.callPackage ./response-stream.nix { };
  responseOpen = pkgs.callPackage ./response-open.nix { inherit vendor; };
  responseStage = pkgs.callPackage ./response-stage.nix {
    inherit vendor;
    staticRustLibSrc = pkgs.pkgsStatic.rustPlatform.rustLibSrc;
  };
  responseWalker = pkgs.callPackage ./response-walker.nix { };
  publicValues = pkgs.callPackage ./public-values.nix {
    inherit muslSrc;
    gnuSrc = pkgs.glibc.src;
    staticRustLibSrc = pkgs.pkgsStatic.rustPlatform.rustLibSrc;
  };
  publicFiles = pkgs.callPackage ./public-files.nix {
    inherit muslSrc vendor;
    gnuSrc = pkgs.glibc.src;
    staticRustLibSrc = pkgs.pkgsStatic.rustPlatform.rustLibSrc;
  };
  libraryEntry = pkgs.callPackage ./library-entry.nix { };
  reportCli = pkgs.callPackage ./report-cli.nix {
    staticRustLibSrc = pkgs.pkgsStatic.rustPlatform.rustLibSrc;
  };
  publicProducer = pkgs.callPackage ./public-producer.nix {
    staticRustLibSrc = pkgs.pkgsStatic.rustPlatform.rustLibSrc;
  };
  execvp = pkgs.callPackage ./execvp.nix {
    inherit muslSrc;
    gnuSrc = pkgs.applyPatches { inherit (pkgs.glibc) src patches; };
  };
  nativeInvocation = pkgs.callPackage ./native-invocation.nix {
    inherit src vendor muslSrc;
    gnuSrc = pkgs.glibc.src;
    staticRustLibSrc = pkgs.pkgsStatic.rustPlatform.rustLibSrc;
  };
  publicPublication = pkgs.callPackage ./public-publication.nix { inherit src; };
  nativeReservation = pkgs.callPackage ./native-reservation.nix {
    inherit muslSrc vendor src;
    gnuSrc = pkgs.glibc.src;
    staticRustLibSrc = pkgs.pkgsStatic.rustPlatform.rustLibSrc;
  };
  nativeCommit = pkgs.callPackage ./native-commit.nix {
    inherit muslSrc src vendor;
    gnuSrc = pkgs.glibc.src;
    staticRustLibSrc = pkgs.pkgsStatic.rustPlatform.rustLibSrc;
  };
  nativePathStatus = pkgs.callPackage ./native-path-status.nix {
    inherit muslSrc;
    gnuConfigureFlags = pkgs.glibc.configureFlags;
    gnuSrc = pkgs.glibc.src;
    staticRustLibSrc = pkgs.pkgsStatic.rustPlatform.rustLibSrc;
  };
  nativeUnlink = pkgs.callPackage ./native-unlink.nix {
    inherit muslSrc vendor;
    gnuSrc = pkgs.glibc.src;
    staticRustLibSrc = pkgs.pkgsStatic.rustPlatform.rustLibSrc;
  };
  nativeForward = pkgs.callPackage ./native-forward.nix { inherit vendor; };
  scratchLease = pkgs.callPackage ./scratch-lease.nix {
    inherit vendor muslSrc;
    gnuSrc = pkgs.glibc.src;
    staticRustLibSrc = pkgs.pkgsStatic.rustPlatform.rustLibSrc;
  };
  rawSignals = pkgs.callPackage ./raw-signals.nix {
    inherit muslSrc vendor;
    gnuSrc = pkgs.glibc.src;
    linuxSrc = pkgs.fetchurl {
      url = "mirror://kernel/linux/kernel/v7.x/linux-7.3.tar.xz";
      hash = "sha256-hzY8JPEOBjIes2J2VSEJTpRHH2v/i84taz5A858ASVM=";
    };
  };
  forkMask = pkgs.callPackage ./fork-mask.nix {
    inherit muslSrc;
    gnuSrc = pkgs.glibc.src;
  };
  nativeSignals = pkgs.callPackage ./native-signals.nix { inherit src vendor; };
  nativeDiagnostic = pkgs.callPackage ./native-diagnostic.nix {
    inherit src vendor;
    staticRustLibSrc = pkgs.pkgsStatic.rustPlatform.rustLibSrc;
  };
  publicExec = pkgs.callPackage ./public-exec.nix { inherit src; };
  nativeParent = pkgs.callPackage ./native-parent.nix { };
  nativeChild = pkgs.callPackage ./native-child.nix { inherit vendor; };
  nativeWait = pkgs.callPackage ./native-wait.nix { inherit vendor; };
  nativePipes = pkgs.callPackage ./native-pipes.nix {
    inherit vendor muslSrc;
    gnuSrc = pkgs.glibc.src;
    staticRustLibSrc = pkgs.pkgsStatic.rustPlatform.rustLibSrc;
  };
  nativeGetpgrp = pkgs.callPackage ./native-getpgrp.nix {
    inherit muslSrc;
    gnuSrc = pkgs.glibc.src;
  };
  nativeGroup = pkgs.callPackage ./native-group.nix {
    inherit vendor;
    staticRustLibSrc = pkgs.pkgsStatic.rustPlatform.rustLibSrc;
  };
  nativeStop = pkgs.callPackage ./native-stop.nix {
    inherit muslSrc vendor;
    gnuSrc = pkgs.glibc.src;
  };
  nativeDelivery = pkgs.callPackage ./native-delivery.nix {
    inherit muslSrc vendor;
    gnuSrc = pkgs.glibc.src;
  };
  muslSrc = pkgs.applyPatches { inherit (pkgs.pkgsStatic.musl) src patches; };
  muslStartup = pkgs.callPackage ./musl-startup.nix {
    inherit src muslSrc;
    staticRustLibSrc = pkgs.pkgsStatic.rustPlatform.rustLibSrc;
  };
  preExec = pkgs.callPackage ./pre-exec.nix {
    inherit muslSrc vendor;
    gnuSrc = pkgs.glibc.src;
    staticRustLibSrc = pkgs.pkgsStatic.rustPlatform.rustLibSrc;
  };
  staticExit = pkgs.callPackage ./static-exit.nix {
    inherit muslSrc;
    staticRustLibSrc = pkgs.pkgsStatic.rustPlatform.rustLibSrc;
  };
  execTail = pkgs.callPackage ./process-runtime.nix {
    inherit muslSrc src;
    staticRustLibSrc = pkgs.pkgsStatic.rustPlatform.rustLibSrc;
  };
  # The model changes only UnsafeCell access and passes tracked permissions.
  onceCell = pkgs.runCommand "rust-once-cell-branches" { } ''
    once=${pkgs.rustPlatform.rustLibSrc}/core/src/cell/once.rs
    array=${pkgs.rustPlatform.rustLibSrc}/core/src/array/mod.rs
    echo "f094be8a858704da4cffbe5ca7ab40046caeceb685eba156964ecab60a70a38b  $once" | sha256sum --check --strict
    echo "96b713988c0a1659d698ff89f0c76f0ebb7f7a3e9a4bdfc5da0a3573e6c5353c  $array" | sha256sum --check --strict
    mkdir -p "$out"
    block() { echo '{'; sed -n "$1" "$once"; echo '}'; }
    block '47p' | sed 's/OnceCell { inner: UnsafeCell::new(None) }/PCell::new(None)/' > "$out/fresh.inc"
    block '159,160p' | sed -e 's/unsafe { \&mut \*self.inner.get() }/cell.borrow_mut(permission)/' \
      -e 's/Ok(slot.insert(value))/let _ = slot.insert(value);/' > "$out/native_insert.inc"
    block '151,160p' | sed -e 's/self.get()/self.get(st)/' \
      -e '/let slot = unsafe/d' -e 's/Ok(slot.insert(value))/Ok(self.insert(value,st))/' > "$out/try_insert.inc"
    block '192,194p' | sed -e 's/self.get_or_try_init(|| Ok::<T, !>(f()))/self.get_or_try_init(wrapped,want,st)/' \
      -e 's/Ok(val) => val,/Ok(val) => val, Err(()) => unreachable!(),/' > "$out/get_or_init.inc"
    block '267,270p' | sed -e 's/self.get()/self.get(st)/' \
      -e 's/self.try_init(f)/self.try_init(f,want,st)/' > "$out/get_or_try_init.inc"
    block '320,325p' | sed 's/self.try_insert(val)/self.try_insert(val,st)/' > "$out/try_init.inc"
    # Expand the pinned array Default to independently interpreted calls.
    grep -Fq '[$t::default(), $($ts::default()),*]' "$array"
    slots=$(sed -nE 's/^pub\(crate\) const SLOTS: usize = ([0-9]+);$/\1/p' ${../src/artifact/metadata_cache.rs})
    {
      echo '['
      seq 0 "$((slots - 1))" | sed 's/.*/fresh_index::<C>(verus_exec_expr!(Ghost(&))),/'
      echo ']'
    } > "$out/fresh_array.inc"
  '';
  nativeStoreScan = pkgs.callPackage ./store-scan.nix { };
  nativeArc = pkgs.callPackage ./native-arc.nix {
    inherit src;
    staticRustLibSrc = pkgs.pkgsStatic.rustPlatform.rustLibSrc;
  };
  nativeDirstream = pkgs.callPackage ./native-dirstream.nix {
    inherit muslSrc;
    gnuSrc = pkgs.glibc.src;
    staticRustLibSrc = pkgs.pkgsStatic.rustPlatform.rustLibSrc;
  };
  nativeFdopendir = pkgs.callPackage ./native-fdopendir.nix {
    inherit muslSrc;
    gnuSrc = pkgs.glibc.src;
  };
  verusVersion = "0.2026.11.29.f823b28";
  verusRust = rust-bin.stable."1.100.0".minimal;
  verusRelease =
    {
      aarch64-linux = {
        arch = "arm64";
        sha256 = "04d4734090552428266cf1b15435f0b604603c4b9ec02dbb1dd1120e62bc3e09";
      };
      x86_64-linux = {
        arch = "x86";
        sha256 = "1cb9ec46bb68674a46697f1abb50b2471eda7bd91604cc5fca616821678acb16";
      };
    }
    .${system};
  verus = pkgs.stdenvNoCC.mkDerivation {
    pname = "verus";
    version = verusVersion;
    src = pkgs.fetchurl {
      url = "https://github.com/verus-lang/verus/releases/download/release/${verusVersion}/verus-${verusVersion}-${verusRelease.arch}-linux.zip";
      inherit (verusRelease) sha256;
    };
    nativeBuildInputs = [
      pkgs.autoPatchelfHook
      pkgs.unzip
    ];
    buildInputs = [
      pkgs.stdenv.cc.cc.lib
      verusRust
    ];
    dontStrip = true;
    installPhase = ''
      mkdir -p "$out"
      cp -r . "$out"
    '';
  };
  kaniVersion = "0.68.0";
  kaniRust = rust-bin.nightly."2026-08-21".minimal;
  kaniArchive = "kani-${kaniVersion}-${pkgs.stdenv.hostPlatform.config}.tar.gz";
  kani = pkgs.stdenvNoCC.mkDerivation {
    pname = "kani";
    version = kaniVersion;
    src = pkgs.fetchurl {
      url = "https://github.com/model-checking/kani/releases/download/kani-${kaniVersion}/${kaniArchive}";
      hash =
        {
          aarch64-linux = "sha256-AELSaIvxVQJw3vSnnJaq7qE4YxgYy0q1SAEg8tUalCw=";
          x86_64-linux = "sha256-MuK0hNc+3gu/ZKLPCHnEJZQiSX2K7E7mfUSN6a54Q9M=";
        }
        .${system};
    };
    nativeBuildInputs = [ pkgs.autoPatchelfHook ];
    buildInputs = [
      pkgs.stdenv.cc.cc.lib
      kaniRust
    ];
    dontStrip = true;
    installPhase = ''
      mkdir -p "$out"
      cp -r . "$out"
      ln -s kani-driver "$out/bin/kani"
      ln -s ${kaniRust} "$out/toolchain"
    '';
  };
  installerBash = pkgs.applyPatches {
    name = "installer-bash-source";
    inherit (pkgs.bash) src patches patchFlags;
  };
  installerDiffutils = pkgs.applyPatches {
    name = "installer-diffutils-source";
    inherit (pkgs.diffutils) src patches;
  };
  installerComparison =
    pkgs.runCommand "installer-byte-comparison"
      {
        nativeBuildInputs = [
          verusRust
          pkgs.python3
          pkgs.stdenv.cc
        ];
      }
      ''
        mkdir expressions
        python3 ${./tests/installer-compare.py} ${installerDiffutils} expressions ${./install-adjacent-wrapper.sh}
        cc -x c -std=gnu11 -c -o abi.o - <<'C'
        #include <limits.h>
        #include <signal.h>
        #include <stdint.h>
        #include <sys/types.h>
        _Static_assert(sizeof (void *) == 8 && CHAR_BIT == 8 && INT_MAX == 2147483647, "word");
        _Static_assert(sizeof (off_t) == 8 && SSIZE_MAX == INT64_MAX && SA_RESTART, "read");
        C
        export INSTALLER_CMP="$PWD/expressions" VERUS_USE_RUSTUP=0
        ${verus}/verus --crate-type lib --edition 2024 --no-cheating ${../proof/installer_compare.rs} > "$out" || { cat "$out"; exit 1; }
      '';
  installerCommands =
    pkgs.runCommand "coreutils-installer-commands"
      {
        nativeBuildInputs = [
          kani
          pkgs.python3
          pkgs.stdenv.cc
        ];
      }
      ''
        bash ${./tests/installer-sync.sh} ${pkgs.coreutils.src} ${./install-adjacent-wrapper.sh} ${./tests/installer-sync.c} > "$out" || { cat "$out"; exit 1; }
        bash ${./tests/installer-link.sh} ${pkgs.coreutils.src} ${./install-adjacent-wrapper.sh} ${./tests/installer-link.c} >> "$out" || { cat "$out"; exit 1; }
        bash ${./tests/installer-admission.sh} ${installerBash} ${./install-adjacent-wrapper.sh} ${./tests/installer-admission.c} >> "$out" || { cat "$out"; exit 1; }
        bash ${./tests/installer-cleanup.sh} ${pkgs.coreutils.src} ${./install-adjacent-wrapper.sh} ${./tests/installer-cleanup.c} ${installerBash} >> "$out" || { cat "$out"; exit 1; }
        bash ${./tests/installer-stage.sh} ${pkgs.coreutils.src} ${./install-adjacent-wrapper.sh} ${./tests/installer-allocation.c} ${./tests/installer-copy.c} ${installerBash} >> "$out" || { cat "$out"; exit 1; }
        bash ${./tests/installer-exchange.sh} ${pkgs.coreutils.src} ${./install-adjacent-wrapper.sh} ${./tests/installer-exchange.c} ${pkgs.glibc.src} >> "$out" || { cat "$out"; exit 1; }
      '';
in
{
  verus = pkgs.runCommand "tool-wrapper-verus-check" { nativeBuildInputs = [ verusRust ]; } ''
    cat ${installerComparison}
    cd ${src}
    LIBRARY_ENTRY=${libraryEntry} REPORT_CLI=${reportCli} PUBLIC_PRODUCER=${publicProducer} STATIC_EXIT=${staticExit} NATIVE_DIAGNOSTIC=${nativeDiagnostic} PUBLIC_EXEC=${publicExec} \
      NATIVE_UNLINK=${nativeUnlink} \
      RAW_SIGNALS=${rawSignals} \
      FORK_MASK=${forkMask} \
      NATIVE_PIPES=${nativePipes} NATIVE_GROUP=${nativeGroup} NATIVE_GETPGRP=${nativeGetpgrp} NATIVE_SIGNALS=${nativeSignals} \
      NATIVE_ARCHIVE_API=${archiveApi} \
      NATIVE_ARCHIVE_METADATA=${archiveMetadata} OBJECT_ARCHIVE_FIELDS=${archiveBranches} OBJECT_ELF_FIELDS=${elfFields} NATIVE_ELF_EDITOR=${nativeElfEditor} NATIVE_ARTIFACT_MUTATION=${nativeArtifactMutation} NATIVE_ARTIFACT_READ=${nativeArtifactRead} RUST_UNIX_FILE_EXT=${unixFileExt} NATIVE_STORE_SCAN=${nativeStoreScan} \
      NATIVE_ARC=${nativeArc} NATIVE_DIRSTREAM=${nativeDirstream} NATIVE_PATH_STATUS=${nativePathStatus} NATIVE_FDOPENDIR=${nativeFdopendir} PUBLIC_FILES=${publicFiles} PUBLIC_VALUES=${publicValues} RUST_ONCE_CELL=${onceCell} MEMCHR_SEARCH=${memchrSearch} RUST_EXEC_TAIL=${execTail} RUST_PRE_EXEC=${preExec} RUSTIX_FORWARD=${nativeForward} RUSTIX_WAIT=${nativeWait} NATIVE_CHILD=${nativeChild} NATIVE_PARENT=${nativeParent} \
      NATIVE_STOP=${nativeStop} NATIVE_DELIVERY=${nativeDelivery} MUSL_STARTUP=${muslStartup} NATIVE_INVOCATION=${nativeInvocation} \
      RUST_SCRATCH=${scratchLease} RUST_RESPONSE_STREAM=${responseStream} RUST_RESPONSE_OPEN=${responseOpen} RUST_RESPONSE_STAGE=${responseStage} RUST_RESPONSE_WALKER=${responseWalker} NATIVE_RESERVATION=${nativeReservation} NATIVE_COMMIT=${nativeCommit} PUBLIC_PUBLICATION=${publicPublication} VERUS_USE_RUSTUP=0 \
      PINNED_EXECVP=${execvp} \
      ${verus}/verus --cfg pinned_archive --cfg pinned_elf --cfg pinned_response --crate-type lib --edition 2024 --no-cheating proof/lib.rs
    touch "$out"
  '';
  kani =
    let
      inherit (pkgs) lib;
      binaries = [
        "exit_status"
        "archive_fields"
        "check_sigwaitinfo"
        "signal_restore"
        "caller_state"
        "positioned_io"
        "check_direct_close"
        "check_elf_allocation"
      ];
      name = file: builtins.replaceStrings [ "_" ] [ "-" ] (lib.removePrefix "check_" file);
      abi = map name (lib.remove "archive_fields" binaries);
      targets = lib.concatMapStrings (file: ''
        [[bin]]
        name = "verify-${name file}"
        path = "proof/${file}.rs"
      '') binaries;
      kaniSrc = lib.fileset.toSource {
        root = ../.;
        fileset = lib.fileset.unions (
          [
            ../src
            ../proof/kani.rs
            (lib.fileset.fileFilter (file: file.hasExt "c") ../proof)
            # Rust resolves these modules from src under cfg(kani).
            ../proof/completion_kani.rs
            ../proof/direct_close.rs
            ../proof/elf_allocation.rs
            ../proof/kani_object.rs
            ../proof/native_direct.rs
            ../proof/native_publication.rs
            ../proof/object_elf.rs
            ../proof/producer_runner.rs
            ../proof/response_loader.rs
            ../proof/response_owners.rs
            ../proof/response_storage.rs
            ../proof/rustix_retry.rs
            ../proof/signal_stop.rs
            ../proof/sigwaitinfo.rs
            # Nested modules. The archive and wire oracles also feed Verus.
            ../proof/elf_pod.rs
            ../proof/archive_leaves.rs
            ../proof/elf_wire_rows.rs
          ]
          ++ map (file: ../proof + "/${file}.rs") binaries
        );
      };
    in
    pkgs.runCommand "tool-wrapper-kani-check"
      {
        nativeBuildInputs = [
          kani
          kaniRust
          pkgs.stdenv.cc
        ];
      }
      ''
        mkdir -p "$out"
        cp ${installerCommands} "$out/installer-commands.txt"
        RUSTFLAGS='--edition=2024 --cfg=feature="wrapper"' kani \
          --target-dir "$TMPDIR/standalone" -Z unstable-options --export-json "$out/standalone.json" \
          --output-format terse --solver kissat ${kaniSrc}/proof/kani.rs
        export CARGO_HOME="$TMPDIR/cargo-home"
        mkdir -p .cargo
        cat ${../Cargo.toml} - > Cargo.toml <<'EOF'

        ${targets}
        EOF
        cp ${../Cargo.lock} Cargo.lock
        ln -s ${kaniSrc}/src src
        ln -s ${kaniSrc}/proof proof
        ln -s ${../examples} examples
        cat > .cargo/config.toml <<'EOF'
        [net]
        offline = true
        [source.crates-io]
        replace-with = "vendored"
        [source.vendored]
        directory = "${vendor}"
        EOF
        # Comparing eight bytes of archive magic needs nine loop heads in CBMC's memcmp.
        kani-driver kani --lib --features publish -Z stubbing -Z unstable-options \
          --export-json "$out/dependencies.json" --solver kissat --output-format terse --jobs 2 \
          --cbmc-args --unwindset memcmp.0:9
        OBJECT_ARCHIVE_FIELDS=${archiveBranches} \
          kani-driver kani --bin verify-archive-fields -Z stubbing -Z unstable-options \
          --export-json "$out/archive-fields.json" --solver kissat --output-format terse
        # Each binary links only its own libc model.
        for boundary in ${lib.escapeShellArgs abi}; do
          kani-driver kani --bin "verify-$boundary" --features wrapper -Z stubbing -Z c-ffi \
            -Z unstable-options --c-lib "proof/''${boundary//-/_}.c" --export-json "$out/$boundary.json" \
            --solver kissat --output-format terse
        done
        ${pkgs.jq}/bin/jq -se --slurpfile expected ${./kani-cases.json} -f ${./kani-results.jq} "$out"/*.json
      '';
}
