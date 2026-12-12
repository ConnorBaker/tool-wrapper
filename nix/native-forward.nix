{
  runCommand,
  rustPlatform,
  stdenv,
  vendor,
}:
runCommand "rustix-1.1.6-native-forward" { } ''
  cd ${vendor}/rustix-1.1.6
  sha256sum --check --strict <<'HASHES'
  31b5cb3f0bb0674a07beb67026a23520d061217b034f40ccaa53c06ddff58336  src/pid.rs
  666c0678a2da8bb309fade625016982c7dbe4313da9d74dfed99eac5d8c50a7c  src/signal.rs
  7d6d2b15f00c2d0dd08042a1a4498a5080a3a159183ea630cd265283040a6f90  src/process/kill.rs
  f2d930577d97dc9962f6f850d9b5c6fa058b3f15237d94e94543dbc7b33748eb  src/backend/linux_raw/process/syscalls.rs
  1bd94a915370530ef5883c16b984680c7dacb0100a660408716f4b86d0f5ea79  src/backend/linux_raw/conv.rs
  3e321750d91d77c835abd09b06b5851ebf3134d3affb3cce306e38329871bec4  src/backend/linux_raw/reg.rs
  556a8b7df8c1de133871b61afa8db60298ab9b0164c4efebac1cc9f4834f21d9  src/backend/linux_raw/io/errno.rs
  HASHES
  mkdir -p "$out"

  # Preserve the application branches and calls. Give the real child id and
  # the syscall boundary proof receivers instead of a std::process::Child.
  {
    echo '{'
    awk '/^    fn forward\(&mut self, target: supervision::Target, delivery: Delivery<Signal>\)/,/^    }/' ${../src/process.rs} |
      sed '1d;$d' | sed \
        -e 's/Pid::from_child(\&self.handle)/pid_from_child(child_id)/; s/Pid::INIT/PID_INIT/; s/delivery.signal/signal/g' \
        -e 's/supervision::Target::/Target::/g; s/kill_process(pid/kill_process(io, pid/; s/kill_process_group(pid/kill_process_group(io, pid/'
    echo '}'
  } > "$out/forward.rs"

  # Bind the pinned public entry points to their linux_raw implementations.
  test "$(sed -n '17p' src/process/kill.rs)" = '    backend::process::syscalls::kill_process(pid, sig)'
  test "$(sed -n '36p' src/process/kill.rs)" = '    backend::process::syscalls::kill_process_group(pid, sig)'
  syscalls=src/backend/linux_raw/process/syscalls.rs
  sed -n '443s/unsafe { ret(syscall_readonly!(__NR_kill, pid, sig)) }/decode(io.kill(RUSTIX_KILL, positive_pid(pid), signal_register(sig)))/p' "$syscalls" > "$out/process.rs"
  sed -n '448s/unsafe { ret(syscall_readonly!(__NR_kill, negative_pid(pid), sig)) }/decode(io.kill(RUSTIX_KILL, negative_pid(pid), signal_register(sig)))/p' "$syscalls" > "$out/group.rs"

  # Replace register wrappers with their bits and NonZeroI32 with the raw
  # nonzero value. The verifier lowers Rust's pinned wrapping_neg intrinsic.
  int_macros=${rustPlatform.rustLibSrc}/core/src/num/int_macros.rs
  echo "9897722bd21cac0492f63968a0cd7e453403f7e625e668149b88a6abcc135062  $int_macros" | sha256sum --check --strict
  test "$(sed -n '2387p' "$int_macros")" = '            (0 as $SelfT).wrapping_sub(self)'
  test "$(sed -n '2225p' "$int_macros")" = '            intrinsics::wrapping_sub(self, rhs)'
  sed -n '23s/.*NonZeroI32::new(\([0-9]*\)).*/\1/p' src/pid.rs > "$out/init.rs"
  sed -n '72s/.*Self::from_raw_unchecked(\(id as i32\)).*/\1/p' src/pid.rs > "$out/child.rs"
  conv=src/backend/linux_raw/conv.rs
  sed -n '694s/pass_usize(pid.as_raw_nonzero().get() as usize)/pid as usize/p' "$conv" > "$out/positive.rs"
  sed -n '701s/pass_usize(pid.as_raw_nonzero().get().wrapping_neg() as usize)/#[verifier::truncate] (value as usize)/p' "$conv" > "$out/negative.rs"
  sed -n '708s/pass_usize(sig.as_raw() as usize)/#[verifier::truncate] (signal as usize)/p' "$conv" > "$out/signal.rs"
  test "$(sed -n '204p' src/signal.rs)" = '        self.0.get()'
  test "$(sed -n '886p' "$conv")" = '    try_decode_void(raw)'
  test "$(sed -n '172p' src/backend/linux_raw/reg.rs)" = '        let bits = self.raw as usize;'
  sed -n '178s/bits as u16/#[verifier::truncate] ((#[verifier::truncate] (raw as usize)) as u16)/p' src/backend/linux_raw/reg.rs > "$out/error_bits.rs"
  errno=src/backend/linux_raw/io/errno.rs
  sed -n '75s/(self\.0 as i16 as i32)\.wrapping_neg()/wrapping_neg((#[verifier::truncate] (raw as i16)) as i32)/p' "$errno" > "$out/errno.rs"
  {
    echo '{'
    sed -n '214p;224,225p;229p' "$errno" | sed \
      -e 's/raw.is_nonzero()/raw != 0/; s/Errno(raw.decode_error_code())/errno(error_bits(raw))/'
    echo '}'
  } > "$out/reply.rs"

  cd ${vendor}/linux-raw-sys-0.12.1
  sha256sum --check --strict <<'HASHES'
  11ce9980908523605e6ce4c3bb5f1844d1cdd9f0633c1415070e07c084a725ae  src/aarch64/general.rs
  254249277e24d0a78c4e0c0b6f16f1c6584df42630680532e2688c4f1607c96e  src/x86_64/general.rs
  HASHES
  sed -n 's/pub const __NR_kill: u32 = \(.*\);/\1/p' src/${stdenv.hostPlatform.parsed.cpu.name}/general.rs > "$out/number.rs"
  for file in "$out"/*.rs; do test -s "$file"; done
''
