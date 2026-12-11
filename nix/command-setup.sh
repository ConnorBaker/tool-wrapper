# Use the Rust Linux stable branches. Explicit supplementary groups, chroot,
# setsid and pidfd have unstable public setters and are absent here.
common=sys/process/unix/common.rs
spawn=sys/process/unix/unix.rs
public=os/unix/process.rs

reader=$common
block '207p' > "$out/command-set-uid.rs"
block '210p' > "$out/command-set-gid.rs"

# Fixed C types on both supported ABIs: gid_t and uid_t carry the original
# u32 values. Interpret a null group-list pointer as None.
reader=$spawn
block '307,331p' | sed \
  -e 's/self.get_gid()/self.gid/; s/self.get_uid()/self.uid/' \
  -e 's/cvt(libc::setgid(u as gid_t))/io.setgid(u)/' \
  -e 's/if self.get_groups().is_none()/if true/' \
  -e '/#\[cfg(not(target_os = "redox"))\]/d' \
  -e 's/cvt(libc::setgroups(0, crate::ptr::null()))/io.setgroups(0, None)/' \
  -e 's/e.raw_os_error() != Some(libc::EPERM)/e != EPERM/' \
  -e 's/cvt(libc::setuid(u as uid_t))/io.setuid(u)/' \
  -e '/^}$/i\        Ok(())' > "$out/command-credentials.rs"

grep -Fxq '        self.as_inner_mut().uid(id);' "$public"
grep -Fxq '        self.as_inner_mut().gid(id);' "$public"
grep -Fxq '        self.as_inner_mut().pre_exec(Box::new(f));' "$public"
grep -Fxq '        if let Some(ret) = self.posix_spawn(&theirs, envp.as_ref())? {' "$spawn"
grep -Fxq '            return Ok((ret, ours));' "$spawn"
grep -Fxq '        let (input, output) = sys::net::Socket::new_pair(libc::AF_UNIX, libc::SOCK_SEQPACKET)?;' "$spawn"
grep -Fxq '        type UserId = u32;' "$public"
grep -Fxq '        type GroupId = u32;' "$public"
grep -Fxq '            groups: None,' "$common"
grep -Fxq '            chroot: None,' "$common"
grep -Fxq '            setsid: false,' "$common"
grep -Fxq '            create_pidfd: false,' "$common"
grep -Fxq '    #[unstable(feature = "setgroups", issue = "90747")]' "$public"
grep -Fxq '    #[unstable(feature = "process_chroot", issue = "141298")]' "$public"
grep -Fxq '    #[unstable(feature = "process_setsid", issue = "105376")]' "$public"
grep -Fxq '#![unstable(feature = "linux_pidfd", issue = "82971")]' os/linux/process.rs
grep -Fxq '    if t.is_minus_one() { Err(io::Error::last_os_error()) } else { Ok(t) }' sys/pal/unix/mod.rs
test "$(sed -n '/let started = match attached {$/,/Err(error) => Err(error),/p' "$wrapper/src/process/launch.rs" |
    sed '/proof_decl! {.*}/d; /proof! {.*}/d')" = '    let started = match attached {
        Ok(()) => {
            io.install(command, setup);
            let spawned = io.spawn(command, watched, signals);
            spawned
        }
        Err(error) => Err(error),'
