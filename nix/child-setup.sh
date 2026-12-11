# Rust do_exec on stable Linux. Refine the contiguous prefix in order through
# the four checked adapters. The command setters make groups/chroot absent.
reader=sys/process/unix/unix.rs
{
    echo '{'
    sed -n \
      -e '290,298c\    phase!(native_pipes::guarded_remap(fds,input.command,input.ours,input.child,input.original))?;' \
      -e '300,341c\    phase!(input.credentials.apply(ids))?;' \
      -e '342,344c\    phase!(child_cwd(directory,input.cwd))?;' \
      -e '346,348c\    phase!(native_group::child_configure(group,input.command))?;' \
      "$reader"
    echo '    Ok(())'
    echo '}'
} > "$out/child-setup.rs"
