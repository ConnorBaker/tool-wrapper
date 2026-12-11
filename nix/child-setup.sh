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

# The stable compiler's default pipe policy takes the native reset arm.
# Its checked raw call is followed by Rust's ordered hooks and exec tail.
test "$(sed -n '364p;373p;374p;375p;388p;389p;413p;414p' "$reader")" = '            if !crate::sys::pal::on_broken_pipe_used() {
                    let ret = sys::signal(libc::SIGPIPE, libc::SIG_DFL);
                    if ret == libc::SIG_ERR {
                        return Err(io::Error::last_os_error());
        for callback in self.get_closures().iter_mut() {
            callback()?;
        libc::execvp(self.get_program_cstr().as_ptr(), self.get_argv().as_ptr());
        Err(io::Error::last_os_error())'
{
    echo '{'
    sed -n \
      -e '290,352c\    prepare(input,fds,ids,directory,group)?;\n    let setup = verus_exec_expr!(Ghost(*directory));' \
      -e '354,386c\    let signal = native_invocation::default_pipe(pipe);\n    proof! { assert(pipe_result(old(pipe),pipe,signal)); }\n    signal?;' \
      -e '388,414c\    let reply = supervised_command::dispatch(directory,tail);\n    proof! { assert(exists|prior: D, observed: Result<(),i32>|\n        prior == setup@ \&\& observed == signal \&\&\n        prepared(input,old(fds),fds,old(ids),ids,old(directory),\&prior,old(group),group,Ok(()))\n            \&\& pipe_result(old(pipe),pipe,observed)\n            \&\& supervised_command::dispatched(\&prior,directory,tail,reply)); }\n    reply' \
      "$reader"
    echo '}'
} > "$out/child-do-exec.rs"

# A replacement exits Rust's control flow. The only Rust return carries the
# error projected by the checked private socket send and _exit/abort branch.
test "$(sed -n '104p;105p;120p;121p' "$reader")" = '            let Err(err) = unsafe { self.do_exec(theirs, envp.as_ref()) };
            let errno = err.raw_os_error().unwrap_or(libc::EINVAL) as u32;
            rtassert!(output.write(&bytes).is_ok());
            unsafe { libc::_exit(1) }'
# The scope includes the actual last captured supervisor closure. It can
# terminate directly while a Rust returning error goes via the same writer.
{
    echo '{'
    sed -n \
      -e '290,352c\    let prepared = child_setup::prepare(command,fds,ids,directory,group);\n    observe_slot!();\n    if let Err(errno) = prepared {\n        return Some(send_error(io,output,Some(errno)));\n    }' \
      -e '354,386c\    if let Err(errno) = native_invocation::default_pipe(pipe) {\n        return Some(send_error(io,output,Some(errno)));\n    }' \
      -e '388,390c\    if let Err(errno) = supervised_command::run_hooks(directory,tail.command.hooks.len() - 1) {\n        return Some(send_error(io,output,Some(errno)));\n    }\n    match supervisor_terminal(io,output,fork,tail.command,setup,death,signals) {\n        HookDisposition::Terminal(end) => return Some(end),\n        HookDisposition::Continue => {}\n    }' \
      -e '397,414c\    match supervised_command::child_exec(directory,tail.program,tail.argv,tail.env) {\n        Ok(()) => None,\n        Err(errno) => Some(send_error(io,output,Some(errno))),\n    }' \
      "$reader"
    echo '}'
} > "$out/supervised-fork-command.rs"
