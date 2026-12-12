# Rust do_exec on stable Linux. Refine the contiguous prefix in order through
# the four checked adapters. The command setters make groups/chroot absent.
sed -n '/^    pub fn get_cwd(/,/^    }$/p' sys/process/unix/common.rs | sed '1d;$d;s/self.cwd.as_deref()/match \&self.cwd { Some(path) => Some(path.as_slice()), None => None }/' > "$out/child-cwd-getter.rs"
reader=sys/process/unix/unix.rs
{
    echo '{'
    sed -n \
      -e '290,298c\    phase!(native_pipes::guarded_remap(child,input.command,input.config.ours,input.config.child,input.config.original))?;' \
      -e '300,341c\    phase!(input.command.credentials.apply(ids))?;' \
      -e '342,344c\    phase!(child_cwd(child,input.command.get_cwd()))?;' \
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
      -e '290,352c\    let inputs = child_setup::Inputs { command: &command, config };\n    let prepared = child_setup::prepare(inputs,&mut directory,ids,group);\n    observe_slot!(prepared);\n    let prepared_cut = verus_exec_expr!(Ghost((directory, *group)));\n    if let Err(errno) = prepared {\n        return stopped!(prepared_cut,verus_exec_expr!(Ghost(None)),Stop::Setup,failed!(errno,send_error(io,output,Some(errno))));\n    }' \
      -e '354,386c\    directory.observe_restore_frame();\n    let pipe = native_invocation::default_pipe(&mut directory);\n    directory.observe_restore_frame();\n    let reset = verus_exec_expr!(Ghost(Some(directory)));\n    if let Err(errno) = pipe {\n        return stopped!(prepared_cut,reset,Stop::Pipe,failed!(errno,send_error(io,output,Some(errno))));\n    }' \
      -e '388,390c\    let (early, command, mut directory, hook_log) = native_parent::run_ordered_hooks(command,directory,reset,verus_exec_expr!(Ghost(output as u32)));\n    if let Err(errno) = early {\n        return stopped!(prepared_cut,reset,Stop::Hook(directory,hook_log@),failed!(errno,send_error(io,output,Some(errno))));\n    }\n    proof! { if let Ok(unit) = early { assert(unit == ()); } }\n    match supervisor_terminal(io,output,fork,&command,setup,death,signals) {\n        HookDisposition::Terminal(end) => return stopped!(prepared_cut,reset,Stop::Supervisor(directory,hook_log@),end),\n        HookDisposition::Continue => {}\n    }' \
      -e '397,414c\    let program = command.line.get_program_cstr();\n    let argv = command.line.read_argv();\n    let before = verus_exec_expr!(Ghost(directory));\n    match supervised_command::child_exec(&mut directory,program,&argv,env) {\n        Ok(()) => observe_transfer!(prepared_cut,reset,directory,command,argv,hook_log,early),\n        Err(errno) => stopped!(prepared_cut,reset,Stop::Lookup(before@,hook_log@,directory),failed!(errno,send_error(io,output,Some(errno)))),\n    }' \
      "$reader"
    echo '}'
} > "$out/supervised-fork-command.rs"
