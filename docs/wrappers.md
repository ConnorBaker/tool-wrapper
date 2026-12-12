# Linux executable wrappers

## Installed layout

The wrapper resolves its installed path through `/proc/self/exe` and runs
`.<name>-wrapped` beside it. Install the executable under that hidden name and
the shim at the tool's public path. The shim passes through the original
`argv[0]` by default. A custom adapter can call `Tool::use_installed_name` to
supply the installed public path to the executable. An adapter for another
layout, such as a shim bound over a tool in place, names the original with
`Tool::set_vendor`. `Tool::installed_path`, `Tool::argv0` and `Tool::vendor`
report what will be launched, and `process::caller_state` reports the closed
standard descriptors and the `SIGPIPE` disposition the startup hook captured.

For Nix packages, add `install-adjacent-wrapper-hook` from this flake to
`nativeBuildInputs` and call `installAdjacentWrapper` with the installed
vendor executable and the prebuilt shim. The installation filesystem must support Linux atomic rename exchange and directory sync. The public name remains executable throughout installation. [Installation outcomes](./design.md#adjacent-installation)

```nix
postInstall = ''
  installAdjacentWrapper "$out/bin/my-tool" ${lib.getExe myToolAdapter}
'';
```

Multiple launchers can share a runner built with
`wrap_tool!(launcher => adapter)`. Put any private launcher options first,
then the public launcher's absolute path, then the caller's arguments. Each
private option is one argument beginning with `--`, so pass values in the
same argument, for example `--backend=/some/bin`. The adapter reads these
options through `Tool::launcher_options`. The runner consumes them and the
absolute path, then locates the neighboring `.<name>-wrapped` executable.
The remaining argument bytes and the original `argv[0]` follow the same
rules as for a standalone shim.

## Writing an adapter

Use `wrap_tool!` once in each wrapper executable. Use
`wrap_tool!(Some("my-tool"), adapter)` to specify the name or
`wrap_tool!(None, adapter)` to use the installed filename. The macro installs a
startup hook that captures closed standard descriptors and the inherited
`SIGPIPE` disposition before Rust initializes its runtime.

Choose the launch and editing APIs according to the tool's policy.

| Use case | Adapter call site |
| --- | --- |
| Pass the caller's arguments through | Call `tool.forward()`. See the [pass-through shim](../src/bin/tool-wrapper.rs). |
| Wait and relay exit status | Call `tool.supervise()` with the current arguments. Use `Tool::run_command` to inspect the outcome of a configured command or pass a scratch lease. |
| Run custom post-processing after a successful exit | Call `Tool::run_then` with the configured command, optional scratch directory, and callback. |
| Inspect or rewrite nested response files | Use `response::visit` or `response::rewrite` with the tool's grammar. See the [GNU ar response-file example](../examples/rewrite-ar.rs). |
| Supply rewritten inputs | Stage bytes with `InputFiles::stage`, attach the descriptors to the argument list with `PreparedArgs`, then launch. See the [staged input example](../examples/stage-input.rs). |
| Rewrite a regular input or fresh output | `InputFiles::stage_rewrite` and `GeneratedFile::rewrite_text` accept editors that return `Ok(None)` to keep the bytes, `Ok(Some(bytes))` to replace them, or an error. [`GeneratedFile::edit`](../src/files.rs) documents cleanup after a failed output edit. |
| Fill an input after inspecting the arguments | Call `InputFiles::reserve` for a path and a file handle. Fill the file through the handle before launch. |
| Capture seekable output | Pass a clone of `files::anonymous_file` to `Command::stdout` and read the original handle after the child exits. |
| Normalize a generated file | Call `Tool::edit_output` with the command, expected output, and a callback. See the [archive example](../examples/normalize-ar.rs). |
| Publish a fresh artifact atomically | Enable the `publish` feature and call `Tool::publish_output`. See the [atomic copy example](../examples/publish-output.rs). |
| Normalize bytes returned by a compiler or linker API | Wrap the returned buffer in `Artifact::Bytes` and pass it to a format-specific helper. See the [artifact API](../src/artifact.rs). |

A supervised adapter can use the default command directly.

```rust
use std::process::ExitCode;
use tool_wrapper::wrap_tool;

fn main() -> ExitCode {
    wrap_tool!(Some("my-tool"), |tool| tool.supervise())
}
```

The shell examples use `cat`, `cp`, GNU `ar`, and Clang. From the repository
root, build the first examples and install their shims in a temporary directory.

```sh
cargo build --locked --release --features wrapper --examples
demo=$(mktemp -d)
install -m 755 target/release/examples/stage-input "$demo/cat"
ln -s "$(command -v cat)" "$demo/.cat-wrapped"
"$demo/cat"

install -m 755 target/release/examples/normalize-ar "$demo/ar"
ln -s "$(command -v ar)" "$demo/.ar-wrapped"
printf 'archive member\n' > "$demo/member"
"$demo/ar" crU "$demo/example.a" "$demo/member"
ar tv "$demo/example.a"
```

The archive example handles `crU` to demonstrate output editing. GNU `ar`
also provides its own deterministic mode through `D`.
[GNU ar command-line reference](https://sourceware.org/binutils/docs/binutils/ar-cmdline.html)

For fixed flags and environment settings in a Nix package, `makeBinaryWrapper`
can generate the executable wrapper during packaging.
[Nixpkgs wrapper hooks](https://github.com/NixOS/nixpkgs/blob/master/doc/stdenv/stdenv.chapter.md)

## Response files

Call `response::visit` to inspect the effective arguments in order. Call
`response::rewrite` to stage changed files and their ancestors and receive
`Some(PreparedArgs)` when a rewrite is needed. Apply the returned option with
`Tool::with_prepared_args`. A successful rewrite with no edits leaves the
original arguments in place.
The default limits are 15 nested levels and 64 MiB across all response reads.
Inspection requires a regular file whose seekable length agrees with a read
to EOF. Some generated files give different arguments to length-based and
streaming response readers.
A rejected edit releases the descriptors it staged. Prepared commands retain
their staged inputs even after the originating `Tool` is dropped. They can
be launched repeatedly and pass those descriptors to the tool and its descendants.
Other commands close the staged descriptors on exec. Staging reserves a
descriptor above stderr, even when a standard stream is closed.

All four operations return [`response::Error`](../src/response/issue.rs).
Match the operation before choosing how to report it.

- `Load` distinguishes a failed resolution, read, decode or preparation.
  `LoadError::Read` carries the same [read error](./io-model.md#file-reads)
  as `files::read_regular`.
- `Callback` carries the editor's own I/O error.
- `Grammar` distinguishes grouping, field selection, replacement validation
  and traversal errors, including failure to rebase an earlier include.
- `Stage` identifies a rejected word by its zero-based position in the
  changed file, or carries the same storage failure as `InputFiles::stage`.

Use `path()` for the filename when known and `io_error()` for the original
I/O cause. A CLI returning `io::Result` can use
`.map_err(response::Error::into_io_error)`. The outer error carries the
same category and the complete typed error as its payload. Read a native
errno from the original cause. Two different phases may print the same
diagnostic. [Example](../examples/rewrite-ar.rs)

For standalone `files::open_regular` and `files::read_regular`, keep the
path you passed and match `files::ReadError`. For `InputFiles::stage_rewrite`
match `files::RewriteError::{Read, Edit, Store}` first. An editor can return
the same errno as a missing file. Both error types expose `io_error()`.
Their `into_io_error()` methods return the original I/O error if present
and wrap a structural read rejection as a typed payload.

When `InputFiles::stage` or `reserve` fails, match the `operation`
field of `files::StoreError` against `files::StoreOperation` variants
`Create`, `Write` or `Duplicate`.
A reservation never writes. The `Store` cases of `RewriteError` and
`response::StageError` carry this same pair of operation and cause.
A command that needs only the original I/O error can use
`.map_err(|failure| failure.source)`. That discards the operation.
[Anonymous input failures](./io-model.md#anonymous-input-failures)

Use `response::visit_until` or `response::rewrite_until` when a tool option
bypasses the adapter's work. The callback can return `ControlFlow::Break(())`
to stop before inspecting further arguments or files. A break during rewrite
also discards edits and their staged descriptors, so the caller can forward
the original arguments. Use this for invocations such as `--version` and
`--dryrun` when the adapter leaves them alone. Each response file is decoded
and prepared in full before its first callback, so malformed syntax later in
that file can still cause an error before the callback runs.

For other byte-oriented formats, `quoting::split_words` exposes the scanner
used by the GNU response parser. The format supplies its unquoted separator
bytes, quote characters and a mutable borrow of an escape handler. Pass
`&mut handler` to inspect its state after splitting. Each escaped byte
reaches the handler once with its active quote. A rejection stops there.
An unfinished quote or trailing backslash also returns `None` and preserves
the earlier calls.
`quoting::push_double_quoted` appends one escaped word to an existing buffer.

The core provides `Gnu` for libiberty-style `@file` arguments. It rejects
ambiguous quoting with an inspection error and resolves relative paths from the
working directory. The wrapped tool must accept staged files at `/proc/self/fd`.
GNU replay rejects ordinary word replacements that would become an `@file`
include. Use `./@name` when a relative filename starts with `@`.
Other tools can set `Syntax::FILE_RELATIVE` to resolve includes from the
including file's directory. Replay preserves unchanged nested includes in
a relocated file by writing their absolute paths. `Syntax::prepare_file` handles any additional
path syntax before relocation. For example, the [Clang config shim](../examples/rewrite-clang-config.rs)
expands simple `<CFGDIR>` paths using the original config location. The
example handles explicit `--config=./path.cfg` options in Unix driver mode
and rejects unsupported syntax in files it inspects. Invocations containing
`--`, top-level `@file` arguments, or `--driver-mode=…` go directly to Clang.
[Clang configuration file rules](https://clang.llvm.org/docs/UsersManual.html#configuration-files)

Call `response::option_group` from `Syntax::next` to classify plain words,
required operands, and named response-file options. For options requiring
a value, it handles `--flag=value` and `--flag value` using the original
argument bytes. Match `response::OptionError` at the grammar boundary.
`Classify(error)` carries the original refusal and `MissingValue(name)`
borrows the exact name. For direct calls, `Empty` means the caller supplied
no arguments. An empty word still counts as an argument. The walker calls
`Syntax::next` only on nonempty lists.

The default list grammar skips empty runs and borrows each
filename up to its separator. When a vendor quotes, escapes or trims filenames,
implement `Syntax::next_file` to return one decoded name, its replacement span
in the original operand, and the byte offset where scanning resumes. The walker
opens and visits that file before asking for the next field. This lets a missing
file take precedence over malformed syntax later in the list. `Syntax::encode_file`
must spell a rewritten name as one field in its original context. Bytes outside
the changed spans, including separators and padding, keep their original spelling.
[Grammar API](../src/response.rs)

To run the GNU response-file example, reuse the temporary directory and
build from above. This shim changes the first effective `crU` operation to
`crD`, selecting the tool's native deterministic mode.

```sh
install -m 755 target/release/examples/rewrite-ar "$demo/ar"
printf 'crU\n' > "$demo/operation.rsp"
printf '@operation.rsp "replayed archive.a" member\n' > "$demo/outer.rsp"
(cd "$demo" && ./ar @outer.rsp)
ar tv "$demo/replayed archive.a"
```

For a file-relative example, run the Clang shim against a nested config.

```sh
install -m 755 target/release/examples/rewrite-clang-config "$demo/clang"
ln -s "$(command -v clang)" "$demo/.clang-wrapped"
mkdir -p "$demo/config"
printf '@defines.cfg\n' > "$demo/config/root.cfg"
printf '%s\n' '-DWRAPPER_DEMO=0' > "$demo/config/defines.cfg"
printf 'WRAPPER_DEMO\n' |
  (cd "$demo" && ./clang --no-default-config --config=./config/root.cfg -E -P -x c -)
```

The shim changes each complete config word `-DWRAPPER_DEMO=0` to
`-DWRAPPER_DEMO=1`. The demo therefore prints `1`. Its Unix config subset
uses one line at a time, GNU word quoting, whole-line comments and relative
`@path` includes. An option such as `-include '<CFGDIR>/my header.h'` refers
to the directory of the file containing that option, even when an edit
stages that file or one of its parents.

The Linux `process` check compares preprocessor output byte for byte with
direct Clang using a manually edited config. It exercises two original
config directories, a nested include that stays on disk, quoted words with
spaces, a command-line macro, and the case where the edit is unnecessary.
For a backslash-newline continuation accepted by direct Clang, the shim
must exit with status 1, report unsupported syntax and leave the requested
output file absent. The comparison covers explicit config paths with
default configs disabled. Named-config search, driver modes on other
platforms and link-time options are outside its scope.
[Linux Clang fixture](../nix/tests/clang_config.py)

## Atomic output publishing

Enable `publish` for a tool that can write a fresh, single-file output.
Pass `Tool::publish_output` the final path, a closure that configures the
command with the staged path, and an artifact editor. It gives the tool the
same basename inside a private directory alongside the destination. After
the tool exits successfully, the publisher edits and syncs the staged file,
then renames it over the destination. Use `PendingOutput` directly when no
subprocess is needed. A completed publication yields `PublishedDurably`.
When the producer skipped publication, `ProducerReturned(report)` gives the
caller the command outcome and the independent restoration results. A CLI
can propagate this explicitly with `report.into_cli_status()`.

Use this mode when replacing the destination inode and passing a different
parent path to the tool fit the adapter's semantics. A tool that embeds its
output directory can embed the staging path. Keep the destination parent
and the staged pathname stable, and finish writes before the editor returns.
When reservation observes an absent destination, publication uses Linux
`RENAME_NOREPLACE`. A create-only publisher that observes an existing regular
destination at its final check reports `NotPublished(DestinationExists)`.
A later race is resolved by the kernel at rename. Any failed rename returns
`PublicationUnknown` with its original error.
When reservation observes a regular file, successful publishers replace
the destination in rename order. The producer and its descendants must finish
writing the staged file and report write errors before handing it to the editor.
The wrapper syncs the file before rename, opens the destination parent for
reading, renames into that directory by descriptor, then syncs the same
descriptor. A successful return covers the edited file and its destination
entry under the filesystem's sync guarantees. Recovering by pathname assumes
the parent directory itself was durably linked. The vendor executable retains
the durability supplied by its installer. Cleanup of the staging directory
happens afterward. If the directory sync fails, the new destination is
already visible and the wrapper returns `PublishedDurabilityUnknown` with the sync error.
[Linux rename](https://man7.org/linux/man-pages/man2/rename.2.html) · [Linux fsync](https://man7.org/linux/man-pages/man2/fsync.2.html)

The [copy example](../examples/publish-output.rs) can publish a normalized GNU
archive. Continue in the same demo directory after building the example.

```sh
cargo build --locked --release --features publish --example publish-output
install -m 755 target/release/examples/publish-output "$demo/cp"
ln -s "$(command -v cp)" "$demo/.cp-wrapped"
ar crU "$demo/source.a" "$demo/member"
"$demo/cp" "$demo/source.a" "$demo/published.a"
ar tv "$demo/published.a"
```

Remove the temporary directory with `rm -r -- "$demo"` after the demos.

## Invocation semantics

| What happened | What the caller observes |
| --- | --- |
| `Tool::exec` succeeds | The vendor replaces the wrapper at the same PID. The caller waits for the vendor directly. |
| `Tool::exec` returns | Launch failed. The wrapper attempts cleanup and returns 127 to the adapter. Return it immediately. |
| Signal setup fails | `RunReport::outcome` holds `RunOutcome::SetupFailed(error)`. The restoration report records whether the saved mask needed rollback. |
| Lease attachment or the spawn protocol reports an error | `Tool::run_command` records `RunOutcome::LaunchFailed(error)` in `RunReport::outcome`. `supervise` and `run_then` attempt a diagnostic and return the integer 127. |
| The vendor actually exits 127 | `RunReport::outcome` holds `RunOutcome::Exited(status)` with code 127. Applications that distinguish these two outcomes should use this API. |
| The vendor exits or dies by signal | `RunReport::outcome` holds the direct child's terminal `WaitStatus` in `RunOutcome::Exited(status)`. The value carries the raw wait word. Use `status.into_exit_status()` for the standard Unix status accessors. `supervise` and `exit_status` propagate a normal code unchanged. For signal death they attempt to re-raise the same signal, with numeric fallback `128 + signal` if execution continues. |
| Supervision fails | `RunOutcome::SupervisionFailed { error, cleanup, unrestored_stop }` records the original error, what cleanup observed about the direct child, and any job-control disposition that could not be restored. `supervise` and `run_then` return the original error. |
| Parent signal restoration fails | `RunReport::restoration` retains each attempted call's result. After an exact zero child wait word, `run_then` skips completion and returns the first restoration error. A failing child or prior error retains priority in the CLI projection. |

`Tool::run_command` returns the structured report after the configured
command is retired. The wrapper issues no launch diagnostic or status
propagation for this entry point. Child output and effects from
caller-supplied hooks can still be visible. When a lease is supplied, a
successful launch passes the same file description to the child and keeps
the caller's borrowed owner separate from the command's captured duplicate.
| The wrapper adapter returns to `wrapper_main` | `Ok(code)` supplies the low eight bits of the process exit code. Startup failure or an adapter `Err` produces a diagnostic attempt and status 1. |

A child hook can terminate the child before exec. For example, a parent-PID
mismatch ends the child with status 127. Its reaper observes a normal exit
even though the vendor image never ran.
For a hook that returns an error, the Linux Rust spawn protocol transports
the raw OS errno. At Rust 1.99.1 it substitutes `EINVAL` when a hook error has
no raw errno. The wrapper preserves the error returned by `Command::spawn`.
Successful `Command::spawn` establishes a child handle. Successful exec and
exit before exec can both close Rust's error channel without an error message.
[Rust 1.99.1 spawn protocol](https://github.com/rust-lang/rust/blob/1.99.1/library/std/src/sys/process/unix/unix.rs)

The proof inventory identifies which steps are verified and which rely on Linux observations. [Process lifecycle coverage](./verification.md#process-lifecycle)

- `Tool::command` prepares a command with the exact argument bytes and the
  caller's standard descriptor state. `Tool::command_from` also accepts
  iterators of borrowed byte slices, such as generated flags chained with the
  original arguments. Descriptors closed at wrapper startup are absent after
  ordinary exec even if the adapter configures redirection for them. The
  hook sets close-on-exec, preserving any spawn error channel that uses the
  same slot until the exec outcome is known. A flag-setting error other than
  `EBADF` aborts the hook and prevents exec. `Tool::exec`
  replaces the shim. If exec fails after enabling staged descriptors, it
  attempts to restore close-on-exec on the descriptors captured by that
  command before returning 127. Return its status from the adapter since
  the shim's pre-exec hooks may already have changed its process state. With
  ordinary invocation, the executable inherits the
  caller's `SIGCHLD` and `SIGPIPE` dispositions.
- `Tool::run_command` waits while forwarding cancellation signals. A wrapper without
  a terminal job puts the child in a new process group and forwards signals to
  that group. It shares the caller's process group when the wrapper is the
  foreground job on its controlling terminal, or when it has a controlling
  terminal and a standard stream that supports `tcgetpgrp`. Sharing requires
  a positive process-group ID visible in the wrapper's PID namespace.
  The supervisor applies this group choice to the supplied command, including
  commands previously configured with `CommandExt::process_group`. This
  lets the shell bring a background terminal job to the foreground. The
  wrapper mirrors a requested job-control stop when the child's wait status
  reports the same signal. A different stop or a continue clears the pending
  request. In a shared group the shim relies on terminal group delivery for
  kernel-originated `SIGINT`, `SIGQUIT`, `SIGTSTP`, `SIGTTIN` and `SIGTTOU`.
  A terminal hangup can target the session leader alone, so the shim forwards
  kernel-originated `SIGHUP` and `SIGCONT` to the immediate child. If Linux
  sent either to both processes, the child may receive it twice. An explicit
  user signal to the shared group can likewise reach the child twice. The
  shim repolls before forwarding a shared-group `SIGCONT` and skips a
  userspace continue when it has no outstanding child stop.
  [Linux terminal signals](https://codebrowser.dev/linux/linux/drivers/tty/tty_jobctrl.c.html#218)
  The shim must be single-threaded, own direct-child reaping and be the
  sole consumer of blocked `SIGCHLD` during supervision. Each synchronous
  receive consumes a pending signal, including a notification about another
  child. Installing the temporary action can discard an already-pending
  `SIGCHLD`, including on a failed launch. Callers that use `SIG_IGN` or
  `SA_NOCLDWAIT` may need to reap other children that exit during supervision.
  The parent attempts to restore the action and then the mask. A failure
  can leave the corresponding signal state changed. Embedders receive both
  results in `RunReport::restoration`, including mask rollback after a
  setup failure. Code that will continue running under its original signal
  state must check `RunReport::restoration_error`. It also identifies a
  failed restoration of a separate stop disposition during job control.
  Returning CLI wrappers can apply `RunReport::into_cli_status`.
  Restoring the caller's mask can deliver signals that are still
  pending at that point. Callers can
  launch separate shim processes in parallel, and the wrapped tool can create
  its own threads and subprocesses. Supervision closes an implicit stdin
  pipe before waiting. Redirect stdout and stderr to a file or pass a pipe
  writer with a concurrent reader. An implicit stdout or stderr pipe returns
  `InvalidInput`. That rejection and other fatal supervision errors trigger
  best-effort cleanup of the direct child. An `ECHILD` error ends supervision
  immediately. Otherwise the wrapper probes the child, sends `SIGKILL` if the
  child is still outstanding, and attempts to reap it after a successful kill
  or `ESRCH`. Cleanup preserves the original error. Given a terminal status,
  `exit_status` returns the child's exit code or re-raises its terminating signal.
  The supervisor waits for the direct child. Descendants receive group signals
  while they remain in the group. A caller-installed child hook or a vendor
  that changes process groups can affect which processes receive a group
  signal. Before exec, the direct child requests
  `SIGKILL` on parent death and rechecks its parent PID. This protection
  depends on the setting remaining in force. Linux clears it in forked
  descendants and on certain privileged execs. [Linux parent-death signal](https://man7.org/linux/man-pages/man2/PR_SET_PDEATHSIG.2const.html)
- A process may hold a scratch-directory lease across exec. Another invocation
  can recover a marked scratch directory after a crash once holders of the
  earlier lease exit. `Tool::run_then` passes the lease to the child and drops
  the wrapper's scratch handle before invoking the success callback or
  propagating the exit status. It drops the unused callback before re-raising
  a terminating signal so captured staging resources can be cleaned up.
- `Tool::edit_output` applies an editor after a successful run and checks that
  the executable generated the intended output. It resolves relative paths
  against the command's working directory. The final component must be absent
  before launch or a regular file with one link. The output must be a regular
  file with one link when opened for editing. Keep the output path and its
  ancestors stable during editing and cleanup, and give concurrent invocations
  separate output paths. `DirectEditOutcome::Edited` means the edit and close
  completed. `ProducerReturned(report)` retains the child and signal-restoration
  observations for an invocation that skipped editing. `DirectEditError`
  carries the output path. `DirectEditCause::EditFailed` preserves the editor's
  error and the cleanup observation made while its descriptor was open.
  `DirectEditCause::CloseFailed` preserves the close error and leaves the path in place.

## Library interfaces

- [`process`](../src/process.rs) provides the command and supervision APIs.
- [`files`](../src/files.rs) provides anonymous inputs, file descriptor paths,
  bounded reads, and generated-file checks. `mapped_working_directory` returns an
  absolute prefix-mapped alias after verifying it names the current directory.
- [`response`](../src/response.rs) traverses response files with configurable
  depth and byte limits and stages rewritten arguments for launch.
- [`quoting`](../src/quoting.rs) scans and encodes byte-oriented quoted words.
- [`output`](../src/output.rs) publishes a fresh file through a same-filesystem
  rename when the `publish` feature is enabled.
- [`scratch`](../src/scratch.rs) provides stable identifiers and locked scratch
  directories. The caller selects a directory and passes its lease to
  `Tool::run_command` when descendants need to retain the lock. Acquisition reports
  why an unusable path could not be acquired.
- [`artifact`](../src/artifact.rs) edits named, uncompressed, file-backed
  sections in little-endian ELF64. The default editor accepts object-file version 1.
  Use `edit_elf_sections_with_versions` when the caller can identify another
  version that uses the same section layout. The module also normalizes regular
  and thin `ar` archive timestamps and ownership after validating the member
  layout. ELF edits reject selected sections that overlap ELF headers,
  header tables, or another file-backed section. These edits preserve offsets. `Artifact::rewrite` loads the
  whole artifact and can resize a file in place or before atomic publication.
  A rewrite of a borrowed buffer must preserve its length. For an open file,
  use `Artifact::file(&file)?`. It records the descriptor’s length and rejects
  append mode. Keep other handles from changing the contents, length or open
  flags during the edit.
- [`archive`](../src/archive.rs) walks physical `ar` headers and visits
  external paths in GNU thin archives. For a nested member it reports the
  containing archive. Distinct member fields can report the same path.
  The caller resolves those paths.
- [`ByteEdits`](../src/byte_edits.rs) applies ordered replacements or
  insertions to a byte slice and copies the untouched ranges verbatim.
- [`path_prefix_map`](../src/path_prefix_map.rs) parses and applies
  `BUILD_PATH_PREFIX_MAP`.
- [`nix_store`](../src/nix_store.rs) provides fixed-width edits for incidental
  references. Use `StoreHash::blank_in` to remove a specific known hash from
  a byte range, `blank_store_hashes` for metadata whose hash candidates can
  all be removed, and `contains_store_hash_candidate` for a read-only scan.
