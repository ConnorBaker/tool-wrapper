# Linux executable wrappers

## Installed layout

Install the shim at the public path and the vendor beside it as
`.<name>-wrapped`. The shim resolves `/proc/self/exe` and preserves
`argv[0]`. Use `Tool::use_installed_name` to pass the public path as `argv[0]` or
`Tool::set_vendor` to select another executable.

For Nix packages, add this flake's `install-adjacent-wrapper-hook` to
`nativeBuildInputs`. Installation requires atomic rename exchange and
directory sync. [Installation and recovery](design.md#adjacent-installation)

```nix
postInstall = ''
  installAdjacentWrapper "$out/bin/my-tool" ${lib.getExe myToolAdapter}
'';
```

Multiple launchers can share a runner built with `wrap_tool!(launcher => adapter)`.
Pass private `--` options first, then the absolute public launcher path,
then the caller's arguments. Put any option value in the same word, such as
`--backend=/some/bin`. `Tool::launcher_options` exposes the private options.
The launcher path selects its neighboring vendor and the caller's argument
bytes, including `argv[0]`, follow standalone rules.

## Writing an adapter

Use `wrap_tool!` once in each wrapper. Pass `Some("my-tool")` to select a name
or `None` to use the installed filename. The startup hook captures closed
standard descriptors and the inherited `SIGPIPE` disposition before Rust
runtime initialization.

| Task | API |
| --- | --- |
| Forward the original arguments | `tool.forward()`. [Shim](../src/bin/tool-wrapper.rs) |
| Wait and relay status | `tool.supervise()`. Use `Tool::run_command` for a configured command, optional lease, and raw report. [Supervisor example](../examples/supervise.rs) |
| Post-process on successful completion | `Tool::run_then` with a command, optional scratch directory, and callback. |
| Inspect or rewrite response files | `response::visit` or `response::rewrite` with the tool's grammar. [GNU ar example](../examples/rewrite-ar.rs) |
| Stage rewritten inputs | `InputFiles::stage` and `PreparedArgs` to retain their descriptors. [Staged input example](../examples/stage-input.rs) |
| Reserve an input for later filling | `InputFiles::reserve` returns the path and a handle. Fill it before launch. |
| Capture seekable output | Pass a clone of the [anonymous file](../src/files.rs) to `Command::stdout`. Rewind the original after exit. |
| Rewrite a regular input or generated output | `InputFiles::stage_rewrite` or `GeneratedFile::rewrite_text`. [Output error cleanup](../src/files/generated.rs) |
| Edit a producer's file in place | `Tool::edit_output` with the command, output path, and editor. [Archive example](../examples/normalize-ar.rs) |
| Publish a fresh file atomically | Enable `publish` and call `Tool::publish_output`. [Atomic copy example](../examples/publish-output.rs) |
| Edit bytes returned by another API | Wrap the buffer in `Artifact::Bytes`. [Artifact API](../src/artifact.rs) |

`stage_rewrite` and `rewrite_text` editors return `Ok(None)` to keep bytes,
`Ok(Some(bytes))` to replace them, or an error. This adapter supervises
the default command.

```rust
use std::process::ExitCode;
use tool_wrapper::wrap_tool;

fn main() -> ExitCode {
    wrap_tool!(Some("my-tool"), |tool| tool.supervise())
}
```

Run the demos from the repository root with `cat`, `cp`, GNU `ar`, and Clang
on `PATH`. Keep the demo directory for the later examples.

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

The example edits the archive after `ar crU`. GNU `ar` also offers
deterministic mode with `D`. [GNU ar reference](https://sourceware.org/binutils/docs/binutils/ar-cmdline.html)

For fixed flags and environment settings in a Nix package, `makeBinaryWrapper`
can generate the executable wrapper during packaging.
[Nixpkgs wrapper hooks](https://github.com/NixOS/nixpkgs/blob/master/doc/stdenv/stdenv.chapter.md)

## Response files

Use `visit` for expansion order and pass prepared arguments from `rewrite`
to `Tool::command_prepared`. Rewriting stages changed files and their
ancestors. An unchanged invocation keeps its original arguments. The default
limits are 15 levels and 64 MiB. Use regular files whose lengths agree with EOF.

Return `ControlFlow::Break(())` from a visitor to stop. From an editor,
return `Edit::Keep`, `Edit::Replace` or `Edit::Stop`. Stopping a rewrite
discards its pending edits. Decoding and preparation cover the whole current
file before its first callback. Malformed syntax there can prevent the break.

Each prepared command keeps its inputs across launches and releases them when
the command drops.
Staged slots are above stderr. The tool and its descendants need access to
the inherited `/proc/self/fd` paths.

### Diagnosing a failure

Match [response::Error](../src/response/issue.rs) before formatting it.

| Case | What failed |
| --- | --- |
| `Load` | Resolution, [regular read](io-model.md#file-reads), decoding or preparation |
| `Grammar` | Grouping, field selection, replacement validation or traversal |
| `Callback` | The editor returned its own I/O error |
| `Stage` | The encoder refused a word at a zero-based position or storage failed |

Use `path()` for the filename and `io_error()` for the cause and errno when
available. `into_io_error` boxes the typed error. Phases can share diagnostics.

For standalone reads keep the supplied path. Match `RewriteError` on `Read`,
`Edit`, or `Store` before converting it. `StoreError` retains the operation
(`Create`, `Write`, or `Duplicate`) and cause. `reserve` has only create and
duplicate operations.
[Storage failures](io-model.md#anonymous-input-failures)

### Choosing a grammar

- `Gnu` resolves `@file` from the working directory and rejects ambiguous
  quoting and ordinary arguments edited into includes. Use `./@name` for
  a relative filename starting with `@`.
- `Syntax::FILE_RELATIVE` resolves includes from the containing file.
  Untouched includes become absolute when their parent is rewritten.
  Resolve special path syntax in `prepare_file`, such as Clang's `<CFGDIR>`.
  [Clang example](../examples/rewrite-clang-config.rs)
- `option_group` supports `--flag=value` and `--flag value` on original
  bytes. An empty word is a value. A missing operand gives
  `OptionError::MissingValue(name)`. Classifier errors retain their cause.
- A custom `next_file` supplies the decoded name, span and next offset.
  The visit precedes decoding the next field. `encode_file` preserves
  field meaning in context. Edits preserve unselected bytes. [Grammar API](../src/response.rs)

### Examples

Reuse the demo directory above. This GNU shim rewrites the first effective
`crU` to `crD` to select the vendor's deterministic mode.

```sh
install -m 755 target/release/examples/rewrite-ar "$demo/ar"
printf 'crU\n' > "$demo/operation.rsp"
printf '@operation.rsp "replayed archive.a" member\n' > "$demo/outer.rsp"
(cd "$demo" && ./ar @outer.rsp)
ar tv "$demo/replayed archive.a"
```

The Clang shim resolves nested includes from their config file. This prints `1`.

```sh
install -m 755 target/release/examples/rewrite-clang-config "$demo/clang"
ln -s "$(command -v clang)" "$demo/.clang-wrapped"
mkdir -p "$demo/config"
printf '@defines.cfg\n' > "$demo/config/root.cfg"
printf '%s\n' '-DWRAPPER_DEMO=0' > "$demo/config/defines.cfg"
printf 'WRAPPER_DEMO\n' |
  (cd "$demo" && ./clang --no-default-config --config=./config/root.cfg -E -P -x c -)
```

The shim supports explicit Unix config paths with default configs disabled.
It rejects backslash-newline continuation. [Clang comparison](../verification/tests/clang_config.py)

## Atomic output publishing

Use `Tool::publish_output` when the producer can write to the same basename
in a private sibling directory and the destination inode may change. Finish
all writes, including descendant writes, before returning. Keep the stage
and destination parent stable. Use `PendingOutput` without a subprocess.

Absence at reservation selects create-only rename. An existing regular
destination permits replacement. Check `outcome`, the destination, and
`cleanup` before retrying. Any rename error, including `EEXIST`, leaves
installation uncertain. Pathname recovery assumes a durably linked parent.
[Publication outcomes](design.md#deriving-staged-publication)

The [copy example](../examples/publish-output.rs) publishes a normalized GNU
archive in the same demo directory.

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

Use `Tool::exec` to replace the shim at the same PID. If it returns, **return
its 127 immediately**. Hooks may already have changed the process.
Close-on-exec restoration for staged inputs is attempted. Standard slots
closed at startup close on ordinary exec, including after redirection.

`Tool::run_command` returns the raw `RunReport`. Inspect `restoration` even
on failure. The report records restoration before the command drops.
Capture destructors may change process state afterward. `into_cli_status` and
`supervise` apply the following CLI rules.

| Observation | CLI behavior |
| --- | --- |
| Setup or supervision error | Return the original error, even if cleanup failed. |
| Lease attachment or spawn error | Attempt a diagnostic and return 127. |
| Child exit | Return its code. If the wait word is zero and restoration failed, return the first restoration error. |
| Child termination by signal | Attempt to re-raise it. Return `128 + signal` if execution continues. |

`wrapper_main` uses the low byte of adapter success. Startup or adapter
error attempts a diagnostic and returns 1. `RunReport` distinguishes exit
127 from launch failure. A child hook can exit before the vendor runs.

### Before supervising

- Run single-threaded and own child reaping and blocked `SIGCHLD` consumption.
  Temporary disposition changes can discard pending notifications even on
  failed launch. Siblings may remain waitable despite inherited `SIG_IGN`
  or `SA_NOCLDWAIT`. Restoring the mask may deliver pending signals. Check
  `restoration_error()` before relying on restored state.
- Use files or concurrently drained pipes for output. Implicit stdout or
  stderr pipes give `InvalidInput` with best-effort cleanup. The supervisor
  closes implicit stdin.
- Supervision chooses the group and can share the caller's terminal group.
  Group delivery may duplicate signals. A matching observed child stop
  permits mirroring a requested stop. Stopped processes need resumption.
- Supervision waits for the direct child. Check cleanup on fatal errors.
  Descendants can outlive the wrapper and hold leases. [Signal and wait contracts](io-model.md#process-effects)

### Completion and output

`Tool::run_then` releases its scratch handle before completion. It calls
the callback only for a zero wait word with successful restoration.
A skipped callback drops before signal propagation. A child can retain
its lease.

For `Tool::edit_output`, relative paths use the command's working directory.
Start with an absent path or a singly linked regular file. Give concurrent
invocations separate paths and keep the file and ancestors stable through
cleanup. `ProducerReturned` retains the report for a skipped edit.
`EditFailed` carries the editor error and cleanup result. `CloseFailed`
leaves the path in place.

See the [public API index](public-coverage.md) and
[process lifecycle proof](verification.md#process-lifecycle).
