# One launch from reservation to report

The [standard descriptor guard](../src/process/stdio.rs) accounted for
all 49 lines removed from the filtered library. Its two traits each had
one production implementation. The guard now uses the actual probe reply
and owned descriptor, with the [observations](../proof/process/native_stdio_guard.rs)
recorded only for verification.

Removing the extra channel report and three parent projections saved 55
lines across source and proof. The [parent](../src/process/launch.rs)
reads the invocation, table and mask from the last launch. The
[preparation law](design.md#reporting-child-preparation) needs that same
fork even when spawn returns no std `Child`. [One fatal step and its
errno](../proof/process/child_setup.rs) identify the returning prefix. Connecting
the observed path to the live std call remains an [open obligation](verification.md#open-connections).

## Measurements

The starting tree was `7b26b6bbd7ef`. Each of the first six changes
below was applied independently to that tree. The last three rows are
combinations. The first three numeric columns give changes in lines
using the [repository method](measurements.md#redesign-size). The two
source columns include proof annotations. The last column gives the
total solver work for each tree.

| Change from the starting tree | `src/` | `proof/` | Filtered library | SMT units, millions |
| --- | ---: | ---: | ---: | ---: |
| Starting tree | 0 | 0 | 0 | 416.3 |
| Remove the repeated channel report | 0 | −14 | 0 | 416.6 |
| Read the three parent observations from launch history | −4 | −37 | 0 | 431.1 |
| Read the PID from the fork record | 0 | −9 | 0 | 418.3 |
| Use the first failure in the preparation law | 0 | +3 | 0 | 417.7 |
| Specialize remapping to three streams | 0 | −65 | 0 | 418.1 |
| Remove the reservation trait alone | −28 | −69 | −28 | 418.3 |
| Remove both guard traits | −94 | −107 | −49 | 422.8 |
| Connect the first five changes through the public report | −5 | −37 | 0 | 433.0 |
| Combine both and limit unfolding in `run_blocked` | −97 | −144 | −49 | 430.3 |

The four files that motivated the comparison, [pipes](../proof/process/native_pipes.rs),
[parent](../proof/process/native_parent.rs), [command](../proof/process/supervised_command.rs)
and [channel](../proof/process/launch_channel.rs), went from 5,100 to 5,031 lines.
The existing command model also serves direct exec and environment
handling. The largest removable cost was outside those four files.
The filtered standard descriptor module went from 142 lines to 93,
the process module from 2,041 to 1,992 and the library from 6,928 to
6,879. The [additional checks](verification.md#process-lifecycle) cost
62 lines. The total across all three trees fell from 70,302 to 70,123.

Separate Verus comparisons recovered the deleted channel report from
`channel_result` and `reported` alone, converted between the old reply
sequence and the first fatal step in both directions, and established
equivalence of the two remapping rules for three streams. Constructing
both a delivered packet and a failed send with EOF checked that the
channel law admits both histories.

Matching the two fork observations by PID alone passed the old proof.
The same change now fails `reported_child`. Other rejected changes
include routing stderr to stdout, keeping the child reader live, sending a
constant errno, comparing only packet presence and waiting for another
PID. The [MIR checks](../verification/tests/editor-unwind.py) reject
starting the guard at slot one or forgetting the placeholder.

The new design uses more solver work. With the signal and stream predicates
available to the solver beyond their own conclusions, `run_blocked`
alone took 25.4 million units. Limiting unfolding for the signal contract
alone brought it to 15.9 million, the stream contract alone to 20.8
million and both to 15.0 million, against 9.5 million at the start.
These are Verus `f823b28` resource counts
on AArch64 Linux with four verifier threads. They depend on the surrounding
proof context. No resource limit or trusted interface was added.

## Installed code size

The five static [CUDA adapters](measurements.md#target-and-consumer-checkpoints)
provide a separate check on executable size. With the same migrated adapter source
and only the wrapper input changed, their combined `.text` from `size -A`
was 2,264,076 bytes both before and after the proof changes alone.
Removing just the reservation trait gave 2,269,996 bytes. Removing both
guard traits gave 2,276,428 bytes, the same as the integrated change.
The increase was 0.55%, with 11,904 of the 12,352 extra bytes in the
nvlink wrapper. These numbers describe the pinned AArch64 musl builds.
The source reduction is the reason to keep this guard.
