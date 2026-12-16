# Repository design rules

Start a behavior change with its [domain law](docs/design.md#denotational-design). Identify what callers can observe, including the effects and uncertainty left by failure. Specify the result using the vocabulary of the application. Derive the executable cases from that specification and check the production entry point against it. Preserve those distinctions across library APIs. Document any deliberate projection at a CLI or other consumer.

For pure operations, state an independent value or algebraic law. For effectful operations, state which reports, changes of state and observable prefixes are permitted under named environmental assumptions. Show how each native observation establishes a fact needed by the law. Keep a trace when its order, identity or intermediate effects are observable. An equivalent copy of the implementation or a count of passing checks cannot serve as its correctness criterion.

Give facts one semantic representation. Derive each required view from it. When execution needs another representation, identify the operation it serves and prove its correspondence where it is built, so downstream proofs can use the domain law directly.

When a law or its scope changes, update the [verification inventory](docs/verification.md#work-status-and-next-steps). Link its production refinement and the check that distinguishes an incorrect implementation. Record unresolved obligations and external assumptions there so future work starts from the current contract.

Keep formal verification out of the production build. Verification commands in `verification/` use the production source and explicit contracts for dependency and platform behavior. Do not generate proof inputs by rewriting or extracting executable code. Use the actual APIs or compiled artifacts as evidence for named external contracts. Nix supplies pinned tools and dependencies in the default development shell and exposes the suites through package `passthru.tests`.

## Local workspace housekeeping

Track disposable worktrees, temporary branches, test fixtures, build outputs and background processes from creation through cleanup. When an experiment finishes, preserve the small results or patch needed for review and remove its disposable resources. Verify ownership and active use before removing older artifacts. Preserve open PR heads, other sessions’ work and shared dependencies. Under heavy system load, limit concurrent builds and record load and core placement when interpreting timings.
