# Cook–Levin and the emitter compiler

Source: https://github.com/RBarish-UTokyo/NPCompleteness-Lean4

Commit: `3e603e795b44fedcf7d6dd65b7d1e30547ead925`

The 56 source modules needed by the Cook–Levin emitter and its compiler are
adapted here under `Lemmata.MinimumSOSBasis.Dependency.Complexity`. Namespace and
module prefixes are replaced consistently; tactic imports become public imports.
The mathematical statements, algorithms and proofs are otherwise unchanged.
Every adapted module is compiled and audited as part of the archive itself.
No Lake dependency or pinned package manifest is changed.

The source is licensed under the [Apache License 2.0](../../../../docs/minimum-sos-basis/LICENSE.txt). The accompanying
`SOURCE_SHA256SUMS` records the original, pre-adaptation source files, relative to
the upstream repository. These files retain their upstream license and attribution.
