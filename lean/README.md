# Selected checks for the computational proof

This directory reproduces `lean/selected` in [the proof archive](../Proofs-and-checks.zip). The two files in [standalone](standalone) come from `proofs/standalone_v6_core`. The [other project](../formal) uses the same module names and a different proof. Keep the dependency paths separate.

With the pinned Lean 4.36.0 toolchain and Mathlib dependencies available, run here

```sh
lake build ContactProofs
lake env lean Border.lean
lean standalone/V6CoreTerminalExpanded.lean
lean standalone/V6CoreWitnesses.lean
```

[Border.lean](Border.lean) derives a rank obstruction to realizing two specified incidence patterns in dimension nine. The input to this argument includes the patterns. The reduction to these cases and the coverage of the external graph search are proved separately. The files in [PaperA](ContactProofs/PaperA) check the terminal data, the attaining configurations and the assembly of values from specified upper bounds and range hypotheses.

Compare the axiom output with `lean/selected-axioms.txt` and `lean/lean-output.txt` in the archive. The standalone files check data and arithmetic using only the core toolchain. See [the library guide](../formal/README.md) for the theorem giving all the counts without supplied upper bounds.
