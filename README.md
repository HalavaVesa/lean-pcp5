# Lean Formalization of Binary PCP(5) Undecidability

Companion formalization for Vesa Halava's article *A detailed verification of Neary's PCP(5) construction*.

- `Pcp5Lean.PCP5Problem.solvable_not_computable` proves that binary PCP solvability for lists of exactly five pairs is undecidable. Solution sequences are nonempty, and pairs in the instance may repeat.
- `Pcp5Lean.EndToEnd.source_halts_iff_pcp5` proves the reduction from source machine halting to the constructed five-pair binary instance. The reduction uses the repaired cyclic-tag compiler.

## Build and verification

With [Elan](https://github.com/leanprover/elan) installed, run the following from the repository root. The toolchain and Mathlib dependency are pinned.

```sh
lake exe cache get
lake build
lake env lean Checks.lean
```

With `lean-check` installed, check the two main results explicitly.

```sh
lake env lean-check --expect Pcp5Lean.PCP5Problem.solvable_not_computable Pcp5Lean/PCP5Unconditional.lean
lake env lean-check --expect Pcp5Lean.EndToEnd.source_halts_iff_pcp5 Pcp5Lean/EndToEnd.lean
```

The Lean sources and build configuration were exported from the [checked AgentFormers snapshot](https://github.com/HalavaVesa/AgentFormers/commit/5e5c0fbca35b24e71682ef6ef39344d1bc4ba714) after its merge into the development repository.

Vesa Halava thanks [AgentFormers](https://agentformers.fi/) for providing the Lean agents and workstations used to develop and check the formalization.
