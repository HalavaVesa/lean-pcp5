import Pcp5Lean.InterleavedSuccessor

/-! Actual FIFO D traversal with a physical counter block between tape segments. -/
namespace Pcp5Lean.Simulation.Stage32
open Pcp5Lean.Simulation Pcp5Lean.Simulation.Stage1 Pcp5Lean.Simulation.Stage2
open Pcp5Lean.Simulation.Stage3

theorem transport_symbols_zero (N : ℕ) (rules : Rules) (bs : List Bool) (waiting : List Bool) :
    SafeRun (program N rules) (halt N rules) (bs.length * p N)
      ⟨Stage1.marker N false, symbols N bs ++ waiting⟩
      ⟨Stage1.marker N false, waiting ++ symbols N bs⟩ := by
  have h := extended_fixed_many N rules (initialKeys bs) false waiting (by
    intro k hk; simp only [initialKeys, List.mem_map] at hk
    obtain ⟨b, _, rfl⟩ := hk
    cases b <;> simp)
  have eq : tapes N (initialKeys bs) = symbols N bs := by
    simp only [tapes, initialKeys, symbols, List.flatMap_map]
    rfl
  rw [eq] at h
  simpa [initialKeys] using h

/-- Table 3.2 with the counter block in its actual interleaved position.
An even block returns the marker to the lower half before the trailing tape. -/
theorem table32_interleaved_sweep (N k n : ℕ) (rules : Rules)
    (before middle after : List Bool) (hk : 1 ≤ k ∧ k ≤ N) (even : n % 2 = 0) :
    SafeRun (program N rules) (halt N rules)
      ((p N + 40) + before.length * p N + p N + middle.length * p N +
        n * z N + after.length * p N + (p N - 40))
      ⟨Stage1.marker N false, doubleMarker N ++ symbols N before ++ state1 N k false ++
        symbols N middle ++ counters N n ++ symbols N after⟩
      ⟨Stage1.marker N false, symbols N before ++ state1 N k false ++ symbols N middle ++
        counters N (2*n) ++ symbols N after⟩ := by
  let pad := List.replicate (p N - 40) false
  have hD := traverse_D N rules (symbols N before ++ state1 N k false ++
    symbols N middle ++ counters N n ++ symbols N after)
  have hB := traverse_symbols N rules before (state1 N k false ++ symbols N middle ++
    counters N n ++ symbols N after ++ pad)
  have hS := traverse_state N k rules (symbols N middle ++ counters N n ++
    symbols N after ++ pad ++ symbols N before) hk
  have hM := traverse_symbols N rules middle (counters N n ++ symbols N after ++ pad ++
    symbols N before ++ state1 N k false)
  have hC := traverse_counters N n rules false (symbols N after ++ pad ++
    symbols N before ++ state1 N k false ++ symbols N middle)
  simp only [counterPhase, even, ↓reduceIte] at hC
  have hA := traverse_symbols N rules after (pad ++ symbols N before ++ state1 N k false ++
    symbols N middle ++ counters N (2*n))
  have hP := consume_padding N rules false (symbols N before ++ state1 N k false ++
    symbols N middle ++ counters N (2*n) ++ symbols N after)
  have hDB := safe_append _ _ hD (by simpa [pad, List.append_assoc] using hB)
  have hDBS := safe_append _ _ hDB (by simpa [pad, List.append_assoc] using hS)
  have hDBSM := safe_append _ _ hDBS (by simpa [pad, List.append_assoc] using hM)
  have hDBSMC := safe_append _ _ hDBSM (by simpa [pad, List.append_assoc] using hC)
  have hDBSMCA := safe_append _ _ hDBSMC (by simpa [pad, List.append_assoc] using hA)
  simpa [pad, List.append_assoc] using safe_append _ _ hDBSMCA (by simpa [pad, List.append_assoc] using hP)

/-- D is not rotated for free: first the actual lower-marker tape pre
is consumed and re-enqueued. Only then does the D-headed 3.2 sweep start. -/
theorem table32_after_tape_prefix (N k n : ℕ) (rules : Rules)
    (pre before middle after : List Bool) (hk : 1 ≤ k ∧ k ≤ N) (even : n % 2 = 0) :
    SafeRun (program N rules) (halt N rules)
      (pre.length * p N + ((p N + 40) + before.length * p N + p N + middle.length * p N +
        n * z N + (after ++ pre).length * p N + (p N - 40)))
      ⟨Stage1.marker N false, symbols N pre ++ doubleMarker N ++ symbols N before ++
        state1 N k false ++ symbols N middle ++ counters N n ++ symbols N after⟩
      ⟨Stage1.marker N false, symbols N before ++ state1 N k false ++ symbols N middle ++
        counters N (2*n) ++ symbols N (after ++ pre)⟩ := by
  have h := transport_symbols_zero N rules pre (doubleMarker N ++ symbols N before ++
    state1 N k false ++ symbols N middle ++ counters N n ++ symbols N after)
  have s := table32_interleaved_sweep N k n rules before middle (after ++ pre) hk even
  simp only [symbols, List.flatMap_append] at s
  simpa [symbols, List.flatMap_append, List.append_assoc] using
    safe_append _ _ h (by simpa [symbols, List.flatMap_append, List.append_assoc] using s)

end Pcp5Lean.Simulation.Stage32
