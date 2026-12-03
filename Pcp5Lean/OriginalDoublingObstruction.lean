import Pcp5Lean.GeneralDoublingRepair

/-! General even-prefix obstruction for the literal, unrepaired program.
The statements are conditional physical executions, not reachability claims. -/
namespace Pcp5Lean.Simulation.OriginalDoublingObstruction
open Pcp5Lean.Simulation Pcp5Lean.Simulation.Stage1 Pcp5Lean.Simulation.Stage2
open Pcp5Lean.Simulation.Stage3 Pcp5Lean.Simulation.Stage32
open Pcp5Lean.Simulation.DoublingRepair

theorem original_even_preD (N n : ℕ) (rules : Rules) (waiting : List Bool) :
    SafeRun (Stage32.program N rules) (Stage32.halt N rules) (n * p N)
      ⟨Stage1.marker N false, counters N (2*n) ++ waiting⟩
      ⟨Stage1.marker N false, waiting ++ blockInput N (preDBlocks n)⟩ := by
  induction n generalizing waiting with
  | zero => simpa [counters, preDBlocks, blockInput] using
      (SafeRun.zero (P := Stage32.program N rules) (h := Stage32.halt N rules)
        ⟨Stage1.marker N false, waiting⟩)
  | succ n ih =>
    have pair := Stage32.extended_mixed_traverse N rules [true,true] false (counters N (2*n) ++ waiting)
    have rest := ih (waiting ++ tape N 5 ++ tape N 6)
    have all := safe_append _ _ pair (by simpa [mixedTime, mixedWords, mixedPhase, mixedKeys,
      tapes, List.append_assoc] using rest)
    have hc : counters N (2*(n+1)) = mu N ++ mu N ++ counters N (2*n) := by
      simp [counters, show 2*(n+1) = 2+2*n by omega, List.replicate_add,
        List.append_assoc]
    rw [hc, preDBlocks_succ]
    simpa [mixedTime, mixedWords, mixedPhase, mixedKeys, tapes, blockInput, blockIn,
      List.append_assoc, Nat.succ_mul, p, two_mul, Nat.add_comm] using all

/-- Every marked key outputs two marked keys, never live short counters. -/
lemma original_marked_output (N n : ℕ) :
    blockOutput N (preDBlocks n) = blockInput N (preDBlocks (2*n)) := by
  induction n with
  | zero => simp [preDBlocks, blockOutput, blockInput]
  | succ n ih =>
    have he : 2*(n+1) = (2*n+1)+1 := by omega
    rw [preDBlocks_succ, he, preDBlocks_succ, preDBlocks_succ]
    simp only [blockOutput, blockInput, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, blockOut, blockIn, List.append_nil] at *
    rw [ih]
    simp [List.append_assoc]

/-- General literal-program obstruction: an even prefix of live counters before
D becomes twice as many full-sized marked words, not live counters. Empty
post-state tape is included. This theorem does not assert reachability. -/
theorem original_even_counters_before_D (N k n : ℕ) (rules : Rules)
    (before after : List Bool) (hk : 1 ≤ k ∧ k ≤ N) :
    ∃ time, SafeRun (Stage32.program N rules) (Stage32.halt N rules) time
      ⟨Stage1.marker N false, counters N (2*n) ++ doubleMarker N ++ symbols N before ++
        state1 N k false ++ symbols N after⟩
      ⟨Stage1.marker N false, symbols N before ++ state1 N k false ++ symbols N after ++
        blockInput N (preDBlocks (2*n))⟩ := by
  have preRun := original_even_preD N n rules (doubleMarker N ++ symbols N before ++
    state1 N k false ++ symbols N after)
  have sweep := table32_block_sweep N k rules before after (preDBlocks n) hk
  have all := safe_append _ _ preRun (by simpa [List.append_assoc] using sweep)
  exact ⟨_, by simpa [original_marked_output, List.append_assoc] using all⟩

end Pcp5Lean.Simulation.OriginalDoublingObstruction
