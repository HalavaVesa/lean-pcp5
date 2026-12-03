import Pcp5Lean.GeneralDoublingRepair

/-! Audit the effect of the two changed rows on complete D sweeps. -/
namespace Pcp5Lean.Simulation.RepairSweepAudit
open Pcp5Lean.Simulation Pcp5Lean.Simulation.Stage1 Pcp5Lean.Simulation.Stage2
open Pcp5Lean.Simulation.Stage3 Pcp5Lean.Simulation.Stage32
open Pcp5Lean.Simulation.DoublingRepair

/-- A D sweep containing only live counter pairs is unchanged by the repair. -/
theorem live_pair_sweep_preserved (N k n : ℕ) (rules : Rules)
    (before after : List Bool) (hk : 1 ≤ k ∧ k ≤ N) :
    let input := ⟨Stage1.marker N false, doubleMarker N ++ symbols N before ++
      state1 N k false ++ symbols N after ++ counters N (2*n)⟩
    let output := ⟨Stage1.marker N false, symbols N before ++ state1 N k false ++
      symbols N after ++ counters N (2*(2*n))⟩
    ∃ t, SafeRun (Stage32.program N rules) (Stage32.halt N rules) t input output ∧
      SafeRun (DoublingRepair.program N rules) (DoublingRepair.halt N rules) t
        ⟨input.pc, input.queue⟩ ⟨output.pc, output.queue⟩ := by
  dsimp only
  have eqout : blockOutput N (List.replicate n CounterBlock.livePair) =
      counters N (2*(2*n)) := by
    induction n with
    | zero => simp [blockOutput, counters]
    | succ n ih =>
      simp only [List.replicate_succ, blockOutput, List.flatMap_cons, blockOut] at *
      rw [ih]
      simp [counters, show 2*(2*(n+1)) = 4+2*(2*n) by omega,
        List.replicate_add, List.append_assoc]
  let bs := List.replicate n CounterBlock.livePair
  let time := (p N + 40) + before.length * p N + p N + after.length * p N +
    bs.length * p N + (p N - 40)
  have old := table32_block_sweep N k rules before after bs hk
  have repaired := repaired_block_sweep N k rules before after bs hk
  refine ⟨time, ?_, ?_⟩
  · simpa [bs, time, livePair_blocks, eqout] using old
  · simpa [bs, time, livePair_blocks, repairedBlockOutput, livePair_blocks_count] using repaired

/-- Marked blocks are genuinely affected: their original output is twice as
long as the repaired live-counter output. Thus row equality alone cannot
justify transferring every D layout. -/
theorem marked_block_outputs_differ (N : ℕ) :
    blockOut N .marked ≠ counters N 2 ∧ blockOut N .prime ≠ counters N 2 := by
  have t5 : (tape N 5).length = p N := by
    exact spike_length 5 (p N) (by dsimp [p,z,nwZ]; omega)
  have t6 : (tape N 6).length = p N := by
    exact spike_length 6 (p N) (by dsimp [p,z,nwZ]; omega)
  have lm : (mu N).length = z N := by
    exact spike_length 0 (z N) (by dsimp [z,nwZ]; omega)
  constructor <;> intro eq <;> have lens := congrArg List.length eq <;>
    simp only [blockOut, List.length_append, t5, t6, counters,
      List.replicate_succ, List.replicate_zero, List.flatten_cons,
      List.flatten_nil, List.append_nil, lm] at lens <;>
    dsimp [p,z,nwZ] at lens <;> omega

end Pcp5Lean.Simulation.RepairSweepAudit
