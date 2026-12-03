import Pcp5Lean.OffsetGrowthCase
import Pcp5Lean.Boundary16Interleaved

/-! Checked closure for the concrete growth boundary, and its next real pass. -/
namespace Pcp5Lean.Simulation.Stage32
open Pcp5Lean.Simulation Pcp5Lean.Simulation.Stage1 Pcp5Lean.Simulation.Stage2
open Pcp5Lean.Simulation.Stage3

def growthFresh (a b : Bool) : InterData := ⟨false, false, [1], List.replicate 4 true,
  [1, if a then 2 else 1, if b then 2 else 1]⟩

def growthNext (a b : Bool) : InterData := interAdvance (growthFresh a b)

theorem growth_next_clean_cut (a b : Bool) :
    interValid (growthNext a b) ∧ InterCapacityInvariant (growthNext a b) ∧
    liveCount (growthNext a b).counters = 2 ^ 1 ∧ interTapeCount (growthNext a b) = 2 := by
  cases a <;> cases b <;> simp [growthNext, growthFresh, interAdvance, interValid,
    InterCapacityInvariant, interTapeCount, markedKeys, next, endPhase, nextCounters,
    liveCount, unmarkedCount]

/-- The two symbols before state are really consumed and appended before
executing the next physical interleaved even iteration. -/
theorem growth_boundary_to_next_cut (N k : ℕ) (rules : Rules) (a b : Bool)
    (hk : 1 ≤ k ∧ k ≤ N) (hn : k ≠ N) :
    ∃ time, SafeRun (program N rules) (halt N rules) time
      ⟨Stage1.marker N false, symbols N [a,b] ++ state1 N k false ++
        symbol N false ++ counters N 4 ++ symbol N false⟩
      (interConfig N k rules (growthNext a b)) := by
  have h1 := transport_symbols_zero N rules [a,b] (state1 N k false ++
    symbol N false ++ counters N 4 ++ symbol N false)
  have h2 := interleaved_even_iteration N k rules false false [1]
    [1, if a then 2 else 1, if b then 2 else 1] (List.replicate 4 true) hk hn
    (by simp) (by cases a <;> cases b <;> simp) (by decide)
  cases a <;> cases b <;>
  all_goals have joined := safe_append _ _ h1 (by
    simpa [mixedWords, counters, tapes, symbol, symbols, List.flatMap_replicate,
        List.append_assoc] using h2)
  all_goals exact ⟨_, by
    simpa [growthNext, growthFresh, interAdvance, interConfig, markedKeys, next,
        endPhase, nextCounters, tapes, symbols, mixedWords, symbol, counters, outputs,
        objectOut, List.append_assoc] using joined⟩

/-- The flagged boundary-16 write adds one tape cell without D or doubling.
The literal lower singleton restores all counters; no key-6 patch is used. -/
theorem boundary16_two_write_no_doubling (N i : ℕ) (rules : Rules) (a b : Bool)
    (hi : 1 ≤ i ∧ i ≤ N) (hn : i ≠ N) (hw : (rules i true).write = .two a b) :
    ∃ time, SafeRun (program N rules) (halt N rules) time
      (interConfig N i rules boundary16Data)
      ⟨Stage1.marker N false, symbol N a ++ symbol N b ++ state1 N (rules i true).target false ++
        symbols N ([3,3,3,3,3,3,3,4,3,3,3,4,3].map keySymbol) ++ counters N 16 ++
        symbol N false⟩ := by
  have keys := (boundary16_restoration N).1
  have hr : ∀ k ∈ ([3,3,3,3,3,3,3,4,3,3,3,4,3] : List ℕ), 3 ≤ k ∧ k ≤ 4 := by
    intro k hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; omega
  have hq : ∀ k ∈ boundary16End.right, 3 ≤ k ∧ k ≤ 4 := by
    rw [boundary16_exit_shape.2.1]; simp
  have write := interleaved_isolated_two_write N i rules boundary16End true a b
    [3,3,3,3,3,3,3,4,3,3,3,4,3] hi (by decide) (by decide)
    boundary16_exit_shape.1 hr hq hw
  have all := safe_append _ _ (boundary16_safe_to_stage3 N i rules hi hn)
    (by simpa [boundary16_exit_shape.2.2] using write)
  have hlen : boundary16End.counters.length = 16 := by decide
  rw [hlen, boundary16_exit_shape.2.1] at all
  all_goals exact ⟨_, by
    simpa [symbols, keySymbol, List.append_assoc] using all⟩

end Pcp5Lean.Simulation.Stage32
