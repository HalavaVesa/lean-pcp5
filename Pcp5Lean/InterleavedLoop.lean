import Pcp5Lean.RotatedPrefix

/-! Actual state-first re-entry with a counter block between tape segments. -/
namespace Pcp5Lean.Simulation.Stage32
open Pcp5Lean.Simulation Pcp5Lean.Simulation.Stage1 Pcp5Lean.Simulation.Stage2
open Pcp5Lean.Simulation.Stage3

def interPassTime (N : ℕ) (left right : List ℕ) (cs : List Bool) (phase : Bool) : ℕ :=
  p N + left.length * p N + mixedTime N cs + right.length * p N + prefixTime N phase +
    (p N + 10 + (left ++ mixedKeys cs phase ++ right).length * p N)

def interIterationTime (N : ℕ) (left right : List ℕ) (cs : List Bool) (phase : Bool) : ℕ :=
  interPassTime N left right cs phase +
    (p N + 10 + totalSize N (left ++ mixedKeys cs phase ++ right) + (p N - 20))

/-- The upper state row's zero prefix is consumed at its real FIFO position. -/
theorem interleaved_table12 (N i : ℕ) (rules : Rules) (flag phase : Bool)
    (left right : List ℕ) (cs : List Bool)
    (hi : 1 ≤ i ∧ i ≤ N) (hn : i ≠ N)
    (hl : ∀ k ∈ left, 1 ≤ k ∧ k ≤ 6)
    (hr : ∀ k ∈ right, 1 ≤ k ∧ k ≤ 6) :
    SafeRun (program N rules) (halt N rules) (interPassTime N left right cs phase)
      ⟨Stage1.marker N phase,
        state1 N i flag ++ tapes N left ++ mixedWords N cs ++ tapes N right⟩
      ⟨Stage1.marker10 N (testPhase cs phase),
        (if testPhase cs phase then state3 N i (reentryFlag flag phase)
         else state2 N i (reentryFlag flag phase)) ++
          testObjects N (left ++ mixedKeys cs phase ++ right) (testPhase cs phase)⟩ := by
  let pref := if phase then List.replicate (z N) false else []
  let f := reentryFlag flag phase
  have hs := transport_state1 N i rules flag phase
    (tapes N left ++ mixedWords N cs ++ tapes N right) hi hn
  have hs' : SafeRun (program N rules) (halt N rules) (p N)
      ⟨Stage1.marker N phase, state1 N i flag ++ (tapes N left ++ mixedWords N cs ++ tapes N right)⟩
      ⟨Stage1.marker N phase, tapes N left ++ mixedWords N cs ++ tapes N right ++
        (pref ++ state1prime N i f)⟩ := by
    cases phase <;> simpa [pref, f, reentryFlag, List.append_assoc] using hs
  have ht := extended_fixed_many N rules left phase
    (mixedWords N cs ++ tapes N right ++ (pref ++ state1prime N i f)) hl
  have hm := extended_mixed_traverse N rules cs phase
    (tapes N right ++ pref ++ state1prime N i f ++ tapes N left)
  have ht' := extended_fixed_many N rules right (mixedPhase cs phase)
    (pref ++ state1prime N i f ++ tapes N left ++ tapes N (mixedKeys cs phase)) hr
  have hall := safe_append _ _ (safe_append _ _ (safe_append _ _ hs'
    (by simpa [List.append_assoc] using ht)) (by simpa [List.append_assoc] using hm))
    (by simpa [List.append_assoc] using ht')
  have h11 : SafeRun (program N rules) (halt N rules)
      (p N + left.length * p N + mixedTime N cs + right.length * p N + prefixTime N phase)
      ⟨Stage1.marker N phase, state1 N i flag ++ tapes N left ++ mixedWords N cs ++ tapes N right⟩
      ⟨Stage1.marker N (testPhase cs phase), state1prime N i (reentryFlag flag phase) ++
        tapes N (left ++ mixedKeys cs phase ++ right)⟩ := by
    cases phase with
    | false =>
      simpa [pref, f, reentryFlag, testPhase, prefixTime, tapes, List.flatMap_append,
        List.append_assoc] using hall
    | true =>
      have hz := extended_consume_half_zeros N rules (mixedPhase cs true)
        (state1prime N i f ++ tapes N left ++ tapes N (mixedKeys cs true) ++ tapes N right)
      have all := safe_append _ _ hall (by simpa [pref, List.append_assoc] using hz)
      simpa [pref, f, reentryFlag, testPhase, prefixTime, tapes, List.flatMap_append,
        List.append_assoc] using all
  have hv : ∀ k ∈ left ++ mixedKeys cs phase ++ right, 1 ≤ k ∧ k ≤ 6 := by
    intro k hk
    simp only [List.mem_append] at hk
    rcases hk with (hk | hk) | hk
    · exact hl k hk
    · exact mixedKeys_valid cs phase k hk
    · exact hr k hk
  have h12 := extended_table12 N i rules (reentryFlag flag phase) (testPhase cs phase)
    (left ++ mixedKeys cs phase ++ right) hi.1 hi.2 hn hv
  simpa [interPassTime] using safe_append _ _ h11 h12

/-- One actual even iteration, retaining the counter block's position and exact marker. -/
theorem interleaved_even_iteration (N i : ℕ) (rules : Rules) (flag phase : Bool)
    (left right : List ℕ) (cs : List Bool)
    (hi : 1 ≤ i ∧ i ≤ N) (hn : i ≠ N)
    (hl : ∀ k ∈ left, 1 ≤ k ∧ k ≤ 4)
    (hr : ∀ k ∈ right, 1 ≤ k ∧ k ≤ 4) (he : liveCount cs % 2 = 0) :
    SafeRun (program N rules) (halt N rules) (interIterationTime N left right cs phase)
      ⟨Stage1.marker N phase, state1 N i flag ++ tapes N left ++ mixedWords N cs ++ tapes N right⟩
      ⟨Stage1.marker N (endPhase (left ++ right) false),
        state1 N i (reentryFlag flag phase) ++ tapes N (markedKeys left false) ++
          mixedWords N (nextCounters cs phase) ++ tapes N (markedKeys right (endPhase left false))⟩ := by
  have hl6 : ∀ k ∈ left, 1 ≤ k ∧ k ≤ 6 := by intro k hk; have := hl k hk; omega
  have hr6 : ∀ k ∈ right, 1 ≤ k ∧ k ≤ 6 := by intro k hk; have := hr k hk; omega
  have hv : ∀ k ∈ left ++ mixedKeys cs phase ++ right, 1 ≤ k ∧ k ≤ 6 := by
    intro k hk
    simp only [List.mem_append] at hk
    rcases hk with (hk | hk) | hk
    · exact hl6 k hk
    · exact mixedKeys_valid cs phase k hk
    · exact hr6 k hk
  have h1 := interleaved_table12 N i rules flag phase left right cs hi hn hl6 hr6
  simp only [testPhase_parity, he, ↓reduceIte] at h1
  have h2 := extended_table21_sweep N i rules (reentryFlag flag phase)
    (left ++ mixedKeys cs phase ++ right) hi hv
  have all := safe_append _ _ h1 h2
  simpa [interIterationTime, outputs_append, endPhase_append,
    (restore_mixed N cs phase (endPhase left false)).1,
    (restore_mixed N cs phase (endPhase left false)).2,
    outputs_markedKeys N left false hl,
    outputs_markedKeys N right (endPhase left false) hr, List.append_assoc] using all

end Pcp5Lean.Simulation.Stage32
