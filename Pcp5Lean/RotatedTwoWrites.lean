import Pcp5Lean.PhysicalDoubling

/-! Two-symbol writes at an arbitrary position of the isolated read. The
counter block here follows the read in the Stage 3 input. The even-counter
hypothesis is essential to the interleaved Table 3.2 sweep. -/
namespace Pcp5Lean.Simulation.Stage32
open Pcp5Lean.Simulation Pcp5Lean.Simulation.Stage1 Pcp5Lean.Simulation.Stage2
open Pcp5Lean.Simulation.Stage3

/-- Flagged write: the actual Stage 3 traversal writes two symbols with no D
and preserves all `n` marked counters. -/
theorem rotated_two_no_doubling (N i n : ℕ) (rules : Rules) (read a b : Bool)
    (before after : List ℕ) (hi : 1 ≤ i ∧ i ≤ N)
    (hb : ∀ k ∈ before, 3 ≤ k ∧ k ≤ 4)
    (ha : ∀ k ∈ after, 3 ≤ k ∧ k ≤ 4)
    (hw : (rules i read).write = .two a b) :
    ∃ t, SafeRun (program N rules) (halt N rules) t
      ⟨Stage1.marker10 N true, state3 N i true ++ testObjects N
        (before ++ (if read then 2 else 1) :: (after ++ List.replicate n 5)) true⟩
      ⟨Stage1.marker N false, symbols N (before.map keySymbol) ++ symbols N [a,b] ++
        state1 N (rules i read).target false ++ symbols N (after.map keySymbol) ++
        counters N n⟩ := by
  have h := table31_rotated_two N i rules true read a b before after (List.replicate n 5)
    hi hb ha (by intro k hk; simp only [List.mem_replicate] at hk; omega) hw
  refine ⟨stateLen N i true + (before ++ (if read then 2 else 1) ::
    (after ++ List.replicate n 5)).length * p N + padding N i true, ?_⟩
  simpa [restoredObjects, restoredObject, counters, List.flatMap_replicate,
    symbols, List.append_assoc] using h

/-- Unflagged write: the tape prefix before D is executed, not rotated for
free; the ensuing D sweep doubles an even counter block and returns at zero. -/
theorem rotated_two_with_doubling (N i n : ℕ) (rules : Rules) (read a b : Bool)
    (before after : List ℕ) (hi : 1 ≤ i ∧ i ≤ N)
    (hk : 1 ≤ (rules i read).target ∧ (rules i read).target ≤ N)
    (hb : ∀ k ∈ before, 3 ≤ k ∧ k ≤ 4)
    (ha : ∀ k ∈ after, 3 ≤ k ∧ k ≤ 4) (even : n % 2 = 0)
    (hw : (rules i read).write = .two a b) :
    ∃ t, SafeRun (program N rules) (halt N rules) t
      ⟨Stage1.marker10 N true, state3 N i false ++ testObjects N
        (before ++ (if read then 2 else 1) :: (after ++ List.replicate n 5)) true⟩
      ⟨Stage1.marker N false, symbols N [a,b] ++ state1 N (rules i read).target false ++
        symbols N (after.map keySymbol) ++ counters N (2*n) ++
        symbols N (before.map keySymbol)⟩ := by
  have h := table31_rotated_two N i rules false read a b before after (List.replicate n 5)
    hi hb ha (by intro k hk; simp only [List.mem_replicate] at hk; omega) hw
  have sweep := table32_after_tape_prefix N (rules i read).target n rules
    (before.map keySymbol) [a,b] (after.map keySymbol) [] hk even
  have joined := safe_append _ _ h (by
    simpa [restoredObjects, restoredObject, counters, List.flatMap_replicate,
      symbols, List.append_assoc] using sweep)
  exact ⟨_, by simpa [symbols, counters, List.append_assoc] using joined⟩

#print axioms rotated_two_no_doubling
#print axioms rotated_two_with_doubling
end Pcp5Lean.Simulation.Stage32
