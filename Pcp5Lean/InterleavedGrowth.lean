import Pcp5Lean.InterleavedSuccessor

/-! Literal two-symbol successors at physical interleaved cuts. -/
namespace Pcp5Lean.Simulation.Stage32
open Pcp5Lean.Simulation Pcp5Lean.Simulation.Stage1 Pcp5Lean.Simulation.Stage2
open Pcp5Lean.Simulation.Stage3

/-- Stage 3 at an isolated first read. The flag, and therefore the presence
of D, is retained exactly; counters remain at their physical position. -/
theorem interleaved_isolated_two_write (N i : ℕ) (rules : Rules) (e : InterData)
    (read a b : Bool) (rest : List ℕ)
    (hi : 1 ≤ i ∧ i ≤ N) (one : liveCount e.counters = 1) (lower : e.phase = false)
    (head : e.left = (if read then 2 else 1) :: rest)
    (hr : ∀ k ∈ rest, 3 ≤ k ∧ k ≤ 4) (hq : ∀ k ∈ e.right, 3 ≤ k ∧ k ≤ 4)
    (hw : (rules i read).write = .two a b) :
    SafeRun (program N rules) (halt N rules)
      (stateLen N i (reentryFlag e.flag e.phase) +
        (e.left ++ mixedKeys e.counters e.phase ++ e.right).length * p N +
        padding N i (reentryFlag e.flag e.phase))
      ⟨Stage1.marker10 N true, state3 N i (reentryFlag e.flag e.phase) ++
        testObjects N (e.left ++ mixedKeys e.counters e.phase ++ e.right) true⟩
      ⟨Stage1.marker N false, (if reentryFlag e.flag e.phase then [] else doubleMarker N) ++
        symbol N a ++ symbol N b ++ state1 N (rules i read).target false ++
        symbols N (rest.map keySymbol) ++ counters N e.counters.length ++
        symbols N (e.right.map keySymbol)⟩ := by
  have keys : mixedKeys e.counters e.phase = List.replicate e.counters.length 5 := by
    rw [lower]; exact mixedKeys_one_lower _ (by omega)
  have valid : ∀ k ∈ e.left ++ mixedKeys e.counters e.phase ++ e.right, 1 ≤ k ∧ k ≤ 6 := by
    rw [head, keys]
    intro k hk
    simp only [List.mem_append, List.mem_cons, List.mem_replicate] at hk
    rcases hk with ((h | h) | h) | h
    · cases read <;> simp_all
    · have := hr k h; omega
    · omega
    · have := hq k h; omega
  have sweep := table31_sweep_extended N i rules (reentryFlag e.flag e.phase)
    (e.left ++ mixedKeys e.counters e.phase ++ e.right) hi valid
  rw [head, keys] at sweep
  have marked : ∀ k ∈ rest ++ List.replicate e.counters.length 5 ++ e.right, 3 ≤ k ∧ k ≤ 6 := by
    intro k hk
    simp only [List.mem_append, List.mem_replicate] at hk
    rcases hk with (h | h) | h
    · have := hr k h; omega
    · omega
    · have := hq k h; omega
  have out : objectOutputs N rules i (reentryFlag e.flag e.phase)
      ((if read then 2 else 1) :: (rest ++ List.replicate e.counters.length 5 ++ e.right)) =
      (if reentryFlag e.flag e.phase then [] else doubleMarker N) ++
        symbol N a ++ symbol N b ++ state1 N (rules i read).target false ++
        symbols N (rest.map keySymbol) ++ counters N e.counters.length ++
        symbols N (e.right.map keySymbol) := by
    rw [show (if read then 2 else 1) :: (rest ++ List.replicate e.counters.length 5 ++ e.right) =
      [] ++ (if read then 2 else 1) :: (rest ++ List.replicate e.counters.length 5 ++ e.right) by rfl,
      outputs_unique_selected, restored_outputs _ _ _ _ _ marked, two_write_action _ _ _ _ _ _ _ hw]
    simp only [objectOutputs, List.flatMap_nil, List.nil_append, restoredObjects, List.flatMap_append]
    change _ ++ (restoredObjects N rest ++ restoredObjects N (List.replicate e.counters.length 5) ++
      restoredObjects N e.right) = _
    rw [restored_symbols N rest hr, restored_symbols N e.right hq]
    simp [restoredObjects, restoredObject, counters, List.flatMap_replicate, List.append_assoc]
  simp only [List.cons_append] at sweep
  rw [out] at sweep
  simpa [head, keys, List.cons_append] using sweep

/-- Actual safe loop and two-write sweep from the capacity invariant. -/
theorem interCapacity_through_two_write (N i : ℕ) (rules : Rules) (d : InterData)
    (exponent : ℕ) (read a b : Bool) (tail : List ℕ)
    (hi : 1 ≤ i ∧ i ≤ N) (hn : i ≠ N) (valid : interValid d)
    (inv : InterCapacityInvariant d) (power : liveCount d.counters = 2 ^ exponent)
    (head : d.left = (if read then 2 else 1) :: tail)
    (hw : (rules i read).write = .two a b) :
    ∃ t e rest, InterReentries N d t e ∧ liveCount e.counters = 1 ∧ e.phase = false ∧
      e.left = (if read then 2 else 1) :: rest ∧
      (∀ k ∈ rest, 3 ≤ k ∧ k ≤ 4) ∧ (∀ k ∈ e.right, 3 ≤ k ∧ k ≤ 4) ∧
      SafeRun (program N rules) (halt N rules)
        ((t + interPassTime N e.left e.right e.counters e.phase) +
          (stateLen N i (reentryFlag e.flag e.phase) +
            (e.left ++ mixedKeys e.counters e.phase ++ e.right).length * p N +
            padding N i (reentryFlag e.flag e.phase)))
        (interConfig N i rules d)
        ⟨Stage1.marker N false, (if reentryFlag e.flag e.phase then [] else doubleMarker N) ++
          symbol N a ++ symbol N b ++ state1 N (rules i read).target false ++
          symbols N (tail.map keySymbol) ++ counters N d.counters.length ++
          symbols N (d.right.map keySymbol)⟩ := by
  obtain ⟨t, e, run, one, lower, keys, restored, safe⟩ :=
    interCapacity_to_stage3 N i rules d exponent hi hn valid inv power
  obtain ⟨rest, he, hr, hq, hs, hqorder⟩ :=
    interCapacity_isolated N d e t read tail valid inv head run one
  have write := interleaved_isolated_two_write N i rules e read a b rest hi one lower he hr hq hw
  rw [hs, hqorder, interReentries_length N d e t run] at write
  exact ⟨t, e, rest, run, one, lower, he, hr, hq, safe_append _ _ safe write⟩

end Pcp5Lean.Simulation.Stage32
