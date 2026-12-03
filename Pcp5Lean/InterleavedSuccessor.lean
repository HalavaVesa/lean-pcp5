import Pcp5Lean.InterleavedCapacity

/-! One-symbol successor from the physical interleaved loop, without rotations. -/
namespace Pcp5Lean.Simulation.Stage32
open Pcp5Lean.Simulation Pcp5Lean.Simulation.Stage1 Pcp5Lean.Simulation.Stage2
open Pcp5Lean.Simulation.Stage3

theorem interReentries_head (N : ℕ) (d e : InterData) (t k : ℕ) (tail : List ℕ)
    (head : d.left = k :: tail) (hk : k = 1 ∨ k = 2)
    (run : InterReentries N d t e) : ∃ tail', e.left = k :: tail' := by
  induction run generalizing tail with
  | refl => exact ⟨tail, head⟩
  | @step d e t even run ih =>
    apply ih (markedKeys tail true)
    change markedKeys d.left false = _
    rw [head, markedKeys_head k tail hk]

theorem interReentries_symbols (N : ℕ) (d e : InterData) (t : ℕ)
    (valid : interValid d) (run : InterReentries N d t e) :
    e.left.map keySymbol = d.left.map keySymbol ∧ e.right.map keySymbol = d.right.map keySymbol := by
  induction run with
  | refl => exact ⟨rfl, rfl⟩
  | @step d e t even run ih =>
    have h := ih (interAdvance_valid d valid)
    exact ⟨h.1.trans (markedKeys_symbols _ _ valid.1), h.2.trans (markedKeys_symbols _ _ valid.2)⟩

/-- Singleton plus the proved capacity bound isolates the first physical cell. -/
theorem interCapacity_isolated (N : ℕ) (d e : InterData) (t : ℕ) (read : Bool) (tail : List ℕ)
    (valid : interValid d) (inv : InterCapacityInvariant d)
    (head : d.left = (if read then 2 else 1) :: tail)
    (run : InterReentries N d t e) (one : liveCount e.counters = 1) :
    ∃ rest, e.left = (if read then 2 else 1) :: rest ∧
      (∀ k ∈ rest, 3 ≤ k ∧ k ≤ 4) ∧ (∀ k ∈ e.right, 3 ≤ k ∧ k ≤ 4) ∧
      rest.map keySymbol = tail.map keySymbol ∧ e.right.map keySymbol = d.right.map keySymbol := by
  have hk : (if read then 2 else 1) = 1 ∨ (if read then 2 else 1) = 2 := by cases read <;> simp
  obtain ⟨rest, he⟩ := interReentries_head N d e t _ tail head hk run
  have ve := interReentries_valid N d e t valid run
  have bound := (interCapacity_reentries N d e t inv run).2.1
  rw [one] at bound
  have zero : unmarkedCount (rest ++ e.right) = 0 := by
    unfold interTapeCount at bound
    rw [he] at bound
    simp [unmarkedCount, hk] at bound
    omega
  have vt : ∀ k ∈ rest ++ e.right, 1 ≤ k ∧ k ≤ 4 := by
    intro k hk'
    rcases List.mem_append.mp hk' with h | h
    · apply ve.1 k; rw [he]; simp [h]
    · exact ve.2 k h
  have marked := unmarked_tail _ zero vt
  have sym := interReentries_symbols N d e t valid run
  rw [he, head] at sym
  refine ⟨rest, he, ?_, ?_, ?_, sym.2⟩
  · intro k h; exact marked k (List.mem_append_left _ h)
  · intro k h; exact marked k (List.mem_append_right _ h)
  · exact (List.cons.inj sym.1).2

/-- Literal Stage3 one-write from an isolated lower singleton; the counters
remain between the tail and the right-hand segment. -/
theorem interleaved_isolated_one_write (N i : ℕ) (rules : Rules) (e : InterData)
    (read written : Bool) (rest : List ℕ)
    (hi : 1 ≤ i ∧ i ≤ N) (one : liveCount e.counters = 1) (lower : e.phase = false)
    (head : e.left = (if read then 2 else 1) :: rest)
    (hr : ∀ k ∈ rest, 3 ≤ k ∧ k ≤ 4) (hq : ∀ k ∈ e.right, 3 ≤ k ∧ k ≤ 4)
    (hw : (rules i read).write = .one written) :
    SafeRun (program N rules) (halt N rules)
      (stateLen N i (reentryFlag e.flag e.phase) +
        (e.left ++ mixedKeys e.counters e.phase ++ e.right).length * p N +
        padding N i (reentryFlag e.flag e.phase))
      ⟨Stage1.marker10 N true, state3 N i (reentryFlag e.flag e.phase) ++
        testObjects N (e.left ++ mixedKeys e.counters e.phase ++ e.right) true⟩
      ⟨Stage1.marker N false, symbol N written ++ state1 N (rules i read).target false ++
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
      symbol N written ++ state1 N (rules i read).target false ++
        symbols N (rest.map keySymbol) ++ counters N e.counters.length ++ symbols N (e.right.map keySymbol) := by
    rw [show (if read then 2 else 1) :: (rest ++ List.replicate e.counters.length 5 ++ e.right) =
      [] ++ (if read then 2 else 1) :: (rest ++ List.replicate e.counters.length 5 ++ e.right) by rfl,
      outputs_unique_selected, restored_outputs _ _ _ _ _ marked, one_write_action _ _ _ _ _ _ hw]
    simp only [objectOutputs, List.flatMap_nil, List.nil_append, restoredObjects, List.flatMap_append]
    change _ ++ (restoredObjects N rest ++ restoredObjects N (List.replicate e.counters.length 5) ++
      restoredObjects N e.right) = _
    rw [restored_symbols N rest hr, restored_symbols N e.right hq]
    simp [restoredObjects, restoredObject, counters, List.flatMap_replicate, List.append_assoc]
  have out' := out
  simp only [List.cons_append] at sweep
  rw [out'] at sweep
  simpa [head, keys, List.cons_append] using sweep

/-- A repeatable physical one-symbol successor under the explicit clean-cut
invariant. No rotation, global repair, or preservation of the next cut is assumed. -/
theorem interCapacity_through_one_write (N i : ℕ) (rules : Rules) (d : InterData)
    (exponent : ℕ) (read written : Bool) (tail : List ℕ)
    (hi : 1 ≤ i ∧ i ≤ N) (hn : i ≠ N) (valid : interValid d)
    (inv : InterCapacityInvariant d) (power : liveCount d.counters = 2 ^ exponent)
    (head : d.left = (if read then 2 else 1) :: tail)
    (hw : (rules i read).write = .one written) :
    ∃ t e rest, InterReentries N d t e ∧ liveCount e.counters = 1 ∧ e.phase = false ∧
      e.left = (if read then 2 else 1) :: rest ∧
      (∀ k ∈ rest, 3 ≤ k ∧ k ≤ 4) ∧ (∀ k ∈ e.right, 3 ≤ k ∧ k ≤ 4) ∧
      SafeRun (program N rules) (halt N rules)
        ((t + interPassTime N e.left e.right e.counters e.phase) +
          (stateLen N i (reentryFlag e.flag e.phase) +
            (e.left ++ mixedKeys e.counters e.phase ++ e.right).length * p N +
            padding N i (reentryFlag e.flag e.phase)))
        (interConfig N i rules d)
        ⟨Stage1.marker N false, symbol N written ++ state1 N (rules i read).target false ++
          symbols N (tail.map keySymbol) ++ counters N d.counters.length ++
          symbols N (d.right.map keySymbol)⟩ := by
  obtain ⟨t, e, run, one, lower, keys, restored, safe⟩ :=
    interCapacity_to_stage3 N i rules d exponent hi hn valid inv power
  obtain ⟨rest, he, hr, hq, hs, hqorder⟩ :=
    interCapacity_isolated N d e t read tail valid inv head run one
  have write := interleaved_isolated_one_write N i rules e read written rest hi one lower he hr hq hw
  rw [hs, hqorder, interReentries_length N d e t run] at write
  exact ⟨t, e, rest, run, one, lower, he, hr, hq, safe_append _ _ safe write⟩

end Pcp5Lean.Simulation.Stage32
