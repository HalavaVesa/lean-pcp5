import Pcp5Lean.Stage3Boundary

/-! The least-capacity initial pass and the missing Table 3.1 counter row. -/
namespace Pcp5Lean.Simulation.Stage32
open Pcp5Lean.Simulation Pcp5Lean.Simulation.Stage1 Pcp5Lean.Simulation.Stage2
open Pcp5Lean.Simulation.Stage3

/-- A loop-local invariant, not a mere restatement of capacity minimality:
there are more than half as many unmarked tape objects as live counters,
and an upper marker cannot occur with only one live counter. -/
def CapacityLoopInvariant (d : LoopData) : Prop :=
  0 < liveCount d.counters ∧
  unmarkedCount d.keys ≤ liveCount d.counters ∧
  liveCount d.counters < 2 * unmarkedCount d.keys ∧
  (d.phase = true → 1 < liveCount d.counters)

/-- Least-capacity initialization establishes the stronger loop invariant. -/
theorem initial_capacity_loop_invariant (input : List Bool) (hne : input ≠ []) :
    CapacityLoopInvariant (initialData input (initialCapacity input)) := by
  have hp : 0 < input.length := List.length_pos_iff.mpr hne
  have upper := (initialCapacity_spec input).1
  have strict : initialCapacity input < 2 * input.length := by
    by_cases h : input.length = 1
    · simp [initialCapacity, h]
    · have hn : 1 < input.length := by omega
      have hl := Nat.pow_pred_clog_lt_self (b := 2) (by omega) hn
      have hc : 0 < Nat.clog 2 input.length := by
        have := Nat.clog_le_iff_le_pow (b := 2) (by omega) (x := input.length) (y := 0)
        simp at this
        omega
      have hs : Nat.clog 2 input.length - 1 + 1 = Nat.clog 2 input.length := by omega
      have he : 2 ^ Nat.clog 2 input.length = 2 * 2 ^ (Nat.clog 2 input.length - 1) := by
        conv_lhs => rw [← hs]
        rw [pow_succ]; omega
      change 2 ^ Nat.clog 2 input.length < 2 * input.length
      rw [he]
      simp only [Nat.pred_eq_sub_one] at hl
      omega
  unfold CapacityLoopInvariant
  have hc := (initial_admissible input (initialCapacity input)).2
  simp only [initialData] at hc ⊢
  rw [hc, initialKeys_count]
  simp only [Bool.false_eq_true, IsEmpty.forall_iff, and_true]
  exact ⟨(initialCapacity_spec input).2.1, upper, strict⟩

/-- One actual even Stage 1/2 re-entry preserves the invariant. -/
theorem capacity_loop_invariant_step (d : LoopData)
    (inv : CapacityLoopInvariant d) (even : liveCount d.counters % 2 = 0) :
    CapacityLoopInvariant (advance d) := by
  rcases inv with ⟨pos, bound, strict, phase⟩
  have hc := nextCounters_even_count d.counters d.phase even
  have hm := (markedKeys_count d.keys).1
  have hn := endPhase_parity d.keys false
  simp only [CapacityLoopInvariant, advance, hc, hm, hn]
  have hsmall : unmarkedCount d.keys % 2 ≠ 0 → 1 < liveCount d.counters / 2 := by
    intro odd
    omega
  refine ⟨by omega, by omega, by omega, ?_⟩
  intro h
  split at h <;> simp_all

/-- Preservation through the full finite Stage 1/2 re-entry relation. -/
theorem reachable_capacity_loop_invariant (N : ℕ) (d e : LoopData) (t : ℕ)
    (inv : CapacityLoopInvariant d) (run : Reentries N d t e) : CapacityLoopInvariant e := by
  induction run with
  | refl => exact inv
  | step even run ih => exact ih (capacity_loop_invariant_step _ inv even)

/-- The flag plus the current marker and residual strict slack remember the
original capacity comparison. This is another loop invariant, proved rather
than assumed. -/
def CapacityFlagMemory (d : LoopData) : Prop :=
  d.flag = true ∨ d.phase = true ∨ unmarkedCount d.keys < liveCount d.counters

theorem capacity_flag_memory_step (d : LoopData)
    (bound : unmarkedCount d.keys ≤ liveCount d.counters)
    (even : liveCount d.counters % 2 = 0) :
    CapacityFlagMemory (advance d) ↔ CapacityFlagMemory d := by
  unfold CapacityFlagMemory
  simp only [advance, reentryFlag, endPhase_parity, Bool.not_false,
    (markedKeys_count d.keys).1, nextCounters_even_count d.counters d.phase even]
  cases d.flag <;> cases d.phase <;> simp
  omega

theorem reachable_capacity_flag_memory (N : ℕ) (d e : LoopData) (t : ℕ)
    (inv : CapacityLoopInvariant d) (run : Reentries N d t e) :
    CapacityFlagMemory e ↔ CapacityFlagMemory d := by
  induction run with
  | refl => rfl
  | @step d e t even run ih =>
    exact (ih (capacity_loop_invariant_step d inv even)).trans
      (capacity_flag_memory_step d inv.2.1 even)

/-- This is the loop-local exclusion, applicable to any ordered re-entry
state satisfying the proved counting/phase invariant. It is conditional on
that invariant at the start; no global machine-boundary preservation is hidden. -/
theorem invariant_excludes_muprime_on_reachable_exit (N : ℕ) (d e : LoopData) (t : ℕ)
    (inv : CapacityLoopInvariant d) (run : Reentries N d t e)
    (one : liveCount e.counters = 1) :
    e.phase = false ∧
      mixedKeys e.counters e.phase = List.replicate d.counters.length 5 ∧
      restoredObjects N (mixedKeys e.counters e.phase) = counters N d.counters.length := by
  have he := reachable_capacity_loop_invariant N d e t inv run
  have lower : e.phase = false := by
    cases h : e.phase with
    | false => rfl
    | true => have := he.2.2.2 h; omega
  have len := reentries_counter_length N d e t run
  refine ⟨lower, ?_, ?_⟩
  · rw [lower, mixedKeys_one_lower e.counters (by omega), len]
  · rw [lower, mixedKeys_one_lower e.counters (by omega), len]
    simp [restoredObjects, restoredObject, counters, List.flatMap_replicate]

/-- At every reachable one-live-counter exit from genuine initialization the
marker is lower, including flagged exits. Thus no μ′ key can be selected. -/
theorem initial_least_capacity_no_muprime (N : ℕ) (input : List Bool) (hne : input ≠ [])
    (t : ℕ) (e : LoopData)
    (run : Reentries N (initialData input (initialCapacity input)) t e)
    (one : liveCount e.counters = 1) :
    e.phase = false ∧ mixedKeys e.counters e.phase = List.replicate (initialCapacity input) 5 ∧
      restoredObjects N (mixedKeys e.counters e.phase) = counters N (initialCapacity input) := by
  simpa [initialData] using invariant_excludes_muprime_on_reachable_exit N
    (initialData input (initialCapacity input)) e t (initial_capacity_loop_invariant input hne)
    run one

/-- The actual final state flag is exactly the paper's strict comparison,
for this initial Stage 1/2 loop, not for arbitrary later transitions. -/
theorem initial_least_capacity_exit_flag (N : ℕ) (input : List Bool) (hne : input ≠ [])
    (t : ℕ) (e : LoopData)
    (run : Reentries N (initialData input (initialCapacity input)) t e)
    (one : liveCount e.counters = 1) :
    (reentryFlag e.flag e.phase = true ↔ input.length < initialCapacity input) := by
  have inv0 := initial_capacity_loop_invariant input hne
  have inv := reachable_capacity_loop_invariant N _ _ _ inv0 run
  have memory := reachable_capacity_flag_memory N _ _ _ inv0 run
  have lower := (initial_least_capacity_no_muprime N input hne t e run one).1
  have u : unmarkedCount e.keys = 1 := by
    have h1 := inv.2.1
    have h2 := inv.2.2.1
    omega
  simp only [CapacityFlagMemory, lower, Bool.false_eq_true, u, one, Nat.lt_irrefl,
    initialData, initialKeys_count, or_false] at memory
  simp [liveCount] at memory
  simpa [reentryFlag, lower] using memory

/-- Actual safe initial execution through Table 3.1, with the full original
counter restored and the exact flag test. This is a single simulated transition;
it does not assert preservation at the next machine boundary. -/
theorem initial_least_capacity_through_table31 (N i : ℕ) (rules : Rules)
    (head : Bool) (tail : List Bool) (hi : 1 ≤ i ∧ i ≤ N) (hn : i ≠ N) :
    ∃ t e rest, Reentries N (initialData (head :: tail) (initialCapacity (head :: tail))) t e ∧
      liveCount e.counters = 1 ∧ e.keys = (if head then 2 else 1) :: rest ∧
      (∀ k ∈ rest, 3 ≤ k ∧ k ≤ 4) ∧ rest.map keySymbol = tail ∧
      e.phase = false ∧
      (reentryFlag e.flag e.phase = true ↔ (head :: tail).length < initialCapacity (head :: tail)) ∧
      mixedKeys e.counters e.phase = List.replicate (initialCapacity (head :: tail)) 5 ∧
      SafeRun (Stage3.program N rules) (Stage3.halt N rules)
        (t + passTime N e.keys e.counters e.phase +
          (stateLen N i (reentryFlag e.flag e.phase) +
           ((if head then 2 else 1) :: (rest ++ mixedKeys e.counters e.phase)).length * p N +
           padding N i (reentryFlag e.flag e.phase)))
        ⟨Stage1.marker N false, state1 N i false ++ tapes N (initialKeys (head :: tail)) ++
          (List.replicate (initialCapacity (head :: tail)) (mu N)).flatten⟩
        ⟨Stage1.marker N false, action N rules i (reentryFlag e.flag e.phase) head ++
          tapes N (initialKeys tail) ++ counters N (initialCapacity (head :: tail))⟩ := by
  obtain ⟨t, e, rest, hr, one, he, valid, order, run⟩ :=
    initial_through_table31 N i rules head tail hi hn
  have no := initial_least_capacity_no_muprime N (head :: tail) (by simp) t e hr one
  have flag := initial_least_capacity_exit_flag N (head :: tail) (by simp) t e hr one
  have ht := restored_tape_order N rest valid
  rw [order] at ht
  have hrest : restoredObjects N (rest ++ mixedKeys e.counters e.phase) =
      tapes N (initialKeys tail) ++ counters N (initialCapacity (head :: tail)) := by
    simp only [restoredObjects, List.flatMap_append]
    change restoredObjects N rest ++ restoredObjects N (mixedKeys e.counters e.phase) = _
    rw [ht, no.2.2]
  exact ⟨t, e, rest, hr, one, he, valid, order, no.1, flag, no.2.1,
    by simpa [hrest, List.append_assoc] using run⟩

/-- Minimal numeric capacity alone is insufficient: the same one-cell,
one-counter data with the *wrong upper initial marker* immediately selects μ′.
This is deliberately not an admissible equation (3) initialization. -/
theorem minimal_capacity_wrong_marker_loss (N : ℕ) :
    let d := { initialData [false] (initialCapacity [false]) with phase := true }
    initialCapacity [false] = 1 ∧
    Reentries N d 0 d ∧ reentryFlag d.flag d.phase = true ∧
    liveCount d.counters = 1 ∧ mixedKeys d.counters d.phase = [6] ∧
    restoredObjects N (mixedKeys d.counters d.phase) = counters N 0 := by
  have cap : initialCapacity [false] = 1 := by decide
  simp [cap, initialData, Reentries.refl, reentryFlag, liveCount, mixedKeys,
    restoredObjects, restoredObject, counters]

/-- A genuine flagged exit actually occurs at length three and capacity four;
the upper marker occurred earlier, while the exit marker is lower and all four
counter objects are restored. -/
theorem least_capacity_three_flagged (N i : ℕ) (rules : Rules)
    (hi : 1 ≤ i ∧ i ≤ N) (hn : i ≠ N) :
    ∃ t e rest, Reentries N (initialData [false, false, false] 4) t e ∧
      liveCount e.counters = 1 ∧ reentryFlag e.flag e.phase = true ∧
      e.phase = false ∧ mixedKeys e.counters e.phase = [5,5,5,5] ∧
      SafeRun (Stage3.program N rules) (Stage3.halt N rules)
        (t + passTime N e.keys e.counters e.phase +
          (stateLen N i (reentryFlag e.flag e.phase) +
           (1 :: (rest ++ mixedKeys e.counters e.phase)).length * p N +
           padding N i (reentryFlag e.flag e.phase)))
        ⟨Stage1.marker N false, state1 N i false ++ tapes N (initialKeys [false, false, false]) ++
          (List.replicate 4 (mu N)).flatten⟩
        ⟨Stage1.marker N false, action N rules i (reentryFlag e.flag e.phase) false ++
          tapes N (initialKeys [false, false]) ++ counters N 4⟩ := by
  have cap : initialCapacity [false, false, false] = 4 := by decide
  obtain ⟨t,e,rest,hr,one,_,_,_,lower,flag,keys,run⟩ :=
    initial_least_capacity_through_table31 N i rules false [false, false] hi hn
  have hf : reentryFlag e.flag e.phase = true := by
    apply flag.mpr
    simp [cap]
  refine ⟨t,e,rest,?_,one,hf,lower,?_,?_⟩
  · simpa [cap] using hr
  · simpa [cap] using keys
  · simpa [cap] using run

#print axioms initial_capacity_loop_invariant
#print axioms capacity_loop_invariant_step
#print axioms reachable_capacity_loop_invariant
#print axioms invariant_excludes_muprime_on_reachable_exit
#print axioms initial_least_capacity_no_muprime
#print axioms initial_least_capacity_exit_flag
#print axioms initial_least_capacity_through_table31
#print axioms minimal_capacity_wrong_marker_loss
#print axioms least_capacity_three_flagged
end Pcp5Lean.Simulation.Stage32
