import Pcp5Lean.Stage32

/-! Exact counter restoration and Stage 3 boundaries in the five-table program. -/
namespace Pcp5Lean.Simulation.Stage32
open Pcp5Lean.Simulation Pcp5Lean.Simulation.Stage1 Pcp5Lean.Simulation.Stage2
open Pcp5Lean.Simulation.Stage3

/-- With at most one live counter and a lower-half marker, no μ′ is generated. -/
theorem mixedKeys_one_lower (cs : List Bool) (h : liveCount cs ≤ 1) :
    mixedKeys cs false = List.replicate cs.length 5 := by
  induction cs with
  | nil => rfl
  | cons b cs ih =>
    cases b with
    | false =>
      have ht : liveCount cs ≤ 1 := by simpa [liveCount] using h
      simpa only [mixedKeys, List.length_cons, List.replicate_succ, Bool.false_eq_true, ↓reduceIte] using congrArg (List.cons 5) (ih ht)
    | true =>
      have hc : liveCount (true :: cs) = liveCount cs + 1 := by simp [liveCount]
      rw [hc] at h
      have ht : liveCount cs = 0 := by omega
      have hz : ∀ xs, liveCount xs = 0 → ∀ phase,
          mixedKeys xs phase = List.replicate xs.length 5 := by
        intro xs
        induction xs with
        | nil => simp [mixedKeys]
        | cons b xs ih =>
          intro hc phase
          cases b with
          | false =>
            have hh : liveCount xs = 0 := by simpa [liveCount] using hc
            simpa only [mixedKeys, List.length_cons, List.replicate_succ, Bool.false_eq_true, ↓reduceIte] using congrArg (List.cons 5) (ih hh phase)
          | true => simp [liveCount] at hc
      simpa only [mixedKeys, List.length_cons, List.replicate_succ, Bool.false_eq_true,
        ↓reduceIte, Bool.not_false] using congrArg (List.cons 5) (hz cs ht true)

/-- An unflagged odd exit forces the lower marker, hence every counter is
restored to a short μ, in its original order, with no shape assumption. -/
theorem unflagged_counter_shape (N : ℕ) (e : LoopData)
    (one : liveCount e.counters = 1) (unflagged : reentryFlag e.flag e.phase = false) :
    restoredObjects N (mixedKeys e.counters e.phase) = counters N e.counters.length := by
  have phase : e.phase = false := by
    cases h : e.phase <;> simp [reentryFlag, h] at unflagged ⊢
  rw [phase, mixedKeys_one_lower e.counters (by omega)]
  simp [restoredObjects, restoredObject, counters, List.flatMap_replicate]

/-- In contrast, the upper marker can select μ′ and the literal Table 3.1
row erases it. This reachable two-counter trace is not a homogeneous
restoration; its flagged exit does not invoke the unflagged doubling case. -/
theorem flagged_upper_counter_loss (N : ℕ) :
    let d := initialData [false] 2
    let e := advance d
    Reentries N d (iterationTime N d.keys d.counters d.phase + 0) e ∧
    liveCount e.counters = 1 ∧ reentryFlag e.flag e.phase = true ∧
    mixedKeys e.counters e.phase = [5, 6] ∧
    restoredObjects N (mixedKeys e.counters e.phase) = counters N 1 ∧
    e.counters.length = 2 := by
  let d := initialData [false] 2
  let e := advance d
  have hr : Reentries N d (iterationTime N d.keys d.counters d.phase + 0) e := by
    apply Reentries.step
    · simp [d, initialData, liveCount]
    · exact Reentries.refl e
  refine ⟨hr, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [e, d, advance, initialData, initialKeys, endPhase, next,
    markedKeys, nextCounters, mixedKeys, liveCount, reentryFlag, restoredObjects,
    restoredObject, counters]

/-- Counter list length is invariant under the actual even re-entries. -/
theorem nextCounters_length (cs : List Bool) (phase : Bool) :
    (nextCounters cs phase).length = cs.length := by
  induction cs generalizing phase with
  | nil => rfl
  | cons b cs ih => simp [nextCounters, ih]

theorem reentries_counter_length (N : ℕ) (d e : LoopData) (t : ℕ)
    (hr : Reentries N d t e) : e.counters.length = d.counters.length := by
  induction hr with
  | refl => rfl
  | @step d e t he hr ih =>
    rw [ih]
    exact nextCounters_length _ _

/-- This is exactly the shape required by `table31_then_table32` at an
isolated lower-marker exit, with its counter size derived from the invariant. -/
theorem isolated_doubling_shape (N i : ℕ) (rules : Rules) (e : LoopData)
    (tailKeys : List ℕ) (tail : List Bool) (read a b : Bool)
    (one : liveCount e.counters = 1) (unflagged : reentryFlag e.flag e.phase = false)
    (valid : ∀ k ∈ tailKeys, 3 ≤ k ∧ k ≤ 4) (order : tailKeys.map keySymbol = tail) :
    symbol N a ++ symbol N b ++ state1 N (rules i read).target false ++
        objectOutputs N rules i false (tailKeys ++ mixedKeys e.counters e.phase) =
      symbols N [a, b] ++ state1 N (rules i read).target false ++
        symbols N tail ++ counters N e.counters.length := by
  have validAll : ∀ k ∈ tailKeys ++ mixedKeys e.counters e.phase, 3 ≤ k ∧ k ≤ 6 := by
    intro k hk
    rcases List.mem_append.mp hk with hk | hk
    · have := valid k hk; omega
    · have := mixedKeys_valid e.counters e.phase k hk
      have aux : ∀ cs ph, ∀ x ∈ mixedKeys cs ph, 3 ≤ x := by
        intro cs
        induction cs with
        | nil => simp [mixedKeys]
        | cons c cs ih =>
          intro ph x hx
          cases c <;> cases ph <;> simp [mixedKeys] at hx ⊢ <;>
            rcases hx with rfl | hx <;> first | omega | exact ih _ _ hx
      exact ⟨aux _ _ _ hk, this.2⟩
  rw [restored_outputs N i rules false _ validAll]
  have ht := restored_tape_order N tailKeys valid
  rw [order] at ht
  have hs : tapes N (initialKeys tail) = symbols N tail := by
    simp only [tapes, initialKeys, symbols, List.flatMap_map]
    congr 1
  simp only [restoredObjects, List.flatMap_append]
  change _ ++ (restoredObjects N tailKeys ++ restoredObjects N (mixedKeys e.counters e.phase)) = _
  rw [ht, hs, unflagged_counter_shape N e one unflagged]
  simp [symbols, List.flatMap_cons, List.append_assoc]

/-- Restored marked tape keys encode the same ordered binary tape. -/
theorem restored_symbols (N : ℕ) (ks : List ℕ)
    (valid : ∀ k ∈ ks, 3 ≤ k ∧ k ≤ 4) :
    restoredObjects N ks = symbols N (ks.map keySymbol) := by
  rw [restored_tape_order N ks valid]
  simp only [tapes, initialKeys, symbols, List.flatMap_map]
  congr 1

/-- Exact boundary for a unique read at an arbitrary tape position, in the
full five-table program. The queue is rotated around the generated state;
counters are retained exactly as produced by the checked table rows. -/
theorem table31_rotated_boundary (N i : ℕ) (rules : Rules) (flag read : Bool)
    (before after countersKeys : List ℕ) (hi : 1 ≤ i ∧ i ≤ N)
    (hb : ∀ k ∈ before, 3 ≤ k ∧ k ≤ 4)
    (ha : ∀ k ∈ after, 3 ≤ k ∧ k ≤ 4)
    (hc : ∀ k ∈ countersKeys, 5 ≤ k ∧ k ≤ 6) :
    SafeRun (program N rules) (halt N rules)
      (stateLen N i flag + (before ++ (if read then 2 else 1) ::
        (after ++ countersKeys)).length * p N + padding N i flag)
      ⟨Stage1.marker10 N true, state3 N i flag ++ testObjects N
        (before ++ (if read then 2 else 1) :: (after ++ countersKeys)) true⟩
      ⟨Stage1.marker N false, symbols N (before.map keySymbol) ++ action N rules i flag read ++
        symbols N (after.map keySymbol) ++ restoredObjects N countersKeys⟩ := by
  have hv : ∀ k ∈ before ++ (if read then 2 else 1) :: (after ++ countersKeys),
      1 ≤ k ∧ k ≤ 6 := by
    intro k hk
    simp only [List.mem_append, List.mem_cons] at hk
    rcases hk with hk | rfl | hk | hk
    · have := hb k hk; omega
    · cases read <;> simp
    · have := ha k hk; omega
    · have := hc k hk; omega
  have hr := table31_sweep_extended N i rules flag
    (before ++ (if read then 2 else 1) :: (after ++ countersKeys)) hi hv
  rw [outputs_unique_selected] at hr
  have vb : ∀ k ∈ before, 3 ≤ k ∧ k ≤ 6 := by
    intro k hk; have := hb k hk; omega
  have va : ∀ k ∈ after ++ countersKeys, 3 ≤ k ∧ k ≤ 6 := by
    intro k hk
    rcases List.mem_append.mp hk with hk | hk
    · have := ha k hk; omega
    · have := hc k hk; omega
  rw [restored_outputs N i rules flag before vb,
      restored_outputs N i rules flag (after ++ countersKeys) va,
      restored_symbols N before hb] at hr
  have split : restoredObjects N (after ++ countersKeys) =
      symbols N (after.map keySymbol) ++ restoredObjects N countersKeys := by
    simp only [restoredObjects, List.flatMap_append]
    change restoredObjects N after ++ _ = _
    rw [restored_symbols N after ha]
  simpa [split, List.append_assoc] using hr

/-- Every strict prefix of this arbitrary-position Stage 3 boundary is safe. -/
theorem table31_rotated_no_firing (N i : ℕ) (rules : Rules) (flag read : Bool)
    (before after countersKeys : List ℕ) (hi : 1 ≤ i ∧ i ≤ N)
    (hb : ∀ k ∈ before, 3 ≤ k ∧ k ≤ 4)
    (ha : ∀ k ∈ after, 3 ≤ k ∧ k ≤ 4)
    (hc : ∀ k ∈ countersKeys, 5 ≤ k ∧ k ≤ 6) :
    ∀ j < stateLen N i flag + (before ++ (if read then 2 else 1) ::
        (after ++ countersKeys)).length * p N + padding N i flag, ∀ c,
      CyclicRun (program N rules) j
        ⟨Stage1.marker10 N true, state3 N i flag ++ testObjects N
          (before ++ (if read then 2 else 1) :: (after ++ countersKeys)) true⟩ c →
      ¬ Fires (program N rules) (halt N rules) c :=
  safe_prefix_no_firing _ _ (table31_rotated_boundary N i rules flag read before after
    countersKeys hi hb ha hc)

/-- Composition without the old shape hypothesis: the isolated, unflagged
one-live-counter invariant supplies it and the exact doubled counter size. -/
theorem isolated_doubling_run (N i : ℕ) (rules : Rules) (e : LoopData)
    (read a b : Bool) (tailKeys : List ℕ) (tail : List Bool)
    (hi : 1 ≤ i ∧ i ≤ N) (hk : 1 ≤ (rules i read).target ∧ (rules i read).target ≤ N)
    (one : liveCount e.counters = 1) (unflagged : reentryFlag e.flag e.phase = false)
    (valid : ∀ k ∈ tailKeys, 3 ≤ k ∧ k ≤ 4) (order : tailKeys.map keySymbol = tail)
    (hw : (rules i read).write = .two a b) :
    SafeRun (program N rules) (halt N rules)
      ((stateLen N i false + ((if read then 2 else 1) ::
        (tailKeys ++ mixedKeys e.counters e.phase)).length * p N + padding N i false) +
       ((p N + 40) + [a,b].length * p N + p N + tail.length * p N +
        e.counters.length * z N + (p N - 40)))
      ⟨Stage1.marker10 N true, state3 N i false ++ testObjects N
        ((if read then 2 else 1) :: (tailKeys ++ mixedKeys e.counters e.phase)) true⟩
      ⟨Stage1.marker N (counterPhase e.counters.length false),
        symbols N [a,b] ++ state1 N (rules i read).target false ++ symbols N tail ++
          counters N (2 * e.counters.length)⟩ := by
  have phase : e.phase = false := by
    cases h : e.phase <;> simp [reentryFlag, h] at unflagged ⊢
  have hv : ∀ x ∈ tailKeys ++ mixedKeys e.counters e.phase, 3 ≤ x ∧ x ≤ 6 := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · have := valid x hx; omega
    · rw [phase, mixedKeys_one_lower e.counters (by omega)] at hx
      simp only [List.mem_replicate] at hx
      omega
  exact table31_then_table32 N i (rules i read).target e.counters.length rules read a b
    (tailKeys ++ mixedKeys e.counters e.phase) [a,b] tail hi hk hv hw rfl
    (isolated_doubling_shape N i rules e tailKeys tail read a b one unflagged valid order)

/-- The same shape at any actual initial re-entry has exactly the original
counter capacity, not merely some existential number of counter words. -/
theorem reachable_unflagged_counter_shape (N : ℕ) (input : List Bool) (capacity t : ℕ)
    (e : LoopData) (hr : Reentries N (initialData input capacity) t e)
    (one : liveCount e.counters = 1) (unflagged : reentryFlag e.flag e.phase = false) :
    restoredObjects N (mixedKeys e.counters e.phase) = counters N capacity := by
  have hlen := reentries_counter_length N _ _ _ hr
  simp only [initialData, List.length_replicate] at hlen
  rw [unflagged_counter_shape N e one unflagged, hlen]

/-- At an actual initial re-entry, the isolated composition doubles exactly
the initial counter capacity. -/
theorem reachable_isolated_doubling_run (N i capacity t : ℕ) (rules : Rules)
    (input : List Bool) (e : LoopData) (read a b : Bool)
    (tailKeys : List ℕ) (tail : List Bool)
    (hr : Reentries N (initialData input capacity) t e)
    (hi : 1 ≤ i ∧ i ≤ N) (hk : 1 ≤ (rules i read).target ∧ (rules i read).target ≤ N)
    (one : liveCount e.counters = 1) (unflagged : reentryFlag e.flag e.phase = false)
    (valid : ∀ k ∈ tailKeys, 3 ≤ k ∧ k ≤ 4) (order : tailKeys.map keySymbol = tail)
    (hw : (rules i read).write = .two a b) :
    SafeRun (program N rules) (halt N rules)
      ((stateLen N i false + ((if read then 2 else 1) ::
        (tailKeys ++ mixedKeys e.counters e.phase)).length * p N + padding N i false) +
       ((p N + 40) + [a,b].length * p N + p N + tail.length * p N +
        capacity * z N + (p N - 40)))
      ⟨Stage1.marker10 N true, state3 N i false ++ testObjects N
        ((if read then 2 else 1) :: (tailKeys ++ mixedKeys e.counters e.phase)) true⟩
      ⟨Stage1.marker N (counterPhase capacity false),
        symbols N [a,b] ++ state1 N (rules i read).target false ++ symbols N tail ++
          counters N (2 * capacity)⟩ := by
  have hlen := reentries_counter_length N _ _ _ hr
  simp only [initialData, List.length_replicate] at hlen
  simpa [hlen] using isolated_doubling_run N i rules e read a b tailKeys tail
    hi hk one unflagged valid order hw

/-- Explicit ordinary one-write boundary at any position of the read cell. -/
theorem table31_rotated_one (N i : ℕ) (rules : Rules) (flag read a : Bool)
    (before after countersKeys : List ℕ) (hi : 1 ≤ i ∧ i ≤ N)
    (hb : ∀ k ∈ before, 3 ≤ k ∧ k ≤ 4)
    (ha : ∀ k ∈ after, 3 ≤ k ∧ k ≤ 4)
    (hc : ∀ k ∈ countersKeys, 5 ≤ k ∧ k ≤ 6)
    (hw : (rules i read).write = .one a) :
    SafeRun (program N rules) (halt N rules)
      (stateLen N i flag + (before ++ (if read then 2 else 1) ::
        (after ++ countersKeys)).length * p N + padding N i flag)
      ⟨Stage1.marker10 N true, state3 N i flag ++ testObjects N
        (before ++ (if read then 2 else 1) :: (after ++ countersKeys)) true⟩
      ⟨Stage1.marker N false, symbols N (before.map keySymbol) ++ symbol N a ++
        state1 N (rules i read).target false ++ symbols N (after.map keySymbol) ++
        restoredObjects N countersKeys⟩ := by
  simpa [one_write_action N i rules flag read a hw, List.append_assoc] using
    table31_rotated_boundary N i rules flag read before after countersKeys hi hb ha hc

/-- Explicit two-write boundary, including the D placement for both flags. -/
theorem table31_rotated_two (N i : ℕ) (rules : Rules) (flag read a b : Bool)
    (before after countersKeys : List ℕ) (hi : 1 ≤ i ∧ i ≤ N)
    (hb : ∀ k ∈ before, 3 ≤ k ∧ k ≤ 4)
    (ha : ∀ k ∈ after, 3 ≤ k ∧ k ≤ 4)
    (hc : ∀ k ∈ countersKeys, 5 ≤ k ∧ k ≤ 6)
    (hw : (rules i read).write = .two a b) :
    SafeRun (program N rules) (halt N rules)
      (stateLen N i flag + (before ++ (if read then 2 else 1) ::
        (after ++ countersKeys)).length * p N + padding N i flag)
      ⟨Stage1.marker10 N true, state3 N i flag ++ testObjects N
        (before ++ (if read then 2 else 1) :: (after ++ countersKeys)) true⟩
      ⟨Stage1.marker N false, symbols N (before.map keySymbol) ++
        (if flag then [] else doubleMarker N) ++ symbol N a ++ symbol N b ++
        state1 N (rules i read).target false ++ symbols N (after.map keySymbol) ++
        restoredObjects N countersKeys⟩ := by
  simpa [two_write_action N i rules flag read a b hw, List.append_assoc] using
    table31_rotated_boundary N i rules flag read before after countersKeys hi hb ha hc

/-- With the isolated head first, an unflagged two-write transition followed
by doubling executes with no extra shape assumption. The re-entry trace is
used for counter size; isolation identifies the actual tape tail. -/
theorem initial_reentry_doubling (N i t : ℕ) (rules : Rules)
    (head a b : Bool) (tail : List Bool) (e : LoopData)
    (hr : Reentries N (initialData (head :: tail) (initialCapacity (head :: tail))) t e)
    (hi : 1 ≤ i ∧ i ≤ N) (hk : 1 ≤ (rules i head).target ∧ (rules i head).target ≤ N)
    (one : liveCount e.counters = 1) (unflagged : reentryFlag e.flag e.phase = false)
    (hw : (rules i head).write = .two a b) :
    ∃ tailKeys, e.keys = (if head then 2 else 1) :: tailKeys ∧
      SafeRun (program N rules) (halt N rules)
        ((stateLen N i false + (e.keys ++ mixedKeys e.counters e.phase).length * p N +
          padding N i false) + ((p N + 40) + [a,b].length * p N + p N +
          tail.length * p N + initialCapacity (head :: tail) * z N + (p N - 40)))
        ⟨Stage1.marker10 N true, state3 N i false ++
          testObjects N (e.keys ++ mixedKeys e.counters e.phase) true⟩
        ⟨Stage1.marker N (counterPhase (initialCapacity (head :: tail)) false),
          symbols N [a,b] ++ state1 N (rules i head).target false ++ symbols N tail ++
            counters N (2 * initialCapacity (head :: tail))⟩ := by
  obtain ⟨tailKeys, he, valid, order⟩ := initial_head_isolated N head tail t e hr one
  refine ⟨tailKeys, he, ?_⟩
  have h := reachable_isolated_doubling_run N i (initialCapacity (head :: tail)) t
    rules (head :: tail) e head a b tailKeys tail hr hi hk one unflagged valid order hw
  simpa [he] using h

/-- Logical tape read clockwise from a state separating the suffix and prefix. -/
def clockwiseTape (before after : List Bool) : List Bool := after ++ before

/-- The displayed queue `before ++ write ++ state ++ after` has exactly the
clockwise successor `after ++ before ++ write`. -/
theorem clockwise_rotation (before after written : List Bool) :
    clockwiseTape (before ++ written) after = after ++ before ++ written := by
  simp [clockwiseTape, List.append_assoc]

/-- The combined checked doubling run excludes distinguished firings at all
strict prefixes, without any extra counter-shape premise. -/
theorem isolated_doubling_no_firing (N i : ℕ) (rules : Rules) (e : LoopData)
    (read a b : Bool) (tailKeys : List ℕ) (tail : List Bool)
    (hi : 1 ≤ i ∧ i ≤ N) (hk : 1 ≤ (rules i read).target ∧ (rules i read).target ≤ N)
    (one : liveCount e.counters = 1) (unflagged : reentryFlag e.flag e.phase = false)
    (valid : ∀ k ∈ tailKeys, 3 ≤ k ∧ k ≤ 4) (order : tailKeys.map keySymbol = tail)
    (hw : (rules i read).write = .two a b) :
    ∀ j < (stateLen N i false + ((if read then 2 else 1) ::
        (tailKeys ++ mixedKeys e.counters e.phase)).length * p N + padding N i false) +
       ((p N + 40) + [a,b].length * p N + p N + tail.length * p N +
        e.counters.length * z N + (p N - 40)), ∀ c,
      CyclicRun (program N rules) j
        ⟨Stage1.marker10 N true, state3 N i false ++ testObjects N
          ((if read then 2 else 1) :: (tailKeys ++ mixedKeys e.counters e.phase)) true⟩ c →
      ¬ Fires (program N rules) (halt N rules) c :=
  safe_prefix_no_firing _ _ (isolated_doubling_run N i rules e read a b tailKeys tail
    hi hk one unflagged valid order hw)

#print axioms initial_reentry_doubling
#print axioms reachable_isolated_doubling_run
#print axioms flagged_upper_counter_loss
#print axioms reachable_unflagged_counter_shape
#print axioms table31_rotated_one
#print axioms table31_rotated_two
#print axioms clockwise_rotation
#print axioms isolated_doubling_no_firing
#print axioms table31_rotated_boundary
#print axioms table31_rotated_no_firing
#print axioms isolated_doubling_run
#print axioms mixedKeys_one_lower
#print axioms unflagged_counter_shape
#print axioms reentries_counter_length
#print axioms isolated_doubling_shape
end Pcp5Lean.Simulation.Stage32
