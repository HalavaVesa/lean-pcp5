import Pcp5Lean.InterleavedSuccessor
import Pcp5Lean.LocalCounterRepair

/-! Stage3-local key-6 patch. Reused runs are transported only when their
actual selected instruction is unchanged; this is not a global simulation. -/
namespace Pcp5Lean.Simulation.LocalCounterRepair
open Pcp5Lean.Simulation Pcp5Lean.Simulation.Stage1 Pcp5Lean.Simulation.Stage2
open Pcp5Lean.Simulation.Stage3 Pcp5Lean.Simulation.Stage32

theorem unchanged_upper (N : ℕ) (rules : Rules) (pc : Fin (p N)) (h : z N ≤ pc.val) :
    (program N rules).appendant pc = (Stage32.program N rules).appendant pc := by
  simp [program, show ¬ pc.val < z N by omega]

/-- All live Table3 object rows except key 6 are untouched, including the
write rows and the counter key 5; positive states avoid the fixed 46 row. -/
theorem object_other_unchanged (N i k : ℕ) (rules : Rules) (flag : Bool)
    (hi : 1 ≤ i ∧ i ≤ N) (hk : 1 ≤ k ∧ k ≤ 5) :
    (program N rules).appendant (shiftPC (program N rules) (objectPC N rules i flag) k) =
      (Stage32.program N rules).appendant (shiftPC (Stage32.program N rules) (objectPC N rules i flag) k) := by
  have hv : (shiftPC (program N rules) (objectPC N rules i flag) k).val = base i flag + k := by
    change (shiftPC (Stage1.program N) (shiftPC (Stage1.program N) (Stage1.marker N false)
      (base i flag)) k).val = _
    rw [shift_add, selected_pc N _ false (by dsimp [base,z,nwZ]; split <;> omega)]
    simp
  apply unchanged_other_rows
  all_goals rw [hv]; cases flag <;> simp [base, Nat.add_mod] <;> omega

/-- Transport a reused one-hot run using only agreement at the selected row. -/
theorem transport_reused_spike (N off len : ℕ) (rules : Rules)
    (pc : Fin (p N)) (waiting : List Bool) (hoff : off < len)
    (agree : (program N rules).appendant (shiftPC (program N rules) pc off) =
      (Stage32.program N rules).appendant (shiftPC (Stage32.program N rules) pc off))
    (endpc : Fin (p N)) (endqueue : List Bool)
    (old : SafeRun (Stage32.program N rules) (Stage32.halt N rules) len
      ⟨pc, spike off len ++ waiting⟩ ⟨endpc, endqueue⟩) :
    SafeRun (program N rules) (Stage32.halt N rules) len
      ⟨pc, spike off len ++ waiting⟩ ⟨endpc, endqueue⟩ := by
  have hn : shiftPC (program N rules) pc off ≠ Stage32.halt N rules := by
    intro he
    have rr := cyclic_consume_zeros (Stage32.program N rules) pc off
      (true :: (List.replicate (len - off - 1) false ++ waiting))
    have rr' : CyclicRun (Stage32.program N rules) off ⟨pc, spike off len ++ waiting⟩
        ⟨shiftPC (Stage32.program N rules) pc off,
          true :: (List.replicate (len - off - 1) false ++ waiting)⟩ := by
      simpa [spike, List.append_assoc] using rr
    have hs := safe_prefix_no_firing _ _ old off hoff _ rr'
    apply hs
    exact ⟨he, _, rfl⟩
  have ht := traverse_spike (Stage32.program N rules) pc off len hoff waiting
  have eq := Stage2.run_unique (Stage32.program N rules) (safe_to_run _ _ old) ht
  cases eq
  apply safe_of_prefix
  · have htnew := traverse_spike (program N rules) pc off len hoff waiting
    rw [agree] at htnew
    exact htnew
  · exact spike_no_halt (program N rules) pc (Stage32.halt N rules) off len hoff waiting hn

theorem repaired_state31 (N i : ℕ) (rules : Rules) (flag : Bool) (waiting : List Bool)
    (hi : 1 ≤ i ∧ i ≤ N) :
    SafeRun (program N rules) (Stage32.halt N rules) (stateLen N i flag)
      ⟨Stage1.marker10 N true, state3 N i flag ++ waiting⟩
      ⟨objectPC N rules i flag, waiting ++ List.replicate (padding N i flag) false⟩ := by
  have hoff : stateOff i flag < stateLen N i flag := by
    dsimp [stateOff, stateLen, z, nwZ]; split <;> omega
  have hv : (shiftPC (program N rules) (Stage1.marker10 N true) (stateOff i flag)).val =
      z N + (10 + stateOff i flag) := by
    change (shiftPC (Stage1.program N) (Stage1.marker10 N true) (stateOff i flag)).val = _
    rw [Stage1.marker10, shift_add, selected_pc N _ true (by dsimp [stateOff,z,nwZ]; split <;> omega)]
    simp
  have agree : (program N rules).appendant
      (shiftPC (program N rules) (Stage1.marker10 N true) (stateOff i flag)) =
      (Stage32.program N rules).appendant
        (shiftPC (Stage32.program N rules) (Stage1.marker10 N true) (stateOff i flag)) := by
    apply unchanged_upper
    rw [hv]; omega
  have old := Stage32.transport_state31 N i rules flag waiting hi
  cases flag <;> simpa [state3, stateOff, stateLen, word] using
    transport_reused_spike N (stateOff i _) (stateLen N i _) rules (Stage1.marker10 N true)
      waiting hoff agree (objectPC N rules i _) (waiting ++ List.replicate (padding N i _) false)
      (by simpa [state3, stateOff, stateLen, word] using old)

def repairedOutput (N i : ℕ) (rules : Rules) (flag : Bool) (k : ℕ) : List Bool :=
  if k = 6 then mu N else objectOutput N rules i flag k

theorem repaired_object31 (N i k : ℕ) (rules : Rules) (flag : Bool) (waiting : List Bool)
    (hi : 1 ≤ i ∧ i ≤ N) (hk : 1 ≤ k ∧ k ≤ 6) :
    SafeRun (program N rules) (Stage32.halt N rules) (p N)
      ⟨objectPC N rules i flag, tape N k ++ waiting⟩
      ⟨objectPC N rules i flag, waiting ++ repairedOutput N i rules flag k⟩ := by
  have hoff : k < p N := by dsimp [p,z,nwZ]; omega
  have old := Stage32.transport_object31 N i k rules flag waiting hi hk
  by_cases h : k = 6
  · subst k
    have hn : shiftPC (program N rules) (objectPC N rules i flag) 6 ≠ Stage32.halt N rules := by
      intro he
      have rr := cyclic_consume_zeros (Stage32.program N rules) (objectPC N rules i flag) 6
        (true :: (List.replicate (p N - 6 - 1) false ++ waiting))
      have rr' : CyclicRun (Stage32.program N rules) 6
          ⟨objectPC N rules i flag, spike 6 (p N) ++ waiting⟩
          ⟨shiftPC (Stage32.program N rules) (objectPC N rules i flag) 6,
            true :: (List.replicate (p N - 6 - 1) false ++ waiting)⟩ := by
        simpa [spike, List.append_assoc] using rr
      have hs := safe_prefix_no_firing _ _ old 6 hoff _ (by simpa [tape, word] using rr')
      exact hs ⟨he, _, rfl⟩
    apply safe_of_prefix
    · simpa [repairedOutput] using restored_prime N i rules flag waiting hi
    · simpa [tape, word] using spike_no_halt (program N rules) (objectPC N rules i flag)
        (Stage32.halt N rules) 6 (p N) hoff waiting hn
  · have agree := object_other_unchanged N i k rules flag hi (by omega)
    simpa [tape, word, repairedOutput, h] using
      transport_reused_spike N k (p N) rules (objectPC N rules i flag) waiting hoff agree
        (objectPC N rules i flag) (waiting ++ objectOutput N rules i flag k)
        (by simpa [tape, word] using old)

/-- The complete repaired Stage3 sweep preserves queue order. -/
def repairedOutputs (N i : ℕ) (rules : Rules) (flag : Bool) (ks : List ℕ) : List Bool :=
  ks.flatMap (repairedOutput N i rules flag)

theorem repaired_objects31 (N i : ℕ) (rules : Rules) (flag : Bool) (ks : List ℕ)
    (waiting : List Bool) (hi : 1 ≤ i ∧ i ≤ N) (hk : ∀ k ∈ ks, 1 ≤ k ∧ k ≤ 6) :
    SafeRun (program N rules) (Stage32.halt N rules) (ks.length * p N)
      ⟨objectPC N rules i flag, tapes N ks ++ waiting⟩
      ⟨objectPC N rules i flag, waiting ++ repairedOutputs N i rules flag ks⟩ := by
  induction ks generalizing waiting with
  | nil => simpa [tapes, repairedOutputs] using
      (SafeRun.zero (P := program N rules) (h := Stage32.halt N rules)
        ⟨objectPC N rules i flag, waiting⟩)
  | cons k ks ih =>
    have h1 := repaired_object31 N i k rules flag (tapes N ks ++ waiting) hi (hk k (by simp))
    have h2 := ih (waiting ++ repairedOutput N i rules flag k) (by
      intro x hx; exact hk x (by simp [hx]))
    have hall := safe_append _ _ h1 (by simpa [List.append_assoc] using h2)
    simpa [tapes, repairedOutputs, List.flatMap_cons, List.append_assoc, Nat.succ_mul,
      Nat.add_comm] using hall

theorem repaired_padding31 (N i : ℕ) (rules : Rules) (flag : Bool) (waiting : List Bool)
    (hi : i ≤ N) :
    SafeRun (program N rules) (Stage32.halt N rules) (padding N i flag)
      ⟨objectPC N rules i flag, List.replicate (padding N i flag) false ++ waiting⟩
      ⟨Stage1.marker N false, waiting⟩ := by
  apply safe_of_prefix
  · have he : shiftPC (program N rules) (objectPC N rules i flag) (padding N i flag) =
        Stage1.marker N false := Stage3.padding_end N i rules flag hi
    simpa [he] using cyclic_consume_zeros (program N rules)
      (objectPC N rules i flag) (padding N i flag) waiting
  · intro k hk c run
    apply no_firing_while_consuming (program N rules) (Stage32.halt N rules)
      (objectPC N rules i flag) (List.replicate (padding N i flag) false) waiting ?_ run
      (by simpa using hk)
    intro j hj t ht
    simp only [List.drop_replicate] at ht
    cases h : padding N i flag - j with
    | zero => simp [h] at ht
    | succ n => simp [h, List.replicate_succ] at ht

theorem repaired_sweep31 (N i : ℕ) (rules : Rules) (flag : Bool) (ks : List ℕ)
    (hi : 1 ≤ i ∧ i ≤ N) (hk : ∀ k ∈ ks, 1 ≤ k ∧ k ≤ 6) :
    SafeRun (program N rules) (Stage32.halt N rules)
      (stateLen N i flag + ks.length * p N + padding N i flag)
      ⟨Stage1.marker10 N true, state3 N i flag ++ testObjects N ks true⟩
      ⟨Stage1.marker N false, repairedOutputs N i rules flag ks⟩ := by
  have h1 := repaired_state31 N i rules flag (tapes N ks) hi
  have h2 := repaired_objects31 N i rules flag ks (List.replicate (padding N i flag) false) hi hk
  have h3 := repaired_padding31 N i rules flag (repairedOutputs N i rules flag ks) hi.2
  have hall := safe_append _ _ (safe_append _ _ h1 (by simpa [List.append_assoc] using h2)) h3
  simpa [testObjects, testObject, tapes] using hall

/-- The patch restores both counter-key forms, not merely an aggregate count. -/
theorem repaired_mixed (N i : ℕ) (rules : Rules) (flag : Bool) (cs : List Bool) (phase : Bool) :
    repairedOutputs N i rules flag (mixedKeys cs phase) = counters N cs.length := by
  induction cs generalizing phase with
  | nil => rfl
  | cons b cs ih =>
    cases b <;> cases phase <;>
      simp only [mixedKeys, repairedOutputs, List.flatMap_cons]
    all_goals change mu N ++ repairedOutputs N i rules flag _ = counters N (cs.length + 1)
    all_goals rw [ih, counters_succ]

/-- Exact isolated-tape local repair for either marker and arbitrary counter
placement among a left and right marked segment. -/
theorem repaired_isolated_one_write (N i : ℕ) (rules : Rules) (flag read written : Bool)
    (rest right : List ℕ) (cs : List Bool) (phase : Bool)
    (hi : 1 ≤ i ∧ i ≤ N) (hr : ∀ k ∈ rest, 3 ≤ k ∧ k ≤ 4)
    (hq : ∀ k ∈ right, 3 ≤ k ∧ k ≤ 4) (hw : (rules i read).write = .one written) :
    SafeRun (program N rules) (Stage32.halt N rules)
      (stateLen N i flag + ((if read then 2 else 1) :: (rest ++ mixedKeys cs phase ++ right)).length * p N +
        padding N i flag)
      ⟨Stage1.marker10 N true, state3 N i flag ++
        testObjects N ((if read then 2 else 1) :: (rest ++ mixedKeys cs phase ++ right)) true⟩
      ⟨Stage1.marker N false, symbol N written ++ state1 N (rules i read).target false ++
        symbols N (rest.map keySymbol) ++ counters N cs.length ++ symbols N (right.map keySymbol)⟩ := by
  have valid : ∀ k ∈ (if read then 2 else 1) :: (rest ++ mixedKeys cs phase ++ right),
      1 ≤ k ∧ k ≤ 6 := by
    intro k hk
    simp only [List.mem_cons, List.mem_append] at hk
    rcases hk with h | (h | h) | h
    · cases read <;> simp_all
    · have := hr k h; omega
    · exact mixedKeys_valid cs phase k h
    · have := hq k h; omega
  have sweep := repaired_sweep31 N i rules flag _ hi valid
  have ht : ∀ ks, (∀ k ∈ ks, 3 ≤ k ∧ k ≤ 4) →
      repairedOutputs N i rules flag ks = symbols N (ks.map keySymbol) := by
    intro ks hks
    have eq : repairedOutputs N i rules flag ks = restoredObjects N ks := by
      induction ks with
      | nil => rfl
      | cons k ks ih =>
        have hk := hks k (by simp)
        have hh : ∀ x ∈ ks, 3 ≤ x ∧ x ≤ 4 := by
          intro x hx; exact hks x (by simp [hx])
        simp only [repairedOutputs, restoredObjects, List.flatMap_cons]
        change repairedOutput N i rules flag k ++ repairedOutputs N i rules flag ks =
          restoredObject N k ++ restoredObjects N ks
        rw [ih hh]
        rcases hk with ⟨ha, hb⟩
        interval_cases k <;> simp [repairedOutput, objectOutput, restoredObject]
    rw [eq, restored_symbols N ks hks]
  have out : repairedOutputs N i rules flag
      ((if read then 2 else 1) :: (rest ++ mixedKeys cs phase ++ right)) =
      symbol N written ++ state1 N (rules i read).target false ++
        symbols N (rest.map keySymbol) ++ counters N cs.length ++ symbols N (right.map keySymbol) := by
    simp only [repairedOutputs, List.flatMap_cons, List.flatMap_append]
    change repairedOutput N i rules flag (if read then 2 else 1) ++
      (repairedOutputs N i rules flag rest ++ repairedOutputs N i rules flag (mixedKeys cs phase) ++
        repairedOutputs N i rules flag right) = _
    rw [ht rest hr, repaired_mixed, ht right hq]
    cases read <;> simp [repairedOutput, objectOutput, one_write_action, hw, action, writeWord,
      List.append_assoc]
  rw [out] at sweep
  exact sweep

/-- The new rows cannot collide with the fixed first two row blocks, the
halt row, or positive-state Table1/2 residues. -/
theorem low_fixed_rows_unchanged (N : ℕ) (rules : Rules) (pc : Fin (p N))
    (low : pc.val < 60) :
    (program N rules).appendant pc = (Stage32.program N rules).appendant pc := by
  have h : pc.val / 30 < 2 := by omega
  simp [program, show ¬ 2 ≤ pc.val / 30 by omega]

theorem state12_residues_unchanged (N : ℕ) (rules : Rules) (pc : Fin (p N))
    (h : pc.val % 30 = 20 ∨ pc.val % 30 = 21 ∨ pc.val % 30 = 22 ∨
      pc.val % 30 = 25 ∨ pc.val % 30 = 26 ∨ pc.val % 30 = 27) :
    (program N rules).appendant pc = (Stage32.program N rules).appendant pc := by
  apply unchanged_other_rows <;> omega

theorem halt_row_unchanged (N : ℕ) (rules : Rules) :
    (program N rules).appendant (Stage32.halt N rules) =
      (Stage32.program N rules).appendant (Stage32.halt N rules) := by
  apply unchanged_other_rows <;> simp [Stage32.halt, Stage3.halt, Stage2.halt,
    Stage1.halt, nwH, Nat.add_mod]

/-- Exact concrete upper-exit Stage3 boundary, separately under the patched
program. The preceding literal run is not silently transported. -/
theorem repaired_reachable_upper_boundary (N i : ℕ) (rules : Rules) (written : Bool)
    (hi : 1 ≤ i ∧ i ≤ N) (hw : (rules i false).write = .one written) :
    SafeRun (program N rules) (Stage32.halt N rules)
      (stateLen N i true + [1,5,6].length * p N + padding N i true)
      ⟨Stage1.marker10 N true, state3 N i true ++ testObjects N [1,5,6] true⟩
      ⟨Stage1.marker N false, symbol N written ++ state1 N (rules i false).target false ++
        counters N 2⟩ := by
  have h := repaired_isolated_one_write N i rules true false written [] [] [false,true] true
    hi (by simp) (by simp) hw
  simpa [mixedKeys, symbols, List.append_assoc] using h

end Pcp5Lean.Simulation.LocalCounterRepair
