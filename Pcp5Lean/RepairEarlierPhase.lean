import Pcp5Lean.GeneralDoublingRepair

/-! Direct repaired executions of the actual Stage 3.1 state and object
traversals. In positive-numbered states their selected rows are not 45/46. -/
namespace Pcp5Lean.Simulation.DoublingRepair
open Pcp5Lean.Simulation Pcp5Lean.Simulation.Stage1 Pcp5Lean.Simulation.Stage2
open Pcp5Lean.Simulation.Stage3 Pcp5Lean.Simulation.Stage32

/-- The state object is read at an upper-half instruction, never a repaired row. -/
theorem stage31_state_unchanged (N i : ℕ) (rules : Rules) (flag : Bool)
    (waiting : List Bool) (hi : 1 ≤ i ∧ i ≤ N) :
    SafeRun (program N rules) (halt N rules) (stateLen N i flag)
      ⟨Stage1.marker10 N true, state3 N i flag ++ waiting⟩
      ⟨objectPC N rules i flag, waiting ++ List.replicate (padding N i flag) false⟩ := by
  have hoff : stateOff i flag < stateLen N i flag := by
    dsimp [stateOff, stateLen, z, nwZ]; split <;> omega
  have hv : (shiftPC (program N rules) (Stage1.marker10 N true) (stateOff i flag)).val =
      z N + (10 + stateOff i flag) := by
    change (shiftPC (Stage1.program N) (shiftPC (Stage1.program N)
      (Stage1.marker N true) 10) (stateOff i flag)).val = _
    rw [shift_add, selected_pc N _ true (by dsimp [stateOff,z,nwZ]; split <;> omega)]
    simp
  have agree : (program N rules).appendant
      (shiftPC (program N rules) (Stage1.marker10 N true) (stateOff i flag)) =
      (Stage32.program N rules).appendant
        (shiftPC (Stage32.program N rules) (Stage1.marker10 N true) (stateOff i flag)) := by
    apply unchanged <;> rw [hv] <;> dsimp [z,nwZ] <;> omega
  have old := Stage32.transport_state31 N i rules flag waiting hi
  cases flag <;> simpa [state3, stateOff, stateLen, word] using
    transport_spike N (stateOff i _) (stateLen N i _) rules (Stage1.marker10 N true)
      waiting hoff agree _ _ (by simpa [state3, stateOff, stateLen, word] using old)

/-- Every actual Stage 3.1 tape/counter key is read at a positive-state row,
which lies strictly above the two modified Stage 3.2 rows. -/
theorem stage31_object_unchanged (N i key : ℕ) (rules : Rules) (flag : Bool)
    (waiting : List Bool) (hi : 1 ≤ i ∧ i ≤ N) (hk : 1 ≤ key ∧ key ≤ 6) :
    SafeRun (program N rules) (halt N rules) (p N)
      ⟨objectPC N rules i flag, tape N key ++ waiting⟩
      ⟨objectPC N rules i flag, waiting ++ objectOutput N rules i flag key⟩ := by
  have hoff : key < p N := by dsimp [p,z,nwZ]; omega
  have hb : base i flag + key < z N := by dsimp [base,z,nwZ]; split <;> omega
  have hv : (shiftPC (program N rules) (objectPC N rules i flag) key).val =
      base i flag + key := by
    change (shiftPC (Stage1.program N) (shiftPC (Stage1.program N)
      (Stage1.marker N false) (base i flag)) key).val = _
    rw [shift_add, selected_pc N _ false hb]; simp
  have agree : (program N rules).appendant
      (shiftPC (program N rules) (objectPC N rules i flag) key) =
      (Stage32.program N rules).appendant
        (shiftPC (Stage32.program N rules) (objectPC N rules i flag) key) := by
    apply unchanged <;> rw [hv] <;> cases flag <;> simp [base] <;> omega
  have old := Stage32.transport_object31 N i key rules flag waiting hi hk
  simpa [tape, word] using transport_spike N key (p N) rules
    (objectPC N rules i flag) waiting hoff agree _ _ (by simpa [tape, word] using old)

/-- The full Stage 3.1 object list, not just its selected-row calculation,
executes in the repair with the same queue and exact time. -/
theorem stage31_objects_unchanged (N i : ℕ) (rules : Rules) (flag : Bool)
    (ks : List ℕ) (waiting : List Bool) (hi : 1 ≤ i ∧ i ≤ N)
    (hk : ∀ key ∈ ks, 1 ≤ key ∧ key ≤ 6) :
    SafeRun (program N rules) (halt N rules) (ks.length * p N)
      ⟨objectPC N rules i flag, tapes N ks ++ waiting⟩
      ⟨objectPC N rules i flag, waiting ++ objectOutputs N rules i flag ks⟩ := by
  induction ks generalizing waiting with
  | nil => simpa [tapes, objectOutputs] using
      (SafeRun.zero (P := program N rules) (h := halt N rules)
        ⟨objectPC N rules i flag, waiting⟩)
  | cons key ks ih =>
    have first := stage31_object_unchanged N i key rules flag (tapes N ks ++ waiting)
      hi (hk key (by simp))
    have rest := ih (waiting ++ objectOutput N rules i flag key)
      (by intro x hx; exact hk x (by simp [hx]))
    have joined := safe_append _ _ first (by simpa [List.append_assoc] using rest)
    simpa [tapes, objectOutputs, List.flatMap_cons, List.append_assoc,
      Nat.succ_mul, Nat.add_comm] using joined

/-- Complete real Stage 3.1 sweep, including the zero padding back to the
Stage 1 marker, runs directly in the repaired program. -/
theorem stage31_sweep_repaired (N i : ℕ) (rules : Rules) (flag : Bool) (ks : List ℕ)
    (hi : 1 ≤ i ∧ i ≤ N) (hk : ∀ key ∈ ks, 1 ≤ key ∧ key ≤ 6) :
    SafeRun (program N rules) (halt N rules)
      (stateLen N i flag + ks.length * p N + padding N i flag)
      ⟨Stage1.marker10 N true, state3 N i flag ++ testObjects N ks true⟩
      ⟨Stage1.marker N false, objectOutputs N rules i flag ks⟩ := by
  have first := stage31_state_unchanged N i rules flag (tapes N ks) hi
  have middle := stage31_objects_unchanged N i rules flag ks
    (List.replicate (padding N i flag) false) hi hk
  have last : SafeRun (program N rules) (halt N rules) (padding N i flag)
      ⟨objectPC N rules i flag, List.replicate (padding N i flag) false ++
        objectOutputs N rules i flag ks⟩
      ⟨Stage1.marker N false, objectOutputs N rules i flag ks⟩ := by
    apply safe_of_prefix
    · have endpc : shiftPC (program N rules) (objectPC N rules i flag) (padding N i flag) =
          Stage1.marker N false := Stage3.padding_end N i rules flag hi.2
      simpa [endpc] using cyclic_consume_zeros (program N rules)
        (objectPC N rules i flag) (padding N i flag) _
    · intro j hj d run
      apply no_firing_while_consuming (program N rules) (halt N rules) (objectPC N rules i flag)
        (List.replicate (padding N i flag) false) (objectOutputs N rules i flag ks) ?_ run
        (by simpa using hj)
      intro j hj rest he
      simp only [List.drop_replicate] at he
      cases h : padding N i flag - j with
      | zero => simp [h] at he
      | succ n => simp [h, List.replicate_succ] at he
  have all := safe_append _ _ (safe_append _ _ first
    (by simpa [List.append_assoc] using middle)) last
  simpa [testObjects, testObject, tapes] using all

/-- The Stage 2 state bit fires at offset `30*i+22` or `30*i+27`,
never at a changed row for a positive state number. -/
theorem stage21_state_unchanged (N i : ℕ) (rules : Rules) (flag : Bool)
    (waiting : List Bool) (hi : 1 ≤ i ∧ i ≤ N) :
    SafeRun (program N rules) (halt N rules) (p N + 10)
      ⟨Stage1.marker10 N false, state2 N i flag ++ waiting⟩
      ⟨Stage2.marker20 N false,
        waiting ++ List.replicate (p N - 20) false ++ state1 N i flag⟩ := by
  let off := 30*i + if flag then 17 else 12
  have hoff : 10 + off < z N := by dsimp [off,z,nwZ]; split <;> omega
  have hl : off < p N + 10 := by dsimp [off,p,z,nwZ]; split <;> omega
  have hv : (shiftPC (program N rules) (Stage1.marker10 N false) off).val = 10 + off := by
    change (shiftPC (Stage1.program N) (shiftPC (Stage1.program N)
      (Stage1.marker N false) 10) off).val = _
    rw [shift_add, selected_pc N _ false hoff]; simp
  have agree : (program N rules).appendant
      (shiftPC (program N rules) (Stage1.marker10 N false) off) =
      (Stage32.program N rules).appendant
        (shiftPC (Stage32.program N rules) (Stage1.marker10 N false) off) := by
    apply unchanged <;> rw [hv] <;> dsimp [off] <;> split <;> omega
  have old := Stage32.transport_state2 N i rules flag waiting hi
  simpa [state2, word, off, Stage2.marker10] using transport_spike N off (p N + 10)
    rules (Stage1.marker10 N false) waiting hl agree _ _
    (by simpa [state2, word, off, Stage2.marker10] using old)

/-- Actual Stage 2 object traversal, including marked and short keys. -/
theorem stage21_object_unchanged (N key : ℕ) (rules : Rules) (phase : Bool)
    (waiting : List Bool) (hk : 1 ≤ key ∧ key ≤ 6) :
    SafeRun (program N rules) (halt N rules) (size N key)
      ⟨Stage2.marker20 N phase, objectIn N key ++ waiting⟩
      ⟨Stage2.marker20 N (next key phase), waiting ++ objectOut N key phase⟩ := by
  let off := if key = 1 then 7 else if key = 2 then 8 else key
  have bound : 1 ≤ off ∧ off ≤ 8 := by
    dsimp [off]; split <;> (try split) <;> omega
  have hoff : off < size N key := by dsimp [size,p,z,nwZ]; split <;> omega
  have hv : (shiftPC (program N rules) (Stage2.marker20 N phase) off).val =
      (if phase then z N else 0) + (20 + off) := by
    change (shiftPC (Stage1.program N) (shiftPC (Stage1.program N)
      (Stage1.marker N phase) 20) off).val = _
    rw [shift_add, selected_pc N _ phase (by dsimp [z,nwZ]; omega)]
  have agree : (program N rules).appendant
      (shiftPC (program N rules) (Stage2.marker20 N phase) off) =
      (Stage32.program N rules).appendant
        (shiftPC (Stage32.program N rules) (Stage2.marker20 N phase) off) := by
    apply unchanged <;> rw [hv] <;> cases phase <;> simp [z,nwZ] <;> omega
  have input : objectIn N key = spike off (size N key) := by
    dsimp [off]
    rcases hk with ⟨lo, up⟩
    interval_cases key <;> simp [objectIn, testObject, tapePrime, tape, word, size]
  have old := Stage32.transport_object N key rules phase waiting hk
  rw [input] at old ⊢
  exact transport_spike N off (size N key) rules (Stage2.marker20 N phase) waiting
    hoff agree _ _ old

/-- Entire Stage 2 object sweep under the repaired appendants. -/
theorem stage21_objects_unchanged (N : ℕ) (rules : Rules) (ks : List ℕ)
    (phase : Bool) (waiting : List Bool) (hk : ∀ key ∈ ks, 1 ≤ key ∧ key ≤ 6) :
    SafeRun (program N rules) (halt N rules) (totalSize N ks)
      ⟨marker20 N phase, inputs N ks ++ waiting⟩
      ⟨marker20 N (endPhase ks phase), waiting ++ outputs N ks phase⟩ := by
  induction ks generalizing phase waiting with
  | nil => simpa [inputs, outputs, totalSize, endPhase] using
      (SafeRun.zero (P := program N rules) (h := halt N rules) ⟨marker20 N phase, waiting⟩)
  | cons key ks ih =>
    have first := stage21_object_unchanged N key rules phase (inputs N ks ++ waiting)
      (hk key (by simp))
    have rest := ih (next key phase) (waiting ++ objectOut N key phase)
      (by intro x hx; exact hk x (by simp [hx]))
    simpa [inputs, outputs, endPhase, totalSize, List.flatMap_cons, List.append_assoc] using
      safe_append _ _ first (by simpa [List.append_assoc] using rest)

/-- The full Stage 2.1 pass including its real zero-padding return. -/
theorem stage21_sweep_repaired (N i : ℕ) (rules : Rules) (flag : Bool) (ks : List ℕ)
    (hi : 1 ≤ i ∧ i ≤ N) (hk : ∀ key ∈ ks, 1 ≤ key ∧ key ≤ 6) :
    SafeRun (program N rules) (halt N rules) (p N + 10 + totalSize N ks + (p N - 20))
      ⟨Stage1.marker10 N false, state2 N i flag ++ testObjects N ks false⟩
      ⟨Stage1.marker N (endPhase ks false), state1 N i flag ++ outputs N ks false⟩ := by
  have first := stage21_state_unchanged N i rules flag (inputs N ks) hi
  have middle := stage21_objects_unchanged N rules ks false
    (List.replicate (p N - 20) false ++ state1 N i flag) hk
  have last : SafeRun (program N rules) (halt N rules) (p N - 20)
      ⟨marker20 N (endPhase ks false), List.replicate (p N - 20) false ++
        (state1 N i flag ++ outputs N ks false)⟩
      ⟨Stage1.marker N (endPhase ks false), state1 N i flag ++ outputs N ks false⟩ := by
    apply safe_of_prefix
    · have endpc : shiftPC (program N rules) (marker20 N (endPhase ks false)) (p N - 20) =
          Stage1.marker N (endPhase ks false) := by
        apply Fin.ext
        exact congrArg Fin.val (Stage2.return_marker N (endPhase ks false))
      simpa [endpc] using cyclic_consume_zeros (program N rules)
        (marker20 N (endPhase ks false)) (p N - 20) _
    · intro j hj d run
      apply no_firing_while_consuming (program N rules) (halt N rules)
        (marker20 N (endPhase ks false)) (List.replicate (p N - 20) false)
        (state1 N i flag ++ outputs N ks false) ?_ run (by simpa using hj)
      intro j hj rest he
      simp only [List.drop_replicate] at he
      cases h : p N - 20 - j with
      | zero => simp [h] at he
      | succ n => simp [h, List.replicate_succ] at he
  have all := safe_append _ _ (safe_append _ _ first
    (by simpa [List.append_assoc] using middle)) (by simpa [List.append_assoc] using last)
  simpa [inputs_eq_testObjects, List.append_assoc] using all

/-- Selected rows below 29 in either half are unchanged by the repair. -/
theorem stage12_fixed_selected (N off : ℕ) (rules : Rules) (phase : Bool)
    (h : off ≤ 28) :
    (program N rules).appendant (shiftPC (program N rules) (Stage1.marker N phase) off) =
      (Stage32.program N rules).appendant
        (shiftPC (Stage32.program N rules) (Stage1.marker N phase) off) := by
  have hv : (shiftPC (program N rules) (Stage1.marker N phase) off).val =
      (if phase then z N else 0) + off := selected_pc N off phase (by dsimp [z,nwZ]; omega)
  apply unchanged <;> rw [hv] <;> cases phase <;> simp [z,nwZ] <;> omega

theorem stage11_fixed_repaired (N key : ℕ) (rules : Rules) (phase : Bool)
    (waiting : List Bool) (hk : 1 ≤ key ∧ key ≤ 6) :
    SafeRun (program N rules) (halt N rules) (p N)
      ⟨Stage1.marker N phase, tape N key ++ waiting⟩
      ⟨Stage1.marker N phase, waiting ++ tape N key⟩ := by
  have off : key < p N := by dsimp [p,z,nwZ]; omega
  have old := Stage32.transport_fixed N key rules phase waiting hk
  simpa [tape, word] using transport_spike N key (p N) rules (Stage1.marker N phase)
    waiting off (stage12_fixed_selected N key rules phase (by omega)) _ _
    (by simpa [tape, word] using old)

theorem stage11_mu_repaired (N : ℕ) (rules : Rules) (phase : Bool) (waiting : List Bool) :
    SafeRun (program N rules) (halt N rules) (z N)
      ⟨Stage1.marker N phase, mu N ++ waiting⟩
      ⟨Stage1.marker N (!phase), waiting ++ tape N (if phase then 6 else 5)⟩ := by
  have off : 0 < z N := by dsimp [z,nwZ]; omega
  have old := Stage32.transport_mu N rules phase waiting
  simpa [mu, word] using transport_spike N 0 (z N) rules (Stage1.marker N phase)
    waiting off (stage12_fixed_selected N 0 rules phase (by omega)) _ _
    (by simpa [mu, word] using old)

theorem stage12_test_repaired (N key : ℕ) (rules : Rules) (phase : Bool)
    (waiting : List Bool) (hk : 1 ≤ key ∧ key ≤ 6) :
    SafeRun (program N rules) (halt N rules) (p N)
      ⟨Stage1.marker10 N phase, tape N key ++ waiting⟩
      ⟨Stage1.marker10 N phase, waiting ++ testObject N key phase⟩ := by
  have off : key < p N := by dsimp [p,z,nwZ]; omega
  have eq : shiftPC (program N rules) (Stage1.marker10 N phase) key =
      shiftPC (program N rules) (Stage1.marker N phase) (10 + key) := by
    change shiftPC (Stage1.program N) (shiftPC (Stage1.program N)
      (Stage1.marker N phase) 10) key = _
    rw [shift_add]
    rfl
  have eqold : shiftPC (Stage32.program N rules) (Stage1.marker10 N phase) key =
      shiftPC (Stage32.program N rules) (Stage1.marker N phase) (10 + key) := by
    apply Fin.ext
    exact congrArg Fin.val eq
  have agree : (program N rules).appendant
      (shiftPC (program N rules) (Stage1.marker10 N phase) key) =
      (Stage32.program N rules).appendant
        (shiftPC (Stage32.program N rules) (Stage1.marker10 N phase) key) := by
    rw [eq, eqold]
    change (program N rules).appendant
      (shiftPC (program N rules) (Stage1.marker N phase) (10 + key)) =
      (Stage32.program N rules).appendant
        (shiftPC (Stage32.program N rules) (Stage1.marker N phase) (10 + key))
    exact stage12_fixed_selected N (10+key) rules phase (by omega)
  have old := Stage32.transport_test_fixed N key rules phase waiting hk
  simpa [tape, word] using transport_spike N key (p N) rules (Stage1.marker10 N phase)
    waiting off agree _ _ (by simpa [tape, word] using old)

/-- State-code rows of the first two tables are distinct from the modified
fixed rows, even for the smallest positive state. -/
theorem stage12_state_selected (N i off : ℕ) (rules : Rules) (phase : Bool)
    (hi : 1 ≤ i ∧ i ≤ N)
    (hoff : off = 30*i+20 ∨ off = 30*i+25 ∨ off = 30*i+21 ∨ off = 30*i+26) :
    (program N rules).appendant (shiftPC (program N rules) (Stage1.marker N phase) off) =
      (Stage32.program N rules).appendant
        (shiftPC (Stage32.program N rules) (Stage1.marker N phase) off) := by
  have bound : off < z N := by rcases hoff with h | h | h | h <;> rw [h] <;>
    dsimp [z,nwZ] <;> omega
  have hv : (shiftPC (program N rules) (Stage1.marker N phase) off).val =
      (if phase then z N else 0) + off := selected_pc N off phase bound
  apply unchanged <;> rw [hv] <;> cases phase <;> simp [z,nwZ] <;>
    rcases hoff with h | h | h | h <;> rw [h] <;> omega

theorem stage11_state_repaired (N i : ℕ) (rules : Rules) (flag phase : Bool)
    (waiting : List Bool) (hi : 1 ≤ i ∧ i ≤ N) (hn : i ≠ N) :
    SafeRun (program N rules) (halt N rules) (p N)
      ⟨Stage1.marker N phase, state1 N i flag ++ waiting⟩
      ⟨Stage1.marker N phase, waiting ++
        (if phase then List.replicate (z N) false ++ state1prime N i true
         else state1prime N i flag)⟩ := by
  let off := 30*i + if flag then 25 else 20
  have hl : off < p N := by dsimp [off,p,z,nwZ]; split <;> omega
  have agree := stage12_state_selected N i off rules phase hi (by
    dsimp [off]; cases flag <;> simp)
  have old := Stage32.transport_state1 N i rules flag phase waiting hi hn
  simpa [state1, word, off, Stage2.marker] using transport_spike N off (p N) rules
    (Stage1.marker N phase) waiting hl agree _ _
    (by simpa [state1, word, off, Stage2.marker] using old)

theorem stage12_state_repaired (N i : ℕ) (rules : Rules) (flag phase : Bool)
    (waiting : List Bool) (hi : 1 ≤ i ∧ i ≤ N) (hn : i ≠ N) :
    SafeRun (program N rules) (halt N rules) (p N + 10)
      ⟨Stage1.marker N phase, state1prime N i flag ++ waiting⟩
      ⟨Stage1.marker10 N phase, waiting ++
        (if phase then state3 N i flag else state2 N i flag)⟩ := by
  let off := 30*i + if flag then 26 else 21
  have hl : off < p N + 10 := by dsimp [off,p,z,nwZ]; split <;> omega
  have agree := stage12_state_selected N i off rules phase hi (by
    dsimp [off]; cases flag <;> simp)
  have old := Stage32.transport_state1prime N i rules flag phase waiting hi hn
  simpa [state1prime, word, off, Stage2.marker, Stage2.marker10] using
    transport_spike N off (p N + 10) rules (Stage1.marker N phase) waiting hl agree _ _
      (by simpa [state1prime, word, off, Stage2.marker, Stage2.marker10] using old)

theorem stage11_fixed_many_repaired (N : ℕ) (rules : Rules) (ks : List ℕ) (phase : Bool)
    (waiting : List Bool) (hk : ∀ k ∈ ks, 1 ≤ k ∧ k ≤ 6) :
    SafeRun (program N rules) (halt N rules) (ks.length * p N)
      ⟨Stage1.marker N phase, tapes N ks ++ waiting⟩
      ⟨Stage1.marker N phase, waiting ++ tapes N ks⟩ := by
  induction ks generalizing waiting with
  | nil => simpa [tapes] using
      (SafeRun.zero (⟨Stage1.marker N phase, waiting⟩ : CyclicConfig (program N rules)) : SafeRun (program N rules) (halt N rules) 0 _ _)
  | cons k ks ih =>
    have hk' := hk k (by simp)
    have hfirst := stage11_fixed_repaired N k rules phase (tapes N ks ++ waiting) hk'
    have htail := ih (waiting ++ tape N k) (by
      intro x hx; exact hk x (by simp [hx]))
    have htail' : SafeRun (program N rules) (halt N rules) (ks.length * p N)
      ⟨Stage1.marker N phase, (tapes N ks ++ waiting) ++ tape N k⟩
      ⟨Stage1.marker N phase, (waiting ++ tape N k) ++ tapes N ks⟩ := by
      simpa [List.append_assoc] using htail
    have hall := safe_append _ _ hfirst htail'
    simpa [tapes, List.flatMap_cons, List.append_assoc, Nat.succ_mul, Nat.add_comm] using hall


theorem stage12_test_many_repaired (N : ℕ) (rules : Rules) (ks : List ℕ) (phase : Bool)
    (waiting : List Bool) (hk : ∀ k ∈ ks, 1 ≤ k ∧ k ≤ 6) :
    SafeRun (program N rules) (halt N rules) (ks.length * p N)
      ⟨Stage1.marker10 N phase, tapes N ks ++ waiting⟩
      ⟨Stage1.marker10 N phase, waiting ++ testObjects N ks phase⟩ := by
  induction ks generalizing waiting with
  | nil => simpa [tapes, testObjects] using
      (SafeRun.zero (⟨Stage1.marker10 N phase, waiting⟩ : CyclicConfig (program N rules)) : SafeRun (program N rules) (halt N rules) 0 _ _)
  | cons k ks ih =>
    have hfirst := stage12_test_repaired N k rules phase (tapes N ks ++ waiting) (hk k (by simp))
    have htail := ih (waiting ++ testObject N k phase) (by
      intro x hx; exact hk x (by simp [hx]))
    have htail' : SafeRun (program N rules) (halt N rules) (ks.length * p N)
      ⟨Stage1.marker10 N phase, (tapes N ks ++ waiting) ++ testObject N k phase⟩
      ⟨Stage1.marker10 N phase, (waiting ++ testObject N k phase) ++ testObjects N ks phase⟩ := by
      simpa [List.append_assoc] using htail
    have hall := safe_append _ _ hfirst htail'
    simpa [tapes, testObjects, testObject, List.flatMap_cons, List.append_assoc,
      Nat.succ_mul, Nat.add_comm] using hall


theorem stage12_sweep_repaired (N i : ℕ) (rules : Rules) (flag phase : Bool) (ks : List ℕ)
    (hi : 1 ≤ i ∧ i ≤ N) (hn : i ≠ N) (hk : ∀ key ∈ ks, 1 ≤ key ∧ key ≤ 6) :
    SafeRun (program N rules) (halt N rules) (p N + 10 + ks.length * p N)
      ⟨Stage1.marker N phase, state1prime N i flag ++ tapes N ks⟩
      ⟨Stage1.marker10 N phase, (if phase then state3 N i flag else state2 N i flag) ++
        testObjects N ks phase⟩ := by
  have first := stage12_state_repaired N i rules flag phase (tapes N ks) hi hn
  have rest := stage12_test_many_repaired N rules ks phase
    (if phase then state3 N i flag else state2 N i flag) hk
  simpa [List.append_assoc] using safe_append _ _ first rest


theorem stage11_mixed_repaired (N : ℕ) (rules : Rules) (cs : List Bool) (phase : Bool) (waiting : List Bool) :
    SafeRun (program N rules) (halt N rules) (mixedTime N cs)
      ⟨Stage1.marker N phase, mixedWords N cs ++ waiting⟩
      ⟨Stage1.marker N (mixedPhase cs phase), waiting ++ tapes N (mixedKeys cs phase)⟩ := by
  induction cs generalizing phase waiting with
  | nil => simpa [mixedTime, mixedWords, mixedPhase, mixedKeys, tapes] using
      (SafeRun.zero (⟨Stage1.marker N phase, waiting⟩ : CyclicConfig (program N rules)) : SafeRun (program N rules) (halt N rules) 0 _ _)
  | cons b cs ih =>
    cases b with
    | false =>
      have hf := stage11_fixed_repaired N 5 rules phase (mixedWords N cs ++ waiting) (by omega)
      have ht := ih phase (waiting ++ tape N 5)
      have hall := safe_append _ _ hf (by simpa [List.append_assoc] using ht)
      simpa [mixedTime, mixedWords, mixedPhase, mixedKeys, tapes, List.flatMap_cons,
        List.append_assoc] using hall
    | true =>
      have hf := stage11_mu_repaired N rules phase (mixedWords N cs ++ waiting)
      have ht := ih (!phase) (waiting ++ tape N (if phase then 6 else 5))
      have hall := safe_append _ _ hf (by simpa [List.append_assoc] using ht)
      simpa [mixedTime, mixedWords, mixedPhase, mixedKeys, tapes, List.flatMap_cons,
        List.append_assoc] using hall


theorem stage11_half_zeros_repaired (N : ℕ) (rules : Rules) (phase : Bool) (waiting : List Bool) :
    SafeRun (program N rules) (halt N rules) (z N)
      ⟨Stage1.marker N phase, List.replicate (z N) false ++ waiting⟩
      ⟨Stage1.marker N (!phase), waiting⟩ := by
  apply safe_of_prefix
  · have hm : shiftPC (program N rules) (Stage1.marker N phase) (z N) = Stage1.marker N (!phase) := by
      change shiftPC (Stage1.program N) (Stage1.marker N phase) (z N) = _
      exact Stage1.marker_half N phase
    simpa [hm] using cyclic_consume_zeros (program N rules) (Stage1.marker N phase) (z N) waiting
  · intro k hk c run
    apply no_firing_while_consuming (program N rules) (halt N rules) (Stage1.marker N phase)
      (List.replicate (z N) false) waiting ?_ run (by simpa using hk)
    intro j hj t ht
    simp only [List.drop_replicate] at ht
    cases h : z N - j with
    | zero => simp [h] at ht
    | succ n => simp [h, List.replicate_succ] at ht

/-- The state and ordered mixed objects are rotated, then the upper-row zero
prefix is actually consumed, yielding the exact test Stage1.marker and state flag. -/
theorem stage11_mixed_pass_repaired (N i : ℕ) (rules : Rules) (flag phase : Bool) (ks : List ℕ) (cs : List Bool)
    (hi : 1 ≤ i ∧ i ≤ N) (hn : i ≠ N)
    (hk : ∀ k ∈ ks, 1 ≤ k ∧ k ≤ 6) :
    SafeRun (program N rules) (halt N rules)
      (p N + ks.length * p N + mixedTime N cs + prefixTime N phase)
      ⟨Stage1.marker N phase, state1 N i flag ++ tapes N ks ++ mixedWords N cs⟩
      ⟨Stage1.marker N (testPhase cs phase), state1prime N i (reentryFlag flag phase) ++
        tapes N (ks ++ mixedKeys cs phase)⟩ := by
  let pref := if phase then List.replicate (z N) false else []
  let f := reentryFlag flag phase
  have hs := stage11_state_repaired N i rules flag phase (tapes N ks ++ mixedWords N cs) hi hn
  have hs' : SafeRun (program N rules) (halt N rules) (p N)
      ⟨Stage1.marker N phase, state1 N i flag ++ (tapes N ks ++ mixedWords N cs)⟩
      ⟨Stage1.marker N phase, tapes N ks ++ mixedWords N cs ++ (pref ++ state1prime N i f)⟩ := by
    cases phase <;> simpa [pref, f, reentryFlag, List.append_assoc] using hs
  have ht := stage11_fixed_many_repaired N rules ks phase (mixedWords N cs ++ (pref ++ state1prime N i f)) hk
  have hm := stage11_mixed_repaired N rules cs phase (pref ++ state1prime N i f ++ tapes N ks)
  have hall := safe_append _ _ (safe_append _ _ hs' (by simpa [List.append_assoc] using ht))
    (by simpa [List.append_assoc] using hm)
  cases phase with
  | false =>
    simpa [pref, f, reentryFlag, testPhase, prefixTime, tapes, List.flatMap_append,
      List.append_assoc] using hall
  | true =>
    have hz := stage11_half_zeros_repaired N rules (mixedPhase cs true)
      (state1prime N i f ++ tapes N ks ++ tapes N (mixedKeys cs true))
    have all := safe_append _ _ hall (by simpa [pref, List.append_assoc] using hz)
    simpa [pref, f, reentryFlag, testPhase, prefixTime, tapes, List.flatMap_append,
      List.append_assoc] using all

/-- General Table 1.1–1.2 pass at either re-entry Stage1.marker. -/
theorem stage11_12_mixed_pass_repaired (N i : ℕ) (rules : Rules) (flag phase : Bool) (ks : List ℕ) (cs : List Bool)
    (hi : 1 ≤ i ∧ i ≤ N) (hn : i ≠ N)
    (hk : ∀ k ∈ ks, 1 ≤ k ∧ k ≤ 6) :
    SafeRun (program N rules) (halt N rules)
      (p N + ks.length * p N + mixedTime N cs + prefixTime N phase +
        (p N + 10 + (ks ++ mixedKeys cs phase).length * p N))
      ⟨Stage1.marker N phase, state1 N i flag ++ tapes N ks ++ mixedWords N cs⟩
      ⟨Stage1.marker10 N (testPhase cs phase),
        (if testPhase cs phase then state3 N i (reentryFlag flag phase)
         else state2 N i (reentryFlag flag phase)) ++
          testObjects N (ks ++ mixedKeys cs phase) (testPhase cs phase)⟩ := by
  have hv : ∀ k ∈ ks ++ mixedKeys cs phase, 1 ≤ k ∧ k ≤ 6 := by
    intro k h
    rcases List.mem_append.mp h with h | h
    · exact hk k h
    · exact mixedKeys_valid cs phase k h
  exact safe_append _ _ (stage11_mixed_pass_repaired N i rules flag phase ks cs hi hn hk)
    (stage12_sweep_repaired N i rules (reentryFlag flag phase) (testPhase cs phase)
      (ks ++ mixedKeys cs phase) hi hn hv)


theorem stage12_even_iteration_repaired (N i : ℕ) (rules : Rules) (flag phase : Bool) (ks : List ℕ) (cs : List Bool)
    (hi : 1 ≤ i ∧ i ≤ N) (hn : i ≠ N)
    (hk : ∀ k ∈ ks, 1 ≤ k ∧ k ≤ 4) (he : liveCount cs % 2 = 0) :
    SafeRun (program N rules) (halt N rules) (iterationTime N ks cs phase)
      ⟨Stage1.marker N phase, state1 N i flag ++ tapes N ks ++ mixedWords N cs⟩
      ⟨Stage1.marker N (endPhase ks false),
        state1 N i (reentryFlag flag phase) ++ tapes N (markedKeys ks false) ++
          mixedWords N (nextCounters cs phase)⟩ := by
  have hk6 : ∀ k ∈ ks, 1 ≤ k ∧ k ≤ 6 := by
    intro k h; have := hk k h; omega
  have hv : ∀ k ∈ ks ++ mixedKeys cs phase, 1 ≤ k ∧ k ≤ 6 := by
    intro k h
    rcases List.mem_append.mp h with h | h
    · exact hk6 k h
    · exact mixedKeys_valid cs phase k h
  have h1 := stage11_12_mixed_pass_repaired N i rules flag phase ks cs hi hn hk6
  simp only [testPhase_parity, he, ↓reduceIte] at h1
  have h2 := stage21_sweep_repaired N i rules (reentryFlag flag phase) (ks ++ mixedKeys cs phase) hi hv
  have hall := safe_append _ _ h1 h2
  simpa [iterationTime, passTime, outputs_append, endPhase_append,
    (restore_mixed N cs phase (endPhase ks false)).1,
    (restore_mixed N cs phase (endPhase ks false)).2,
    outputs_markedKeys N ks false hk, List.append_assoc] using hall

/-- Odd live parity is the exact Stage 3 entrance; no Stage 3 execution is assumed. -/
theorem stage12_odd_stage3_repaired (N i : ℕ) (rules : Rules) (flag phase : Bool) (ks : List ℕ) (cs : List Bool)
    (hi : 1 ≤ i ∧ i ≤ N) (hn : i ≠ N)
    (hk : ∀ k ∈ ks, 1 ≤ k ∧ k ≤ 6) (ho : liveCount cs % 2 ≠ 0) :
    SafeRun (program N rules) (halt N rules) (passTime N ks cs phase)
      ⟨Stage1.marker N phase, state1 N i flag ++ tapes N ks ++ mixedWords N cs⟩
      ⟨Stage1.marker10 N true, state3 N i (reentryFlag flag phase) ++
        testObjects N (ks ++ mixedKeys cs phase) true⟩ := by
  simpa [passTime, testPhase_parity, ho] using stage11_12_mixed_pass_repaired N i rules flag phase ks cs hi hn hk

end Pcp5Lean.Simulation.DoublingRepair
