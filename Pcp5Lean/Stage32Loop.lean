import Pcp5Lean.CapacityInvariant

/-! Selected-row transport of the Stage 1/2 sweeps to the combined five-table program. -/
namespace Pcp5Lean.Simulation.Stage32
open Pcp5Lean.Simulation Pcp5Lean.Simulation.Stage1 Pcp5Lean.Simulation.Stage2 Pcp5Lean.Simulation.Stage3

theorem selected32 (N off : ℕ) (rules : Rules) (phase : Bool) (hoff : off < z N)
    (h : off ≤ 28 ∨ ∃ i r, off = 30*i+r ∧
      (r = 20 ∨ r = 21 ∨ r = 22 ∨ r = 25 ∨ r = 26 ∨ r = 27)) :
    (program N rules).appendant (shiftPC (program N rules) (Stage1.marker N phase) off) =
      (Stage3.program N rules).appendant (shiftPC (Stage3.program N rules) (Stage1.marker N phase) off) := by
  have hv : (shiftPC (program N rules) (Stage1.marker N phase) off).val =
      (if phase then z N else 0) + off := selected_pc N off phase hoff
  have hv' : (shiftPC (Stage3.program N rules) (Stage1.marker N phase) off).val =
      (if phase then z N else 0) + off := selected_pc N off phase hoff
  have ha : lower4 N rules off = lower3 N rules off ∧ upper4 N off = upper3 N off := by
    rcases h with h | ⟨i,r,rfl,hr⟩
    · exact old_fixed_agreement N off rules h
    · exact old_state_agreement N i r rules (by rcases hr with h | h | h | h | h | h <;> simp [h])
  change (if (shiftPC (program N rules) (Stage1.marker N phase) off).val < z N then _ else _) =
    (if (shiftPC (Stage3.program N rules) (Stage1.marker N phase) off).val < z N then _ else _)
  rw [hv,hv']
  cases phase <;> simp [hoff,ha.1,ha.2]

theorem transport_fixed (N k : ℕ) (rules : Rules) (phase : Bool) (waiting : List Bool)
    (hk : 1 ≤ k ∧ k ≤ 6) :
    SafeRun (program N rules) (halt N rules) (p N)
      ⟨Stage1.marker N phase, tape N k ++ waiting⟩
      ⟨Stage1.marker N phase, waiting ++ tape N k⟩ := by
  have hoff : k < p N := by dsimp [p, z, nwZ]; omega
  have ha := selected32 N k rules phase (by dsimp [z, nwZ]; omega) (Or.inl (by omega))
  have old := Stage3.transport_fixed N k rules phase waiting hk
  simpa [tape, word] using transport_spike N k (p N) rules (Stage1.marker N phase)
    waiting hoff ha (Stage1.marker N phase) (waiting ++ tape N k) (by simpa [tape, word] using old)

theorem transport_mu (N : ℕ) (rules : Rules) (phase : Bool) (waiting : List Bool) :
    SafeRun (program N rules) (halt N rules) (z N)
      ⟨Stage1.marker N phase, mu N ++ waiting⟩
      ⟨Stage1.marker N (!phase), waiting ++ tape N (if phase then 6 else 5)⟩ := by
  have hoff : 0 < z N := by dsimp [z, nwZ]; omega
  have ha := selected32 N 0 rules phase hoff (Or.inl (by omega))
  have old := Stage3.transport_mu N rules phase waiting
  simpa [mu, word] using transport_spike N 0 (z N) rules (Stage1.marker N phase)
    waiting hoff ha (Stage1.marker N (!phase)) (waiting ++ tape N (if phase then 6 else 5))
      (by simpa [mu, word] using old)

theorem transport_state1 (N i : ℕ) (rules : Rules) (flag phase : Bool) (waiting : List Bool)
    (hi : 1 ≤ i ∧ i ≤ N) (hn : i ≠ N) :
    SafeRun (program N rules) (halt N rules) (p N)
      ⟨Stage1.marker N phase, state1 N i flag ++ waiting⟩
      ⟨Stage1.marker N phase, waiting ++
        (if phase then List.replicate (z N) false ++ state1prime N i true
         else state1prime N i flag)⟩ := by
  let off := 30*i + if flag then 25 else 20
  have ho : off < z N := by dsimp [off, z, nwZ]; split <;> omega
  have hl : off < p N := by dsimp [p]; omega
  have ha := selected32 N off rules phase ho (Or.inr ⟨i, _, rfl, by
    cases flag <;> simp⟩)
  have old := Stage3.transport_state1 N i rules flag phase waiting hi hn
  simpa [state1, word, off, Stage2.marker] using transport_spike N off (p N) rules
    (Stage1.marker N phase) waiting hl ha (Stage1.marker N phase) _
      (by simpa [state1, word, off, Stage2.marker] using old)

theorem transport_state1prime (N i : ℕ) (rules : Rules) (flag phase : Bool) (waiting : List Bool)
    (hi : 1 ≤ i ∧ i ≤ N) (hn : i ≠ N) :
    SafeRun (program N rules) (halt N rules) (p N + 10)
      ⟨Stage1.marker N phase, state1prime N i flag ++ waiting⟩
      ⟨Stage1.marker10 N phase, waiting ++ (if phase then state3 N i flag else state2 N i flag)⟩ := by
  let off := 30*i + if flag then 26 else 21
  have ho : off < z N := by dsimp [off, z, nwZ]; split <;> omega
  have hl : off < p N + 10 := by dsimp [p]; omega
  have ha := selected32 N off rules phase ho (Or.inr ⟨i, _, rfl, by
    cases flag <;> simp⟩)
  have old := Stage3.transport_state1prime N i rules flag phase waiting hi hn
  simpa [state1prime, word, off, Stage2.marker, Stage2.marker10] using
    transport_spike N off (p N + 10) rules (Stage1.marker N phase) waiting hl ha
      (Stage1.marker10 N phase) _
      (by simpa [state1prime, word, off, Stage2.marker, Stage2.marker10] using old)

theorem transport_test_fixed (N k : ℕ) (rules : Rules) (phase : Bool) (waiting : List Bool)
    (hk : 1 ≤ k ∧ k ≤ 6) :
    SafeRun (program N rules) (halt N rules) (p N)
      ⟨Stage1.marker10 N phase, tape N k ++ waiting⟩
      ⟨Stage1.marker10 N phase, waiting ++ testObject N k phase⟩ := by
  have hl : k < p N := by dsimp [p, z, nwZ]; omega
  have ha := selected32 N (10+k) rules phase (by dsimp [z, nwZ]; omega) (Or.inl (by omega))
  have ha' : (program N rules).appendant (shiftPC (program N rules) (Stage1.marker10 N phase) k) =
      (Stage3.program N rules).appendant (shiftPC (Stage3.program N rules) (Stage1.marker10 N phase) k) := by
    have hn : shiftPC (program N rules) (Stage1.marker10 N phase) k =
        shiftPC (program N rules) (Stage1.marker N phase) (10+k) := by
      apply Fin.ext
      change ((Stage1.marker10 N phase).val + k) % p N =
        ((Stage1.marker N phase).val + (10+k)) % p N
      rw [show (Stage1.marker10 N phase).val = (if phase then z N else 0) + 10 from
        selected_pc N 10 phase (by dsimp [z, nwZ]; omega), Stage1.marker_val]
      congr 1; omega
    have ho : shiftPC (Stage3.program N rules) (Stage1.marker10 N phase) k =
        shiftPC (Stage3.program N rules) (Stage1.marker N phase) (10+k) := by
      apply Fin.ext
      exact congrArg Fin.val hn
    rw [hn, ho]
    exact ha
  have old := Stage3.transport_test_fixed N k rules phase waiting hk
  simpa [tape, word, Stage2.marker10] using transport_spike N k (p N) rules
    (Stage1.marker10 N phase) waiting hl ha' (Stage1.marker10 N phase) _
    (by simpa [tape, word, Stage2.marker10] using old)

theorem transport_state2 (N i : ℕ) (rules : Rules) (flag : Bool) (waiting : List Bool)
    (hi : 1 ≤ i ∧ i ≤ N) :
    SafeRun (program N rules) (halt N rules) (p N + 10)
      ⟨Stage1.marker10 N false, state2 N i flag ++ waiting⟩
      ⟨Stage2.marker20 N false, waiting ++ List.replicate (p N - 20) false ++ state1 N i flag⟩ := by
  let off := 30*i + if flag then 17 else 12
  have hoff : 10 + off < z N := by dsimp [off, z, nwZ]; split <;> omega
  have hl : off < p N + 10 := by dsimp [off, p, z, nwZ]; split <;> omega
  have ha : (program N rules).appendant
      (shiftPC (program N rules) (Stage1.marker N false) (10+off)) =
      (Stage3.program N rules).appendant
        (shiftPC (Stage3.program N rules) (Stage1.marker N false) (10+off)) := by
    apply selected32 N (10+off) rules false hoff
    right
    cases flag with
    | false => exact ⟨i, 22, by dsimp [off]; omega, by simp⟩
    | true => exact ⟨i, 27, by dsimp [off]; omega, by simp⟩
  have ha' : (program N rules).appendant (shiftPC (program N rules) (Stage1.marker10 N false) off) =
      (Stage3.program N rules).appendant (shiftPC (Stage3.program N rules) (Stage1.marker10 N false) off) := by
    have hn : shiftPC (program N rules) (Stage1.marker10 N false) off =
        shiftPC (program N rules) (Stage1.marker N false) (10+off) := by
      apply Fin.ext
      change ((Stage1.marker10 N false).val + off) % p N =
        ((Stage1.marker N false).val + (10+off)) % p N
      rw [show (Stage1.marker10 N false).val = (if false then z N else 0) + 10 from
        selected_pc N 10 false (by dsimp [z, nwZ]; omega), Stage1.marker_val]
      congr 1; omega
    have ho : shiftPC (Stage3.program N rules) (Stage1.marker10 N false) off =
        shiftPC (Stage3.program N rules) (Stage1.marker N false) (10+off) := by
      apply Fin.ext
      exact congrArg Fin.val hn
    rw [hn, ho]
    exact ha
  have old := Stage3.transport_state2 N i rules flag waiting hi
  simpa [state2, word, off, Stage2.marker10] using transport_spike N off (p N + 10) rules
    (Stage1.marker10 N false) waiting hl ha' (Stage2.marker20 N false) _
    (by simpa [state2, word, off, Stage2.marker10] using old)

/-- Every Stage 2 object firing uses one of the fixed rows 23--28. -/
theorem transport_object (N k : ℕ) (rules : Rules) (phase : Bool) (waiting : List Bool)
    (hk : 1 ≤ k ∧ k ≤ 6) :
    SafeRun (program N rules) (halt N rules) (size N k)
      ⟨Stage2.marker20 N phase, objectIn N k ++ waiting⟩
      ⟨Stage2.marker20 N (next k phase), waiting ++ objectOut N k phase⟩ := by
  let off := if k = 1 then 7 else if k = 2 then 8 else k
  have hv : 1 ≤ off ∧ off ≤ 8 := by
    dsimp [off]; split <;> (try split) <;> omega
  have ho : 20 + off < z N := by dsimp [z, nwZ]; omega
  have hoff : off < size N k := by
    dsimp [size, p, z, nwZ]; split <;> omega
  have ha := selected32 N (20+off) rules phase ho (Or.inl (by omega))
  have ha' : (program N rules).appendant (shiftPC (program N rules) (Stage2.marker20 N phase) off) =
      (Stage3.program N rules).appendant (shiftPC (Stage3.program N rules) (Stage2.marker20 N phase) off) := by
    have hn : shiftPC (program N rules) (Stage2.marker20 N phase) off =
        shiftPC (program N rules) (Stage1.marker N phase) (20+off) := by
      apply Fin.ext
      change ((Stage2.marker20 N phase).val + off) % p N =
        ((Stage1.marker N phase).val + (20+off)) % p N
      rw [Stage2.marker20_val, Stage1.marker_val]
      congr 1; omega
    have hm : shiftPC (Stage3.program N rules) (Stage2.marker20 N phase) off =
        shiftPC (Stage3.program N rules) (Stage1.marker N phase) (20+off) := by
      apply Fin.ext; exact congrArg Fin.val hn
    rw [hn, hm]; exact ha
  have hinput : objectIn N k = spike off (size N k) := by
    dsimp [off]
    rcases hk with ⟨lo,up⟩
    interval_cases k <;> simp [objectIn, testObject, tapePrime, tape, word, size]
  rw [hinput]
  exact transport_spike N off (size N k) rules (Stage2.marker20 N phase) waiting hoff ha'
    (Stage2.marker20 N (next k phase)) (waiting ++ objectOut N k phase)
    (by simpa [hinput] using Stage3.transport_object N k rules phase waiting hk)

theorem extended_test_many (N : ℕ) (rules : Rules) (ks : List ℕ) (phase : Bool)
    (waiting : List Bool) (hk : ∀ k ∈ ks, 1 ≤ k ∧ k ≤ 6) :
    SafeRun (program N rules) (halt N rules) (ks.length * p N)
      ⟨Stage1.marker10 N phase, tapes N ks ++ waiting⟩
      ⟨Stage1.marker10 N phase, waiting ++ testObjects N ks phase⟩ := by
  induction ks generalizing waiting with
  | nil => simpa [tapes, testObjects] using
      (SafeRun.zero (⟨Stage1.marker10 N phase, waiting⟩ : CyclicConfig (program N rules)) : SafeRun (program N rules) (halt N rules) 0 _ _)
  | cons k ks ih =>
    have hfirst := transport_test_fixed N k rules phase (tapes N ks ++ waiting) (hk k (by simp))
    have htail := ih (waiting ++ testObject N k phase) (by
      intro x hx; exact hk x (by simp [hx]))
    have htail' : SafeRun (program N rules) (halt N rules) (ks.length * p N)
      ⟨Stage1.marker10 N phase, (tapes N ks ++ waiting) ++ testObject N k phase⟩
      ⟨Stage1.marker10 N phase, (waiting ++ testObject N k phase) ++ testObjects N ks phase⟩ := by
      simpa [List.append_assoc] using htail
    have hall := safe_append _ _ hfirst htail'
    simpa [tapes, testObjects, testObject, List.flatMap_cons, List.append_assoc,
      Nat.succ_mul, Nat.add_comm] using hall

theorem extended_table12 (N i : ℕ) (rules : Rules) (flag phase : Bool) (ks : List ℕ)
    (hip : 1 ≤ i) (hi : i ≤ N) (hn : i ≠ N) (hk : ∀ k ∈ ks, 1 ≤ k ∧ k ≤ 6) :
    SafeRun (program N rules) (halt N rules) (p N + 10 + ks.length * p N)
      ⟨Stage1.marker N phase, state1prime N i flag ++ tapes N ks⟩
      ⟨Stage1.marker10 N phase, (if phase then state3 N i flag else state2 N i flag) ++
        testObjects N ks phase⟩ := by
  have hs := transport_state1prime N i rules flag phase (tapes N ks) ⟨hip, hi⟩ hn
  have ht := extended_test_many N rules ks phase
    (if phase then state3 N i flag else state2 N i flag) hk
  simpa [List.append_assoc] using safe_append _ _ hs ht

theorem extended_fixed_many (N : ℕ) (rules : Rules) (ks : List ℕ) (phase : Bool)
    (waiting : List Bool) (hk : ∀ k ∈ ks, 1 ≤ k ∧ k ≤ 6) :
    SafeRun (program N rules) (halt N rules) (ks.length * p N)
      ⟨Stage1.marker N phase, tapes N ks ++ waiting⟩
      ⟨Stage1.marker N phase, waiting ++ tapes N ks⟩ := by
  induction ks generalizing waiting with
  | nil => simpa [tapes] using
      (SafeRun.zero (⟨Stage1.marker N phase, waiting⟩ : CyclicConfig (program N rules)) : SafeRun (program N rules) (halt N rules) 0 _ _)
  | cons k ks ih =>
    have hk' := hk k (by simp)
    have hfirst := transport_fixed N k rules phase (tapes N ks ++ waiting) hk'
    have htail := ih (waiting ++ tape N k) (by
      intro x hx; exact hk x (by simp [hx]))
    have htail' : SafeRun (program N rules) (halt N rules) (ks.length * p N)
      ⟨Stage1.marker N phase, (tapes N ks ++ waiting) ++ tape N k⟩
      ⟨Stage1.marker N phase, (waiting ++ tape N k) ++ tapes N ks⟩ := by
      simpa [List.append_assoc] using htail
    have hall := safe_append _ _ hfirst htail'
    simpa [tapes, List.flatMap_cons, List.append_assoc, Nat.succ_mul, Nat.add_comm] using hall


theorem extended_objects (N : ℕ) (rules : Rules) (ks : List ℕ) (phase : Bool) (waiting : List Bool)
    (hk : ∀ k ∈ ks, 1 ≤ k ∧ k ≤ 6) :
    SafeRun (program N rules) (halt N rules) (totalSize N ks)
      ⟨marker20 N phase, inputs N ks ++ waiting⟩
      ⟨marker20 N (endPhase ks phase), waiting ++ outputs N ks phase⟩ := by
  induction ks generalizing phase waiting with
  | nil => simpa [inputs, outputs, totalSize, endPhase] using
      (SafeRun.zero (⟨marker20 N phase, waiting⟩ : CyclicConfig (program N rules)) : SafeRun (program N rules) (halt N rules) 0 _ _)
  | cons k ks ih =>
    have hfirst := transport_object N k rules phase (inputs N ks ++ waiting) (hk k (by simp))
    have htail := ih (next k phase) (waiting ++ objectOut N k phase) (by
      intro x hx; exact hk x (by simp [hx]))
    have htail' : SafeRun (program N rules) (halt N rules) (totalSize N ks)
        ⟨marker20 N (next k phase), (inputs N ks ++ waiting) ++ objectOut N k phase⟩
        ⟨marker20 N (endPhase ks (next k phase)),
          (waiting ++ objectOut N k phase) ++ outputs N ks (next k phase)⟩ := by
      simpa [List.append_assoc] using htail
    simpa [inputs, outputs, endPhase, totalSize, List.flatMap_cons, List.append_assoc] using
      safe_append _ _ hfirst htail'


theorem extended_return_zeros (N : ℕ) (rules : Rules) (phase : Bool) (waiting : List Bool) :
    SafeRun (program N rules) (halt N rules) (p N - 20)
      ⟨Stage2.marker20 N phase, List.replicate (p N - 20) false ++ waiting⟩
      ⟨Stage1.marker N phase, waiting⟩ := by
  apply safe_of_prefix
  · have he : shiftPC (program N rules) (Stage2.marker20 N phase) (p N - 20) =
        Stage1.marker N phase := by
      apply Fin.ext
      exact congrArg Fin.val (Stage2.return_marker N phase)
    simpa [he] using cyclic_consume_zeros (program N rules)
      (Stage2.marker20 N phase) (p N - 20) waiting
  · intro k hk c run
    apply no_firing_while_consuming (program N rules) (halt N rules) (Stage2.marker20 N phase)
      (List.replicate (p N - 20) false) waiting ?_ run (by simpa using hk)
    intro j hj t ht
    simp only [List.drop_replicate] at ht
    cases h : p N - 20 - j with
    | zero => simp [h] at ht
    | succ n => simp [h, List.replicate_succ] at ht

theorem extended_table21_sweep (N i : ℕ) (rules : Rules) (flag : Bool) (ks : List ℕ)
    (hi : 1 ≤ i ∧ i ≤ N) (hk : ∀ k ∈ ks, 1 ≤ k ∧ k ≤ 6) :
    SafeRun (program N rules) (halt N rules) (p N + 10 + totalSize N ks + (p N - 20))
      ⟨Stage1.marker10 N false, state2 N i flag ++ testObjects N ks false⟩
      ⟨Stage1.marker N (endPhase ks false), state1 N i flag ++ outputs N ks false⟩ := by
  have hs := transport_state2 N i rules flag (inputs N ks) hi
  have ho := extended_objects N rules ks false
    (List.replicate (p N - 20) false ++ state1 N i flag) hk
  have ho' : SafeRun (program N rules) (halt N rules) (totalSize N ks)
      ⟨marker20 N false, inputs N ks ++
        (List.replicate (p N - 20) false ++ state1 N i flag)⟩
      ⟨marker20 N (endPhase ks false), List.replicate (p N - 20) false ++
        (state1 N i flag ++ outputs N ks false)⟩ := by
    simpa [List.append_assoc] using ho
  have hz := extended_return_zeros N rules (endPhase ks false)
    (state1 N i flag ++ outputs N ks false)
  have hs' : SafeRun (program N rules) (halt N rules) (p N + 10)
      ⟨Stage1.marker10 N false, state2 N i flag ++ inputs N ks⟩
      ⟨marker20 N false, inputs N ks ++
        (List.replicate (p N - 20) false ++ state1 N i flag)⟩ := by
    simpa [List.append_assoc] using hs
  have h := safe_append _ _ (safe_append _ _ hs' ho') hz
  simpa [inputs_eq_testObjects, List.append_assoc] using h




theorem extended_mixed_traverse (N : ℕ) (rules : Rules) (cs : List Bool) (phase : Bool) (waiting : List Bool) :
    SafeRun (program N rules) (halt N rules) (mixedTime N cs)
      ⟨Stage1.marker N phase, mixedWords N cs ++ waiting⟩
      ⟨Stage1.marker N (mixedPhase cs phase), waiting ++ tapes N (mixedKeys cs phase)⟩ := by
  induction cs generalizing phase waiting with
  | nil => simpa [mixedTime, mixedWords, mixedPhase, mixedKeys, tapes] using
      (SafeRun.zero (⟨Stage1.marker N phase, waiting⟩ : CyclicConfig (program N rules)) : SafeRun (program N rules) (halt N rules) 0 _ _)
  | cons b cs ih =>
    cases b with
    | false =>
      have hf := transport_fixed N 5 rules phase (mixedWords N cs ++ waiting) (by omega)
      have ht := ih phase (waiting ++ tape N 5)
      have hall := safe_append _ _ hf (by simpa [List.append_assoc] using ht)
      simpa [mixedTime, mixedWords, mixedPhase, mixedKeys, tapes, List.flatMap_cons,
        List.append_assoc] using hall
    | true =>
      have hf := transport_mu N rules phase (mixedWords N cs ++ waiting)
      have ht := ih (!phase) (waiting ++ tape N (if phase then 6 else 5))
      have hall := safe_append _ _ hf (by simpa [List.append_assoc] using ht)
      simpa [mixedTime, mixedWords, mixedPhase, mixedKeys, tapes, List.flatMap_cons,
        List.append_assoc] using hall

/-- Safely consume the half-period prefix emitted by the upper state row. -/
theorem extended_consume_half_zeros (N : ℕ) (rules : Rules) (phase : Bool) (waiting : List Bool) :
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
theorem extended_mixed_table11 (N i : ℕ) (rules : Rules) (flag phase : Bool) (ks : List ℕ) (cs : List Bool)
    (hi : 1 ≤ i ∧ i ≤ N) (hn : i ≠ N)
    (hk : ∀ k ∈ ks, 1 ≤ k ∧ k ≤ 6) :
    SafeRun (program N rules) (halt N rules)
      (p N + ks.length * p N + mixedTime N cs + prefixTime N phase)
      ⟨Stage1.marker N phase, state1 N i flag ++ tapes N ks ++ mixedWords N cs⟩
      ⟨Stage1.marker N (testPhase cs phase), state1prime N i (reentryFlag flag phase) ++
        tapes N (ks ++ mixedKeys cs phase)⟩ := by
  let pref := if phase then List.replicate (z N) false else []
  let f := reentryFlag flag phase
  have hs := transport_state1 N i rules flag phase (tapes N ks ++ mixedWords N cs) hi hn
  have hs' : SafeRun (program N rules) (halt N rules) (p N)
      ⟨Stage1.marker N phase, state1 N i flag ++ (tapes N ks ++ mixedWords N cs)⟩
      ⟨Stage1.marker N phase, tapes N ks ++ mixedWords N cs ++ (pref ++ state1prime N i f)⟩ := by
    cases phase <;> simpa [pref, f, reentryFlag, List.append_assoc] using hs
  have ht := extended_fixed_many N rules ks phase (mixedWords N cs ++ (pref ++ state1prime N i f)) hk
  have hm := extended_mixed_traverse N rules cs phase (pref ++ state1prime N i f ++ tapes N ks)
  have hall := safe_append _ _ (safe_append _ _ hs' (by simpa [List.append_assoc] using ht))
    (by simpa [List.append_assoc] using hm)
  cases phase with
  | false =>
    simpa [pref, f, reentryFlag, testPhase, prefixTime, tapes, List.flatMap_append,
      List.append_assoc] using hall
  | true =>
    have hz := extended_consume_half_zeros N rules (mixedPhase cs true)
      (state1prime N i f ++ tapes N ks ++ tapes N (mixedKeys cs true))
    have all := safe_append _ _ hall (by simpa [pref, List.append_assoc] using hz)
    simpa [pref, f, reentryFlag, testPhase, prefixTime, tapes, List.flatMap_append,
      List.append_assoc] using all

/-- General Table 1.1–1.2 pass at either re-entry Stage1.marker. -/
theorem extended_mixed_table12 (N i : ℕ) (rules : Rules) (flag phase : Bool) (ks : List ℕ) (cs : List Bool)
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
  exact safe_append _ _ (extended_mixed_table11 N i rules flag phase ks cs hi hn hk)
    (extended_table12 N i rules (reentryFlag flag phase) (testPhase cs phase)
      (ks ++ mixedKeys cs phase) hi.1 hi.2 hn hv)

/-- Even live parity gives the exact re-entry queue and marker. -/
theorem extended_mixed_even_iteration (N i : ℕ) (rules : Rules) (flag phase : Bool) (ks : List ℕ) (cs : List Bool)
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
  have h1 := extended_mixed_table12 N i rules flag phase ks cs hi hn hk6
  simp only [testPhase_parity, he, ↓reduceIte] at h1
  have h2 := extended_table21_sweep N i rules (reentryFlag flag phase) (ks ++ mixedKeys cs phase) hi hv
  have hall := safe_append _ _ h1 h2
  simpa [iterationTime, passTime, outputs_append, endPhase_append,
    (restore_mixed N cs phase (endPhase ks false)).1,
    (restore_mixed N cs phase (endPhase ks false)).2,
    outputs_markedKeys N ks false hk, List.append_assoc] using hall

/-- Odd live parity is the exact Stage 3 entrance; no Stage 3 execution is assumed. -/
theorem extended_mixed_odd_stage3 (N i : ℕ) (rules : Rules) (flag phase : Bool) (ks : List ℕ) (cs : List Bool)
    (hi : 1 ≤ i ∧ i ≤ N) (hn : i ≠ N)
    (hk : ∀ k ∈ ks, 1 ≤ k ∧ k ≤ 6) (ho : liveCount cs % 2 ≠ 0) :
    SafeRun (program N rules) (halt N rules) (passTime N ks cs phase)
      ⟨Stage1.marker N phase, state1 N i flag ++ tapes N ks ++ mixedWords N cs⟩
      ⟨Stage1.marker10 N true, state3 N i (reentryFlag flag phase) ++
        testObjects N (ks ++ mixedKeys cs phase) true⟩ := by
  simpa [passTime, testPhase_parity, ho] using extended_mixed_table12 N i rules flag phase ks cs hi hn hk



#print axioms selected32
#print axioms extended_table21_sweep
#print axioms extended_mixed_table12
end Pcp5Lean.Simulation.Stage32
