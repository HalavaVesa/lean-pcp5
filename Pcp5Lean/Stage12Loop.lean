import Pcp5Lean.Stage2

/-! Transport of checked Stage 1 traversals to the Table 2.1 extension. -/

namespace Pcp5Lean.Simulation.Stage2
open Pcp5Lean.Simulation Pcp5Lean.Simulation.Stage1

/-- Transport a safe one-hot traversal using agreement only at its unique
selected appendant. The halt-safety hypothesis is checked in the old run;
zero steps do not depend on the program's appendants. -/
theorem transport_safe_spike (N off len : ℕ) (pc : Fin (program N).period)
    (waiting : List Bool) (hoff : off < len)
    (agree : (program N).appendant (shiftPC (program N) pc off) =
      (Stage1.program N).appendant (shiftPC (Stage1.program N) pc off))
    (old : SafeRun (Stage1.program N) (Stage1.halt N) len
      ⟨pc, spike off len ++ waiting⟩
      ⟨shiftPC (Stage1.program N) pc len,
        waiting ++ (Stage1.program N).appendant (shiftPC (Stage1.program N) pc off)⟩) :
    SafeRun (program N) (halt N) len ⟨pc, spike off len ++ waiting⟩
      ⟨shiftPC (program N) pc len,
        waiting ++ (Stage1.program N).appendant (shiftPC (Stage1.program N) pc off)⟩ := by
  have hn : shiftPC (program N) pc off ≠ halt N := by
    intro he
    have hr := cyclic_consume_zeros (Stage1.program N) pc off
      (true :: (List.replicate (len - off - 1) false ++ waiting))
    have hr' : CyclicRun (Stage1.program N) off ⟨pc, spike off len ++ waiting⟩
        ⟨shiftPC (Stage1.program N) pc off,
          true :: (List.replicate (len - off - 1) false ++ waiting)⟩ := by
      simpa [spike, List.append_assoc] using hr
    have hs := safe_prefix_no_firing _ _ old off hoff _ hr'
    apply hs
    exact ⟨he, _, rfl⟩
  apply safe_of_prefix
  · simpa [agree] using traverse_spike (program N) pc off len hoff waiting
  · exact spike_no_halt (program N) pc (halt N) off len hoff waiting hn

theorem run_unique (P : CyclicProgram) {n : ℕ} {a b c : CyclicConfig P}
    (r : CyclicRun P n a b) (s : CyclicRun P n a c) : b = c := by
  induction r generalizing c with
  | zero => cases s; rfl
  | cons st r ih =>
    cases s with
    | cons st' s =>
      have he := cyclic_step_unique P st st'
      subst_vars
      exact ih s

theorem transport_safe_spike_run (N off len : ℕ) (pc : Fin (program N).period)
    (waiting : List Bool) (hoff : off < len)
    (agree : (program N).appendant (shiftPC (program N) pc off) =
      (Stage1.program N).appendant (shiftPC (Stage1.program N) pc off))
    (endpc : Fin (program N).period) (endqueue : List Bool)
    (old : SafeRun (Stage1.program N) (Stage1.halt N) len
      ⟨pc, spike off len ++ waiting⟩ ⟨endpc, endqueue⟩) :
    SafeRun (program N) (halt N) len ⟨pc, spike off len ++ waiting⟩
      ⟨endpc, endqueue⟩ := by
  have he := run_unique (Stage1.program N) (safe_to_run _ _ old)
    (traverse_spike (Stage1.program N) pc off len hoff waiting)
  cases he
  exact transport_safe_spike N off len pc waiting hoff agree old

/-- Each of the four kinds of Stage 1 one-hot traversal is transported,
using the original checked safe run and agreement at its actual firing row. -/
theorem transport_fixed (N k : ℕ) (phase : Bool) (waiting : List Bool)
    (hk : 1 ≤ k ∧ k ≤ 6) :
    SafeRun (program N) (halt N) (p N)
      ⟨marker N phase, tape N k ++ waiting⟩
      ⟨marker N phase, waiting ++ tape N k⟩ := by
  have hl : k < p N := by dsimp [p, z, nwZ]; omega
  have ha := stage1_selected_agreement N k phase (by dsimp [z, nwZ]; omega)
    (Or.inl (by omega))
  have old := safe_of_prefix _ _ (traverse_fixed_full N k phase waiting hk)
    (by simpa [tape, word] using fixed_no_halt N k (p N) phase waiting (by omega) hl)
  simpa [tape, word, marker] using
    transport_safe_spike_run N k (p N) (marker N phase) waiting hl ha
      (marker N phase) (waiting ++ tape N k) (by simpa [tape, word, marker] using old)

theorem transport_mu (N : ℕ) (phase : Bool) (waiting : List Bool) :
    SafeRun (program N) (halt N) (z N)
      ⟨marker N phase, mu N ++ waiting⟩
      ⟨marker N (!phase), waiting ++ tape N (if phase then 6 else 5)⟩ := by
  have hl : 0 < z N := by simp [z, nwZ]
  have ha := stage1_selected_agreement N 0 phase hl (Or.inl (by omega))
  have old := safe_of_prefix _ _ (traverse_mu N phase waiting)
    (by simpa [mu, word] using fixed_no_halt N 0 (z N) phase waiting (by omega) hl)
  simpa [mu, word, marker] using
    transport_safe_spike_run N 0 (z N) (marker N phase) waiting hl ha
      (marker N (!phase)) (waiting ++ tape N (if phase then 6 else 5))
      (by simpa [mu, word, marker] using old)

theorem transport_state1 (N i : ℕ) (flag phase : Bool) (waiting : List Bool)
    (hi : 1 ≤ i ∧ i ≤ N) (hn : i ≠ N) :
    SafeRun (program N) (halt N) (p N)
      ⟨marker N phase, state1 N i flag ++ waiting⟩
      ⟨marker N phase, waiting ++
        (if phase then List.replicate (z N) false ++ state1prime N i true
         else state1prime N i flag)⟩ := by
  let off := 30 * i + if flag then 25 else 20
  have ho : off < z N := by dsimp [off, z, nwZ]; split <;> omega
  have hl : off < p N := by dsimp [p]; omega
  have ha := stage1_selected_agreement N off phase ho (Or.inr ⟨i, hi.1, hi.2, by
    cases flag <;> simp [off]⟩)
  have old := safe_of_prefix _ _ (traverse_state1 N i flag phase waiting hi.2 hn)
    (state1_no_halt N i flag phase waiting hi.2 hn)
  simpa [state1, word, off, marker] using
    transport_safe_spike_run N off (p N) (marker N phase) waiting hl ha
      (marker N phase) (waiting ++
        (if phase then List.replicate (z N) false ++ state1prime N i true
         else state1prime N i flag)) (by simpa [state1, word, off, marker] using old)

theorem transport_state1prime (N i : ℕ) (flag phase : Bool) (waiting : List Bool)
    (hi : 1 ≤ i ∧ i ≤ N) (hn : i ≠ N) :
    SafeRun (program N) (halt N) (p N + 10)
      ⟨marker N phase, state1prime N i flag ++ waiting⟩
      ⟨marker10 N phase, waiting ++ (if phase then state3 N i flag else state2 N i flag)⟩ := by
  let off := 30 * i + if flag then 26 else 21
  have ho : off < z N := by dsimp [off, z, nwZ]; split <;> omega
  have hl : off < p N + 10 := by dsimp [p]; omega
  have ha := stage1_selected_agreement N off phase ho (Or.inr ⟨i, hi.1, hi.2, by
    cases flag <;> simp [off]⟩)
  have old := safe_of_prefix _ _ (traverse_state1prime N i flag phase waiting hi.2 hn)
    (state1prime_no_halt N i flag phase waiting hi.2)
  simpa [state1prime, word, off, marker, marker10, Stage1.marker10] using
    transport_safe_spike_run N off (p N + 10) (marker N phase) waiting hl ha
      (marker10 N phase) (waiting ++ (if phase then state3 N i flag else state2 N i flag))
      (by simpa [state1prime, word, off, marker, marker10, Stage1.marker10] using old)

theorem transport_test_fixed (N k : ℕ) (phase : Bool) (waiting : List Bool)
    (hk : 1 ≤ k ∧ k ≤ 6) :
    SafeRun (program N) (halt N) (p N)
      ⟨marker10 N phase, tape N k ++ waiting⟩
      ⟨marker10 N phase, waiting ++ testObject N k phase⟩ := by
  have hl : k < p N := by dsimp [p, z, nwZ]; omega
  have ha := stage1_selected_agreement N (10 + k) phase
    (by dsimp [z, nwZ]; omega) (Or.inl (by omega))
  have ha' : (program N).appendant (shiftPC (program N) (marker10 N phase) k) =
      (Stage1.program N).appendant (shiftPC (Stage1.program N) (marker10 N phase) k) := by
    change (program N).appendant (shiftPC (program N)
      (shiftPC (program N) (marker N phase) 10) k) = _
    rw [shift_add]
    simpa [marker10, Stage1.marker10, shift_add] using ha
  have old := safe_of_prefix _ _ (traverse_test_fixed N k phase waiting hk)
    (test_fixed_no_halt N k phase waiting hk)
  simpa [tape, word, marker10] using
    transport_safe_spike_run N k (p N) (marker10 N phase) waiting hl ha'
      (marker10 N phase) (waiting ++ testObject N k phase)
      (by simpa [tape, word, marker10, testObject] using old)

theorem extended_test_many (N : ℕ) (ks : List ℕ) (phase : Bool)
    (waiting : List Bool) (hk : ∀ k ∈ ks, 1 ≤ k ∧ k ≤ 6) :
    SafeRun (program N) (halt N) (ks.length * p N)
      ⟨marker10 N phase, tapes N ks ++ waiting⟩
      ⟨marker10 N phase, waiting ++ testObjects N ks phase⟩ := by
  induction ks generalizing waiting with
  | nil => simpa [tapes, testObjects] using
      (SafeRun.zero ⟨marker10 N phase, waiting⟩ : SafeRun (program N) (halt N) 0 _ _)
  | cons k ks ih =>
    have hfirst := transport_test_fixed N k phase (tapes N ks ++ waiting) (hk k (by simp))
    have htail := ih (waiting ++ testObject N k phase) (by
      intro x hx; exact hk x (by simp [hx]))
    have htail' : SafeRun (program N) (halt N) (ks.length * p N)
      ⟨marker10 N phase, (tapes N ks ++ waiting) ++ testObject N k phase⟩
      ⟨marker10 N phase, (waiting ++ testObject N k phase) ++ testObjects N ks phase⟩ := by
      simpa [List.append_assoc] using htail
    have hall := safe_append _ _ hfirst htail'
    simpa [tapes, testObjects, testObject, List.flatMap_cons, List.append_assoc,
      Nat.succ_mul, Nat.add_comm] using hall

theorem extended_table12 (N i : ℕ) (flag phase : Bool) (ks : List ℕ)
    (hip : 1 ≤ i) (hi : i ≤ N) (hn : i ≠ N) (hk : ∀ k ∈ ks, 1 ≤ k ∧ k ≤ 6) :
    SafeRun (program N) (halt N) (p N + 10 + ks.length * p N)
      ⟨marker N phase, state1prime N i flag ++ tapes N ks⟩
      ⟨marker10 N phase, (if phase then state3 N i flag else state2 N i flag) ++
        testObjects N ks phase⟩ := by
  have hs := transport_state1prime N i flag phase (tapes N ks) ⟨hip, hi⟩ hn
  have ht := extended_test_many N ks phase
    (if phase then state3 N i flag else state2 N i flag) hk
  simpa [marker10, List.append_assoc] using safe_append _ _ hs ht

theorem extended_fixed_many (N : ℕ) (ks : List ℕ) (phase : Bool)
    (waiting : List Bool) (hk : ∀ k ∈ ks, 1 ≤ k ∧ k ≤ 6) :
    SafeRun (program N) (halt N) (ks.length * p N)
      ⟨marker N phase, tapes N ks ++ waiting⟩
      ⟨marker N phase, waiting ++ tapes N ks⟩ := by
  induction ks generalizing waiting with
  | nil => simpa [tapes] using
      (SafeRun.zero ⟨marker N phase, waiting⟩ : SafeRun (program N) (halt N) 0 _ _)
  | cons k ks ih =>
    have hk' := hk k (by simp)
    have hfirst := transport_fixed N k phase (tapes N ks ++ waiting) hk'
    have htail := ih (waiting ++ tape N k) (by
      intro x hx; exact hk x (by simp [hx]))
    have htail' : SafeRun (program N) (halt N) (ks.length * p N)
      ⟨marker N phase, (tapes N ks ++ waiting) ++ tape N k⟩
      ⟨marker N phase, (waiting ++ tape N k) ++ tapes N ks⟩ := by
      simpa [List.append_assoc] using htail
    have hall := safe_append _ _ hfirst htail'
    simpa [tapes, List.flatMap_cons, List.append_assoc, Nat.succ_mul, Nat.add_comm] using hall

theorem extended_counters (N n : ℕ) (phase : Bool) (waiting : List Bool) :
    SafeRun (program N) (halt N) (n * z N)
      ⟨marker N phase, (List.replicate n (mu N)).flatten ++ waiting⟩
      ⟨marker N (if n % 2 = 0 then phase else !phase), waiting ++ counterOutput N n phase⟩ := by
  induction n generalizing phase waiting with
  | zero => simp [counterOutput, SafeRun.zero]
  | succ n ih =>
    have hfirst := transport_mu N phase ((List.replicate n (mu N)).flatten ++ waiting)
    have htail := ih (!phase) (waiting ++ tape N (if phase then 6 else 5))
    have htail' : SafeRun (program N) (halt N) (n * z N)
      ⟨marker N (!phase), ((List.replicate n (mu N)).flatten ++ waiting) ++
        tape N (if phase then 6 else 5)⟩
      ⟨marker N (if n % 2 = 0 then !phase else !!phase),
        (waiting ++ tape N (if phase then 6 else 5)) ++ counterOutput N n (!phase)⟩ := by
      simpa [List.append_assoc] using htail
    have hall := safe_append _ _ hfirst htail'
    have hp : (if n % 2 = 0 then !phase else !!phase) =
        (if (n + 1) % 2 = 0 then phase else !phase) := by
      have h2 : ((n + 1) % 2 = 0) ↔ ¬ n % 2 = 0 := by omega
      by_cases h : n % 2 = 0 <;> cases phase <;> simp [h, h2]
    rw [hp] at hall
    simpa [List.replicate_succ, counterOutput, Nat.succ_mul, List.append_assoc,
      Nat.add_comm] using hall

theorem extended_table11 (N i n : ℕ) (ks : List ℕ) (hip : 1 ≤ i) (hi : i ≤ N) (hn : i ≠ N)
    (hk : ∀ k ∈ ks, 1 ≤ k ∧ k ≤ 6) :
    SafeRun (program N) (halt N) (p N + ks.length * p N + n * z N)
      ⟨marker N false, state1 N i false ++ tapes N ks ++
        (List.replicate n (mu N)).flatten⟩
      ⟨marker N (if n % 2 = 0 then false else true),
        state1prime N i false ++ tapes N ks ++ counterOutput N n false⟩ := by
  let counters := (List.replicate n (mu N)).flatten
  have hs := transport_state1 N i false false (tapes N ks ++ counters) ⟨hip, hi⟩ hn
  have hs' : SafeRun (program N) (halt N) (p N)
    ⟨marker N false, state1 N i false ++ (tapes N ks ++ counters)⟩
    ⟨marker N false, tapes N ks ++ (counters ++ state1prime N i false)⟩ := by
    simpa [List.append_assoc] using hs
  have ht := extended_fixed_many N ks false (counters ++ state1prime N i false) hk
  have ht' : SafeRun (program N) (halt N) (ks.length * p N)
    ⟨marker N false, tapes N ks ++ (counters ++ state1prime N i false)⟩
    ⟨marker N false, counters ++ (state1prime N i false ++ tapes N ks)⟩ := by
    simpa [List.append_assoc] using ht
  have hc := extended_counters N n false (state1prime N i false ++ tapes N ks)
  have hall := safe_append _ _ (safe_append _ _ hs' ht') hc
  simpa [counters, List.append_assoc] using hall

theorem extended_table11_table12 (N i n : ℕ) (ks : List ℕ) (hip : 1 ≤ i) (hi : i ≤ N) (hn : i ≠ N)
    (hk : ∀ k ∈ ks, 1 ≤ k ∧ k ≤ 6) :
    SafeRun (program N) (halt N)
      (p N + ks.length * p N + n * z N +
        (p N + 10 + (ks ++ counterKeys n false).length * p N))
      ⟨marker N false, state1 N i false ++ tapes N ks ++
        (List.replicate n (mu N)).flatten⟩
      ⟨marker10 N (if n % 2 = 0 then false else true),
        (if n % 2 = 0 then state2 N i false else state3 N i false) ++
        testObjects N (ks ++ counterKeys n false) (if n % 2 = 0 then false else true)⟩ := by
  let phase := if n % 2 = 0 then false else true
  have hv : ∀ k ∈ ks ++ counterKeys n false, 1 ≤ k ∧ k ≤ 6 := by
    intro k h; rcases List.mem_append.mp h with h | h
    · exact hk k h
    · exact counterKeys_valid n false k h
  have hp := extended_table11 N i n ks hip hi hn hk
  rw [counterOutput_eq_tapes] at hp
  have hp' : SafeRun (program N) (halt N) (p N + ks.length * p N + n * z N)
      ⟨marker N false, state1 N i false ++ tapes N ks ++
        (List.replicate n (mu N)).flatten⟩
      ⟨marker N phase, state1prime N i false ++ tapes N (ks ++ counterKeys n false)⟩ := by
    simpa [phase, tapes, List.flatMap_append, List.append_assoc] using hp
  have ht := extended_table12 N i false phase (ks ++ counterKeys n false) hip hi hn hv
  have hall := safe_append _ _ hp' ht
  by_cases h : n % 2 = 0 <;> simpa [phase, h] using hall


/-- The even counter branch is an actual safe run of the extended program,
including the entire Stage 2 sweep and its exact phase and queue. -/
theorem even_iteration (N i n : ℕ) (ks : List ℕ)
    (hi : 1 ≤ i ∧ i ≤ N) (hn : i ≠ N)
    (hk : ∀ k ∈ ks, 1 ≤ k ∧ k ≤ 6) (he : n % 2 = 0) :
    SafeRun (program N) (halt N)
      (p N + ks.length * p N + n * z N +
        (p N + 10 + (ks ++ counterKeys n false).length * p N) +
        (p N + 10 + totalSize N (ks ++ counterKeys n false) + (p N - 20)))
      ⟨marker N false, state1 N i false ++ tapes N ks ++
        (List.replicate n (mu N)).flatten⟩
      ⟨marker N (endPhase ks false), state1 N i false ++ outputs N ks false ++
        restoredCounters N n false⟩ := by
  have h1 := extended_table11_table12 N i n ks hi.1 hi.2 hn hk
  have h1' : SafeRun (program N) (halt N)
      (p N + ks.length * p N + n * z N +
        (p N + 10 + (ks ++ counterKeys n false).length * p N))
      ⟨marker N false, state1 N i false ++ tapes N ks ++
        (List.replicate n (mu N)).flatten⟩
      ⟨marker10 N false, state2 N i false ++ testObjects N ks false ++
        counterOutput N n false⟩ := by
    simpa [he, testObjects_append, test_counterKeys, List.append_assoc] using h1
  exact safe_append _ _ h1' (table21_from_stage1_exit N i n ks hi hk)

/-- Odd-counter Stage 3 entry, transported into the same extended program. -/
theorem odd_stage3_entry (N i n : ℕ) (ks : List ℕ)
    (hi : 1 ≤ i ∧ i ≤ N) (hn : i ≠ N)
    (hk : ∀ k ∈ ks, 1 ≤ k ∧ k ≤ 6) (ho : n % 2 ≠ 0) :
    SafeRun (program N) (halt N)
      (p N + ks.length * p N + n * z N +
        (p N + 10 + (ks ++ counterKeys n false).length * p N))
      ⟨marker N false, state1 N i false ++ tapes N ks ++
        (List.replicate n (mu N)).flatten⟩
      ⟨marker10 N true, state3 N i false ++ testObjects N ks true ++
        counterOutput N n false⟩ := by
  simpa [ho, testObjects_append, test_counterKeys, List.append_assoc] using
    extended_table11_table12 N i n ks hi.1 hi.2 hn hk

/-- Tape-key form of the Table 2.1 marking operation. -/
def markedKeys : List ℕ → Bool → List ℕ
  | [], _ => []
  | k :: ks, phase =>
      (if k = 1 then (if phase then 3 else 1) else
       if k = 2 then (if phase then 4 else 2) else k) :: markedKeys ks (next k phase)

theorem outputs_markedKeys (N : ℕ) (ks : List ℕ) (phase : Bool)
    (hk : ∀ k ∈ ks, 1 ≤ k ∧ k ≤ 4) :
    outputs N ks phase = tapes N (markedKeys ks phase) := by
  induction ks generalizing phase with
  | nil => rfl
  | cons k ks ih =>
    have hb := hk k (by simp)
    have ht : ∀ x ∈ ks, 1 ≤ x ∧ x ≤ 4 := by
      intro x hx; exact hk x (by simp [hx])
    rcases hb with ⟨h1, h2⟩
    interval_cases k <;> cases phase <;>
      simp [outputs, markedKeys, objectOut, next, tapes, ih _ ht]

theorem markedKeys_valid (ks : List ℕ) (phase : Bool)
    (hk : ∀ k ∈ ks, 1 ≤ k ∧ k ≤ 4) :
    ∀ k ∈ markedKeys ks phase, 1 ≤ k ∧ k ≤ 4 := by
  induction ks generalizing phase with
  | nil => simp [markedKeys]
  | cons k ks ih =>
    have hb := hk k (by simp)
    have ht : ∀ x ∈ ks, 1 ≤ x ∧ x ≤ 4 := by
      intro x hx; exact hk x (by simp [hx])
    rcases hb with ⟨h1, h2⟩
    interval_cases k <;> cases phase <;> simp [markedKeys, next] <;> exact ih _ ht

/-- Every even-length counter block contains exactly half as many live mu
words; the other half are the inert full-length counter code 5, interleaved
in the queue (not silently rearranged). -/
theorem restored_even (N m : ℕ) :
    restoredCounters N (2 * m) false =
      (List.replicate m (tape N 5 ++ mu N)).flatten := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have he : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [he]
    simp [restoredCounters, List.replicate_succ, ih, List.append_assoc]

/-- Queue and marker after one composed iteration, with the exact interleaved
half-size live-counter block. -/
theorem even_iteration_exact (N i m : ℕ) (ks : List ℕ)
    (hi : 1 ≤ i ∧ i ≤ N) (hn : i ≠ N)
    (hk : ∀ k ∈ ks, 1 ≤ k ∧ k ≤ 4) :
    SafeRun (program N) (halt N)
      (p N + ks.length * p N + (2 * m) * z N +
        (p N + 10 + (ks ++ counterKeys (2 * m) false).length * p N) +
        (p N + 10 + totalSize N (ks ++ counterKeys (2 * m) false) + (p N - 20)))
      ⟨marker N false, state1 N i false ++ tapes N ks ++
        (List.replicate (2 * m) (mu N)).flatten⟩
      ⟨marker N (if unmarkedCount ks % 2 = 0 then false else true),
        state1 N i false ++ tapes N (markedKeys ks false) ++
          (List.replicate m (tape N 5 ++ mu N)).flatten⟩ := by
  have hk' : ∀ k ∈ ks, 1 ≤ k ∧ k ≤ 6 := by
    intro k h; have := hk k h; omega
  have h := even_iteration N i (2 * m) ks hi hn hk' (by omega)
  simpa [outputs_markedKeys N ks false hk, restored_even,
    endPhase_parity] using h

theorem live_counter_decreases (m : ℕ) (hm : 0 < m) : m < 2 * m := by omega

/-- For even tape parity the composed run really returns to instruction zero. -/
theorem even_iteration_return_zero (N i m : ℕ) (ks : List ℕ)
    (hi : 1 ≤ i ∧ i ≤ N) (hn : i ≠ N)
    (hk : ∀ k ∈ ks, 1 ≤ k ∧ k ≤ 4)
    (ht : unmarkedCount ks % 2 = 0) :
    SafeRun (program N) (halt N)
      (p N + ks.length * p N + (2 * m) * z N +
        (p N + 10 + (ks ++ counterKeys (2 * m) false).length * p N) +
        (p N + 10 + totalSize N (ks ++ counterKeys (2 * m) false) + (p N - 20)))
      ⟨marker N false, state1 N i false ++ tapes N ks ++
        (List.replicate (2 * m) (mu N)).flatten⟩
      ⟨marker N false, state1 N i false ++ tapes N (markedKeys ks false) ++
        (List.replicate m (tape N 5 ++ mu N)).flatten⟩ := by
  simpa [ht] using even_iteration_exact N i m ks hi hn hk

/-- By determinism, every actual prefix of the composed iteration is safe. -/
theorem even_iteration_no_firing (N i m : ℕ) (ks : List ℕ)
    (hi : 1 ≤ i ∧ i ≤ N) (hn : i ≠ N)
    (hk : ∀ k ∈ ks, 1 ≤ k ∧ k ≤ 4) :
    ∀ j < p N + ks.length * p N + (2 * m) * z N +
        (p N + 10 + (ks ++ counterKeys (2 * m) false).length * p N) +
        (p N + 10 + totalSize N (ks ++ counterKeys (2 * m) false) + (p N - 20)),
      ∀ c, CyclicRun (program N) j
        ⟨marker N false, state1 N i false ++ tapes N ks ++
          (List.replicate (2 * m) (mu N)).flatten⟩ c → ¬ Fires (program N) (halt N) c :=
  safe_prefix_no_firing _ _ (even_iteration_exact N i m ks hi hn hk)

#print axioms transport_safe_spike
#print axioms extended_table11_table12
#print axioms even_iteration
#print axioms odd_stage3_entry
#print axioms even_iteration_exact
#print axioms even_iteration_return_zero
#print axioms even_iteration_no_firing
#print axioms live_counter_decreases

end Pcp5Lean.Simulation.Stage2
