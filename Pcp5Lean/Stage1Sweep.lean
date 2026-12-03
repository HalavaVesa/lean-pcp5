import Pcp5Lean.Stage1

/-! Exact composition of the Stage 1 counter test and its fixed-object sweep. -/

namespace Pcp5Lean.Simulation.Stage1

open Pcp5Lean.Simulation

def testObject (N k : ℕ) (phase : Bool) : List Bool :=
  if !phase && (k = 1 || k = 2) then tapePrime N k else tape N k

def testObjects (N : ℕ) (ks : List ℕ) (phase : Bool) : List Bool :=
  ks.flatMap (fun k => testObject N k phase)

/-- Every full-size object is processed in order, with outputs behind waiting material. -/
theorem traverse_test_many (N : ℕ) (ks : List ℕ) (phase : Bool)
    (waiting : List Bool) (hk : ∀ k ∈ ks, 1 ≤ k ∧ k ≤ 6) :
    CyclicRun (program N) (ks.length * p N)
      ⟨marker10 N phase, tapes N ks ++ waiting⟩
      ⟨marker10 N phase, waiting ++ testObjects N ks phase⟩ := by
  induction ks generalizing waiting with
  | nil => simpa [tapes, testObjects] using
      CyclicRun.zero (⟨marker10 N phase, waiting⟩ : CyclicConfig (program N))
  | cons k ks ih =>
    have hfirst := traverse_test_fixed N k phase (tapes N ks ++ waiting) (hk k (by simp))
    have htail := ih (waiting ++ testObject N k phase) (by
      intro x hx; exact hk x (by simp [hx]))
    have htail' : CyclicRun (program N) (ks.length * p N)
      ⟨marker10 N phase, (tapes N ks ++ waiting) ++ testObject N k phase⟩
      ⟨marker10 N phase, (waiting ++ testObject N k phase) ++ testObjects N ks phase⟩ := by
      simpa [List.append_assoc] using htail
    have hall := run_append (program N) hfirst htail'
    simpa [tapes, testObjects, testObject, List.flatMap_cons, List.append_assoc,
      Nat.succ_mul, Nat.add_comm] using hall

def counterKeys : ℕ → Bool → List ℕ
  | 0, _ => []
  | n + 1, phase => (if phase then 6 else 5) :: counterKeys n (!phase)

theorem counterOutput_eq_tapes (N n : ℕ) (phase : Bool) :
    counterOutput N n phase = tapes N (counterKeys n phase) := by
  induction n generalizing phase with
  | zero => rfl
  | succ n ih => simp [counterOutput, counterKeys, tapes, ih]

theorem counterKeys_valid (n : ℕ) (phase : Bool) :
    ∀ k ∈ counterKeys n phase, 1 ≤ k ∧ k ≤ 6 := by
  induction n generalizing phase with
  | zero => simp [counterKeys]
  | succ n ih =>
    intro k hk
    simp only [counterKeys, List.mem_cons] at hk
    rcases hk with rfl | hk
    · cases phase <;> simp
    · exact ih (!phase) k hk

/-- Complete Table 1.2 sweep from a tested state and full-sized objects. -/
theorem table12_sweep (N i : ℕ) (flag phase : Bool) (ks : List ℕ)
    (hi : i ≤ N) (hn : i ≠ N) (hk : ∀ k ∈ ks, 1 ≤ k ∧ k ≤ 6) :
    CyclicRun (program N) (p N + 10 + ks.length * p N)
      ⟨marker N phase, state1prime N i flag ++ tapes N ks⟩
      ⟨marker10 N phase, (if phase then state3 N i flag else state2 N i flag) ++
        testObjects N ks phase⟩ := by
  have hs := traverse_state1prime N i flag phase (tapes N ks) hi hn
  have ht := traverse_test_many N ks phase
    (if phase then state3 N i flag else state2 N i flag) hk
  have hall := run_append (program N) hs ht
  simpa [marker10, List.append_assoc] using hall

/-- One complete Table 1.1 pass and Table 1.2 test/sweep, with the exact
state, queue order, alternating counters and exit marker. -/
theorem table11_table12 (N i n : ℕ) (ks : List ℕ) (hi : i ≤ N) (hn : i ≠ N)
    (hk : ∀ k ∈ ks, 1 ≤ k ∧ k ≤ 6) :
    CyclicRun (program N)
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
  have hp := table11_pass N i n ks hi hn hk
  rw [counterOutput_eq_tapes] at hp
  have hp' : CyclicRun (program N) (p N + ks.length * p N + n * z N)
      ⟨marker N false, state1 N i false ++ tapes N ks ++
        (List.replicate n (mu N)).flatten⟩
      ⟨marker N phase, state1prime N i false ++ tapes N (ks ++ counterKeys n false)⟩ := by
    simpa [phase, tapes, List.flatMap_append, List.append_assoc] using hp
  have ht := table12_sweep N i false phase (ks ++ counterKeys n false) hi hn hv
  have hall := run_append (program N) hp' ht
  by_cases h : n % 2 = 0 <;> simpa [phase, h] using hall

/-- An actual run whose every pre-step configuration avoids the distinguished firing. -/
inductive SafeRun (P : CyclicProgram) (h : Fin P.period) :
    ℕ → CyclicConfig P → CyclicConfig P → Prop
  | zero (c) : SafeRun P h 0 c c
  | cons {n c d e} : ¬ Fires P h c → CyclicStep P c d →
      SafeRun P h n d e → SafeRun P h (n + 1) c e

theorem safe_of_prefix (P : CyclicProgram) (h : Fin P.period) {n : ℕ}
    {a b : CyclicConfig P} (run : CyclicRun P n a b)
    (safe : ∀ k < n, ∀ c, CyclicRun P k a c → ¬ Fires P h c) :
    SafeRun P h n a b := by
  induction run with
  | zero => exact SafeRun.zero _
  | @cons n a d b st run ih =>
    apply SafeRun.cons (safe 0 (by omega) a (CyclicRun.zero a)) st
    apply ih
    intro k hk c r
    exact safe (k + 1) (by omega) c (CyclicRun.cons st r)

theorem safe_append (P : CyclicProgram) (h : Fin P.period) {n m : ℕ}
    {a b c : CyclicConfig P} (r : SafeRun P h n a b) (s : SafeRun P h m b c) :
    SafeRun P h (n + m) a c := by
  induction r with
  | zero => simpa using s
  | cons hs st r ih =>
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using SafeRun.cons hs st (ih s)

theorem safe_to_run (P : CyclicProgram) (h : Fin P.period) {n : ℕ}
    {a b : CyclicConfig P} (r : SafeRun P h n a b) : CyclicRun P n a b := by
  induction r with
  | zero => exact CyclicRun.zero _
  | cons hs st r ih => exact CyclicRun.cons st ih

theorem cyclic_step_unique (P : CyclicProgram) {a b c : CyclicConfig P}
    (r : CyclicStep P a b) (s : CyclicStep P a c) : b = c := by
  cases r with
  | read i bit tail => cases s; rfl

theorem safe_prefix_no_firing (P : CyclicProgram) (h : Fin P.period) {n : ℕ}
    {a b : CyclicConfig P} (r : SafeRun P h n a b) :
    ∀ k < n, ∀ c, CyclicRun P k a c → ¬ Fires P h c := by
  induction r with
  | zero => simp
  | @cons n a d b hs st r ih =>
    intro k hk c run
    cases run with
    | zero => exact hs
    | @cons k a d' c st' tail =>
      have eq := cyclic_step_unique P st st'
      subst d'
      exact ih k (by omega) c tail

theorem safe_test_many (N : ℕ) (ks : List ℕ) (phase : Bool)
    (waiting : List Bool) (hk : ∀ k ∈ ks, 1 ≤ k ∧ k ≤ 6) :
    SafeRun (program N) (halt N) (ks.length * p N)
      ⟨marker10 N phase, tapes N ks ++ waiting⟩
      ⟨marker10 N phase, waiting ++ testObjects N ks phase⟩ := by
  induction ks generalizing waiting with
  | nil => simpa [tapes, testObjects] using
      (SafeRun.zero ⟨marker10 N phase, waiting⟩ : SafeRun (program N) (halt N) 0 _ _)
  | cons k ks ih =>
    have hfirst := safe_of_prefix _ _
      (traverse_test_fixed N k phase (tapes N ks ++ waiting) (hk k (by simp)))
      (test_fixed_no_halt N k phase (tapes N ks ++ waiting) (hk k (by simp)))
    have htail := ih (waiting ++ testObject N k phase) (by
      intro x hx; exact hk x (by simp [hx]))
    have htail' : SafeRun (program N) (halt N) (ks.length * p N)
      ⟨marker10 N phase, (tapes N ks ++ waiting) ++ testObject N k phase⟩
      ⟨marker10 N phase, (waiting ++ testObject N k phase) ++ testObjects N ks phase⟩ := by
      simpa [List.append_assoc] using htail
    have hall := safe_append _ _ hfirst htail'
    simpa [tapes, testObjects, testObject, List.flatMap_cons, List.append_assoc,
      Nat.succ_mul, Nat.add_comm] using hall

theorem safe_table12 (N i : ℕ) (flag phase : Bool) (ks : List ℕ)
    (hi : i ≤ N) (hn : i ≠ N) (hk : ∀ k ∈ ks, 1 ≤ k ∧ k ≤ 6) :
    SafeRun (program N) (halt N) (p N + 10 + ks.length * p N)
      ⟨marker N phase, state1prime N i flag ++ tapes N ks⟩
      ⟨marker10 N phase, (if phase then state3 N i flag else state2 N i flag) ++
        testObjects N ks phase⟩ := by
  have hs := safe_of_prefix _ _ (traverse_state1prime N i flag phase (tapes N ks) hi hn)
    (state1prime_no_halt N i flag phase (tapes N ks) hi)
  have ht := safe_test_many N ks phase
    (if phase then state3 N i flag else state2 N i flag) hk
  simpa [marker10, List.append_assoc] using safe_append _ _ hs ht

theorem safe_fixed_many (N : ℕ) (ks : List ℕ) (phase : Bool)
    (waiting : List Bool) (hk : ∀ k ∈ ks, 1 ≤ k ∧ k ≤ 6) :
    SafeRun (program N) (halt N) (ks.length * p N)
      ⟨marker N phase, tapes N ks ++ waiting⟩
      ⟨marker N phase, waiting ++ tapes N ks⟩ := by
  induction ks generalizing waiting with
  | nil => simpa [tapes] using
      (SafeRun.zero ⟨marker N phase, waiting⟩ : SafeRun (program N) (halt N) 0 _ _)
  | cons k ks ih =>
    have hk' := hk k (by simp)
    have hlen : k < p N := by dsimp [p, z, nwZ]; omega
    have hsafe : ∀ j < p N, ∀ c, CyclicRun (program N) j
        ⟨marker N phase, tape N k ++ (tapes N ks ++ waiting)⟩ c →
          ¬ Fires (program N) (halt N) c := by
      simpa [tape, word] using fixed_no_halt N k (p N) phase
        (tapes N ks ++ waiting) (by omega) hlen
    have hfirst := safe_of_prefix _ _
      (traverse_fixed_full N k phase (tapes N ks ++ waiting) hk') hsafe
    have htail := ih (waiting ++ tape N k) (by
      intro x hx; exact hk x (by simp [hx]))
    have htail' : SafeRun (program N) (halt N) (ks.length * p N)
      ⟨marker N phase, (tapes N ks ++ waiting) ++ tape N k⟩
      ⟨marker N phase, (waiting ++ tape N k) ++ tapes N ks⟩ := by
      simpa [List.append_assoc] using htail
    have hall := safe_append _ _ hfirst htail'
    simpa [tapes, List.flatMap_cons, List.append_assoc, Nat.succ_mul, Nat.add_comm] using hall

theorem safe_counters (N n : ℕ) (phase : Bool) (waiting : List Bool) :
    SafeRun (program N) (halt N) (n * z N)
      ⟨marker N phase, (List.replicate n (mu N)).flatten ++ waiting⟩
      ⟨marker N (if n % 2 = 0 then phase else !phase), waiting ++ counterOutput N n phase⟩ := by
  induction n generalizing phase waiting with
  | zero => simp [counterOutput, SafeRun.zero]
  | succ n ih =>
    have hz : 0 < z N := by simp [z, nwZ]
    have hsafe : ∀ j < z N, ∀ c, CyclicRun (program N) j
        ⟨marker N phase, mu N ++ ((List.replicate n (mu N)).flatten ++ waiting)⟩ c →
          ¬ Fires (program N) (halt N) c := by
      simpa [mu, word] using fixed_no_halt N 0 (z N) phase
        ((List.replicate n (mu N)).flatten ++ waiting) (by omega) hz
    have hfirst := safe_of_prefix _ _
      (traverse_mu N phase ((List.replicate n (mu N)).flatten ++ waiting)) hsafe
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

theorem safe_table11 (N i n : ℕ) (ks : List ℕ) (hi : i ≤ N) (hn : i ≠ N)
    (hk : ∀ k ∈ ks, 1 ≤ k ∧ k ≤ 6) :
    SafeRun (program N) (halt N) (p N + ks.length * p N + n * z N)
      ⟨marker N false, state1 N i false ++ tapes N ks ++
        (List.replicate n (mu N)).flatten⟩
      ⟨marker N (if n % 2 = 0 then false else true),
        state1prime N i false ++ tapes N ks ++ counterOutput N n false⟩ := by
  let counters := (List.replicate n (mu N)).flatten
  have hs := safe_of_prefix _ _ (traverse_state1 N i false false (tapes N ks ++ counters) hi hn)
    (state1_no_halt N i false false (tapes N ks ++ counters) hi hn)
  have hs' : SafeRun (program N) (halt N) (p N)
    ⟨marker N false, state1 N i false ++ (tapes N ks ++ counters)⟩
    ⟨marker N false, tapes N ks ++ (counters ++ state1prime N i false)⟩ := by
    simpa [List.append_assoc] using hs
  have ht := safe_fixed_many N ks false (counters ++ state1prime N i false) hk
  have ht' : SafeRun (program N) (halt N) (ks.length * p N)
    ⟨marker N false, tapes N ks ++ (counters ++ state1prime N i false)⟩
    ⟨marker N false, counters ++ (state1prime N i false ++ tapes N ks)⟩ := by
    simpa [List.append_assoc] using ht
  have hc := safe_counters N n false (state1prime N i false ++ tapes N ks)
  have hall := safe_append _ _ (safe_append _ _ hs' ht') hc
  simpa [counters, List.append_assoc] using hall

theorem safe_table11_table12 (N i n : ℕ) (ks : List ℕ) (hi : i ≤ N) (hn : i ≠ N)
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
  have hp := safe_table11 N i n ks hi hn hk
  rw [counterOutput_eq_tapes] at hp
  have hp' : SafeRun (program N) (halt N) (p N + ks.length * p N + n * z N)
      ⟨marker N false, state1 N i false ++ tapes N ks ++
        (List.replicate n (mu N)).flatten⟩
      ⟨marker N phase, state1prime N i false ++ tapes N (ks ++ counterKeys n false)⟩ := by
    simpa [phase, tapes, List.flatMap_append, List.append_assoc] using hp
  have ht := safe_table12 N i false phase (ks ++ counterKeys n false) hi hn hv
  have hall := safe_append _ _ hp' ht
  by_cases h : n % 2 = 0 <;> simpa [phase, h] using hall

theorem testObjects_append (N : ℕ) (xs ys : List ℕ) (phase : Bool) :
    testObjects N (xs ++ ys) phase = testObjects N xs phase ++ testObjects N ys phase := by
  simp [testObjects, List.flatMap_append]

theorem test_counterKeys (N n : ℕ) (sourcePhase testPhase : Bool) :
    testObjects N (counterKeys n sourcePhase) testPhase = counterOutput N n sourcePhase := by
  induction n generalizing sourcePhase with
  | zero => rfl
  | succ n ih =>
    change testObject N (if sourcePhase then 6 else 5) testPhase ++
      testObjects N (counterKeys n (!sourcePhase)) testPhase =
      tape N (if sourcePhase then 6 else 5) ++ counterOutput N n (!sourcePhase)
    rw [ih]
    cases sourcePhase <;> cases testPhase <;> simp [testObject]

/-- The complete exit exposes unchanged alternating counter codes after the
processed tape objects, for either parity. -/
theorem table11_table12_exit (N i n : ℕ) (ks : List ℕ)
    (hi : i ≤ N) (hn : i ≠ N) (hk : ∀ k ∈ ks, 1 ≤ k ∧ k ≤ 6) :
    SafeRun (program N) (halt N)
      (p N + ks.length * p N + n * z N +
        (p N + 10 + (ks.length + n) * p N))
      ⟨marker N false, state1 N i false ++ tapes N ks ++
        (List.replicate n (mu N)).flatten⟩
      ⟨marker10 N (if n % 2 = 0 then false else true),
        (if n % 2 = 0 then state2 N i false else state3 N i false) ++
        testObjects N ks (if n % 2 = 0 then false else true) ++ counterOutput N n false⟩ := by
  have hlen : ∀ n phase, (counterKeys n phase).length = n := by
    intro n
    induction n with
    | zero => intro phase; rfl
    | succ n ih => intro phase; simp [counterKeys, ih]
  have h := safe_table11_table12 N i n ks hi hn hk
  simpa [testObjects_append, test_counterKeys, hlen, List.append_assoc] using h

/-- Safety applies to every actual prefix, not only a chosen witness run. -/
theorem table11_table12_no_firing (N i n : ℕ) (ks : List ℕ)
    (hi : i ≤ N) (hn : i ≠ N) (hk : ∀ k ∈ ks, 1 ≤ k ∧ k ≤ 6) :
    ∀ j < p N + ks.length * p N + n * z N +
        (p N + 10 + (ks ++ counterKeys n false).length * p N),
      ∀ c, CyclicRun (program N) j
        ⟨marker N false, state1 N i false ++ tapes N ks ++
          (List.replicate n (mu N)).flatten⟩ c → ¬ Fires (program N) (halt N) c := by
  exact safe_prefix_no_firing _ _ (safe_table11_table12 N i n ks hi hn hk)

/-- In the reserved ordinary halt state the one at offset h really fires;
it is not covered by the nonhalting-state safety theorem. -/
theorem halt_state_fires (N : ℕ) (waiting : List Bool) :
    ∃ c, CyclicRun (program N) (nwH N)
        ⟨marker N false, state1 N N false ++ waiting⟩ c ∧
      Fires (program N) (halt N) c := by
  let rest := List.replicate (p N - nwH N - 1) false ++ waiting
  have hr := cyclic_consume_zeros (program N) (marker N false) (nwH N) (true :: rest)
  have hp : shiftPC (program N) (marker N false) (nwH N) = halt N := by
    apply Fin.ext
    rw [selected_pc N (nwH N) false (by dsimp [nwH, z, nwZ]; omega)]
    simp [halt]
  rw [hp] at hr
  refine ⟨⟨halt N, true :: rest⟩, ?_, ⟨rfl, rest, rfl⟩⟩
  simpa [state1, word, spike, nwH, rest, List.append_assoc, hp] using hr

/-- Table 1.2 shortens only unmarked tape symbols in the lower half;
marked tape and either counter code stay full-sized. -/
theorem testObject_rows (N : ℕ) :
    testObject N 1 false = tapePrime N 1 ∧ testObject N 2 false = tapePrime N 2 ∧
    (∀ k, 3 ≤ k → k ≤ 6 → testObject N k false = tape N k) ∧
    (∀ k, testObject N k true = tape N k) := by
  simp [testObject]
  intro k h₁ h₂
  have h1 : k ≠ 1 := by omega
  have h2 : k ≠ 2 := by omega
  simp [h1, h2]

#print axioms table11_table12_exit
#print axioms test_counterKeys
#print axioms halt_state_fires
#print axioms table11_table12_no_firing
#print axioms safe_table11_table12
#print axioms testObject_rows
#print axioms traverse_test_many
#print axioms counterOutput_eq_tapes
#print axioms counterKeys_valid
#print axioms table12_sweep
#print axioms table11_table12

end Pcp5Lean.Simulation.Stage1
