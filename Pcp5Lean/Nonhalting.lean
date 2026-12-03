import Pcp5Lean.Halting

/-! Infinite cyclic progress induces infinite legal progress of the actual
compiled binary tag system. -/

namespace Pcp5Lean.Simulation

/-- Two legal steps from the same word have the same target. -/
theorem basic_step_deterministic {β : ℕ} {U x y z : List Pcp5Lean.Letter}
    (hy : Pcp5Lean.Step β U x y) (hz : Pcp5Lean.Step β U x z) : y = z := by
  obtain ⟨a, as, ha, _, rfl⟩ := hy
  obtain ⟨a₂, bs, hb, _, rfl⟩ := hz
  rw [ha] at hb
  cases hb
  rfl

/-- An exact-length run has a unique endpoint. -/
theorem basicRun_deterministic {β : ℕ} {U : List Pcp5Lean.Letter} {n : ℕ}
    {x y z : List Pcp5Lean.Letter} (r : BasicRun β U n x y)
    (t : BasicRun β U n x z) : y = z := by
  induction r generalizing z with
  | zero => cases t; rfl
  | cons st r ih =>
    cases t with
    | cons st' t =>
      have he := basic_step_deterministic st st'
      subst_vars
      exact ih t

/-- Every positive-length run splits just before its final step. -/
theorem basicRun_split_last {β : ℕ} {U : List Pcp5Lean.Letter} {n : ℕ}
    {x z : List Pcp5Lean.Letter} (r : BasicRun β U (n + 1) x z) :
    ∃ y, BasicRun β U n x y ∧ Pcp5Lean.Step β U y z := by
  induction n generalizing x with
  | zero =>
    cases r with
    | cons st rest => cases rest; exact ⟨_, BasicRun.zero _, st⟩
  | succ n ih =>
    cases r with
    | cons st rest =>
      obtain ⟨y, run, last⟩ := ih rest
      exact ⟨y, BasicRun.cons st run, last⟩

/-- A run can be truncated to any smaller number of legal transitions. -/
theorem basicRun_prefix {β : ℕ} {U : List Pcp5Lean.Letter} {n : ℕ}
    {x z : List Pcp5Lean.Letter} (r : BasicRun β U n x z) :
    ∀ k ≤ n, ∃ y, BasicRun β U k x y := by
  induction r with
  | zero =>
    intro k hk
    have : k = 0 := by omega
    subst k
    exact ⟨_, BasicRun.zero _⟩
  | @cons n x y z st r ih =>
    intro k hk
    cases k with
    | zero => exact ⟨x, BasicRun.zero x⟩
    | succ k =>
      obtain ⟨w, hr⟩ := ih k (by omega)
      exact ⟨w, BasicRun.cons st hr⟩

/-- Arbitrarily long legal prefixes of a deterministic tag system determine
one infinite legal run, and no legal run from the initial word can terminate. -/
theorem basic_infinite_of_unbounded_prefixes (β : ℕ) (U start : List Pcp5Lean.Letter)
    (hpref : ∀ n, ∃ last, BasicRun β U n start last) :
    ∃ words : ℕ → List Pcp5Lean.Letter,
      words 0 = start ∧ (∀ n, Pcp5Lean.Step β U (words n) (words (n + 1))) ∧
      (∀ n last, BasicRun β U n start last → β ≤ last.length) := by
  classical
  let words : ℕ → List Pcp5Lean.Letter := fun n => Classical.choose (hpref n)
  have hr (n : ℕ) : BasicRun β U n start (words n) := Classical.choose_spec (hpref n)
  have hzero : words 0 = start := basicRun_deterministic (hr 0) (BasicRun.zero start)
  have hstep (n : ℕ) : Pcp5Lean.Step β U (words n) (words (n + 1)) := by
    obtain ⟨mid, hmid, hlast⟩ := basicRun_split_last (hr (n + 1))
    have he : mid = words n := basicRun_deterministic hmid (hr n)
    simpa [he] using hlast
  refine ⟨words, hzero, hstep, ?_⟩
  intro n last run
  have he : last = words n := basicRun_deterministic run (hr n)
  rw [he]
  obtain ⟨_, _, _, hlen, _⟩ := hstep n
  exact hlen

/-- One nonfiring cyclic step advances through all intervening padding and
one bit, without skipping a phase, in a positive number of binary steps. -/
theorem ordinary_step_represents_positive_basic (P : CyclicProgram) (h : Fin P.period)
    (app : ℕ → List Bool) (input : List Bool) (s : ℕ)
    (hpad : paddingBound P.period app input ≤ s)
    (happ : ∀ pc : Fin P.period, app pc.val = P.appendant pc)
    {c d : CyclicConfig P} (st : CyclicStep P c d) (hn : ¬ Fires P h c)
    (word : List Letter)
    (rep : Represents P (compiledProduction P.period s h.val app input) c word) :
    ∃ k final, 0 < k ∧
      BasicRun (10 * P.period) (compiledU P s h app input) k
        (word.map toBasicLetter) (final.map toBasicLetter) ∧
      Represents P (compiledProduction P.period s h.val app input) d final := by
  have hW : (compiledProduction P.period s h.val app input).map toBasicLetter =
      compiledU P s h app input ++ [Pcp5Lean.Letter.b] := by
    obtain ⟨U, final, he, _, _, _, _⟩ := initialization_represents_basic P s h.val app input hpad
    simp only [compiledU, he, List.dropLast_append_cons, List.dropLast_singleton,
      List.append_nil]
  cases st with
  | read pc bit tail =>
    have hord : bit = true → pc.val ≠ h.val := by
      intro hb hp
      apply hn
      refine ⟨Fin.ext hp, tail, ?_⟩
      simp [hb]
    obtain ⟨U, k, final, he, hk, _, hr, hfinal⟩ :=
      represents_ordinary_successor_basic P s h.val app input pc bit tail word
        hpad (happ pc) hord rep
    have hU : U = compiledU P s h app input :=
      List.append_cancel_right (he.symm.trans hW)
    subst U
    exact ⟨k, final, hk, hr, hfinal⟩

/-- Every finite cyclic prefix is reached at a represented boundary by a
legal binary run. Each simulated cyclic step costs at least one binary step;
the successor theorem traverses the entire finite padding prefix first. -/
theorem cyclic_prefixes_represented_basic (P : CyclicProgram) (h : Fin P.period)
    (app : ℕ → List Bool) (input : List Bool)
    (happ : ∀ pc : Fin P.period, app pc.val = P.appendant pc)
    (cfg : ℕ → CyclicConfig P)
    (hstart : cfg 0 = ⟨⟨0, P.positive⟩, input⟩)
    (hstep : ∀ n, CyclicStep P (cfg n) (cfg (n + 1)))
    (hnever : ∀ n, ¬ Fires P h (cfg n))
    (s : ℕ) (hpad : paddingBound P.period app input ≤ s) :
    ∀ n, ∃ steps word,
      n ≤ steps ∧
      BasicRun (10 * P.period) (compiledU P s h app input) steps
        (Pcp5Lean.initial (10 * P.period) (compiledU P s h app input))
        (word.map toBasicLetter) ∧
      Represents P (compiledProduction P.period s h.val app input) (cfg n) word := by
  obtain ⟨U, word, hW, hinit, _, _, hrep⟩ :=
    initialization_represents_basic P s h.val app input hpad
  have hU : U = compiledU P s h app input := by simp [compiledU, hW]
  subst U
  intro n
  induction n with
  | zero =>
    refine ⟨s, word, by omega, ?_, ?_⟩
    · simpa [Pcp5Lean.initial] using hinit
    · simpa [hstart] using hrep
  | succ n ih =>
    obtain ⟨steps, word, hbound, run, rep⟩ := ih
    obtain ⟨k, final, hk, hr, hfinal⟩ :=
      ordinary_step_represents_positive_basic P h app input s hpad happ
        (hstep n) (hnever n) word rep
    exact ⟨steps + k, final, by omega, basicRun_append run hr, hfinal⟩

/-- The indexed path really has every finite cyclic prefix, in order. -/
theorem cyclic_path_run (P : CyclicProgram) (cfg : ℕ → CyclicConfig P)
    (hstep : ∀ n, CyclicStep P (cfg n) (cfg (n + 1))) :
    ∀ n i, CyclicRun P n (cfg i) (cfg (i + n)) := by
  intro n
  induction n with
  | zero => intro i; simpa using CyclicRun.zero (cfg i)
  | succ n ih =>
    intro i
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      (CyclicRun.cons (hstep i) (ih (i + 1)))

/-- Every boundary of the indexed path has exactly the expected marker,
including every wrap of the cyclic period. -/
theorem cyclic_path_phase (P : CyclicProgram) (input : List Bool)
    (cfg : ℕ → CyclicConfig P) (hstart : cfg 0 = ⟨⟨0, P.positive⟩, input⟩)
    (hstep : ∀ n, CyclicStep P (cfg n) (cfg (n + 1))) (n : ℕ) :
    (cfg n).pc.val = n % P.period := by
  have hr := cyclic_path_run P cfg hstep n 0
  have hp := cyclic_run_pc P hr
  simpa [hstart] using hp

/-- Reachability by the existing tag-system definition has an exact-length
`BasicRun` witness. -/
theorem reachable_has_basicRun {β : ℕ} {U word : List Pcp5Lean.Letter}
    (reach : Pcp5Lean.Reachable β U word) :
    ∃ n, BasicRun β U n (Pcp5Lean.initial β U) word := by
  induction reach with
  | initial => exact ⟨0, BasicRun.zero _⟩
  | @next x y hx st ih =>
    obtain ⟨n, run⟩ := ih
    exact ⟨n + 1, basicRun_append run (BasicRun.cons st (BasicRun.zero y))⟩

/-- Lemma 2, nonhalting direction for every padding above the explicit bound:
an actual infinite cyclic run from the designated initial configuration with
no distinguished halt firing induces an infinite legal run of the actual
compiled binary tag system from its designated initial word. No finite legal
binary run reaches a word shorter than the deletion number. -/
theorem cyclic_nonhalting_infinite_basic (P : CyclicProgram) (h : Fin P.period)
    (app : ℕ → List Bool) (input : List Bool)
    (happ : ∀ pc : Fin P.period, app pc.val = P.appendant pc)
    (cfg : ℕ → CyclicConfig P)
    (hstart : cfg 0 = ⟨⟨0, P.positive⟩, input⟩)
    (hstep : ∀ n, CyclicStep P (cfg n) (cfg (n + 1)))
    (hnever : ∀ n, ¬ Fires P h (cfg n)) :
    ∀ s, paddingBound P.period app input ≤ s →
      ∃ words : ℕ → List Pcp5Lean.Letter,
        words 0 = Pcp5Lean.initial (10 * P.period) (compiledU P s h app input) ∧
        (∀ n, Pcp5Lean.Step (10 * P.period) (compiledU P s h app input)
          (words n) (words (n + 1))) ∧
        (∀ n last, BasicRun (10 * P.period) (compiledU P s h app input) n
          (Pcp5Lean.initial (10 * P.period) (compiledU P s h app input)) last →
          10 * P.period ≤ last.length) := by
  intro s hpad
  apply basic_infinite_of_unbounded_prefixes
  intro n
  obtain ⟨steps, word, hbound, run, _⟩ :=
    cyclic_prefixes_represented_basic P h app input happ cfg hstart hstep hnever s hpad n
  exact basicRun_prefix run n hbound

/-- No short word is reachable in the repository's original reachability
relation; this is not merely a claim about a selected infinite run. -/
theorem cyclic_nonhalting_no_short_reachable (P : CyclicProgram) (h : Fin P.period)
    (app : ℕ → List Bool) (input : List Bool)
    (happ : ∀ pc : Fin P.period, app pc.val = P.appendant pc)
    (cfg : ℕ → CyclicConfig P)
    (hstart : cfg 0 = ⟨⟨0, P.positive⟩, input⟩)
    (hstep : ∀ n, CyclicStep P (cfg n) (cfg (n + 1)))
    (hnever : ∀ n, ¬ Fires P h (cfg n))
    (s : ℕ) (hpad : paddingBound P.period app input ≤ s)
    {word : List Pcp5Lean.Letter}
    (reach : Pcp5Lean.Reachable (10 * P.period) (compiledU P s h app input) word) :
    10 * P.period ≤ word.length := by
  obtain ⟨_, _, _, hlong⟩ :=
    cyclic_nonhalting_infinite_basic P h app input happ cfg hstart hstep hnever s hpad
  obtain ⟨n, run⟩ := reachable_has_basicRun reach
  exact hlong n word run

#print axioms cyclic_path_phase
#print axioms cyclic_nonhalting_no_short_reachable
#print axioms cyclic_prefixes_represented_basic
#print axioms cyclic_nonhalting_infinite_basic

end Pcp5Lean.Simulation
