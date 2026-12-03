import Pcp5Lean.Initialization
import Pcp5Lean.Cleanup

/-! The halting direction of the cyclic-to-binary simulation, conditional on
an actual first halt firing and the existing residual positional safety test. -/

namespace Pcp5Lean.Simulation

/-- The actual compiled binary production prefix, with its final b removed. -/
def compiledU (P : CyclicProgram) (s : ℕ) (h : Fin P.period)
    (app : ℕ → List Bool) (input : List Bool) : List Pcp5Lean.Letter :=
  ((compiledProduction P.period s h.val app input).map toBasicLetter).dropLast

/-- All strict prefixes of a given run end before any halt firing. -/
def NoEarlierFiring (P : CyclicProgram) (h : Fin P.period)
    (n : ℕ) (start : CyclicConfig P) : Prop :=
  ∀ k < n, ∀ cfg, CyclicRun P k start cfg → ¬ Fires P h cfg

/-- Follow the actual cyclic run, preserving representation with actual binary
steps. No binary run is assumed; it is constructed by induction on the run. -/
theorem ordinary_run_represents_basic (P : CyclicProgram) (s : ℕ)
    (h : Fin P.period) (app : ℕ → List Bool) (input : List Bool)
    (hpad : paddingBound P.period app input ≤ s)
    (happ : ∀ pc : Fin P.period, app pc.val = P.appendant pc)
    {n : ℕ} {start finish : CyclicConfig P} (run : CyclicRun P n start finish)
    (hfirst : NoEarlierFiring P h n start) (word : List Letter)
    (hrep : Represents P (compiledProduction P.period s h.val app input) start word) :
    ∃ steps final, BasicRun (10 * P.period) (compiledU P s h app input) steps
      (word.map toBasicLetter) (final.map toBasicLetter) ∧
      Represents P (compiledProduction P.period s h.val app input) finish final := by
  have hW : (compiledProduction P.period s h.val app input).map toBasicLetter =
      compiledU P s h app input ++ [Pcp5Lean.Letter.b] := by
    obtain ⟨U, final, he, _, _, _, _⟩ := initialization_represents_basic P s h.val app input hpad
    simp only [compiledU, he, List.dropLast_append_cons, List.dropLast_singleton,
      List.append_nil]
  induction run generalizing word with
  | zero cfg => exact ⟨0, word, BasicRun.zero _, hrep⟩
  | @cons n start mid finish st run ih =>
    cases st with
    | read pc bit tail =>
      have hnfire : ¬ Fires P h ⟨pc, bit :: tail⟩ :=
        hfirst 0 (by omega) _ (CyclicRun.zero _)
      have hord : bit = true → pc.val ≠ h.val := by
        intro hb hp
        apply hnfire
        refine ⟨Fin.ext hp, tail, ?_⟩
        simp [hb]
      obtain ⟨U, k, next, he, hk, hc, hr, hnext⟩ :=
        represents_ordinary_successor_basic P s h.val app input pc bit tail word
          hpad (happ pc) hord hrep
      have hU : U = compiledU P s h app input :=
        List.append_cancel_right (he.symm.trans hW)
      subst U
      have hfirst' : NoEarlierFiring P h n
          ⟨advancePC P pc, tail ++ (if bit then P.appendant pc else [])⟩ := by
        intro j hj cfg r
        apply hfirst (j + 1) (by omega) cfg
        exact CyclicRun.cons (CyclicStep.read pc bit tail) r
      obtain ⟨l, final, hr', hfinal⟩ := ih hfirst' next hnext
      exact ⟨k + l, final, basicRun_append hr hr', hfinal⟩

/-- The positive-marker hypothesis of the checked halt traversal rules out a
first firing at time zero from the designated marker-zero configuration. -/
theorem initial_firing_impossible (P : CyclicProgram) (h : Fin P.period)
    (input : List Bool) (hh : 0 < h.val) :
    ¬ Fires P h ⟨⟨0, P.positive⟩, input⟩ := by
  intro hf
  have he := congrArg Fin.val hf.1
  simp only at he
  omega

/-- Article Lemma 2, halting direction: for every padding at least the explicit
`paddingBound` (hence in particular every permitted congruent padding), an
actual first halt firing with a safe old residual queue makes the compiled
binary tag system terminate from its designated initial word. -/
theorem cyclic_first_halt_terminates_basic (P : CyclicProgram) (h : Fin P.period)
    (app : ℕ → List Bool) (input : List Bool)
    (happ : ∀ pc : Fin P.period, app pc.val = P.appendant pc)
    (hh : 0 < h.val) (n : ℕ) (tail : List Bool)
    (run : CyclicRun P n ⟨⟨0, P.positive⟩, input⟩ ⟨h, true :: tail⟩)
    (hfirst : NoEarlierFiring P h n ⟨⟨0, P.positive⟩, input⟩)
    (hsafe : ∀ k < tail.length, ∀ t, tail.drop k = true :: t →
      (nextPhase P.period h.val + k) % P.period ≠ h.val) :
    ∀ s, paddingBound P.period app input ≤ s →
      ∃ steps last,
        BasicRun (10 * P.period) (compiledU P s h app input) steps
          (Pcp5Lean.initial (10 * P.period) (compiledU P s h app input)) last ∧
        last.length < 10 * P.period := by
  intro s hpad
  obtain ⟨U, word, hW, hinit, _, _, hrep⟩ :=
    initialization_represents_basic P s h.val app input hpad
  have hU : U = compiledU P s h app input := by
    simp [compiledU, hW]
  subst U
  obtain ⟨k, reached, hk, hreach⟩ :=
    ordinary_run_represents_basic P s h app input hpad happ run hfirst word hrep
  obtain ⟨U, l, last, he, hl, hr, hshort⟩ :=
    represents_halt_terminates_basic P s h.val app input h tail reached hh rfl hpad hreach hsafe
  have hU : U = compiledU P s h app input := List.append_cancel_right (he.symm.trans hW)
  subst U
  refine ⟨s + k + l, last, ?_, hshort⟩
  simpa [Pcp5Lean.initial] using basicRun_append (basicRun_append hinit hk) hr

#print axioms initial_firing_impossible
#print axioms ordinary_run_represents_basic
#print axioms cyclic_first_halt_terminates_basic

end Pcp5Lean.Simulation
