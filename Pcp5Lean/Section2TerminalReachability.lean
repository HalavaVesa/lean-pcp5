import Pcp5Lean.Section2Halting

/-! Unconditional reachability facts for the actual partial terminal controller.

These results deliberately do not identify the first binary terminal state with
an ordinary source-step boundary. That identification needs the strict Ready
prefix theorem for the four actual controller paths. -/
namespace Section2TerminalReachability
open Section2Halting Section2Initialization Section2Controller Section2LeftHandoff
open Section2BinaryDecoder Section2BinaryWrites Section2Boundary
open Section2StatefulWrites Section2OrdinaryLatch Section2RightHandoff

/-- The actual initial writer cannot revisit common Ready during its entire
first writing phase. This supplies the first strict-prefix component for every
source move, independent of its direction or boundary case. -/
theorem initial_writer_strict_no_ready {m k : ℕ}
    (δ : Section2OrdinaryLatch.Rule m (k + 2)) (blank : Fin (k + 1))
    (q : SourceState m) (a : Symbol k) (xs : List (Symbol k)) (j : ℕ)
    (hj : 0 < j ∧ j < (k + 4) + xs.length * (k + 4) + (k + 4)) :
    ∀ q', (unifiedRun δ blank j (.handoff (.ready q), frames (a :: xs))).1 ≠
      .handoff (.ready q') := by
  intro q'
  have hj' : j = (j - 1) + 1 := by omega
  rw [hj', ready_writer_run δ blank q _ (by simp [frames, frame])]
  have hn : ∀ i, i < j → ¬ isClassified
      (Section2LeftDispatch.run δ i
        (.writing ⟨⟨q,q,false,.start⟩,initialAction q⟩, frames (a::xs))).1 := by
    intro i hi
    rw [Section2LeftDispatch.writing_before]
    · simp [isClassified]
    · intro l hl
      have hp := Section2OrdinaryLatch.run_project δ l
        (⟨⟨q,q,false,.start⟩,initialAction q⟩, frames (a::xs))
      have hp2 := Section2StatefulWrites.run_project (writerRule δ) l
        (⟨q,q,false,.start⟩, frames (a::xs))
      have hnd := Section2LeftBoundary.writer_transition_no_early_done
        (Section2StatefulWrites.choose (writerRule δ) q) a xs l (by
          have ht : l < (k + 4) + xs.length * (k + 4) + (k + 4) := by omega
          simpa only [show k + 2 + 2 = k + 4 by omega] using ht)
      intro he
      apply hnd
      exact (congrArg Prod.fst hp2.2).symm.trans
        ((congrArg (fun c => c.1.inner) hp).symm.trans he)
  rw [← hj', dispatch_run_before δ blank j _ _ hn]
  simp

/-- The executable partial run, when defined, is exactly the total-table run. -/
theorem binaryRun_some_eq {m k : ℕ} (H : HaltingMachine m k)
    (t : ℕ) (c d : Unified m (k + 2) × List Bool)
    (h : binaryRun H t c = some d) :
    unifiedRun (liftRule H.machine.rule) H.machine.blank t c = d := by
  induction t generalizing c with
  | zero => simpa [binaryRun, unifiedRun] using h
  | succ t ih =>
    cases ht : binaryTerminal H c.1 with
    | true => simp [binaryRun, binaryNext, ht] at h
    | false =>
      have h' : binaryRun H t (unifiedStep (liftRule H.machine.rule) H.machine.blank c) = some d := by
        simpa [binaryRun, binaryNext, ht] using h
      exact ih _ h'

/-- Stopping is exactly final Ready control, including for an empty queue. -/
theorem binaryNext_none_iff {m k : ℕ} (H : HaltingMachine m k)
    (c : Unified m (k + 2) × List Bool) :
    binaryNext H c = none ↔ binaryTerminal H c.1 = true := by
  cases h : binaryTerminal H c.1 <;> simp [binaryNext, h]

/-- The actual partial execution stops iff the total table reaches a final
Ready control. The forward direction does not assume any prefix safety. -/
theorem binary_halts_iff_total_reaches_final {m k : ℕ} (H : HaltingMachine m k)
    (c : Unified m (k + 2) × List Bool) :
    (∃ t d, binaryRun H t c = some d ∧ binaryNext H d = none) ↔
    (∃ t, binaryTerminal H (unifiedRun (liftRule H.machine.rule) H.machine.blank t c).1 = true) := by
  constructor
  · rintro ⟨t, d, hr, hn⟩
    refine ⟨t, ?_⟩
    rw [binaryRun_some_eq H t c d hr]
    exact (binaryNext_none_iff H d).1 hn
  · intro h
    let p := fun t : ℕ => binaryTerminal H
      (unifiedRun (liftRule H.machine.rule) H.machine.blank t c).1 = true
    have hp : ∃ t, p t := h
    let t := Nat.find hp
    have ht : p t := Nat.find_spec hp
    have hpre : ∀ j, j < t → binaryTerminal H
        (unifiedRun (liftRule H.machine.rule) H.machine.blank j c).1 = false := by
      intro j hj
      have hn : ¬ p j := Nat.find_min hp hj
      cases he : binaryTerminal H
          (unifiedRun (liftRule H.machine.rule) H.machine.blank j c).1 with
      | false => rfl
      | true => exact (hn he).elim
    refine ⟨t, unifiedRun (liftRule H.machine.rule) H.machine.blank t c,
      binaryRun_preserves H t c hpre, ?_⟩
    exact (binaryNext_none_iff H _).2 ht

/-- If the actual infinite-tape source reaches a final state on its total
continuation, the genuine initialized partial binary machine stops. This is
only the forward halting implication: an earlier binary final Ready is not
here claimed to represent a source configuration. -/
theorem source_final_implies_binary_halts {m k : ℕ} (H : HaltingMachine m k)
    (input : List (Fin (k + 1))) (n : ℕ)
    (h : sourceTerminal H (ordinaryIter H.machine n (ordinaryStart H.machine input)) = true) :
    ∃ t d, binaryRun H t (binaryStart H.machine input) = some d ∧ binaryNext H d = none := by
  apply (binary_halts_iff_total_reaches_final H (binaryStart H.machine input)).2
  obtain ⟨t, c, _, he, hc⟩ := initial_iter_endpoint H.machine input n
  refine ⟨t, ?_⟩
  rw [he, encoded_terminal_iff H c _ hc, h]

/-- Actual partial source execution under the final-state convention. -/
def sourceRun {m k : ℕ} (H : HaltingMachine m k) : ℕ →
    @Turing.TM0.Cfg (Fin (k + 1)) (Section2StatefulWrites.SourceState m) ⟨H.machine.blank⟩ →
    Option (@Turing.TM0.Cfg (Fin (k + 1)) (Section2StatefulWrites.SourceState m) ⟨H.machine.blank⟩)
  | 0, c => some c
  | t + 1, c => (sourceNext H c).bind (sourceRun H t)

/-- A successful partial source run is its actual infinite-tape continuation. -/
theorem sourceRun_some_eq {m k : ℕ} (H : HaltingMachine m k)
    (t : ℕ)
    (c d : @Turing.TM0.Cfg (Fin (k + 1)) (Section2StatefulWrites.SourceState m) ⟨H.machine.blank⟩)
    (h : sourceRun H t c = some d) : ordinaryIter H.machine t c = d := by
  induction t generalizing c with
  | zero => simpa [sourceRun, ordinaryIter] using h
  | succ t ih =>
    cases ht : sourceTerminal H c with
    | true => simp [sourceRun, sourceNext, ht] at h
    | false =>
      have h' : sourceRun H t (ordinaryStep H.machine c) = some d := by
        simpa [sourceRun, sourceNext, ht] using h
      exact ih _ h'

/-- Genuine finite source halting implies genuine finite binary halting. No
source safety condition or binary prefix safety assumption is used. -/
theorem source_halts_implies_binary_halts {m k : ℕ} (H : HaltingMachine m k)
    (input : List (Fin (k + 1)))
    (h : ∃ n d, sourceRun H n (ordinaryStart H.machine input) = some d ∧
      sourceNext H d = none) :
    ∃ t d, binaryRun H t (binaryStart H.machine input) = some d ∧ binaryNext H d = none := by
  obtain ⟨n, d, hr, hn⟩ := h
  apply source_final_implies_binary_halts H input n
  rw [sourceRun_some_eq H n _ _ hr]
  cases ht : sourceTerminal H d with
  | false => simp [sourceNext, ht] at hn
  | true => rfl

/-- Every successful partial prefix from the real seed retains a nonempty
physical circle. In particular, the empty-queue stutter case is unreachable. -/
theorem initialized_partial_nonempty {m k : ℕ} (H : HaltingMachine m k)
    (input : List (Fin (k + 1))) (t : ℕ) (d : Unified m (k + 2) × List Bool)
    (h : binaryRun H t (binaryStart H.machine input) = some d) : d.2 ≠ [] := by
  rw [← binaryRun_some_eq H t _ _ h]
  exact seed_run_nonempty H.machine input t

/-- Each actual successor from a nonempty circle consumes a bit and executes
an existing lawful row of the partial table. -/
theorem binaryNext_legal {m k : ℕ} (H : HaltingMachine m k)
    (c d : Unified m (k + 2) × List Bool) (hne : c.2 ≠ [])
    (h : binaryNext H c = some d) :
    ∃ b tail p, c.2 = b :: tail ∧ binaryTable H c.1 b = some p ∧
      d = (p.1, tail ++ p.2) ∧ (p.2.length = 1 ∨ p.2.length = 2) := by
  rcases c with ⟨s, w⟩
  cases w with
  | nil => exact (hne rfl).elim
  | cons b tail =>
    rw [binaryNext_cons] at h
    cases hp : binaryTable H s b with
    | none => simp [hp] at h
    | some p =>
      simp only [hp, Option.map_some, Option.some.injEq] at h
      exact ⟨b, tail, p, rfl, hp, h.symm, binaryTable_lawful H s b p hp⟩

/-- If the binary machine never reaches a final control, all its finite
prefixes are actual partial runs. -/
theorem binary_nonterminal_all_prefixes {m k : ℕ} (H : HaltingMachine m k)
    (c : Unified m (k + 2) × List Bool)
    (h : ∀ t, binaryTerminal H
      (unifiedRun (liftRule H.machine.rule) H.machine.blank t c).1 = false) :
    ∀ t, binaryRun H t c = some
      (unifiedRun (liftRule H.machine.rule) H.machine.blank t c) := by
  intro t
  exact binaryRun_preserves H t c (fun j _ => h j)

/-- A nonhalting binary execution rules out a final source state at every
finite ordinary time. The converse requires the missing strict Ready theorem. -/
theorem binary_nonhalt_implies_source_nonterminal {m k : ℕ} (H : HaltingMachine m k)
    (input : List (Fin (k + 1)))
    (h : ¬ ∃ t d, binaryRun H t (binaryStart H.machine input) = some d ∧
      binaryNext H d = none) :
    ∀ n, sourceTerminal H (ordinaryIter H.machine n (ordinaryStart H.machine input)) = false := by
  intro n
  cases hf : sourceTerminal H (ordinaryIter H.machine n (ordinaryStart H.machine input)) with
  | false => rfl
  | true => exact (h (source_final_implies_binary_halts H input n hf)).elim

#print axioms initial_writer_strict_no_ready
#print axioms binaryRun_some_eq
#print axioms binaryNext_none_iff
#print axioms binary_halts_iff_total_reaches_final
#print axioms source_final_implies_binary_halts
#print axioms sourceRun_some_eq
#print axioms source_halts_implies_binary_halts
#print axioms initialized_partial_nonempty
#print axioms binaryNext_legal
#print axioms binary_nonterminal_all_prefixes
#print axioms binary_nonhalt_implies_source_nonterminal
end Section2TerminalReachability
