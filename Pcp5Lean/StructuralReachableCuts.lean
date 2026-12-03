import Pcp5Lean.StructuralWrapHandoff

/-! Seed-reachable literal FIFO cuts for the original Stage32 table.  This
relation records the intermediate counter-prefix cut as well as state-first
cuts. Full counter-before-read writes remain deliberately excluded. -/
namespace Pcp5Lean.Simulation.StructuralReachableCuts
open Pcp5Lean.Simulation Pcp5Lean.Simulation.Stage1 Pcp5Lean.Simulation.Stage2
open Pcp5Lean.Simulation.Stage3 Pcp5Lean.Simulation.Stage32
open Pcp5Lean.Simulation.StructuralFifo Pcp5Lean.Simulation.StructuralPrefixInvariant
open Pcp5Lean.Simulation.StructuralWrapHandoff Section2StructuralNumbered Section2Halting

inductive Cut (m k : ℕ) where
  | stateFirst (x : Layout m k)
  | counterPrefix (x : Layout m k)

def queueConfig {m k : ℕ} (H : HaltingMachine m k) : Cut m k → CyclicConfig (Stage32.program (N m k) (rulesOf H))
  | .stateFirst x => config H x
  | .counterPrefix x => prefixConfig H x.state x.right x.left x.capacity

def numbered {m k : ℕ} : Cut m k → Number m k × List Bool
  | .stateFirst x | .counterPrefix x => (x.state, x.left ++ x.right)

def Valid {m k : ℕ} : Cut m k → Prop
  | .stateFirst x => Good x
  | .counterPrefix x => Good x ∧ x.left ≠ []

/-- One numbered step and the actual intermediate physical queue, without
silently rotating it. The full wrap case is not yet supplied. -/
inductive CutStep {m k : ℕ} (H : HaltingMachine m k) : Cut m k → Cut m k → Prop
  | ordinary {x y : Layout m k} : Step H x y → CutStep H (.stateFirst x) (.stateFirst y)
  | wrapOne (q : Number m k) (read a : Bool) (tail : List Bool) (c : ℕ)
      (nf : q ≠ final) (wr : (row H q read).2 = [a]) :
      CutStep H (.stateFirst ⟨q, [], read :: tail, c⟩)
        (.counterPrefix ⟨(row H q read).1, tail, [a], c⟩)
  | wrapSlack (q : Number m k) (read a b : Bool) (tail : List Bool) (c : ℕ)
      (nf : q ≠ final) (wr : (row H q read).2 = [a,b])
      (slack : (read :: tail).length < c) :
      CutStep H (.stateFirst ⟨q, [], read :: tail, c⟩)
        (.counterPrefix ⟨(row H q read).1, tail, [a,b], c⟩)
  | fromPrefix (q : Number m k) (pre : List Bool) (read : Bool) (tail : List Bool) (c : ℕ)
      (y : Layout m k) (step : Step H ⟨q, read :: tail, pre, c⟩ y) :
      CutStep H (.counterPrefix ⟨q, read :: tail, pre, c⟩) (.stateFirst y)

theorem cutStep_sound {m k : ℕ} (H : HaltingMachine m k) {x y : Cut m k}
    (step : CutStep H x y) (valid : Valid x) :
    next H (numbered x) = some (numbered y) ∧
    (∃ t, SafeRun (Stage32.program (N m k) (rulesOf H))
      (Stage32.halt (N m k) (rulesOf H)) t (queueConfig H x) (queueConfig H y)) ∧
    Valid y := by
  cases step with
  | ordinary s => exact step_sound H s valid
  | wrapOne q read a tail c nf wr =>
    have old : Good ⟨q, read :: tail, [], c⟩ :=
      good_resegment _ q _ _ valid (by simp)
    have g := (step_sound H (Step.one q read a tail [] c nf wr) old).2.2
    have ne : tail ≠ [] := by
      intro eq
      have ht := valid.2.2.2.2
      simp [data, physicalTapeCount, freshInter, initialKeys, eq] at ht
    have h := wrap_one H q read a tail c valid nf wr
    exact ⟨h.1, h.2, by simpa [Valid] using And.intro g ne⟩
  | wrapSlack q read a b tail c nf wr slack =>
    have old : Good ⟨q, read :: tail, [], c⟩ :=
      good_resegment _ q _ _ valid (by simp)
    have g := (step_sound H (Step.slack q read a b tail [] c nf wr (by simpa using slack)) old).2.2
    have ne : tail ≠ [] := by
      intro eq
      have ht := valid.2.2.2.2
      simp [data, physicalTapeCount, freshInter, initialKeys, eq] at ht
    have h := wrap_two_slack H q read a b tail c valid nf wr slack
    exact ⟨h.1, h.2, by simpa [Valid] using And.intro g ne⟩
  | fromPrefix q pre read tail c y s =>
    have h := prefix_step_sound H q pre read tail c y valid.1 s
    exact ⟨(step_sound H s valid.1).1, h.1, h.2⟩

/-- The literal split represented by a reachable counter-prefix cut is
`(capacity, 0)`, and both counts are even. No abstract resegmentation is
used to claim a physical rotation. -/
theorem prefix_split_even {m k : ℕ} {x : Layout m k}
    (valid : Valid (.counterPrefix x)) : x.capacity % 2 = 0 ∧ 0 % 2 = 0 := by
  have ev := physical_capacity_even (data x) valid.1.2.1 valid.1.2.2.2.2
  simpa [data, freshInter] using And.intro ev (by decide : 0 % 2 = 0)

/-- Prefix cuts always have a real post-state read, not just an abstract one. -/
theorem prefix_has_read {m k : ℕ} {x : Layout m k}
    (valid : Valid (.counterPrefix x)) : ∃ b tail, x.left = b :: tail := by
  cases h : x.left with
  | nil => exact (valid.2 h).elim
  | cons b tail => exact ⟨b, tail, rfl⟩

/-- All admitted nonfinal cuts progress, except possibly a full two-write
when the physical read is after the counter block. -/
theorem progress_or_full_wrap {m k : ℕ} (H : HaltingMachine m k) (cut : Cut m k)
    (valid : Valid cut) (nf : (numbered cut).1 ≠ final) :
    (∃ y, CutStep H cut y) ∨
    ∃ q read tail c a b,
      cut = .stateFirst ⟨q, [], read :: tail, c⟩ ∧
      (row H q read).2 = [a,b] ∧ (read :: tail).length = c := by
  cases cut with
  | counterPrefix x =>
    obtain ⟨read, tail, he⟩ := prefix_has_read valid
    cases x with
    | mk q left pre c =>
      simp only at he
      subst left
      obtain ⟨y, step⟩ := step_exists H ⟨q, read :: tail, pre, c⟩ valid.1 nf (by simp)
      exact Or.inl ⟨_, CutStep.fromPrefix q pre read tail c y step⟩
  | stateFirst x =>
    cases x with
    | mk q left right c =>
      cases left with
      | cons read tail =>
        obtain ⟨y, step⟩ := step_exists H ⟨q, read :: tail, right, c⟩ valid nf (by simp)
        exact Or.inl ⟨_, CutStep.ordinary step⟩
      | nil =>
        cases right with
        | nil =>
          have ht := valid.2.2.2.2
          simp [data, physicalTapeCount, freshInter, initialKeys] at ht
        | cons read tail =>
          have lawful := row_lawful H q read
          cases wr : (row H q read).2 with
          | nil => simp [wr] at lawful
          | cons a rest =>
            cases rest with
            | nil => exact Or.inl ⟨_, CutStep.wrapOne q read a tail c nf wr⟩
            | cons b rest =>
              cases rest with
              | cons z rest => simp [wr] at lawful
              | nil =>
                have bound : (read :: tail).length ≤ c := by
                  have h := valid.2.1.2.1
                  simpa [data, physicalTapeCount, freshInter, initialKeys] using h
                by_cases sl : (read :: tail).length < c
                · exact Or.inl ⟨_, CutStep.wrapSlack q read a b tail c nf wr sl⟩
                · exact Or.inr ⟨q, read, tail, c, a, b, rfl, wr, by omega⟩

private theorem run_append_one {m k : ℕ} (H : HaltingMachine m k) (n : ℕ)
    (c : Number m k × List Bool) :
    run H (n + 1) c = (run H n c).bind (next H) := by
  induction n generalizing c with
  | zero => simp [run]
  | succ n ih =>
    change (next H c).bind (run H (n + 1)) =
      ((next H c).bind (run H n)).bind (next H)
    cases h : next H c with
    | none => rfl
    | some d => exact ih d

inductive Reachable {m k : ℕ} (H : HaltingMachine m k)
    (input : List (Fin (k + 1))) : ℕ → Cut m k → Prop
  | seed : Reachable H input 0 (.stateFirst (seedLayout H input))
  | next {n : ℕ} {x y : Cut m k} : Reachable H input n x → CutStep H x y →
      Reachable H input (n + 1) y

theorem reachable_sound {m k : ℕ} (H : HaltingMachine m k)
    (input : List (Fin (k + 1))) {n : ℕ} {x : Cut m k}
    (reach : Reachable H input n x) :
    Valid x ∧ run H n (start H input) = some (numbered x) ∧
    ∃ t, SafeRun (Stage32.program (N m k) (rulesOf H))
      (Stage32.halt (N m k) (rulesOf H)) t
      (config H (seedLayout H input)) (queueConfig H x) := by
  induction reach with
  | seed =>
    refine ⟨seed_good H input, ?_, 0, SafeRun.zero _⟩
    simp [run, start, seedLayout, compile, numbered]
  | @next n x y reach step ih =>
    obtain ⟨valid, numberedRun, t, physical⟩ := ih
    obtain ⟨succ, ⟨u, more⟩, valid'⟩ := cutStep_sound H step valid
    refine ⟨valid', ?_, t + u, safe_append _ _ physical more⟩
    rw [run_append_one, numberedRun]
    simp [succ]

end Pcp5Lean.Simulation.StructuralReachableCuts
