import Pcp5Lean.StructuralReachableCuts

/-! Conditional completeness of the literal cut relation for numbered runs.
The sole excluded transition is exposed as a seed-reachable full wrap. -/
namespace Pcp5Lean.Simulation.StructuralReachableCuts
open Pcp5Lean.Simulation Pcp5Lean.Simulation.Stage32 Pcp5Lean.Simulation.StructuralPrefixInvariant
open Pcp5Lean.Simulation.StructuralWrapHandoff Section2StructuralNumbered Section2Halting

def FullWrap {m k : ℕ} (H : HaltingMachine m k) (cut : Cut m k) : Prop :=
  ∃ q read tail c a b,
    cut = .stateFirst ⟨q, [], read :: tail, c⟩ ∧
    (row H q read).2 = [a,b] ∧ (read :: tail).length = c

/-- Extend an admitted seed cut along a checked read-before-counter path. -/
theorem reach_steps {m k : ℕ} (H : HaltingMachine m k)
    (input : List (Fin (k + 1))) {n r : ℕ} {x y : Layout m k}
    (reach : Reachable H input n (.stateFirst x)) (steps : Steps H r x y) :
    Reachable H input (n + r) (.stateFirst y) := by
  induction steps generalizing n with
  | zero => simpa using reach
  | @cons r x y z step steps ih =>
    have next := Reachable.next reach (CutStep.ordinary step)
    have result := ih next
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using result

/-- The previous kernel-checked compiled wrap belongs to the inductive
seed relation itself, not merely to an independently exhibited SafeRun. -/
theorem concrete_wrap_reachable :
    ∃ y, Reachable Section2StructuralExample.machine [0] 15 (.stateFirst y) ∧
      y.left = [] ∧ y.right = StructuralWrapExample.wrapTape ∧
      y.state = StructuralWrapExample.wrapState ∧ y.capacity = 16 := by
  let H := Section2StructuralExample.machine
  have run' : run H 15 ((seedLayout H [0]).state,
      (seedLayout H [0]).left ++ (seedLayout H [0]).right) =
      some (StructuralWrapExample.wrapState, StructuralWrapExample.wrapTape) := by
    simpa [seedLayout, start, compile, H] using StructuralWrapExample.numbered_at_wrap
  obtain ⟨y, steps, eq⟩ := steps_exist_of_run H 15 (seedLayout H [0])
    (StructuralWrapExample.wrapState, StructuralWrapExample.wrapTape) (seed_good H [0])
    (by simp [seedLayout, StructuralWrapExample.seed_length, H]) run'
  have left : y.left = [] := by
    have hl := steps_left_length steps
    have hz : y.left.length = 0 := by
      simpa [seedLayout, StructuralWrapExample.seed_length, H] using hl
    simpa using hz
  have state : y.state = StructuralWrapExample.wrapState := congrArg Prod.fst eq
  have right : y.right = StructuralWrapExample.wrapTape := by
    have ht := congrArg Prod.snd eq
    simpa [left] using ht
  have good := (seed_steps_sound H [0] steps).2.2
  have tape : physicalTapeCount (data y) = 15 := by
    simp [data, Pcp5Lean.Simulation.Stage32.physicalTapeCount,
      Pcp5Lean.Simulation.Stage32.freshInter, Pcp5Lean.Simulation.Stage2.initialKeys,
      left, right, StructuralWrapExample.wrapTape]
  have least := Pcp5Lean.Simulation.Stage32.physicalCapacity_exact_least (data y) good.2.1
  have dc : (data y).counters.length = y.capacity := by
    simp [data, Pcp5Lean.Simulation.Stage32.freshInter]
  rw [dc, tape] at least
  have hcalc : Pcp5Lean.Simulation.Stage2.initialCapacity (List.replicate 15 false) = 16 := by decide
  have cap : y.capacity = 16 := least.trans hcalc
  refine ⟨y, ?_, left, right, state, cap⟩
  simpa using reach_steps H [0] Reachable.seed steps

/-- The checked example goes through the actual counter-prefix cut and
returns to state-first form after the next generated read. -/
theorem concrete_two_beyond_wrap_reachable :
    ∃ y, Reachable Section2StructuralExample.machine [0] 17 (.stateFirst y) := by
  let H := Section2StructuralExample.machine
  let q := StructuralWrapExample.wrapState
  let tape := StructuralWrapExample.wrapTape
  obtain ⟨x, reach, left, right, state, cap⟩ := concrete_wrap_reachable
  have ex : x = ⟨q, [], true :: true :: tape.drop 2, 16⟩ := by
    cases x with
    | mk st l r c =>
      simp only at left right state cap
      subst st; subst l; subst r; subst c
      rfl
  rw [ex] at reach
  have wr : (row H q true).2 = [false] := StructuralWrapExample.wrap_row
  have nf : q ≠ final := StructuralWrapExample.wrap_nonfinal
  have nf' : (row H q true).1 ≠ final := by decide
  have wr' : (row H (row H q true).1 true).2 = [false] := by decide
  have one := Reachable.next reach (CutStep.wrapOne q true false (true :: tape.drop 2) 16 nf wr)
  have two := Reachable.next one (CutStep.fromPrefix (row H q true).1 [false]
    true (tape.drop 2) 16 _ (Step.one _ true false _ [false] 16 nf' wr'))
  exact ⟨_, two⟩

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

/-- If no admitted earlier cut is a full wrap, every successful numbered
prefix is represented by a literal seed-reachable FIFO cut. This is conditional
on exclusion of full wraps, not a proof of their exclusion. -/
theorem reachable_of_numbered_if_no_full_wrap {m k : ℕ} (H : HaltingMachine m k)
    (input : List (Fin (k + 1))) (n : ℕ) (target : Number m k × List Bool)
    (avoid : ∀ j < n, ∀ x, Reachable H input j x → ¬ FullWrap H x)
    (hr : run H n (start H input) = some target) :
    ∃ x, Reachable H input n x ∧ numbered x = target := by
  induction n generalizing target with
  | zero =>
    refine ⟨.stateFirst (seedLayout H input), Reachable.seed, ?_⟩
    simpa [run, start, seedLayout, compile, numbered] using hr
  | succ n ih =>
    rw [run_append_one] at hr
    cases hm : run H n (start H input) with
    | none => simp [hm] at hr
    | some mid =>
      have nextMid : next H mid = some target := by simpa [hm] using hr
      obtain ⟨x, reach, eq⟩ := ih mid (by
        intro j hj x reach
        exact avoid j (by omega) x reach) hm
      have valid := (reachable_sound H input reach).1
      have nf : (numbered x).1 ≠ final := by
        intro hf
        rw [← eq] at nextMid
        simp [Section2StructuralNumbered.next, hf] at nextMid
      rcases progress_or_full_wrap H x valid nf with ⟨y, step⟩ | bad
      · have hs := (cutStep_sound H step valid).1
        rw [eq] at hs
        have eq' : numbered y = target := Option.some.inj (hs.symm.trans nextMid)
        exact ⟨y, Reachable.next reach step, eq'⟩
      · exact (avoid n (by omega) x reach bad).elim

/-- An unconditional exact frontier: a successful numbered prefix either has
a literal FIFO endpoint, or an earlier admitted, physically reached cut is
already a full counter-before-read two-write. -/
theorem numbered_prefix_or_reachable_full_wrap {m k : ℕ} (H : HaltingMachine m k)
    (input : List (Fin (k + 1))) (n : ℕ) (target : Number m k × List Bool)
    (hr : run H n (start H input) = some target) :
    (∃ x, Reachable H input n x ∧ numbered x = target) ∨
    (∃ j < n, ∃ x, Reachable H input j x ∧ FullWrap H x) := by
  classical
  by_cases h : ∃ j < n, ∃ x, Reachable H input j x ∧ FullWrap H x
  · exact Or.inr h
  · apply Or.inl
    apply reachable_of_numbered_if_no_full_wrap H input n target _ hr
    intro j hj x reach full
    exact h ⟨j, hj, x, reach, full⟩

end Pcp5Lean.Simulation.StructuralReachableCuts
