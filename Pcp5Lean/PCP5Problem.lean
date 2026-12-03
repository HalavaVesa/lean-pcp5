import Pcp5Lean.EndToEnd
import Mathlib.Computability.Reduce

/-! The ordinary five-entry binary PCP decision problem, independently of the
particular compiler. Lists retain the five positions; repeated choices are
allowed. No pairwise-distinctness premise is imposed. -/
namespace Pcp5Lean.PCP5Problem

open Pcp5Lean.EndToEnd Section2Halting

abbrev Instance := List (List Bool × List Bool)

/-- Exactly five indexed pairs and a nonempty matching index sequence. -/
def Solvable (p : Instance) : Prop :=
  ∃ h : p.length = 5, ∃ is : List (Fin 5), is ≠ [] ∧
    (is.flatMap fun i => (p.get ⟨i.val, by rw [h]; exact i.isLt⟩).1) =
    (is.flatMap fun i => (p.get ⟨i.val, by rw [h]; exact i.isLt⟩).2)

/-- The independent decision problem agrees with the concrete construction,
including its nonempty, repetition-permitting solution semantics. -/
theorem solvable_pairs_iff {m k : ℕ} (H : HaltingMachine m k)
    (input : List (Fin (k + 1))) : Solvable (pairs H input) ↔ HasSolution H input := by
  constructor
  · rintro ⟨h, is, hn, he⟩
    exact ⟨is, hn, he⟩
  · rintro ⟨is, hn, he⟩
    exact ⟨pairs_length H input, is, hn, he⟩

/-- Unconditional correctness of the concrete construction as an instance of
the standalone PCP(5) predicate. -/
theorem source_halts_iff_solvable {m k : ℕ} (H : HaltingMachine m k)
    (input : List (Fin (k + 1))) : sourceHalts H input ↔ Solvable (pairs H input) :=
  (source_halts_iff_pcp5 H input).2.trans (solvable_pairs_iff H input).symm

/-- A precise transfer interface. The premise `effective` is deliberately
explicit: definability of `pairs` alone is not a Mathlib computability proof. -/
theorem reduction_of_computable_family {α : Type*} [Primcodable α] {m k : ℕ}
    (machine : α → HaltingMachine m k) (input : α → List (Fin (k + 1)))
    (effective : Computable (fun a => pairs (machine a) (input a))) :
    (fun a => sourceHalts (machine a) (input a)) ≤₀ Solvable := by
  refine ⟨fun a => pairs (machine a) (input a), effective, ?_⟩
  intro a
  exact source_halts_iff_solvable (machine a) (input a)

/-- Conditional transfer of noncomputability, without asserting either open
premise for a source encoding. -/
theorem not_computable_of_source_family {α : Type*} [Primcodable α] {m k : ℕ}
    (machine : α → HaltingMachine m k) (input : α → List (Fin (k + 1)))
    (effective : Computable (fun a => pairs (machine a) (input a)))
    (hard : ¬ ComputablePred (fun a => sourceHalts (machine a) (input a))) :
    ¬ ComputablePred Solvable := by
  intro hp
  exact hard (ComputablePred.computable_of_manyOneReducible
    (reduction_of_computable_family machine input effective) hp)

end Pcp5Lean.PCP5Problem
