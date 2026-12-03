import Pcp5Lean.Section2StructuralNumbered
import Pcp5Lean.Stage12General

/-! Seed-size and tape monotonicity for the actual numbered compiler output.
These results exclude the one-counter initialization, not arbitrary physical
counter-prefix failures in the later cyclic-tag construction. -/
namespace CompilerCapacity
open Section2Initialization Section2Halting Section2StructuralNumbered
open Pcp5Lean.Simulation.Stage2

/-- The literal serialized binary seed is longer than a one-cell tape. -/
theorem compiler_seed_length {m k : ℕ} (H : HaltingMachine m k)
    (input : List (Fin (k + 1))) :
    2 ≤ (compile H input).seed.length := by
  change 2 ≤ (seed H.machine input).length
  rw [seed_length]
  have h : 1 ≤ max 1 input.length := Nat.le_max_left _ _
  nlinarith

/-- The least power-of-two counter for the actual compiler seed cannot be one. -/
theorem compiler_initial_counter_ge_two {m k : ℕ} (H : HaltingMachine m k)
    (input : List (Fin (k + 1))) :
    2 ≤ initialCapacity (compile H input).seed := by
  exact le_trans (compiler_seed_length H input) (initialCapacity_spec _).1

/-- A successful numbered transition never shrinks the physical binary tape. -/
theorem next_length_mono {m k : ℕ} (H : HaltingMachine m k)
    (c d : Number m k × List Bool) (h : next H c = some d) :
    c.2.length ≤ d.2.length := by
  rcases c with ⟨q, _ | ⟨b, tail⟩⟩
  · simp [Section2StructuralNumbered.next] at h
  · by_cases hf : q = final
    · simp [Section2StructuralNumbered.next, hf] at h
    · simp [Section2StructuralNumbered.next, hf] at h
      subst d
      have hw := row_lawful H q b
      simp only [List.length_cons, List.length_append]
      omega

/-- All successful finite executions preserve the lower bound, including every
intermediate binary-controller state, without a Ready-boundary hypothesis. -/
theorem run_length_mono {m k : ℕ} (H : HaltingMachine m k) (n : ℕ)
    (c d : Number m k × List Bool) (h : run H n c = some d) :
    c.2.length ≤ d.2.length := by
  induction n generalizing c with
  | zero =>
    simp only [run, Option.some.injEq] at h
    subst d
    exact le_rfl
  | succ n ih =>
    simp only [run] at h
    cases he : next H c with
    | none => simp [he] at h
    | some e =>
      simp only [he, Option.bind_some] at h
      exact le_trans (next_length_mono H c e he) (ih e h)

/-- Every reachable numbered tape from the actual seed has at least two bits. -/
theorem reachable_tape_ge_two {m k : ℕ} (H : HaltingMachine m k)
    (input : List (Fin (k + 1))) (n : ℕ) (d : Number m k × List Bool)
    (h : run H n (start H input) = some d) : 2 ≤ d.2.length := by
  have hs := compiler_seed_length H input
  exact le_trans (by simpa [compile, start, binaryStart] using hs)
    (run_length_mono H n (start H input) d h)

/-- The least power-of-two capacity attached to any successful compiled
binary configuration is also at least two. This is a numerical fact about the
numbered machine tape, not a CTS boundary preservation theorem. -/
theorem reachable_least_capacity_ge_two {m k : ℕ} (H : HaltingMachine m k)
    (input : List (Fin (k + 1))) (n : ℕ) (d : Number m k × List Bool)
    (h : run H n (start H input) = some d) :
    2 ≤ initialCapacity d.2 :=
  le_trans (reachable_tape_ge_two H input n d h) (initialCapacity_spec d.2).1

#print axioms compiler_seed_length
#print axioms compiler_initial_counter_ge_two
#print axioms next_length_mono
#print axioms run_length_mono
#print axioms reachable_tape_ge_two
#print axioms reachable_least_capacity_ge_two
end CompilerCapacity
