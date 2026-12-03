import Pcp5Lean.Stage32Loop

/-! A diagnostic candidate, not the published table and not a simulator proof.
Reactivate the slashed counter in Stage 2 at both marker halves. -/
namespace Pcp5Lean.Simulation.CounterRepair
open Pcp5Lean.Simulation Pcp5Lean.Simulation.Stage1 Pcp5Lean.Simulation.Stage2
open Pcp5Lean.Simulation.Stage3

def program (n : ℕ) (rules : Rules) : CyclicProgram where
  period := p n
  positive := (Stage32.program n rules).positive
  appendant pc := if pc.val = 25 ∨ pc.val = z n + 25 then mu n
    else (Stage32.program n rules).appendant pc

/-- Only the two Stage 2 slashed-counter rows are changed. -/
theorem unchanged (n : ℕ) (rules : Rules) (pc : Fin (p n))
    (h : pc.val ≠ 25) (h' : pc.val ≠ z n + 25) :
    (program n rules).appendant pc = (Stage32.program n rules).appendant pc := by
  simp [program, h, h']

theorem changed_rows (n : ℕ) (rules : Rules) (phase : Bool) :
    (program n rules).appendant (shiftPC (program n rules) (Stage2.marker20 n phase) 5) = mu n := by
  have hs : (shiftPC (program n rules) (Stage2.marker20 n phase) 5).val =
      (if phase then z n else 0) + 25 := by
    change (shiftPC (Stage1.program n) (shiftPC (Stage1.program n)
      (Stage1.marker n phase) 20) 5).val = _
    rw [shift_add, selected_pc n 25 phase (by dsimp [z, nwZ]; omega)]
  change (if (shiftPC (program n rules) (Stage2.marker20 n phase) 5).val = 25 ∨
      (shiftPC (program n rules) (Stage2.marker20 n phase) 5).val = z n + 25
    then mu n else _) = _
  rw [hs]
  cases phase <;> simp

/-- A whole slashed-counter word is legally consumed and reactivated; the
waiting queue is arbitrary and the marker returns to its starting half. -/
theorem reactivate (n : ℕ) (rules : Rules) (phase : Bool) (waiting : List Bool) :
    CyclicRun (program n rules) (p n)
      ⟨Stage2.marker20 n phase, tape n 5 ++ waiting⟩
      ⟨Stage2.marker20 n phase, waiting ++ mu n⟩ := by
  have h := traverse_spike (program n rules) (Stage2.marker20 n phase) 5 (p n)
    (by dsimp [p, z, nwZ]; omega) waiting
  rw [changed_rows, show shiftPC (program n rules) (Stage2.marker20 n phase) (p n) =
    Stage2.marker20 n phase from Stage2.marker20_full n phase] at h
  simpa [tape, word] using h

/-- But row 26 already reactivates μ′. Thus this patch reactivates *both*
outputs of a two-live-counter pass, instead of the one required for halving. -/
theorem patch_also_reactivates_muprime (n : ℕ) (rules : Rules) (phase : Bool) :
    (program n rules).appendant (shiftPC (program n rules) (Stage2.marker20 n phase) 6) = mu n := by
  have hs : (shiftPC (program n rules) (Stage2.marker20 n phase) 6).val =
      (if phase then z n else 0) + 26 := by
    change (shiftPC (Stage1.program n) (shiftPC (Stage1.program n)
      (Stage1.marker n phase) 20) 6).val = _
    rw [shift_add, selected_pc n 26 phase (by dsimp [z, nwZ]; omega)]
  have ht : (Stage32.program n rules).appendant
      (shiftPC (Stage32.program n rules) (Stage2.marker20 n phase) 6) = mu n := by
    have h := Stage32.transport_object n 6 rules phase [] (by omega)
    have h' := traverse_spike (Stage32.program n rules) (Stage2.marker20 n phase) 6 (p n)
      (by dsimp [p, z, nwZ]; omega) []
    rw [show shiftPC (Stage32.program n rules) (Stage2.marker20 n phase) (p n) =
      Stage2.marker20 n phase from Stage2.marker20_full n phase] at h'
    have h'' : CyclicRun (Stage32.program n rules) (p n)
        ⟨Stage2.marker20 n phase, tape n 6⟩
        ⟨Stage2.marker20 n phase, mu n⟩ := by
      simpa [size, objectIn, testObject, objectOut, Stage2.next] using (safe_to_run _ _ h)
    have h''' : CyclicRun (Stage32.program n rules) (p n)
        ⟨Stage2.marker20 n phase, tape n 6⟩
        ⟨Stage2.marker20 n phase, (Stage32.program n rules).appendant
          (shiftPC (Stage32.program n rules) (Stage2.marker20 n phase) 6)⟩ := by
      simpa [tape, word] using h'
    have he := Stage2.run_unique _ h''' h''
    exact congrArg CyclicConfig.queue he
  change (if (shiftPC (program n rules) (Stage2.marker20 n phase) 6).val = 25 ∨
      (shiftPC (program n rules) (Stage2.marker20 n phase) 6).val = z n + 25
    then mu n else (Stage32.program n rules).appendant
      (shiftPC (program n rules) (Stage2.marker20 n phase) 6)) = mu n
  rw [hs]
  cases phase <;> simp [z, nwZ] <;> exact ht

theorem reactivate_prime (n : ℕ) (rules : Rules) (phase : Bool) (waiting : List Bool) :
    CyclicRun (program n rules) (p n)
      ⟨Stage2.marker20 n phase, tape n 6 ++ waiting⟩
      ⟨Stage2.marker20 n phase, waiting ++ mu n⟩ := by
  have h := traverse_spike (program n rules) (Stage2.marker20 n phase) 6 (p n)
    (by dsimp [p, z, nwZ]; omega) waiting
  rw [patch_also_reactivates_muprime,
    show shiftPC (program n rules) (Stage2.marker20 n phase) (p n) =
      Stage2.marker20 n phase from Stage2.marker20_full n phase] at h
  simpa [tape, word] using h

/-- The exact two-object FIFO traversal in the modified table retains two
live counters; it therefore cannot satisfy the existing halving invariant. -/
theorem two_counter_outputs (n : ℕ) (rules : Rules) (phase : Bool) (waiting : List Bool) :
    mixedKeys [true, true] false = [5,6] ∧
    nextCounters [true, true] false = [false,true] ∧
    CyclicRun (program n rules) (p n + p n)
      ⟨Stage2.marker20 n phase, tape n 5 ++ tape n 6 ++ waiting⟩
      ⟨Stage2.marker20 n phase, waiting ++ mu n ++ mu n⟩ := by
  refine ⟨rfl, rfl, ?_⟩
  have h1 := reactivate n rules phase (tape n 6 ++ waiting)
  have h2 := reactivate_prime n rules phase (waiting ++ mu n)
  have hall := run_append _ h1 (by simpa [List.append_assoc] using h2)
  simpa [List.append_assoc] using hall

#print axioms reactivate
#print axioms two_counter_outputs
end Pcp5Lean.Simulation.CounterRepair
