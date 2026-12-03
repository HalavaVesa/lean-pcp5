import Pcp5Lean.RotatedRestoration

/-! A diagnostic finite row repair, not a full simulator correctness proof. -/
namespace Pcp5Lean.Simulation.LocalCounterRepair
open Pcp5Lean.Simulation Pcp5Lean.Simulation.Stage1 Pcp5Lean.Simulation.Stage2
open Pcp5Lean.Simulation.Stage3

/-- Fill only the two formerly empty Table 3.1 key-6 row families for
positive source states. All Table 1/2 rows, hence counter halving, are left
unchanged. The new upper bound is finite in N. -/
def program (N : ℕ) (rules : Rules) : CyclicProgram where
  period := p N
  positive := (Stage32.program N rules).positive
  appendant pc :=
    if pc.val < z N ∧ pc.val % 30 = 6 ∧ 2 ≤ pc.val / 30 ∧ pc.val / 30 ≤ N + 1 then mu N
    else if pc.val < z N ∧ pc.val % 30 = 16 ∧ 2 ≤ pc.val / 30 ∧ pc.val / 30 ≤ N + 1 then mu N
    else (Stage32.program N rules).appendant pc

theorem unchanged_other_rows (N : ℕ) (rules : Rules) (pc : Fin (p N))
    (h6 : pc.val % 30 ≠ 6) (h16 : pc.val % 30 ≠ 16) :
    (program N rules).appendant pc = (Stage32.program N rules).appendant pc := by
  simp [program, h6, h16]

theorem repaired_object (N i : ℕ) (rules : Rules) (flag : Bool)
    (hi : 1 ≤ i ∧ i ≤ N) :
    (program N rules).appendant
      (shiftPC (program N rules) (Stage3.objectPC N rules i flag) 6) = mu N := by
  have hv : (shiftPC (program N rules) (Stage3.objectPC N rules i flag) 6).val =
      base i flag + 6 := by
    change (shiftPC (Stage1.program N)
      (shiftPC (Stage1.program N) (Stage1.marker N false) (base i flag)) 6).val = _
    rw [shift_add, selected_pc N _ false (by dsimp [base,z,nwZ]; split <;> omega)]
    simp
  change (if (shiftPC (program N rules) (Stage3.objectPC N rules i flag) 6).val < z N ∧
      (shiftPC (program N rules) (Stage3.objectPC N rules i flag) 6).val % 30 = 6 ∧
      2 ≤ (shiftPC (program N rules) (Stage3.objectPC N rules i flag) 6).val / 30 ∧
      (shiftPC (program N rules) (Stage3.objectPC N rules i flag) 6).val / 30 ≤ N + 1 then mu N
    else if (shiftPC (program N rules) (Stage3.objectPC N rules i flag) 6).val < z N ∧
      (shiftPC (program N rules) (Stage3.objectPC N rules i flag) 6).val % 30 = 16 ∧
      2 ≤ (shiftPC (program N rules) (Stage3.objectPC N rules i flag) 6).val / 30 ∧
      (shiftPC (program N rules) (Stage3.objectPC N rules i flag) 6).val / 30 ≤ N + 1 then mu N
    else _) = mu N
  rw [hv]
  cases flag <;> simp [base, Nat.add_mod, show (30*i+36)/30 = i+1 by omega,
    show (30*i+46)/30 = i+1 by omega, show 30*i+36 < z N by (dsimp [z,nwZ]; omega),
    show 30*i+46 < z N by (dsimp [z,nwZ]; omega), show 2 ≤ i+1 by omega,
    show i+1 ≤ N+1 by omega]

/-- Physical traversal of the repaired word, at either Table 3.1 flag. -/
theorem restored_prime (N i : ℕ) (rules : Rules) (flag : Bool) (waiting : List Bool)
    (hi : 1 ≤ i ∧ i ≤ N) :
    CyclicRun (program N rules) (p N)
      ⟨Stage3.objectPC N rules i flag, tape N 6 ++ waiting⟩
      ⟨Stage3.objectPC N rules i flag, waiting ++ mu N⟩ := by
  have h := traverse_spike (program N rules) (Stage3.objectPC N rules i flag) 6 (p N)
    (by dsimp [p,z,nwZ]; omega) waiting
  rw [repaired_object N i rules flag hi,
    show shiftPC (program N rules) (Stage3.objectPC N rules i flag) (p N) =
      Stage3.objectPC N rules i flag from Stage3.object_pc_full N i rules flag] at h
  simpa [tape, word] using h

/-- The two Stage 2 rows that make a pair halve are untouched. -/
theorem halving_rows_untouched (N : ℕ) (rules : Rules) (phase : Bool) (k : ℕ)
    (hk : k = 5 ∨ k = 6) :
    (program N rules).appendant (shiftPC (program N rules) (Stage2.marker20 N phase) k) =
      (Stage32.program N rules).appendant
        (shiftPC (Stage32.program N rules) (Stage2.marker20 N phase) k) := by
  have hv : (shiftPC (program N rules) (Stage2.marker20 N phase) k).val =
      (if phase then z N else 0) + 20 + k := by
    change (shiftPC (Stage1.program N) (shiftPC (Stage1.program N)
      (Stage1.marker N phase) 20) k).val = _
    rw [shift_add, selected_pc N (20+k) phase (by dsimp [z,nwZ]; omega)]
    omega
  apply unchanged_other_rows
  · rw [hv]
    rcases hk with rfl | rfl <;> cases phase <;> simp [z, nwZ, Nat.add_mod]
  · rw [hv]
    rcases hk with rfl | rfl <;> cases phase <;> simp [z, nwZ, Nat.add_mod]

/-- On the paired outputs of two live counters, the repair retains the
literal Stage 2 halving calculation. -/
theorem pair_halves (N : ℕ) (rules : Rules) (phase : Bool) :
    mixedKeys [true,true] false = [5,6] ∧
    nextCounters [true,true] false = [false,true] ∧
    liveCount (nextCounters [true,true] false) = 1 ∧
    (program N rules).appendant (shiftPC (program N rules) (Stage2.marker20 N phase) 5) =
      (Stage32.program N rules).appendant
        (shiftPC (Stage32.program N rules) (Stage2.marker20 N phase) 5) ∧
    (program N rules).appendant (shiftPC (program N rules) (Stage2.marker20 N phase) 6) =
      (Stage32.program N rules).appendant
        (shiftPC (Stage32.program N rules) (Stage2.marker20 N phase) 6) := by
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · exact halving_rows_untouched N rules phase 5 (Or.inl rfl)
  · exact halving_rows_untouched N rules phase 6 (Or.inr rfl)

end Pcp5Lean.Simulation.LocalCounterRepair
