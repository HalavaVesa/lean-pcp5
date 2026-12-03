import Pcp5Lean.GeneralDoublingRepair
import Pcp5Lean.StructuralFifo
import Pcp5Lean.CompilerCapacity

/-! Specialization of the checked repaired FIFO pass to actual generated rules.
This is conditional on reaching the stated physical D cut. -/
namespace Pcp5Lean.Simulation.StructuralRepair
open Pcp5Lean.Simulation Pcp5Lean.Simulation.Stage1 Pcp5Lean.Simulation.Stage2
open Pcp5Lean.Simulation.Stage3 Pcp5Lean.Simulation.Stage32
open Pcp5Lean.Simulation.StructuralFifo Pcp5Lean.Simulation.DoublingRepair
open Section2StructuralNumbered Section2Halting

/-- On actual structural compiler rules, the repaired D pass executes for an
arbitrary positive power-of-two physical counter count. It permits an empty
post-state tape and does not assume or establish reachability of the D cut. -/
theorem compiled_power_of_two_before_D {m k : ℕ} (H : HaltingMachine m k)
    (q : Number m k) (e : ℕ) (he : 1 ≤ e) (before after : List Bool) :
    ∃ time, SafeRun (DoublingRepair.program (N m k) (rulesOf H))
      (DoublingRepair.halt (N m k) (rulesOf H)) time
      ⟨Stage1.marker (N m k) false, counters (N m k) (2^e) ++ doubleMarker (N m k) ++
        symbols (N m k) before ++ state1 (N m k) (number q) false ++ symbols (N m k) after⟩
      ⟨Stage1.marker (N m k) false, symbols (N m k) before ++
        state1 (N m k) (number q) false ++ symbols (N m k) after ++ counters (N m k) (2*2^e)⟩ := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e ≠ 0)
  have r := repaired_even_counters_before_D (N m k) (number q) (2^j) (rulesOf H)
    before after (numbering q)
  simpa [pow_succ, Nat.mul_comm] using r

/-- The program variation is confined to the two explicitly identified PCs,
for every generated rule table and all other physical program rows. -/
theorem compiled_all_other_rows_unchanged {m k : ℕ} (H : HaltingMachine m k)
    (pc : Fin (p (N m k))) (h45 : pc.val ≠ 45) (h46 : pc.val ≠ 46) :
    (DoublingRepair.program (N m k) (rulesOf H)).appendant pc =
      (Stage32.program (N m k) (rulesOf H)).appendant pc :=
  unchanged _ _ pc h45 h46

end Pcp5Lean.Simulation.StructuralRepair
