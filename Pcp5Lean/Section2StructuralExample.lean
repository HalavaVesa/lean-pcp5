import Pcp5Lean.Section2StructuralNumbered

/-! Concrete write-one, move-right and halt source, on the one-cell input 0. -/
namespace Section2StructuralExample
open Section2StructuralNumbered Section2Halting

def machine : HaltingMachine 1 1 :=
  ⟨⟨0, 0, fun _ _ => ⟨1, 1, true⟩⟩, fun q => q == 1⟩

set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

theorem control_count : count 1 1 = 671646 := by decide

theorem seed : (start machine [0]).2 =
    [false, true, false, false, false, false, false, false, false, true,
      false, false, false, true, false] := by decide

theorem first_step : next machine (start machine [0]) =
    some (⟨81, by decide⟩, [true, false, false, false, false, false, false,
      false, true, false, false, false, true, false, true]) := by decide

theorem full_run : ∃ tape, run machine 190 (start machine [0]) = some (final, tape) := by
  refine ⟨[false, true, false, false, false, false, false, false, false, true,
    false, false, false, true, false, false, false, true, false, false], ?_⟩
  decide

theorem halts_at_190 : ∃ tape, run machine 190 (start machine [0]) = some (final, tape) ∧
    next machine (final, tape) = none := by
  obtain ⟨tape, h⟩ := full_run
  exact ⟨tape, h, by simp [next]⟩

#print axioms halts_at_190
#print axioms full_run
#print axioms control_count
#print axioms first_step
end Section2StructuralExample
