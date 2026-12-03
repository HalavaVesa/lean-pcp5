import Pcp5Lean.StructuralSeedSteps
import Pcp5Lean.Section2StructuralExample

/-! A kernel-checked instance from the actual compiled write-right-halt seed. -/
namespace Pcp5Lean.Simulation.StructuralSeedExample
open Pcp5Lean.Simulation Pcp5Lean.Simulation.Stage1 Pcp5Lean.Simulation.Stage2
open Pcp5Lean.Simulation.Stage3 Pcp5Lean.Simulation.Stage32
open Pcp5Lean.Simulation.StructuralFifo Pcp5Lean.Simulation.StructuralSeedSteps
open Section2StructuralNumbered Section2StructuralExample

set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

def tail : List Bool := [false, false, false, false, false, false, false, true,
  false, false, false, true, false]

theorem seed_exact : (compile machine [0]).seed = false :: true :: tail := by decide

theorem first_row : ((compile machine [0]).table entry false).2 = [true] := by decide

theorem second_row : ((compile machine [0]).table (row machine entry false).1 true).2 = [true] := by decide

theorem first_not_final : (row machine entry false).1 ≠ final := by decide

theorem capacity : initialCapacity (compile machine [0]).seed = 16 := by decide

/-- Two actual safe writes from this compiler seed, with the physical fresh
boundary and exact capacity; no claim about the third transition. -/
theorem physical_two_steps :
    let q := (row machine entry false).1
    let r := (row machine q true).1
    let finish := freshInter tail [true, true] 16
    (∃ t u, SafeRun (Stage32.program (N 1 1) (rulesOf machine))
      (Stage32.halt (N 1 1) (rulesOf machine)) t
      (interConfig (N 1 1) (number (entry : Number 1 1)) (rulesOf machine)
        (freshInter (compile machine [0]).seed [] 16))
      ⟨Stage1.marker (N 1 1) false, symbols (N 1 1) [true] ++
        state1 (N 1 1) (number q) false ++ symbols (N 1 1) (true :: tail) ++
        counters (N 1 1) 16⟩ ∧
      SafeRun (Stage32.program (N 1 1) (rulesOf machine))
        (Stage32.halt (N 1 1) (rulesOf machine)) u
        ⟨Stage1.marker (N 1 1) false, symbols (N 1 1) [true] ++
          state1 (N 1 1) (number q) false ++ symbols (N 1 1) (true :: tail) ++
          counters (N 1 1) 16⟩
        (interConfig (N 1 1) (number r) (rulesOf machine) finish)) ∧
    interValid finish ∧ PhysicalCapacityInvariant finish ∧ PhysicalFlagMemory finish ∧
    liveCount finish.counters = 16 ∧ physicalTapeCount finish = 15 := by
  have h := compiler_seed_two_one_writes machine [0] false true true true tail
    seed_exact first_not_final first_row second_row
  rw [capacity] at h
  simpa only [seed_exact, tail, List.length_cons, List.length_nil, Nat.reduceAdd] using h

end Pcp5Lean.Simulation.StructuralSeedExample
