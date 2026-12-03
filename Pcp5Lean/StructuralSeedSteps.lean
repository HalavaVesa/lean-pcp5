import Pcp5Lean.StructuralFifo
import Pcp5Lean.RotatedPhysical
import Pcp5Lean.CompilerCapacity

/-! Actual initial physical steps from the compiler seed, for any source whose
first two selected rows are one-bit writes. No arbitrary-cut preservation is
claimed. -/
namespace Pcp5Lean.Simulation.StructuralSeedSteps
open Pcp5Lean.Simulation Pcp5Lean.Simulation.Stage1 Pcp5Lean.Simulation.Stage2
open Pcp5Lean.Simulation.Stage3 Pcp5Lean.Simulation.Stage32
open Pcp5Lean.Simulation.StructuralFifo Section2StructuralNumbered Section2Halting

/-- Two consecutive selected one-bit generated rows run from the actual seed,
keeping the physical FIFO cut and establishing the fresh invariant. -/
theorem compiler_seed_two_one_writes {m k : ℕ} (H : HaltingMachine m k)
    (input : List (Fin (k + 1))) (x y a b : Bool) (tail : List Bool)
    (seed : (compile H input).seed = x :: y :: tail)
    (notfinal : (row H entry x).1 ≠ final)
    (write1 : ((compile H input).table entry x).2 = [a])
    (write2 : ((compile H input).table (row H entry x).1 y).2 = [b]) :
    let n := initialCapacity (compile H input).seed
    let q := (row H entry x).1
    let r := (row H q y).1
    let finish := freshInter tail [a,b] n
    (∃ t u, SafeRun (Stage32.program (N m k) (rulesOf H))
      (Stage32.halt (N m k) (rulesOf H)) t
      (interConfig (N m k) (number (entry : Number m k)) (rulesOf H)
        (freshInter (compile H input).seed [] n))
      ⟨Stage1.marker (N m k) false, symbols (N m k) [a] ++
        state1 (N m k) (number q) false ++ symbols (N m k) (y :: tail) ++
        counters (N m k) n⟩ ∧
      SafeRun (Stage32.program (N m k) (rulesOf H))
        (Stage32.halt (N m k) (rulesOf H)) u
        ⟨Stage1.marker (N m k) false, symbols (N m k) [a] ++
          state1 (N m k) (number q) false ++ symbols (N m k) (y :: tail) ++
          counters (N m k) n⟩
        (interConfig (N m k) (number r) (rulesOf H) finish)) ∧
    interValid finish ∧ PhysicalCapacityInvariant finish ∧ PhysicalFlagMemory finish ∧
    liveCount finish.counters = n ∧ physicalTapeCount finish = (compile H input).seed.length := by
  dsimp only
  have hne : number (entry : Number m k) ≠ N m k := by
    intro h
    apply (entry_ne_final (m := m) (k := k))
    apply number_injective
    simpa [N] using h
  have hnf : number (row H entry x).1 ≠ N m k := by
    intro h
    apply notfinal
    apply number_injective
    simpa [N] using h
  have w1 : (rulesOf H (number (entry : Number m k)) x).write = .one a := by
    rw [(compiled_row H entry x).2]
    change (row H entry x).2 = [a] at write1
    rw [write1]; rfl
  have w2 : (rulesOf H (number (row H entry x).1) y).write = .one b := by
    rw [(compiled_row H (row H entry x).1 y).2]
    change (row H (row H entry x).1 y).2 = [b] at write2
    rw [write2]; rfl
  have target1 : (rulesOf H (number (entry : Number m k)) x).target =
      number (row H entry x).1 := (compiled_row H entry x).1
  have target2 : (rulesOf H (number (row H entry x).1) y).target =
      number (row H (row H entry x).1 y).1 := (compiled_row H (row H entry x).1 y).1
  have ht : 1 ≤ (rulesOf H (number (entry : Number m k)) x).target ∧
      (rulesOf H (number (entry : Number m k)) x).target ≤ N m k := by
    rw [target1]; exact numbering _
  have htne : (rulesOf H (number (entry : Number m k)) x).target ≠ N m k := by
    rw [target1]; exact hnf
  have w2' : (rulesOf H (rulesOf H (number (entry : Number m k)) x).target y).write = .one b := by
    rw [target1]; exact w2
  have run := initialized_two_one_writes (N m k) (number (entry : Number m k))
    (rulesOf H) x y a b tail (numbering entry) hne ht htne w1 w2'
  rw [target1, target2] at run
  rw [seed]
  exact run

end Pcp5Lean.Simulation.StructuralSeedSteps
