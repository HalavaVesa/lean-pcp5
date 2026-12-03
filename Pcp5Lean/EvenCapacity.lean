import Pcp5Lean.PhysicalCapacity
import Pcp5Lean.CompilerCapacity

/-! At a maintained physical cut with at least two tape cells, the power of
 two counter block is even. This discharges the doubling sweep's parity
 hypothesis; it does not establish that arbitrary rotated cuts are maintained. -/
namespace Pcp5Lean.Simulation.Stage32
open Pcp5Lean.Simulation Pcp5Lean.Simulation.Stage1 Pcp5Lean.Simulation.Stage2
open Pcp5Lean.Simulation.Stage3

theorem physical_capacity_even (d : InterData) (inv : PhysicalCapacityInvariant d)
    (tape : 2 ≤ physicalTapeCount d) : d.counters.length % 2 = 0 := by
  obtain ⟨n, hn⟩ := inv.2.2.2
  have hge : 2 ≤ d.counters.length := le_trans tape inv.2.1
  cases n with
  | zero => simp at hn; omega
  | succ n =>
    rw [hn, pow_succ]
    simp

/-- The full-capacity two-write closure needs no extra parity premise for
physical tapes of length at least two. Its output is the actual next cut. -/
theorem physical_two_write_full_ge_two (N i : ℕ) (rules : Rules) (d : InterData)
    (exponent : ℕ) (read a b : Bool) (tail : List ℕ)
    (hi : 1 ≤ i ∧ i ≤ N) (hn : i ≠ N) (valid : interValid d)
    (inv : PhysicalCapacityInvariant d) (mem : PhysicalFlagMemory d)
    (power : liveCount d.counters = 2 ^ exponent)
    (head : d.left = (if read then 2 else 1) :: tail)
    (full : physicalTapeCount d = d.counters.length)
    (tape : 2 ≤ physicalTapeCount d)
    (ht : 1 ≤ (rules i read).target ∧ (rules i read).target ≤ N)
    (hw : (rules i read).write = .two a b) :
    let next := freshInter (tail.map keySymbol) (d.right.map keySymbol ++ [a,b])
      (2 * d.counters.length)
    (∃ time, SafeRun (program N rules) (halt N rules) time
      (interConfig N i rules d) (interConfig N (rules i read).target rules next)) ∧
    interValid next ∧ PhysicalCapacityInvariant next ∧ PhysicalFlagMemory next ∧
      liveCount next.counters = 2 * d.counters.length ∧
      physicalTapeCount next = physicalTapeCount d + 1 :=
  physical_two_write_full N i rules d exponent read a b tail hi hn valid inv mem power
    head full (physical_capacity_even d inv tape) ht hw

#print axioms physical_capacity_even
#print axioms physical_two_write_full_ge_two
end Pcp5Lean.Simulation.Stage32
