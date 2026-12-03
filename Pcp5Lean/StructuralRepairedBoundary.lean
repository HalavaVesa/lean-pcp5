import Pcp5Lean.StructuralRepairComposition
import Pcp5Lean.StructuralReachabilityProgress
import Pcp5Lean.RotatedPhysical

/-! The literal output of the repaired full-wrap sweep is tape-prefix, not
state-first. The physical executions below keep the avoidance hypotheses explicit. -/
namespace Pcp5Lean.Simulation.StructuralRepairedBoundary
open Pcp5Lean.Simulation Pcp5Lean.Simulation.Stage1 Pcp5Lean.Simulation.Stage2
open Pcp5Lean.Simulation.Stage3 Pcp5Lean.Simulation.Stage32
open Pcp5Lean.Simulation.StructuralFifo Pcp5Lean.Simulation.StructuralPrefixInvariant
open Pcp5Lean.Simulation.StructuralWrapHandoff
open Pcp5Lean.Simulation.StructuralRepairComposition
open Pcp5Lean.Simulation.DoublingRepair Section2StructuralNumbered Section2Halting

/-- Literal tape-prefix cut. The unread tape follows the state; the written
prefix occurs before it. No queue rotation is asserted. -/
def tapePrefixConfig {m k : ℕ} (H : HaltingMachine m k) (x : Layout m k) :
    CyclicConfig (DoublingRepair.program (N m k) (rulesOf H)) :=
  ⟨Stage1.marker (N m k) false, symbols (N m k) x.right ++
    state1 (N m k) (number x.state) false ++ symbols (N m k) x.left ++
    counters (N m k) x.capacity⟩

/-- The repaired full wrap reaches a good tape-prefix boundary and implements
exactly the generated numbered step, conditional on the actual pre-D trace
avoiding firing either changed row. -/
theorem full_wrap_boundary_if_avoids {m k : ℕ} (H : HaltingMachine m k)
    (q : Number m k) (read a b : Bool) (tail : List Bool) (c : ℕ)
    (good : Good ⟨q, [], read :: tail, c⟩) (nf : q ≠ final)
    (full : (read :: tail).length = c) (wr : (row H q read).2 = [a,b])
    (avoid : ∀ t, ∀ d,
      SafeRun (Stage32.program (N m k) (rulesOf H))
        (Stage32.halt (N m k) (rulesOf H)) t
        (config H ⟨q, [], read :: tail, c⟩) d →
      d.queue = counters (N m k) c ++ doubleMarker (N m k) ++
        symbols (N m k) [a,b] ++ state1 (N m k) (number (row H q read).1) false ++
        symbols (N m k) tail →
      ∀ j < t, ∀ s, CyclicRun (Stage32.program (N m k) (rulesOf H)) j
        (config H ⟨q, [], read :: tail, c⟩) s →
        (s.pc.val = 45 ∨ s.pc.val = 46) → ¬ ∃ xs, s.queue = true :: xs) :
    let y : Layout m k := ⟨(row H q read).1, tail, [a,b], 2*c⟩
    Good y ∧ tail ≠ [] ∧
    next H (q, read :: tail) = some (y.state, y.left ++ y.right) ∧
    ∃ t, SafeRun (DoublingRepair.program (N m k) (rulesOf H))
      (DoublingRepair.halt (N m k) (rulesOf H)) t
      ⟨(config H ⟨q, [], read :: tail, c⟩).pc,
        (config H ⟨q, [], read :: tail, c⟩).queue⟩ (tapePrefixConfig H y) := by
  dsimp only
  have old : Good ⟨q, read :: tail, [], c⟩ :=
    good_resegment _ q _ _ good (by simp)
  have nextGood := (step_sound H (Step.full q read a b tail [] c nf wr
    (by simpa using full)) old).2.2
  have tailne : tail ≠ [] := by
    intro eq
    have ht := good.2.2.2.2
    simp [data, physicalTapeCount, freshInter, initialKeys, eq] at ht
  refine ⟨by simpa using nextGood, tailne, ?_, ?_⟩
  · simp [Section2StructuralNumbered.next, nf, wr]
  · obtain ⟨t, run⟩ := full_right_repair_if_avoids H q read a b tail c good nf full wr avoid
    exact ⟨t, by simpa [tapePrefixConfig, List.append_assoc] using run⟩

/-- A one-write from a nonempty tape-prefix cut executes the literal first
pass and returns to the usual state-first layout. Transfer is conditional on
the actual original trace avoiding changed firings. -/
theorem tape_prefix_one_if_avoids {m k : ℕ} (H : HaltingMachine m k)
    (q : Number m k) (pre : List Bool) (read a : Bool) (tail : List Bool) (c : ℕ)
    (good : Good ⟨q, read :: tail, pre, c⟩) (nf : q ≠ final)
    (wr : (row H q read).2 = [a])
    (avoid : ∀ t,
      SafeRun (Stage32.program (N m k) (rulesOf H))
        (Stage32.halt (N m k) (rulesOf H)) t
        ⟨Stage1.marker (N m k) false, symbols (N m k) pre ++
          state1 (N m k) (number q) false ++ symbols (N m k) (read :: tail) ++
          counters (N m k) c⟩ (config H ⟨(row H q read).1, tail, pre ++ [a], c⟩) →
      ∀ j < t, ∀ s, CyclicRun (Stage32.program (N m k) (rulesOf H)) j
        ⟨Stage1.marker (N m k) false, symbols (N m k) pre ++
          state1 (N m k) (number q) false ++ symbols (N m k) (read :: tail) ++
          counters (N m k) c⟩ s →
        (s.pc.val = 45 ∨ s.pc.val = 46) → ¬ ∃ xs, s.queue = true :: xs) :
    let y : Layout m k := ⟨(row H q read).1, tail, pre ++ [a], c⟩
    Good y ∧ next H (q, (read :: tail) ++ pre) = some (y.state, y.left ++ y.right) ∧
    ∃ t, SafeRun (DoublingRepair.program (N m k) (rulesOf H))
      (DoublingRepair.halt (N m k) (rulesOf H)) t
      (tapePrefixConfig H ⟨q, read :: tail, pre, c⟩)
      ⟨(config H y).pc, (config H y).queue⟩ := by
  dsimp only
  obtain ⟨e, he⟩ := good.2.1.2.2.2
  have power : c = 2 ^ e := by simpa [data, freshInter] using he
  have even : c % 2 = 0 := by
    have ev := physical_capacity_even (data ⟨q, read :: tail, pre, c⟩)
      good.2.1 good.2.2.2.2
    simpa [data, freshInter] using ev
  have lo : (read :: tail).length + pre.length ≤ c := by
    simpa [data, physicalTapeCount, freshInter, initialKeys] using good.2.1.2.1
  have hi : c < 2 * ((read :: tail).length + pre.length) := by
    simpa [data, physicalTapeCount, freshInter, initialKeys] using good.2.1.2.2.1
  have nf' : number q ≠ N m k := by
    intro h; apply nf; apply number_injective; simpa [N] using h
  have hw : (rulesOf H (number q) read).write = .one a := by
    rw [(compiled_row H q read).2, wr]; rfl
  have h := tape_prefix_physical_one_write (N m k) (number q) c e (rulesOf H)
    pre read a tail (numbering q) nf' lo hi power even hw
  obtain ⟨t, original⟩ := h.1
  have original' : SafeRun (Stage32.program (N m k) (rulesOf H))
      (Stage32.halt (N m k) (rulesOf H)) t
      ⟨Stage1.marker (N m k) false, symbols (N m k) pre ++
        state1 (N m k) (number q) false ++ symbols (N m k) (read :: tail) ++
        counters (N m k) c⟩ (config H ⟨(row H q read).1, tail, pre ++ [a], c⟩) := by
    simpa [config, data, (compiled_row H q read).1] using original
  have transferred := transfer_avoiding_changed_rows (N m k) (rulesOf H) original'
    (avoid t original')
  have result := step_sound H (Step.one q read a tail pre c nf wr) good
  exact ⟨result.2.2, result.1, t, by simpa [tapePrefixConfig] using transferred⟩

end Pcp5Lean.Simulation.StructuralRepairedBoundary
