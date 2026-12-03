import Pcp5Lean.StructuralPrefixInvariant
import Pcp5Lean.RepairTransfer
import Pcp5Lean.GeneralDoublingRepair

/-! Conditional composition of the real counter-before-read phase and repaired
D sweep. Avoidance of changed rows in the earlier phase is explicit. -/
namespace Pcp5Lean.Simulation.StructuralRepairComposition
open Pcp5Lean.Simulation Pcp5Lean.Simulation.Stage1 Pcp5Lean.Simulation.Stage2
open Pcp5Lean.Simulation.Stage3 Pcp5Lean.Simulation.Stage32
open Pcp5Lean.Simulation.StructuralFifo Pcp5Lean.Simulation.StructuralPrefixInvariant
open Pcp5Lean.Simulation.DoublingRepair Section2StructuralNumbered Section2Halting

/-- Conditional composition at any compiler-generated state-first full cut
with the read after the counter block. The earlier literal Stage 1/2/3 run
must avoid firing the two changed rows; no claim of that avoidance is hidden. -/
theorem full_right_repair_if_avoids {m k : ℕ} (H : HaltingMachine m k)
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
    ∃ time, SafeRun (DoublingRepair.program (N m k) (rulesOf H))
      (DoublingRepair.halt (N m k) (rulesOf H)) time
      ⟨(config H ⟨q, [], read :: tail, c⟩).pc,
        (config H ⟨q, [], read :: tail, c⟩).queue⟩
      ⟨Stage1.marker (N m k) false, symbols (N m k) [a,b] ++
        state1 (N m k) (number (row H q read).1) false ++ symbols (N m k) tail ++
        counters (N m k) (2*c)⟩ := by
  let d := freshInter [] (read :: tail) c
  have len : d.counters.length = c := by simp [d, freshInter]
  have pow : ∃ e, liveCount d.counters = 2 ^ e := by
    obtain ⟨e, he⟩ := good.2.1.2.2.2
    exact ⟨e, good.2.2.2.1.trans (len.symm.trans he)⟩
  obtain ⟨e, pow⟩ := pow
  have nf' : number q ≠ N m k := by
    intro h
    apply nf
    apply number_injective
    simpa [N] using h
  have hw : (rulesOf H (number q) read).write = .two a b := by
    rw [(compiled_row H q read).2, wr]; rfl
  have ful : physicalTapeCount d = d.counters.length := by
    simpa [d, physicalTapeCount, freshInter, initialKeys] using full
  obtain ⟨t, original⟩ := physical_right_two_full_to_D (N m k) (number q) (rulesOf H)
    d e read a b (initialKeys tail) (numbering q) nf' good.1 good.2.1 good.2.2.1
    pow (by rfl) (by rfl) ful hw
  have syms (xs : List Bool) : (initialKeys xs).map keySymbol = xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      change keySymbol (if x then 2 else 1) :: (initialKeys xs).map keySymbol = x :: xs
      rw [ih]
      cases x <;> rfl
  have target := (compiled_row H q read).1
  rw [len, syms tail, target] at original
  have original' : SafeRun (Stage32.program (N m k) (rulesOf H))
      (Stage32.halt (N m k) (rulesOf H)) t (config H ⟨q, [], read :: tail, c⟩)
      ⟨Stage1.marker (N m k) false, counters (N m k) c ++ doubleMarker (N m k) ++
        symbols (N m k) [a,b] ++ state1 (N m k) (number (row H q read).1) false ++
        symbols (N m k) tail⟩ := by
    simpa [config, data, d] using original
  have transferred := transfer_avoiding_changed_rows (N m k) (rulesOf H) original'
    (avoid t _ original' rfl)
  have even : c % 2 = 0 := by
    have ev := physical_capacity_even d good.2.1 good.2.2.2.2
    simpa [len] using ev
  obtain ⟨half, hh⟩ : ∃ half, c = 2 * half := by
    exact ⟨c / 2, by omega⟩
  obtain ⟨u, sweep⟩ := repaired_even_counters_before_D (N m k)
    (number (row H q read).1) half (rulesOf H) [a,b] tail (numbering _)
  rw [← hh] at sweep
  exact ⟨t + u, safe_append _ _ transferred sweep⟩

end Pcp5Lean.Simulation.StructuralRepairComposition
