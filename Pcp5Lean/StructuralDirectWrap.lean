import Pcp5Lean.StructuralRepairedBoundary
import Pcp5Lean.RepairInterleaved

/-! The full counter-before-read wrap, with the earlier marking and write
phases executed directly in the repaired program. -/
namespace Pcp5Lean.Simulation.StructuralDirectWrap
open Pcp5Lean.Simulation Pcp5Lean.Simulation.Stage1 Pcp5Lean.Simulation.Stage2
open Pcp5Lean.Simulation.Stage3 Pcp5Lean.Simulation.Stage32
open Pcp5Lean.Simulation.StructuralFifo Pcp5Lean.Simulation.StructuralPrefixInvariant
open Pcp5Lean.Simulation.StructuralRepairedBoundary
open Pcp5Lean.Simulation.StructuralWrapHandoff
open Pcp5Lean.Simulation.DoublingRepair Section2StructuralNumbered Section2Halting

/-- Full wrap reaches the literal tape-prefix successor without any
row-avoidance assumption, by direct repaired pre-D and repaired D executions. -/
theorem full_wrap_boundary {m k : ℕ} (H : HaltingMachine m k)
    (q : Number m k) (read a b : Bool) (tail : List Bool) (c : ℕ)
    (good : Good ⟨q, [], read :: tail, c⟩) (nf : q ≠ final)
    (full : (read :: tail).length = c) (wr : (row H q read).2 = [a,b]) :
    let y : Layout m k := ⟨(row H q read).1, tail, [a,b], 2*c⟩
    Good y ∧ tail ≠ [] ∧
    next H (q, read :: tail) = some (y.state, y.left ++ y.right) ∧
    ∃ t, 0 < t ∧ SafeRun (DoublingRepair.program (N m k) (rulesOf H))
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
  · let d := freshInter [] (read :: tail) c
    have len : d.counters.length = c := by simp [d, freshInter]
    obtain ⟨e, he⟩ := good.2.1.2.2.2
    have pow : liveCount d.counters = 2 ^ e := by
      simpa [d, freshInter, liveCount, data] using he
    have nf' : number q ≠ N m k := by
      intro h; apply nf; apply number_injective; simpa [N] using h
    have hw : (rulesOf H (number q) read).write = .two a b := by
      rw [(compiled_row H q read).2, wr]; rfl
    have ful : physicalTapeCount d = d.counters.length := by
      simpa [d, physicalTapeCount, freshInter, initialKeys] using full
    obtain ⟨t, ht, first⟩ := physical_right_two_full_to_D_repaired (N m k) (number q)
      (rulesOf H) d e read a b (initialKeys tail) (numbering q) nf' good.1 good.2.1
      good.2.2.1 pow (by rfl) (by rfl) ful hw
    have syms (xs : List Bool) : (initialKeys xs).map keySymbol = xs := by
      induction xs with
      | nil => rfl
      | cons x xs ih =>
        change keySymbol (if x then 2 else 1) :: (initialKeys xs).map keySymbol = x :: xs
        rw [ih]
        cases x <;> rfl
    rw [len, syms tail, (compiled_row H q read).1] at first
    have even : c % 2 = 0 := by
      have ev := physical_capacity_even d good.2.1 good.2.2.2.2
      simpa [len] using ev
    obtain ⟨half, hh⟩ : ∃ half, c = 2 * half := ⟨c / 2, by omega⟩
    obtain ⟨u, sweep⟩ := repaired_even_counters_before_D (N m k)
      (number (row H q read).1) half (rulesOf H) [a,b] tail (numbering _)
    rw [← hh] at sweep
    refine ⟨t + u, by omega, ?_⟩
    have joined := safe_append _ _ first sweep
    simpa [repairedInterConfig, config, data, d, tapePrefixConfig, List.append_assoc] using joined

set_option maxHeartbeats 800000 in
/-- Both tape-prefix two-write successors execute directly in the repaired
program; the full case traverses the interleaved D pass physically. -/
theorem tape_prefix_two {m k : ℕ} (H : HaltingMachine m k)
    (q : Number m k) (pre : List Bool) (read a b : Bool) (tail : List Bool) (c : ℕ)
    (good : Good ⟨q, read :: tail, pre, c⟩) (nf : q ≠ final)
    (wr : (row H q read).2 = [a,b]) :
    let out := if (read :: tail).length + pre.length < c then c else 2*c
    let y : Layout m k := ⟨(row H q read).1, tail, pre ++ [a,b], out⟩
    Good y ∧ next H (q, (read :: tail) ++ pre) = some (y.state, y.left ++ y.right) ∧
    ∃ t, 0 < t ∧ SafeRun (DoublingRepair.program (N m k) (rulesOf H))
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
  have hw : (rulesOf H (number q) read).write = .two a b := by
    rw [(compiled_row H q read).2, wr]; rfl
  have handoff := tape_prefix_handoff_repaired (N m k) (number q) c e (rulesOf H)
    pre read tail (numbering q) nf' lo hi power even
  obtain ⟨⟨t, first⟩, valid, inv, mem, ⟨ex, pow⟩, head, htail, hpre, len, tape⟩ := handoff
  by_cases slack : (read :: tail).length + pre.length < c
  · simp only [slack, ↓reduceIte]
    have sl : physicalTapeCount (interAdvance (freshInter (read :: tail) pre c)) <
        (interAdvance (freshInter (read :: tail) pre c)).counters.length := by rw [tape, len]; exact slack
    have succ := physical_two_slack_repaired (N m k) (number q) (rulesOf H)
      (interAdvance (freshInter (read :: tail) pre c)) ex read a b
      (markedKeys (initialKeys tail) true) (numbering q) nf' valid inv mem pow head sl hw
    rw [htail, hpre, len, tape] at succ
    obtain ⟨u, hu, second⟩ := succ.1
    have result := step_sound H (Step.slack q read a b tail pre c nf wr slack) good
    refine ⟨result.2.2, result.1, t+u, by omega, ?_⟩
    simpa [tapePrefixConfig, repairedInterConfig, config, data, (compiled_row H q read).1] using
      safe_append _ _ first second
  · simp only [slack, ↓reduceIte]
    have full : (read :: tail).length + pre.length = c := by omega
    have eq : physicalTapeCount (interAdvance (freshInter (read :: tail) pre c)) =
        (interAdvance (freshInter (read :: tail) pre c)).counters.length := by rw [tape, len]; exact full
    have ev : (interAdvance (freshInter (read :: tail) pre c)).counters.length % 2 = 0 := by
      rw [len]; exact even
    have succ := physical_two_full_repaired (N m k) (number q) (rulesOf H)
      (interAdvance (freshInter (read :: tail) pre c)) ex read a b
      (markedKeys (initialKeys tail) true) (numbering q) nf' valid inv mem pow head eq ev
      (by rw [(compiled_row H q read).1]; exact numbering _) hw
    rw [htail, hpre, len, tape] at succ
    obtain ⟨u, hu, second⟩ := succ.1
    have result := step_sound H (Step.full q read a b tail pre c nf wr full) good
    refine ⟨result.2.2, result.1, t+u, by omega, ?_⟩
    simpa [tapePrefixConfig, repairedInterConfig, config, data, (compiled_row H q read).1] using
      safe_append _ _ first second

/-- One-write at a tape-prefix cut, with no trace-transfer premise. -/
theorem tape_prefix_one {m k : ℕ} (H : HaltingMachine m k)
    (q : Number m k) (pre : List Bool) (read a : Bool) (tail : List Bool) (c : ℕ)
    (good : Good ⟨q, read :: tail, pre, c⟩) (nf : q ≠ final)
    (wr : (row H q read).2 = [a]) :
    let y : Layout m k := ⟨(row H q read).1, tail, pre ++ [a], c⟩
    Good y ∧ next H (q, (read :: tail) ++ pre) = some (y.state, y.left ++ y.right) ∧
    ∃ t, 0 < t ∧ SafeRun (DoublingRepair.program (N m k) (rulesOf H))
      (DoublingRepair.halt (N m k) (rulesOf H)) t
      (tapePrefixConfig H ⟨q, read :: tail, pre, c⟩)
      ⟨(config H y).pc, (config H y).queue⟩ := by
  dsimp only
  obtain ⟨e, he⟩ := good.2.1.2.2.2
  have power : c = 2 ^ e := by simpa [data, freshInter] using he
  have even : c % 2 = 0 := by
    have ev := physical_capacity_even (data ⟨q, read :: tail, pre, c⟩) good.2.1 good.2.2.2.2
    simpa [data, freshInter] using ev
  have lo : (read :: tail).length + pre.length ≤ c := by
    simpa [data, physicalTapeCount, freshInter, initialKeys] using good.2.1.2.1
  have hi : c < 2 * ((read :: tail).length + pre.length) := by
    simpa [data, physicalTapeCount, freshInter, initialKeys] using good.2.1.2.2.1
  have nf' : number q ≠ N m k := by
    intro h; apply nf; apply number_injective; simpa [N] using h
  have hw : (rulesOf H (number q) read).write = .one a := by
    rw [(compiled_row H q read).2, wr]; rfl
  have handoff := tape_prefix_handoff_repaired (N m k) (number q) c e (rulesOf H)
    pre read tail (numbering q) nf' lo hi power even
  obtain ⟨⟨t, first⟩, valid, inv, mem, ⟨ex, pow⟩, head, htail, hpre, len, tape⟩ := handoff
  have succ := physical_one_repaired (N m k) (number q) (rulesOf H)
    (interAdvance (freshInter (read :: tail) pre c)) ex read a
    (markedKeys (initialKeys tail) true) (numbering q) nf' valid inv pow head hw
  rw [htail, hpre, len, tape] at succ
  obtain ⟨u, hu, second⟩ := succ.1
  have result := step_sound H (Step.one q read a tail pre c nf wr) good
  refine ⟨result.2.2, result.1, t+u, by omega, ?_⟩
  simpa [tapePrefixConfig, repairedInterConfig, config, data, (compiled_row H q read).1] using
    safe_append _ _ first second

end Pcp5Lean.Simulation.StructuralDirectWrap
