import Pcp5Lean.StructuralRepairedBoundary
import Pcp5Lean.SplitPhysical

/-! Literal tape-prefix two-write handoffs. Transfer remains conditional on
avoidance in the *whole* original trace, including its D sweep. -/
namespace Pcp5Lean.Simulation.StructuralRepairedTwoWrites
open Pcp5Lean.Simulation Pcp5Lean.Simulation.Stage1 Pcp5Lean.Simulation.Stage2
open Pcp5Lean.Simulation.Stage3 Pcp5Lean.Simulation.Stage32
open Pcp5Lean.Simulation.StructuralFifo Pcp5Lean.Simulation.StructuralPrefixInvariant
open Pcp5Lean.Simulation.StructuralRepairedBoundary
open Pcp5Lean.Simulation.DoublingRepair Section2StructuralNumbered Section2Halting

def PrefixTwoAvoid {m k : ℕ} (H : HaltingMachine m k) (q : Number m k)
    (pre : List Bool) (read a b : Bool) (tail : List Bool) (c out : ℕ) : Prop :=
  ∀ t, SafeRun (Stage32.program (N m k) (rulesOf H))
    (Stage32.halt (N m k) (rulesOf H)) t
    ⟨Stage1.marker (N m k) false, symbols (N m k) pre ++
      state1 (N m k) (number q) false ++ symbols (N m k) (read :: tail) ++
      counters (N m k) c⟩ (config H ⟨(row H q read).1, tail, pre ++ [a,b], out⟩) →
    ∀ j < t, ∀ s, CyclicRun (Stage32.program (N m k) (rulesOf H)) j
      ⟨Stage1.marker (N m k) false, symbols (N m k) pre ++
        state1 (N m k) (number q) false ++ symbols (N m k) (read :: tail) ++
        counters (N m k) c⟩ s →
      (s.pc.val = 45 ∨ s.pc.val = 46) → ¬ ∃ xs, s.queue = true :: xs

/-- Both capacity cases start with an actual even split handoff. This theorem
uses the original full sweep, so even the full case retains the strong
whole-trace avoidance premise; it is not a repaired D-sweep theorem. -/
theorem tape_prefix_two_if_avoids {m k : ℕ} (H : HaltingMachine m k)
    (q : Number m k) (pre : List Bool) (read a b : Bool) (tail : List Bool) (c : ℕ)
    (good : Good ⟨q, read :: tail, pre, c⟩) (nf : q ≠ final)
    (wr : (row H q read).2 = [a,b])
    (avoid : PrefixTwoAvoid H q pre read a b tail c
      (if (read :: tail).length + pre.length < c then c else 2*c)) :
    let out := if (read :: tail).length + pre.length < c then c else 2*c
    let y : Layout m k := ⟨(row H q read).1, tail, pre ++ [a,b], out⟩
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
  have hw : (rulesOf H (number q) read).write = .two a b := by
    rw [(compiled_row H q read).2, wr]; rfl
  by_cases slack : (read :: tail).length + pre.length < c
  · simp only [slack, ↓reduceIte] at avoid ⊢
    have h := split_fresh_two_slack (N m k) (number q) 0 c e (rulesOf H)
      pre read a b tail (numbering q) nf' (by simp) even
      (by simpa using slack) (by simpa using hi) (by simpa using power) hw
    obtain ⟨t, original⟩ := h.1
    have original' : SafeRun (Stage32.program (N m k) (rulesOf H))
        (Stage32.halt (N m k) (rulesOf H)) t
        ⟨Stage1.marker (N m k) false, symbols (N m k) pre ++
          state1 (N m k) (number q) false ++ symbols (N m k) (read :: tail) ++
          counters (N m k) c⟩ (config H ⟨(row H q read).1, tail, pre ++ [a,b], c⟩) := by
      simpa [config, data, (compiled_row H q read).1, counters] using original
    have result := step_sound H (Step.slack q read a b tail pre c nf wr slack) good
    exact ⟨result.2.2, result.1, t, by simpa [tapePrefixConfig] using
      (transfer_avoiding_changed_rows _ _ original' (avoid t original'))⟩
  · simp only [slack, ↓reduceIte] at avoid ⊢
    have full : (read :: tail).length + pre.length = c := by omega
    have h := split_fresh_two_full (N m k) (number q) 0 c e (rulesOf H)
      pre read a b tail (numbering q) nf' (by simp) even
      (by simpa using full) (by simpa using power)
      (by rw [(compiled_row H q read).1]; exact numbering _) hw
    obtain ⟨t, original⟩ := h.1
    have original' : SafeRun (Stage32.program (N m k) (rulesOf H))
        (Stage32.halt (N m k) (rulesOf H)) t
        ⟨Stage1.marker (N m k) false, symbols (N m k) pre ++
          state1 (N m k) (number q) false ++ symbols (N m k) (read :: tail) ++
          counters (N m k) c⟩ (config H ⟨(row H q read).1, tail, pre ++ [a,b], 2*c⟩) := by
      simpa [config, data, (compiled_row H q read).1, counters] using original
    have result := step_sound H (Step.full q read a b tail pre c nf wr full) good
    exact ⟨result.2.2, result.1, t, by simpa [tapePrefixConfig] using
      (transfer_avoiding_changed_rows _ _ original' (avoid t original'))⟩

end Pcp5Lean.Simulation.StructuralRepairedTwoWrites
