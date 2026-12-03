import Pcp5Lean.StructuralDirectWrap
import Pcp5Lean.StructuralReachableCuts

/-! Direct repaired soundness for the earlier state-first and counter-prefix cuts. -/
namespace Pcp5Lean.Simulation.StructuralDirectEdges
open Pcp5Lean.Simulation Pcp5Lean.Simulation.Stage1 Pcp5Lean.Simulation.Stage2
open Pcp5Lean.Simulation.Stage3 Pcp5Lean.Simulation.Stage32
open Pcp5Lean.Simulation.StructuralFifo Pcp5Lean.Simulation.StructuralPrefixInvariant
open Pcp5Lean.Simulation.StructuralWrapHandoff Pcp5Lean.Simulation.StructuralReachableCuts
open Pcp5Lean.Simulation.DoublingRepair Section2StructuralNumbered Section2Halting

private theorem keys_symbols (xs : List Bool) : (initialKeys xs).map keySymbol = xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    change keySymbol (if b then 2 else 1) :: (initialKeys xs).map keySymbol = b :: xs
    rw [ih]
    cases b <;> rfl

private theorem nonfinal_number {m k : ℕ} (q : Number m k) (h : q ≠ final) :
    number q ≠ N m k := by
  intro he; apply h; apply number_injective; simpa [N] using he

/-- The ordinary state-first step executes directly, for every lawful write and
both physical capacity cases. -/
theorem ordinary_repaired {m k : ℕ} (H : HaltingMachine m k) {x y : Layout m k}
    (step : StructuralPrefixInvariant.Step H x y) (good : Good x) :
    ∃ t, 0 < t ∧ SafeRun (DoublingRepair.program (N m k) (rulesOf H)) (DoublingRepair.halt (N m k) (rulesOf H)) t
      ⟨(config H x).pc, (config H x).queue⟩ ⟨(config H y).pc, (config H y).queue⟩ := by
  cases step with
  | one q b a tail right c nf wr =>
    let d := freshInter (b :: tail) right c
    obtain ⟨e, he⟩ := good.2.1.2.2.2
    have power : liveCount d.counters = 2^e := by simpa [data, d, freshInter, liveCount] using he
    have hw : (rulesOf H (number q) b).write = .one a := by rw [(compiled_row H q b).2, wr]; rfl
    have h := physical_one_repaired (N m k) (number q) (rulesOf H) d e b a
      (initialKeys tail) (numbering q) (nonfinal_number q nf) good.1 good.2.1 power (by rfl) hw
    have dr : d.right.map keySymbol = right := by simpa [d, freshInter] using keys_symbols right
    have dc : d.counters.length = c := by simp [d, freshInter]
    rw [keys_symbols, dr, dc, (compiled_row H q b).1] at h
    simpa [repairedInterConfig, config, data, d] using h.1
  | slack q b a z tail right c nf wr sl =>
    let d := freshInter (b :: tail) right c
    obtain ⟨e, he⟩ := good.2.1.2.2.2
    have power : liveCount d.counters = 2^e := by simpa [data, d, freshInter, liveCount] using he
    have hw : (rulesOf H (number q) b).write = .two a z := by rw [(compiled_row H q b).2, wr]; rfl
    have slack : physicalTapeCount d < d.counters.length := by
      simpa [d, physicalTapeCount, freshInter, initialKeys] using sl
    have h := physical_two_slack_repaired (N m k) (number q) (rulesOf H) d e b a z
      (initialKeys tail) (numbering q) (nonfinal_number q nf) good.1 good.2.1 good.2.2.1
      power (by rfl) slack hw
    have dr : d.right.map keySymbol = right := by simpa [d, freshInter] using keys_symbols right
    have dc : d.counters.length = c := by simp [d, freshInter]
    rw [keys_symbols, dr, dc, (compiled_row H q b).1] at h
    simpa [repairedInterConfig, config, data, d] using h.1
  | full q b a z tail right c nf wr ful =>
    let d := freshInter (b :: tail) right c
    obtain ⟨e, he⟩ := good.2.1.2.2.2
    have power : liveCount d.counters = 2^e := by simpa [data, d, freshInter, liveCount] using he
    have hw : (rulesOf H (number q) b).write = .two a z := by rw [(compiled_row H q b).2, wr]; rfl
    have full : physicalTapeCount d = d.counters.length := by
      simpa [d, physicalTapeCount, freshInter, initialKeys] using ful
    have even : d.counters.length % 2 = 0 := physical_capacity_even d good.2.1 good.2.2.2.2
    have h := physical_two_full_repaired (N m k) (number q) (rulesOf H) d e b a z
      (initialKeys tail) (numbering q) (nonfinal_number q nf) good.1 good.2.1 good.2.2.1
      power (by rfl) full even (by rw [(compiled_row H q b).1]; exact numbering _) hw
    have dr : d.right.map keySymbol = right := by simpa [d, freshInter] using keys_symbols right
    have dc : d.counters.length = c := by simp [d, freshInter]
    rw [keys_symbols, dr, dc, (compiled_row H q b).1] at h
    simpa [repairedInterConfig, config, data, d] using h.1

/-- One-write and slack two-write at the literal counter-before-read wrap. -/
theorem wrap_one_repaired {m k : ℕ} (H : HaltingMachine m k) (q : Number m k)
    (read a : Bool) (tail : List Bool) (c : ℕ)
    (good : Good ⟨q, [], read :: tail, c⟩) (nf : q ≠ final)
    (wr : (row H q read).2 = [a]) :
    ∃ t, 0 < t ∧ SafeRun (DoublingRepair.program (N m k) (rulesOf H))
      (DoublingRepair.halt (N m k) (rulesOf H)) t
      ⟨(config H ⟨q, [], read :: tail, c⟩).pc, (config H ⟨q, [], read :: tail, c⟩).queue⟩
      ⟨(prefixConfig H (row H q read).1 [a] tail c).pc,
        (prefixConfig H (row H q read).1 [a] tail c).queue⟩ := by
  let d := freshInter [] (read :: tail) c
  obtain ⟨e, he⟩ := good.2.1.2.2.2
  have pow : liveCount d.counters = 2 ^ e := by simpa [d, data, freshInter, liveCount] using he
  have hw : (rulesOf H (number q) read).write = .one a := by rw [(compiled_row H q read).2, wr]; rfl
  have run := physical_right_one_repaired (N m k) (number q) (rulesOf H) d e read a
    (initialKeys tail) (numbering q) (nonfinal_number q nf) good.1 good.2.1 pow rfl rfl hw
  simpa [repairedInterConfig, config, data, d, freshInter, prefixConfig, keys_symbols, symbols,
    (compiled_row H q read).1, List.append_assoc] using run

theorem wrap_slack_repaired {m k : ℕ} (H : HaltingMachine m k) (q : Number m k)
    (read a b : Bool) (tail : List Bool) (c : ℕ)
    (good : Good ⟨q, [], read :: tail, c⟩) (nf : q ≠ final)
    (wr : (row H q read).2 = [a,b]) (slack : (read :: tail).length < c) :
    ∃ t, 0 < t ∧ SafeRun (DoublingRepair.program (N m k) (rulesOf H))
      (DoublingRepair.halt (N m k) (rulesOf H)) t
      ⟨(config H ⟨q, [], read :: tail, c⟩).pc, (config H ⟨q, [], read :: tail, c⟩).queue⟩
      ⟨(prefixConfig H (row H q read).1 [a,b] tail c).pc,
        (prefixConfig H (row H q read).1 [a,b] tail c).queue⟩ := by
  let d := freshInter [] (read :: tail) c
  obtain ⟨e, he⟩ := good.2.1.2.2.2
  have pow : liveCount d.counters = 2 ^ e := by simpa [d, data, freshInter, liveCount] using he
  have hw : (rulesOf H (number q) read).write = .two a b := by rw [(compiled_row H q read).2, wr]; rfl
  have sl : physicalTapeCount d < d.counters.length := by
    simpa [d, freshInter, physicalTapeCount, initialKeys] using slack
  have run := physical_right_slack_repaired (N m k) (number q) (rulesOf H) d e read a b
    (initialKeys tail) (numbering q) (nonfinal_number q nf) good.1 good.2.1 good.2.2.1
    pow rfl rfl sl hw
  simpa [repairedInterConfig, config, data, d, freshInter, prefixConfig, keys_symbols,
    (compiled_row H q read).1, List.append_assoc] using run

set_option maxHeartbeats 800000 in
/-- Every counter-prefix successor consumes its even front block physically,
then runs the ordinary successor in the repaired machine. -/
theorem counter_prefix_repaired {m k : ℕ} (H : HaltingMachine m k) (q : Number m k)
    (pre : List Bool) (read : Bool) (tail : List Bool) (c : ℕ) (y : Layout m k)
    (good : Good ⟨q, read :: tail, pre, c⟩)
    (step : StructuralPrefixInvariant.Step H ⟨q, read :: tail, pre, c⟩ y) :
    ∃ t, 0 < t ∧ SafeRun (DoublingRepair.program (N m k) (rulesOf H))
      (DoublingRepair.halt (N m k) (rulesOf H)) t
      ⟨(prefixConfig H q pre (read :: tail) c).pc,
        (prefixConfig H q pre (read :: tail) c).queue⟩
      ⟨(config H y).pc, (config H y).queue⟩ := by
  have nf : q ≠ final := by cases step <;> assumption
  obtain ⟨e, he⟩ := good.2.1.2.2.2
  have power : c = 2 ^ e := by simpa [data, freshInter] using he
  have even : c % 2 = 0 := by
    have ev := physical_capacity_even (data ⟨q, read :: tail, pre, c⟩) good.2.1 good.2.2.2.2
    simpa [data, freshInter] using ev
  have lo : (read :: tail).length + pre.length ≤ c := by
    simpa [data, physicalTapeCount, freshInter, initialKeys] using good.2.1.2.1
  have hi : c < 2 * ((read :: tail).length + pre.length) := by
    simpa [data, physicalTapeCount, freshInter, initialKeys] using good.2.1.2.2.1
  have handoff := split_fresh_handoff_repaired (N m k) (number q) c 0 e (rulesOf H)
    pre read tail (numbering q) (nonfinal_number q nf) even (by simp)
    (by simpa using lo) (by simpa using hi) (by simpa using power)
  obtain ⟨⟨t, first⟩, valid, inv, mem, ⟨ex, pow⟩, head, htail, hpre, len, tape⟩ := handoff
  cases step with
  | one q read a tail pre c nf wr =>
    have hw : (rulesOf H (number q) read).write = .one a := by rw [(compiled_row H q read).2, wr]; rfl
    have succ := physical_one_repaired (N m k) (number q) (rulesOf H)
      (interAdvance (freshInter (read :: tail) pre (0+c))) ex read a
      (markedKeys (initialKeys tail) true) (numbering q) (nonfinal_number q nf) valid inv pow head hw
    rw [htail, hpre, len, tape] at succ
    obtain ⟨u, hu, second⟩ := succ.1
    refine ⟨t+u, by omega, ?_⟩
    simpa [prefixConfig, repairedInterConfig, config, data, counters, (compiled_row H q read).1] using
      safe_append _ _ first second
  | slack q read a b tail pre c nf wr sl =>
    have hw : (rulesOf H (number q) read).write = .two a b := by rw [(compiled_row H q read).2, wr]; rfl
    have sl' : physicalTapeCount (interAdvance (freshInter (read :: tail) pre (0+c))) <
        (interAdvance (freshInter (read :: tail) pre (0+c))).counters.length := by
      rw [tape, len]; simpa using sl
    have succ := physical_two_slack_repaired (N m k) (number q) (rulesOf H)
      (interAdvance (freshInter (read :: tail) pre (0+c))) ex read a b
      (markedKeys (initialKeys tail) true) (numbering q) (nonfinal_number q nf) valid inv mem pow head sl' hw
    rw [htail, hpre, len, tape] at succ
    obtain ⟨u, hu, second⟩ := succ.1
    refine ⟨t+u, by omega, ?_⟩
    simpa [prefixConfig, repairedInterConfig, config, data, counters, (compiled_row H q read).1] using
      safe_append _ _ first second
  | full q read a b tail pre c nf wr ful =>
    have hw : (rulesOf H (number q) read).write = .two a b := by rw [(compiled_row H q read).2, wr]; rfl
    have eq : physicalTapeCount (interAdvance (freshInter (read :: tail) pre (0+c))) =
        (interAdvance (freshInter (read :: tail) pre (0+c))).counters.length := by
      rw [tape, len]; simpa using ful
    have ev : (interAdvance (freshInter (read :: tail) pre (0+c))).counters.length % 2 = 0 := by
      rw [len]; simpa using even
    have succ := physical_two_full_repaired (N m k) (number q) (rulesOf H)
      (interAdvance (freshInter (read :: tail) pre (0+c))) ex read a b
      (markedKeys (initialKeys tail) true) (numbering q) (nonfinal_number q nf) valid inv mem pow head eq ev
      (by rw [(compiled_row H q read).1]; exact numbering _) hw
    rw [htail, hpre, len, tape] at succ
    obtain ⟨u, hu, second⟩ := succ.1
    refine ⟨t+u, by omega, ?_⟩
    simpa [prefixConfig, repairedInterConfig, config, data, counters, (compiled_row H q read).1] using
      safe_append _ _ first second

/-- Every previously admitted old-layout edge is a real repaired execution,
without row-avoidance premises. -/
theorem old_cut_repaired {m k : ℕ} (H : HaltingMachine m k) {x y : Cut m k}
    (step : CutStep H x y) (valid : Valid x) :
    ∃ t, 0 < t ∧ SafeRun (DoublingRepair.program (N m k) (rulesOf H))
      (DoublingRepair.halt (N m k) (rulesOf H)) t
      ⟨(queueConfig H x).pc, (queueConfig H x).queue⟩
      ⟨(queueConfig H y).pc, (queueConfig H y).queue⟩ := by
  cases step with
  | ordinary step => exact ordinary_repaired H step valid
  | wrapOne q read a tail c nf wr => exact wrap_one_repaired H q read a tail c valid nf wr
  | wrapSlack q read a b tail c nf wr slack =>
    exact wrap_slack_repaired H q read a b tail c valid nf wr slack
  | fromPrefix q pre read tail c y step =>
    exact counter_prefix_repaired H q pre read tail c y valid.1 step

end Pcp5Lean.Simulation.StructuralDirectEdges
