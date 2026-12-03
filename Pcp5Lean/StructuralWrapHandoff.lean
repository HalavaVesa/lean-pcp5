import Pcp5Lean.StructuralPrefixProgress
import Pcp5Lean.SplitPhysical
import Pcp5Lean.StructuralWrapExample

/-! Literal counter-before-read writes and the subsequent even-prefix handoff.
The next read must still be physically after the state; an empty post segment
requires a different cut. All executions here use the original Stage32 table. -/
namespace Pcp5Lean.Simulation.StructuralWrapHandoff
open Pcp5Lean.Simulation Pcp5Lean.Simulation.Stage1 Pcp5Lean.Simulation.Stage2
open Pcp5Lean.Simulation.Stage3 Pcp5Lean.Simulation.Stage32
open Pcp5Lean.Simulation.StructuralFifo Pcp5Lean.Simulation.StructuralPrefixInvariant
open Section2StructuralNumbered Section2Halting

def prefixConfig {m k : ℕ} (H : HaltingMachine m k) (q : Number m k)
    (pre post : List Bool) (c : ℕ) : CyclicConfig (Stage32.program (N m k) (rulesOf H)) :=
  ⟨Stage1.marker (N m k) false, counters (N m k) c ++ symbols (N m k) pre ++
    state1 (N m k) (number q) false ++ symbols (N m k) post⟩

private theorem keys_symbols (xs : List Bool) : (initialKeys xs).map keySymbol = xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    change keySymbol (if b then 2 else 1) :: (initialKeys xs).map keySymbol = b :: xs
    rw [ih]
    cases b <;> rfl

private theorem nonfinal_number {m k : ℕ} (q : Number m k) (h : q ≠ final) :
    number q ≠ N m k := by
  intro he
  apply h
  apply number_injective
  simpa [N] using he

/-- A generated one-write at a good wrap reaches the exact counter-prefix cut. -/
theorem wrap_one {m k : ℕ} (H : HaltingMachine m k) (q : Number m k)
    (read a : Bool) (tail : List Bool) (c : ℕ)
    (good : Good ⟨q, [], read :: tail, c⟩) (nf : q ≠ final)
    (wr : (row H q read).2 = [a]) :
    next H (q, read :: tail) = some ((row H q read).1, tail ++ [a]) ∧
    (∃ t, SafeRun (Stage32.program (N m k) (rulesOf H))
      (Stage32.halt (N m k) (rulesOf H)) t
      (config H ⟨q, [], read :: tail, c⟩)
      (prefixConfig H (row H q read).1 [a] tail c)) := by
  let d := freshInter [] (read :: tail) c
  obtain ⟨e, he⟩ := good.2.1.2.2.2
  have pow : liveCount d.counters = 2 ^ e := by simpa [d, data, freshInter, liveCount] using he
  have hw : (rulesOf H (number q) read).write = .one a := by
    rw [(compiled_row H q read).2, wr]; rfl
  have run := physical_right_one_write (N m k) (number q) (rulesOf H) d e read a
    (initialKeys tail) (numbering q) (nonfinal_number q nf) good.1 good.2.1 pow rfl rfl hw
  refine ⟨by simp [Section2StructuralNumbered.next, nf, wr], ?_⟩
  simpa [config, data, d, freshInter, prefixConfig, keys_symbols, symbols,
    (compiled_row H q read).1, List.append_assoc] using run

/-- Slack two-write leaves the same exact prefix cut, with two written cells. -/
theorem wrap_two_slack {m k : ℕ} (H : HaltingMachine m k) (q : Number m k)
    (read a b : Bool) (tail : List Bool) (c : ℕ)
    (good : Good ⟨q, [], read :: tail, c⟩) (nf : q ≠ final)
    (wr : (row H q read).2 = [a,b]) (slack : (read :: tail).length < c) :
    next H (q, read :: tail) = some ((row H q read).1, tail ++ [a,b]) ∧
    (∃ t, SafeRun (Stage32.program (N m k) (rulesOf H))
      (Stage32.halt (N m k) (rulesOf H)) t
      (config H ⟨q, [], read :: tail, c⟩)
      (prefixConfig H (row H q read).1 [a,b] tail c)) := by
  let d := freshInter [] (read :: tail) c
  obtain ⟨e, he⟩ := good.2.1.2.2.2
  have pow : liveCount d.counters = 2 ^ e := by simpa [d, data, freshInter, liveCount] using he
  have hw : (rulesOf H (number q) read).write = .two a b := by
    rw [(compiled_row H q read).2, wr]; rfl
  have sl : physicalTapeCount d < d.counters.length := by
    simpa [d, freshInter, physicalTapeCount, initialKeys] using slack
  have run := physical_right_two_slack (N m k) (number q) (rulesOf H) d e read a b
    (initialKeys tail) (numbering q) (nonfinal_number q nf) good.1 good.2.1 good.2.2.1
    pow rfl rfl sl hw
  refine ⟨by simp [Section2StructuralNumbered.next, nf, wr], ?_⟩
  simpa [config, data, d, freshInter, prefixConfig, keys_symbols,
    (compiled_row H q read).1, List.append_assoc] using run

/-- The real even-prefix cut makes a one-write and returns to the state-first
invariant, provided the read occurs after the state. -/
theorem prefix_one {m k : ℕ} (H : HaltingMachine m k) (q : Number m k)
    (pre : List Bool) (read a : Bool) (tail : List Bool) (c : ℕ)
    (good : Good ⟨q, read :: tail, pre, c⟩) (nf : q ≠ final)
    (wr : (row H q read).2 = [a]) :
    next H (q, (read :: tail) ++ pre) = some ((row H q read).1, tail ++ pre ++ [a]) ∧
    (∃ t, SafeRun (Stage32.program (N m k) (rulesOf H))
      (Stage32.halt (N m k) (rulesOf H)) t (prefixConfig H q pre (read :: tail) c)
      (config H ⟨(row H q read).1, tail, pre ++ [a], c⟩)) ∧
    Good ⟨(row H q read).1, tail, pre ++ [a], c⟩ := by
  obtain ⟨e, he⟩ := good.2.1.2.2.2
  have even : c % 2 = 0 := by
    have ev := physical_capacity_even (data ⟨q, read :: tail, pre, c⟩) good.2.1 good.2.2.2.2
    simpa [data, freshInter] using ev
  have lo : (read :: tail).length + pre.length ≤ c := by
    simpa [data, physicalTapeCount, freshInter, initialKeys] using good.2.1.2.1
  have upper : c < 2 * ((read :: tail).length + pre.length) := by
    simpa [data, physicalTapeCount, freshInter, initialKeys] using good.2.1.2.2.1
  have hw : (rulesOf H (number q) read).write = .one a := by
    rw [(compiled_row H q read).2, wr]; rfl
  have h := split_fresh_one_write (N m k) (number q) c 0 e (rulesOf H) pre read a tail
    (numbering q) (nonfinal_number q nf) even (by decide) (by simpa using lo)
    (by simpa using upper) (by simpa [data, freshInter] using he) hw
  simp only [Nat.zero_add] at h
  refine ⟨by simp [Section2StructuralNumbered.next, nf, wr, List.append_assoc], ?_, ?_⟩
  · simpa [prefixConfig, config, data, counters, (compiled_row H q read).1] using h.1
  · refine ⟨h.2.1, h.2.2.1, h.2.2.2.1, ?_, ?_⟩
    · simpa [data] using h.2.2.2.2.1
    · have ht := h.2.2.2.2.2
      have old := good.2.2.2.2
      change 2 ≤ physicalTapeCount (freshInter (read :: tail) pre c) at old
      change 2 ≤ physicalTapeCount (freshInter tail (pre ++ [a]) c)
      omega

/-- Slack two-write from the literal prefix cut, with state-first closure. -/
theorem prefix_two_slack {m k : ℕ} (H : HaltingMachine m k) (q : Number m k)
    (pre : List Bool) (read a b : Bool) (tail : List Bool) (c : ℕ)
    (good : Good ⟨q, read :: tail, pre, c⟩) (nf : q ≠ final)
    (wr : (row H q read).2 = [a,b])
    (slack : (read :: tail).length + pre.length < c) :
    next H (q, (read :: tail) ++ pre) = some ((row H q read).1, tail ++ pre ++ [a,b]) ∧
    (∃ t, SafeRun (Stage32.program (N m k) (rulesOf H))
      (Stage32.halt (N m k) (rulesOf H)) t (prefixConfig H q pre (read :: tail) c)
      (config H ⟨(row H q read).1, tail, pre ++ [a,b], c⟩)) ∧
    Good ⟨(row H q read).1, tail, pre ++ [a,b], c⟩ := by
  obtain ⟨e, he⟩ := good.2.1.2.2.2
  have even : c % 2 = 0 := by
    have ev := physical_capacity_even (data ⟨q, read :: tail, pre, c⟩) good.2.1 good.2.2.2.2
    simpa [data, freshInter] using ev
  have upper : c < 2 * ((read :: tail).length + pre.length) := by
    simpa [data, physicalTapeCount, freshInter, initialKeys] using good.2.1.2.2.1
  have hw : (rulesOf H (number q) read).write = .two a b := by
    rw [(compiled_row H q read).2, wr]; rfl
  have h := split_fresh_two_slack (N m k) (number q) c 0 e (rulesOf H) pre read a b tail
    (numbering q) (nonfinal_number q nf) even (by decide) (by simpa using slack)
    (by simpa using upper) (by simpa [data, freshInter] using he) hw
  simp only [Nat.zero_add] at h
  refine ⟨by simp [Section2StructuralNumbered.next, nf, wr, List.append_assoc], ?_, ?_⟩
  · simpa [prefixConfig, config, data, counters, (compiled_row H q read).1] using h.1
  · refine ⟨h.2.1, h.2.2.1, h.2.2.2.1, ?_, ?_⟩
    · simpa [data] using h.2.2.2.2.1
    · have ht := h.2.2.2.2.2
      have old := good.2.2.2.2
      change 2 ≤ physicalTapeCount (freshInter (read :: tail) pre c) at old
      change 2 ≤ physicalTapeCount (freshInter tail (pre ++ [a,b]) c)
      omega

/-- Full two-write at an even-prefix cut returns with doubled live capacity. -/
theorem prefix_two_full {m k : ℕ} (H : HaltingMachine m k) (q : Number m k)
    (pre : List Bool) (read a b : Bool) (tail : List Bool) (c : ℕ)
    (good : Good ⟨q, read :: tail, pre, c⟩) (nf : q ≠ final)
    (wr : (row H q read).2 = [a,b])
    (full : (read :: tail).length + pre.length = c) :
    next H (q, (read :: tail) ++ pre) = some ((row H q read).1, tail ++ pre ++ [a,b]) ∧
    (∃ t, SafeRun (Stage32.program (N m k) (rulesOf H))
      (Stage32.halt (N m k) (rulesOf H)) t (prefixConfig H q pre (read :: tail) c)
      (config H ⟨(row H q read).1, tail, pre ++ [a,b], 2*c⟩)) ∧
    Good ⟨(row H q read).1, tail, pre ++ [a,b], 2*c⟩ := by
  obtain ⟨e, he⟩ := good.2.1.2.2.2
  have even : c % 2 = 0 := by
    have ev := physical_capacity_even (data ⟨q, read :: tail, pre, c⟩) good.2.1 good.2.2.2.2
    simpa [data, freshInter] using ev
  have hw : (rulesOf H (number q) read).write = .two a b := by
    rw [(compiled_row H q read).2, wr]; rfl
  have target : 1 ≤ (rulesOf H (number q) read).target ∧
      (rulesOf H (number q) read).target ≤ N m k := by
    rw [(compiled_row H q read).1]; exact numbering _
  have h := split_fresh_two_full (N m k) (number q) c 0 e (rulesOf H) pre read a b tail
    (numbering q) (nonfinal_number q nf) even (by decide) (by simpa using full)
    (by simpa [data, freshInter] using he) target hw
  simp only [Nat.zero_add] at h
  refine ⟨by simp [Section2StructuralNumbered.next, nf, wr, List.append_assoc], ?_, ?_⟩
  · simpa [prefixConfig, config, data, counters, (compiled_row H q read).1] using h.1
  · refine ⟨h.2.1, h.2.2.1, h.2.2.2.1, ?_, ?_⟩
    · simpa [data] using h.2.2.2.2.1
    · have ht := h.2.2.2.2.2
      have old := good.2.2.2.2
      change 2 ≤ physicalTapeCount (freshInter (read :: tail) pre c) at old
      change 2 ≤ physicalTapeCount (freshInter tail (pre ++ [a,b]) (2*c))
      simp [physicalTapeCount, freshInter, initialKeys]
      omega

/-- Rearranging fresh abstract segments preserves goodness when the physical
cell count is unchanged. This is only an invariant fact, not a FIFO rotation. -/
theorem good_resegment {m k : ℕ} (x : Layout m k) (q : Number m k)
    (left right : List Bool) (good : Good x)
    (same : left.length + right.length = x.left.length + x.right.length) :
    Good ⟨q, left, right, x.capacity⟩ := by
  have lo : x.left.length + x.right.length ≤ x.capacity := by
    simpa [data, physicalTapeCount, freshInter, initialKeys] using good.2.1.2.1
  have hi : x.capacity < 2 * (x.left.length + x.right.length) := by
    simpa [data, physicalTapeCount, freshInter, initialKeys] using good.2.1.2.2.1
  have power : ∃ e, x.capacity = 2 ^ e := by
    simpa [data, freshInter] using good.2.1.2.2.2
  have pos : 0 < x.capacity := by
    obtain ⟨e, he⟩ := power
    rw [he]; positivity
  have fresh := fresh_physical_capacity left right x.capacity pos (by omega) (by omega) power
  refine ⟨fresh.1, fresh.2.1, fresh_physical_flag _ _ _, fresh.2.2, ?_⟩
  have old := good.2.2.2.2
  simp only [data, physicalTapeCount, freshInter, initialKeys, List.length_map] at old ⊢
  omega

/-- One real wrap write followed by the next real prefix write, returning to
state-first form. Both generated rows and both exact physical cuts are shown. -/
theorem wrap_one_then_prefix_one {m k : ℕ} (H : HaltingMachine m k)
    (q : Number m k) (read a nextRead z : Bool) (tail : List Bool) (c : ℕ)
    (good : Good ⟨q, [], read :: nextRead :: tail, c⟩) (nf : q ≠ final)
    (wr : (row H q read).2 = [a]) (nf' : (row H q read).1 ≠ final)
    (wr' : (row H (row H q read).1 nextRead).2 = [z]) :
    (∃ t, SafeRun (Stage32.program (N m k) (rulesOf H))
      (Stage32.halt (N m k) (rulesOf H)) t
      (config H ⟨q, [], read :: nextRead :: tail, c⟩)
      (config H ⟨(row H (row H q read).1 nextRead).1, tail, [a,z], c⟩)) ∧
    Good ⟨(row H (row H q read).1 nextRead).1, tail, [a,z], c⟩ ∧
    run H 2 (q, read :: nextRead :: tail) =
      some ((row H (row H q read).1 nextRead).1, tail ++ [a,z]) := by
  have rotated : Good ⟨q, read :: nextRead :: tail, [], c⟩ :=
    good_resegment _ q _ _ good (by simp)
  have firstGood := (step_sound H (Step.one q read a (nextRead :: tail) [] c nf wr) rotated).2.2
  obtain ⟨firstNext, ⟨t, first⟩⟩ := wrap_one H q read a (nextRead :: tail) c good nf wr
  obtain ⟨secondNext, ⟨u, second⟩, finalGood⟩ :=
    prefix_one H (row H q read).1 [a] nextRead z tail c firstGood nf' wr'
  refine ⟨⟨t + u, ?_⟩, finalGood, ?_⟩
  · simpa using safe_append _ _ first second
  · simp only [run, firstNext, Option.bind_some]
    simpa [List.append_assoc] using secondNext

/-- All three generated successor cases at an even-prefix cut have the same
state-first target as the abstract prefix relation. -/
theorem prefix_step_sound {m k : ℕ} (H : HaltingMachine m k)
    (q : Number m k) (pre : List Bool) (read : Bool) (tail : List Bool) (c : ℕ)
    (y : Layout m k) (good : Good ⟨q, read :: tail, pre, c⟩)
    (step : Step H ⟨q, read :: tail, pre, c⟩ y) :
    (∃ t, SafeRun (Stage32.program (N m k) (rulesOf H))
      (Stage32.halt (N m k) (rulesOf H)) t
      (prefixConfig H q pre (read :: tail) c) (config H y)) ∧ Good y := by
  cases step with
  | one q read a tail pre c nf wr =>
    exact (prefix_one H q pre read a tail c good nf wr).2
  | slack q read a b tail pre c nf wr slack =>
    exact (prefix_two_slack H q pre read a b tail c good nf wr slack).2
  | full q read a b tail pre c nf wr full =>
    exact (prefix_two_full H q pre read a b tail c good nf wr full).2

/-- With a nonempty remaining post-state segment, either non-growing wrap
write followed by any lawful generated next row returns to the state-first
invariant. The hypotheses expose the actual capacity test for the wrap. -/
theorem wrap_to_prefix_step {m k : ℕ} (H : HaltingMachine m k)
    (q : Number m k) (read nextRead : Bool) (tail out : List Bool) (c : ℕ)
    (good : Good ⟨q, [], read :: nextRead :: tail, c⟩) (nf : q ≠ final)
    (wr : (row H q read).2 = out)
    (nongrowing : (∃ a, out = [a]) ∨
      ((∃ a b, out = [a,b]) ∧ (read :: nextRead :: tail).length < c))
    (y : Layout m k)
    (step : Step H ⟨(row H q read).1, nextRead :: tail, out, c⟩ y) :
    (∃ t, SafeRun (Stage32.program (N m k) (rulesOf H))
      (Stage32.halt (N m k) (rulesOf H)) t
      (config H ⟨q, [], read :: nextRead :: tail, c⟩) (config H y)) ∧ Good y ∧
    run H 2 (q, read :: nextRead :: tail) = some (y.state, y.left ++ y.right) := by
  have rotated : Good ⟨q, read :: nextRead :: tail, [], c⟩ :=
    good_resegment _ q _ _ good (by simp)
  have first : (∃ t, SafeRun (Stage32.program (N m k) (rulesOf H))
      (Stage32.halt (N m k) (rulesOf H)) t
      (config H ⟨q, [], read :: nextRead :: tail, c⟩)
      (prefixConfig H (row H q read).1 out (nextRead :: tail) c)) ∧
      Good ⟨(row H q read).1, nextRead :: tail, out, c⟩ ∧
      next H (q, read :: nextRead :: tail) =
        some ((row H q read).1, (nextRead :: tail) ++ out) := by
    rcases nongrowing with ⟨a, rfl⟩ | ⟨⟨a, b, rfl⟩, slack⟩
    · have h := wrap_one H q read a (nextRead :: tail) c good nf wr
      have hg := (step_sound H (Step.one q read a (nextRead :: tail) [] c nf wr) rotated).2.2
      exact ⟨h.2, by simpa using hg, h.1⟩
    · have h := wrap_two_slack H q read a b (nextRead :: tail) c good nf wr slack
      have hg := (step_sound H (Step.slack q read a b (nextRead :: tail) [] c nf wr
        (by simpa using slack)) rotated).2.2
      exact ⟨h.2, by simpa using hg, h.1⟩
  obtain ⟨⟨t, hfirst⟩, gf, next⟩ := first
  obtain ⟨⟨u, hsecond⟩, gy⟩ := prefix_step_sound H _ out nextRead tail c y gf step
  have next' := (step_sound H step gf).1
  refine ⟨⟨t + u, safe_append _ _ hfirst hsecond⟩, gy, ?_⟩
  simp only [run, next, Option.bind_some]
  simpa using next'

set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

/-- The existing compiled write-right-halt example really executes two more
numbered writes after the first wrap, ending in a good state-first cut. -/
theorem concrete_seed_two_beyond_wrap :
    ∃ y, Good y ∧
      (∃ t, SafeRun (Stage32.program (N 1 1) (rulesOf Section2StructuralExample.machine))
        (Stage32.halt (N 1 1) (rulesOf Section2StructuralExample.machine)) t
        (config Section2StructuralExample.machine
          (seedLayout Section2StructuralExample.machine [0]))
        (config Section2StructuralExample.machine y)) ∧
      run Section2StructuralExample.machine 17 (start Section2StructuralExample.machine [0]) =
        some (y.state, y.left ++ y.right) := by
  let H := Section2StructuralExample.machine
  let q := StructuralWrapExample.wrapState
  let tape := StructuralWrapExample.wrapTape
  have wr : (row H q true).2 = [false] := StructuralWrapExample.wrap_row
  have nf : q ≠ final := StructuralWrapExample.wrap_nonfinal
  have nf' : (row H q true).1 ≠ final := by decide
  have wr' : (row H (row H q true).1 true).2 = [false] := by decide
  obtain ⟨x, left, right, state, cap, _, good, ⟨t, reach⟩⟩ :=
    StructuralWrapExample.concrete_wrap_slack
  have gx : Good ⟨q, [], true :: true :: tape.drop 2, 16⟩ := by
    have eqx : x = ⟨q, [], true :: true :: tape.drop 2, 16⟩ := by
      cases x with
      | mk st l r c =>
        simp only at left right state cap
        subst st; subst l; subst r; subst c
        rfl
    simpa [eqx] using good
  obtain ⟨⟨u, more⟩, gy, numbered⟩ :=
    wrap_one_then_prefix_one H q true false true false (tape.drop 2) 16 gx nf wr nf' wr'
  let y : Layout 1 1 := ⟨(row H (row H q true).1 true).1, tape.drop 2, [false,false], 16⟩
  have rstart : config H x = config H ⟨q, [], true :: true :: tape.drop 2, 16⟩ := by
    cases x with
    | mk st l r c =>
      simp only at left right state cap
      subst st; subst l; subst r; subst c
      rfl
  refine ⟨y, gy, ⟨t + u, safe_append _ _ (rstart ▸ reach) more⟩, ?_⟩
  -- A direct kernel computation certifies the numbered endpoint independently.
  decide

end Pcp5Lean.Simulation.StructuralWrapHandoff
