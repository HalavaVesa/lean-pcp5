import Pcp5Lean.EvenCapacity
import Pcp5Lean.StructuralFifo

/-! Induction for the state-first, read-before-counter segment.  This is not
closure once the left tape segment is empty: that is a distinct physical cut. -/
namespace Pcp5Lean.Simulation.StructuralPrefixInvariant
open Pcp5Lean.Simulation Pcp5Lean.Simulation.Stage1 Pcp5Lean.Simulation.Stage2
open Pcp5Lean.Simulation.Stage3 Pcp5Lean.Simulation.Stage32
open Pcp5Lean.Simulation.StructuralFifo Section2StructuralNumbered Section2Halting

structure Layout (m k : ℕ) where
  state : Number m k
  left : List Bool
  right : List Bool
  capacity : ℕ

def data {m k : ℕ} (x : Layout m k) : InterData :=
  freshInter x.left x.right x.capacity

def config {m k : ℕ} (H : HaltingMachine m k) (x : Layout m k) :=
  interConfig (N m k) (number x.state) (rulesOf H) (data x)

def Good {m k : ℕ} (x : Layout m k) : Prop :=
  interValid (data x) ∧ PhysicalCapacityInvariant (data x) ∧
  PhysicalFlagMemory (data x) ∧ liveCount (data x).counters = x.capacity ∧
  2 ≤ physicalTapeCount (data x)

/-- The read lies strictly before the counter block. The successor layout is
selected by the compiler row and the actual full/slack capacity test. -/
inductive Step {m k : ℕ} (H : HaltingMachine m k) : Layout m k → Layout m k → Prop
  | one (q : Number m k) (b a : Bool) (tail right : List Bool) (c : ℕ)
      (nonfinal : q ≠ final) (write : (row H q b).2 = [a]) :
      Step H ⟨q, b :: tail, right, c⟩
        ⟨(row H q b).1, tail, right ++ [a], c⟩
  | slack (q : Number m k) (b a z : Bool) (tail right : List Bool) (c : ℕ)
      (nonfinal : q ≠ final) (write : (row H q b).2 = [a,z])
      (slack : (b :: tail).length + right.length < c) :
      Step H ⟨q, b :: tail, right, c⟩
        ⟨(row H q b).1, tail, right ++ [a,z], c⟩
  | full (q : Number m k) (b a z : Bool) (tail right : List Bool) (c : ℕ)
      (nonfinal : q ≠ final) (write : (row H q b).2 = [a,z])
      (full : (b :: tail).length + right.length = c) :
      Step H ⟨q, b :: tail, right, c⟩
        ⟨(row H q b).1, tail, right ++ [a,z], 2*c⟩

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

/-- Every allowed layout step is the actual numbered successor and is realized
by a safe run of the literal FIFO machine, preserving the invariant. -/
theorem step_sound {m k : ℕ} (H : HaltingMachine m k) {x y : Layout m k}
    (step : Step H x y) (good : Good x) :
    next H (x.state, x.left ++ x.right) = some (y.state, y.left ++ y.right) ∧
    (∃ t, SafeRun (Stage32.program (N m k) (rulesOf H))
      (Stage32.halt (N m k) (rulesOf H)) t (config H x) (config H y)) ∧ Good y := by
  cases step with
  | one q b a tail right c nf wr =>
    let d := freshInter (b :: tail) right c
    obtain ⟨valid, inv, mem, live, tape⟩ := good
    obtain ⟨e, he⟩ := inv.2.2.2
    have power : liveCount d.counters = 2^e := by simpa [data, d, freshInter, liveCount] using he
    have hw : (rulesOf H (number q) b).write = .one a := by
      rw [(compiled_row H q b).2, wr]; rfl
    have h := physical_one_write_successor_with_memory (N m k) (number q) (rulesOf H)
      d e b a (initialKeys tail) (numbering q) (nonfinal_number q nf)
      valid inv power (by rfl) hw
    have target := (compiled_row H q b).1
    have dr : d.right.map keySymbol = right := by simpa [d, freshInter] using keys_symbols right
    have dc : d.counters.length = c := by simp [d, freshInter]
    rw [keys_symbols, dr, dc, target] at h
    refine ⟨?_, ?_, ?_⟩
    · simp [Section2StructuralNumbered.next, nf, wr, List.append_assoc]
    · simpa [config, data, d] using h.1
    · refine ⟨h.2.1, h.2.2.1, h.2.2.2.1, ?_, ?_⟩
      · exact h.2.2.2.2.1
      · have eq := h.2.2.2.2.2
        change 2 ≤ physicalTapeCount d at tape
        change 2 ≤ physicalTapeCount (freshInter tail (right ++ [a]) c)
        omega
  | slack q b a z tail right c nf wr sl =>
    let d := freshInter (b :: tail) right c
    obtain ⟨valid, inv, mem, live, tape⟩ := good
    obtain ⟨e, he⟩ := inv.2.2.2
    have power : liveCount d.counters = 2^e := by simpa [data, d, freshInter, liveCount] using he
    have hw : (rulesOf H (number q) b).write = .two a z := by
      rw [(compiled_row H q b).2, wr]; rfl
    have slack : physicalTapeCount d < d.counters.length := by
      simpa [d, physicalTapeCount, freshInter, initialKeys] using sl
    have h := physical_two_write_slack (N m k) (number q) (rulesOf H) d e b a z
      (initialKeys tail) (numbering q) (nonfinal_number q nf) valid inv mem power
      (by rfl) slack hw
    have target := (compiled_row H q b).1
    have dr : d.right.map keySymbol = right := by simpa [d, freshInter] using keys_symbols right
    have dc : d.counters.length = c := by simp [d, freshInter]
    rw [keys_symbols, dr, dc, target] at h
    refine ⟨?_, ?_, ?_⟩
    · simp [Section2StructuralNumbered.next, nf, wr, List.append_assoc]
    · simpa [config, data, d] using h.1
    · refine ⟨h.2.1, h.2.2.1, h.2.2.2.1, ?_, ?_⟩
      · exact h.2.2.2.2.1
      · have := h.2.2.2.2.2
        change 2 ≤ physicalTapeCount d at tape
        change 2 ≤ physicalTapeCount (freshInter tail (right ++ [a,z]) c)
        omega
  | full q b a z tail right c nf wr full =>
    let d := freshInter (b :: tail) right c
    obtain ⟨valid, inv, mem, live, tape⟩ := good
    obtain ⟨e, he⟩ := inv.2.2.2
    have power : liveCount d.counters = 2^e := by simpa [data, d, freshInter, liveCount] using he
    have hw : (rulesOf H (number q) b).write = .two a z := by
      rw [(compiled_row H q b).2, wr]; rfl
    have ful : physicalTapeCount d = d.counters.length := by
      simpa [d, physicalTapeCount, freshInter, initialKeys] using full
    have ht : 1 ≤ (rulesOf H (number q) b).target ∧
        (rulesOf H (number q) b).target ≤ N m k := by
      rw [(compiled_row H q b).1]; exact numbering _
    have h := physical_two_write_full_ge_two (N m k) (number q) (rulesOf H) d e b a z
      (initialKeys tail) (numbering q) (nonfinal_number q nf) valid inv mem power
      (by rfl) ful tape ht hw
    have target := (compiled_row H q b).1
    have dr : d.right.map keySymbol = right := by simpa [d, freshInter] using keys_symbols right
    have dc : d.counters.length = c := by simp [d, freshInter]
    rw [keys_symbols, dr, dc, target] at h
    refine ⟨?_, ?_, ?_⟩
    · simp [Section2StructuralNumbered.next, nf, wr, List.append_assoc]
    · simpa [config, data, d] using h.1
    · refine ⟨h.2.1, h.2.2.1, h.2.2.2.1, ?_, ?_⟩
      · exact h.2.2.2.2.1
      · have := h.2.2.2.2.2
        change 2 ≤ physicalTapeCount d at tape
        change 2 ≤ physicalTapeCount (freshInter tail (right ++ [a,z]) (2*c))
        omega

/-- At every good nonfinal cut with a read before the counter block, the
compiler's lawful row and the capacity bound select one of the three steps. -/
theorem step_exists {m k : ℕ} (H : HaltingMachine m k) (x : Layout m k)
    (good : Good x) (nf : x.state ≠ final) (hasRead : x.left ≠ []) :
    ∃ y, Step H x y := by
  rcases x with ⟨q, left, right, c⟩
  cases left with
  | nil => exact (hasRead rfl).elim
  | cons b tail =>
    have lawful := row_lawful H q b
    cases wr : (row H q b).2 with
    | nil => simp [wr] at lawful
    | cons a rest =>
      cases rest with
      | nil => exact ⟨_, Step.one q b a tail right c nf wr⟩
      | cons z rest =>
        cases rest with
        | nil =>
          have lo := good.2.1.2.1
          have bound : (b :: tail).length + right.length ≤ c := by
            simpa [data, physicalTapeCount, freshInter, initialKeys] using lo
          by_cases slack : (b :: tail).length + right.length < c
          · exact ⟨_, Step.slack q b a z tail right c nf wr slack⟩
          · exact ⟨_, Step.full q b a z tail right c nf wr (by omega)⟩
        | cons w rest => simp [wr] at lawful

/-- Iterated read-before-counter successors; no promise is made that this
relation can continue when the left segment is exhausted. -/
inductive Steps {m k : ℕ} (H : HaltingMachine m k) : ℕ → Layout m k → Layout m k → Prop
  | zero (x : Layout m k) : Steps H 0 x x
  | cons {n : ℕ} {x y z : Layout m k} : Step H x y → Steps H n y z →
      Steps H (n + 1) x z

/-- Every finite admitted prefix is a composed actual safe FIFO execution, and
also exactly the same finite execution of the numbered compiler machine. -/
theorem steps_sound {m k : ℕ} (H : HaltingMachine m k) {n : ℕ} {x y : Layout m k}
    (steps : Steps H n x y) (good : Good x) :
    run H n (x.state, x.left ++ x.right) = some (y.state, y.left ++ y.right) ∧
    (∃ t, SafeRun (Stage32.program (N m k) (rulesOf H))
      (Stage32.halt (N m k) (rulesOf H)) t (config H x) (config H y)) ∧ Good y := by
  induction steps with
  | zero x => exact ⟨rfl, ⟨0, SafeRun.zero _⟩, good⟩
  | @cons n x y z first rest ih =>
    obtain ⟨hn, ⟨t, ht⟩, gy⟩ := step_sound H first good
    obtain ⟨hr, ⟨u, hu⟩, gz⟩ := ih gy
    refine ⟨?_, ⟨t + u, safe_append _ _ ht hu⟩, gz⟩
    simp [run, hn, hr]

/-- Initialization uses the literal compiled seed and its least counter capacity. -/
def seedLayout {m k : ℕ} (H : HaltingMachine m k) (input : List (Fin (k + 1))) : Layout m k :=
  ⟨entry, (compile H input).seed, [], initialCapacity (compile H input).seed⟩

theorem seed_good {m k : ℕ} (H : HaltingMachine m k) (input : List (Fin (k + 1))) :
    Good (seedLayout H input) := by
  have seed := structural_seed_physical_capacity H input
  refine ⟨seed.2.1, seed.2.2.1, fresh_physical_flag _ _ _, seed.2.2.2.1, ?_⟩
  simpa [seedLayout, data, physicalTapeCount, freshInter, initialKeys] using
    CompilerCapacity.compiler_seed_length H input

/-- This invariant is genuinely initialized by `compile H input`, and its
inductively admitted cuts are reached by composed physical FIFO successors. -/
theorem seed_steps_sound {m k : ℕ} (H : HaltingMachine m k)
    (input : List (Fin (k + 1))) {n : ℕ} {y : Layout m k}
    (steps : Steps H n (seedLayout H input) y) :
    run H n (start H input) = some (y.state, y.left ++ y.right) ∧
    (∃ t, SafeRun (Stage32.program (N m k) (rulesOf H))
      (Stage32.halt (N m k) (rulesOf H)) t (config H (seedLayout H input)) (config H y)) ∧
    Good y := by
  have h := steps_sound H steps (seed_good H input)
  simpa [seedLayout, start, compile] using h

end Pcp5Lean.Simulation.StructuralPrefixInvariant
