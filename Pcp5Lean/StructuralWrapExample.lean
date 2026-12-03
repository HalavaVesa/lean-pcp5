import Pcp5Lean.StructuralPrefixProgress
import Pcp5Lean.Section2StructuralExample
import Pcp5Lean.SplitPhysical

/-! Kernel-checked compiler-generated first wrap for the write-right-halt source.
This establishes a counter-before-read cut, not a full-growth D cut. -/
namespace Pcp5Lean.Simulation.StructuralWrapExample
open Pcp5Lean.Simulation Pcp5Lean.Simulation.Stage1 Pcp5Lean.Simulation.Stage2
open Pcp5Lean.Simulation.Stage3 Pcp5Lean.Simulation.Stage32
open Pcp5Lean.Simulation.StructuralFifo Pcp5Lean.Simulation.StructuralPrefixInvariant
open Section2StructuralNumbered Section2StructuralExample

set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

def wrapTape : List Bool := [true, true, false, false, false, false, false, false,
  false, true, false, false, false, true, false]

def wrapState : Number 1 1 := ⟨17100, by decide⟩

theorem seed_length : (compile machine [0]).seed.length = 15 := by decide

theorem numbered_at_wrap : run machine 15 (start machine [0]) = some (wrapState, wrapTape) := by
  decide

theorem wrap_row : (row machine wrapState true).2 = [false] := by decide

theorem wrap_nonfinal : wrapState ≠ final := by decide

/-- After the literal seed's first 15 generated FIFO successors, the state and
next read are known, all counters precede that read, and the following selected
one-write is also an actual safe FIFO run. -/
theorem concrete_wrap_and_write :
    ∃ y, y.left = [] ∧ y.right = wrapTape ∧ y.state = wrapState ∧ Good y ∧
      (∃ t, SafeRun (Stage32.program (N 1 1) (rulesOf machine))
        (Stage32.halt (N 1 1) (rulesOf machine)) t
        (config machine (seedLayout machine [0])) (config machine y)) ∧
      (∃ u, SafeRun (Stage32.program (N 1 1) (rulesOf machine))
        (Stage32.halt (N 1 1) (rulesOf machine)) u (config machine y)
        ⟨Stage1.marker (N 1 1) false, counters (N 1 1) y.capacity ++
          symbol (N 1 1) false ++ state1 (N 1 1) (number (row machine wrapState true).1) false ++
          symbols (N 1 1) (wrapTape.tail)⟩) := by
  have run' : run machine 15 ((seedLayout machine [0]).state,
      (seedLayout machine [0]).left ++ (seedLayout machine [0]).right) =
      some (wrapState, wrapTape) := by
    simpa [seedLayout, start, compile] using numbered_at_wrap
  obtain ⟨y, steps, eq⟩ := steps_exist_of_run machine 15 (seedLayout machine [0])
    (wrapState, wrapTape) (seed_good machine [0]) (by simp [seedLayout, seed_length]) run'
  have empty : y.left = [] := by
    have hl := steps_left_length steps
    have hz : y.left.length = 0 := by simpa [seedLayout, seed_length] using hl
    simpa using hz
  have state : y.state = wrapState := congrArg Prod.fst eq
  have tape : y.right = wrapTape := by
    have ht := congrArg Prod.snd eq
    simpa [empty] using ht
  have sound := seed_steps_sound machine [0] steps
  have good := sound.2.2
  let d := data y
  obtain ⟨e, he⟩ := good.2.1.2.2.2
  have pow : liveCount d.counters = 2 ^ e := by
    have len : d.counters.length = y.capacity := by simp [d, data, freshInter]
    exact good.2.2.2.1.trans (len.symm.trans he)
  have head : d.right = (if true then 2 else 1) :: initialKeys wrapTape.tail := by
    simp [d, data, freshInter, tape, wrapTape, initialKeys]
  have left : d.left = [] := by simp [d, data, freshInter, empty, initialKeys]
  have hw : (rulesOf machine (number y.state) true).write = .one false := by
    rw [state, (compiled_row machine wrapState true).2, wrap_row]
    rfl
  have nf : number y.state ≠ N 1 1 := by
    rw [state]
    intro h
    apply wrap_nonfinal
    apply number_injective
    simpa [N] using h
  obtain ⟨u, run⟩ := physical_right_one_write (N 1 1) (number y.state) (rulesOf machine)
    d e true false (initialKeys wrapTape.tail) (numbering y.state) nf good.1 good.2.1
    pow left head hw
  have syms : (initialKeys wrapTape.tail).map keySymbol = wrapTape.tail := by
    decide
  refine ⟨y, empty, tape, state, good, sound.2.1, u, ?_⟩
  simpa [config, d, data, freshInter, state, (compiled_row machine wrapState true).1,
    syms] using run

/-- The first wrap of this compiled execution is slack: fifteen tape cells
and the least power-of-two capacity sixteen. In particular it is not the
full-capacity precondition for counter-before-D growth. -/
theorem concrete_wrap_slack :
    ∃ y, y.left = [] ∧ y.right = wrapTape ∧ y.state = wrapState ∧
      y.capacity = 16 ∧ physicalTapeCount (data y) = 15 ∧ Good y ∧
      (∃ t, SafeRun (Stage32.program (N 1 1) (rulesOf machine))
        (Stage32.halt (N 1 1) (rulesOf machine)) t
        (config machine (seedLayout machine [0])) (config machine y)) := by
  obtain ⟨y, left, right, state, good, reached, _⟩ := concrete_wrap_and_write
  have tape : physicalTapeCount (data y) = 15 := by
    simp [data, physicalTapeCount, freshInter, initialKeys, left, right, wrapTape]
  have least := physicalCapacity_exact_least (data y) good.2.1
  have cap : y.capacity = 16 := by
    have dc : (data y).counters.length = y.capacity := by simp [data, freshInter]
    rw [dc, tape] at least
    have hcalc : initialCapacity (List.replicate 15 false) = 16 := by decide
    exact least.trans hcalc
  exact ⟨y, left, right, state, cap, tape, good, reached⟩

end Pcp5Lean.Simulation.StructuralWrapExample
