import Pcp5Lean.RepairedResidual

/-! Actual firing followed by legal safe consumption of the entire old residual.
This does not assert safety of subsequently appended material. -/
namespace Pcp5Lean.Simulation.RepairedResidualCompletion
open Pcp5Lean.Simulation Pcp5Lean.Simulation.Stage1 Pcp5Lean.Simulation.Stage2
open Pcp5Lean.Simulation.Stage3 Pcp5Lean.Simulation.Stage32
open Pcp5Lean.Simulation.DoublingRepair Pcp5Lean.Simulation.StructuralPrefixInvariant
open Pcp5Lean.Simulation.StructuralFifo
open Pcp5Lean.Simulation.RepairedReachableCuts Pcp5Lean.Simulation.RepairedResidual
open Section2StructuralNumbered Section2Halting

/-- Source termination produces the first actual firing and a legal safe run
consuming all of the old residual queue after that firing. The endpoint may
still fire; no claim about appended output beyond this interval is made. -/
theorem source_halt_firing_and_residual_consumed {m k : ℕ} (H : HaltingMachine m k)
    (input : List (Fin (k + 1)))
    (h : ∃ n d, Section2TerminalReachability.sourceRun H n
      (Section2Initialization.ordinaryStart H.machine input) = some d ∧
      Section2Halting.sourceNext H d = none) :
    let P := DoublingRepair.program (N m k) (rulesOf H)
    let halt := DoublingRepair.halt (N m k) (rulesOf H)
    ∃ t r d, SafeRun P halt t
      (configOf H (.old (.stateFirst (seedLayout H input)))) ⟨halt, true :: r⟩ ∧
      Fires P halt ⟨halt, true :: r⟩ ∧
      CyclicStep P ⟨halt, true :: r⟩ ⟨advancePC P halt, r ++ P.appendant halt⟩ ∧
      SafeRun P halt r.length ⟨advancePC P halt, r ++ P.appendant halt⟩ d := by
  dsimp only
  obtain ⟨t, r, first, safe⟩ := source_halt_with_safe_residual H input h
  obtain ⟨d, run⟩ := cyclic_run_exists_through_prefix
    (DoublingRepair.program (N m k) (rulesOf H))
    ⟨advancePC (DoublingRepair.program (N m k) (rulesOf H))
      (DoublingRepair.halt (N m k) (rulesOf H)),
      r ++ (DoublingRepair.program (N m k) (rulesOf H)).appendant
        (DoublingRepair.halt (N m k) (rulesOf H))⟩ r.length (by simp)
  refine ⟨t, r, d, first, ⟨rfl, r, rfl⟩, ?_, safe_of_prefix _ _ run safe⟩
  exact firing_step_leaves_residual _ _ _

end Pcp5Lean.Simulation.RepairedResidualCompletion
