import Pcp5Lean.RepairedTimeBridge

/-! Conditional reduction of physical-time divergence to a local property of
actual FIFO edges. This file does not assume that distinct abstract cuts have
distinct physical encodings. -/
namespace Pcp5Lean.Simulation.RepairedPositiveEdges
open Pcp5Lean.Simulation Pcp5Lean.Simulation.Stage1 Pcp5Lean.Simulation.Stage2
open Pcp5Lean.Simulation.Stage3 Pcp5Lean.Simulation.Stage32
open Pcp5Lean.Simulation.DoublingRepair Pcp5Lean.Simulation.StructuralFifo
open Pcp5Lean.Simulation.StructuralPrefixInvariant Pcp5Lean.Simulation.RepairedReachableCuts
open Pcp5Lean.Simulation.RepairedTimeBridge
open Section2StructuralNumbered Section2Halting

/-- Every admitted edge has an actual safe physical implementation of strictly
positive length. This is a local property of the compiled queue, not a claim
that numbered configurations are distinct. -/
def PositiveEdges {m k : ℕ} (H : HaltingMachine m k) : Prop :=
  ∀ {x y : Cut m k}, Valid x → Step H x y →
    ∃ t, 0 < t ∧ SafeRun (DoublingRepair.program (N m k) (rulesOf H))
      (DoublingRepair.halt (N m k) (rulesOf H)) t (configOf H x) (configOf H y)

/-- All admitted repaired edges have genuinely positive physical length. -/
theorem positive_edges {m k : ℕ} (H : HaltingMachine m k) : PositiveEdges H := by
  intro x y valid edge
  exact (step_sound_positive H edge valid).2.2

theorem reachable_long_run {m k : ℕ} (H : HaltingMachine m k)
    (input : List (Fin (k + 1))) (positive : PositiveEdges H)
    {n : ℕ} {x : Cut m k} (reach : Reachable H input n x) :
    ∃ t, n ≤ t ∧ SafeRun (DoublingRepair.program (N m k) (rulesOf H))
      (DoublingRepair.halt (N m k) (rulesOf H)) t
      (configOf H (.old (.stateFirst (seedLayout H input)))) (configOf H x) := by
  induction reach with
  | seed => exact ⟨0, by omega, SafeRun.zero _⟩
  | @next n x y reach edge ih =>
    obtain ⟨t, ht, first⟩ := ih
    obtain ⟨u, hu, last⟩ := positive (reachable_sound H input reach).1 edge
    exact ⟨t + u, by omega, safe_append _ _ first last⟩

/-- The stronger local edge obligation suffices to discharge the global
physical-time obligation for any nonhalting source. -/
theorem positive_edges_imply_time_unbounded {m k : ℕ} (H : HaltingMachine m k)
    (input : List (Fin (k + 1))) (positive : PositiveEdges H) :
    NonhaltingTimeUnbounded H input := by
  intro source B
  have all := (compiler_correct H input).2.2.2.mp source
  obtain ⟨target, hr⟩ := all (B + 1)
  obtain ⟨x, reach, _⟩ := reachable_of_numbered H input (B + 1) target hr
  obtain ⟨t, ht, physical⟩ := reachable_long_run H input positive reach
  exact ⟨B + 1, x, t, by omega, reach, physical⟩

/-- A nonhalting source forces arbitrarily long actual physical runs. -/
theorem nonhalting_time_unbounded {m k : ℕ} (H : HaltingMachine m k)
    (input : List (Fin (k + 1))) : NonhaltingTimeUnbounded H input :=
  positive_edges_imply_time_unbounded H input (positive_edges H)

/-- Exact source halting converse for actual repaired FIFO firing. -/
theorem source_halts_iff_actual_firing {m k : ℕ} (H : HaltingMachine m k)
    (input : List (Fin (k + 1))) :
    (∃ n d, Section2TerminalReachability.sourceRun H n
      (Section2Initialization.ordinaryStart H.machine input) = some d ∧
      Section2Halting.sourceNext H d = none) ↔
    (∃ t d, CyclicRun (DoublingRepair.program (N m k) (rulesOf H)) t
      (configOf H (.old (.stateFirst (seedLayout H input)))) d ∧
      Fires (DoublingRepair.program (N m k) (rulesOf H))
        (DoublingRepair.halt (N m k) (rulesOf H)) d) :=
  source_halts_iff_actual_firing_if_time_unbounded H input (nonhalting_time_unbounded H input)

/-- A nonhalting source gives legal safe execution at every physical time,
and no actual finite prefix fires the reserved instruction. -/
theorem source_nonhalting_physical_progress {m k : ℕ} (H : HaltingMachine m k)
    (input : List (Fin (k + 1)))
    (source : ∀ n, ∃ d, Section2TerminalReachability.sourceRun H n
      (Section2Initialization.ordinaryStart H.machine input) = some d) :
    let P := DoublingRepair.program (N m k) (rulesOf H)
    let h := DoublingRepair.halt (N m k) (rulesOf H)
    let seed := configOf H (.old (.stateFirst (seedLayout H input)))
    (∀ j, ∃ d, SafeRun P h j seed d) ∧
      (∀ j d, CyclicRun P j seed d → ¬ Fires P h d) := by
  dsimp only
  apply unbounded_safe_runs
  intro B
  obtain ⟨n, x, t, ht, reach, safe⟩ := nonhalting_time_unbounded H input source B
  exact ⟨t, configOf H x, ht, safe⟩

end Pcp5Lean.Simulation.RepairedPositiveEdges
