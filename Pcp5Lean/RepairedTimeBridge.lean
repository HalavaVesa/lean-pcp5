import Pcp5Lean.RepairedResidualCompletion

/-! A deliberately conditional bridge: physical-time divergence must be proved
separately for the actual repaired FIFO runs. -/
namespace Pcp5Lean.Simulation.RepairedTimeBridge
open Pcp5Lean.Simulation Pcp5Lean.Simulation.Stage1 Pcp5Lean.Simulation.Stage2
open Pcp5Lean.Simulation.Stage3 Pcp5Lean.Simulation.Stage32
open Pcp5Lean.Simulation.DoublingRepair Pcp5Lean.Simulation.StructuralFifo
open Pcp5Lean.Simulation.StructuralPrefixInvariant Pcp5Lean.Simulation.RepairedReachableCuts
open Pcp5Lean.Simulation.RepairedHalting
open Section2StructuralNumbered Section2Halting

/-- Extract a genuinely legal prefix, not merely a bound on the end time. -/
theorem safe_run_truncate (P : CyclicProgram) (h : Fin P.period) {n : ℕ}
    {a b : CyclicConfig P} (run : SafeRun P h n a b) (j : ℕ) (hj : j ≤ n) :
    ∃ d, SafeRun P h j a d := by
  induction run generalizing j with
  | zero =>
    have heq : j = 0 := by omega
    subst j
    exact ⟨_, SafeRun.zero _⟩
  | @cons n a c b hs st run ih =>
    cases j with
    | zero => exact ⟨a, SafeRun.zero a⟩
    | succ j =>
      obtain ⟨d, pref⟩ := ih j (by omega)
      exact ⟨d, SafeRun.cons hs st pref⟩

/-- Arbitrarily long safe witnesses imply legal progress at every physical time
and exclude a firing at every actual prefix, by determinism. -/
theorem unbounded_safe_runs (P : CyclicProgram) (h : Fin P.period) (seed : CyclicConfig P)
    (runs : ∀ B, ∃ t d, B < t ∧ SafeRun P h t seed d) :
    (∀ j, ∃ d, SafeRun P h j seed d) ∧
    (∀ j d, CyclicRun P j seed d → ¬ Fires P h d) := by
  constructor
  · intro j
    obtain ⟨t, d, ht, run⟩ := runs j
    exact safe_run_truncate P h run j (by omega)
  · intro j d pref
    obtain ⟨t, e, ht, run⟩ := runs j
    exact safe_prefix_no_firing P h run j ht d pref

/-- The remaining physical-time obligation: numbered nonhalting cuts must be
reached at arbitrarily large *actual cyclic-step* times. -/
def NonhaltingTimeUnbounded {m k : ℕ} (H : HaltingMachine m k)
    (input : List (Fin (k + 1))) : Prop :=
  (∀ n, ∃ d, Section2TerminalReachability.sourceRun H n
    (Section2Initialization.ordinaryStart H.machine input) = some d) →
  ∀ B, ∃ n x t, B < t ∧ Reachable H input n x ∧
    SafeRun (DoublingRepair.program (N m k) (rulesOf H))
      (DoublingRepair.halt (N m k) (rulesOf H)) t
      (configOf H (.old (.stateFirst (seedLayout H input)))) (configOf H x)

/-- Conditional exact converse. Unlike cut-count unboundedness, the hypothesis
explicitly requires unbounded physical step counts. -/
theorem source_halts_iff_actual_firing_if_time_unbounded {m k : ℕ}
    (H : HaltingMachine m k) (input : List (Fin (k + 1)))
    (unbounded : NonhaltingTimeUnbounded H input) :
    (∃ n d, Section2TerminalReachability.sourceRun H n
      (Section2Initialization.ordinaryStart H.machine input) = some d ∧
      Section2Halting.sourceNext H d = none) ↔
    (∃ t d, CyclicRun (DoublingRepair.program (N m k) (rulesOf H)) t
      (configOf H (.old (.stateFirst (seedLayout H input)))) d ∧
      Fires (DoublingRepair.program (N m k) (rulesOf H))
        (DoublingRepair.halt (N m k) (rulesOf H)) d) := by
  classical
  constructor
  · intro hs
    obtain ⟨t, d, run, fire⟩ := source_halt_fires H input hs
    exact ⟨t, d, safe_to_run _ _ run, fire⟩
  · rintro ⟨t, d, physical, fire⟩
    by_contra hs
    have numberedNoHalt : ¬ ∃ n c, run H n (start H input) = some c ∧ next H c = none := by
      intro hc
      exact hs ((compiler_correct H input).2.2.1.mpr hc)
    have numberedAll := (all_prefixes_iff_no_halt H (start H input)).mpr numberedNoHalt
    have sourceAll := (compiler_correct H input).2.2.2.mpr numberedAll
    obtain ⟨n, x, time, ht, reach, safe⟩ := unbounded sourceAll t
    exact (safe_prefix_no_firing _ _ safe t ht d physical) fire

end Pcp5Lean.Simulation.RepairedTimeBridge
