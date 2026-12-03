import Pcp5Lean.PhysicalDoubling
import Pcp5Lean.InterleavedGrowth

/-! A non-front D reached by a real even iteration, followed by doubling. -/
namespace Pcp5Lean.Simulation.Stage32
open Pcp5Lean.Simulation Pcp5Lean.Simulation.Stage1 Pcp5Lean.Simulation.Stage2
open Pcp5Lean.Simulation.Stage3

def growthStart : InterData := ⟨false, false, [3,1,1], [true,true], []⟩
def growthExit : InterData := interAdvance growthStart

def growthTime (N : ℕ) : ℕ :=
  interIterationTime N growthStart.left growthStart.right growthStart.counters growthStart.phase + 0

theorem growth_reentry (N : ℕ) : InterReentries N growthStart (growthTime N) growthExit := by
  apply InterReentries.step (by decide)
  exact InterReentries.refl _

theorem growth_cut_facts : interValid growthStart ∧ InterCapacityInvariant growthStart ∧
    liveCount growthStart.counters = 2 ^ 1 ∧ growthExit.left = [3,1,3] ∧
    growthExit.right = [] ∧ growthExit.phase = false ∧
    liveCount growthExit.counters = 1 ∧ growthExit.counters.length = 2 ∧
    reentryFlag growthExit.flag growthExit.phase = false := by
  constructor
  · simp [interValid, growthStart]
  · simp [InterCapacityInvariant, interTapeCount, growthStart, growthExit, interAdvance,
      markedKeys, next, endPhase, nextCounters, liveCount, unmarkedCount, reentryFlag]

theorem growth_safe_to_stage3 (N i : ℕ) (rules : Rules)
    (hi : 1 ≤ i ∧ i ≤ N) (hn : i ≠ N) :
    SafeRun (program N rules) (halt N rules)
      (growthTime N + interPassTime N growthExit.left growthExit.right
        growthExit.counters growthExit.phase)
      (interConfig N i rules growthStart)
      ⟨Stage1.marker10 N true, state3 N i false ++ testObjects N [3,1,3,5,5] true⟩ := by
  have pass := interleaved_table12 N i rules growthExit.flag growthExit.phase
    growthExit.left growthExit.right growthExit.counters hi hn
    (by simp [growthExit, growthStart, interAdvance, markedKeys, next])
    (by simp [growthExit, growthStart, interAdvance, markedKeys])
  have safe := interReentries_run N i rules growthStart growthExit _ hi hn growth_cut_facts.1
    (growth_reentry N)
  have all := safe_append _ _ safe (by simpa [interConfig] using pass)
  simpa [growthExit, growthStart, interAdvance, endPhase, next, markedKeys, nextCounters,
    mixedKeys, mixedPhase, testPhase, reentryFlag] using all

theorem growth_stage3_two (N i : ℕ) (rules : Rules) (a b : Bool)
    (hi : 1 ≤ i ∧ i ≤ N) (hw : (rules i false).write = .two a b) :
    SafeRun (program N rules) (halt N rules)
      (stateLen N i false + [3,1,3,5,5].length * p N + padding N i false)
      ⟨Stage1.marker10 N true, state3 N i false ++ testObjects N [3,1,3,5,5] true⟩
      ⟨Stage1.marker N false, symbol N false ++ doubleMarker N ++ symbol N a ++ symbol N b ++
        state1 N (rules i false).target false ++ symbol N false ++ counters N 2⟩ := by
  have h := table31_sweep_extended N i rules false [3,1,3,5,5] hi (by
    intro k hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; omega)
  have out : objectOutputs N rules i false [3,1,3,5,5] =
      symbol N false ++ doubleMarker N ++ symbol N a ++ symbol N b ++
        state1 N (rules i false).target false ++ symbol N false ++ counters N 2 := by
    simp [objectOutputs, objectOutput, two_write_action N i rules false false a b hw,
      restoredObjects, restoredObject, symbol, counters, List.append_assoc]
  rw [out] at h
  exact h

theorem growth_through_doubling (N i : ℕ) (rules : Rules) (a b : Bool)
    (hi : 1 ≤ i ∧ i ≤ N) (hn : i ≠ N) (ht : 1 ≤ (rules i false).target ∧
      (rules i false).target ≤ N) (hw : (rules i false).write = .two a b) :
    ∃ time, SafeRun (program N rules) (halt N rules) time (interConfig N i rules growthStart)
      ⟨Stage1.marker N false, symbols N [a,b] ++ state1 N (rules i false).target false ++
        symbol N false ++ counters N 4 ++ symbol N false⟩ := by
  have first := growth_safe_to_stage3 N i rules hi hn
  have second := growth_stage3_two N i rules a b hi hw
  have third := table32_after_tape_prefix N (rules i false).target 2 rules
    [false] [a,b] [false] [] ht (by decide)
  have full := safe_append _ _ (safe_append _ _ first second)
    (by simpa [symbols, List.append_assoc] using third)
  exact ⟨_, by simpa [symbols, List.append_assoc] using full⟩

end Pcp5Lean.Simulation.Stage32
