import Pcp5Lean.InterleavedReentries

/-! Exact symbolic boundary-16-style re-entry; no replay reachability is assumed. -/
namespace Pcp5Lean.Simulation.Stage32
open Pcp5Lean.Simulation Pcp5Lean.Simulation.Stage1 Pcp5Lean.Simulation.Stage2
open Pcp5Lean.Simulation.Stage3

def boundary16Pre : List ℕ := initialKeys [false]
def boundary16Post : List ℕ :=
  initialKeys [true,false,false,false,false,false,false,false,true,false,false,false,true,false]

def boundary16Data : InterData :=
  ⟨false, endPhase (boundary16Post ++ boundary16Pre) false,
    markedKeys boundary16Post false, nextCounters (List.replicate 16 true) false,
    markedKeys boundary16Pre (endPhase boundary16Post false)⟩

def boundary16End : InterData := interAdvance (interAdvance (interAdvance boundary16Data))

def boundary16Time (N : ℕ) : ℕ :=
  interIterationTime N boundary16Data.left boundary16Data.right boundary16Data.counters boundary16Data.phase +
  (interIterationTime N (interAdvance boundary16Data).left (interAdvance boundary16Data).right
    (interAdvance boundary16Data).counters (interAdvance boundary16Data).phase +
   (interIterationTime N (interAdvance (interAdvance boundary16Data)).left
    (interAdvance (interAdvance boundary16Data)).right
    (interAdvance (interAdvance boundary16Data)).counters
    (interAdvance (interAdvance boundary16Data)).phase + 0))

theorem boundary16_reentries (N : ℕ) :
    InterReentries N boundary16Data (boundary16Time N) boundary16End := by
  apply InterReentries.step (by decide)
  apply InterReentries.step (by decide)
  apply InterReentries.step (by decide)
  exact InterReentries.refl _

/-- Starting at the first return, the first of these three iterations is
upper-marker and actually follows its zero-prefixed state row. -/
theorem boundary16_exact_arithmetic :
    boundary16Data.phase = true ∧ liveCount boundary16Data.counters = 8 ∧
    (interAdvance boundary16Data).phase = false ∧
    liveCount (interAdvance boundary16Data).counters = 4 ∧
    liveCount (interAdvance (interAdvance boundary16Data)).counters = 2 ∧
    boundary16End.phase = false ∧ liveCount boundary16End.counters = 1 ∧
    boundary16End.counters.length = 16 := by decide

theorem boundary16_safe_to_stage3 (N i : ℕ) (rules : Rules)
    (hi : 1 ≤ i ∧ i ≤ N) (hn : i ≠ N) :
    SafeRun (program N rules) (halt N rules)
      (boundary16Time N + interPassTime N boundary16End.left boundary16End.right
        boundary16End.counters boundary16End.phase)
      (interConfig N i rules boundary16Data)
      ⟨Stage1.marker10 N true, state3 N i (reentryFlag boundary16End.flag boundary16End.phase) ++
        testObjects N (boundary16End.left ++ mixedKeys boundary16End.counters boundary16End.phase ++
          boundary16End.right) true⟩ := by
  have valid : interValid boundary16Data := by
    change (∀ k ∈ [2,3,1,3,1,3,1,3,2,3,1,3,2,3], 1 ≤ k ∧ k ≤ 4) ∧
      (∀ k ∈ [1], 1 ≤ k ∧ k ≤ 4)
    constructor <;> intro k hk <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hk <;> omega
  have validEnd := interReentries_valid N boundary16Data boundary16End _ valid (boundary16_reentries N)
  have hl : ∀ k ∈ boundary16End.left, 1 ≤ k ∧ k ≤ 6 := by
    intro k hk; have := validEnd.1 k hk; omega
  have hr : ∀ k ∈ boundary16End.right, 1 ≤ k ∧ k ≤ 6 := by
    intro k hk; have := validEnd.2 k hk; omega
  have pass := interleaved_table12 N i rules boundary16End.flag boundary16End.phase
    boundary16End.left boundary16End.right boundary16End.counters hi hn hl hr
  have odd : liveCount boundary16End.counters % 2 ≠ 0 := by decide
  simp only [testPhase_parity, odd, ↓reduceIte] at pass
  exact safe_append _ _
    (interReentries_run N i rules boundary16Data boundary16End _ hi hn valid (boundary16_reentries N))
    (by simpa [interConfig] using pass)

/-- No missing key-6 row is encountered by the counter block at this exit. -/
theorem boundary16_restoration (N : ℕ) :
    mixedKeys boundary16End.counters boundary16End.phase = List.replicate 16 5 ∧
    restoredObjects N (mixedKeys boundary16End.counters boundary16End.phase) = counters N 16 := by
  have h := interleaved_lower_exit_restores N boundary16Data boundary16End _
    (boundary16_reentries N) (by decide) (by decide)
  simpa [boundary16Data, nextCounters_length] using h

/-- The actual isolated read is the first post-state cell, and the counter
block is still before the final marked cell. -/
theorem boundary16_exit_shape :
    boundary16End.left = 2 :: [3,3,3,3,3,3,3,4,3,3,3,4,3] ∧
    boundary16End.right = [3] ∧ reentryFlag boundary16End.flag boundary16End.phase = true := by
  decide

/-- Exact checked Table 3.1 one-write boundary, with all sixteen counters
restored in their physical position. -/
theorem boundary16_one_write (N i : ℕ) (rules : Rules) (written : Bool)
    (hi : 1 ≤ i ∧ i ≤ N) (hw : (rules i true).write = .one written) :
    SafeRun (program N rules) (halt N rules)
      (stateLen N i true + (boundary16End.left ++ mixedKeys boundary16End.counters boundary16End.phase ++
        boundary16End.right).length * p N + padding N i true)
      ⟨Stage1.marker10 N true, state3 N i true ++ testObjects N
        (boundary16End.left ++ mixedKeys boundary16End.counters boundary16End.phase ++
          boundary16End.right) true⟩
      ⟨Stage1.marker N false, symbol N written ++ state1 N (rules i true).target false ++
        symbols N ([3,3,3,3,3,3,3,4,3,3,3,4,3].map keySymbol) ++ counters N 16 ++ symbol N false⟩ := by
  have keys := (boundary16_restoration N).1
  have hk : ∀ k ∈ boundary16End.left ++ mixedKeys boundary16End.counters boundary16End.phase ++
      boundary16End.right, 1 ≤ k ∧ k ≤ 6 := by
    rw [boundary16_exit_shape.1, boundary16_exit_shape.2.1, keys]
    intro k h
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_replicate] at h
    omega
  have h := table31_sweep_extended N i rules true
    (boundary16End.left ++ mixedKeys boundary16End.counters boundary16End.phase ++ boundary16End.right) hi hk
  rw [boundary16_exit_shape.1, boundary16_exit_shape.2.1, keys] at h
  have valid : ∀ k ∈ ([3,3,3,3,3,3,3,4,3,3,3,4,3] ++ List.replicate 16 5 ++ [3] : List ℕ),
      3 ≤ k ∧ k ≤ 6 := by
    intro k hk
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_replicate] at hk
    omega
  rw [show (2 :: [3,3,3,3,3,3,3,4,3,3,3,4,3] ++ List.replicate 16 5 ++ [3] : List ℕ) =
      ([] ++ (if true then 2 else 1) ::
        ([3,3,3,3,3,3,3,4,3,3,3,4,3] ++ List.replicate 16 5 ++ [3])) from rfl,
    outputs_unique_selected, restored_outputs N i rules true _ valid,
    one_write_action N i rules true true written hw] at h
  have rest : restoredObjects N ([3,3,3,3,3,3,3,4,3,3,3,4,3] ++ List.replicate 16 5 ++ [3]) =
      symbols N ([3,3,3,3,3,3,3,4,3,3,3,4,3].map keySymbol) ++ counters N 16 ++ symbol N false := by
    simp only [restoredObjects, List.flatMap_append]
    change restoredObjects N [3,3,3,3,3,3,3,4,3,3,3,4,3] ++
      restoredObjects N (List.replicate 16 5) ++ restoredObjects N [3] = _
    rw [restored_symbols N _ (by intro k hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; omega)]
    simp [restoredObjects, restoredObject, counters, symbol, keySymbol,
      List.append_assoc]
  rw [rest] at h
  simpa [boundary16_exit_shape.1, boundary16_exit_shape.2.1, keys, objectOutputs,
    List.append_assoc] using h

/-- Composed execution from the upper-marker return through the actual write. -/
theorem boundary16_through_one_write (N i : ℕ) (rules : Rules) (written : Bool)
    (hi : 1 ≤ i ∧ i ≤ N) (hn : i ≠ N) (hw : (rules i true).write = .one written) :
    SafeRun (program N rules) (halt N rules)
      ((boundary16Time N + interPassTime N boundary16End.left boundary16End.right
        boundary16End.counters boundary16End.phase) +
        (stateLen N i true + (boundary16End.left ++ mixedKeys boundary16End.counters boundary16End.phase ++
          boundary16End.right).length * p N + padding N i true))
      (interConfig N i rules boundary16Data)
      ⟨Stage1.marker N false, symbol N written ++ state1 N (rules i true).target false ++
        symbols N ([3,3,3,3,3,3,3,4,3,3,3,4,3].map keySymbol) ++ counters N 16 ++ symbol N false⟩ := by
  apply safe_append _ _ (boundary16_safe_to_stage3 N i rules hi hn)
  simpa [boundary16_exit_shape.2.2] using boundary16_one_write N i rules written hi hw

def boundary16PrefixTime (N : ℕ) : ℕ :=
  mixedTime N (List.replicate 16 true) + boundary16Pre.length * p N + p N +
    boundary16Post.length * p N + mixedTime N [] +
    (mixedKeys (List.replicate 16 true) false).length * p N + boundary16Pre.length * p N +
    (p N + 10 + (boundary16Post ++ mixedKeys [] false ++
      mixedKeys (List.replicate 16 true) false ++ boundary16Pre).length * p N) +
    (p N + 10 + totalSize N (boundary16Post ++ mixedKeys [] false ++
      mixedKeys (List.replicate 16 true) false ++ boundary16Pre) + (p N - 20))

/-- The initial even-prefix pass is actually composed with the subsequent
upper-marker iterations and one-symbol write. -/
theorem boundary16_prefix_through_one_write (N i : ℕ) (rules : Rules) (written : Bool)
    (hi : 1 ≤ i ∧ i ≤ N) (hn : i ≠ N) (hw : (rules i true).write = .one written) :
    SafeRun (program N rules) (halt N rules)
      (boundary16PrefixTime N + ((boundary16Time N + interPassTime N boundary16End.left
        boundary16End.right boundary16End.counters boundary16End.phase) +
        (stateLen N i true + (boundary16End.left ++ mixedKeys boundary16End.counters boundary16End.phase ++
          boundary16End.right).length * p N + padding N i true)))
      ⟨Stage1.marker N false, mixedWords N (List.replicate 16 true) ++ tapes N boundary16Pre ++
        state1 N i false ++ tapes N boundary16Post ++ mixedWords N []⟩
      ⟨Stage1.marker N false, symbol N written ++ state1 N (rules i true).target false ++
        symbols N ([3,3,3,3,3,3,3,4,3,3,3,4,3].map keySymbol) ++ counters N 16 ++ symbol N false⟩ := by
  have hp : ∀ k ∈ boundary16Pre, 1 ≤ k ∧ k ≤ 6 := by
    intro k h; simp [boundary16Pre, initialKeys] at h; omega
  have hq : ∀ k ∈ boundary16Post, 1 ≤ k ∧ k ≤ 6 := by
    intro k h; simp [boundary16Post, initialKeys] at h; omega
  have first := even_counter_prefix_iteration N i rules false boundary16Pre boundary16Post
    (List.replicate 16 true) [] hi hn hp hq (by decide) (by decide)
  have hp4 : ∀ k ∈ boundary16Pre, 1 ≤ k ∧ k ≤ 4 := by
    intro k h; simp [boundary16Pre, initialKeys] at h; omega
  have hq4 : ∀ k ∈ boundary16Post, 1 ≤ k ∧ k ≤ 4 := by
    intro k h; simp [boundary16Post, initialKeys] at h; omega
  simp only [outputs_markedKeys N boundary16Post false hq4,
    outputs_markedKeys N boundary16Pre (endPhase boundary16Post false) hp4] at first
  have eqcfg : (⟨Stage1.marker N (endPhase (boundary16Post ++ boundary16Pre) false),
      state1 N i false ++ tapes N (markedKeys boundary16Post false) ++ mixedWords N (nextCounters [] false) ++
        mixedWords N (nextCounters (List.replicate 16 true) false) ++
        tapes N (markedKeys boundary16Pre (endPhase boundary16Post false))⟩ :
      CyclicConfig (program N rules)) = interConfig N i rules boundary16Data := by
    simp [interConfig, boundary16Data, mixedWords, nextCounters, List.append_assoc]
  rw [eqcfg] at first
  exact safe_append _ _ (by simpa [boundary16PrefixTime] using first)
    (boundary16_through_one_write N i rules written hi hn hw)

end Pcp5Lean.Simulation.Stage32
