import Pcp5Lean.InterleavedRestoration

/-! Physical interleaved cuts: tape counts, marker memory, and singleton exits. -/
namespace Pcp5Lean.Simulation.Stage32
open Pcp5Lean.Simulation Pcp5Lean.Simulation.Stage1 Pcp5Lean.Simulation.Stage2
open Pcp5Lean.Simulation.Stage3

theorem markedKeys_append_inter (xs ys : List ℕ) (phase : Bool) :
    markedKeys (xs ++ ys) phase = markedKeys xs phase ++ markedKeys ys (endPhase xs phase) := by
  induction xs generalizing phase with
  | nil => rfl
  | cons x xs ih => simp [markedKeys, endPhase, ih]

def interTapeCount (d : InterData) : ℕ := unmarkedCount (d.left ++ d.right)

theorem interAdvance_tape (d : InterData) :
    (interAdvance d).left ++ (interAdvance d).right = markedKeys (d.left ++ d.right) false := by
  simp [interAdvance, markedKeys_append_inter]

theorem interAdvance_count (d : InterData) :
    interTapeCount (interAdvance d) = (interTapeCount d + 1) / 2 := by
  simp only [interTapeCount, interAdvance_tape, markedKeys_count]

theorem interAdvance_marker (d : InterData) :
    (interAdvance d).phase = (if interTapeCount d % 2 = 0 then false else true) := by
  simp only [interAdvance, interTapeCount, endPhase_parity, Bool.not_false]
  split <;> simp_all

/-- Strict capacity slack and marker memory exclude upper singleton exits. -/
def InterCapacityInvariant (d : InterData) : Prop :=
  0 < liveCount d.counters ∧ interTapeCount d ≤ liveCount d.counters ∧
  liveCount d.counters < 2 * interTapeCount d ∧
  (d.phase = true → 1 < liveCount d.counters)

theorem interCapacity_step (d : InterData) (inv : InterCapacityInvariant d)
    (even : liveCount d.counters % 2 = 0) : InterCapacityInvariant (interAdvance d) := by
  rcases inv with ⟨pos, bound, strict, phase⟩
  have hc : liveCount (interAdvance d).counters = liveCount d.counters / 2 := by
    exact nextCounters_even_count d.counters d.phase even
  rw [InterCapacityInvariant, interAdvance_count, hc, interAdvance_marker]
  refine ⟨by omega, by omega, by omega, ?_⟩
  split <;> simp_all <;> omega

theorem interCapacity_reentries (N : ℕ) (d e : InterData) (t : ℕ)
    (inv : InterCapacityInvariant d) (run : InterReentries N d t e) :
    InterCapacityInvariant e := by
  induction run with
  | refl => exact inv
  | step even run ih => exact ih (interCapacity_step _ inv even)

theorem interCapacity_singleton_restores (N : ℕ) (d e : InterData) (t : ℕ)
    (inv : InterCapacityInvariant d) (run : InterReentries N d t e)
    (one : liveCount e.counters = 1) :
    e.phase = false ∧ mixedKeys e.counters e.phase = List.replicate d.counters.length 5 ∧
      restoredObjects N (mixedKeys e.counters e.phase) = counters N d.counters.length := by
  have he := interCapacity_reentries N d e t inv run
  have lower : e.phase = false := by
    cases h : e.phase with
    | false => rfl
    | true => have := he.2.2.2 h; omega
  exact ⟨lower, interleaved_lower_exit_restores N d e t run one lower⟩

theorem interReentries_power (N : ℕ) (d e : InterData) (t exponent : ℕ)
    (run : InterReentries N d t e) (hc : liveCount d.counters = 2 ^ exponent) :
    ∃ exponent', liveCount e.counters = 2 ^ exponent' := by
  induction run generalizing exponent with
  | refl => exact ⟨exponent, hc⟩
  | @step d e t even run ih =>
    cases exponent with
    | zero => simp at hc; omega
    | succ n =>
      have hn : liveCount (interAdvance d).counters = 2 ^ n := by
        simp only [interAdvance, nextCounters_even_count d.counters d.phase even, hc, pow_succ]
        omega
      exact ih n hn

/-- Actual loop-to-Stage3 with singleton and full physical counter restoration. -/
theorem interCapacity_to_stage3 (N i : ℕ) (rules : Rules) (d : InterData) (exponent : ℕ)
    (hi : 1 ≤ i ∧ i ≤ N) (hn : i ≠ N) (valid : interValid d)
    (inv : InterCapacityInvariant d) (power : liveCount d.counters = 2 ^ exponent) :
    ∃ t e, InterReentries N d t e ∧ liveCount e.counters = 1 ∧ e.phase = false ∧
      mixedKeys e.counters e.phase = List.replicate d.counters.length 5 ∧
      restoredObjects N (mixedKeys e.counters e.phase) = counters N d.counters.length ∧
      SafeRun (program N rules) (halt N rules)
        (t + interPassTime N e.left e.right e.counters e.phase)
        (interConfig N i rules d)
        ⟨Stage1.marker10 N true, state3 N i (reentryFlag e.flag e.phase) ++
          testObjects N (e.left ++ mixedKeys e.counters e.phase ++ e.right) true⟩ := by
  obtain ⟨t, e, run, pos, odd, safe⟩ := interleaved_to_stage3 N i rules d hi hn valid inv.1
  obtain ⟨exp, hexp⟩ := interReentries_power N d e t exponent run power
  have one : liveCount e.counters = 1 := by
    rw [hexp]; exact odd_power_is_one exp (by simpa [hexp] using odd)
  have rest := interCapacity_singleton_restores N d e t inv run one
  exact ⟨t, e, run, one, rest.1, rest.2.1, rest.2.2, safe⟩

/-- Overcapacity can produce an actual upper singleton at a physical cut. -/
theorem interleaved_upper_reachable (N : ℕ) :
    let d : InterData := ⟨false, false, [1], [true,true], []⟩
    let e := interAdvance d
    InterReentries N d (interIterationTime N d.left d.right d.counters d.phase + 0) e ∧
      e.phase = true ∧ liveCount e.counters = 1 ∧ e.counters.length = 2 ∧
      mixedKeys e.counters e.phase = [5,6] ∧
      restoredObjects N (mixedKeys e.counters e.phase) = counters N 1 := by
  dsimp only
  constructor
  · apply InterReentries.step (by decide)
    exact InterReentries.refl _
  · simp [interAdvance, endPhase, next, markedKeys, nextCounters, mixedKeys, liveCount,
      restoredObjects, restoredObject, counters]

/-- At the final two-live re-entry, the next marker is determined exactly
by the parity of the physical tape count. In particular, counts 1 and 2
are respectively upper and lower; this applies irrespective of the split. -/
theorem inter_two_live_exit_class (d : InterData)
    (two : liveCount d.counters = 2) (bound : interTapeCount d ≤ 2)
    (positive : 0 < interTapeCount d) :
    ((interAdvance d).phase = true ↔ interTapeCount d = 1) ∧
    ((interAdvance d).phase = false ↔ interTapeCount d = 2) ∧
    liveCount (interAdvance d).counters = 1 := by
  have hc : liveCount (interAdvance d).counters = 1 := by
    change liveCount (nextCounters d.counters d.phase) = 1
    rw [nextCounters_even_count d.counters d.phase (by omega), two]
  rw [interAdvance_marker]
  have casesCount : interTapeCount d = 1 ∨ interTapeCount d = 2 := by omega
  rcases casesCount with h | h <;> simp [h, hc]

/-- Concrete upper-exit reachability is an actual safe run, not merely a
possible marker or an isolated row lookup. -/
theorem interleaved_upper_safe_to_stage3 (N i : ℕ) (rules : Rules)
    (hi : 1 ≤ i ∧ i ≤ N) (hn : i ≠ N) :
    let d : InterData := ⟨false, false, [1], [true,true], []⟩
    let e := interAdvance d
    SafeRun (program N rules) (halt N rules)
      ((interIterationTime N d.left d.right d.counters d.phase + 0) +
        interPassTime N e.left e.right e.counters e.phase)
      (interConfig N i rules d)
      ⟨Stage1.marker10 N true, state3 N i true ++ testObjects N [1,5,6] true⟩ ∧
      restoredObjects N [5,6] = counters N 1 := by
  dsimp only
  let d : InterData := ⟨false, false, [1], [true,true], []⟩
  let e := interAdvance d
  have run : InterReentries N d (interIterationTime N d.left d.right d.counters d.phase + 0) e := by
    apply InterReentries.step (by decide)
    exact InterReentries.refl _
  have valid : interValid d := by simp [interValid, d]
  have pass := interleaved_table12 N i rules e.flag e.phase e.left e.right e.counters hi hn
    (by simp [e, d, interAdvance, markedKeys, next])
    (by simp [e, d, interAdvance, markedKeys])
  constructor
  · have all := safe_append _ _ (interReentries_run N i rules d e _ hi hn valid run)
      (by simpa [interConfig] using pass)
    simpa [e, d, interAdvance, reentryFlag, endPhase, next, markedKeys, nextCounters,
      mixedKeys, mixedPhase, testPhase] using all
  · simp [restoredObjects, restoredObject, counters]

/-- A clean cut with one unmarked physical tape cell stays in the one-cell
class; after any even re-entry its marker is upper. -/
theorem inter_one_cell_reentries (N : ℕ) (d e : InterData) (t : ℕ)
    (count : interTapeCount d = 1) (upper : d.phase = true)
    (run : InterReentries N d t e) : interTapeCount e = 1 ∧ e.phase = true := by
  induction run with
  | refl => exact ⟨count, upper⟩
  | @step d e t even run ih =>
    apply ih
    · rw [interAdvance_count, count]
    · rw [interAdvance_marker, count]; decide

/-- Any one-cell clean cut with at least two power-of-two live counters has
an actual upper singleton exit, with the literal loss of one physical counter. -/
theorem inter_one_cell_upper_exit (N i : ℕ) (rules : Rules) (d : InterData) (exponent : ℕ)
    (hi : 1 ≤ i ∧ i ≤ N) (hn : i ≠ N) (valid : interValid d)
    (count : interTapeCount d = 1) (power : liveCount d.counters = 2 ^ (exponent + 1)) :
    ∃ t e, InterReentries N d t e ∧ liveCount e.counters = 1 ∧ e.phase = true ∧
      restoredObjects N (mixedKeys e.counters e.phase) = counters N (d.counters.length - 1) ∧
      SafeRun (program N rules) (halt N rules)
        (t + interPassTime N e.left e.right e.counters e.phase)
        (interConfig N i rules d)
        ⟨Stage1.marker10 N true, state3 N i (reentryFlag e.flag e.phase) ++
          testObjects N (e.left ++ mixedKeys e.counters e.phase ++ e.right) true⟩ := by
  have even : liveCount d.counters % 2 = 0 := by rw [power, pow_succ]; simp
  have pos : 0 < liveCount (interAdvance d).counters := by
    change 0 < liveCount (nextCounters d.counters d.phase)
    rw [nextCounters_even_count _ _ even, power, pow_succ]
    have hp : 0 < 2 ^ exponent := by positivity
    omega
  have va := interAdvance_valid d valid
  obtain ⟨t, e, run, positive, odd, safe⟩ :=
    interleaved_to_stage3 N i rules (interAdvance d) hi hn va pos
  have hc : interTapeCount (interAdvance d) = 1 := by rw [interAdvance_count, count]
  have hu : (interAdvance d).phase = true := by rw [interAdvance_marker, count]; decide
  have upper := (inter_one_cell_reentries N _ _ _ hc hu run).2
  have full : InterReentries N d (interIterationTime N d.left d.right d.counters d.phase + t) e :=
    InterReentries.step even run
  obtain ⟨exp, hexp⟩ := interReentries_power N d e _ (exponent + 1) full power
  have one : liveCount e.counters = 1 := by
    rw [hexp]; exact odd_power_is_one exp (by simpa [hexp] using odd)
  have restore := singleton_restoration_by_marker N e.counters e.phase one
  rw [upper, interReentries_length N d e _ full] at restore
  have first := interleaved_even_iteration N i rules d.flag d.phase d.left d.right d.counters
    hi hn valid.1 valid.2 even
  refine ⟨_, e, full, one, upper, by simpa [upper] using restore, ?_⟩
  simpa [interConfig, interAdvance, Nat.add_assoc] using safe_append _ _ first safe

end Pcp5Lean.Simulation.Stage32
