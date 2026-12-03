import Pcp5Lean.InterleavedReentries

/-! Exact counter restoration criterion at a one-live exit of the literal program. -/
namespace Pcp5Lean.Simulation.Stage32
open Pcp5Lean.Simulation Pcp5Lean.Simulation.Stage1 Pcp5Lean.Simulation.Stage2
open Pcp5Lean.Simulation.Stage3

theorem zero_live_mixed_keys (cs : List Bool) (phase : Bool) (h : liveCount cs = 0) :
    mixedKeys cs phase = List.replicate cs.length 5 := by
  induction cs generalizing phase with
  | nil => rfl
  | cons b cs ih =>
    cases b with
    | false =>
      have h' : liveCount cs = 0 := by simpa [liveCount] using h
      simp [mixedKeys, ih phase h', List.replicate_succ]
    | true => simp [liveCount] at h

theorem counters_succ (N n : ℕ) : counters N (n + 1) = mu N ++ counters N n := by
  simp [counters, List.replicate_succ, List.flatten_cons]

/-- At an upper-marker singleton exit the literal key-6 row is empty: exactly
one physical counter position is lost, irrespective of where that live counter sits. -/
theorem upper_one_restoration (N : ℕ) (cs : List Bool) (h : liveCount cs = 1) :
    restoredObjects N (mixedKeys cs true) = counters N (cs.length - 1) := by
  induction cs with
  | nil => simp [liveCount] at h
  | cons b cs ih =>
    cases b with
    | false =>
      have h' : liveCount cs = 1 := by simpa [liveCount] using h
      have len : 0 < cs.length := by
        cases cs with
        | nil => simp [liveCount] at h'
        | cons b cs => simp
      simp only [mixedKeys, Bool.false_eq_true, ↓reduceIte, restoredObjects, List.flatMap_cons,
        restoredObject]
      change mu N ++ restoredObjects N (mixedKeys cs true) = counters N ((cs.length + 1) - 1)
      rw [ih h', ← counters_succ]
      congr 1
      omega
    | true =>
      have h' : liveCount cs = 0 := by simp [liveCount] at h ⊢; omega
      simp only [mixedKeys, ↓reduceIte, Bool.not_true, zero_live_mixed_keys cs false h']
      simp [restoredObjects, restoredObject, counters, List.flatMap_replicate]

/-- Restoration is complete for a lower singleton exit, and loses exactly one
counter for an upper singleton exit. No repair is assumed. -/
theorem singleton_restoration_by_marker (N : ℕ) (cs : List Bool) (phase : Bool)
    (one : liveCount cs = 1) :
    restoredObjects N (mixedKeys cs phase) =
      counters N (if phase then cs.length - 1 else cs.length) := by
  cases phase with
  | true => exact upper_one_restoration N cs one
  | false =>
    rw [mixedKeys_one_lower cs (by omega)]
    simp [restoredObjects, restoredObject, counters, List.flatMap_replicate]

/-- An upper singleton is an actual safe Stage 1/2-to-3 pass, not merely a
hypothetical row lookup. This is a local entry, not a boundary-16 reachability claim. -/
theorem upper_singleton_actual_pass (N i : ℕ) (rules : Rules) (flag : Bool)
    (hi : 1 ≤ i ∧ i ≤ N) (hn : i ≠ N) :
    SafeRun (program N rules) (halt N rules)
      (interPassTime N [1] [] [true] true)
      ⟨Stage1.marker N true, state1 N i flag ++ tapes N [1] ++ mixedWords N [true] ++ tapes N []⟩
      ⟨Stage1.marker10 N true, state3 N i true ++ testObjects N [1,6] true⟩ ∧
    restoredObjects N [6] = [] := by
  have pass := interleaved_table12 N i rules flag true [1] [] [true] hi hn
    (by simp) (by simp)
  constructor
  · simpa [testPhase, mixedPhase, mixedKeys, reentryFlag] using pass
  · rfl

end Pcp5Lean.Simulation.Stage32
