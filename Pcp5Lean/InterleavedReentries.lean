import Pcp5Lean.InterleavedLoop
import Pcp5Lean.RotatedRestoration

/-! Repeat the physical interleaved loop without rotating away its counter block. -/
namespace Pcp5Lean.Simulation.Stage32
open Pcp5Lean.Simulation Pcp5Lean.Simulation.Stage1 Pcp5Lean.Simulation.Stage2
open Pcp5Lean.Simulation.Stage3

structure InterData where
  flag : Bool
  phase : Bool
  left : List ℕ
  counters : List Bool
  right : List ℕ

def interAdvance (d : InterData) : InterData :=
  ⟨reentryFlag d.flag d.phase, endPhase (d.left ++ d.right) false,
    markedKeys d.left false, nextCounters d.counters d.phase,
    markedKeys d.right (endPhase d.left false)⟩

def interConfig (N i : ℕ) (rules : Rules) (d : InterData) : CyclicConfig (program N rules) :=
  ⟨Stage1.marker N d.phase,
    state1 N i d.flag ++ tapes N d.left ++ mixedWords N d.counters ++ tapes N d.right⟩

inductive InterReentries (N : ℕ) : InterData → ℕ → InterData → Prop
  | refl (d) : InterReentries N d 0 d
  | step {d e t} : liveCount d.counters % 2 = 0 →
      InterReentries N (interAdvance d) t e →
      InterReentries N d (interIterationTime N d.left d.right d.counters d.phase + t) e

def interValid (d : InterData) : Prop :=
  (∀ k ∈ d.left, 1 ≤ k ∧ k ≤ 4) ∧ (∀ k ∈ d.right, 1 ≤ k ∧ k ≤ 4)

theorem interAdvance_valid (d : InterData) (h : interValid d) : interValid (interAdvance d) := by
  exact ⟨markedKeys_valid _ _ h.1, markedKeys_valid _ _ h.2⟩

theorem interReentries_run (N i : ℕ) (rules : Rules) (d e : InterData) (t : ℕ)
    (hi : 1 ≤ i ∧ i ≤ N) (hn : i ≠ N) (hv : interValid d)
    (h : InterReentries N d t e) :
    SafeRun (program N rules) (halt N rules) t (interConfig N i rules d) (interConfig N i rules e) := by
  induction h with
  | refl => exact SafeRun.zero _
  | @step d e t he h ih =>
    have a := interleaved_even_iteration N i rules d.flag d.phase d.left d.right d.counters
      hi hn hv.1 hv.2 he
    exact safe_append _ _ (by simpa [interConfig, interAdvance] using a)
      (ih (interAdvance_valid d hv))

theorem interReentries_valid (N : ℕ) (d e : InterData) (t : ℕ)
    (hv : interValid d) (h : InterReentries N d t e) : interValid e := by
  induction h with
  | refl => exact hv
  | step he h ih => exact ih (interAdvance_valid _ hv)

theorem interReentries_length (N : ℕ) (d e : InterData) (t : ℕ)
    (h : InterReentries N d t e) : e.counters.length = d.counters.length := by
  induction h with
  | refl => rfl
  | step he h ih => simpa [interAdvance, nextCounters_length] using ih

theorem interReentries_terminate (N : ℕ) (d : InterData) (hp : 0 < liveCount d.counters) :
    ∃ t e, InterReentries N d t e ∧ 0 < liveCount e.counters ∧
      liveCount e.counters % 2 ≠ 0 := by
  have aux : ∀ n : ℕ, ∀ d : InterData, liveCount d.counters = n → 0 < n →
      ∃ t e, InterReentries N d t e ∧ 0 < liveCount e.counters ∧
        liveCount e.counters % 2 ≠ 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro d hc hp
      by_cases ho : liveCount d.counters % 2 ≠ 0
      · exact ⟨0, d, InterReentries.refl d, by omega, ho⟩
      · have he : liveCount d.counters % 2 = 0 := by omega
        have hd : liveCount (interAdvance d).counters < n := by
          simpa [interAdvance, hc] using nextCounters_decreases d.counters d.phase (by omega) he
        have hn : 0 < liveCount (interAdvance d).counters := by
          simp only [interAdvance, nextCounters_even_count d.counters d.phase he]
          omega
        obtain ⟨t, e, hr, hp', ho'⟩ := ih _ hd (interAdvance d) rfl hn
        exact ⟨interIterationTime N d.left d.right d.counters d.phase + t, e,
          InterReentries.step he hr, hp', ho'⟩
  exact aux _ d rfl hp

/-- Finite safe execution to Stage 3, with the exact interleaved counter keys. -/
theorem interleaved_to_stage3 (N i : ℕ) (rules : Rules) (d : InterData)
    (hi : 1 ≤ i ∧ i ≤ N) (hn : i ≠ N) (hv : interValid d)
    (hp : 0 < liveCount d.counters) :
    ∃ t e, InterReentries N d t e ∧ 0 < liveCount e.counters ∧
      liveCount e.counters % 2 ≠ 0 ∧
      SafeRun (program N rules) (halt N rules)
        (t + interPassTime N e.left e.right e.counters e.phase)
        (interConfig N i rules d)
        ⟨Stage1.marker10 N true, state3 N i (reentryFlag e.flag e.phase) ++
          testObjects N (e.left ++ mixedKeys e.counters e.phase ++ e.right) true⟩ := by
  obtain ⟨t, e, he, hp', ho⟩ := interReentries_terminate N d hp
  have ve := interReentries_valid N d e t hv he
  have hl : ∀ k ∈ e.left, 1 ≤ k ∧ k ≤ 6 := by intro k hk; have := ve.1 k hk; omega
  have hr : ∀ k ∈ e.right, 1 ≤ k ∧ k ≤ 6 := by intro k hk; have := ve.2 k hk; omega
  have pass := interleaved_table12 N i rules e.flag e.phase e.left e.right e.counters hi hn hl hr
  simp only [testPhase_parity, ho, ↓reduceIte] at pass
  exact ⟨t, e, he, hp', ho, safe_append _ _ (interReentries_run N i rules d e t hi hn hv he)
    (by simpa [interConfig] using pass)⟩

/-- A lower-marker singleton exit restores every physical counter position. -/
theorem interleaved_lower_exit_restores (N : ℕ) (d e : InterData) (t : ℕ)
    (h : InterReentries N d t e) (one : liveCount e.counters = 1) (lower : e.phase = false) :
    mixedKeys e.counters e.phase = List.replicate d.counters.length 5 ∧
      restoredObjects N (mixedKeys e.counters e.phase) = counters N d.counters.length := by
  have len := interReentries_length N d e t h
  rw [lower, mixedKeys_one_lower e.counters (by omega), len]
  constructor
  · rfl
  · simp [restoredObjects, restoredObject, counters, List.flatMap_replicate]

/-- Compose the actual even-prefix pass with the finite interleaved loop. -/
theorem even_prefix_to_stage3 (N i : ℕ) (rules : Rules) (flag : Bool)
    (pre post : List ℕ) (front back : List Bool)
    (hi : 1 ≤ i ∧ i ≤ N) (hn : i ≠ N)
    (hp : ∀ k ∈ pre, 1 ≤ k ∧ k ≤ 4) (hq : ∀ k ∈ post, 1 ≤ k ∧ k ≤ 4)
    (hf : liveCount front % 2 = 0) (hb : liveCount back % 2 = 0)
    (positive : 0 < liveCount front + liveCount back) :
    let d : InterData := ⟨flag, endPhase (post ++ pre) false, markedKeys post false,
      nextCounters back false ++ nextCounters front false, markedKeys pre (endPhase post false)⟩
    ∃ t e, InterReentries N d t e ∧ 0 < liveCount e.counters ∧
      liveCount e.counters % 2 ≠ 0 ∧
      SafeRun (program N rules) (halt N rules)
        ((mixedTime N front + pre.length * p N + p N + post.length * p N +
          mixedTime N back + (mixedKeys front false).length * p N + pre.length * p N +
          (p N + 10 + (post ++ mixedKeys back false ++ mixedKeys front false ++ pre).length * p N) +
          (p N + 10 + totalSize N (post ++ mixedKeys back false ++ mixedKeys front false ++ pre) +
            (p N - 20))) + t + interPassTime N e.left e.right e.counters e.phase)
        ⟨Stage1.marker N false,
          mixedWords N front ++ tapes N pre ++ state1 N i flag ++ tapes N post ++ mixedWords N back⟩
        ⟨Stage1.marker10 N true, state3 N i (reentryFlag e.flag e.phase) ++
          testObjects N (e.left ++ mixedKeys e.counters e.phase ++ e.right) true⟩ := by
  dsimp only
  let d : InterData := ⟨flag, endPhase (post ++ pre) false, markedKeys post false,
      nextCounters back false ++ nextCounters front false, markedKeys pre (endPhase post false)⟩
  have hd : interValid d := ⟨markedKeys_valid _ _ hq, markedKeys_valid _ _ hp⟩
  have hpos : 0 < liveCount d.counters := by
    dsimp [d]
    simp only [liveCount, List.filter_append, List.length_append]
    change 0 < liveCount (nextCounters back false) + liveCount (nextCounters front false)
    rw [nextCounters_even_count back false hb, nextCounters_even_count front false hf]
    omega
  have hp6 : ∀ k ∈ pre, 1 ≤ k ∧ k ≤ 6 := by intro k hk; have := hp k hk; omega
  have hq6 : ∀ k ∈ post, 1 ≤ k ∧ k ≤ 6 := by intro k hk; have := hq k hk; omega
  have first := even_counter_prefix_iteration N i rules flag pre post front back hi hn hp6 hq6 hf hb
  simp only [outputs_markedKeys N post false hq,
    outputs_markedKeys N pre (endPhase post false) hp] at first
  have eqcfg : (⟨Stage1.marker N (endPhase (post ++ pre) false),
      state1 N i flag ++ tapes N (markedKeys post false) ++ mixedWords N (nextCounters back false) ++
        mixedWords N (nextCounters front false) ++ tapes N (markedKeys pre (endPhase post false))⟩ :
      CyclicConfig (program N rules)) = interConfig N i rules d := by
    simp [interConfig, d, mixedWords, List.flatMap_append, List.append_assoc]
  rw [eqcfg] at first
  obtain ⟨t, e, h, pos, odd, run⟩ := interleaved_to_stage3 N i rules d hi hn hd hpos
  refine ⟨t, e, h, pos, odd, ?_⟩
  simpa [Nat.add_assoc] using safe_append _ _ first run

end Pcp5Lean.Simulation.Stage32
