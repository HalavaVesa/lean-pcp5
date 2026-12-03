import Pcp5Lean.Stage32Loop

/-! Exact physical FIFO traversals with a tape-only prefix before the state. -/
namespace Pcp5Lean.Simulation.Stage32
open Pcp5Lean.Simulation Pcp5Lean.Simulation.Stage1 Pcp5Lean.Simulation.Stage2
open Pcp5Lean.Simulation.Stage3

/-- One real Table 1.1/1.2 pass. The prefix is consumed at the physical
cut and then again after the state, suffix, and counters; it is not a free
rotation. The counter block remains between suffix and prefix. -/
theorem tape_prefix_table12 (N i : ℕ) (rules : Rules) (flag : Bool)
    (pre post : List ℕ) (cs : List Bool)
    (hi : 1 ≤ i ∧ i ≤ N) (hn : i ≠ N)
    (hp : ∀ k ∈ pre, 1 ≤ k ∧ k ≤ 6)
    (hq : ∀ k ∈ post, 1 ≤ k ∧ k ≤ 6) :
    SafeRun (program N rules) (halt N rules)
      (pre.length * p N + p N + post.length * p N + mixedTime N cs +
        pre.length * p N + (p N + 10 + (post ++ mixedKeys cs false ++ pre).length * p N))
      ⟨Stage1.marker N false, tapes N pre ++ state1 N i flag ++ tapes N post ++ mixedWords N cs⟩
      ⟨Stage1.marker10 N (testPhase cs false),
        (if testPhase cs false then state3 N i flag else state2 N i flag) ++
          testObjects N (post ++ mixedKeys cs false ++ pre) (testPhase cs false)⟩ := by
  have a := extended_fixed_many N rules pre false
    (state1 N i flag ++ tapes N post ++ mixedWords N cs) hp
  have b := transport_state1 N i rules flag false
    (tapes N post ++ mixedWords N cs ++ tapes N pre) hi hn
  have c := extended_fixed_many N rules post false
    (mixedWords N cs ++ tapes N pre ++ state1prime N i flag) hq
  have d := extended_mixed_traverse N rules cs false
    (tapes N pre ++ state1prime N i flag ++ tapes N post)
  have e := extended_fixed_many N rules pre (mixedPhase cs false)
    (state1prime N i flag ++ tapes N post ++ tapes N (mixedKeys cs false)) hp
  have ab := safe_append _ _ a (by simpa [List.append_assoc] using b)
  have abc := safe_append _ _ ab (by simpa [List.append_assoc] using c)
  have abcd := safe_append _ _ abc (by simpa [List.append_assoc] using d)
  have abcde := safe_append _ _ abcd (by simpa [List.append_assoc] using e)
  have hv : ∀ k ∈ post ++ mixedKeys cs false ++ pre, 1 ≤ k ∧ k ≤ 6 := by
    intro k hk
    simp only [List.mem_append] at hk
    rcases hk with (hk | hk) | hk
    · exact hq k hk
    · exact mixedKeys_valid cs false k hk
    · exact hp k hk
  have f := extended_table12 N i rules flag (mixedPhase cs false)
    (post ++ mixedKeys cs false ++ pre) hi.1 hi.2 hn hv
  have all := safe_append _ _ abcde (by
    simpa [tapes, List.flatMap_append, List.append_assoc] using f)
  simpa [testPhase, tapes, List.flatMap_append, List.append_assoc] using all

/-- With even live count this pass really enters Stage 2 and performs its
whole sweep, with exact residual counter words and marker. -/
theorem tape_prefix_even_iteration (N i : ℕ) (rules : Rules) (flag : Bool)
    (pre post : List ℕ) (cs : List Bool)
    (hi : 1 ≤ i ∧ i ≤ N) (hn : i ≠ N)
    (hp : ∀ k ∈ pre, 1 ≤ k ∧ k ≤ 6)
    (hq : ∀ k ∈ post, 1 ≤ k ∧ k ≤ 6)
    (he : liveCount cs % 2 = 0) :
    SafeRun (program N rules) (halt N rules)
      (pre.length * p N + p N + post.length * p N + mixedTime N cs +
        pre.length * p N + (p N + 10 + (post ++ mixedKeys cs false ++ pre).length * p N) +
        (p N + 10 + totalSize N (post ++ mixedKeys cs false ++ pre) + (p N - 20)))
      ⟨Stage1.marker N false, tapes N pre ++ state1 N i flag ++ tapes N post ++ mixedWords N cs⟩
      ⟨Stage1.marker N (endPhase (post ++ pre) false),
        state1 N i flag ++ outputs N post false ++ mixedWords N (nextCounters cs false) ++
          outputs N pre (endPhase post false)⟩ := by
  have hv : ∀ k ∈ post ++ mixedKeys cs false ++ pre, 1 ≤ k ∧ k ≤ 6 := by
    intro k hk
    simp only [List.mem_append] at hk
    rcases hk with (hk | hk) | hk
    · exact hq k hk
    · exact mixedKeys_valid cs false k hk
    · exact hp k hk
  have h1 := tape_prefix_table12 N i rules flag pre post cs hi hn hp hq
  simp only [testPhase_parity, he, ↓reduceIte] at h1
  have h2 := extended_table21_sweep N i rules flag (post ++ mixedKeys cs false ++ pre) hi hv
  have all := safe_append _ _ h1 h2
  simpa [outputs_append, endPhase_append, (restore_mixed N cs false (endPhase post false)).1,
    (restore_mixed N cs false (endPhase post false)).2, List.append_assoc] using all


/-- An even live-counter prefix is consumed at the physical cut. Its long
keys and the tape prefix are then traversed after the state and suffix. -/
theorem even_counter_prefix_table12 (N i : ℕ) (rules : Rules) (flag : Bool)
    (pre post : List ℕ) (front back : List Bool)
    (hi : 1 ≤ i ∧ i ≤ N) (hn : i ≠ N)
    (hp : ∀ k ∈ pre, 1 ≤ k ∧ k ≤ 6)
    (hq : ∀ k ∈ post, 1 ≤ k ∧ k ≤ 6)
    (he : liveCount front % 2 = 0) :
    SafeRun (program N rules) (halt N rules)
      (mixedTime N front + pre.length * p N + p N + post.length * p N +
        mixedTime N back + (mixedKeys front false).length * p N + pre.length * p N +
        (p N + 10 + (post ++ mixedKeys back false ++ mixedKeys front false ++ pre).length * p N))
      ⟨Stage1.marker N false,
        mixedWords N front ++ tapes N pre ++ state1 N i flag ++ tapes N post ++ mixedWords N back⟩
      ⟨Stage1.marker10 N (testPhase back false),
        (if testPhase back false then state3 N i flag else state2 N i flag) ++
          testObjects N (post ++ mixedKeys back false ++ mixedKeys front false ++ pre)
            (testPhase back false)⟩ := by
  have ph : mixedPhase front false = false := by simp [mixedPhase_parity, he]
  have a := extended_mixed_traverse N rules front false
    (tapes N pre ++ state1 N i flag ++ tapes N post ++ mixedWords N back)
  rw [ph] at a
  have b := extended_fixed_many N rules pre false
    (state1 N i flag ++ tapes N post ++ mixedWords N back ++ tapes N (mixedKeys front false)) hp
  have c := transport_state1 N i rules flag false
    (tapes N post ++ mixedWords N back ++ tapes N (mixedKeys front false) ++ tapes N pre) hi hn
  have d := extended_fixed_many N rules post false
    (mixedWords N back ++ tapes N (mixedKeys front false) ++ tapes N pre ++ state1prime N i flag) hq
  have e := extended_mixed_traverse N rules back false
    (tapes N (mixedKeys front false) ++ tapes N pre ++ state1prime N i flag ++ tapes N post)
  have f := extended_fixed_many N rules (mixedKeys front false) (mixedPhase back false)
    (tapes N pre ++ state1prime N i flag ++ tapes N post ++ tapes N (mixedKeys back false))
    (mixedKeys_valid front false)
  have g := extended_fixed_many N rules pre (mixedPhase back false)
    (state1prime N i flag ++ tapes N post ++ tapes N (mixedKeys back false) ++
      tapes N (mixedKeys front false)) hp
  have ab := safe_append _ _ a (by simpa [List.append_assoc] using b)
  have abc := safe_append _ _ ab (by simpa [List.append_assoc] using c)
  have abcd := safe_append _ _ abc (by simpa [List.append_assoc] using d)
  have abcde := safe_append _ _ abcd (by simpa [List.append_assoc] using e)
  have abcdef := safe_append _ _ abcde (by simpa [List.append_assoc] using f)
  have abcdefg := safe_append _ _ abcdef (by simpa [List.append_assoc] using g)
  have hv : ∀ k ∈ post ++ mixedKeys back false ++ mixedKeys front false ++ pre,
      1 ≤ k ∧ k ≤ 6 := by
    intro k hk
    simp only [List.mem_append] at hk
    rcases hk with ((hk | hk) | hk) | hk
    · exact hq k hk
    · exact mixedKeys_valid back false k hk
    · exact mixedKeys_valid front false k hk
    · exact hp k hk
  have h := extended_table12 N i rules flag (mixedPhase back false)
    (post ++ mixedKeys back false ++ mixedKeys front false ++ pre) hi.1 hi.2 hn hv
  have all := safe_append _ _ abcdefg (by
    simpa [tapes, List.flatMap_append, List.append_assoc] using h)
  simpa [testPhase, tapes, List.flatMap_append, List.append_assoc] using all

/-- Stage 2 re-entry from the even/even case, including both counter blocks. -/
theorem even_counter_prefix_iteration (N i : ℕ) (rules : Rules) (flag : Bool)
    (pre post : List ℕ) (front back : List Bool)
    (hi : 1 ≤ i ∧ i ≤ N) (hn : i ≠ N)
    (hp : ∀ k ∈ pre, 1 ≤ k ∧ k ≤ 6)
    (hq : ∀ k ∈ post, 1 ≤ k ∧ k ≤ 6)
    (hf : liveCount front % 2 = 0) (hb : liveCount back % 2 = 0) :
    SafeRun (program N rules) (halt N rules)
      (mixedTime N front + pre.length * p N + p N + post.length * p N +
        mixedTime N back + (mixedKeys front false).length * p N + pre.length * p N +
        (p N + 10 + (post ++ mixedKeys back false ++ mixedKeys front false ++ pre).length * p N) +
        (p N + 10 + totalSize N (post ++ mixedKeys back false ++ mixedKeys front false ++ pre) + (p N - 20)))
      ⟨Stage1.marker N false,
        mixedWords N front ++ tapes N pre ++ state1 N i flag ++ tapes N post ++ mixedWords N back⟩
      ⟨Stage1.marker N (endPhase (post ++ pre) false),
        state1 N i flag ++ outputs N post false ++ mixedWords N (nextCounters back false) ++
          mixedWords N (nextCounters front false) ++ outputs N pre (endPhase post false)⟩ := by
  have hv : ∀ k ∈ post ++ mixedKeys back false ++ mixedKeys front false ++ pre,
      1 ≤ k ∧ k ≤ 6 := by
    intro k hk
    simp only [List.mem_append] at hk
    rcases hk with ((hk | hk) | hk) | hk
    · exact hq k hk
    · exact mixedKeys_valid back false k hk
    · exact mixedKeys_valid front false k hk
    · exact hp k hk
  have h1 := even_counter_prefix_table12 N i rules flag pre post front back hi hn hp hq hf
  simp only [testPhase_parity, hb, ↓reduceIte] at h1
  have h2 := extended_table21_sweep N i rules flag
    (post ++ mixedKeys back false ++ mixedKeys front false ++ pre) hi hv
  have all := safe_append _ _ h1 h2
  simpa [outputs_append, endPhase_append,
    (restore_mixed N back false (endPhase post false)).1,
    (restore_mixed N back false (endPhase post false)).2,
    (restore_mixed N front false (endPhase post false)).1,
    (restore_mixed N front false (endPhase post false)).2, List.append_assoc] using all

end Pcp5Lean.Simulation.Stage32
