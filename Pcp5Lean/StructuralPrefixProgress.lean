import Pcp5Lean.StructuralPrefixInvariant

/-! Completeness of the read-before-counter fragment, bounded by the initial
left segment. This does not cover the next read after that segment is empty. -/
namespace Pcp5Lean.Simulation.StructuralPrefixInvariant
open Pcp5Lean.Simulation Pcp5Lean.Simulation.Stage1 Pcp5Lean.Simulation.Stage2
open Pcp5Lean.Simulation.Stage3 Pcp5Lean.Simulation.Stage32
open Pcp5Lean.Simulation.StructuralFifo Section2StructuralNumbered Section2Halting

theorem step_left_length {m k : ℕ} {H : HaltingMachine m k} {x y : Layout m k}
    (h : Step H x y) : x.left.length = y.left.length + 1 := by
  cases h <;> simp

theorem steps_left_length {m k : ℕ} {H : HaltingMachine m k} {n : ℕ} {x y : Layout m k}
    (h : Steps H n x y) : x.left.length = y.left.length + n := by
  induction h with
  | zero => simp
  | cons a rest ih => have := step_left_length a; omega

/-- A successful numbered run forces enough actual FIFO steps as long as the
original left segment has not run out. The generated-row split is exhaustive. -/
theorem steps_exist_of_run {m k : ℕ} (H : HaltingMachine m k) (n : ℕ)
    (x : Layout m k) (target : Number m k × List Bool)
    (good : Good x) (length : n ≤ x.left.length)
    (hr : run H n (x.state, x.left ++ x.right) = some target) :
    ∃ y, Steps H n x y ∧ (y.state, y.left ++ y.right) = target := by
  induction n generalizing x with
  | zero =>
    simp only [run, Option.some.injEq] at hr
    exact ⟨x, Steps.zero x, hr⟩
  | succ n ih =>
    have ne : x.left ≠ [] := by
      intro h
      simp [h] at length
    have nf : x.state ≠ final := by
      intro h
      simp [run, Section2StructuralNumbered.next, h] at hr
    obtain ⟨y, s⟩ := step_exists H x good nf ne
    obtain ⟨hn, _, gy⟩ := step_sound H s good
    have len := step_left_length s
    have runY : run H n (y.state, y.left ++ y.right) = some target := by
      simpa [run, hn] using hr
    obtain ⟨z, path, result⟩ := ih y gy (by omega) runY
    exact ⟨z, Steps.cons s path, result⟩

/-- If the compiled machine survives a complete seed-length prefix, its
physical run reaches a fresh state-first layout with every counter before the
next cyclic read (provided the machine has another successful step). -/
theorem seed_wrap_reached {m k : ℕ} (H : HaltingMachine m k)
    (input : List (Fin (k + 1))) (target : Number m k × List Bool)
    (hr : run H ((compile H input).seed.length + 1) (start H input) = some target) :
    ∃ y, y.left = [] ∧ y.right ≠ [] ∧ y.state ≠ final ∧
      Steps H (compile H input).seed.length (seedLayout H input) y ∧ Good y ∧
      (∃ t, SafeRun (Stage32.program (N m k) (rulesOf H))
        (Stage32.halt (N m k) (rulesOf H)) t
        (config H (seedLayout H input)) (config H y)) := by
  let l := (compile H input).seed.length
  have extract : ∃ mid, run H l (start H input) = some mid ∧ next H mid ≠ none := by
    -- Use the first `l` steps, rather than a backwards decomposition of `run`.
    have aux : ∀ n c out, run H (n + 1) c = some out →
        ∃ mid, run H n c = some mid ∧ next H mid ≠ none := by
      intro n
      induction n with
      | zero =>
        intro c out h
        refine ⟨c, rfl, ?_⟩
        intro hn
        simp [run, hn] at h
      | succ n ih =>
        intro c out h
        cases hn : next H c with
        | none => simp [run, hn] at h
        | some c' =>
          have h' : run H (n + 1) c' = some out := by simpa [run, hn] using h
          obtain ⟨mid, hm, hnext⟩ := ih c' out h'
          exact ⟨mid, by simpa [run, hn] using hm, hnext⟩
    exact aux l (start H input) target hr
  obtain ⟨mid, hm, hnext⟩ := extract
  have hm' : run H l ((seedLayout H input).state,
      (seedLayout H input).left ++ (seedLayout H input).right) = some mid := by
    simpa [seedLayout, start, compile] using hm
  obtain ⟨y, steps, eq⟩ := steps_exist_of_run H l (seedLayout H input) mid
    (seed_good H input) (by simp [l, seedLayout]) hm'
  have empty : y.left = [] := by
    have len := steps_left_length steps
    have : y.left.length = 0 := by simpa [seedLayout, l] using len
    simpa using this
  have nfinal : y.state ≠ final := by
    intro he
    apply hnext
    rw [← eq]
    simp [Section2StructuralNumbered.next, he]
  have nonempty : y.right ≠ [] := by
    intro he
    apply hnext
    rw [← eq]
    simp [Section2StructuralNumbered.next, empty, he]
  have sound := seed_steps_sound H input steps
  exact ⟨y, empty, nonempty, nfinal, steps, sound.2.2, sound.2.1⟩

end Pcp5Lean.Simulation.StructuralPrefixInvariant
