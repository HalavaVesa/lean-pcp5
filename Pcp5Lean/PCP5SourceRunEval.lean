import Pcp5Lean.PCP5TM0Macro

/-! Relate the project's bounded source execution to Mathlib's evaluation
predicate, so a future finite-state macro encoding can use `eval_dom_iff`. -/

namespace Pcp5Lean.PCP5Problem

open Pcp5Lean.EndToEnd Section2Halting Section2Initialization Section2TerminalReachability

private theorem iterate_none {α : Type} (step : α → Option α) (n : ℕ) :
    Nat.iterate (fun x : Option α => x.bind step) n none = none := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Function.iterate_succ_apply, ih]

private theorem run_reaches {α : Type} (step : α → Option α) : ∀ n a b,
    (Nat.iterate (fun x : Option α => x.bind step) n (some a)) = some b →
      StateTransition.Reaches step a b := by
  intro n
  induction n with
  | zero => intro a b h; simp only [Function.iterate_zero_apply, Option.some.injEq] at h; subst b; exact Relation.ReflTransGen.refl
  | succ n ih =>
    intro a b h
    simp only [Function.iterate_succ_apply, Option.bind_some] at h
    cases hs : step a with
    | none => rw [hs, iterate_none] at h; contradiction
    | some c =>
      rw [hs] at h
      exact Relation.ReflTransGen.head hs (ih c b h)

private theorem reaches_run {α : Type} (step : α → Option α) {a b : α}
    (reach : StateTransition.Reaches step a b) :
    ∃ n, Nat.iterate (fun x : Option α => x.bind step) n (some a) = some b := by
  induction reach using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, rfl⟩
  | head hs r ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, by simpa [Function.iterate_succ_apply, hs.symm] using hn⟩

private theorem source_run_iter {m k : ℕ} (H : HaltingMachine m k) (n : ℕ)
    (c : @Turing.TM0.Cfg (Fin (k + 1)) (Section2StatefulWrites.SourceState m) ⟨H.machine.blank⟩) :
    sourceRun H n c = Nat.iterate (fun x => x.bind (sourceNext H)) n (some c) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    simp only [sourceRun, Function.iterate_succ_apply, Option.bind_some]
    cases hs : sourceNext H c <;> simp [ih, hs, iterate_none]

/-- Exact equivalence between the project’s existential step count and
Mathlib's partial transition evaluation, including time-zero finality. -/
theorem source_halts_iff_eval_dom {m k : ℕ} (H : HaltingMachine m k)
    (input : List (Fin (k + 1))) :
    sourceHalts H input ↔ (StateTransition.eval (sourceNext H) (ordinaryStart H.machine input)).Dom := by
  rw [Part.dom_iff_mem]
  constructor
  · rintro ⟨n, d, run, halt⟩
    refine ⟨d, StateTransition.mem_eval.mpr ⟨?_, halt⟩⟩
    exact run_reaches (sourceNext H) n _ _ (by simpa [source_run_iter] using run)
  · rintro ⟨d, hd⟩
    obtain ⟨reach, halt⟩ := StateTransition.mem_eval.mp hd
    obtain ⟨n, run⟩ := reaches_run (sourceNext H) reach
    exact ⟨n, d, by simpa [source_run_iter] using run, halt⟩

end Pcp5Lean.PCP5Problem
