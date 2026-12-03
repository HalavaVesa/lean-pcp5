import Pcp5Lean.PCP5UniversalTM2

/-! The write/move mismatch between Mathlib TM0 and the source model. This
module verifies the local macros before finite-state encoding. -/

namespace Pcp5Lean.PCP5Problem.TM0Macro

open Turing

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ]

/-- Normal controls, return-left controls, and an explicit terminal control. -/
inductive Control (Λ : Type) where
  | normal (q : Λ)
  | returnLeft (q : Λ)
  | terminal

structure Cfg (Γ Λ : Type) [Inhabited Γ] where
  q : Control Λ
  tape : Tape Γ

/-- Each live step writes and moves simultaneously. A TM0 write moves right
and then returns left; terminal detection takes one move to the final state. -/
def next (M : TM0.Machine Γ Λ) (c : Cfg Γ Λ) : Option (Cfg Γ Λ) :=
  match c.q with
  | .terminal => none
  | .returnLeft q => some ⟨.normal q, (c.tape.write c.tape.head).move .left⟩
  | .normal q =>
    match M q c.tape.head with
    | none => some ⟨.terminal, (c.tape.write c.tape.head).move .right⟩
    | some (q', .move d) => some ⟨.normal q', (c.tape.write c.tape.head).move d⟩
    | some (q', .write a) => some ⟨.returnLeft q', (c.tape.write a).move .right⟩

/-- A TM0 move is simulated in one source-style write-and-move. -/
theorem move_step (M : TM0.Machine Γ Λ) (q q' : Λ) (T : Tape Γ) (d : Dir)
    (h : M q T.head = some (q', .move d)) :
    next M ⟨.normal q, T⟩ = some ⟨.normal q', T.move d⟩ := by
  simp [next, h, Tape.write_self]

/-- A TM0 write is simulated in two steps without changing the eventual head
position, even at a blank boundary. -/
theorem write_steps (M : TM0.Machine Γ Λ) (q q' : Λ) (T : Tape Γ) (a : Γ)
    (h : M q T.head = some (q', .write a)) :
    ∃ mid, next M ⟨.normal q, T⟩ = some mid ∧
      next M mid = some ⟨.normal q', T.write a⟩ := by
  refine ⟨⟨.returnLeft q', (T.write a).move .right⟩, ?_, ?_⟩
  · simp [next, h]
  · simp [next, Tape.write_self]

/-- Halting is recognized before any further TM0 instruction. The extra move
only reaches an explicitly final control; it cannot create a false halt. -/
theorem terminal_step (M : TM0.Machine Γ Λ) (q : Λ) (T : Tape Γ)
    (h : M q T.head = none) :
    next M ⟨.normal q, T⟩ = some ⟨.terminal, T.move .right⟩ ∧
      next M ⟨.terminal, T.move .right⟩ = none := by
  simp [next, h, Tape.write_self]

/-- Return controls are never terminal. -/
theorem return_not_terminal (M : TM0.Machine Γ Λ) (q : Λ) (T : Tape Γ) :
    (next M ⟨.returnLeft q, T⟩).isSome := by simp [next]

/-- TM0 configurations embed at normal-control cuts of the macro machine. -/
def embed (c : TM0.Cfg Γ Λ) : Cfg Γ Λ := ⟨.normal c.q, c.Tape⟩

/-- A second TM0 configuration has a positive macro path whenever the TM0
machine makes a step; a TM0 halt reaches a final macro control in one step. -/
theorem step_or_halt (M : TM0.Machine Γ Λ) (c : TM0.Cfg Γ Λ) :
    match TM0.step M c with
    | some d => StateTransition.Reaches₁ (next M) (embed c) (embed d)
    | none => ∃ d, StateTransition.Reaches₁ (next M) (embed c) d ∧ next M d = none := by
  rcases c with ⟨q, T⟩
  cases h : M q T.head with
  | none =>
    simp only [TM0.step, h, Option.map_none]
    refine ⟨⟨.terminal, T.move .right⟩, Relation.TransGen.single ?_, ?_⟩
    · simpa [embed] using (terminal_step M q T h).1
    · rfl
  | some v =>
    rcases v with ⟨q', st⟩
    cases st with
    | move dir =>
      simp only [TM0.step, h, Option.map_some]
      exact Relation.TransGen.single (by simpa [embed] using move_step M q q' T dir h)
    | write a =>
      simp only [TM0.step, h, Option.map_some]
      obtain ⟨mid, h1, h2⟩ := write_steps M q q' T a h
      exact Relation.TransGen.head (by simpa [embed] using h1)
        (Relation.TransGen.single (by simpa [embed] using h2))

/-- Totalize the TM0 machine with an explicit terminal state. -/
def totalStep (M : TM0.Machine Γ Λ) (c : Option (TM0.Cfg Γ Λ)) : Option (Option (TM0.Cfg Γ Λ)) :=
  match c with
  | none => none
  | some c => some (TM0.step M c)

/-- The normal cuts and final control form a refinement; intermediate return
controls cannot halt. This gives correctness in both directions, not only a
forward simulation. -/
theorem total_respects (M : TM0.Machine Γ Λ) :
    StateTransition.Respects (totalStep M) (next M)
      (fun c d => match c with
        | some c => d = embed c
        | none => d.q = .terminal) := by
  intro a b rel
  cases a with
  | none =>
    cases b with
    | mk q t =>
      simp only at rel
      subst q
      rfl
  | some c =>
    subst b
    simp only [totalStep]
    cases hs : TM0.step M c with
    | none =>
      obtain ⟨d, path, hd⟩ := by simpa [hs] using step_or_halt M c
      refine ⟨d, ?_, path⟩
      cases d with
      | mk q t =>
        cases q with
        | terminal => rfl
        | returnLeft q => simp [next] at hd
        | normal q =>
          cases e : M q t.head with
          | none => simp [next, e] at hd
          | some v => cases v with | mk q st => cases st <;> simp [next, e] at hd
    | some d =>
      refine ⟨embed d, rfl, ?_⟩
      simpa [hs] using step_or_halt M c

/-- Adding a single explicit terminal step preserves the halting domain. -/
theorem total_eval_dom (M : TM0.Machine Γ Λ) (c : TM0.Cfg Γ Λ) :
    (StateTransition.eval (totalStep M) (some c)).Dom ↔
      (StateTransition.eval (TM0.step M) c).Dom := by
  constructor
  · intro h
    let z := (StateTransition.eval (totalStep M) (some c)).get h
    have hz : z ∈ StateTransition.eval (totalStep M) (some c) := ⟨h, rfl⟩
    have term := (StateTransition.mem_eval.mp hz).2
    have zeq : z = none := by
      cases eq : z with
      | none => rfl
      | some d => rw [eq] at term; simp [totalStep] at term
    have reach : StateTransition.Reaches (totalStep M) (some c) none := by
      simpa [zeq] using (StateTransition.mem_eval.mp hz).1
    have aux : ∀ a, StateTransition.Reaches (totalStep M) a none →
        ∀ d, a = some d → (StateTransition.eval (TM0.step M) d).Dom := by
      intro a r
      induction r using Relation.ReflTransGen.head_induction_on with
      | refl => intro d e; contradiction
      | head hab r ih =>
        intro d eq
        rw [eq] at hab
        cases hd : TM0.step M d with
        | none => exact Part.dom_iff_mem.mpr ⟨d, StateTransition.mem_eval.mpr ⟨Relation.ReflTransGen.refl, hd⟩⟩
        | some e =>
          have he := ih e (by simpa [totalStep, hd] using hab.symm)
          let z := (StateTransition.eval (TM0.step M) e).get he
          have hz : z ∈ StateTransition.eval (TM0.step M) e := ⟨he, rfl⟩
          exact Part.dom_iff_mem.mpr ⟨z, StateTransition.mem_eval.mpr
            ⟨Relation.ReflTransGen.head hd (StateTransition.mem_eval.mp hz).1,
              (StateTransition.mem_eval.mp hz).2⟩⟩
    exact aux _ reach c rfl
  · intro h
    let z := (StateTransition.eval (TM0.step M) c).get h
    have hz : z ∈ StateTransition.eval (TM0.step M) c := ⟨h, rfl⟩
    obtain ⟨reach, term⟩ := StateTransition.mem_eval.mp hz
    have lift_gen : ∀ {a b : TM0.Cfg Γ Λ}, StateTransition.Reaches (TM0.step M) a b →
        StateTransition.Reaches (totalStep M) (some a) (some b) := by
      intro a b r
      induction r with
      | refl => exact Relation.ReflTransGen.refl
      | tail r step ih => exact ih.tail (by simpa [totalStep] using congrArg some step)
    have lift := lift_gen reach
    exact Part.dom_iff_mem.mpr ⟨none, StateTransition.mem_eval.mpr
      ⟨lift.tail (by simp [totalStep, term]), rfl⟩⟩

/-- The simultaneous macro machine and the original TM0 have exactly the
same halting domain for every initial configuration. -/
theorem eval_dom_iff (M : TM0.Machine Γ Λ) (c : TM0.Cfg Γ Λ) :
    (StateTransition.eval (next M) (embed c)).Dom ↔
      (StateTransition.eval (TM0.step M) c).Dom :=
  (StateTransition.tr_eval_dom (total_respects M) rfl).trans (total_eval_dom M c)

end Pcp5Lean.PCP5Problem.TM0Macro
