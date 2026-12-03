import Pcp5Lean.PCP5BinaryInput

/-! A finite simultaneous-write source table for a finite TM0 macro machine. -/

namespace Pcp5Lean.PCP5Problem.FiniteMacro

open Turing Section2Halting Section2Initialization Section2OrdinaryLatch TM0Macro

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ]
variable {m k : ℕ} (M : TM0.Machine Γ Λ)
variable (eq : Control Λ ≃ Fin (m + 1)) (ea : Γ ≃ Fin (k + 1))

/-- Total source table: terminal rows are immaterial as finality is tested first. -/
noncomputable def source : HaltingMachine m k where
  machine := {
    start := eq (.normal default)
    blank := ea default
    rule := fun q a =>
      match eq.symm q with
      | .terminal => ⟨q, a, true⟩
      | .returnLeft r => ⟨eq (.normal r), a, false⟩
      | .normal r =>
        match M r (ea.symm a) with
        | none => ⟨eq .terminal, a, true⟩
        | some (r', .move d) => ⟨eq (.normal r'), a, d == .right⟩
        | some (r', .write b) => ⟨eq (.returnLeft r'), ea b, true⟩ }
  final := fun q => match eq.symm q with | .terminal => true | _ => false

/-- Tape encoding preserves the designated blank. -/
noncomputable def alphabetMap : @PointedMap Γ (Fin (k + 1)) _ ⟨(source M eq ea).machine.blank⟩ :=
  by
    letI : Inhabited (Fin (k + 1)) := ⟨(source M eq ea).machine.blank⟩
    exact ⟨ea, rfl⟩

noncomputable def encodeCfg (c : TM0Macro.Cfg Γ Λ) :
    @TM0.Cfg (Fin (k + 1)) (Fin (m + 1)) ⟨(source M eq ea).machine.blank⟩ :=
  by
    letI : Inhabited (Fin (k + 1)) := ⟨(source M eq ea).machine.blank⟩
    exact ⟨eq c.q, c.tape.map (alphabetMap M eq ea)⟩

@[simp] theorem map_head (t : Tape Γ) :
    letI : Inhabited (Fin (k + 1)) := ⟨(source M eq ea).machine.blank⟩
    (t.map (alphabetMap M eq ea)).head = ea t.head := rfl

@[simp] theorem map_movement (t : Tape Γ) (d : Dir) :
    letI : Inhabited (Fin (k + 1)) := ⟨(source M eq ea).machine.blank⟩
    (t.move d).map (alphabetMap M eq ea) = (t.map (alphabetMap M eq ea)).move d := by
  exact @Tape.map_move Γ (Fin (k + 1)) _ ⟨(source M eq ea).machine.blank⟩
    (alphabetMap M eq ea) t d

@[simp] theorem map_writing (t : Tape Γ) (a : Γ) :
    letI : Inhabited (Fin (k + 1)) := ⟨(source M eq ea).machine.blank⟩
    (t.write a).map (alphabetMap M eq ea) = (t.map (alphabetMap M eq ea)).write (ea a) := by
  exact @Tape.map_write Γ (Fin (k + 1)) _ ⟨(source M eq ea).machine.blank⟩
    (alphabetMap M eq ea) a t

@[simp] theorem map_apply (a : Γ) :
    letI : Inhabited (Fin (k + 1)) := ⟨(source M eq ea).machine.blank⟩
    (alphabetMap M eq ea).f a = ea a := rfl

@[simp] theorem map_write_head (t : Tape Γ) :
    letI : Inhabited (Fin (k + 1)) := ⟨(source M eq ea).machine.blank⟩
    (t.map (alphabetMap M eq ea)).write (ea t.head) = t.map (alphabetMap M eq ea) := by
  letI : Inhabited (Fin (k + 1)) := ⟨(source M eq ea).machine.blank⟩
  exact @Tape.write_self (Fin (k + 1)) ⟨(source M eq ea).machine.blank⟩
    (t.map (alphabetMap M eq ea))

/-- Every macro transition is exactly one transition in the finite table. -/
theorem source_step_map (c : TM0Macro.Cfg Γ Λ) :
    (next M c).map (encodeCfg M eq ea) = sourceNext (source M eq ea) (encodeCfg M eq ea c) := by
  letI : Inhabited (Fin (k + 1)) := ⟨(source M eq ea).machine.blank⟩
  rcases c with ⟨q, t⟩
  cases q with
  | terminal => simp [next, sourceNext, sourceTerminal, encodeCfg, source]
  | returnLeft r =>
    simp [next, sourceNext, sourceTerminal, ordinaryStep, encodeCfg, source,
      map_movement, map_writing, map_head, Tape.write_self]
  | normal r =>
    cases h : M r t.head with
    | none =>
      simp [next, sourceNext, sourceTerminal, ordinaryStep, encodeCfg, source,
        h, map_movement, map_writing, map_head, Tape.write_self]
    | some v =>
      rcases v with ⟨r', st⟩
      cases st with
      | write b =>
        simp [next, sourceNext, sourceTerminal, ordinaryStep, encodeCfg, source,
          h, map_movement, map_writing, map_head, Tape.write_self]
      | move d =>
        cases d <;> simp [next, sourceNext, sourceTerminal, ordinaryStep, encodeCfg, source,
          h, map_movement, map_writing, map_head, Tape.write_self]

/-- The encoded table has precisely the same termination domain from any
macro configuration. -/
theorem source_eval_dom (c : TM0Macro.Cfg Γ Λ) :
    (StateTransition.eval (sourceNext (source M eq ea)) (encodeCfg M eq ea c)).Dom ↔
      (StateTransition.eval (next M) c).Dom := by
  apply StateTransition.tr_eval_dom (tr := fun a b => encodeCfg M eq ea a = b) _ rfl
  intro a b hab
  subst b
  cases hn : next M a with
  | none =>
    simpa [hn] using (source_step_map M eq ea a).symm
  | some d =>
    refine ⟨encodeCfg M eq ea d, rfl, Relation.TransGen.single ?_⟩
    simpa [hn] using (source_step_map M eq ea a).symm

/-- The source starts with the translated input under the head. -/
theorem encode_start (input : List Γ) :
    encodeCfg M eq ea (embed (TM0.init input)) =
      ordinaryStart (source M eq ea).machine (input.map ea) := by
  letI : Inhabited (Fin (k + 1)) := ⟨(source M eq ea).machine.blank⟩
  change TM0.Cfg.mk _ _ = TM0.Cfg.mk _ _
  congr 1
  exact @Tape.map_mk₁ Γ (Fin (k + 1)) _ ⟨(source M eq ea).machine.blank⟩
    (alphabetMap M eq ea) input

/-- A finite-control TM0 and its constructed Fin-indexed source halt on
exactly the same inputs. -/
theorem source_halts_iff (input : List Γ) :
    Pcp5Lean.EndToEnd.sourceHalts (source M eq ea) (input.map ea) ↔
      (TM0.eval M input).Dom := by
  rw [source_halts_iff_eval_dom, ← encode_start M eq ea]
  rw [source_eval_dom, TM0Macro.eval_dom_iff]
  rfl

end Pcp5Lean.PCP5Problem.FiniteMacro
