import Pcp5Lean.PCP5FixedSourceComputable
import Mathlib.Computability.TuringMachine.ToPartrec

/-! A fixed Mathlib stack machine whose input is a code number. This is not yet
an ordinary source machine: TM2-to-TM0 and simultaneous-step recoding remain. -/

namespace Pcp5Lean.PCP5Problem

open Nat.Partrec (Code)

/-- Evaluates a code obtained from the standard natural number encoding at 0. -/
def universalZero (n : ℕ) : Part ℕ :=
  Nat.Partrec.Code.eval (Denumerable.ofNat Code n) 0

theorem universal_zero_partrec : Partrec universalZero :=
  Nat.Partrec.Code.eval_part.comp ((Computable.ofNat Code).comp Computable.id) (Computable.const 0)

/-- A single list-basis program works for every code number. -/
theorem exists_universal_list_program :
    ∃ c : Turing.ToPartrec.Code, ∀ n : ℕ,
      c.eval [n] = (fun x => [x]) <$> universalZero n := by
  have h : Nat.Partrec' (fun v : List.Vector ℕ 1 => universalZero v.head) :=
    Nat.Partrec'.part_iff₁.mpr universal_zero_partrec
  obtain ⟨c, hc⟩ := Turing.ToPartrec.Code.exists_code h
  refine ⟨c, fun n => ?_⟩
  have hh := hc (⟨[n], by simp⟩ : List.Vector ℕ 1)
  change c.eval [n] = (fun x => [x]) <$> universalZero n at hh
  exact hh

/-- Verified Mathlib TM2 execution of one fixed universal program, started with
an encoded code number, has precisely the desired halting domain. -/
theorem exists_universal_tm2 :
    ∃ c : Turing.ToPartrec.Code, ∀ x : Code,
      (StateTransition.eval (Turing.TM2.step Turing.PartrecToTM2.tr)
        (Turing.PartrecToTM2.init c [Encodable.encode x])).Dom ↔
      (Nat.Partrec.Code.eval x 0).Dom := by
  obtain ⟨c, hc⟩ := exists_universal_list_program
  refine ⟨c, fun x => ?_⟩
  rw [Turing.PartrecToTM2.tr_eval, hc]
  simp [universalZero]

/-- The fixed universal stack evaluator has a verified Post-Turing emulator.
The next bridge must encode its supported controls and simulate separate
write/move instructions. -/
theorem exists_universal_supported_tm0 :
    ∃ c : Turing.ToPartrec.Code,
      letI : Inhabited Turing.PartrecToTM2.Λ' :=
        ⟨Turing.PartrecToTM2.trNormal c Turing.PartrecToTM2.Cont'.halt⟩
      ∀ x : Code,
        (Turing.TM0.eval (Turing.TM1to0.tr (Turing.TM2to1.tr Turing.PartrecToTM2.tr))
          (Turing.TM2to1.trInit Turing.PartrecToTM2.K'.main
            (Turing.PartrecToTM2.trList [Encodable.encode x]))).Dom ↔
        (Nat.Partrec.Code.eval x 0).Dom := by
  obtain ⟨c, hc⟩ := exists_universal_tm2
  refine ⟨c, ?_⟩
  letI : Inhabited Turing.PartrecToTM2.Λ' :=
    ⟨Turing.PartrecToTM2.trNormal c Turing.PartrecToTM2.Cont'.halt⟩
  intro x
  rw [Turing.TM1to0.tr_eval]
  set_option backward.isDefEq.respectTransparency false in
    rw [Turing.TM2to1.tr_eval_dom]
  change (StateTransition.eval (Turing.TM2.step Turing.PartrecToTM2.tr)
    (Turing.TM2.init Turing.PartrecToTM2.K'.main
      (Turing.PartrecToTM2.trList [Encodable.encode x]))).Dom ↔ _
  have init_eq : Turing.TM2.init Turing.PartrecToTM2.K'.main
      (Turing.PartrecToTM2.trList [Encodable.encode x]) =
      Turing.PartrecToTM2.init c [Encodable.encode x] := by
    simp only [Turing.TM2.init, Turing.PartrecToTM2.init]
    congr 1
    funext q
    cases q <;> simp [Function.update, Turing.PartrecToTM2.K'.elim]
  rw [init_eq]
  exact hc x

/-- Mathlib supplies finite support for that very same fixed emulator. -/
theorem universal_tm0_finite_support (c : Turing.ToPartrec.Code) :
    letI : Inhabited Turing.PartrecToTM2.Λ' :=
      ⟨Turing.PartrecToTM2.trNormal c Turing.PartrecToTM2.Cont'.halt⟩
    ∃ S : Finset (Turing.TM1to0.Λ' (Turing.TM2to1.tr Turing.PartrecToTM2.tr)),
      Turing.TM0.Supports (Turing.TM1to0.tr (Turing.TM2to1.tr Turing.PartrecToTM2.tr)) S := by
  letI : Inhabited Turing.PartrecToTM2.Λ' :=
    ⟨Turing.PartrecToTM2.trNormal c Turing.PartrecToTM2.Cont'.halt⟩
  refine ⟨Turing.TM1to0.trStmts (Turing.TM2to1.tr Turing.PartrecToTM2.tr)
    (Turing.TM2to1.trSupp Turing.PartrecToTM2.tr
      (Turing.PartrecToTM2.codeSupp c Turing.PartrecToTM2.Cont'.halt)), ?_⟩
  apply Turing.TM1to0.tr_supports
  apply Turing.TM2to1.tr_supports
  exact Turing.PartrecToTM2.tr_supports c Turing.PartrecToTM2.Cont'.halt

end Pcp5Lean.PCP5Problem
