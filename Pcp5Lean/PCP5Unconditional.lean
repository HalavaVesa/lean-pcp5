import Pcp5Lean.PCP5SupportedTM0

/-! Instantiation of the fixed-source reduction by a universal TM0. -/

namespace Pcp5Lean.PCP5Problem

open Turing Section2Halting Pcp5Lean.EndToEnd

noncomputable def controlCode {Λ : Type} : TM0Macro.Control Λ → Option (Bool × Λ)
  | .normal q => some (false, q)
  | .returnLeft q => some (true, q)
  | .terminal => none

theorem controlCode_injective {Λ : Type} : Function.Injective (@controlCode Λ) := by
  intro x y h
  cases x <;> cases y <;> simp_all [controlCode]

noncomputable instance controlFinite {Λ : Type} [Finite Λ] : Finite (TM0Macro.Control Λ) :=
  Finite.of_injective controlCode controlCode_injective

/-- Every finite-alphabet, finite-control TM0 can be packaged into a
Fin-indexed source machine with a primitive-recursive input map. -/
theorem finite_tm0_to_source {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ]
    [Primcodable Γ] [Finite Γ] [Finite Λ] (M : TM0.Machine Γ Λ) :
    ∃ (m k : ℕ) (H : HaltingMachine m k) (input : List Γ → List (Fin (k + 1))),
      Primrec input ∧ ∀ xs, sourceHalts H (input xs) ↔ (TM0.eval M xs).Dom := by
  classical
  letI : Fintype Γ := Fintype.ofFinite Γ
  letI : Fintype (TM0Macro.Control Λ) := Fintype.ofFinite _
  letI : Inhabited (TM0Macro.Control Λ) := ⟨.terminal⟩
  let m := Fintype.card (TM0Macro.Control Λ) - 1
  let k := Fintype.card Γ - 1
  have hm : Fintype.card (TM0Macro.Control Λ) = m + 1 := by
    have h := Fintype.card_pos (α := TM0Macro.Control Λ)
    dsimp [m]; omega
  have hk : Fintype.card Γ = k + 1 := by
    have h := Fintype.card_pos (α := Γ)
    dsimp [k]; omega
  let eq : TM0Macro.Control Λ ≃ Fin (m + 1) :=
    (Fintype.equivFin _).trans (finCongr hm)
  let ea : Γ ≃ Fin (k + 1) := (Fintype.equivFin _).trans (finCongr hk)
  refine ⟨m, k, FiniteMacro.source M eq ea, fun xs => xs.map ea, ?_, ?_⟩
  · exact Primrec.list_map Primrec.id ((Primrec.dom_finite ea).comp Primrec.snd).to₂
  · exact FiniteMacro.source_halts_iff M eq ea

/-- PCP solvability for five-entry lists is not computable. -/
theorem encoded_solvable_not_computable : ¬ ComputablePred EncodedSolvable := by
  classical
  obtain ⟨c, hc⟩ := exists_universal_supported_tm0
  letI : Inhabited PartrecToTM2.Λ' :=
    ⟨PartrecToTM2.trNormal c PartrecToTM2.Cont'.halt⟩
  let M := TM1to0.tr (TM2to1.tr PartrecToTM2.tr)
  obtain ⟨S, hs⟩ := universal_tm0_finite_support c
  letI : Inhabited {q // q ∈ S} := SupportedTM0.supportInhabited M S hs
  let M' := SupportedTM0.finiteMachine M S hs
  obtain ⟨m, k, H, input, hi, he⟩ := finite_tm0_to_source M'
  let init : Nat.Partrec.Code → List UniversalAlphabet := fun x =>
    TM2to1.trInit PartrecToTM2.K'.main (PartrecToTM2.trList [Encodable.encode x])
  have input_comp : Computable (fun x => input (init x)) :=
    (hi.comp universal_tm0_input_primrec).to_comp
  apply encoded_not_computable_of_fixed_simulation H (fun x => input (init x)) input_comp
  intro x
  have h₁ := hc x
  have h₂ := SupportedTM0.finiteMachine_eval_dom M S hs (init x)
  have h₃ := he (init x)
  exact h₁.symm.trans (h₂.symm.trans h₃.symm)

/-- The standalone five-entry binary PCP problem is unconditionally
noncomputable; entries need not be distinct and solution sequences are nonempty. -/
theorem solvable_not_computable : ¬ ComputablePred Solvable := by
  intro h
  exact encoded_solvable_not_computable (encoded_iff_instance_computable.mpr h)

end Pcp5Lean.PCP5Problem
