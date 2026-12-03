import Pcp5Lean.PCP5FiniteMacro

/-! Restrict an infinite ambient TM0 control type to its finite support. -/

namespace Pcp5Lean.PCP5Problem.SupportedTM0

open Turing

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ]
variable (M : TM0.Machine Γ Λ) (S : Finset Λ)
variable (hs : TM0.Supports M S)

noncomputable def supportInhabited : Inhabited {q // q ∈ S} := ⟨⟨default, hs.1⟩⟩


/-- Total restriction of a control to the finite support. Off-support controls
are sent to the initial control; reachable controls never use that fallback. -/
noncomputable def restrictState (q : Λ) : {q // q ∈ S} := by
  classical
  exact if h : q ∈ S then ⟨q, h⟩ else ⟨default, hs.1⟩

@[simp] theorem restrictState_val (q : Λ) (hq : q ∈ S) :
    (restrictState M S hs q).val = q := by
  classical
  simp [restrictState, hq]

noncomputable def pointId : PointedMap Γ Γ := ⟨id, rfl⟩

noncomputable def finiteMachine :
    letI : Inhabited {q // q ∈ S} := supportInhabited M S hs
    TM0.Machine Γ {q // q ∈ S} := by
  letI : Inhabited {q // q ∈ S} := supportInhabited M S hs
  exact M.map pointId pointId (restrictState M S hs) Subtype.val

/-- Restricting to a support preserves termination on every tape input. -/
theorem finiteMachine_eval_dom (input : List Γ) :
    letI : Inhabited {q // q ∈ S} := supportInhabited M S hs
    (TM0.eval (finiteMachine M S hs) input).Dom ↔ (TM0.eval M input).Dom := by
  letI : Inhabited {q // q ∈ S} := supportInhabited M S hs
  let g : PointedMap Λ {q // q ∈ S} := ⟨restrictState M S hs, by
    apply Subtype.ext
    exact restrictState_val M S hs default hs.1⟩
  have h := TM0.Machine.map_respects M pointId pointId g Subtype.val hs
    (fun _ => rfl) (fun q hq => restrictState_val M S hs q hq)
  have i := TM0.map_init pointId g input
  have hi : (TM0.init input).q ∈ (S : Set Λ) := hs.1
  have d := StateTransition.tr_eval_dom h ⟨hi, rfl⟩
  have hi' : (TM0.init input).map pointId g = TM0.init input := by
    simpa [pointId] using i
  rw [hi'] at d
  exact d

end Pcp5Lean.PCP5Problem.SupportedTM0
