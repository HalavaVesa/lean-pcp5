import Pcp5Lean.PCP5SourceRunEval
import Mathlib.Data.Nat.Bits

/-! Primitive recursive binary numerals for the universal machine input. -/

namespace Pcp5Lean.PCP5Problem

/-- Mathlib's least-significant-bit-first binary numeral is primitive recursive. -/
theorem nat_bits_primrec : Primrec Nat.bits := by
  let g : Unit → List (List Bool) → Option (List Bool) := fun _ xs =>
    if xs.length = 0 then some []
    else xs[xs.length.div2]?.map (List.cons xs.length.bodd)
  have hg : Primrec₂ g := by
    dsimp [g]
    change Primrec (fun p : Unit × List (List Bool) => if p.2.length = 0 then some [] else p.2[p.2.length.div2]?.map (List.cons p.2.length.bodd))
    apply Primrec.ite (Primrec.eq.comp (Primrec.list_length.comp Primrec.snd) (Primrec.const 0))
      (Primrec.const (some []))
    apply Primrec.option_map
      (Primrec.list_getElem?.comp Primrec.snd
        (Primrec.nat_div2.comp (Primrec.list_length.comp Primrec.snd)))
    exact (Primrec.list_cons.comp
      (Primrec.nat_bodd.comp (Primrec.list_length.comp (Primrec.snd.comp Primrec.fst)))
      Primrec.snd).to₂
  have h := Primrec.nat_strong_rec (fun (_ : Unit) n => n.bits) hg (by
    intro a n
    by_cases hn : n = 0
    · subst n; simp [g]
    · have hl : n.div2 < n := by
        rw [Nat.div2_val]
        exact Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)
      have hb : n.div2 = 0 → n.bodd = true := by
        intro h
        have e := Nat.bit_bodd_div2 n
        rw [h] at e
        cases x : n.bodd <;> simp [x] at e ⊢
        exact (hn e.symm).elim
      have he : n.bits = n.bodd :: n.div2.bits := by
        conv_lhs => rw [← Nat.bit_bodd_div2 n]
        exact Nat.bits_append_bit _ _ hb
      simp [g, hn, List.getElem?_map, List.getElem?_range hl, he])
  exact h.comp (Primrec.const ()) Primrec.id

open Turing.PartrecToTM2

/-- The stack-machine numeral is the standard binary digit list, with the
machine's two digit symbols in place of booleans. -/
theorem trNat_eq_bits (n : ℕ) :
    trNat n = n.bits.map (fun b => if b then Γ'.bit1 else Γ'.bit0) := by
  have hp : ∀ p : PosNum, trPosNum p =
      (p : ℕ).bits.map (fun b => if b then Γ'.bit1 else Γ'.bit0) := by
    intro p
    induction p with
    | one => simp [trPosNum]
    | bit0 p ih =>
      rw [trPosNum, PosNum.cast_bit0]
      rw [show (p : ℕ) + (p : ℕ) = 2 * (p : ℕ) by omega]
      rw [Nat.bit0_bits]
      · simp [ih]
      · exact Nat.ne_of_gt (PosNum.to_nat_pos p)
    | bit1 p ih =>
      rw [trPosNum, PosNum.cast_bit1]
      rw [show (p : ℕ) + (p : ℕ) + 1 = 2 * (p : ℕ) + 1 by omega]
      simp [ih]
  have hn : ∀ x : Num, trNum x =
      (x : ℕ).bits.map (fun b => if b then Γ'.bit1 else Γ'.bit0) := by
    intro x
    cases x with
    | zero => rfl
    | pos p => exact hp p
  simpa [trNat, Num.to_of_nat] using hn (n : Num)

private def stackLetterEquiv : Γ' ≃ Fin 4 where
  toFun | .consₗ => 0 | .cons => 1 | .bit0 => 2 | .bit1 => 3
  invFun x := match x.val with
    | 0 => .consₗ | 1 => .cons | 2 => .bit0 | _ => .bit1
  left_inv x := by cases x <;> rfl
  right_inv x := by
    fin_cases x <;> rfl

instance : Primcodable Γ' := Primcodable.ofEquiv (Fin 4) stackLetterEquiv

/-- Mathlib's actual binary numeral translation is primitive recursive. -/
theorem trNat_primrec : Primrec trNat := by
  have d : Primrec (fun b : Bool => if b then Γ'.bit1 else Γ'.bit0) :=
    Primrec.dom_finite _
  have h := Primrec.list_map nat_bits_primrec (d.comp Primrec.snd).to₂
  exact h.of_eq fun n => (trNat_eq_bits n).symm

/-- The input stack representation of an arbitrary list of naturals is
primitive recursive, including its literal separators. -/
theorem trList_primrec : Primrec trList := by
  have f : Primrec (fun n : ℕ => trNat n ++ [Γ'.cons]) :=
    Primrec.list_append.comp trNat_primrec (Primrec.const _)
  have h := Primrec.list_flatMap Primrec.id (f.comp Primrec.snd).to₂
  apply h.of_eq
  intro xs
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa only [id_eq, Prod.snd, List.flatMap_cons, trList, List.append_assoc, List.singleton_append] using congrArg (fun l => trNat x ++ Γ'.cons :: l) ih

private def stackIndexEquiv : K' ≃ Fin 4 where
  toFun | .main => 0 | .rev => 1 | .aux => 2 | .stack => 3
  invFun x := match x.val with
    | 0 => .main | 1 => .rev | 2 => .aux | _ => .stack
  left_inv x := by cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

instance : Fintype K' := Fintype.ofEquiv (Fin 4) stackIndexEquiv.symm

/-- The finite alphabet of the actual TM0 emulator. -/
abbrev UniversalAlphabet := Turing.TM2to1.Γ' K' (fun _ => Γ')

noncomputable instance : Primcodable UniversalAlphabet :=
  Primcodable.ofEquiv (Fin (Fintype.card UniversalAlphabet))
    (Fintype.equivFin UniversalAlphabet)

/-- The stack-to-tape initialization is primitive recursive after any fixed
finite coding of its alphabet, with the actual bottom marker and reversal. -/
theorem universal_tm0_input_primrec : Primrec (fun c : Nat.Partrec.Code =>
    @Turing.TM2to1.trInit K' (fun _ => Γ') inferInstance K'.main
      (trList [Encodable.encode c])) := by
  have hstack : Primrec (fun c : Nat.Partrec.Code => trList [Encodable.encode c]) := by
    apply trList_primrec.comp
    exact Primrec.list_cons.comp Primrec.encode (Primrec.const [])
  let f : Γ' → UniversalAlphabet := fun a =>
    (false, Function.update (fun _ => none) K'.main (some a))
  have hmap : Primrec (fun c : Nat.Partrec.Code =>
      (trList [Encodable.encode c]).reverse.map f) :=
    Primrec.list_map (Primrec.list_reverse.comp hstack)
      ((Primrec.dom_finite f).comp Primrec.snd).to₂
  let bottom : UniversalAlphabet → UniversalAlphabet := fun a => (true, a.2)
  have hbottom : Primrec bottom := Primrec.dom_finite _
  have h := Primrec.list_cons.comp
    (hbottom.comp (Primrec.list_headI.comp hmap)) (Primrec.list_tail.comp hmap)
  exact h.of_eq (fun _ => rfl)

end Pcp5Lean.PCP5Problem
