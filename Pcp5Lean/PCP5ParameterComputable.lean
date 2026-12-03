import Pcp5Lean.PCP5TilesComputable

/-! Effective binary encoding and composition with the five-tile assembly.
The source-to-word construction remains a separate obligation. -/

set_option maxHeartbeats 1600000
namespace Pcp5Lean.PCP5Problem

open Pcp5Lean.EndToEnd Section2Halting
attribute [local irreducible] Pcp5Lean.EndToEnd.program Pcp5Lean.EndToEnd.word Pcp5Lean.EndToEnd.pairs

private def letterEquiv : Pcp5Lean.Letter ≃ Bool where
  toFun | .b => false | .c => true
  invFun | false => .b | true => .c
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

instance : Primcodable Pcp5Lean.Letter := Primcodable.ofEquiv Bool letterEquiv

private instance : Finite Pcp5Lean.Letter := Finite.of_injective letterEquiv letterEquiv.injective

theorem encode_word_primrec : Primrec (fun x : ℕ × List Pcp5Lean.Letter =>
    Pcp5Lean.encode x.1 x.2) := by
  let α := ℕ × List Pcp5Lean.Letter
  have zeros : Primrec (fun x : α × Pcp5Lean.Letter => List.replicate x.1.1 false) :=
    (replicate_primrec false).comp (Primrec.fst.comp Primrec.fst)
  have block : Primrec (fun x : α × Pcp5Lean.Letter =>
      [true] ++ List.replicate x.1.1 false ++ [true]) :=
    Primrec.list_append.comp (Primrec.list_append.comp (Primrec.const [true]) zeros)
      (Primrec.const [true])
  have test : Primrec (fun x : α × Pcp5Lean.Letter => letterEquiv x.2) :=
    (Primrec.dom_finite letterEquiv).comp Primrec.snd
  have code : Primrec₂ (fun x : α => Pcp5Lean.codeLetter x.1) := by
    have h := Primrec.cond test (Primrec.const [true]) block
    apply h.of_eq
    rintro ⟨x, l⟩
    cases l <;> rfl
  exact Primrec.list_flatMap Primrec.snd code

/-- The exact final parameter tuple is primitive recursive once the period and
compiled word are given. -/
theorem parameters_primrec : Primrec (fun x : ℕ × List Pcp5Lean.Letter =>
    (10 * x.1, (x.2 ++ [Pcp5Lean.Letter.b]).length + 99,
      Pcp5Lean.encode (10 * x.1) x.2)) := by
  let α := ℕ × List Pcp5Lean.Letter
  have beta : Primrec (fun x : α => 10 * x.1) :=
    Primrec.nat_mul.comp (Primrec.const 10) Primrec.fst
  have len : Primrec (fun x : α => (x.2 ++ [Pcp5Lean.Letter.b]).length + 99) :=
    Primrec.nat_add.comp (Primrec.list_length.comp
      (Primrec.list_append.comp Primrec.snd (Primrec.const [_]))) (Primrec.const 99)
  have enc : Primrec (fun x : α => Pcp5Lean.encode (10 * x.1) x.2) :=
    encode_word_primrec.comp (beta.pair Primrec.snd)
  exact beta.pair (len.pair enc)

/-- Composition discharges the table and binary code interface, leaving only
computability of the source period and the compiled word. -/
theorem pairs_computable_of_word {α : Type*} [Primcodable α] {m k : ℕ}
    (machine : α → HaltingMachine m k) (input : α → List (Fin (k + 1)))
    (period : Computable (fun a => (program (machine a)).period))
    (compiledWord : Computable (fun a => word (machine a) (input a))) :
    Computable (fun a => pairs (machine a) (input a)) := by
  have source : Computable (fun a => ((program (machine a)).period,
      word (machine a) (input a))) := period.pair compiledWord
  have params : Computable (fun a => (10 * (program (machine a)).period,
      ((word (machine a) (input a)) ++ [Pcp5Lean.Letter.b]).length + 99,
      Pcp5Lean.encode (10 * (program (machine a)).period) (word (machine a) (input a)))) :=
    parameters_primrec.to_comp.comp source
  have assembled : Computable (fun a => assemble (10 * (program (machine a)).period)
      (((word (machine a) (input a)) ++ [Pcp5Lean.Letter.b]).length + 99)
      (Pcp5Lean.encode (10 * (program (machine a)).period) (word (machine a) (input a)))) :=
    assemble_computable.comp params
  apply assembled.of_eq
  intro a
  exact (pairs_eq_assemble (machine a) (input a)).symm

/-- The natural-number instance encoding adds no further effectiveness premise. -/
theorem encoded_pairs_computable_of_word {α : Type*} [Primcodable α] {m k : ℕ}
    (machine : α → HaltingMachine m k) (input : α → List (Fin (k + 1)))
    (period : Computable (fun a => (program (machine a)).period))
    (compiledWord : Computable (fun a => word (machine a) (input a))) :
    Computable (fun a => encodeInstance (pairs (machine a) (input a))) :=
  encode_instance_computable.comp (pairs_computable_of_word machine input period compiledWord)

end Pcp5Lean.PCP5Problem
