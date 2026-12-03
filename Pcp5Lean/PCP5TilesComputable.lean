import Pcp5Lean.PCP5Encoding

/-! Primitive-recursive assembly of the article's five pairs once β, L and
the encoded word V are supplied. This isolates, but does not discharge, the
computability of the source-to-track compiler. -/
set_option maxHeartbeats 1600000
namespace Pcp5Lean.PCP5Problem

open Pcp5Lean.EndToEnd Section2Halting

/-- Exact table in article order, taking the binary-encoded production V. -/
def assemble (β L : ℕ) (V : List Bool) : Instance :=
  let B := [true] ++ List.replicate β false ++ [true]
  [([true], [true] ++ V ++ [true, false]),
   (B, [true, true, false]), (B, [false]), ([true], [false]),
   ([true] ++ List.replicate β false ++ List.replicate L true,
     List.replicate L true)]

theorem pairs_eq_assemble {m k : ℕ} (H : HaltingMachine m k)
    (input : List (Fin (k + 1))) :
    pairs H input = assemble (10 * (program H).period)
      ((word H input ++ [Pcp5Lean.Letter.b]).length + 99)
      (Pcp5Lean.encode (10 * (program H).period) (word H input)) := by
  rfl

theorem replicate_primrec (b : Bool) : Primrec (fun n => List.replicate n b) := by
  have h : Primrec (fun n : ℕ => (List.range n).map (fun _ => b)) :=
    Primrec.list_map Primrec.list_range (Primrec.const b)
  apply h.of_eq
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp [List.range_succ, ih, List.replicate_succ']

/-- The final fixed five-entry table is primitive recursive in its numeric
parameters and its binary word. -/
theorem assemble_primrec : Primrec (fun x : ℕ × ℕ × List Bool => assemble x.1 x.2.1 x.2.2) := by
  let α := ℕ × ℕ × List Bool
  have beta : Primrec (fun x : α => x.1) := Primrec.fst
  have len : Primrec (fun x : α => x.2.1) := Primrec.fst.comp Primrec.snd
  have word : Primrec (fun x : α => x.2.2) := Primrec.snd.comp Primrec.snd
  have zeros : Primrec (fun x : α => List.replicate x.1 false) :=
    (replicate_primrec false).comp beta
  have ones : Primrec (fun x : α => List.replicate x.2.1 true) :=
    (replicate_primrec true).comp len
  have B : Primrec (fun x : α => [true] ++ List.replicate x.1 false ++ [true]) :=
    Primrec.list_append.comp (Primrec.list_append.comp (Primrec.const [true]) zeros)
      (Primrec.const [true])
  have upperF : Primrec (fun x : α => [true] ++ List.replicate x.1 false ++
      List.replicate x.2.1 true) :=
    Primrec.list_append.comp (Primrec.list_append.comp (Primrec.const [true]) zeros) ones
  have lowerA : Primrec (fun x : α => [true] ++ x.2.2 ++ [true, false]) :=
    Primrec.list_append.comp (Primrec.list_append.comp (Primrec.const [true]) word)
      (Primrec.const [true, false])
  have pA := (Primrec.const [true]).pair lowerA
  have pBp := B.pair (Primrec.const [true, true, false])
  have pBm := B.pair (Primrec.const [false])
  have pCm : Primrec (fun _ : α => ([true], [false])) := Primrec.const _
  have pF := upperF.pair ones
  exact Primrec.list_cons.comp pA (Primrec.list_cons.comp pBp
    (Primrec.list_cons.comp pBm (Primrec.list_cons.comp pCm
      (Primrec.list_cons.comp pF (Primrec.const [])))))

theorem assemble_computable :
    Computable (fun x : ℕ × ℕ × List Bool => assemble x.1 x.2.1 x.2.2) :=
  assemble_primrec.to_comp

end Pcp5Lean.PCP5Problem
