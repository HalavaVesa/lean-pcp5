import Pcp5Lean.PCP5PaddingComputable

/-! Primitive-recursive components of the fixed-period track compiler. -/

namespace Pcp5Lean.PCP5Problem

open Pcp5Lean.Simulation

private def simLetterEquiv : Pcp5Lean.Simulation.Letter ≃ Bool where
  toFun | .b => false | .c => true
  invFun | false => .b | true => .c
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

instance : Primcodable Pcp5Lean.Simulation.Letter := Primcodable.ofEquiv Bool simLetterEquiv
private instance : Finite Pcp5Lean.Simulation.Letter :=
  Finite.of_injective simLetterEquiv simLetterEquiv.injective

/-- All ordinary, padding and exceptional track positions can be looked up
primitive-recursively when the cyclic program is fixed. -/
theorem fixed_find_assignment_primrec (p : ℕ) : Primrec (findAssignment p) := by
  let xs := trackAssignments p
  have index : Primrec (fun x : ℕ × (ℕ × ℕ) => trackIndex p x.2.1 x.2.2) := by
    have a : Primrec (fun x : ℕ × (ℕ × ℕ) => 1 + 10 * p - 10 * x.2.1 + 10 * p - x.2.2) :=
      Primrec.nat_sub.comp
        (Primrec.nat_add.comp
          (Primrec.nat_sub.comp (Primrec.const (1 + 10*p))
            (Primrec.nat_mul.comp (Primrec.const 10) (Primrec.fst.comp Primrec.snd)))
          (Primrec.const (10*p))) (Primrec.snd.comp Primrec.snd)
    exact Primrec.nat_mod.comp a (Primrec.const (10*p))
  have pred : Primrec₂ (fun j : ℕ => fun x : ℕ × ℕ => trackIndex p x.1 x.2 == j) :=
    Primrec.beq.comp index Primrec.fst
  have idx : Primrec (fun j : ℕ => xs.findIdx (fun x => trackIndex p x.1 x.2 == j)) :=
    Primrec.list_findIdx (Primrec.const xs) pred
  have h := Primrec.list_getElem?.comp (Primrec.const xs) idx
  apply h.of_eq
  intro j
  exact (List.find?_eq_getElem?_findIdx).symm

/-- Construction of each short ordinary input encoding is primitive recursive. -/
theorem short_bits_primrec : Primrec shortBits := by
  have f : Primrec (fun bit : Bool => if bit then short1 else short0) := Primrec.dom_bool _
  exact Primrec.list_flatMap Primrec.id (f.comp Primrec.snd).to₂

/-- Replication also works for a fixed letter of the intermediate alphabet. -/
theorem replicate_sim_letter_primrec (b : Pcp5Lean.Simulation.Letter) :
    Primrec (fun n => List.replicate n b) := by
  have h : Primrec (fun n : ℕ => (List.range n).map (fun _ => b)) :=
    Primrec.list_map Primrec.list_range (Primrec.const b)
  apply h.of_eq
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp [List.range_succ, ih, List.replicate_succ']

/-- Ordinary read rows, before their optional first-letter deletion. -/
theorem fixed_ordinary_read_primrec (p : ℕ) :
    Primrec (fun x : ℕ × ℕ × List Bool => ordinaryRead p x.1 x.2.1 x.2.2) := by
  let α := ℕ × ℕ × List Bool
  have s : Primrec (fun x : α => x.1) := Primrec.fst
  have m : Primrec (fun x : α => x.2.1) := Primrec.fst.comp Primrec.snd
  have v : Primrec (fun x : α => x.2.2) := Primrec.snd.comp Primrec.snd
  have eq : PrimrecPred (fun x : α => x.2.1 = 0) := Primrec.eq.comp m (Primrec.const 0)
  have bonus : Primrec (fun x : α => if x.2.1 = 0 then 1 else 0) :=
    Primrec.ite eq (Primrec.const 1) (Primrec.const 0)
  have n : Primrec (fun x : α => x.1 + (if x.2.1 = 0 then 1 else 0) - 11*p - 11*x.2.2.length) :=
    Primrec.nat_sub.comp (Primrec.nat_sub.comp (Primrec.nat_add.comp s bonus) (Primrec.const (11*p)))
      (Primrec.nat_mul.comp (Primrec.const 11) (Primrec.list_length.comp v))
  exact Primrec.list_append.comp
    (Primrec.list_append.comp (Primrec.const ((List.replicate p shortE).flatten))
      (short_bits_primrec.comp v)) ((replicate_sim_letter_primrec .c).comp n)

theorem fixed_ordinary_row_primrec (p : ℕ) :
    Primrec (fun x : ℕ × ℕ × List Bool => ordinaryRow p x.1 x.2.1 x.2.2) := by
  let α := ℕ × ℕ × List Bool
  have read : Primrec (fun x : α => ordinaryRead p x.1 x.2.1 x.2.2) :=
    fixed_ordinary_read_primrec p
  have eq : PrimrecPred (fun x : α => x.2.1 = 0) :=
    Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 0)
  exact Primrec.ite eq (Primrec.list_drop.comp (Primrec.const 1) read) read

theorem fixed_input_row_primrec (p : ℕ) :
    Primrec (fun x : ℕ × List Bool => inputRow p x.1 x.2) := by
  let α := ℕ × List Bool
  have n : Primrec (fun x : α => x.1 - (10*p-2) - 11*x.2.length - 11*p) :=
    Primrec.nat_sub.comp
      (Primrec.nat_sub.comp (Primrec.nat_sub.comp Primrec.fst (Primrec.const (10*p-2)))
        (Primrec.nat_mul.comp (Primrec.const 11) (Primrec.list_length.comp Primrec.snd)))
      (Primrec.const (11*p))
  exact Primrec.list_append.comp
    (Primrec.list_append.comp
      (Primrec.list_append.comp (Primrec.const (List.replicate (10*p-2) Pcp5Lean.Simulation.Letter.b))
        (short_bits_primrec.comp Primrec.snd)) ((replicate_sim_letter_primrec .c).comp n))
    (Primrec.const ((List.replicate p shortE).flatten))

theorem fixed_assigned_row_primrec (p h : ℕ) (app : ℕ → List Bool)
    (apppr : Primrec app) :
    Primrec (fun x : ℕ × ℕ × ℕ => assignedRow p x.1 h app x.2.1 x.2.2) := by
  let α := ℕ × ℕ × ℕ
  have s : Primrec (fun x : α => x.1) := Primrec.fst
  have m : Primrec (fun x : α => x.2.1) := Primrec.fst.comp Primrec.snd
  have a : Primrec (fun x : α => x.2.2) := Primrec.snd.comp Primrec.snd
  have a0 : PrimrecPred (fun x : α => x.2.2 = 0) := Primrec.eq.comp a (Primrec.const 0)
  have a8 : PrimrecPred (fun x : α => x.2.2 = 8) := Primrec.eq.comp a (Primrec.const 8)
  have mh : PrimrecPred (fun x : α => x.2.1 = h) := Primrec.eq.comp m (Primrec.const h)
  have v : Primrec (fun x : α => if x.2.2 = 8 then app x.2.1 else []) :=
    Primrec.ite a8 (apppr.comp m) (Primrec.const [])
  have ordinary : Primrec (fun x : α => ordinaryRow p x.1 x.2.1
      (if x.2.2 = 8 then app x.2.1 else [])) :=
    (fixed_ordinary_row_primrec p).comp (s.pair (m.pair v))
  have special : Primrec (fun x : α => Pcp5Lean.Simulation.Letter.b ::
      List.replicate (x.1-1) Pcp5Lean.Simulation.Letter.c) :=
    Primrec.list_cons.comp (Primrec.const _) ((replicate_sim_letter_primrec .c).comp
      (Primrec.nat_sub.comp s (Primrec.const 1)))
  exact Primrec.ite a0 ((replicate_sim_letter_primrec .c).comp s)
    (Primrec.ite (a8.and mh) special ordinary)

/-- A track row, including failed assignment lookup and the input row. -/
theorem fixed_compiled_track_primrec (p h : ℕ) (app : ℕ → List Bool)
    (apppr : Primrec app) :
    Primrec (fun x : ℕ × List Bool × ℕ => compiledTrack p x.1 h app x.2.1 x.2.2) := by
  let α := ℕ × List Bool × ℕ
  have s : Primrec (fun x : α => x.1) := Primrec.fst
  have w : Primrec (fun x : α => x.2.1) := Primrec.fst.comp Primrec.snd
  have j : Primrec (fun x : α => x.2.2) := Primrec.snd.comp Primrec.snd
  have found : Primrec (fun x : α => findAssignment p x.2.2) :=
    (fixed_find_assignment_primrec p).comp j
  have jeq : PrimrecPred (fun x : α => x.2.2 = 10*p-1) :=
    Primrec.eq.comp j (Primrec.const _)
  have nonecase : Primrec (fun x : α => if x.2.2 = 10*p-1 then inputRow p x.1 x.2.1
      else List.replicate x.1 Pcp5Lean.Simulation.Letter.b) :=
    Primrec.ite jeq ((fixed_input_row_primrec p).comp (s.pair w))
      ((replicate_sim_letter_primrec .b).comp s)
  have somecase : Primrec₂ (fun x : α => fun y : ℕ × ℕ => assignedRow p x.1 h app y.1 y.2) := by
    change Primrec (fun t : α × (ℕ × ℕ) => assignedRow p t.1.1 h app t.2.1 t.2.2)
    exact (fixed_assigned_row_primrec p h app apppr).comp
      ((s.comp Primrec.fst).pair ((Primrec.fst.comp Primrec.snd).pair (Primrec.snd.comp Primrec.snd)))
  apply (Primrec.option_casesOn found nonecase somecase).of_eq
  intro x
  unfold compiledTrack
  cases findAssignment p x.2.2 with
  | none => rfl
  | some y => cases y; rfl

/-- The complete row-major track production is effective in padding and seed. -/
theorem fixed_compiled_production_primrec (p h : ℕ) (app : ℕ → List Bool)
    (apppr : Primrec app) :
    Primrec (fun x : ℕ × List Bool => compiledProduction p x.1 h app x.2) := by
  let α := ℕ × List Bool
  have s : Primrec (fun x : α => x.1) := Primrec.fst
  have w : Primrec (fun x : α => x.2) := Primrec.snd
  have indices : Primrec (fun x : α => List.range (x.1 * (10*p))) :=
    Primrec.list_range.comp (Primrec.nat_mul.comp s (Primrec.const (10*p)))
  have entry : Primrec₂ (fun x : α => fun i : ℕ =>
      (compiledTrack p x.1 h app x.2 (i % (10*p)))[i / (10*p)]?.getD
        Pcp5Lean.Simulation.Letter.b) := by
    change Primrec (fun t : α × ℕ =>
      (compiledTrack p t.1.1 h app t.1.2 (t.2 % (10*p)))[t.2 / (10*p)]?.getD
        Pcp5Lean.Simulation.Letter.b)
    have row := (fixed_compiled_track_primrec p h app apppr).comp
      ((s.comp Primrec.fst).pair ((w.comp Primrec.fst).pair
        (Primrec.nat_mod.comp Primrec.snd (Primrec.const (10*p)))))
    exact Primrec.option_getD.comp
      (Primrec.list_getElem?.comp row (Primrec.nat_div.comp Primrec.snd (Primrec.const (10*p))))
      (Primrec.const _)
  exact Primrec.list_map indices entry

end Pcp5Lean.PCP5Problem
