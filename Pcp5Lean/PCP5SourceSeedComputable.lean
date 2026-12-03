import Pcp5Lean.PCP5ParameterComputable

/-! Computability of the literal Section 2 initialization for a fixed source.
No effectiveness is claimed here for the later cyclic and track compilers. -/

namespace Pcp5Lean.PCP5Problem

open Section2Halting Section2Initialization Section2Boundary Section2BinaryWrites

/-- With a fixed alphabet, every one-hot frame is a map on a finite type. -/
theorem source_frame_primrec (k : ℕ) :
    Primrec (fun a : Fin (k + 1) => frame (cell a)) :=
  Primrec.dom_finite _

/-- The exact binary seed, including the special blank for an empty input and
both delimiters, is primitive recursive for each fixed source machine. -/
theorem source_binary_seed_primrec {m k : ℕ} (H : HaltingMachine m k) :
    Primrec (fun input => seed H.machine input) := by
  let f : Fin (k + 1) → List Bool := fun a => frame (cell a)
  let ends : List Bool := frame (rightEnd k) ++ frame (leftEnd k)
  have fpr : Primrec f := source_frame_primrec k
  have all : Primrec (fun input : List (Fin (k + 1)) => input.flatMap f) :=
    Primrec.list_flatMap Primrec.id (fpr.comp Primrec.snd).to₂
  have nonempty : Primrec₂ (fun (_ : List (Fin (k + 1))) (p : Fin (k + 1) × List (Fin (k + 1))) =>
      f p.1 ++ p.2.flatMap f ++ ends) := by
    change Primrec (fun x : List (Fin (k + 1)) × (Fin (k + 1) × List (Fin (k + 1))) =>
      f x.2.1 ++ x.2.2.flatMap f ++ ends)
    exact Primrec.list_append.comp
      (Primrec.list_append.comp (fpr.comp (Primrec.fst.comp Primrec.snd))
        (all.comp (Primrec.snd.comp Primrec.snd))) (Primrec.const ends)
  have h := Primrec.list_casesOn (Primrec.id : Primrec (id : List (Fin (k + 1)) → _))
    (Primrec.const (f H.machine.blank ++ ends)) nonempty
  apply h.of_eq
  intro input
  cases input <;> simp [Section2Initialization.seed, frames, f, ends, List.flatMap_map, List.append_assoc]

/-- The least power-of-two capacity used by the cyclic seed is primitive
recursive. This uses a bounded graph for the ceiling logarithm. -/
theorem clog_two_primrec : Primrec (Nat.clog 2) := by
  have pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have graph : PrimrecRel (fun n k : ℕ => Nat.clog 2 n = k) := by
    have a : PrimrecPred (fun x : ℕ × ℕ => x.1 ≤ 2 ^ x.2) :=
      Primrec.nat_le.comp Primrec.fst (pow.comp (Primrec.const 2) Primrec.snd)
    have b : PrimrecPred (fun x : ℕ × ℕ => x.1 ≤ 2 ^ (x.2 - 1)) :=
      Primrec.nat_le.comp Primrec.fst (pow.comp (Primrec.const 2)
        (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1)))
    have z : PrimrecPred (fun x : ℕ × ℕ => x.2 = 0) :=
      Primrec.eq.comp Primrec.snd (Primrec.const 0)
    apply (a.and (z.or b.not)).of_eq
    rintro ⟨n, k⟩
    simp only
    rw [← Nat.clog_le_iff_le_pow (by decide : 1 < 2),
      ← Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
    omega
  apply Primrec.of_graph ⟨id, Primrec.id, ?_⟩ graph
  intro n
  exact Nat.clog_le_of_le_pow (Nat.le_of_lt n.lt_two_pow_self)

theorem initial_capacity_primrec : Primrec (fun xs : List Bool =>
    Pcp5Lean.Simulation.Stage2.initialCapacity xs) := by
  have pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  exact pow.comp (Primrec.const 2) (clog_two_primrec.comp Primrec.list_length)

open Pcp5Lean.EndToEnd Pcp5Lean.Simulation Pcp5Lean.Simulation.Stage1
  Pcp5Lean.Simulation.Stage2 Pcp5Lean.Simulation.Stage3 Pcp5Lean.Simulation.Stage32
  Pcp5Lean.Simulation.StructuralFifo Pcp5Lean.Simulation.StructuralPrefixInvariant
  Pcp5Lean.Simulation.RepairedReachableCuts Section2StructuralNumbered

/-- Literal cyclic seed queue after the controller initialization. -/
theorem cyclic_seed_queue_eq {m k : ℕ} (H : HaltingMachine m k)
    (input : List (Fin (k + 1))) :
    (Pcp5Lean.EndToEnd.seed H input).queue =
      state1 (N m k) (number (entry : Number m k)) false ++
      symbols (N m k) (Section2Initialization.seed H.machine input) ++
      counters (N m k) (initialCapacity (Section2Initialization.seed H.machine input)) := by
  have keys (xs : List Bool) : tapes (N m k) (initialKeys xs) = symbols (N m k) xs := by
    simp only [tapes, initialKeys, symbols, List.flatMap_map]
    rfl
  simp [Pcp5Lean.EndToEnd.seed, configOf,
    Pcp5Lean.Simulation.StructuralReachableCuts.queueConfig, config, data, seedLayout,
    Section2StructuralNumbered.compile, binaryStart, interConfig, freshInter,
    keys, mixedWords, counters, symbols, List.flatMap_replicate, List.append_assoc]

/-- For a fixed source table, the repaired cyclic program's initial queue is
primitive recursive as a function of its source input. -/
theorem cyclic_seed_queue_primrec {m k : ℕ} (H : HaltingMachine m k) :
    Primrec (fun input => (Pcp5Lean.EndToEnd.seed H input).queue) := by
  let α := List (Fin (k + 1))
  let n := N m k
  have seedpr : Primrec (fun input : α => Section2Initialization.seed H.machine input) :=
    source_binary_seed_primrec H
  have sym : Primrec (fun input : α => symbols n (Section2Initialization.seed H.machine input)) := by
    have f : Primrec (symbol n) := Primrec.dom_bool _
    exact Primrec.list_flatMap seedpr (f.comp Primrec.snd).to₂
  have cap : Primrec (fun input : α => initialCapacity (Section2Initialization.seed H.machine input)) :=
    initial_capacity_primrec.comp seedpr
  have reps : Primrec (fun input : α => (List.range (initialCapacity
      (Section2Initialization.seed H.machine input))).map (fun _ => mu n)) :=
    Primrec.list_map (Primrec.list_range.comp cap) (Primrec.const (mu n))
  have ctr : Primrec (fun input : α => counters n (initialCapacity
      (Section2Initialization.seed H.machine input))) := by
    apply (Primrec.list_flatten.comp reps).of_eq
    intro input
    congr 1
    induction initialCapacity (Section2Initialization.seed H.machine input) with
    | zero => rfl
    | succ j ih => simp [List.range_succ, ih, List.replicate_succ']
  have total := Primrec.list_append.comp
    (Primrec.list_append.comp (Primrec.const (state1 n (number (entry : Number m k)) false)) sym) ctr
  exact total.of_eq (fun input => (cyclic_seed_queue_eq H input).symm)

end Pcp5Lean.PCP5Problem
