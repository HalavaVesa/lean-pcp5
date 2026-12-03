import Pcp5Lean.PCP5SourceSeedComputable

/-! Effective padding for a fixed source machine. The finite sum of all
appendant lengths is constant because the machine and its period are fixed. -/

namespace Pcp5Lean.PCP5Problem

open Pcp5Lean.EndToEnd Pcp5Lean.Simulation Section2Halting

attribute [local irreducible] Pcp5Lean.EndToEnd.program Pcp5Lean.EndToEnd.seed
  Pcp5Lean.EndToEnd.app

/-- The cyclic period depends only on the finite state and symbol counts. -/
theorem fixed_period_primrec {α : Type*} [Primcodable α] {m k : ℕ}
    (H : HaltingMachine m k) : Primrec (fun _ : α => (program H).period) :=
  Primrec.const _

/-- The actual padding bound is primitive recursive in a fixed machine's input. -/
theorem fixed_padding_bound_primrec {m k : ℕ} (H : HaltingMachine m k) :
    Primrec (fun input => paddingBound (program H).period (app (program H))
      (Pcp5Lean.EndToEnd.seed H input).queue) := by
  let α := List (Fin (k + 1))
  let p := (program H).period
  let c := 2 * (10*p) + 3 + (10*p-2)
  let d := 11*p + 11 * ∑ j ∈ Finset.range p, (app (program H) j).length
  have len : Primrec (fun input : α => (Pcp5Lean.EndToEnd.seed H input).queue.length) :=
    Primrec.list_length.comp (cyclic_seed_queue_primrec H)
  have a : Primrec (fun input : α => c + 11 * (Pcp5Lean.EndToEnd.seed H input).queue.length) :=
    Primrec.nat_add.comp (Primrec.const c) (Primrec.nat_mul.comp (Primrec.const 11) len)
  have res := Primrec.nat_add.comp a (Primrec.const d)
  apply res.of_eq
  intro input
  simp only [paddingBound, c, d, p]
  omega

/-- The selected congruent padding, not merely the lower bound, is effective. -/
theorem fixed_padding_primrec {m k : ℕ} (H : HaltingMachine m k) :
    Primrec (padding H) := by
  have mult := Primrec.nat_mul.comp (fixed_padding_bound_primrec H)
    (Primrec.const (10 * (program H).period - 1))
  exact Primrec.nat_add.comp (Primrec.const 1) mult

/-- A fixed finite cyclic program has a primitive-recursive totalized table:
its rows can be precomputed into a finite list, including malformed indices. -/
theorem fixed_app_primrec (P : CyclicProgram) : Primrec (app P) := by
  let rows := (List.finRange P.period).map P.appendant
  have h : Primrec (fun n : ℕ => rows.getD n []) :=
    (Primrec.list_getD []).comp (Primrec.const rows) Primrec.id
  apply h.of_eq
  intro n
  by_cases hn : n < P.period
  · have hl : n < rows.length := by simp [rows, hn]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]
    simp [rows, app, hn]
  · have hl : rows.length ≤ n := by simp [rows]; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hl]
    simp [app, hn]

end Pcp5Lean.PCP5Problem
