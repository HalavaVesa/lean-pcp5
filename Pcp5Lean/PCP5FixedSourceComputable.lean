import Pcp5Lean.PCP5TrackComputable
import Pcp5Lean.PCP5HardnessInterface

/-! Complete computability of the actual compiler for a fixed source machine. -/

set_option maxHeartbeats 1600000
namespace Pcp5Lean.PCP5Problem

open Pcp5Lean.EndToEnd Pcp5Lean.Simulation Section2Halting

attribute [local irreducible] Pcp5Lean.EndToEnd.program Pcp5Lean.EndToEnd.seed
  Pcp5Lean.EndToEnd.app Pcp5Lean.EndToEnd.padding

/-- Mapping the intermediate alphabet and deleting the last production letter
are primitive recursive. -/
theorem intermediate_to_word_primrec : Primrec (fun xs : List Pcp5Lean.Simulation.Letter =>
    (xs.map toBasicLetter).dropLast) := by
  have f : Primrec toBasicLetter := Primrec.dom_finite _
  have mapped : Primrec (fun xs : List Pcp5Lean.Simulation.Letter => xs.map toBasicLetter) :=
    Primrec.list_map Primrec.id (f.comp Primrec.snd).to₂
  have h := Primrec.list_take.comp
    (Primrec.nat_sub.comp (Primrec.list_length.comp mapped) (Primrec.const 1)) mapped
  exact h.of_eq (fun xs => List.dropLast_eq_take.symm)

/-- The actual compiled tag production prefix is primitive recursive for every
fixed finite source machine, as a function of its source input. -/
theorem fixed_word_primrec {m k : ℕ} (H : HaltingMachine m k) : Primrec (word H) := by
  let p := (program H).period
  let h := (halt H).val
  let f := app (program H)
  have prod := (fixed_compiled_production_primrec p h f (fixed_app_primrec (program H))).comp
    ((fixed_padding_primrec H).pair (cyclic_seed_queue_primrec H))
  have final := intermediate_to_word_primrec.comp prod
  exact final

/-- The concrete five-pair construction is computable for every fixed source. -/
theorem fixed_pairs_computable {m k : ℕ} (H : HaltingMachine m k) : Computable (pairs H) := by
  apply pairs_computable_of_word (fun _ => H) id
  · exact (fixed_period_primrec H).to_comp
  · exact fixed_word_primrec H |>.to_comp

/-- The exact natural-number output is computable on the fixed source alphabet. -/
theorem fixed_encoded_pairs_computable {m k : ℕ} (H : HaltingMachine m k) :
    Computable (fun input => encodeInstance (pairs H input)) :=
  encode_instance_computable.comp (fixed_pairs_computable H)

/-- Any computable input coding for a fixed source gives an unconditional
computable many-one reduction from that source's halting predicate. -/
theorem fixed_source_encoded_reduction {α : Type*} [Primcodable α] {m k : ℕ}
    (H : HaltingMachine m k) (input : α → List (Fin (k + 1)))
    (input_comp : Computable input) :
    (fun a => sourceHalts H (input a)) ≤₀ EncodedSolvable :=
  encoded_reduction_of_computable_family (fun _ => H) input
    ((fixed_pairs_computable H).comp input_comp)

/-- Only the actual simulation and computability of its input encoding remain. -/
theorem encoded_not_computable_of_fixed_simulation {m k : ℕ}
    (H : HaltingMachine m k) (input : Nat.Partrec.Code → List (Fin (k + 1)))
    (input_comp : Computable input)
    (simulation : ∀ c, (Nat.Partrec.Code.eval c 0).Dom ↔ sourceHalts H (input c)) :
    ¬ ComputablePred EncodedSolvable :=
  encoded_not_computable_of_code_simulation H input simulation
    ((fixed_pairs_computable H).comp input_comp)

end Pcp5Lean.PCP5Problem
