import Pcp5Lean.PCP5Problem

/-! Natural-number encoding of the standalone decision problem. Invalid codes
are decoded to the empty list, which is not a five-pair instance. -/
namespace Pcp5Lean.PCP5Problem

open Pcp5Lean.EndToEnd Section2Halting

/-- Mathlib's standard primitive-recursive list/product/Boolean encoding. -/
def encodeInstance (p : Instance) : ℕ := Encodable.encode p

/-- Total decoding: invalid codes do not designate a five-pair instance. -/
def decodeInstance (n : ℕ) : Instance :=
  (Encodable.decode n : Option Instance).getD []

def EncodedSolvable (n : ℕ) : Prop := Solvable (decodeInstance n)

@[simp] theorem decode_encode_instance (p : Instance) :
    decodeInstance (encodeInstance p) = p := by
  simp [decodeInstance, encodeInstance, Encodable.encodek]

theorem encode_instance_computable : Computable encodeInstance := Computable.encode

theorem decode_instance_computable : Computable decodeInstance :=
  Computable.option_getD Computable.decode (Computable.const [])

theorem invalid_code_unsolvable (n : ℕ)
    (h : (Encodable.decode n : Option Instance) = none) : ¬ EncodedSolvable n := by
  simp only [EncodedSolvable, decodeInstance, h, Option.getD_none, Solvable]
  simp

/-- Encoding and decoding induce reductions both ways, with exact semantics
also for malformed natural-number codes. -/
theorem instance_to_encoded : Solvable ≤₀ EncodedSolvable := by
  refine ⟨encodeInstance, encode_instance_computable, ?_⟩
  intro p
  simp [EncodedSolvable]

theorem encoded_to_instance : EncodedSolvable ≤₀ Solvable :=
  ⟨decodeInstance, decode_instance_computable, fun _ => Iff.rfl⟩

theorem encoded_iff_instance_computable :
    ComputablePred EncodedSolvable ↔ ComputablePred Solvable := by
  constructor
  · exact ComputablePred.computable_of_manyOneReducible instance_to_encoded
  · exact ComputablePred.computable_of_manyOneReducible encoded_to_instance

/-- Conditional encoded reduction. The only effectiveness premise is the
actual source-to-pair construction, not the output encoding. -/
theorem encoded_reduction_of_computable_family {α : Type*} [Primcodable α] {m k : ℕ}
    (machine : α → HaltingMachine m k) (input : α → List (Fin (k + 1)))
    (effective : Computable (fun a => pairs (machine a) (input a))) :
    (fun a => sourceHalts (machine a) (input a)) ≤₀ EncodedSolvable :=
  (reduction_of_computable_family machine input effective).trans instance_to_encoded

end Pcp5Lean.PCP5Problem
