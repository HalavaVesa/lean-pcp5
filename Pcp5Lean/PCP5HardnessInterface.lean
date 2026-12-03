import Pcp5Lean.PCP5Encoding
import Mathlib.Computability.Halting

/-! An explicit bridge to Mathlib's established partial-recursive halting
problem. The simulation and effective compiler hypotheses are not proved here. -/
namespace Pcp5Lean.PCP5Problem

open Pcp5Lean.EndToEnd Section2Halting
open Nat.Partrec (Code)

/-- If a fixed finite source machine, fed with computably constructed input,
simulates Mathlib partial-recursive codes and its produced PCP instances are
computable, the encoded PCP(5) predicate is not computable.

Both substantive premises are explicit; this is not standalone hardness. -/
theorem encoded_not_computable_of_code_simulation {m k : ℕ}
    (H : HaltingMachine m k) (input : Code → List (Fin (k + 1)))
    (simulation : ∀ c, (Nat.Partrec.Code.eval c 0).Dom ↔ sourceHalts H (input c))
    (effective : Computable (fun c => pairs H (input c))) :
    ¬ ComputablePred EncodedSolvable := by
  intro decision
  apply ComputablePred.halting_problem 0
  apply ComputablePred.computable_of_manyOneReducible
    ((encoded_reduction_of_computable_family (fun _ => H) input effective)) at decision
  exact decision.of_eq (fun c => (simulation c).symm)

end Pcp5Lean.PCP5Problem
