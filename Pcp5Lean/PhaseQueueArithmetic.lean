import Mathlib

/-! Arithmetic only: conditional on the FIFO traversal and row-length
hypotheses described in PHASE_QUEUE_CONTRACT.md. This does not prove those
hypotheses, the table transcription, or reachability. -/
namespace PhaseQueueArithmetic

/-- If K is a positive power of two, its parity is odd exactly at K=1.
The test-phase parity (K+c) agrees with the intended one-counter test
exactly when the number c of short counters before the state is even. -/
theorem prefix_parity_test (K c : Nat) (hK : K % 2 = 1 ↔ K = 1) :
    (((K + c) % 2 = 1 ↔ K = 1) ↔ c % 2 = 0) := by
  omega

/-- For this candidate, a full-period tape prefix and the initial even
capacity put the state and its appended test at the lower phase. -/
theorem replay_comparison :
    0 % 2 = 0 ∧ (16 + 0) % 2 = 0 ∧
    1 % 2 = 1 ∧ (1 + 1) % 2 = 0 := by
  decide

end PhaseQueueArithmetic
