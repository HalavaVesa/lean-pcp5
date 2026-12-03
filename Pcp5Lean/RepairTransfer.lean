import Pcp5Lean.DoublingRepair

/-! Transfer across the two-row repair, requiring avoidance only when a one is
actually read. Zero bits at either modified PC are allowed. -/
namespace Pcp5Lean.Simulation.DoublingRepair
open Pcp5Lean.Simulation Pcp5Lean.Simulation.Stage1 Pcp5Lean.Simulation.Stage32

/-- If every strict prefix of the original run avoids firing at the two changed
rows, the identical physical run is safe in the repair. This does not prove
that any particular compiler phase satisfies the avoidance premise. -/
theorem transfer_avoiding_changed_rows (N : ℕ) (rules : Stage3.Rules) {n : ℕ}
    {a b : CyclicConfig (Stage32.program N rules)}
    (run : SafeRun (Stage32.program N rules) (Stage32.halt N rules) n a b)
    (avoid : ∀ k < n, ∀ c, CyclicRun (Stage32.program N rules) k a c →
      (c.pc.val = 45 ∨ c.pc.val = 46) → ¬ ∃ tail, c.queue = true :: tail) :
    SafeRun (program N rules) (halt N rules) n ⟨a.pc, a.queue⟩ ⟨b.pc, b.queue⟩ := by
  induction run with
  | zero => exact SafeRun.zero _
  | @cons n a d b safe step rest ih =>
    have first := avoid 0 (by omega) a (CyclicRun.zero a)
    have step' : CyclicStep (program N rules) ⟨a.pc, a.queue⟩ ⟨d.pc, d.queue⟩ := by
      cases step with
      | read pc bit tail =>
        have adv : advancePC (program N rules) pc = advancePC (Stage32.program N rules) pc := by
          apply Fin.ext; rfl
        cases bit with
        | false => simpa [adv] using CyclicStep.read (P := program N rules) pc false tail
        | true =>
          have h45 : pc.val ≠ 45 := by
            intro h; exact first (Or.inl h) ⟨tail, rfl⟩
          have h46 : pc.val ≠ 46 := by
            intro h; exact first (Or.inr h) ⟨tail, rfl⟩
          simpa [adv, unchanged N rules pc h45 h46] using
            CyclicStep.read (P := program N rules) pc true tail
    have safe' : ¬ Fires (program N rules) (halt N rules) ⟨a.pc, a.queue⟩ := by
      intro ⟨hp, hs⟩
      apply safe
      exact ⟨hp, hs⟩
    apply SafeRun.cons safe' step'
    apply ih
    intro k hk c pref
    exact avoid (k+1) (by omega) c (CyclicRun.cons step pref)

end Pcp5Lean.Simulation.DoublingRepair
