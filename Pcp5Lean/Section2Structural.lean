import Pcp5Lean.Section2GlobalHalting

/-! Structural finite codes.  The bound is computed from constructor fields,
not by enumerating controls. -/
namespace Section2Structural
class Code (α : Type) where
  size : ℕ
  equiv : α ≃ Fin size

def sumCode {α β : Type} (a : Code α) (b : Code β) : Code (α ⊕ β) :=
  ⟨a.size + b.size, (Equiv.sumCongr a.equiv b.equiv).trans finSumFinEquiv⟩
def prodCode {α β : Type} (a : Code α) (b : Code β) : Code (α × β) :=
  ⟨a.size * b.size, (Equiv.prodCongr a.equiv b.equiv).trans finProdFinEquiv⟩
instance (n : ℕ) : Code (Fin n) := ⟨n, Equiv.refl _⟩
instance : Code PUnit := ⟨1, ⟨fun _ => 0, fun _ => PUnit.unit, by intro x; cases x; rfl, by intro x; exact (Fin.eq_zero x).symm⟩⟩
instance : Code Bool := ⟨2, ⟨fun b => if b then 1 else 0, fun i => i.val == 1,
  by intro b; cases b <;> rfl, by intro i; fin_cases i <;> rfl⟩⟩
instance {α β : Type} [a : Code α] [b : Code β] : Code (α ⊕ β) := sumCode a b
instance {α β : Type} [a : Code α] [b : Code β] : Code (α × β) := prodCode a b
instance {α : Type} [a : Code α] : Code (Option α) :=
  ⟨(sumCode a (inferInstance : Code PUnit)).size,
    (Equiv.optionEquivSumPUnit α).trans (sumCode a (inferInstance : Code PUnit)).equiv⟩
def via {α β : Type} [c : Code β] (e : α ≃ β) : Code α := ⟨c.size, e.trans c.equiv⟩

instance codeWrite (n : ℕ) : Code (Section2BinaryWrites.Write n) := via (show Section2BinaryWrites.Write n ≃ ((Fin (n+1)) ⊕ (Fin (n+1) × Fin (n+1))) from
  { toFun := fun x => match x with
    | .one x0 => Sum.inl (x0)
    | .two x0 x1 => Sum.inr ((x0, x1))
    invFun := fun x => match x with
    | Sum.inl (x0) => .one x0
    | Sum.inr (⟨x0, x1⟩) => .two x0 x1
    left_inv := by intro x; cases x <;> rfl
    right_inv := by
      intro x
      rcases x with x | x
      · rfl
      · rcases x with ⟨x0, x1⟩; rfl
  })

instance codeWriter (n : ℕ) : Code (Section2BinaryWrites.State n) := via (show Section2BinaryWrites.State n ≃ (PUnit ⊕ (Fin (n+2) × Section2BinaryDecoder.Control n) ⊕ (Section2BinaryWrites.Write n) ⊕ (Section2BinaryWrites.Write n × Fin (n+2)) ⊕ (Section2BinaryWrites.Write n × Fin (n+2)) ⊕ PUnit) from
  { toFun := fun x => match x with
    | .start => Sum.inl (PUnit.unit)
    | .scan x0 x1 => Sum.inr (Sum.inl ((x0, x1)))
    | .seek x0 => Sum.inr (Sum.inr (Sum.inl (x0)))
    | .skip x0 x1 => Sum.inr (Sum.inr (Sum.inr (Sum.inl ((x0, x1)))))
    | .write x0 x1 => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ((x0, x1))))))
    | .done => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (PUnit.unit)))))
    invFun := fun x => match x with
    | Sum.inl (_) => .start
    | Sum.inr (Sum.inl (⟨x0, x1⟩)) => .scan x0 x1
    | Sum.inr (Sum.inr (Sum.inl (x0))) => .seek x0
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (⟨x0, x1⟩)))) => .skip x0 x1
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (⟨x0, x1⟩))))) => .write x0 x1
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (_))))) => .done
    left_inv := by intro x; cases x <;> rfl
    right_inv := by
      intro x
      rcases x with x | x | x | x | x | x
      · cases x; rfl
      · rcases x with ⟨x0, x1⟩; rfl
      · rfl
      · rcases x with ⟨x0, x1⟩; rfl
      · rcases x with ⟨x0, x1⟩; rfl
      · cases x; rfl
  })

instance codeStateful (m n : ℕ) : Code (Section2StatefulWrites.State m n) := via (show Section2StatefulWrites.State m n ≃ ((Fin (m+1) × Fin (m+1) × Bool × Section2BinaryWrites.State n)) from
  { toFun := fun x => match x with
    | .mk x0 x1 x2 x3 => (x0, x1, x2, x3)
    invFun := fun x => match x with
    | ⟨x0, x1, x2, x3⟩ => .mk x0 x1 x2 x3
    left_inv := by intro x; cases x <;> rfl
    right_inv := by
      intro x
      rcases x with ⟨x0, x1, x2, x3⟩; rfl
  })

instance codeAction (m n : ℕ) : Code (Section2OrdinaryLatch.Action m n) := via (show Section2OrdinaryLatch.Action m n ≃ ((Fin (m+1) × Fin (n+1) × Bool)) from
  { toFun := fun x => match x with
    | .mk x0 x1 x2 => (x0, x1, x2)
    invFun := fun x => match x with
    | ⟨x0, x1, x2⟩ => .mk x0 x1 x2
    left_inv := by intro x; cases x <;> rfl
    right_inv := by
      intro x
      rcases x with ⟨x0, x1, x2⟩; rfl
  })

instance codeLatch (m n : ℕ) : Code (Section2OrdinaryLatch.State m n) := via (show Section2OrdinaryLatch.State m n ≃ ((Section2StatefulWrites.State m n × Section2OrdinaryLatch.Action m n)) from
  { toFun := fun x => match x with
    | .mk x0 x1 => (x0, x1)
    invFun := fun x => match x with
    | ⟨x0, x1⟩ => .mk x0 x1
    left_inv := by intro x; cases x <;> rfl
    right_inv := by
      intro x
      rcases x with ⟨x0, x1⟩; rfl
  })

instance codeScan (n : ℕ) : Code (Section2LeftScan.State n) := via (show Section2LeftScan.State n ≃ ((Option (Fin (n+1))) ⊕ (Bool × Option (Fin (n+1)) × Fin (n+2) × Section2BinaryDecoder.Control n) ⊕ (Option (Fin (n+1)))) from
  { toFun := fun x => match x with
    | .seek x0 => Sum.inl (x0)
    | .data x0 x1 x2 x3 => Sum.inr (Sum.inl ((x0, x1, x2, x3)))
    | .done x0 => Sum.inr (Sum.inr (x0))
    invFun := fun x => match x with
    | Sum.inl (x0) => .seek x0
    | Sum.inr (Sum.inl (⟨x0, x1, x2, x3⟩)) => .data x0 x1 x2 x3
    | Sum.inr (Sum.inr (x0)) => .done x0
    left_inv := by intro x; cases x <;> rfl
    right_inv := by
      intro x
      rcases x with x | x | x
      · rfl
      · rcases x with ⟨x0, x1, x2, x3⟩; rfl
      · rfl
  })

instance codeShift (n : ℕ) : Code (Section2LeftShift.State n) := via (show Section2LeftShift.State n ≃ ((Fin (n+1) × Fin (n+1)) ⊕ (Bool × Fin (n+1) × Fin (n+1) × Fin (n+2) × Section2BinaryDecoder.Control n) ⊕ PUnit) from
  { toFun := fun x => match x with
    | .boundary x0 x1 => Sum.inl ((x0, x1))
    | .data x0 x1 x2 x3 x4 => Sum.inr (Sum.inl ((x0, x1, x2, x3, x4)))
    | .done => Sum.inr (Sum.inr (PUnit.unit))
    invFun := fun x => match x with
    | Sum.inl (⟨x0, x1⟩) => .boundary x0 x1
    | Sum.inr (Sum.inl (⟨x0, x1, x2, x3, x4⟩)) => .data x0 x1 x2 x3 x4
    | Sum.inr (Sum.inr (_)) => .done
    left_inv := by intro x; cases x <;> rfl
    right_inv := by
      intro x
      rcases x with x | x | x
      · rcases x with ⟨x0, x1⟩; rfl
      · rcases x with ⟨x0, x1, x2, x3, x4⟩; rfl
      · cases x; rfl
  })

instance codeCombined (m n : ℕ) : Code (Section2LeftShift.Combined m n) := via (show Section2LeftShift.Combined m n ≃ ((Section2StatefulWrites.State m n) ⊕ (Fin (m+1) × Section2BinaryWrites.Write n × Section2LeftScan.State n) ⊕ (Fin (m+1) × Section2LeftShift.State n)) from
  { toFun := fun x => match x with
    | .writing x0 => Sum.inl (x0)
    | .finding x0 x1 x2 => Sum.inr (Sum.inl ((x0, x1, x2)))
    | .shifting x0 x1 => Sum.inr (Sum.inr ((x0, x1)))
    invFun := fun x => match x with
    | Sum.inl (x0) => .writing x0
    | Sum.inr (Sum.inl (⟨x0, x1, x2⟩)) => .finding x0 x1 x2
    | Sum.inr (Sum.inr (⟨x0, x1⟩)) => .shifting x0 x1
    left_inv := by intro x; cases x <;> rfl
    right_inv := by
      intro x
      rcases x with x | x | x
      · rfl
      · rcases x with ⟨x0, x1, x2⟩; rfl
      · rcases x with ⟨x0, x1⟩; rfl
  })

instance codeDetect (n : ℕ) : Code (Section2Completion.Detect n) := via (show Section2Completion.Detect n ≃ (PUnit ⊕ (Fin (n+2) × Section2BinaryDecoder.Control n) ⊕ PUnit) from
  { toFun := fun x => match x with
    | .header => Sum.inl (PUnit.unit)
    | .data x0 x1 => Sum.inr (Sum.inl ((x0, x1)))
    | .found => Sum.inr (Sum.inr (PUnit.unit))
    invFun := fun x => match x with
    | Sum.inl (_) => .header
    | Sum.inr (Sum.inl (⟨x0, x1⟩)) => .data x0 x1
    | Sum.inr (Sum.inr (_)) => .found
    left_inv := by intro x; cases x <;> rfl
    right_inv := by
      intro x
      rcases x with x | x | x
      · cases x; rfl
      · rcases x with ⟨x0, x1⟩; rfl
      · cases x; rfl
  })

instance codeDispatch (m n : ℕ) : Code (Section2Dispatch.Control m n) := via (show Section2Dispatch.Control m n ≃ ((Section2OrdinaryLatch.Action m n) ⊕ (Section2OrdinaryLatch.Action m n × Fin (n+2) × Section2BinaryDecoder.Control n) ⊕ (Section2OrdinaryLatch.Action m n × Bool)) from
  { toFun := fun x => match x with
    | .header x0 => Sum.inl (x0)
    | .data x0 x1 x2 => Sum.inr (Sum.inl ((x0, x1, x2)))
    | .classified x0 x1 => Sum.inr (Sum.inr ((x0, x1)))
    invFun := fun x => match x with
    | Sum.inl (x0) => .header x0
    | Sum.inr (Sum.inl (⟨x0, x1, x2⟩)) => .data x0 x1 x2
    | Sum.inr (Sum.inr (⟨x0, x1⟩)) => .classified x0 x1
    left_inv := by intro x; cases x <;> rfl
    right_inv := by
      intro x
      rcases x with x | x | x
      · rfl
      · rcases x with ⟨x0, x1, x2⟩; rfl
      · rcases x with ⟨x0, x1⟩; rfl
  })

instance codeLeftDispatch (m n : ℕ) : Code (Section2LeftDispatch.Control m n) := via (show Section2LeftDispatch.Control m n ≃ ((Section2OrdinaryLatch.State m n) ⊕ (Section2Dispatch.Control m n) ⊕ (Section2OrdinaryLatch.Action m n × Fin (n+2)) ⊕ (Section2OrdinaryLatch.Action m n × Option (Fin (n+1)) × Section2LeftScan.State n) ⊕ (Section2OrdinaryLatch.Action m n × Option (Fin (n+1)) × Bool)) from
  { toFun := fun x => match x with
    | .writing x0 => Sum.inl (x0)
    | .right x0 => Sum.inr (Sum.inl (x0))
    | .anchor x0 x1 => Sum.inr (Sum.inr (Sum.inl ((x0, x1))))
    | .scan x0 x1 x2 => Sum.inr (Sum.inr (Sum.inr (Sum.inl ((x0, x1, x2)))))
    | .classified x0 x1 x2 => Sum.inr (Sum.inr (Sum.inr (Sum.inr ((x0, x1, x2)))))
    invFun := fun x => match x with
    | Sum.inl (x0) => .writing x0
    | Sum.inr (Sum.inl (x0)) => .right x0
    | Sum.inr (Sum.inr (Sum.inl (⟨x0, x1⟩))) => .anchor x0 x1
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (⟨x0, x1, x2⟩)))) => .scan x0 x1 x2
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (⟨x0, x1, x2⟩)))) => .classified x0 x1 x2
    left_inv := by intro x; cases x <;> rfl
    right_inv := by
      intro x
      rcases x with x | x | x | x | x
      · rfl
      · rfl
      · rcases x with ⟨x0, x1⟩; rfl
      · rcases x with ⟨x0, x1, x2⟩; rfl
      · rcases x with ⟨x0, x1, x2⟩; rfl
  })

instance codeHandoff (m n : ℕ) : Code (Section2LeftHandoff.Control m n) := via (show Section2LeftHandoff.Control m n ≃ ((Section2OrdinaryLatch.Action m n × Option (Fin (n+1)) × Bool) ⊕ (Fin 3 × Bool × Section2LeftShift.Combined m n) ⊕ (Fin (m+1) × Section2BinaryWrites.State n) ⊕ (Section2LeftShift.Combined m n) ⊕ (Fin (m+1))) from
  { toFun := fun x => match x with
    | .classified x0 x1 x2 => Sum.inl ((x0, x1, x2))
    | .position x0 x1 x2 => Sum.inr (Sum.inl ((x0, x1, x2)))
    | .growing x0 x1 => Sum.inr (Sum.inr (Sum.inl ((x0, x1))))
    | .landing x0 => Sum.inr (Sum.inr (Sum.inr (Sum.inl (x0))))
    | .ready x0 => Sum.inr (Sum.inr (Sum.inr (Sum.inr (x0))))
    invFun := fun x => match x with
    | Sum.inl (⟨x0, x1, x2⟩) => .classified x0 x1 x2
    | Sum.inr (Sum.inl (⟨x0, x1, x2⟩)) => .position x0 x1 x2
    | Sum.inr (Sum.inr (Sum.inl (⟨x0, x1⟩))) => .growing x0 x1
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (x0)))) => .landing x0
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (x0)))) => .ready x0
    left_inv := by intro x; cases x <;> rfl
    right_inv := by
      intro x
      rcases x with x | x | x | x | x
      · rcases x with ⟨x0, x1, x2⟩; rfl
      · rcases x with ⟨x0, x1, x2⟩; rfl
      · rcases x with ⟨x0, x1⟩; rfl
      · rfl
      · rfl
  })

instance codeRestart (m n : ℕ) : Code (Section2RightRestart.Control m n) := via (show Section2RightRestart.Control m n ≃ ((Section2StatefulWrites.State m n) ⊕ (Fin (m+1) × Section2BinaryWrites.State n) ⊕ (Fin (m+1) × Section2Completion.Detect n) ⊕ (Section2LeftShift.Combined m n) ⊕ (Section2LeftShift.Combined m n) ⊕ (Fin (m+1))) from
  { toFun := fun x => match x with
    | .writing x0 => Sum.inl (x0)
    | .growing x0 x1 => Sum.inr (Sum.inl ((x0, x1)))
    | .detecting x0 x1 => Sum.inr (Sum.inr (Sum.inl ((x0, x1))))
    | .first x0 => Sum.inr (Sum.inr (Sum.inr (Sum.inl (x0))))
    | .second x0 => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (x0)))))
    | .ready x0 => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (x0)))))
    invFun := fun x => match x with
    | Sum.inl (x0) => .writing x0
    | Sum.inr (Sum.inl (⟨x0, x1⟩)) => .growing x0 x1
    | Sum.inr (Sum.inr (Sum.inl (⟨x0, x1⟩))) => .detecting x0 x1
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (x0)))) => .first x0
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (x0))))) => .second x0
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (x0))))) => .ready x0
    left_inv := by intro x; cases x <;> rfl
    right_inv := by
      intro x
      rcases x with x | x | x | x | x | x
      · rfl
      · rcases x with ⟨x0, x1⟩; rfl
      · rcases x with ⟨x0, x1⟩; rfl
      · rfl
      · rfl
      · rfl
  })

instance codeUnified (m n : ℕ) : Code (Section2LeftHandoff.Unified m n) := via (show Section2LeftHandoff.Unified m n ≃ ((Section2LeftDispatch.Control m n) ⊕ (Section2LeftHandoff.Control m n) ⊕ (Bool × Section2LeftShift.Combined m n) ⊕ (Section2RightRestart.Control m n)) from
  { toFun := fun x => match x with
    | .dispatch x0 => Sum.inl (x0)
    | .handoff x0 => Sum.inr (Sum.inl (x0))
    | .rightMove x0 x1 => Sum.inr (Sum.inr (Sum.inl ((x0, x1))))
    | .restart x0 => Sum.inr (Sum.inr (Sum.inr (x0)))
    invFun := fun x => match x with
    | Sum.inl (x0) => .dispatch x0
    | Sum.inr (Sum.inl (x0)) => .handoff x0
    | Sum.inr (Sum.inr (Sum.inl (⟨x0, x1⟩))) => .rightMove x0 x1
    | Sum.inr (Sum.inr (Sum.inr (x0))) => .restart x0
    left_inv := by intro x; cases x <;> rfl
    right_inv := by
      intro x
      rcases x with x | x | x | x
      · rfl
      · rfl
      · rcases x with ⟨x0, x1⟩; rfl
      · rfl
  })

theorem roundtrip {α : Type} [c : Code α] (x : α) : c.equiv.symm (c.equiv x) = x := c.equiv.symm_apply_apply x
theorem unique_codes {α : Type} [c : Code α] : Function.Injective c.equiv := c.equiv.injective
end Section2Structural
