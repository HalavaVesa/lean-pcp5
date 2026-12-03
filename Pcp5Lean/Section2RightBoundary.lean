import Pcp5Lean.Section2LeftBoundary

/-! Stateful right crossing: source write, actual handoff, and marker growth. -/
namespace Section2RightBoundary
open Section2BinaryDecoder Section2BinaryWrites Section2StatefulWrites Section2Boundary

inductive Control (m n : ℕ) where
  | writing (s : Section2StatefulWrites.State m n)
  | crossing (q : SourceState m) (s : Section2BinaryWrites.State n)
  deriving DecidableEq, Fintype

def table {m k : ℕ} (δ : Rule m (k+2)) (blank : Fin (k+1))
    (s : Control m (k+2)) (b : Bool) : Control m (k+2) × List Bool :=
  match s with
  | .writing st =>
    match st.inner with
    | .done =>
      let p := Section2BinaryWrites.table (choose (rule .right blank) st.next) .start b
      (.crossing st.next p.1, p.2)
    | _ =>
      let p := Section2StatefulWrites.step δ (st, [b])
      (.writing p.1, p.2)
  | .crossing q st =>
    let p := Section2BinaryWrites.table (choose (rule .right blank) q) st b
    (.crossing q p.1, p.2)

def step {m k : ℕ} (δ : Rule m (k+2)) (blank : Fin (k+1))
    (c : Control m (k+2) × List Bool) : Control m (k+2) × List Bool :=
  match c.2 with
  | [] => c
  | b :: tail => let p := table δ blank c.1 b; (p.1, tail ++ p.2)

def run {m k : ℕ} (δ : Rule m (k+2)) (blank : Fin (k+1)) :
    ℕ → Control m (k+2) × List Bool → Control m (k+2) × List Bool
  | 0, c => c
  | t+1, c => run δ blank t (step δ blank c)

theorem run_add {m k : ℕ} (δ : Rule m (k+2)) (blank : Fin (k+1))
    (t u : ℕ) (c) : run δ blank (t+u) c = run δ blank u (run δ blank t c) := by
  induction t generalizing c with
  | zero => simp [run]
  | succ t ih => simp only [Nat.succ_add, run, ih]

theorem crossing_run {m k : ℕ} (δ : Rule m (k+2)) (blank : Fin (k+1))
    (q : SourceState m) (t : ℕ) (s : Section2BinaryWrites.State (k+2)) (w : List Bool) :
    run δ blank t (.crossing q s, w) =
      (.crossing q (Section2BinaryWrites.run (choose (rule .right blank) q) t (s,w)).1,
        (Section2BinaryWrites.run (choose (rule .right blank) q) t (s,w)).2) := by
  induction t generalizing s w with
  | zero => rfl
  | succ t ih =>
    cases w with
    | nil => simp [run, step, Section2BinaryWrites.run, Section2BinaryWrites.step, ih]
    | cons b tail => simp only [run, step, table, Section2BinaryWrites.run, Section2BinaryWrites.step]; exact ih _ _

theorem writing_run_before {m k : ℕ} (δ : Rule m (k+2)) (blank : Fin (k+1))
    (t : ℕ) (s : Section2StatefulWrites.State m (k+2)) (w : List Bool)
    (h : ∀ j, j < t → (Section2StatefulWrites.run δ j (s,w)).1.inner ≠ .done) :
    run δ blank t (.writing s,w) =
      (.writing (Section2StatefulWrites.run δ t (s,w)).1,
        (Section2StatefulWrites.run δ t (s,w)).2) := by
  induction t generalizing s w with
  | zero => rfl
  | succ t ih =>
    have h0 := h 0 (by omega)
    have ht : ∀ j, j < t → (Section2StatefulWrites.run δ j
        (Section2StatefulWrites.step δ (s,w))).1.inner ≠ .done := by
      intro j hj; exact h (j+1) (by omega)
    cases w with
    | nil => simp only [run, step, Section2StatefulWrites.run, Section2StatefulWrites.step]; exact ih s [] ht
    | cons b tail =>
      cases hs : s.inner with
      | done => simp [Section2StatefulWrites.run, hs] at h0
      | start | scan | seek | skip | write =>
        simp only [run, step, table, hs, Section2StatefulWrites.run, Section2StatefulWrites.step]
        simp only [Section2StatefulWrites.step, hs] at ht
        exact ih _ _ ht

theorem writing_transition {m k : ℕ} (δ : Rule m (k+2)) (blank : Fin (k+1))
    (q r q' : SourceState m) (a b : Symbol k) (xs : List (Symbol k))
    (h : δ q a = (q', .one b)) :
    run δ blank ((k+4) + xs.length*(k+4) + (k+4))
      (.writing ⟨q,r,false,.start⟩, frames (a::xs)) =
      (.writing ⟨q,q',true,.done⟩, frames (xs ++ [b])) := by
  rw [writing_run_before]
  · have hp := Section2StatefulWrites.right_move δ q r q' a b xs h
    simpa using congrArg (fun x => (Control.writing x.1, x.2)) hp
  · intro j hj
    have hp := (Section2StatefulWrites.run_project δ j
      (⟨q,r,false,.start⟩, frames (a::xs))).2
    have hn := Section2LeftBoundary.writer_transition_no_early_done (choose δ q) a xs j (by simpa [Nat.add_assoc] using hj)
    intro he
    exact hn ((congrArg Prod.fst hp).symm.trans he)

theorem write_to_crossing {m k : ℕ} (δ : Rule m (k+2)) (blank : Fin (k+1))
    (q r : SourceState m) (b : Bool) (tail : List Bool) (t : ℕ) :
    run δ blank (t+1) (.writing ⟨q,r,true,.done⟩, b::tail) =
      run δ blank (t+1) (.crossing r .start, b::tail) := by
  simp [run, step, table]

/-- Arbitrary one-cell write at the last old cell and next-state handoff,
    followed by real marker growth and copying to the fresh blank. -/
theorem cross_right {m k : ℕ} (δ : Rule m (k+2))
    (blank a b : Fin (k+1)) (pre : List (Fin (k+1))) (q r q' : SourceState m)
    (h : δ q (cell a) = (q', .one (cell b))) :
    let rest := rightEnd k :: leftEnd k :: pre.map cell
    let old := pre ++ [b]
    let firstTime := (k+4) + rest.length*(k+4) + (k+4)
    let growTime := (k+4) + (old.length+1)*(k+4) + (k+4)
    let ys := leftEnd k :: old.map cell
    let zs := [cell blank, rightEnd k]
    run δ blank (firstTime + (growTime + traversalTime (k+2) ys zs))
      (.writing ⟨q,r,false,.start⟩, frames (cell a :: rest)) =
      (.crossing q' .done, frames (zs ++ ys)) := by
  dsimp only
  rw [run_add, writing_transition δ blank q r q' (cell a) (cell b)
    (rightEnd k :: leftEnd k :: pre.map cell) h]
  have hg := extend_right_to_blank q' blank (pre ++ [b])
  dsimp only at hg
  have he : frames (rightInput (pre ++ [b])) =
      frames ((rightEnd k :: leftEnd k :: pre.map cell) ++ [cell b]) := by
    simp [rightInput]
  rw [he] at hg
  have ht : (k+4) + ((pre ++ [b]).length+1)*(k+4) + (k+4) +
      traversalTime (k+2) (leftEnd k :: (pre ++ [b]).map cell) [cell blank,rightEnd k] =
      (((k+4) + ((pre ++ [b]).length+1)*(k+4) + (k+4) +
      traversalTime (k+2) (leftEnd k :: (pre ++ [b]).map cell) [cell blank,rightEnd k])-1)+1 := by omega
  rw [ht] at hg ⊢
  have hw : frames ((rightEnd k :: leftEnd k :: pre.map cell) ++ [cell b]) =
      false :: (code (rightEnd k) ++ frames (leftEnd k :: pre.map cell ++ [cell b])) := by
    simp [frames, frame]
  rw [hw] at hg ⊢
  rw [write_to_crossing, ← hw, crossing_run] at ⊢
  rw [← hw] at hg
  rw [hg]

/-- The literal output contains one additional full frame. -/
theorem cross_right_growth_bits {k : ℕ} (blank a b : Fin (k+1)) (pre : List (Fin (k+1))) :
    (frames ([cell blank, rightEnd k] ++ (leftEnd k :: (pre ++ [b]).map cell))).length =
      (frames (cell a :: rightEnd k :: leftEnd k :: pre.map cell)).length + (k+4) := by
  simp only [frames_length, List.length_append, List.length_cons, List.length_nil, List.length_map]
  ring

/-- Every physical row emits at least one and at most two bits. -/
theorem table_length {m k : ℕ} (δ : Rule m (k+2)) (blank : Fin (k+1))
    (s : Control m (k+2)) (b : Bool) :
    (table δ blank s b).2.length = 1 ∨ (table δ blank s b).2.length = 2 := by
  cases s with
  | crossing q st =>
    simpa [table] using Section2BinaryWrites.table_output_length (choose (rule .right blank) q) st b
  | writing st =>
    cases hs : st.inner with
    | done => simp [table, hs, Section2BinaryWrites.table]
    | start | scan | seek | skip | write =>
      have hp := Section2BinaryWrites.table_output_length (choose δ st.old) st.inner b
      simpa [table, hs, Section2StatefulWrites.step] using hp

theorem step_nonempty {m k : ℕ} (δ : Rule m (k+2)) (blank : Fin (k+1))
    (c : Control m (k+2) × List Bool) (h : c.2 ≠ []) : (step δ blank c).2 ≠ [] := by
  rcases c with ⟨s,w⟩
  cases w with
  | nil => simp at h
  | cons b tail =>
    simp only [step]
    intro he
    have hl := congrArg List.length he
    have ho := table_length δ blank s b
    simp only [List.length_append, List.length_nil] at hl
    omega

theorem run_nonempty {m k : ℕ} (δ : Rule m (k+2)) (blank : Fin (k+1))
    (t : ℕ) (c : Control m (k+2) × List Bool) (h : c.2 ≠ []) :
    (run δ blank t c).2 ≠ [] := by
  induction t generalizing c with
  | zero => exact h
  | succ t ih => exact ih _ (step_nonempty δ blank c h)

theorem cross_right_nonempty {m k : ℕ} (δ : Rule m (k+2))
    (blank a : Fin (k+1)) (pre : List (Fin (k+1))) (q r : SourceState m) (j : ℕ) :
    (run δ blank j (.writing ⟨q,r,false,.start⟩,
      frames (cell a :: rightEnd k :: leftEnd k :: pre.map cell))).2 ≠ [] := by
  apply run_nonempty
  simp [frames, frame]

#print axioms cross_right_nonempty
#print axioms cross_right
end Section2RightBoundary
