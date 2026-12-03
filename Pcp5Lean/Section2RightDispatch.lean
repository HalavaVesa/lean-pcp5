import Pcp5Lean.Section2Dispatch
import Pcp5Lean.Section2LeftBoundary

/-! Executable handoff from the ordinary writer to the reached right frame. -/
namespace Section2RightDispatch
open Section2BinaryDecoder Section2BinaryWrites Section2Boundary
open Section2OrdinaryLatch Section2Dispatch

inductive Control (m n : ℕ) where
  | writing (s : Section2OrdinaryLatch.State m n)
  | dispatch (s : Section2Dispatch.Control m n)
  deriving DecidableEq, Fintype

def table {m k : ℕ} (δ : Section2OrdinaryLatch.Rule m (k+2))
    (s : Control m (k+2)) (b : Bool) : Control m (k+2) × List Bool :=
  match s with
  | .writing st =>
    match st.writer.inner with
    | .done => let p := Section2Dispatch.table (.header st.action) b
               (.dispatch p.1, p.2)
    | _ => let p := Section2OrdinaryLatch.step δ (st,[b])
           (.writing p.1, p.2)
  | .dispatch st => let p := Section2Dispatch.table st b
                    (.dispatch p.1,p.2)

def step {m k : ℕ} (δ : Section2OrdinaryLatch.Rule m (k+2))
    (c : Control m (k+2) × List Bool) : Control m (k+2) × List Bool :=
  match c.2 with
  | [] => c
  | b::tail => let p := table δ c.1 b; (p.1, tail ++ p.2)

def run {m k : ℕ} (δ : Section2OrdinaryLatch.Rule m (k+2)) :
    ℕ → Control m (k+2) × List Bool → Control m (k+2) × List Bool
  | 0, c => c
  | t+1, c => run δ t (step δ c)

theorem run_add {m k : ℕ} (δ : Section2OrdinaryLatch.Rule m (k+2)) (t u : ℕ) (c) :
    run δ (t+u) c = run δ u (run δ t c) := by
  induction t generalizing c with
  | zero => simp [run]
  | succ t ih => simp only [Nat.succ_add, run, ih]

theorem writing_before {m k : ℕ} (δ : Section2OrdinaryLatch.Rule m (k+2))
    (t : ℕ) (s : Section2OrdinaryLatch.State m (k+2)) (w : List Bool)
    (h : ∀ j, j < t → (Section2OrdinaryLatch.run δ j (s,w)).1.writer.inner ≠ .done) :
    run δ t (.writing s,w) =
      (.writing (Section2OrdinaryLatch.run δ t (s,w)).1,
       (Section2OrdinaryLatch.run δ t (s,w)).2) := by
  induction t generalizing s w with
  | zero => rfl
  | succ t ih =>
    have h0 := h 0 (by omega)
    have ht : ∀ j, j < t → (Section2OrdinaryLatch.run δ j
        (Section2OrdinaryLatch.step δ (s,w))).1.writer.inner ≠ .done := by
      intro j hj; exact h (j+1) (by omega)
    cases w with
    | nil => simp only [run, step, Section2OrdinaryLatch.run, Section2OrdinaryLatch.step]; exact ih s [] ht
    | cons b tail =>
      cases hs : s.writer.inner with
      | done => simp [Section2OrdinaryLatch.run, hs] at h0
      | start | scan | seek | skip | write =>
        simp only [run, step, table, hs, Section2OrdinaryLatch.run]
        have he : Section2OrdinaryLatch.step δ (s, b::tail) =
            ((Section2OrdinaryLatch.step δ (s,[b])).1,
             tail ++ (Section2OrdinaryLatch.step δ (s,[b])).2) := by
          simp [Section2OrdinaryLatch.step, Section2StatefulWrites.step]
        rw [he] at ht
        rw [he]
        exact ih _ _ ht

theorem dispatch_run {m k : ℕ} (δ : Section2OrdinaryLatch.Rule m (k+2))
    (t : ℕ) (s : Section2Dispatch.Control m (k+2)) (w : List Bool) :
    run δ t (.dispatch s,w) =
      (.dispatch (Section2Dispatch.run t (s,w)).1, (Section2Dispatch.run t (s,w)).2) := by
  induction t generalizing s w with
  | zero => rfl
  | succ t ih =>
    cases w with
    | nil => simp [run, step, Section2Dispatch.run, Section2Dispatch.step, ih]
    | cons b tail => simp only [run, step, table, Section2Dispatch.run, Section2Dispatch.step]; exact ih _ _

/-- Handoff consumes exactly the next bit, executing the classifier's first row. -/
theorem writing_to_dispatch {m k : ℕ} (δ : Section2OrdinaryLatch.Rule m (k+2))
    (st : Section2OrdinaryLatch.State m (k+2)) (h : st.writer.inner = .done)
    (b : Bool) (tail : List Bool) (t : ℕ) :
    run δ (t+1) (.writing st,b::tail) =
      run δ (t+1) (.dispatch (.header st.action),b::tail) := by
  simp [run, step, table, h]

/-- After the real write the next physical frame is tested; in particular for
right movement this is exactly the right neighbor. The classifier leaves the
queue after the tested frame, which must be accounted for by the continuation. -/
theorem write_and_classify {m k : ℕ} (δ : Section2OrdinaryLatch.Rule m (k+2))
    (q r : Section2StatefulWrites.SourceState m) (initial : Action m (k+2))
    (a neighbor : Symbol k) (xs : List (Symbol k)) :
    let wt := (k+4) + (xs.length+1)*(k+4) + (k+4)
    run δ (wt + (k+4))
      (.writing ⟨⟨q,r,false,.start⟩,initial⟩, frames (a::neighbor::xs)) =
      (.dispatch (.classified (δ q a) (neighbor == target (δ q a))),
       frames (xs ++ [(δ q a).write, neighbor])) := by
  dsimp only
  rw [run_add]
  have hw : run δ ((k+4) + (xs.length+1)*(k+4) + (k+4))
      (.writing ⟨⟨q,r,false,.start⟩,initial⟩, frames (a::neighbor::xs)) =
      (.writing ⟨⟨q,(δ q a).next,true,.done⟩,δ q a⟩,
        frames ((neighbor::xs) ++ [(δ q a).write])) := by
    rw [writing_before]
    · have hp := Section2OrdinaryLatch.transition δ q r initial a (neighbor::xs)
      simpa using congrArg (fun c => (Control.writing c.1,c.2)) hp
    · intro j hj
      have hp := Section2OrdinaryLatch.run_project δ j
        (⟨⟨q,r,false,.start⟩,initial⟩, frames (a::neighbor::xs))
      have hp2 := Section2StatefulWrites.run_project (writerRule δ) j
        (⟨q,r,false,.start⟩, frames (a::neighbor::xs))
      have hn := Section2LeftBoundary.writer_transition_no_early_done
        (Section2StatefulWrites.choose (writerRule δ) q) a (neighbor::xs) j
        (by simpa using hj)
      intro he
      apply hn
      have he1 := congrArg (fun c => c.1.inner) hp
      have he2 := congrArg Prod.fst hp2.2
      exact he2.symm.trans (he1.symm.trans he)
  rw [hw]
  have htime : k+4 = (k+3)+1 := by omega
  rw [htime]
  have hin : frames ((neighbor::xs) ++ [(δ q a).write]) =
      false :: (code neighbor ++ frames (xs ++ [(δ q a).write])) := by
    simp [frames, frame, List.flatMap_append]
  rw [hin, writing_to_dispatch δ _ rfl, ← hin, dispatch_run]
  have hf : frames ((neighbor::xs) ++ [(δ q a).write]) =
      frame neighbor ++ frames (xs ++ [(δ q a).write]) := by simp [frames]
  rw [hf, ← htime, classify_frame]
  simp [frames, List.flatMap_append, List.append_assoc]

/-- A right-moving rule with an ordinary right neighbor selects interior. -/
theorem right_interior {m k : ℕ} (δ : Section2OrdinaryLatch.Rule m (k+2))
    (q r : Section2StatefulWrites.SourceState m) (initial : Action m (k+2))
    (a neighbor : Fin (k+1)) (xs : List (Symbol k))
    (hdir : (δ q (cell a)).dir = true) :
    let wt := (k+4) + (xs.length+1)*(k+4) + (k+4)
    run δ (wt + (k+4))
      (.writing ⟨⟨q,r,false,.start⟩,initial⟩, frames (cell a::cell neighbor::xs)) =
      (.dispatch (.classified (δ q (cell a)) false),
       frames (xs ++ [(δ q (cell a)).write, cell neighbor])) := by
  have hc : (cell neighbor == rightEnd k) = false := by
    simp only [beq_eq_false_iff_ne]; exact cell_ne_right neighbor
  simpa [target, hdir, hc] using
    write_and_classify δ q r initial (cell a) (cell neighbor) xs

/-- A right-moving rule at the R marker selects boundary. -/
theorem right_boundary {m k : ℕ} (δ : Section2OrdinaryLatch.Rule m (k+2))
    (q r : Section2StatefulWrites.SourceState m) (initial : Action m (k+2))
    (a : Fin (k+1)) (xs : List (Symbol k))
    (hdir : (δ q (cell a)).dir = true) :
    let wt := (k+4) + (xs.length+1)*(k+4) + (k+4)
    run δ (wt + (k+4))
      (.writing ⟨⟨q,r,false,.start⟩,initial⟩, frames (cell a::rightEnd k::xs)) =
      (.dispatch (.classified (δ q (cell a)) true),
       frames (xs ++ [(δ q (cell a)).write, rightEnd k])) := by
  simpa [target, hdir] using
    write_and_classify δ q r initial (cell a) (rightEnd k) xs

theorem table_length {m k : ℕ} (δ : Section2OrdinaryLatch.Rule m (k+2))
    (s : Control m (k+2)) (b : Bool) :
    (table δ s b).2.length = 1 ∨ (table δ s b).2.length = 2 := by
  cases s with
  | dispatch s => simp [table, Section2Dispatch.table_output]
  | writing st =>
    cases hs : st.writer.inner with
    | done => simp [table, hs, Section2Dispatch.table_output]
    | start | scan | seek | skip | write =>
      have hp := Section2BinaryWrites.table_output_length
        (Section2StatefulWrites.choose (writerRule δ) st.writer.old) st.writer.inner b
      simpa [table, hs, Section2OrdinaryLatch.step, Section2StatefulWrites.step] using hp

theorem run_nonempty {m k : ℕ} (δ : Section2OrdinaryLatch.Rule m (k+2))
    (t : ℕ) (c : Control m (k+2) × List Bool) (h : c.2 ≠ []) :
    (run δ t c).2 ≠ [] := by
  induction t generalizing c with
  | zero => exact h
  | succ t ih =>
    apply ih
    rcases c with ⟨s,w⟩
    cases w with
    | nil => simp at h
    | cons b tail =>
      simp only [step]
      intro he
      have hl := congrArg List.length he
      have ho := table_length δ s b
      simp only [List.length_append, List.length_nil] at hl
      omega

end Section2RightDispatch
