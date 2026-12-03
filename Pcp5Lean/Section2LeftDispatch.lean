import Pcp5Lean.Section2RightDispatch
import Pcp5Lean.Section2ReadyInterface

/-! Bit-consuming left dispatch after the ordinary writer has finished. -/
namespace Section2LeftDispatch
open Section2BinaryDecoder Section2BinaryWrites Section2Boundary
open Section2OrdinaryLatch

/-- The anchor is the first physical frame after the write. Its header is
marked while copied, then its data are copied before the predecessor scan.
The scan remembers two decoded frames: the last is the written old head,
and the preceding one is the actual left destination. -/
inductive Control (m n : ℕ) where
  | writing (s : Section2OrdinaryLatch.State m n)
  | right (s : Section2Dispatch.Control m n)
  | anchor (act : Action m n) (i : Fin (n+2))
  | scan (act : Action m n) (previous : Option (Fin (n+1)))
      (s : Section2LeftScan.State n)
  | classified (act : Action m n) (predecessor : Option (Fin (n+1))) (boundary : Bool)
  deriving DecidableEq, Fintype

def table {m k : ℕ} (δ : Rule m (k+2)) (s : Control m (k+2)) (b : Bool) :
    Control m (k+2) × List Bool :=
  match s with
  | .writing st =>
    match st.writer.inner with
    | .done =>
      if st.action.dir then
        let p := Section2Dispatch.table (.header st.action) b
        (.right p.1,p.2)
      else (.anchor st.action 0, [true])
    | _ => let p := Section2OrdinaryLatch.step δ (st,[b]); (.writing p.1,p.2)
  | .right st => let p := Section2Dispatch.table st b; (.right p.1,p.2)
  | .anchor act i =>
    (if i.val = k+2 then .scan act none (.seek none) else .anchor act (i+1), [b])
  | .scan act previous st =>
    let next := Section2LeftScan.table st b
    let previous' := match st with
      | .data false last i _ => if i.val = k+2 then last else previous
      | _ => previous
    let out := match st with | .seek _ => false | _ => b
    match next with
    | .done _ => (.classified act previous' (previous' == some (leftEnd k)), [out])
    | _ => (.scan act previous' next, [out])
  | .classified act p boundary => (.classified act p boundary, [b])

def step {m k : ℕ} (δ : Rule m (k+2)) (c : Control m (k+2) × List Bool) :
    Control m (k+2) × List Bool :=
  match c.2 with
  | [] => c
  | b::tail => let p := table δ c.1 b; (p.1,tail ++ p.2)

def run {m k : ℕ} (δ : Rule m (k+2)) : ℕ → Control m (k+2) × List Bool → Control m (k+2) × List Bool
  | 0, c => c
  | t+1, c => run δ t (step δ c)

theorem run_add {m k : ℕ} (δ : Rule m (k+2)) (t u : ℕ) (c) :
    run δ (t+u) c = run δ u (run δ t c) := by
  induction t generalizing c with
  | zero => simp [run]
  | succ t ih => simp only [Nat.succ_add, run, ih]

/-- The wrapper follows the real latched writer until it is done. -/
theorem writing_before {m k : ℕ} (δ : Rule m (k+2))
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

theorem anchor_prefix {m k : ℕ} (δ : Rule m (k+2)) (act : Action m (k+2))
    (w tail : List Bool) (j : ℕ) (h : j+w.length ≤ k+2) :
    run δ w.length (.anchor act ⟨j, by omega⟩, w ++ tail) =
      (.anchor act ⟨j+w.length, by omega⟩, tail ++ w) := by
  induction w generalizing j tail with
  | nil => simp [run]
  | cons b w ih =>
    have hj : j ≠ k+2 := by simp only [List.length_cons] at h; omega
    simp only [List.length_cons, List.cons_append, run, step, table, hj, ↓reduceIte]
    have hi : (⟨j, by omega⟩ : Fin (k+4)) + 1 = ⟨j+1, by omega⟩ := by
      apply Fin.ext
      simp only [Fin.val_add, Fin.val_one]
      rw [Nat.mod_eq_of_lt (by omega)]
    rw [hi, List.append_assoc, ih]
    · simp [List.append_assoc, Nat.add_comm, Nat.add_left_comm]
    · simp only [List.length_cons] at h; omega

theorem anchor_full {m k : ℕ} (δ : Rule m (k+2)) (act : Action m (k+2))
    (w tail : List Bool) (h : w.length = k+3) :
    run δ (k+3) (.anchor act 0, w ++ tail) =
      (.scan act none (.seek none), tail ++ w) := by
  induction w using List.reverseRecOn with
  | nil => simp at h
  | append_singleton p b ih =>
    have hp : p.length = k+2 := by simp at h; omega
    have hs := anchor_prefix δ act p (b::tail) 0 (by simp [hp])
    simp only [zero_add, hp] at hs
    have hz : (⟨0, by omega⟩ : Fin (k+4)) = 0 := rfl
    rw [hz] at hs
    have ha : k+3 = p.length+1 := by omega
    conv_lhs => rw [ha, run_add]
    rw [show (p ++ [b]) ++ tail = p ++ (b::tail) by simp [List.append_assoc], hp, hs]
    simp [run, step, table, List.append_assoc]

theorem anchor_frame {m k : ℕ} (δ : Rule m (k+2))
    (st : Section2OrdinaryLatch.State m (k+2)) (h : st.writer.inner = .done)
    (hdir : st.action.dir = false) (a : Symbol k) (tail : List Bool) :
    run δ (k+4) (.writing st, frame a ++ tail) =
      (.scan st.action none (.seek none), tail ++ (true :: code a)) := by
  have hs := anchor_full δ st.action (code a) (tail ++ [true]) (code_length a)
  have ht : k+4 = (k+3)+1 := by omega
  rw [ht, run]
  simpa [frame, step, table, h, hdir, List.append_assoc] using hs

theorem scan_data_prefix {m k : ℕ} (δ : Rule m (k+2)) (act : Action m (k+2))
    (w tail : List Bool) (j : ℕ) (h : j+w.length ≤ k+2)
    (marked : Bool) (previous last : Option (Symbol k)) (d : Section2BinaryDecoder.Control (k+2)) :
    run δ w.length (.scan act previous (.data marked last ⟨j, by omega⟩ d), w ++ tail) =
      (.scan act previous (.data marked last ⟨j+w.length, by omega⟩ (w.foldl update d)), tail ++ w) := by
  induction w generalizing j d tail with
  | nil => simp [run]
  | cons b w ih =>
    have hj : j ≠ k+2 := by simp only [List.length_cons] at h; omega
    cases marked <;> simp only [List.length_cons, List.cons_append, run, step, table,
      Section2LeftScan.table, hj, ↓reduceIte]
    all_goals
      have hi : (⟨j, by omega⟩ : Fin (k+4)) + 1 = ⟨j+1, by omega⟩ := by
        apply Fin.ext
        simp only [Fin.val_add, Fin.val_one]
        rw [Nat.mod_eq_of_lt (by omega)]
      rw [hi, List.append_assoc, ih]
      · simp [List.foldl_cons, List.append_assoc, Nat.add_comm, Nat.add_left_comm]
      · simp only [List.length_cons] at h; omega

theorem scan_data_full {m k : ℕ} (δ : Rule m (k+2)) (act : Action m (k+2))
    (w tail : List Bool) (h : w.length = k+3) (marked : Bool)
    (previous last : Option (Symbol k)) (d : Section2BinaryDecoder.Control (k+2)) :
    run δ (k+3) (.scan act previous (.data marked last 0 d), w ++ tail) =
      (if marked then .classified act previous (previous == some (leftEnd k))
       else .scan act last (.seek (some ((w.foldl update d).2.getD 0))), tail ++ w) := by
  induction w using List.reverseRecOn with
  | nil => simp at h
  | append_singleton p b ih =>
    have hp : p.length = k+2 := by simp at h; omega
    have hs := scan_data_prefix δ act p (b::tail) 0 (by simp [hp]) marked previous last d
    simp only [zero_add, hp] at hs
    have hz : (⟨0, by omega⟩ : Fin (k+4)) = 0 := rfl
    rw [hz] at hs
    have ha : k+3 = p.length+1 := by omega
    conv_lhs => rw [ha, run_add]
    rw [show (p ++ [b]) ++ tail = p ++ (b::tail) by simp [List.append_assoc], hp, hs]
    cases marked <;> simp [run, step, table, Section2LeftScan.table,
      List.foldl_append, List.append_assoc]

private theorem code_fold {k : ℕ} (a : Symbol k) :
    (code a).foldl update ((0, none) : Section2BinaryDecoder.Control (k+2)) = (0, some a) := by
  have hd := decode_block a []
  have hp := Section2BinaryDecoder.run_prefix (code a) [] ((0, none) : Section2BinaryDecoder.Control (k+2))
  rw [code_length] at hp
  rw [hp] at hd
  exact congrArg Prod.fst hd

theorem scan_normal {m k : ℕ} (δ : Rule m (k+2)) (act : Action m (k+2))
    (previous last : Option (Symbol k)) (a : Symbol k) (tail : List Bool) :
    run δ (k+4) (.scan act previous (.seek last), frame a ++ tail) =
      (.scan act last (.seek (some a)), tail ++ frame a) := by
  have hs := scan_data_full δ act (code a) (tail ++ [false]) (code_length a)
    false previous last ((0,none) : Section2BinaryDecoder.Control (k+2))
  rw [code_fold] at hs
  simpa [frame, run, step, table, Section2LeftScan.table, List.append_assoc] using hs

theorem scan_marked {m k : ℕ} (δ : Rule m (k+2)) (act : Action m (k+2))
    (previous last : Option (Symbol k)) (a : Symbol k) (tail : List Bool) :
    run δ (k+4) (.scan act previous (.seek last), (true :: code a) ++ tail) =
      (.classified act previous (previous == some (leftEnd k)), tail ++ frame a) := by
  have hs := scan_data_full δ act (code a) (tail ++ [false]) (code_length a)
    true previous last ((0,none) : Section2BinaryDecoder.Control (k+2))
  simpa [frame, run, step, table, Section2LeftScan.table, List.append_assoc] using hs

def history {α : Type} (previous last : Option α) : List α → Option α × Option α
  | [] => (previous,last)
  | a::xs => history last (some a) xs

theorem scan_frames {m k : ℕ} (δ : Rule m (k+2)) (act : Action m (k+2))
    (xs : List (Symbol k)) (tail : List Bool) (previous last : Option (Symbol k)) :
    run δ (xs.length*(k+4)) (.scan act previous (.seek last), frames xs ++ tail) =
      (.scan act (history previous last xs).1 (.seek (history previous last xs).2),
       tail ++ frames xs) := by
  induction xs generalizing previous last tail with
  | nil => simp [frames, run, history]
  | cons a xs ih =>
    have ht : (xs.length+1)*(k+4) = (k+4)+xs.length*(k+4) := by simp [Nat.add_mul, Nat.add_comm]
    simp only [List.length_cons, ht, frames, List.flatMap_cons, history]
    rw [run_add, List.append_assoc, scan_normal, List.append_assoc]
    change run δ _ (.scan act last (.seek (some a)), frames xs ++ (tail ++ frame a)) = _
    rw [ih]
    simp [frames, List.append_assoc]

theorem history_append {α : Type} (previous last : Option α) (xs ys : List α) :
    history previous last (xs++ys) = history (history previous last xs).1 (history previous last xs).2 ys := by
  induction xs generalizing previous last with
  | nil => rfl
  | cons a xs ih => exact ih last (some a)

/-- A right action is handed to the existing bit classifier on the very next
input bit; the left anchor is not installed on that branch. -/
theorem writing_to_right {m k : ℕ} (δ : Rule m (k+2))
    (st : Section2OrdinaryLatch.State m (k+2)) (h : st.writer.inner = .done)
    (hdir : st.action.dir = true) (b : Bool) (tail : List Bool) :
    step δ (.writing st,b::tail) =
      (.right (Section2Dispatch.table (.header st.action) b).1,
       tail ++ (Section2Dispatch.table (.header st.action) b).2) := by
  simp [step, table, h, hdir]

theorem right_run {m k : ℕ} (δ : Rule m (k+2)) (t : ℕ)
    (s : Section2Dispatch.Control m (k+2)) (w : List Bool) :
    run δ t (.right s,w) =
      (.right (Section2Dispatch.run t (s,w)).1, (Section2Dispatch.run t (s,w)).2) := by
  induction t generalizing s w with
  | zero => rfl
  | succ t ih =>
    cases w with
    | nil => simp [run, step, Section2Dispatch.run, Section2Dispatch.step, ih]
    | cons b tail => simp only [run, step, table, Section2Dispatch.run, Section2Dispatch.step]; exact ih _ _

/-- The full pass restores the anchor header and returns to exactly the
position immediately after the anchor, while identifying the predecessor. -/
theorem find_predecessor {m k : ℕ} (δ : Rule m (k+2)) (act : Action m (k+2))
    (old : Section2StatefulWrites.SourceState m) (anchor p written : Symbol k) (xs : List (Symbol k))
    (hdir : act.dir = false) :
    run δ (((xs ++ [p,written]).length+2)*(k+4))
      (.writing ⟨⟨old,act.next,true,.done⟩,act⟩, frames (anchor::xs ++ [p,written])) =
      (.classified act (some p) (some p == some (leftEnd k)),
       frames (xs ++ [p,written,anchor])) := by
  have ht : ((xs ++ [p,written]).length+2)*(k+4) =
      (k+4) + ((xs ++ [p,written]).length*(k+4)+(k+4)) := by simp only [Nat.add_mul]; omega
  rw [ht, run_add, run_add]
  have hi : frames (anchor::xs ++ [p,written]) = frame anchor ++ frames (xs ++ [p,written]) := by simp [frames]
  rw [hi, anchor_frame δ _ rfl hdir, scan_frames]
  have hh : history none none (xs ++ [p,written]) = (some p,some written) := by
    rw [history_append]; rfl
  rw [hh]
  have hm := scan_marked δ act (some p) (some written) anchor (frames (xs ++ [p,written]))
  simpa [frames, List.flatMap_append, List.append_assoc] using hm

/-- End-to-end trace: actual writer followed by physical left predecessor
identification. No rotation is assumed; the action including `next` is kept. -/
theorem write_and_find {m k : ℕ} (δ : Rule m (k+2))
    (q r : Section2StatefulWrites.SourceState m) (initial : Action m (k+2))
    (a anchor p : Symbol k) (xs : List (Symbol k)) (hdir : (δ q a).dir = false) :
    let suffix := anchor::xs ++ [p]
    let wt := (k+4) + suffix.length*(k+4) + (k+4)
    let ft := ((xs ++ [p,(δ q a).write]).length+2)*(k+4)
    run δ (wt+ft) (.writing ⟨⟨q,r,false,.start⟩,initial⟩, frames (a::suffix)) =
      (.classified (δ q a) (some p) (some p == some (leftEnd k)),
       frames (xs ++ [p,(δ q a).write,anchor])) := by
  dsimp only
  rw [run_add]
  have hw : run δ ((k+4) + (anchor::xs ++ [p]).length*(k+4) + (k+4))
      (.writing ⟨⟨q,r,false,.start⟩,initial⟩, frames (a::(anchor::xs ++ [p]))) =
      (.writing ⟨⟨q,(δ q a).next,true,.done⟩,δ q a⟩,
        frames ((anchor::xs ++ [p]) ++ [(δ q a).write])) := by
    rw [writing_before]
    · have hp := Section2OrdinaryLatch.transition δ q r initial a (anchor::xs ++ [p])
      simpa using congrArg (fun c => (Control.writing c.1,c.2)) hp
    · intro j hj
      have hp := Section2OrdinaryLatch.run_project δ j
        (⟨⟨q,r,false,.start⟩,initial⟩, frames (a::(anchor::xs ++ [p])))
      have hp2 := Section2StatefulWrites.run_project (writerRule δ) j
        (⟨q,r,false,.start⟩, frames (a::(anchor::xs ++ [p])))
      have hn := Section2LeftBoundary.writer_transition_no_early_done
        (Section2StatefulWrites.choose (writerRule δ) q) a (anchor::xs ++ [p]) j
        (by simpa using hj)
      intro he
      apply hn
      have he1 := congrArg (fun c => c.1.inner) hp
      have he2 := congrArg Prod.fst hp2.2
      exact he2.symm.trans (he1.symm.trans he)
  rw [hw]
  have hf := find_predecessor δ (δ q a) q anchor p (δ q a).write xs hdir
  simpa [List.append_assoc] using hf

/-- In a ready tape with at least one cell before the head, the predecessor is
that cell. The branch bit is false and the latched next source state survives. -/
theorem left_interior {m k : ℕ} (δ : Rule m (k+2))
    (q r : Section2StatefulWrites.SourceState m) (initial : Action m (k+2))
    (before after : List (Fin (k+1))) (a p : Fin (k+1))
    (hdir : (δ q (cell a)).dir = false) :
    let anchor := match after with | [] => rightEnd k | b::_ => cell b
    let rest := match after with
      | [] => [leftEnd k] ++ before.map cell
      | _ :: bs => bs.map cell ++ [rightEnd k,leftEnd k] ++ before.map cell
    let suffix := anchor::rest ++ [cell p]
    let wt := (k+4) + suffix.length*(k+4) + (k+4)
    let ft := ((rest ++ [cell p,(δ q (cell a)).write]).length+2)*(k+4)
    run δ (wt+ft)
      (.writing ⟨⟨q,r,false,.start⟩,initial⟩,
       Section2ReadyInterface.readyQueue (before ++ [p]) a after) =
      (.classified (δ q (cell a)) (some (cell p)) false,
       frames (rest ++ [cell p,(δ q (cell a)).write,anchor])) := by
  cases after with
  | nil =>
    have h := write_and_find δ q r initial (cell a) (rightEnd k) (cell p)
      ([leftEnd k] ++ before.map cell) hdir
    simpa [Section2ReadyInterface.readyQueue, Section2ReadyInterface.readyFrames,
      List.map_append, List.append_assoc, beq_eq_false_iff_ne.mpr (cell_ne_left p)] using h
  | cons b bs =>
    have h := write_and_find δ q r initial (cell a) (cell b) (cell p)
      (bs.map cell ++ [rightEnd k,leftEnd k] ++ before.map cell) hdir
    simpa [Section2ReadyInterface.readyQueue, Section2ReadyInterface.readyFrames,
      List.map_append, List.append_assoc, beq_eq_false_iff_ne.mpr (cell_ne_left p)] using h

/-- At the leftmost cell, the remembered predecessor is the L marker and the
boundary bit is true. The literal FIFO remains after the anchor. -/
theorem left_boundary {m k : ℕ} (δ : Rule m (k+2))
    (q r : Section2StatefulWrites.SourceState m) (initial : Action m (k+2))
    (after : List (Fin (k+1))) (a : Fin (k+1))
    (hdir : (δ q (cell a)).dir = false) :
    let anchor := match after with | [] => rightEnd k | b::_ => cell b
    let rest := match after with | [] => [] | _ :: bs => bs.map cell ++ [rightEnd k]
    let suffix := anchor::rest ++ [leftEnd k]
    let wt := (k+4) + suffix.length*(k+4) + (k+4)
    let ft := ((rest ++ [leftEnd k,(δ q (cell a)).write]).length+2)*(k+4)
    run δ (wt+ft)
      (.writing ⟨⟨q,r,false,.start⟩,initial⟩,
       Section2ReadyInterface.readyQueue [] a after) =
      (.classified (δ q (cell a)) (some (leftEnd k)) true,
       frames (rest ++ [leftEnd k,(δ q (cell a)).write,anchor])) := by
  cases after with
  | nil =>
    have h := write_and_find δ q r initial (cell a) (rightEnd k) (leftEnd k) [] hdir
    simpa [Section2ReadyInterface.readyQueue, Section2ReadyInterface.readyFrames] using h
  | cons b bs =>
    have h := write_and_find δ q r initial (cell a) (cell b) (leftEnd k)
      (bs.map cell ++ [rightEnd k]) hdir
    simpa [Section2ReadyInterface.readyQueue, Section2ReadyInterface.readyFrames,
      List.append_assoc] using h

theorem table_length {m k : ℕ} (δ : Rule m (k+2)) (s : Control m (k+2)) (b : Bool) :
    (table δ s b).2.length = 1 ∨ (table δ s b).2.length = 2 := by
  cases s with
  | writing st =>
    cases hs : st.writer.inner with
    | done => simp [table, hs, Section2Dispatch.table_output]; split <;> simp
    | start | scan | seek | skip | write =>
      have hp := Section2BinaryWrites.table_output_length
        (Section2StatefulWrites.choose (writerRule δ) st.writer.old) st.writer.inner b
      simpa [table, hs, Section2OrdinaryLatch.step, Section2StatefulWrites.step] using hp
  | right => simp [table, Section2Dispatch.table_output]
  | anchor => simp [table]
  | classified => simp [table]
  | scan act previous st =>
    cases st with
    | seek => simp [table, Section2LeftScan.table]
    | data marked last i d =>
      cases marked <;> simp [table, Section2LeftScan.table] <;> split <;> simp_all
    | done => simp [table, Section2LeftScan.table]

theorem run_nonempty {m k : ℕ} (δ : Rule m (k+2))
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

end Section2LeftDispatch
