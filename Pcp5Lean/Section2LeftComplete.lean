import Pcp5Lean.Section2LeftShift

/-! End-to-end fixed circular left move with transitions at both handoffs. -/
namespace Section2LeftComplete
open Section2BinaryDecoder Section2BinaryWrites Section2LeftShift
open Section2StatefulWrites (SourceState Rule choose)

/-- Interpret the stateful writer's post-step state in the combined controller.
The phase switch is driven by the writer's actual output state. -/
def writerExit {m n : ℕ} (s : Section2StatefulWrites.State m n) : Combined m n :=
  match s.inner with
  | .seek w => .finding s.next w (.seek none)
  | _ => .writing s

/-- On every nonempty input the combined writer step is exactly the checked
stateful writer step, including the transition that first enters finding. -/
theorem writing_step_project {m n : ℕ} (δ : Rule m n)
    (s : Section2StatefulWrites.State m n) (b : Bool) (tail : List Bool) :
    combinedStep δ (.writing s, b :: tail) =
      (writerExit (Section2StatefulWrites.step δ (s, b :: tail)).1,
        (Section2StatefulWrites.step δ (s, b :: tail)).2) := by
  simp only [combinedStep, combinedTable, Section2StatefulWrites.step, List.nil_append,
    writerExit]
  cases (Section2BinaryWrites.table (choose δ s.old) s.inner b).1 <;>
    simp

/-- The last marked bit is consumed and copied in the same transition that
initializes the shift pipeline; the next state is not installed by a reset. -/
theorem finding_exit_step {m n : ℕ} (δ : Rule m n) (q : SourceState m)
    (w : Write n) (s : Section2LeftScan.State n) (b : Bool) (tail : List Bool)
    (last : Option (Fin (n + 1))) (h : Section2LeftScan.table s b = .done last) :
    combinedStep δ (.finding q w s, b :: tail) =
      (.shifting q (.boundary
        (last.getD (match w with | .one a => a | .two a _ => a))
        (match w with | .one a => a | .two a _ => a)), tail ++ [b]) := by
  cases w <;> simp [combinedStep, combinedTable, h]

/-- The writer remains in the writing phase on every non-final data bit. -/
theorem writing_prefix {m n : ℕ} (δ : Rule m n)
    (w tail : List Bool) (j : ℕ) (h : j + w.length ≤ n)
    (q r : SourceState m) (s : Control n) :
    combinedRun δ w.length (.writing ⟨q, r, false, .scan ⟨j, by omega⟩ s⟩, w ++ tail) =
      (.writing ⟨q, r, false, .scan ⟨j + w.length, by omega⟩ (w.foldl update s)⟩,
        tail ++ w) := by
  induction w generalizing j s tail with
  | nil => simp [combinedRun]
  | cons b w ih =>
    have hj : j ≠ n := by simp only [List.length_cons] at h; omega
    simp only [List.length_cons, List.cons_append, combinedRun, combinedStep,
      combinedTable, Section2StatefulWrites.step, Section2BinaryWrites.table,
      hj, ↓reduceIte, Bool.not_false, Bool.true_and, Bool.false_or, beq_iff_eq]
    have hb : (j == n) = false := by simp [hj]
    rw [hb]
    have hi : (⟨j, by omega⟩ : Fin (n + 2)) + 1 = ⟨j + 1, by omega⟩ := by
      apply Fin.ext
      simp only [Fin.val_add, Fin.val_one]
      rw [Nat.mod_eq_of_lt (by omega)]
    rw [hi, List.append_assoc, ih]
    · simp [List.foldl_cons, List.append_assoc, Nat.add_comm, Nat.add_left_comm]
    · simp only [List.length_cons] at h
      omega

/-- Last writer data bit simultaneously latches the rule and enters finding. -/
theorem writing_full {m n : ℕ} (δ : Rule m n)
    (w tail : List Bool) (h : w.length = n + 1) (q r : SourceState m) (s : Control n) :
    combinedRun δ (n + 1) (.writing ⟨q, r, false, .scan 0 s⟩, w ++ tail) =
      (.finding (δ q ((w.foldl update s).2.getD 0)).1
        (choose δ q ((w.foldl update s).2.getD 0)) (.seek none), tail ++ w) := by
  induction w using List.reverseRecOn with
  | nil => simp at h
  | append_singleton p b ih =>
    have hp : p.length = n := by simp at h; omega
    have hs := writing_prefix δ p (b :: tail) 0 (by simp [hp]) q r s
    simp only [zero_add, hp] at hs
    have ha : n + 1 = p.length + 1 := by omega
    conv_lhs => rw [ha, combinedRun_add]
    rw [show (p ++ [b]) ++ tail = p ++ (b :: tail) by simp [List.append_assoc]]
    rw [hp]
    have hz : (⟨0, by omega⟩ : Fin (n + 2)) = 0 := rfl
    rw [hz] at hs
    rw [hs]
    simp [combinedRun, combinedStep, combinedTable, Section2StatefulWrites.step,
      Section2BinaryWrites.table, List.foldl_append, List.append_assoc]

private theorem code_fold {n : ℕ} (a : Fin (n + 1)) :
    (code a).foldl update ((0, none) : Control n) = (0, some a) := by
  have hd := decode_block a []
  have hp := Section2BinaryDecoder.run_prefix (code a) [] ((0, none) : Control n)
  rw [code_length] at hp
  rw [hp] at hd
  exact congrArg Prod.fst hd

theorem writer_handoff {m n : ℕ} (δ : Rule m n) (q r : SourceState m)
    (a : Fin (n + 1)) (tail : List Bool) :
    combinedRun δ (n + 2) (.writing ⟨q, r, false, .start⟩, frame a ++ tail) =
      (.finding (δ q a).1 (choose δ q a) (.seek none), tail ++ (true :: code a)) := by
  have hs := writing_full δ (code a) (tail ++ [true]) (code_length a) q r
    ((0, none) : Control n)
  rw [code_fold] at hs
  have ht : n + 2 = (n + 1) + 1 := by omega
  rw [ht, combinedRun]
  simp only [frame, List.cons_append, combinedStep, combinedTable,
    Section2StatefulWrites.step, Section2BinaryWrites.table, Bool.or_false]
  rw [List.append_assoc]
  simpa only [List.append_assoc, List.singleton_append, List.nil_append, Option.getD_some] using hs

/-- On a normal frame the finding phase follows the independent scan. -/
theorem finding_data_prefix {m n : ℕ} (δ : Rule m n)
    (w tail : List Bool) (j : ℕ) (h : j + w.length ≤ n)
    (q : SourceState m) (op : Write n) (marked : Bool)
    (last : Option (Fin (n + 1))) (s : Control n) :
    combinedRun δ w.length
      (.finding q op (.data marked last ⟨j, by omega⟩ s), w ++ tail) =
      (.finding q op (.data marked last ⟨j + w.length, by omega⟩ (w.foldl update s)),
        tail ++ w) := by
  induction w generalizing j s tail with
  | nil => simp [combinedRun]
  | cons b w ih =>
    have hj : j ≠ n := by simp only [List.length_cons] at h; omega
    simp only [List.length_cons, List.cons_append, combinedRun, combinedStep,
      combinedTable, Section2LeftScan.table, hj, ↓reduceIte]
    have hi : (⟨j, by omega⟩ : Fin (n + 2)) + 1 = ⟨j + 1, by omega⟩ := by
      apply Fin.ext
      simp only [Fin.val_add, Fin.val_one]
      rw [Nat.mod_eq_of_lt (by omega)]
    rw [hi, List.append_assoc, ih]
    · simp [List.foldl_cons, List.append_assoc, Nat.add_comm, Nat.add_left_comm]
    · simp only [List.length_cons] at h
      omega

theorem finding_data_full {m n : ℕ} (δ : Rule m n)
    (w tail : List Bool) (h : w.length = n + 1) (q : SourceState m) (op : Write n)
    (marked : Bool) (last : Option (Fin (n + 1))) (s : Control n) :
    combinedRun δ (n + 1) (.finding q op (.data marked last 0 s), w ++ tail) =
      (if marked then
        .shifting q (.boundary (last.getD (match op with | .one a => a | .two a _ => a))
          (match op with | .one a => a | .two a _ => a))
       else .finding q op (.seek (some ((w.foldl update s).2.getD 0))), tail ++ w) := by
  induction w using List.reverseRecOn with
  | nil => simp at h
  | append_singleton p b ih =>
    have hp : p.length = n := by simp at h; omega
    have hs := finding_data_prefix δ p (b :: tail) 0 (by simp [hp]) q op marked last s
    simp only [zero_add, hp] at hs
    have ha : n + 1 = p.length + 1 := by omega
    conv_lhs => rw [ha, combinedRun_add]
    rw [show (p ++ [b]) ++ tail = p ++ (b :: tail) by simp [List.append_assoc]]
    rw [hp]
    have hz : (⟨0, by omega⟩ : Fin (n + 2)) = 0 := rfl
    rw [hz] at hs
    rw [hs]
    cases marked <;> cases op <;> simp [combinedRun, combinedStep, combinedTable, Section2LeftScan.table,
      List.foldl_append, List.append_assoc]

theorem finding_frame {m n : ℕ} (δ : Rule m n) (q : SourceState m) (op : Write n)
    (a : Fin (n + 1)) (tail : List Bool) (last : Option (Fin (n + 1))) :
    combinedRun δ (n + 2) (.finding q op (.seek last), frame a ++ tail) =
      (.finding q op (.seek (some a)), tail ++ frame a) := by
  have h := finding_data_full δ (code a) (tail ++ [false]) (code_length a) q op false last
    ((0, none) : Control n)
  rw [code_fold] at h
  simpa [frame, combinedRun, combinedStep, combinedTable, Section2LeftScan.table,
    List.append_assoc] using h

theorem finding_marked {m n : ℕ} (δ : Rule m n) (q : SourceState m) (b a : Fin (n + 1))
    (tail : List Bool) (last : Option (Fin (n + 1))) :
    combinedRun δ (n + 2) (.finding q (.one b) (.seek last), (true :: code a) ++ tail) =
      (.shifting q (.boundary (last.getD b) b), tail ++ (true :: code a)) := by
  have h := finding_data_full δ (code a) (tail ++ [true]) (code_length a) q (.one b) true last
    ((0, none) : Control n)
  simpa [combinedRun, combinedStep, combinedTable, Section2LeftScan.table,
    List.append_assoc] using h

theorem finding_frames {m n : ℕ} (δ : Rule m n) (q : SourceState m) (op : Write n)
    (xs : List (Fin (n + 1))) (tail : List Bool) (last : Option (Fin (n + 1))) :
    combinedRun δ (xs.length * (n + 2)) (.finding q op (.seek last), frames xs ++ tail) =
      (.finding q op (.seek (Section2LeftScan.lastAfter last xs)), tail ++ frames xs) := by
  induction xs generalizing last tail with
  | nil => simp [frames, combinedRun, Section2LeftScan.lastAfter]
  | cons a xs ih =>
    have ht : (xs.length + 1) * (n + 2) = (n + 2) + xs.length * (n + 2) := by
      simp [Nat.add_mul, Nat.add_comm]
    simp only [List.length_cons, ht, frames, List.flatMap_cons, Section2LeftScan.lastAfter]
    rw [combinedRun_add, List.append_assoc, finding_frame, List.append_assoc]
    change combinedRun δ _ (.finding q op (.seek (some a)), frames xs ++ (tail ++ frame a)) = _
    rw [ih]
    simp [frames, List.append_assoc]

theorem scan_handoff {m n : ℕ} (δ : Rule m n) (q : SourceState m) (a b : Fin (n + 1))
    (xs : List (Fin (n + 1))) :
    combinedRun δ (xs.length * (n + 2) + (n + 2))
      (.finding q (.one b) (.seek none), frames xs ++ (true :: code a)) =
      (.shifting q (.boundary ((Section2LeftScan.lastAfter none xs).getD b) b),
        frames xs ++ (true :: code a)) := by
  rw [combinedRun_add, finding_frames]
  exact finding_marked δ q b a (frames xs) _

/-- A one-cell circle wraps onto the newly written symbol. -/
theorem left_one {m n : ℕ} (δ : Rule m n) (q r q' : SourceState m)
    (a b : Fin (n + 1)) (h : δ q a = (q', .one b)) :
    combinedRun δ ((n + 2) + (n + 2) + (n + 2))
      (.writing ⟨q, r, false, .start⟩, frames [a]) =
      (.shifting q' .done, frames [b]) := by
  rw [combinedRun_add δ ((n + 2) + (n + 2)) (n + 2),
    combinedRun_add δ (n + 2) (n + 2)]
  have hw := writer_handoff δ q r a []
  simp only [h, choose, List.nil_append, List.append_nil] at hw
  simp only [frames, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [hw]
  have hs := scan_handoff δ q' a b []
  simp only [List.length_nil, Nat.zero_mul, Nat.zero_add, frames, List.flatMap_nil,
    List.nil_append, Section2LeftScan.lastAfter, Option.getD_none] at hs
  rw [hs]
  simpa [frames] using combined_shift_one δ q' a b

/-- A two-cell circle returns the predecessor followed by the written cell. -/
theorem left_two {m n : ℕ} (δ : Rule m n) (q r q' : SourceState m)
    (a b p : Fin (n + 1)) (h : δ q a = (q', .one b)) :
    combinedRun δ ((n + 2) + (2 * (n + 2)) + (2 * (n + 2)))
      (.writing ⟨q, r, false, .start⟩, frames [a, p]) =
      (.shifting q' .done, frames [p, b]) := by
  rw [combinedRun_add, combinedRun_add]
  have hw := writer_handoff δ q r a (frame p)
  simp only [h, choose] at hw
  have hin : frames [a, p] = frame a ++ frame p := by simp [frames]
  rw [hin, hw]
  have hs := scan_handoff δ q' a b [p]
  have ht : 1 * (n + 2) + (n + 2) = 2 * (n + 2) := by omega
  simp only [List.length_singleton, ht, Section2LeftScan.lastAfter, Option.getD_some] at hs
  simp only [frames, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hs
  rw [hs]
  exact combined_shift_two δ q' a b p

/-- Three or more cells, with the literal clockwise prefix retained in order. -/
theorem left_many {m n : ℕ} (δ : Rule m n) (q r q' : SourceState m)
    (a b x p : Fin (n + 1)) (xs : List (Fin (n + 1))) (h : δ q a = (q', .one b)) :
    combinedRun δ ((n + 2) + ((xs ++ [x, p]).length + 1) * (n + 2) +
        ((xs ++ [x, p]).length + 1) * (n + 2))
      (.writing ⟨q, r, false, .start⟩, frames (a :: (xs ++ [x, p]))) =
      (.shifting q' .done, frames (p :: b :: xs ++ [x])) := by
  rw [combinedRun_add, combinedRun_add]
  have hw := writer_handoff δ q r a (frames (xs ++ [x, p]))
  simp only [h, choose] at hw
  change combinedRun δ _ (combinedRun δ _
    (combinedRun δ _ (.writing ⟨q, r, false, .start⟩,
      frame a ++ frames (xs ++ [x, p])))) = _
  rw [hw]
  have hs := scan_handoff δ q' a b (xs ++ [x, p])
  have ht : (xs ++ [x, p]).length * (n + 2) + (n + 2) =
      ((xs ++ [x, p]).length + 1) * (n + 2) := by simp [Nat.add_mul]
  simp only [ht, Section2LeftScan.lastAfter_append, Section2LeftScan.lastAfter,
    Option.getD_some] at hs
  rw [hs]
  exact combined_shift_many δ q' a b x p xs

/-- Result of a left move, with the new head at the literal first frame. -/
def leftResult {n : ℕ} (b : Fin (n + 1)) (xs : List (Fin (n + 1))) :
    List (Fin (n + 1)) :=
  match xs.getLast? with
  | none => [b]
  | some p => p :: b :: xs.dropLast

/-- All nonempty fixed circles, without a rotation quotient or a free reset. -/
theorem left_move {m n : ℕ} (δ : Rule m n) (q r q' : SourceState m)
    (a b : Fin (n + 1)) (xs : List (Fin (n + 1))) (h : δ q a = (q', .one b)) :
    combinedRun δ ((n + 2) + (xs.length + 1) * (n + 2) +
        (xs.length + 1) * (n + 2))
      (.writing ⟨q, r, false, .start⟩, frames (a :: xs)) =
      (.shifting q' .done, frames (leftResult b xs)) := by
  induction xs using List.reverseRecOn with
  | nil => simpa [leftResult] using left_one δ q r q' a b h
  | append_singleton ys p ih =>
    induction ys using List.reverseRecOn with
    | nil => simpa [leftResult] using left_two δ q r q' a b p h
    | append_singleton xs x ih =>
      simpa [leftResult, List.append_assoc] using left_many δ q r q' a b x p xs h

#print axioms left_move
end Section2LeftComplete
