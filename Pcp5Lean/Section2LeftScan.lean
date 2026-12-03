import Pcp5Lean.Section2StatefulWrites

/-! A legal finite clockwise scan that remembers the predecessor frame. -/
namespace Section2LeftScan
open Section2BinaryDecoder Section2BinaryWrites

inductive State (n : ℕ) where
  | seek (last : Option (Fin (n + 1)))
  | data (marked : Bool) (last : Option (Fin (n + 1)))
      (i : Fin (n + 2)) (decoder : Control n)
  | done (last : Option (Fin (n + 1)))
  deriving DecidableEq, Fintype

/-- Every transition copies exactly the scanned bit; delimiter true stops the scan
only after its data have also been copied. -/
def table {n : ℕ} (s : State n) (b : Bool) : State n :=
  match s with
  | .seek last => .data b last 0 (0, none)
  | .data marked last i d =>
      let d' := update d b
      if i.val = n then
        if marked then .done last else .seek (some (d'.2.getD 0))
      else .data marked last (i + 1) d'
  | .done last => .done last

def step {n : ℕ} (c : State n × List Bool) : State n × List Bool :=
  match c.2 with
  | [] => c
  | b :: tail => (table c.1 b, tail ++ [b])

def run {n : ℕ} : ℕ → State n × List Bool → State n × List Bool
  | 0, c => c
  | k + 1, c => run k (step c)

theorem run_add {n : ℕ} (k l : ℕ) (c : State n × List Bool) :
    run (k + l) c = run l (run k c) := by
  induction k generalizing c with
  | zero => simp [run]
  | succ k ih => simp only [Nat.succ_add, run, ih]

theorem data_prefix {n : ℕ} (w tail : List Bool) (j : ℕ)
    (h : j + w.length ≤ n) (marked : Bool) (last : Option (Fin (n + 1)))
    (d : Control n) :
    run w.length (.data marked last ⟨j, by omega⟩ d, w ++ tail) =
      (.data marked last ⟨j + w.length, by omega⟩ (w.foldl update d), tail ++ w) := by
  induction w generalizing j d tail with
  | nil => simp [run]
  | cons b w ih =>
    have hj : j ≠ n := by simp only [List.length_cons] at h; omega
    simp only [List.length_cons, List.cons_append, run, step, table, hj, ↓reduceIte]
    have hi : (⟨j, by omega⟩ : Fin (n + 2)) + 1 = ⟨j + 1, by omega⟩ := by
      apply Fin.ext
      simp only [Fin.val_add, Fin.val_one]
      rw [Nat.mod_eq_of_lt (by omega)]
    rw [hi, List.append_assoc, ih]
    · simp [List.foldl_cons, List.append_assoc, Nat.add_comm, Nat.add_left_comm]
    · simp only [List.length_cons] at h
      omega

theorem data_full {n : ℕ} (w tail : List Bool) (h : w.length = n + 1)
    (marked : Bool) (last : Option (Fin (n + 1))) (d : Control n) :
    run (n + 1) (.data marked last 0 d, w ++ tail) =
      (if marked then .done last else .seek (some ((w.foldl update d).2.getD 0)),
       tail ++ w) := by
  induction w using List.reverseRecOn with
  | nil => simp at h
  | append_singleton p b ih =>
    have hp : p.length = n := by simp at h; omega
    have hs := data_prefix p (b :: tail) 0 (by simp [hp]) marked last d
    simp only [zero_add, hp] at hs
    have ha : n + 1 = p.length + 1 := by omega
    conv_lhs => rw [ha, run_add]
    rw [show (p ++ [b]) ++ tail = p ++ (b :: tail) by simp [List.append_assoc]]
    rw [hp]
    have hz : (⟨0, by omega⟩ : Fin (n + 2)) = 0 := rfl
    rw [hz] at hs
    rw [hs]
    simp [run, step, table, List.foldl_append, List.append_assoc]

private theorem code_fold {n : ℕ} (a : Fin (n + 1)) :
    (code a).foldl update ((0, none) : Control n) = (0, some a) := by
  have hd := decode_block a []
  have hp := Section2BinaryDecoder.run_prefix (code a) [] ((0, none) : Control n)
  rw [code_length] at hp
  rw [hp] at hd
  exact congrArg Prod.fst hd

theorem normal_frame {n : ℕ} (a : Fin (n + 1)) (tail : List Bool)
    (last : Option (Fin (n + 1))) :
    run (n + 2) (.seek last, frame a ++ tail) =
      (.seek (some a), tail ++ frame a) := by
  have h := data_full (code a) (tail ++ [false]) (code_length a) false last
    ((0, none) : Control n)
  rw [code_fold] at h
  simpa [frame, run, step, table, List.append_assoc] using h

theorem marked_frame {n : ℕ} (a : Fin (n + 1)) (tail : List Bool)
    (last : Option (Fin (n + 1))) :
    run (n + 2) (.seek last, (true :: code a) ++ tail) =
      (.done last, tail ++ (true :: code a)) := by
  have h := data_full (code a) (tail ++ [true]) (code_length a) true last
    ((0, none) : Control n)
  simpa [run, step, table, List.append_assoc] using h

def lastAfter {α : Type} (last : Option α) : List α → Option α
  | [] => last
  | a :: xs => lastAfter (some a) xs

theorem scan_frames {n : ℕ} (xs : List (Fin (n + 1))) (tail : List Bool)
    (last : Option (Fin (n + 1))) :
    run (xs.length * (n + 2)) (.seek last, frames xs ++ tail) =
      (.seek (lastAfter last xs), tail ++ frames xs) := by
  induction xs generalizing last tail with
  | nil => simp [frames, run, lastAfter]
  | cons a xs ih =>
    have ht : (xs.length + 1) * (n + 2) = (n + 2) + xs.length * (n + 2) := by
      simp [Nat.add_mul, Nat.add_comm]
    simp only [List.length_cons, ht, frames, List.flatMap_cons, lastAfter]
    rw [run_add (n + 2), List.append_assoc, normal_frame, List.append_assoc]
    change run _ (.seek (some a), frames xs ++ (tail ++ frame a)) = _
    rw [ih]
    simp [frames, List.append_assoc]

theorem lastAfter_append {α : Type} (last : Option α) (xs ys : List α) :
    lastAfter last (xs ++ ys) = lastAfter (lastAfter last xs) ys := by
  induction xs generalizing last with
  | nil => rfl
  | cons a xs ih => exact ih (some a)

/-- Literal first pass: the marked frame remains marked, at the end of the
physical queue. For a nonempty suffix, the last frame is the predecessor. -/
theorem find_predecessor {n : ℕ} (a : Fin (n + 1)) (xs : List (Fin (n + 1))) :
    run (xs.length * (n + 2) + (n + 2))
      (.seek none, frames xs ++ (true :: code a)) =
      (.done (lastAfter none xs), frames xs ++ (true :: code a)) := by
  rw [run_add, scan_frames]
  exact marked_frame a (frames xs) _

theorem find_predecessor_nonempty {n : ℕ} (a p : Fin (n + 1))
    (xs : List (Fin (n + 1))) :
    run ((xs ++ [p]).length * (n + 2) + (n + 2))
      (.seek none, frames (xs ++ [p]) ++ (true :: code a)) =
      (.done (some p), frames (xs ++ [p]) ++ (true :: code a)) := by
  simpa [lastAfter_append, lastAfter] using find_predecessor a (xs ++ [p])

theorem step_nonempty {n : ℕ} (c : State n × List Bool) (h : c.2 ≠ []) :
    (step c).2 ≠ [] := by
  rcases c with ⟨s, w⟩
  cases w with
  | nil => simp at h
  | cons b w => simp [step]

theorem run_nonempty {n : ℕ} (k : ℕ) (c : State n × List Bool) (h : c.2 ≠ []) :
    (run k c).2 ≠ [] := by
  induction k generalizing c with
  | zero => exact h
  | succ k ih => exact ih _ (step_nonempty c h)

#print axioms find_predecessor_nonempty
#print axioms run_nonempty
end Section2LeftScan
