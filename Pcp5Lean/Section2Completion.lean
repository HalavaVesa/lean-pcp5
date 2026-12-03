import Pcp5Lean.Section2RightBoundary

/-! A finite, bit-consuming detector for the right-end frame. -/
namespace Section2Completion
open Section2BinaryDecoder Section2BinaryWrites Section2StatefulWrites Section2Boundary

inductive Detect (n : ℕ) where
  | header
  | data (i : Fin (n+2)) (d : Section2BinaryDecoder.Control n)
  | found
  deriving DecidableEq, Fintype

def detectTable {n : ℕ} (target : Fin (n+1)) (s : Detect n) (b : Bool) : Detect n × List Bool :=
  match s with
  | .header => (.data 0 (0, none), [b])
  | .data i d =>
    let d' := update d b
    (if i.val = n then if d'.2.getD 0 = target then .found else .header
      else .data (i+1) d', [b])
  | .found => (.found, [b])

def detectStep {n : ℕ} (target : Fin (n+1)) (c : Detect n × List Bool) : Detect n × List Bool :=
  match c.2 with
  | [] => c
  | b::tail => let p := detectTable target c.1 b; (p.1, tail ++ p.2)

def detectRun {n : ℕ} (target : Fin (n+1)) : ℕ → Detect n × List Bool → Detect n × List Bool
  | 0, c => c
  | t+1, c => detectRun target t (detectStep target c)

theorem detectRun_add {n : ℕ} (target : Fin (n+1)) (t u : ℕ) (c) :
    detectRun target (t+u) c = detectRun target u (detectRun target t c) := by
  induction t generalizing c with
  | zero => simp [detectRun]
  | succ t ih => simp only [Nat.succ_add, detectRun, ih]

theorem data_prefix {n : ℕ} (target : Fin (n+1))
    (w tail : List Bool) (j : ℕ) (h : j + w.length ≤ n) (d : Section2BinaryDecoder.Control n) :
    detectRun target w.length (.data ⟨j, by omega⟩ d, w ++ tail) =
      (.data ⟨j+w.length, by omega⟩ (w.foldl update d), tail ++ w) := by
  induction w generalizing j d tail with
  | nil => simp [detectRun]
  | cons b w ih =>
    have hj : j ≠ n := by simp only [List.length_cons] at h; omega
    simp only [List.length_cons, List.cons_append, detectRun, detectStep, detectTable, hj, ↓reduceIte]
    have hi : (⟨j, by omega⟩ : Fin (n+2)) + 1 = ⟨j+1, by omega⟩ := by
      apply Fin.ext
      simp only [Fin.val_add, Fin.val_one]
      rw [Nat.mod_eq_of_lt (by omega)]
    rw [hi, List.append_assoc, ih]
    · simp [List.foldl_cons, List.append_assoc, Nat.add_comm, Nat.add_left_comm]
    · simp only [List.length_cons] at h; omega

theorem data_full {n : ℕ} (target : Fin (n+1)) (w tail : List Bool)
    (h : w.length = n+1) (d : Section2BinaryDecoder.Control n) :
    detectRun target (n+1) (.data 0 d, w ++ tail) =
      (if (w.foldl update d).2.getD 0 = target then .found else .header, tail ++ w) := by
  induction w using List.reverseRecOn with
  | nil => simp at h
  | append_singleton p b ih =>
    have hp : p.length = n := by simp at h; omega
    have hs := data_prefix target p (b::tail) 0 (by simp [hp]) d
    simp only [zero_add, hp] at hs
    have ha : n+1 = p.length+1 := by omega
    conv_lhs => rw [ha, detectRun_add]
    rw [show (p ++ [b]) ++ tail = p ++ (b::tail) by simp [List.append_assoc]]
    rw [hp]
    have hz : (⟨0, by omega⟩ : Fin (n+2)) = 0 := rfl
    rw [hz] at hs
    rw [hs]
    simp [detectRun, detectStep, detectTable, List.foldl_append, List.append_assoc]

theorem detect_frame {n : ℕ} (target a : Fin (n+1)) (tail : List Bool) :
    detectRun target (n+2) (.header, frame a ++ tail) =
      (if a = target then .found else .header, tail ++ frame a) := by
  have hc : (code a).foldl update ((0, none) : Section2BinaryDecoder.Control n) = (0, some a) := by
    have hd := decode_block a []
    have hp := Section2BinaryDecoder.run_prefix (code a) [] ((0, none) : Section2BinaryDecoder.Control n)
    rw [code_length] at hp
    rw [hp] at hd
    exact congrArg Prod.fst hd
  have h := data_full target (code a) (tail ++ [false]) (code_length a) ((0, none) : Section2BinaryDecoder.Control n)
  rw [hc] at h
  simpa [frame, detectRun, detectStep, detectTable, List.append_assoc] using h

theorem detect_frames {n : ℕ} (target : Fin (n+1)) (xs : List (Fin (n+1)))
    (tail : List Bool) (h : ∀ a ∈ xs, a ≠ target) :
    detectRun target (xs.length*(n+2)) (.header, frames xs ++ tail) =
      (.header, tail ++ frames xs) := by
  induction xs generalizing tail with
  | nil => simp [frames, detectRun]
  | cons a xs ih =>
    have ha : a ≠ target := h a (by simp)
    have hx : ∀ b ∈ xs, b ≠ target := by intro b hb; exact h b (by simp [hb])
    have ht : (xs.length+1)*(n+2) = (n+2)+xs.length*(n+2) := by simp [Nat.add_mul, Nat.add_comm]
    simp only [List.length_cons, ht, frames, List.flatMap_cons]
    rw [detectRun_add, List.append_assoc, detect_frame]
    simp only [ha, ↓reduceIte]
    rw [List.append_assoc]
    change detectRun target _ (.header, frames xs ++ (tail ++ frame a)) = _
    rw [ih (tail ++ frame a) hx]
    simp [frames, List.append_assoc]

theorem detect_unique_right {k : ℕ} (xs : List (Fin (k+1))) (blank : Fin (k+1)) :
    detectRun (rightEnd k) ((xs.length+3)*(k+4))
      (.header, frames (leftEnd k :: xs.map cell ++ [cell blank, rightEnd k])) =
      (.found, frames (leftEnd k :: xs.map cell ++ [cell blank, rightEnd k])) := by
  let pre := leftEnd k :: xs.map cell ++ [cell blank]
  have hpre : ∀ a ∈ pre, a ≠ rightEnd k := by
    intro a ha
    simp [pre] at ha
    rcases ha with rfl | ⟨x, _, rfl⟩ | rfl
    · exact left_ne_right k
    · exact cell_ne_right x
    · exact cell_ne_right blank
  have ht : (xs.length+3)*(k+4) = pre.length*(k+4)+(k+4) := by simp [pre, Nat.add_mul]; omega
  rw [ht, detectRun_add]
  have hp : leftEnd k :: xs.map cell ++ [cell blank, rightEnd k] = pre ++ [rightEnd k] := by simp [pre, List.append_assoc]
  rw [hp]
  have he : frames (pre ++ [rightEnd k]) = frames pre ++ frame (rightEnd k) := by simp [frames, List.flatMap_append]
  rw [he, detect_frames _ pre _ hpre]
  rw [show frame (rightEnd k) ++ frames pre = frame (rightEnd k) ++ frames pre by rfl, detect_frame]
  simp [he]

/-- After a right crossing, an honest scan of blank then R detects R.  It
    leaves L at the physical head, rather than silently rotating back. -/
theorem detect_from_right_landing {k : ℕ} (xs : List (Fin (k+1)))
    (blank : Fin (k+1)) :
    detectRun (rightEnd k) (2*(k+4))
      (.header, frames ([cell blank, rightEnd k] ++ (leftEnd k :: xs.map cell))) =
      (.found, frames (leftEnd k :: xs.map cell ++ [cell blank, rightEnd k])) := by
  have he : frames ([cell blank, rightEnd k] ++ (leftEnd k :: xs.map cell)) =
      frame (cell blank) ++ (frame (rightEnd k) ++ frames (leftEnd k :: xs.map cell)) := by
    simp [frames, List.append_assoc]
  have ht : 2*(k+4) = (k+4)+(k+4) := by omega
  rw [ht, detectRun_add, he, detect_frame]
  simp only [cell_ne_right, ↓reduceIte]
  rw [List.append_assoc, detect_frame]
  simp [frames, List.flatMap_append, List.append_assoc]

/-- Detection never deletes input: each table row emits its consumed bit. -/
theorem detect_output {n : ℕ} (target : Fin (n+1)) (s : Detect n) (b : Bool) :
    (detectTable target s b).2 = [b] := by
  cases s with
  | header | found => rfl
  | data i d => simp [detectTable]

theorem detect_nonempty {n : ℕ} (target : Fin (n+1)) (t : ℕ)
    (c : Detect n × List Bool) (h : c.2 ≠ []) : (detectRun target t c).2 ≠ [] := by
  induction t generalizing c with
  | zero => exact h
  | succ t ih =>
    apply ih
    rcases c with ⟨s,w⟩
    cases w with
    | nil => simp at h
    | cons b tail =>
      simp only [detectStep]
      rw [detect_output]
      simp

/-- The same first complete frame can occur both before the last copy and at
    the intended final head (take the written symbol equal to blank). Thus a
    single next bit or frame alone cannot certify this particular `.done`. -/
theorem done_front_ambiguity {k : ℕ} (blank : Fin (k+1))
    (ys : List (Symbol k)) :
    (frames (cell blank :: ys)).head? =
      (frames (cell blank :: rightEnd k :: leftEnd k :: ys)).head? := by
  simp [frames, frame]

/-- A concrete intermediate `.done` and final `.done` have the same next
    complete blank frame. Both are reached by legal copying transitions. -/
theorem ambiguous_copy_boundaries {m k : ℕ} (q : SourceState m)
    (blank : Fin (k+1)) :
    let f := choose (rule (m := m) .right blank) q
    let t := (k+4) + 3*(k+4) + (k+4)
    Section2BinaryWrites.run f t
      (.done, frames [leftEnd k, cell blank, cell blank, rightEnd k]) =
      (.done, frames [cell blank, cell blank, rightEnd k, leftEnd k]) ∧
    Section2BinaryWrites.run f t
      (.done, frames [cell blank, cell blank, rightEnd k, leftEnd k]) =
      (.done, frames [cell blank, rightEnd k, leftEnd k, cell blank]) := by
  dsimp only
  constructor
  · have h := Section2BinaryWrites.transition_from_done
      (choose (rule (m := m) .right blank) q) (leftEnd k)
        [cell blank, cell blank, rightEnd k]
    simpa [choose, rule, left_ne_right, written] using h
  · have h := Section2BinaryWrites.transition_from_done
      (choose (rule (m := m) .right blank) q) (cell blank)
        [cell blank, rightEnd k, leftEnd k]
    simpa [choose, rule, cell_ne_right, written] using h

end Section2Completion
