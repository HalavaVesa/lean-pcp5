import Pcp5Lean.Section2LeftComplete

/-! Literal framed end-marker extension using the stateful binary writer. -/
namespace Section2Boundary
open Section2BinaryDecoder Section2BinaryWrites
open Section2StatefulWrites (SourceState Rule choose)

/-- The `k+1` tape symbols are followed by two separate marker codes. -/
abbrev Symbol (k : ℕ) := Fin (k + 3)
def cell {k : ℕ} (a : Fin (k + 1)) : Symbol k := ⟨a.val, by omega⟩
def leftEnd (k : ℕ) : Symbol k := ⟨k + 1, by omega⟩
def rightEnd (k : ℕ) : Symbol k := ⟨k + 2, by omega⟩

theorem cell_injective {k : ℕ} : Function.Injective (@cell k) := by
  intro a b h
  apply Fin.ext
  have hh := congrArg (fun x : Symbol k => x.val) h
  exact hh

theorem cell_ne_left {k : ℕ} (a : Fin (k + 1)) : cell a ≠ leftEnd k := by
  intro h
  have := congrArg Fin.val h
  simp [cell, leftEnd] at this
  have := a.isLt
  omega

theorem cell_ne_right {k : ℕ} (a : Fin (k + 1)) : cell a ≠ rightEnd k := by
  intro h
  have := congrArg Fin.val h
  simp [cell, rightEnd] at this
  have := a.isLt
  omega

theorem left_ne_right (k : ℕ) : leftEnd k ≠ rightEnd k := by
  intro h
  have := congrArg Fin.val h
  simp [leftEnd, rightEnd] at this

/-- A physical boundary queue beginning with the right end marker. Its clockwise
continuation is the left marker followed by the represented cells, left to right. -/
def rightInput {k : ℕ} (xs : List (Fin (k + 1))) : List (Symbol k) :=
  rightEnd k :: leftEnd k :: xs.map cell

/-- The literal queue following insertion. Read from the left marker, the new
blank is after all old cells and immediately before the right marker. -/
def rightOutput {k : ℕ} (blank : Fin (k + 1)) (xs : List (Fin (k + 1))) :
    List (Symbol k) := leftEnd k :: xs.map cell ++ [cell blank, rightEnd k]

/-- At the left end the physical queue starts at L, followed by the represented
cells and R. The head has moved onto L but no blank has yet been inserted. -/
def leftInput {k : ℕ} (xs : List (Fin (k + 1))) : List (Symbol k) :=
  leftEnd k :: xs.map cell ++ [rightEnd k]

/-- Literal FIFO result. Its circular order from L is L, blank, old cells, R. -/
def leftOutput {k : ℕ} (blank : Fin (k + 1)) (xs : List (Fin (k + 1))) :
    List (Symbol k) := xs.map cell ++ [rightEnd k, leftEnd k, cell blank]

inductive Side where
  | left | right
  deriving DecidableEq

/-- Exactly one new framed symbol is added at either boundary. -/
theorem right_growth_bits {k : ℕ} (blank : Fin (k + 1)) (xs : List (Fin (k + 1))) :
    (frames (rightOutput blank xs)).length = (frames (rightInput xs)).length + (k + 4) := by
  simp [rightOutput, rightInput, frames_length, Nat.add_mul]
  omega

theorem left_growth_bits {k : ℕ} (blank : Fin (k + 1)) (xs : List (Fin (k + 1))) :
    (frames (leftOutput blank xs)).length = (frames (leftInput xs)).length + (k + 4) := by
  simp [leftOutput, leftInput, frames_length, Nat.add_mul]
  omega

/-- An executable total finite-alphabet rule; it preserves the latched source
state. Only the relevant end marker grows; all other symbols are copied. -/
def rule {m k : ℕ} (side : Side) (blank : Fin (k + 1)) : Rule m (k + 2) :=
  fun q a => (q, match side with
    | .right => if a = rightEnd k then .two (cell blank) (rightEnd k) else .one a
    | .left => if a = leftEnd k then .two (leftEnd k) (cell blank) else .one a)

/-- A right crossing, from the marker itself, performs a real two-symbol write.
The old cells and both end markers occur literally in the output queue. -/
theorem extend_right {m k : ℕ} (q r : SourceState m)
    (blank : Fin (k + 1)) (xs : List (Fin (k + 1))) :
    Section2StatefulWrites.run (rule .right blank)
      ((k + 4) + (xs.length + 1) * (k + 4) + (k + 4))
      (⟨q, r, false, .start⟩, frames (rightInput xs)) =
    (⟨q, q, true, .done⟩, frames (rightOutput blank xs)) := by
  have h := Section2StatefulWrites.transition (rule .right blank) q r
    (rightEnd k) (leftEnd k :: xs.map cell)
  simpa [rule, choose, written, rightInput, rightOutput, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h

/-- The analogous actual insertion at the left marker, with no queue rotation. -/
theorem extend_left {m k : ℕ} (q r : SourceState m)
    (blank : Fin (k + 1)) (xs : List (Fin (k + 1))) :
    Section2StatefulWrites.run (rule .left blank)
      ((k + 4) + (xs.length + 1) * (k + 4) + (k + 4))
      (⟨q, r, false, .start⟩, frames (leftInput xs)) =
    (⟨q, q, true, .done⟩, frames (leftOutput blank xs)) := by
  have h := Section2StatefulWrites.transition (rule .left blank) q r
    (leftEnd k) (xs.map cell ++ [rightEnd k])
  simpa [rule, choose, written, leftInput, leftOutput, List.append_assoc, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h

/-- Every intermediate queue, including the terminal one, is nonempty. -/
theorem extension_nonempty {m k : ℕ} (side : Side) (q r : SourceState m)
    (blank : Fin (k + 1)) (xs : List (Fin (k + 1))) (j : ℕ) :
    (Section2StatefulWrites.run (rule side blank) j
      (⟨q, r, false, .start⟩,
        frames (match side with | .right => rightInput xs | .left => leftInput xs))).2 ≠ [] := by
  apply Section2StatefulWrites.run_nonempty
  cases side <;> simp [rightInput, leftInput, frames, frame]

/-- The theorem-level bit count; the program does not inspect a tape length. -/
def traversalTime (n : ℕ) : List (Fin (n + 1)) → List (Fin (n + 1)) → ℕ
  | [], _ => 0
  | a :: ys, zs =>
      (n + 2) + (ys.length + zs.length) * (n + 2) + (n + 2) +
        traversalTime n ys (zs ++ [a])

/-- Each copied frame is reached by the actual `.done` restart step. -/
theorem traverse_copies {n : ℕ} (f : Fin (n + 1) → Write n)
    (ys zs : List (Fin (n + 1))) (h : ∀ a ∈ ys, f a = .one a) :
    Section2BinaryWrites.run f (traversalTime n ys zs) (.done, frames (ys ++ zs)) =
      (.done, frames (zs ++ ys)) := by
  induction ys generalizing zs with
  | nil => simp [traversalTime, Section2BinaryWrites.run]
  | cons a ys ih =>
    have ha : f a = .one a := h a (by simp)
    have hy : ∀ b ∈ ys, f b = .one b := by
      intro b hb
      exact h b (by simp [hb])
    simp only [traversalTime, List.cons_append]
    rw [Section2BinaryWrites.run_add]
    have ht := Section2BinaryWrites.transition_from_done f a (ys ++ zs)
    simp only [List.length_append, ha, written] at ht
    rw [ht]
    simpa [List.append_assoc] using ih (zs ++ [a]) hy

/-- Right growth followed by executable copies to the new blank, in one and
the same binary table. The first physical frame is the new head. -/
theorem extend_right_to_blank {m k : ℕ} (q : SourceState m)
    (blank : Fin (k + 1)) (xs : List (Fin (k + 1))) :
    let f := choose (rule (m := m) .right blank) q
    let ys := leftEnd k :: xs.map cell
    let zs := [cell blank, rightEnd k]
    Section2BinaryWrites.run f
      (((k + 4) + (xs.length + 1) * (k + 4) + (k + 4)) +
        traversalTime (k + 2) ys zs)
      (.start, frames (rightInput xs)) =
        (.done, frames (zs ++ ys)) := by
  dsimp only
  rw [Section2BinaryWrites.run_add]
  have hg := Section2BinaryWrites.transition_framed
    (choose (rule (m := m) .right blank) q) (rightEnd k)
      (leftEnd k :: xs.map cell)
  have hg' : Section2BinaryWrites.run (choose (rule (m := m) .right blank) q)
      ((k + 4) + (xs.length + 1) * (k + 4) + (k + 4))
      (.start, frames (rightInput xs)) =
      (.done, frames ((leftEnd k :: xs.map cell) ++ [cell blank, rightEnd k])) := by
    simpa [rightInput, rule, choose, written, Nat.add_comm, Nat.add_left_comm,
      Nat.add_assoc] using hg
  rw [hg']
  apply traverse_copies
  intro a ha
  simp only [List.mem_cons, List.mem_map] at ha
  rcases ha with rfl | ⟨x, hx, rfl⟩
  · simp [choose, rule, left_ne_right]
  · simp [choose, rule, cell_ne_right]

/-- On a nonempty queue, restart and start have the same first real bit step. -/
theorem from_done_eq_start {n : ℕ} (f : Fin (n + 1) → Write n)
    (t : ℕ) (b : Bool) (tail : List Bool) :
    Section2BinaryWrites.run f (t + 1) (.done, b :: tail) =
      Section2BinaryWrites.run f (t + 1) (.start, b :: tail) := by
  simp only [Section2BinaryWrites.run, Section2BinaryWrites.done_step_eq_start]

/-- One complete right crossing: starting at the last old cell, physically copy
it, grow the right end, and copy intervening frames until the fresh blank is
actually first. This specific crossing leaves the old scanned cell unchanged. -/
theorem cross_right {m k : ℕ} (q : SourceState m)
    (blank a : Fin (k + 1)) (pre : List (Fin (k + 1))) :
    let f := choose (rule (m := m) .right blank) q
    let rest := rightEnd k :: leftEnd k :: pre.map cell
    let old := pre ++ [a]
    let growTime := (k + 4) + (old.length + 1) * (k + 4) + (k + 4)
    let ys := leftEnd k :: old.map cell
    let zs := [cell blank, rightEnd k]
    let firstTime := (k + 4) + rest.length * (k + 4) + (k + 4)
    Section2BinaryWrites.run f (firstTime + (growTime + traversalTime (k + 2) ys zs))
      (.start, frames (cell a :: rest)) = (.done, frames (zs ++ ys)) := by
  dsimp only
  rw [Section2BinaryWrites.run_add]
  have hcopy := Section2BinaryWrites.transition_framed
    (choose (rule (m := m) .right blank) q) (cell a)
      (rightEnd k :: leftEnd k :: pre.map cell)
  simp only [choose, rule, cell_ne_right, ↓reduceIte, written] at hcopy
  rw [hcopy]
  have hg := extend_right_to_blank q blank (pre ++ [a])
  dsimp only at hg
  have he : frames (rightInput (pre ++ [a])) =
      frames ((rightEnd k :: leftEnd k :: pre.map cell) ++ [cell a]) := by
    simp [rightInput]
  rw [he] at hg
  have hn : ∃ t, (k + 4 + ((pre ++ [a]).length + 1) * (k + 4) + (k + 4) +
      traversalTime (k + 2) (leftEnd k :: List.map cell (pre ++ [a]))
        [cell blank, rightEnd k]) = t + 1 := by
    refine ⟨k + 3 + ((pre ++ [a]).length + 1) * (k + 4) + (k + 4) +
      traversalTime (k + 2) (leftEnd k :: List.map cell (pre ++ [a]))
        [cell blank, rightEnd k], ?_⟩
    omega
  rcases hn with ⟨t, ht⟩
  rw [ht] at hg ⊢
  have hword : frames ((rightEnd k :: leftEnd k :: pre.map cell) ++ [cell a]) =
      false :: (code (rightEnd k) ++ frames (leftEnd k :: pre.map cell ++ [cell a])) := by
    simp [frames, frame]
  rw [hword] at hg ⊢
  rw [from_done_eq_start]
  exact hg

/-- The actual binary machine never reaches its empty-input stutter from the
nonempty right-boundary configuration, at any time. -/
theorem cross_nonempty {m k : ℕ} (q : SourceState m)
    (blank a : Fin (k + 1)) (pre : List (Fin (k + 1))) (j : ℕ) :
    (Section2BinaryWrites.run (choose (rule (m := m) .right blank) q) j
      (.start, frames (cell a :: rightEnd k :: leftEnd k :: pre.map cell))).2 ≠ [] := by
  apply Section2BinaryWrites.run_nonempty
  simp [frames, frame]

#print axioms cross_right
#print axioms cross_nonempty
#print axioms traverse_copies
#print axioms extend_right_to_blank
#print axioms extend_right
#print axioms extend_left
end Section2Boundary
