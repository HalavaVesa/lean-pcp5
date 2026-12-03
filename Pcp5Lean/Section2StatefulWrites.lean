import Pcp5Lean.Section2BinaryWrites

/-! A finite state latch for the framed binary writer. -/
namespace Section2StatefulWrites
open Section2BinaryDecoder Section2BinaryWrites

abbrev SourceState (m : ℕ) := Fin (m + 1)
abbrev Rule (m n : ℕ) := SourceState m → Fin (n + 1) → SourceState m × Write n

/-- `old` remains fixed through a macrostep; `next` is latched when decoding ends. -/
structure State (m n : ℕ) where
  old : SourceState m
  next : SourceState m
  locked : Bool
  inner : Section2BinaryWrites.State n
  deriving DecidableEq, Fintype

def choose {m n : ℕ} (δ : Rule m n) (q : SourceState m) (a : Fin (n + 1)) : Write n :=
  (δ q a).2

def step {m n : ℕ} (δ : Rule m n) (c : State m n × List Bool) : State m n × List Bool :=
  match c.2 with
  | [] => c
  | b :: tail =>
    let s := c.1
    let fire := match s.inner with
      | .scan i _ => !s.locked && (i.val == n)
      | _ => false
    let next := match s.inner with
      | .scan _ d => if fire then (δ s.old ((update d b).2.getD 0)).1 else s.next
      | _ => s.next
    let p := Section2BinaryWrites.table (choose δ s.old) s.inner b
    (⟨s.old, next, s.locked || fire, p.1⟩, tail ++ p.2)

def run {m n : ℕ} (δ : Rule m n) : ℕ → State m n × List Bool → State m n × List Bool
  | 0, c => c
  | k + 1, c => run δ k (step δ c)

theorem run_add {m n : ℕ} (δ : Rule m n) (k l : ℕ) (c) :
    run δ (k + l) c = run δ l (run δ k c) := by
  induction k generalizing c with
  | zero => simp [run]
  | succ k ih => simp only [Nat.succ_add, run, ih]

/-- The old source state is never lost. -/
theorem step_old {m n : ℕ} (δ : Rule m n) (c : State m n × List Bool) :
    (step δ c).1.old = c.1.old := by
  rcases c with ⟨s, w⟩
  cases w <;> rfl

/-- Forgetting the latch gives exactly the existing binary physical step. -/
theorem step_project {m n : ℕ} (δ : Rule m n) (c : State m n × List Bool) :
    ((step δ c).1.inner, (step δ c).2) =
      Section2BinaryWrites.step (choose δ c.1.old) (c.1.inner, c.2) := by
  rcases c with ⟨s, w⟩
  cases w <;> rfl

theorem run_project {m n : ℕ} (δ : Rule m n) (k : ℕ) (c : State m n × List Bool) :
    (run δ k c).1.old = c.1.old ∧
    ((run δ k c).1.inner, (run δ k c).2) =
      Section2BinaryWrites.run (choose δ c.1.old) k (c.1.inner, c.2) := by
  induction k generalizing c with
  | zero => simp [run, Section2BinaryWrites.run]
  | succ k ih =>
    simp only [run, Section2BinaryWrites.run]
    have h := ih (step δ c)
    rw [step_old, step_project] at h
    exact h

/-- Until the last data bit, scanning keeps the latch unchanged. -/
theorem scan_prefix {m n : ℕ} (δ : Rule m n)
    (w tail : List Bool) (j : ℕ) (h : j + w.length ≤ n)
    (q r : SourceState m) (s : Control n) :
    run δ w.length (⟨q, r, false, .scan ⟨j, by omega⟩ s⟩, w ++ tail) =
      (⟨q, r, false, .scan ⟨j + w.length, by omega⟩ (w.foldl update s)⟩, tail ++ w) := by
  induction w generalizing j s tail with
  | nil => simp [run]
  | cons b w ih =>
    have hj : j ≠ n := by simp only [List.length_cons] at h; omega
    simp only [List.length_cons, List.cons_append, run, step, hj, ↓reduceIte,
      Section2BinaryWrites.table]
    simp only [Bool.not_false, Bool.true_and, Bool.false_or, beq_iff_eq, hj, ↓reduceIte]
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

theorem scan_full {m n : ℕ} (δ : Rule m n)
    (w tail : List Bool) (h : w.length = n + 1) (q r : SourceState m) (s : Control n) :
    run δ (n + 1) (⟨q, r, false, .scan 0 s⟩, w ++ tail) =
      (⟨q, (δ q ((w.foldl update s).2.getD 0)).1, true,
         .seek (choose δ q ((w.foldl update s).2.getD 0))⟩, tail ++ w) := by
  induction w using List.reverseRecOn with
  | nil => simp at h
  | append_singleton p b ih =>
    have hp : p.length = n := by simp at h; omega
    have hs := scan_prefix δ p (b :: tail) 0 (by simp [hp]) q r s
    simp only [zero_add, hp] at hs
    have ha : n + 1 = p.length + 1 := by omega
    conv_lhs => rw [ha, run_add]
    rw [show (p ++ [b]) ++ tail = p ++ (b :: tail) by simp [List.append_assoc]]
    rw [hp]
    have hz : (⟨0, by omega⟩ : Fin (n + 2)) = 0 := rfl
    rw [hz] at hs
    rw [hs]
    simp [run, step, Section2BinaryWrites.table, List.foldl_append, List.append_assoc]

theorem mark_and_decode {m n : ℕ} (δ : Rule m n) (q r : SourceState m)
    (a : Fin (n + 1)) (tail : List Bool) :
    run δ (n + 2) (⟨q, r, false, .start⟩, frame a ++ tail) =
      (⟨q, (δ q a).1, true, .seek (choose δ q a)⟩, tail ++ (true :: code a)) := by
  have hs := scan_full δ (code a) (tail ++ [true]) (code_length a) q r ((0, none) : Control n)
  have hd := decode_block a []
  have hp := Section2BinaryDecoder.run_prefix (code a) [] ((0, none) : Control n)
  rw [code_length] at hp
  rw [hp] at hd
  have hc : (code a).foldl update ((0, none) : Control n) = (0, some a) := by
    exact congrArg Prod.fst hd
  rw [hc] at hs
  have ht : n + 2 = (n + 1) + 1 := by omega
  rw [ht, run]
  simp only [frame, List.cons_append, step, Section2BinaryWrites.table, Bool.or_false]
  rw [List.append_assoc]
  simpa only [List.append_assoc, List.singleton_append, Option.getD_some] using hs

/-- A locked latch stays fixed, even if the inner writer is restarted. -/
theorem step_locked {m n : ℕ} (δ : Rule m n) (c : State m n × List Bool)
    (h : c.1.locked = true) :
    (step δ c).1.locked = true ∧ (step δ c).1.next = c.1.next := by
  rcases c with ⟨⟨q, r, locked, s⟩, w⟩
  cases locked <;> simp_all [step]
  cases w with
  | nil => simp
  | cons b w => cases s <;> simp

theorem run_locked {m n : ℕ} (δ : Rule m n) (k : ℕ) (c : State m n × List Bool)
    (h : c.1.locked = true) :
    (run δ k c).1.locked = true ∧ (run δ k c).1.next = c.1.next := by
  induction k generalizing c with
  | zero => exact ⟨h, rfl⟩
  | succ k ih =>
    simp only [run]
    have hs := step_locked δ c h
    have ht := ih (step δ c) hs.1
    exact ⟨ht.1, ht.2.trans hs.2⟩

/-- Stateful exact write, with literal physical order and the decoded next state. -/
theorem transition {m n : ℕ} (δ : Rule m n) (q r : SourceState m)
    (a : Fin (n + 1)) (xs : List (Fin (n + 1))) :
    run δ ((n + 2) + xs.length * (n + 2) + (n + 2))
      (⟨q, r, false, .start⟩, frames (a :: xs)) =
      (⟨q, (δ q a).1, true, .done⟩, frames (xs ++ written (choose δ q a))) := by
  let k := xs.length * (n + 2) + (n + 2)
  let c : State m n × List Bool :=
    (⟨q, (δ q a).1, true, .seek (choose δ q a)⟩, frames xs ++ (true :: code a))
  have hd : run δ (n + 2) (⟨q, r, false, .start⟩, frames (a :: xs)) = c := by
    simpa [frames, c] using mark_and_decode δ q r a (frames xs)
  have hp := run_project δ k c
  have hw := run_locked δ k c (by simp [c])
  have ht := Section2BinaryWrites.transition_framed (choose δ q) a xs
  rw [show (n + 2) + xs.length * (n + 2) + (n + 2) = (n + 2) + k by simp [k, Nat.add_assoc],
    Section2BinaryWrites.run_add] at ht
  have hd' := Section2BinaryWrites.mark_and_decode (choose δ q) a (frames xs)
  change Section2BinaryWrites.run (choose δ q) k
    (Section2BinaryWrites.run (choose δ q) (n + 2) (.start, frame a ++ frames xs)) = _ at ht
  rw [hd'] at ht
  change Section2BinaryWrites.run (choose δ q) k
    (.seek (choose δ q a), frames xs ++ (true :: code a)) = _ at ht
  change (run δ k c).1.old = q ∧
    ((run δ k c).1.inner, (run δ k c).2) = _ at hp
  rw [ht] at hp
  have he : run δ k c = (⟨q, (δ q a).1, true, .done⟩,
      frames (xs ++ written (choose δ q a))) := by
    rcases h : run δ k c with ⟨⟨q', r', locked', s'⟩, tape⟩
    simp only [h, c] at hp hw
    simp only [Prod.mk.injEq] at hp
    rcases hp with ⟨hq, hs, htp⟩
    cases hq; cases hs; cases htp
    cases hw.1
    cases hw.2
    rfl
  rw [show (n + 2) + xs.length * (n + 2) + (n + 2) = (n + 2) + k by simp [k, Nat.add_assoc],
    run_add, hd, he]

/-- Every stateful physical step from a nonempty queue is nonempty. -/
theorem run_nonempty {m n : ℕ} (δ : Rule m n) (k : ℕ) (c : State m n × List Bool)
    (h : c.2 ≠ []) : (run δ k c).2 ≠ [] := by
  have hp := (run_project δ k c).2
  have hn := Section2BinaryWrites.run_nonempty (choose δ c.1.old) k
    (c.1.inner, c.2) h
  intro he
  have he' := congrArg Prod.snd hp
  exact hn (he'.symm.trans he)

/-- One right move on a nonempty fixed circular tape. The first physical
frame of the result is the new head; the one-cell case wraps to the write. -/
theorem right_move {m n : ℕ} (δ : Rule m n) (q r q' : SourceState m)
    (a b : Fin (n + 1)) (xs : List (Fin (n + 1)))
    (h : δ q a = (q', .one b)) :
    run δ ((n + 2) + xs.length * (n + 2) + (n + 2))
      (⟨q, r, false, .start⟩, frames (a :: xs)) =
      (⟨q, q', true, .done⟩, frames (xs ++ [b])) := by
  simpa [choose, h, written] using transition δ q r a xs

theorem right_move_one_cell {m n : ℕ} (δ : Rule m n) (q r q' : SourceState m)
    (a b : Fin (n + 1)) (h : δ q a = (q', .one b)) :
    run δ ((n + 2) + (n + 2)) (⟨q, r, false, .start⟩, frames [a]) =
      (⟨q, q', true, .done⟩, frames [b]) := by
  simpa using right_move δ q r q' a b [] h

end Section2StatefulWrites
