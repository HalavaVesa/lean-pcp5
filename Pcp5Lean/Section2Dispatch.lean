import Pcp5Lean.Section2OrdinaryLatch
import Pcp5Lean.Section2Boundary

/-! A finite, bit-consuming classifier for the frame reached by a move. -/
namespace Section2Dispatch
open Section2BinaryDecoder Section2BinaryWrites Section2Boundary Section2OrdinaryLatch

/-- `dir = false` selects L; `dir = true` selects R. The action is carried
unchanged through the entire test and into either continuation. -/
inductive Control (m n : ℕ) where
  | header (act : Action m n)
  | data (act : Action m n) (i : Fin (n+2)) (d : Section2BinaryDecoder.Control n)
  | classified (act : Action m n) (boundary : Bool)
  deriving DecidableEq, Fintype

def target {m k : ℕ} (act : Action m (k+2)) : Symbol k :=
  if act.dir then rightEnd k else leftEnd k

def table {m k : ℕ} (s : Control m (k+2)) (b : Bool) : Control m (k+2) × List Bool :=
  match s with
  | .header act => (.data act 0 (0,none), [b])
  | .data act i d =>
    let d' := update d b
    (if i.val = k+2 then .classified act (d'.2.getD 0 == target act)
      else .data act (i+1) d', [b])
  | .classified act boundary => (.classified act boundary, [b])

def step {m k : ℕ} (c : Control m (k+2) × List Bool) : Control m (k+2) × List Bool :=
  match c.2 with
  | [] => c
  | b::tail => let p := table c.1 b; (p.1, tail ++ p.2)

def run {m k : ℕ} : ℕ → Control m (k+2) × List Bool → Control m (k+2) × List Bool
  | 0, c => c
  | t+1, c => run t (step c)

theorem run_add {m k : ℕ} (t u : ℕ) (c : Control m (k+2) × List Bool) :
    run (t+u) c = run u (run t c) := by
  induction t generalizing c with
  | zero => simp [run]
  | succ t ih => simp only [Nat.succ_add, run, ih]

theorem data_prefix {m k : ℕ} (act : Action m (k+2))
    (w tail : List Bool) (j : ℕ) (h : j+w.length ≤ k+2)
    (d : Section2BinaryDecoder.Control (k+2)) :
    run w.length (.data act ⟨j, by omega⟩ d, w ++ tail) =
      (.data act ⟨j+w.length, by omega⟩ (w.foldl update d), tail ++ w) := by
  induction w generalizing j d tail with
  | nil => simp [run]
  | cons b w ih =>
    have hj : j ≠ k+2 := by simp only [List.length_cons] at h; omega
    simp only [List.length_cons, List.cons_append, run, step, table, hj, ↓reduceIte]
    have hi : (⟨j, by omega⟩ : Fin (k+4)) + 1 = ⟨j+1, by omega⟩ := by
      apply Fin.ext
      simp only [Fin.val_add, Fin.val_one]
      rw [Nat.mod_eq_of_lt (by omega)]
    rw [hi, List.append_assoc, ih]
    · simp [List.foldl_cons, List.append_assoc, Nat.add_comm, Nat.add_left_comm]
    · simp only [List.length_cons] at h; omega

theorem data_full {m k : ℕ} (act : Action m (k+2)) (w tail : List Bool)
    (h : w.length = k+3) (d : Section2BinaryDecoder.Control (k+2)) :
    run (k+3) (.data act 0 d, w ++ tail) =
      (.classified act ((w.foldl update d).2.getD 0 == target act), tail ++ w) := by
  induction w using List.reverseRecOn with
  | nil => simp at h
  | append_singleton p b ih =>
    have hp : p.length = k+2 := by simp at h; omega
    have hs := data_prefix act p (b::tail) 0 (by simp [hp]) d
    simp only [zero_add, hp] at hs
    have ha : k+3 = p.length+1 := by omega
    conv_lhs => rw [ha, run_add]
    rw [show (p ++ [b]) ++ tail = p ++ (b::tail) by simp [List.append_assoc]]
    rw [hp]
    have hz : (⟨0, by omega⟩ : Fin (k+4)) = 0 := rfl
    rw [hz] at hs
    rw [hs]
    simp [run, step, table, List.foldl_append, List.append_assoc]

/-- Classification consumes every bit of the reached frame, copies it, and
leaves the FIFO *after* that frame; no free head repositioning is hidden. -/
theorem classify_frame {m k : ℕ} (act : Action m (k+2))
    (a : Symbol k) (tail : List Bool) :
    run (k+4) (.header act, frame a ++ tail) =
      (.classified act (a == target act), tail ++ frame a) := by
  have hc : (code a).foldl update ((0, none) : Section2BinaryDecoder.Control (k+2)) =
      (0, some a) := by
    have hd := decode_block a []
    have hp := Section2BinaryDecoder.run_prefix (code a) []
      ((0, none) : Section2BinaryDecoder.Control (k+2))
    rw [code_length] at hp
    rw [hp] at hd
    exact congrArg Prod.fst hd
  have h := data_full act (code a) (tail ++ [false]) (code_length a)
    ((0, none) : Section2BinaryDecoder.Control (k+2))
  rw [hc] at h
  simpa [frame, run, step, table, List.append_assoc] using h

/-- A cell is an interior destination for either direction. -/
theorem classify_cell {m k : ℕ} (act : Action m (k+2))
    (a : Fin (k+1)) (tail : List Bool) :
    run (k+4) (.header act, frame (cell a) ++ tail) =
      (.classified act false, tail ++ frame (cell a)) := by
  rw [classify_frame]
  cases h : act.dir <;> simp [target, h, cell_ne_left, cell_ne_right]

/-- The selected end marker is a boundary destination. -/
theorem classify_boundary {m k : ℕ} (act : Action m (k+2)) (tail : List Bool) :
    run (k+4) (.header act, frame (target act) ++ tail) =
      (.classified act true, tail ++ frame (target act)) := by
  simpa using classify_frame act (target act) tail

/-- The opposite marker is not misclassified as the selected boundary. -/
theorem classify_opposite {m k : ℕ} (act : Action m (k+2)) (tail : List Bool) :
    let opposite := if act.dir then leftEnd k else rightEnd k
    run (k+4) (.header act, frame opposite ++ tail) =
      (.classified act false, tail ++ frame opposite) := by
  dsimp only
  rw [classify_frame]
  cases h : act.dir <;> simp [target, h, left_ne_right, Ne.symm (left_ne_right k)]

theorem table_output {m k : ℕ} (s : Control m (k+2)) (b : Bool) :
    (table s b).2 = [b] := by
  cases s <;> simp [table]

theorem run_nonempty {m k : ℕ} (t : ℕ) (c : Control m (k+2) × List Bool)
    (h : c.2 ≠ []) : (run t c).2 ≠ [] := by
  induction t generalizing c with
  | zero => exact h
  | succ t ih =>
    apply ih
    rcases c with ⟨s,w⟩
    cases w with
    | nil => simp at h
    | cons b tail => simp [step, table_output]

end Section2Dispatch
