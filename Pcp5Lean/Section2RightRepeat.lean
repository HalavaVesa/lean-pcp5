import Pcp5Lean.Section2RightRestart

/-! Repeat actual right crossings from the executable ready control. -/
namespace Section2RightRepeat
open Section2BinaryWrites Section2StatefulWrites Section2Boundary Section2RightRestart

/-- Proof-side duration of a crossing; the controller does not inspect it. -/
def crossingTime {k : ℕ} (blank b : Fin (k+1)) (pre : List (Fin (k+1))) : ℕ :=
  let old := pre ++ [b]
  let rest := rightEnd k :: leftEnd k :: pre.map cell
  let growTail := leftEnd k :: old.map cell
  let firstTime := (k+4) + rest.length*(k+4) + (k+4)
  let growTime := (k+4) + growTail.length*(k+4) + (k+4)
  let detectTime := (old.length+3)*(k+4)
  let xs1 := old.map cell ++ [cell blank, rightEnd k]
  let xs2 := leftEnd k :: old.map cell ++ [cell blank]
  firstTime + growTime + detectTime + passTime xs1 + passTime xs2

theorem crossingTime_pos {k : ℕ} (blank b : Fin (k+1)) (pre : List (Fin (k+1))) :
    0 < crossingTime blank b pre := by
  simp only [crossingTime]
  omega

/-- Ready takes exactly the same first consumed bit as a fresh writer. -/
theorem ready_run {m k : ℕ} (δ : Rule m (k+2)) (blank : Fin (k+1))
    (q : SourceState m) (w : List Bool) (t : ℕ) (ht : 0 < t) (hw : w ≠ []) :
    run δ blank t (.ready q, w) = run δ blank t (.writing ⟨q,q,false,.start⟩, w) := by
  cases t with
  | zero => omega
  | succ t =>
    cases w with
    | nil => exact (hw rfl).elim
    | cons b tail => simp only [Section2RightRestart.run, ready_step]

/-- A crossing can start from ready, not merely from a separately initialized writer. -/
theorem ready_cross_right {m k : ℕ} (δ : Rule m (k+2))
    (blank a b : Fin (k+1)) (pre : List (Fin (k+1))) (q q' : SourceState m)
    (h : δ q (cell a) = (q', .one (cell b))) :
    run δ blank (crossingTime blank b pre)
      (.ready q, frames (cell a :: rightEnd k :: leftEnd k :: pre.map cell)) =
      (.ready q', frames ([cell blank, rightEnd k, leftEnd k] ++ (pre ++ [b]).map cell)) := by
  rw [ready_run δ blank q _ _ (crossingTime_pos blank b pre) (by simp [frames, frame])]
  exact cross_right δ blank a b pre q q q' h

structure Frontier (m k : ℕ) where
  state : SourceState m
  pre : List (Fin (k+1))
  head : Fin (k+1)

def encoding {m k : ℕ} (f : Frontier m k) : Control m (k+2) × List Bool :=
  (.ready f.state, frames (cell f.head :: rightEnd k :: leftEnd k :: f.pre.map cell))

def advance {m k : ℕ} (blank : Fin (k+1))
    (next : SourceState m → Fin (k+1) → SourceState m)
    (write : SourceState m → Fin (k+1) → Fin (k+1)) (f : Frontier m k) : Frontier m k :=
  ⟨next f.state f.head, f.pre ++ [write f.state f.head], blank⟩

def iterate {m k : ℕ} (blank : Fin (k+1))
    (next : SourceState m → Fin (k+1) → SourceState m)
    (write : SourceState m → Fin (k+1) → Fin (k+1)) : ℕ → Frontier m k → Frontier m k
  | 0, f => f
  | n+1, f => iterate blank next write n (advance blank next write f)

def totalTime {m k : ℕ} (blank : Fin (k+1))
    (next : SourceState m → Fin (k+1) → SourceState m)
    (write : SourceState m → Fin (k+1) → Fin (k+1)) : ℕ → Frontier m k → ℕ
  | 0, _ => 0
  | n+1, f => crossingTime blank (write f.state f.head) f.pre +
      totalTime blank next write n (advance blank next write f)

/-- Every macrostep is a real crossing of the same finite bit controller; the
    selected writes and state updates may depend arbitrarily on state and cell. -/
theorem repeated_right_crossings {m k : ℕ} (δ : Rule m (k+2)) (blank : Fin (k+1))
    (next : SourceState m → Fin (k+1) → SourceState m)
    (write : SourceState m → Fin (k+1) → Fin (k+1))
    (h : ∀ q a, δ q (cell a) = (next q a, .one (cell (write q a))))
    (n : ℕ) (f : Frontier m k) :
    run δ blank (totalTime blank next write n f) (encoding f) =
      encoding (iterate blank next write n f) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [totalTime, iterate, Section2RightRestart.run_add]
    have hc := ready_cross_right δ blank f.head (write f.state f.head) f.pre
      f.state (next f.state f.head) (h f.state f.head)
    change run δ blank (crossingTime blank (write f.state f.head) f.pre) (encoding f) =
      encoding (advance blank next write f) at hc
    rw [hc]
    exact ih _

/-- Time strictly advances for every sequence of crossings. -/
theorem totalTime_at_least {m k : ℕ} (blank : Fin (k+1))
    (next : SourceState m → Fin (k+1) → SourceState m)
    (write : SourceState m → Fin (k+1) → Fin (k+1)) (n : ℕ) (f : Frontier m k) :
    n ≤ totalTime blank next write n f := by
  induction n generalizing f with
  | zero => simp [totalTime]
  | succ n ih =>
    simp only [totalTime]
    have hp := crossingTime_pos blank (write f.state f.head) f.pre
    have hn := ih (advance blank next write f)
    omega

/-- Each crossing extends the represented tape by exactly one cell. -/
theorem iterate_prefix_length {m k : ℕ} (blank : Fin (k+1))
    (next : SourceState m → Fin (k+1) → SourceState m)
    (write : SourceState m → Fin (k+1) → Fin (k+1)) (n : ℕ) (f : Frontier m k) :
    (iterate blank next write n f).pre.length = f.pre.length + n := by
  induction n generalizing f with
  | zero => simp [iterate]
  | succ n ih =>
    simp only [iterate, ih, advance, List.length_append, List.length_singleton]
    omega

/-- Starting at ready the actual queue remains nonempty at every bit step,
    including between macrostep endpoints. -/
theorem ready_never_empty {m k : ℕ} (δ : Rule m (k+2)) (blank : Fin (k+1))
    (f : Frontier m k) (t : ℕ) : (run δ blank t (encoding f)).2 ≠ [] := by
  apply Section2RightRestart.run_nonempty
  simp [encoding, frames, frame]

end Section2RightRepeat
