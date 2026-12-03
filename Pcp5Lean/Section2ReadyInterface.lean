import Pcp5Lean.Section2RightRepeat
import Pcp5Lean.Section2LeftBoundary

/-! A common literal ready-queue interface for both crossing endpoints. -/
namespace Section2ReadyInterface
open Section2BinaryDecoder Section2BinaryWrites Section2Boundary
open Section2StatefulWrites

/-- `before` and `after` are in left-to-right tape order. The physical head
is on `head`; the list is not taken modulo cyclic rotation. -/
def readyFrames {k : ℕ} (before : List (Fin (k+1))) (head : Fin (k+1))
    (after : List (Fin (k+1))) : List (Symbol k) :=
  cell head :: after.map cell ++ [rightEnd k, leftEnd k] ++ before.map cell

def readyQueue {k : ℕ} (before : List (Fin (k+1))) (head : Fin (k+1))
    (after : List (Fin (k+1))) : List Bool := frames (readyFrames before head after)

theorem readyQueue_nonempty {k : ℕ} (before : List (Fin (k+1)))
    (head : Fin (k+1)) (after : List (Fin (k+1))) :
    readyQueue before head after ≠ [] := by
  simp [readyQueue, readyFrames, frames, frame]

/-- The existing right restart theorem's endpoint is this same physical
ready queue, with an empty right suffix. -/
theorem right_endpoint {k : ℕ} (blank : Fin (k+1)) (old : List (Fin (k+1))) :
    frames ([cell blank, rightEnd k, leftEnd k] ++ old.map cell) =
      readyQueue old blank [] := by
  simp [readyQueue, readyFrames]

/-- The existing left landing endpoint has exactly the same ready queue
shape, with an empty left prefix. This equality does not itself reset the
left controller or perform a machine transition. -/
theorem left_endpoint {k : ℕ} (blank written : Fin (k+1)) (tail : List (Fin (k+1))) :
    frames (cell blank :: cell written :: tail.map cell ++ [rightEnd k, leftEnd k]) =
      readyQueue [] blank (written::tail) := by
  simp [readyQueue, readyFrames]

/-- Both endpoints represent a nonempty tape and keep exactly two delimiters. -/
theorem readyFrames_length {k : ℕ} (before : List (Fin (k+1)))
    (head : Fin (k+1)) (after : List (Fin (k+1))) :
    (readyFrames before head after).length = before.length + 1 + after.length + 2 := by
  simp [readyFrames]
  omega

end Section2ReadyInterface
