import Pcp5Lean.Section2Controller
import Mathlib.Computability.TuringMachine.PostTuringMachine

/-! Effective initialization for the repeatable binary clockwise controller.
The source machine uses simultaneous write-and-move rules on Mathlib's
bi-infinite `Turing.Tape`, not the separate-instruction TM0 transition system.
The starting configuration is Mathlib's actual `TM0.init` with explicit
inhabitants: the machine's blank and designated start state. -/
namespace Section2Initialization
open Section2BinaryDecoder Section2BinaryWrites Section2Boundary
open Section2StatefulWrites Section2OrdinaryLatch Section2LeftHandoff
open Section2ReadyInterface Section2Controller

/-- A finite ordinary deterministic write-and-move rule table, a blank, and
an actual designated start state. Halt conventions are deliberately separate. -/
structure Machine (m k : ℕ) where
  start : SourceState m
  blank : Fin (k + 1)
  rule : SourceState m → Fin (k + 1) → Action m k

/-- Actual ordinary start state and doubly-infinite tape, with the first input
cell under the head, or a blank under the head for the empty input. -/
def ordinaryStart {m k : ℕ} (M : Machine m k) (input : List (Fin (k + 1))) :
    @Turing.TM0.Cfg (Fin (k + 1)) (SourceState m) ⟨M.blank⟩ :=
  @Turing.TM0.init (Fin (k + 1)) (SourceState m) ⟨M.start⟩ ⟨M.blank⟩ input

/-- Effective finite representative of the very same starting tape. No extra
blank is added to a nonempty input; boundaries supply blanks when crossed. -/
def initialConfig {m k : ℕ} (M : Machine m k) (input : List (Fin (k + 1))) :
    Config m k :=
  match input with
  | [] => ⟨M.start, [], M.blank, []⟩
  | a :: tail => ⟨M.start, [], a, tail⟩

/-- Interpret a finite represented tape as Mathlib's infinite tape. `before`
is stored left-to-right, hence it is reversed on Mathlib's left half-tape. -/
def ordinaryTape {m k : ℕ} (M : Machine m k) (c : Config m k) :
    @Turing.Tape (Fin (k + 1)) ⟨M.blank⟩ :=
  @Turing.Tape.mk₂ (Fin (k + 1)) ⟨M.blank⟩ c.before.reverse (c.head :: c.after)

def represents {m k : ℕ} (M : Machine m k) (c : Config m k)
    (actual : @Turing.TM0.Cfg (Fin (k + 1)) (SourceState m) ⟨M.blank⟩) : Prop :=
  letI : Inhabited (Fin (k + 1)) := ⟨M.blank⟩
  c.state = actual.q ∧ ordinaryTape M c = actual.Tape

/-- No representation hypothesis: the constructed finite tape is exactly the
actual infinite ordinary start tape, including the head and blank tails. -/
theorem initial_represents_start {m k : ℕ} (M : Machine m k)
    (input : List (Fin (k + 1))) : represents M (initialConfig M input) (ordinaryStart M input) := by
  let : Inhabited (Fin (k + 1)) := ⟨M.blank⟩
  cases input with
  | nil =>
    constructor
    · rfl
    · change Turing.Tape.mk₂ [] [M.blank] = Turing.Tape.mk₂ [] []
      rfl
  | cons a tail =>
    constructor
    · rfl
    · rfl

/-- Simultaneous write-and-move source semantics on the genuine infinite tape.
`true` moves right, `false` moves left. -/
def ordinaryStep {m k : ℕ} (M : Machine m k)
    (actual : @Turing.TM0.Cfg (Fin (k + 1)) (SourceState m) ⟨M.blank⟩) :
    @Turing.TM0.Cfg (Fin (k + 1)) (SourceState m) ⟨M.blank⟩ :=
  letI : Inhabited (Fin (k + 1)) := ⟨M.blank⟩
  let act := M.rule actual.q actual.Tape.head
  ⟨act.next, (actual.Tape.write act.write).move (if act.dir then .right else .left)⟩

/-- The finite boundary-growth operation is a faithful ordinary tape step,
not merely a transition on a finite list. -/
theorem sourceStep_represents {m k : ℕ} (M : Machine m k) (c : Config m k)
    (actual : @Turing.TM0.Cfg (Fin (k + 1)) (SourceState m) ⟨M.blank⟩)
    (h : represents M c actual) :
    represents M (sourceStep (liftRule M.rule) M.blank c (M.rule c.state c.head).write)
      (ordinaryStep M actual) := by
  let : Inhabited (Fin (k + 1)) := ⟨M.blank⟩
  rcases c with ⟨q, before, head, after⟩
  rcases actual with ⟨q', tape⟩
  rcases h with ⟨hq, ht⟩
  dsimp only at hq ht
  subst q'
  subst tape
  dsimp [represents, ordinaryStep]
  simp only [sourceStep, liftRule_cell]
  cases hd : (M.rule q head).dir with
  | true =>
    cases after with
    | nil =>
      simp [hd, ordinaryTape, Turing.Tape.mk₂, Turing.Tape.mk',
        Turing.Tape.write, Turing.Tape.move, Turing.ListBlank.head_mk,
        Turing.ListBlank.tail_mk, Turing.ListBlank.cons_mk, List.reverse_append]
    | cons a tail =>
      simp [hd, ordinaryTape, Turing.Tape.mk₂, Turing.Tape.mk',
        Turing.Tape.write, Turing.Tape.move, Turing.ListBlank.head_mk,
        Turing.ListBlank.tail_mk, Turing.ListBlank.cons_mk, List.reverse_append]
  | false =>
    cases hb : before.reverse with
    | nil =>
      have he : before = [] := by
        have h := congrArg List.reverse hb
        simpa using h
      subst before
      simp [hd, ordinaryTape, Turing.Tape.mk₂, Turing.Tape.mk',
        Turing.Tape.write, Turing.Tape.move, Turing.ListBlank.head_mk,
        Turing.ListBlank.tail_mk, Turing.ListBlank.cons_mk]
    | cons a tail =>
      have he : before = tail.reverse ++ [a] := by
        have h := congrArg List.reverse hb
        simpa using h
      subst before
      simp [hd, ordinaryTape, Turing.Tape.mk₂, Turing.Tape.mk',
        Turing.Tape.write, Turing.Tape.move, Turing.ListBlank.head_mk,
        Turing.ListBlank.tail_mk, Turing.ListBlank.cons_mk]

/-- Explicit seed: physical head bit first, followed by the remaining input,
right delimiter, left delimiter, in that literal order. -/
def seed {m k : ℕ} (M : Machine m k) (input : List (Fin (k + 1))) : List Bool :=
  match input with
  | [] => frames [cell M.blank, rightEnd k, leftEnd k]
  | a :: tail => frames (cell a :: tail.map cell ++ [rightEnd k, leftEnd k])

/-- Effective controller start: the actual designated state at Ready and the
explicit binary seed, not an assumed or externally reset configuration. -/
def binaryStart {m k : ℕ} (M : Machine m k) (input : List (Fin (k + 1))) :
    Unified m (k + 2) × List Bool :=
  (.handoff (.ready M.start), seed M input)

theorem seed_exact_ready {m k : ℕ} (M : Machine m k) (input : List (Fin (k + 1))) :
    binaryStart M input = encode (initialConfig M input) := by
  cases input <;> simp [binaryStart, seed, encode, initialConfig, readyQueue, readyFrames]

theorem seed_nonempty {m k : ℕ} (M : Machine m k) (input : List (Fin (k + 1))) :
    seed M input ≠ [] := by
  have h := readyQueue_nonempty (initialConfig M input).before
    (initialConfig M input).head (initialConfig M input).after
  have he := congrArg Prod.snd (seed_exact_ready M input)
  exact fun hn => h (by simpa [binaryStart, encode, hn] using he.symm)

theorem seed_length {m k : ℕ} (M : Machine m k) (input : List (Fin (k + 1))) :
    (seed M input).length = (max 1 input.length + 2) * (k + 4) := by
  cases input <;> simp [seed, frames_length]

/-- Exact head alignment: for a nonempty word the first input cell is
scanned; the empty input scans a newly represented blank. -/
theorem initial_head {m k : ℕ} (M : Machine m k) (input : List (Fin (k + 1))) :
    (initialConfig M input).before = [] ∧
    (initialConfig M input).head = input.headD M.blank ∧
    (initialConfig M input).after = input.tail := by
  cases input <;> simp [initialConfig]

theorem initial_empty {m k : ℕ} (M : Machine m k) :
    binaryStart M [] =
      (.handoff (.ready M.start), frames [cell M.blank, rightEnd k, leftEnd k]) := rfl

theorem initial_cons {m k : ℕ} (M : Machine m k) (a : Fin (k + 1))
    (tail : List (Fin (k + 1))) :
    binaryStart M (a :: tail) =
      (.handoff (.ready M.start),
        frames (cell a :: tail.map cell ++ [rightEnd k, leftEnd k])) := rfl

/-- Every binary table row is a lawful one- or two-bit clockwise write,
including malformed or otherwise unreachable control states. -/
theorem compiled_rows_lawful {m k : ℕ} (M : Machine m k)
    (s : Unified m (k + 2)) (b : Bool) :
    (unifiedTable (liftRule M.rule) M.blank s b).2.length = 1 ∨
      (unifiedTable (liftRule M.rule) M.blank s b).2.length = 2 :=
  unified_table_length (liftRule M.rule) M.blank s b

/-- Every actual binary execution from the seed retains a nonempty physical
circle; in particular the empty-queue stutter branch is never used. -/
theorem seed_run_nonempty {m k : ℕ} (M : Machine m k)
    (input : List (Fin (k + 1))) (t : ℕ) :
    (unifiedRun (liftRule M.rule) M.blank t (binaryStart M input)).2 ≠ [] := by
  apply unified_run_nonempty
  exact seed_nonempty M input

/-- The first complete ordinary step is performed by the actual binary table;
no framing, head-position, marker-write, or Ready assumption is supplied. -/
theorem start_first_ready {m k : ℕ} (M : Machine m k)
    (input : List (Fin (k + 1))) :
    ∃ t, 0 < t ∧
      unifiedRun (liftRule M.rule) M.blank t (binaryStart M input) =
        encode (sourceStep (liftRule M.rule) M.blank (initialConfig M input)
          (M.rule M.start (initialConfig M input).head).write) := by
  rw [seed_exact_ready]
  have hs : (initialConfig M input).state = M.start := by cases input <;> simp [initialConfig]
  simpa only [hs] using ordinary_ready_to_ready M.rule M.blank (initialConfig M input)

/-- Initialization and the first actual macrostep, with an exact Ready
endpoint representing the next infinite-tape ordinary configuration. -/
theorem start_step_correct {m k : ℕ} (M : Machine m k)
    (input : List (Fin (k + 1))) :
    ∃ (t : ℕ) (next : Config m k), 0 < t ∧
      unifiedRun (liftRule M.rule) M.blank t (binaryStart M input) = encode next ∧
      represents M next (ordinaryStep M (ordinaryStart M input)) := by
  let c := initialConfig M input
  let next := sourceStep (liftRule M.rule) M.blank c (M.rule c.state c.head).write
  obtain ⟨t, ht, hr⟩ := ordinary_ready_to_ready M.rule M.blank c
  refine ⟨t, next, ht, ?_, ?_⟩
  · simpa [c, next, seed_exact_ready] using hr
  · exact sourceStep_represents M c (ordinaryStart M input) (initial_represents_start M input)

#print axioms initial_represents_start
#print axioms sourceStep_represents
#print axioms initial_head
#print axioms seed_exact_ready
#print axioms seed_nonempty
#print axioms seed_length
#print axioms compiled_rows_lawful
#print axioms seed_run_nonempty
#print axioms start_first_ready
#print axioms start_step_correct
end Section2Initialization
