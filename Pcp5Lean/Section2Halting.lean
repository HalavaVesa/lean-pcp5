import Pcp5Lean.Section2Initialization

/-! Terminal-state semantics for the ordinary source and binary controller.

The source uses the final-state convention: a configuration is terminal as
soon as its state is final, before looking up or executing a rule. Mathlib's
TM0 has separate write and move instructions, so its `TM0.step` is not the
simultaneous write-and-move step used here. -/
namespace Section2Halting
open Section2Initialization Section2Controller Section2LeftHandoff
open Section2OrdinaryLatch Section2StatefulWrites

/-- A decidable final-state set, independent of the total rule table. -/
structure HaltingMachine (m k : ℕ) where
  machine : Machine m k
  final : SourceState m → Bool

def sourceTerminal {m k : ℕ} (H : HaltingMachine m k)
    (c : @Turing.TM0.Cfg (Fin (k + 1)) (SourceState m) ⟨H.machine.blank⟩) : Bool :=
  letI : Inhabited (Fin (k + 1)) := ⟨H.machine.blank⟩
  H.final c.q

/-- Terminal configurations have no successor, including at time zero. -/
def sourceNext {m k : ℕ} (H : HaltingMachine m k)
    (c : @Turing.TM0.Cfg (Fin (k + 1)) (SourceState m) ⟨H.machine.blank⟩) :
    Option (@Turing.TM0.Cfg (Fin (k + 1)) (SourceState m) ⟨H.machine.blank⟩) :=
  if sourceTerminal H c then none else some (ordinaryStep H.machine c)

/-- Only the common Ready control can be final. Intermediate states are not
terminal, even when they contain a copy of a final source state. -/
def binaryTerminal {m k : ℕ} (H : HaltingMachine m k) : Unified m (k + 2) → Bool
  | .handoff (.ready q) => H.final q
  | _ => false

/-- Actual partial binary clockwise table: terminal rows have no transition;
every other row is exactly the previously verified one- or two-bit row. -/
def binaryTable {m k : ℕ} (H : HaltingMachine m k)
    (s : Unified m (k + 2)) (b : Bool) : Option (Unified m (k + 2) × List Bool) :=
  if binaryTerminal H s then none
  else some (unifiedTable (liftRule H.machine.rule) H.machine.blank s b)

/-- On a nonempty circle this executes the partial table, consuming its head
bit; an empty circle stutters only in nonterminal states. -/
def binaryNext {m k : ℕ} (H : HaltingMachine m k)
    (c : Unified m (k + 2) × List Bool) : Option (Unified m (k + 2) × List Bool) :=
  if binaryTerminal H c.1 then none
  else some (unifiedStep (liftRule H.machine.rule) H.machine.blank c)

theorem binaryNext_cons {m k : ℕ} (H : HaltingMachine m k)
    (s : Unified m (k + 2)) (b : Bool) (tail : List Bool) :
    binaryNext H (s, b :: tail) =
      (binaryTable H s b).map (fun p => (p.1, tail ++ p.2)) := by
  cases h : binaryTerminal H s <;> simp [binaryNext, binaryTable, unifiedStep, h]

theorem binaryNext_nonterminal {m k : ℕ} (H : HaltingMachine m k)
    (c : Unified m (k + 2) × List Bool) (h : binaryTerminal H c.1 = false) :
    binaryNext H c = some (unifiedStep (liftRule H.machine.rule) H.machine.blank c) := by
  simp [binaryNext, h]

theorem binaryNext_terminal {m k : ℕ} (H : HaltingMachine m k)
    (c : Unified m (k + 2) × List Bool) (h : binaryTerminal H c.1 = true) :
    binaryNext H c = none := by simp [binaryNext, h]

theorem binaryTable_lawful {m k : ℕ} (H : HaltingMachine m k)
    (s : Unified m (k + 2)) (b : Bool) (p : Unified m (k + 2) × List Bool)
    (h : binaryTable H s b = some p) : p.2.length = 1 ∨ p.2.length = 2 := by
  unfold binaryTable at h
  split at h
  · contradiction
  · cases h
    exact compiled_rows_lawful H.machine s b

theorem initial_terminal_iff {m k : ℕ} (H : HaltingMachine m k)
    (input : List (Fin (k + 1))) :
    binaryTerminal H (binaryStart H.machine input).1 = true ↔
      sourceTerminal H (ordinaryStart H.machine input) = true := by
  simp [binaryTerminal, binaryStart, sourceTerminal, ordinaryStart, Turing.TM0.init]

/-- Both actual machines stop immediately when the designated start state is
final; neither executes a write or move in this case. -/
theorem initial_halt {m k : ℕ} (H : HaltingMachine m k)
    (input : List (Fin (k + 1))) (h : H.final H.machine.start = true) :
    sourceNext H (ordinaryStart H.machine input) = none ∧
      binaryNext H (binaryStart H.machine input) = none := by
  constructor
  · simp [sourceNext, sourceTerminal, ordinaryStart, Turing.TM0.init, h]
  · simp [binaryNext, binaryTerminal, binaryStart, h]

/-- Finality is checked in the current state, not the destination of its
outgoing transition. -/
theorem sourceNext_nonterminal {m k : ℕ} (H : HaltingMachine m k)
    (c : @Turing.TM0.Cfg (Fin (k + 1)) (SourceState m) ⟨H.machine.blank⟩)
    (h : sourceTerminal H c = false) :
    sourceNext H c = some (ordinaryStep H.machine c) := by
  simp [sourceNext, h]

/-- Finite iteration of the partial executable controller. -/
def binaryRun {m k : ℕ} (H : HaltingMachine m k) : ℕ →
    (Unified m (k + 2) × List Bool) → Option (Unified m (k + 2) × List Bool)
  | 0, c => some c
  | t + 1, c => (binaryNext H c).bind (binaryRun H t)

/-- A controller segment is unchanged whenever none of its proper prefix
configurations is terminal. -/
theorem binaryRun_preserves {m k : ℕ} (H : HaltingMachine m k)
    (t : ℕ) (c : Unified m (k + 2) × List Bool)
    (h : ∀ j, j < t →
      binaryTerminal H (unifiedRun (liftRule H.machine.rule) H.machine.blank j c).1 = false) :
    binaryRun H t c = some (unifiedRun (liftRule H.machine.rule) H.machine.blank t c) := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih =>
    have h0 := h 0 (by omega)
    have ht : ∀ j, j < t → binaryTerminal H
        (unifiedRun (liftRule H.machine.rule) H.machine.blank j
          (unifiedStep (liftRule H.machine.rule) H.machine.blank c)).1 = false := by
      intro j hj
      exact h (j + 1) (by omega)
    simp only [binaryRun, binaryNext_nonterminal H c h0, Option.bind_some, unifiedRun]
    exact ih _ ht

/-- The total continuation is used only to describe a source trace. Under the
final-state convention the observable computation stops at the first final state. -/
def ordinaryIter {m k : ℕ} (M : Machine m k) : ℕ →
    @Turing.TM0.Cfg (Fin (k + 1)) (SourceState m) ⟨M.blank⟩ →
    @Turing.TM0.Cfg (Fin (k + 1)) (SourceState m) ⟨M.blank⟩
  | 0, c => c
  | n + 1, c => ordinaryIter M n (ordinaryStep M c)

def finiteStep {m k : ℕ} (M : Machine m k) (c : Config m k) : Config m k :=
  sourceStep (liftRule M.rule) M.blank c (M.rule c.state c.head).write

def finiteIter {m k : ℕ} (M : Machine m k) : ℕ → Config m k → Config m k
  | 0, c => c
  | n + 1, c => finiteIter M n (finiteStep M c)

theorem finiteIter_represents {m k : ℕ} (M : Machine m k) (n : ℕ)
    (c : Config m k)
    (actual : @Turing.TM0.Cfg (Fin (k + 1)) (SourceState m) ⟨M.blank⟩)
    (h : represents M c actual) :
    represents M (finiteIter M n c) (ordinaryIter M n actual) := by
  induction n generalizing c actual with
  | zero => exact h
  | succ n ih =>
    exact ih (finiteStep M c) (ordinaryStep M actual) (sourceStep_represents M c actual h)

theorem encoded_terminal_iff {m k : ℕ} (H : HaltingMachine m k)
    (c : Config m k)
    (actual : @Turing.TM0.Cfg (Fin (k + 1)) (SourceState m) ⟨H.machine.blank⟩)
    (h : represents H.machine c actual) :
    binaryTerminal H (encode c).1 = sourceTerminal H actual := by
  let : Inhabited (Fin (k + 1)) := ⟨H.machine.blank⟩
  simp only [binaryTerminal, encode, sourceTerminal]
  exact congrArg H.final h.1

/-- Every finite prefix of the ordinary execution has an exact, physically
aligned Ready endpoint, at a time at least as large as the source step count.
This uses the old total controller, not the partial terminal controller. -/
theorem finiteIter_binary_endpoint {m k : ℕ} (M : Machine m k) (n : ℕ)
    (c : Config m k) :
    ∃ t, n ≤ t ∧ unifiedRun (liftRule M.rule) M.blank t (encode c) =
      encode (finiteIter M n c) := by
  induction n generalizing c with
  | zero => exact ⟨0, by omega, rfl⟩
  | succ n ih =>
    obtain ⟨t, ht, he⟩ := ordinary_ready_to_ready M.rule M.blank c
    obtain ⟨u, hu, hf⟩ := ih (finiteStep M c)
    refine ⟨t + u, by omega, ?_⟩
    rw [unifiedRun_add, he]
    exact hf

/-- Initialization followed by any number of actual infinite-tape ordinary
steps is represented by the exact endpoint of a binary execution. -/
theorem initial_iter_endpoint {m k : ℕ} (M : Machine m k)
    (input : List (Fin (k + 1))) (n : ℕ) :
    ∃ t c, n ≤ t ∧
      unifiedRun (liftRule M.rule) M.blank t (binaryStart M input) = encode c ∧
      represents M c (ordinaryIter M n (ordinaryStart M input)) := by
  obtain ⟨t, ht, he⟩ := finiteIter_binary_endpoint M n (initialConfig M input)
  refine ⟨t, finiteIter M n (initialConfig M input), ht, ?_, ?_⟩
  · simpa only [seed_exact_ready] using he
  · exact finiteIter_represents M n _ _ (initial_represents_start M input)

end Section2Halting
