import Pcp5Lean.Section2RightHandoff

/-! Repeatable ordinary source steps of the finite binary FIFO controller. -/
namespace Section2Controller
open Section2BinaryDecoder Section2BinaryWrites Section2Boundary
open Section2StatefulWrites Section2OrdinaryLatch Section2LeftHandoff
open Section2RightHandoff Section2ReadyInterface

/-- A literal finite tape with a distinguished head; both lists are in tape order. -/
structure Config (m k : ℕ) where
  state : SourceState m
  before : List (Fin (k+1))
  head : Fin (k+1)
  after : List (Fin (k+1))
  deriving DecidableEq

def encode {m k : ℕ} (c : Config m k) : Unified m (k+2) × List Bool :=
  (.handoff (.ready c.state), readyQueue c.before c.head c.after)

/-- Ordinary deterministic transition, including the two blank-growing cases. -/
def sourceStep {m k : ℕ} (δ : Section2OrdinaryLatch.Rule m (k+2))
    (blank : Fin (k+1)) (c : Config m k) (written : Fin (k+1)) : Config m k :=
  let act := δ c.state (cell c.head)
  if act.dir then
    match c.after with
    | [] => ⟨act.next, c.before ++ [written], blank, []⟩
    | a::as => ⟨act.next, c.before ++ [written], a, as⟩
  else
    match c.before.reverse with
    | [] => ⟨act.next, [], blank, written::c.after⟩
    | a::as => ⟨act.next, as.reverse, a, written::c.after⟩

/-- The first physical bit of Ready is the first physical writer bit, not a reset. -/
theorem ready_writer_step {m k : ℕ} (δ : Section2OrdinaryLatch.Rule m (k+2))
    (blank : Fin (k+1)) (q : SourceState m) (b : Bool) (tail : List Bool) :
    unifiedStep δ blank (.handoff (.ready q), b::tail) =
      unifiedStep δ blank (.dispatch (.writing ⟨⟨q,q,false,.start⟩,initialAction q⟩), b::tail) := by
  rfl

theorem ready_writer_run {m k : ℕ} (δ : Section2OrdinaryLatch.Rule m (k+2))
    (blank : Fin (k+1)) (q : SourceState m) (w : List Bool) (hw : w ≠ []) (t : ℕ) :
    unifiedRun δ blank (t+1) (.handoff (.ready q), w) =
      unifiedRun δ blank (t+1) (.dispatch (.writing ⟨⟨q,q,false,.start⟩,initialAction q⟩), w) := by
  cases w with
  | nil => exact (hw rfl).elim
  | cons b tail => simp only [unifiedRun, ready_writer_step]

/-- Decoding and writing retain the complete selected source row until the
writer finishes. The initial placeholder cannot overwrite the latched rule. -/
theorem ready_writer_complete {m k : ℕ} (δ : Section2OrdinaryLatch.Rule m (k+2))
    (blank : Fin (k+1)) (q : SourceState m) (a : Symbol k) (xs : List (Symbol k)) :
    unifiedRun δ blank ((k+4)+xs.length*(k+4)+(k+4))
      (.handoff (.ready q), frames (a::xs)) =
      (.dispatch (.writing ⟨⟨q,(δ q a).next,true,.done⟩,δ q a⟩),
        frames (xs ++ [(δ q a).write])) := by
  let t := (k+4)+xs.length*(k+4)+(k+4)
  have ht : 0 < t := by dsimp [t]; omega
  have hn : frames (a::xs) ≠ [] := by simp [frames, frame]
  have hs := ready_writer_run δ blank q (frames (a::xs)) hn (t-1)
  rw [show t-1+1=t by omega] at hs
  change unifiedRun δ blank t _ = _
  rw [hs]
  exact unified_writer δ blank q q (initialAction q) a xs

/-- Exact finite Ready-to-Ready simulation of any ordinary cell-valued source
step. Direction and boundary are selected by the controller's decoded rows. -/
theorem ready_to_ready {m k : ℕ} (δ : Section2OrdinaryLatch.Rule m (k+2))
    (blank : Fin (k+1)) (c : Config m k) (written : Fin (k+1))
    (hw : (δ c.state (cell c.head)).write = cell written) :
    ∃ t, 0 < t ∧ unifiedRun δ blank t (encode c) = encode (sourceStep δ blank c written) := by
  rcases c with ⟨q, before, a, after⟩
  cases hd : (δ q (cell a)).dir with
  | false =>
    cases hb : before.reverse with
    | nil =>
      have he : before = [] := by
        have h := congrArg List.reverse hb
        simpa using h
      subst before
      obtain ⟨t, ht, hr⟩ := unified_left_boundary δ blank a written after q q (initialAction q) hd hw
      refine ⟨t, ht, ?_⟩
      have hs := ready_writer_run δ blank q (readyQueue [] a after) (readyQueue_nonempty [] a after) (t-1)
      rw [show t-1+1 = t by omega] at hs
      rw [encode, hs, hr]
      simp [encode, sourceStep, hd]
    | cons p xs =>
      have he : before = xs.reverse ++ [p] := by
        have h := congrArg List.reverse hb
        simpa using h
      subst before
      obtain ⟨t, ht, hr⟩ := unified_left_interior δ blank a written p xs.reverse after q q (initialAction q) hd hw
      refine ⟨t, ht, ?_⟩
      have hs := ready_writer_run δ blank q (readyQueue (xs.reverse ++ [p]) a after)
        (readyQueue_nonempty _ _ _) (t-1)
      rw [show t-1+1 = t by omega] at hs
      rw [encode, hs, hr]
      simp [encode, sourceStep, hd]
  | true =>
    cases after with
    | nil =>
      obtain ⟨t, ht, hr⟩ := unified_right_boundary δ blank a written before q q (initialAction q) hd hw
      refine ⟨t, ht, ?_⟩
      have hs := ready_writer_run δ blank q (readyQueue before a []) (readyQueue_nonempty _ _ _) (t-1)
      rw [show t-1+1 = t by omega] at hs
      rw [encode, hs, hr]
      simp [encode, sourceStep, hd]
    | cons b bs =>
      obtain ⟨t, ht, hr⟩ := unified_right_interior δ blank a written b before bs q q (initialAction q) hd hw
      refine ⟨t, ht, ?_⟩
      have hs := ready_writer_run δ blank q (readyQueue before a (b::bs)) (readyQueue_nonempty _ _ _) (t-1)
      rw [show t-1+1 = t by omega] at hs
      rw [encode, hs, hr]
      simp [encode, sourceStep, hd]

/-- The physical tape grows by one exactly when the move crosses a delimiter. -/
theorem sourceStep_length {m k : ℕ} (δ : Section2OrdinaryLatch.Rule m (k+2))
    (blank : Fin (k+1)) (c : Config m k) (written : Fin (k+1)) :
    (sourceStep δ blank c written).before.length + 1 +
      (sourceStep δ blank c written).after.length =
    c.before.length + 1 + c.after.length +
      (if (δ c.state (cell c.head)).dir then
        if c.after.isEmpty then 1 else 0
       else if c.before.isEmpty then 1 else 0) := by
  rcases c with ⟨q,b,a,after⟩
  cases hd : (δ q (cell a)).dir with
  | true => cases after <;> simp [sourceStep, hd] <;> omega
  | false =>
    cases hb : b.reverse with
    | nil =>
      have he : b = [] := by have h := congrArg List.reverse hb; simpa using h
      subst b; simp [sourceStep, hd] <;> omega
    | cons p xs =>
      have he : b = xs.reverse ++ [p] := by have h := congrArg List.reverse hb; simpa using h
      subst b; simp [sourceStep, hd]; omega

/-- A total cell-valued ordinary rule, without any marker-writing behavior. -/
def liftRule {m k : ℕ} (δ : SourceState m → Fin (k+1) → Action m k) :
    Section2OrdinaryLatch.Rule m (k+2) := fun q s =>
  let a := δ q ⟨s.val % (k+1), Nat.mod_lt _ (by omega)⟩
  ⟨a.next, cell a.write, a.dir⟩

theorem liftRule_cell {m k : ℕ} (δ : SourceState m → Fin (k+1) → Action m k)
    (q : SourceState m) (a : Fin (k+1)) :
    liftRule δ q (cell a) = ⟨(δ q a).next, cell (δ q a).write, (δ q a).dir⟩ := by
  simp [liftRule, cell, Nat.mod_eq_of_lt a.isLt]

/-- Every ordinary finite-alphabet action has a Ready-to-Ready realization. -/
theorem ordinary_ready_to_ready {m k : ℕ} (δ : SourceState m → Fin (k+1) → Action m k)
    (blank : Fin (k+1)) (c : Config m k) :
    ∃ t, 0 < t ∧ unifiedRun (liftRule δ) blank t (encode c) =
      encode (sourceStep (liftRule δ) blank c (δ c.state c.head).write) := by
  apply ready_to_ready
  rw [liftRule_cell]

/-- Arbitrary finite sequences of actual source steps compose with the exact
sum of finite controller times; there is no intermediate queue rotation. -/
inductive SourceRuns {m k : ℕ} (δ : Section2OrdinaryLatch.Rule m (k+2))
    (blank : Fin (k+1)) : Config m k → ℕ → Config m k → Prop where
  | zero (c) : SourceRuns δ blank c 0 c
  | succ {c d e n} (written : Fin (k+1))
      (hw : (δ c.state (cell c.head)).write = cell written)
      (hd : d = sourceStep δ blank c written)
      (rest : SourceRuns δ blank d n e) : SourceRuns δ blank c (n+1) e

theorem finite_runs {m k : ℕ} (δ : Section2OrdinaryLatch.Rule m (k+2))
    (blank : Fin (k+1)) {c d : Config m k} {n : ℕ} (h : SourceRuns δ blank c n d) :
    ∃ t, n ≤ t ∧ unifiedRun δ blank t (encode c) = encode d := by
  induction h with
  | zero => exact ⟨0, by omega, rfl⟩
  | @succ c d e n written hw hd rest ih =>
    obtain ⟨t, ht, hr⟩ := ready_to_ready δ blank c written hw
    obtain ⟨u, hu, hs⟩ := ih
    refine ⟨t+u, by omega, ?_⟩
    rw [unifiedRun_add, hr, ← hd, hs]

#print axioms ready_writer_complete
#print axioms ready_to_ready
#print axioms ordinary_ready_to_ready
#print axioms sourceStep_length
#print axioms finite_runs
end Section2Controller
