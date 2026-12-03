import Pcp5Lean.Section2LeftDispatch

/-! Bit-consuming continuation of the left classifier. -/
set_option maxRecDepth 2048

namespace Section2LeftHandoff
open Section2BinaryDecoder Section2BinaryWrites Section2Boundary
open Section2StatefulWrites Section2LeftShift Section2LeftComplete
open Section2OrdinaryLatch

inductive Control (m n : ℕ) where
  | classified (act : Action m n) (predecessor : Option (Fin (n+1))) (boundary : Bool)
  | position (remaining : Fin 3) (boundary : Bool) (s : Combined m n)
  | growing (q : SourceState m) (s : Section2BinaryWrites.State n)
  | landing (s : Combined m n)
  | ready (q : SourceState m)
  deriving DecidableEq, Fintype

def afterMove {m n : ℕ} (remaining : Fin 3) (boundary : Bool)
    (s : Combined m n) : Control m n :=
  match s with
  | .shifting q .done =>
    if remaining.val = 0 then
      if boundary then .growing q .start else .ready q
    else .position ⟨remaining.val-1, by have := remaining.isLt; omega⟩ boundary
      (.writing ⟨q,q,false,.start⟩)
  | _ => .position remaining boundary s

def table {m k : ℕ} (blank : Fin (k+1)) (s : Control m (k+2)) (b : Bool) :
    Control m (k+2) × List Bool :=
  match s with
  | .classified act _ boundary =>
    let p := combinedTable Section2LeftBoundary.copyRule
      (.writing ⟨act.next,act.next,false,.start⟩) b
    (afterMove 2 boundary p.1, p.2)
  | .position remaining boundary st =>
    let p := combinedTable Section2LeftBoundary.copyRule st b
    (afterMove remaining boundary p.1, p.2)
  | .growing q .done =>
    let p := combinedTable Section2LeftBoundary.copyRule (.writing ⟨q,q,false,.start⟩) b
    (.landing p.1, p.2)
  | .growing q st =>
    let p := Section2BinaryWrites.table (choose (rule .left blank) q) st b
    (.growing q p.1, p.2)
  | .landing st =>
    let p := combinedTable Section2LeftBoundary.copyRule st b
    (match p.1 with | .shifting q .done => .ready q | _ => .landing p.1, p.2)
  | .ready q => (.ready q, [b])

def step {m k : ℕ} (blank : Fin (k+1)) (c : Control m (k+2) × List Bool) :
    Control m (k+2) × List Bool :=
  match c.2 with
  | [] => c
  | b::tail => let p := table blank c.1 b; (p.1, tail ++ p.2)

def run {m k : ℕ} (blank : Fin (k+1)) : ℕ → Control m (k+2) × List Bool →
    Control m (k+2) × List Bool
  | 0, c => c
  | t+1, c => run blank t (step blank c)

theorem run_add {m k : ℕ} (blank : Fin (k+1)) (t u : ℕ) (c : Control m (k+2) × List Bool) :
    run blank (t+u) c = run blank u (run blank t c) := by
  induction t generalizing c with
  | zero => simp [run]
  | succ t ih => simp only [Nat.succ_add, run, ih]

/-- A position pass follows the checked predecessor controller, and switches
on the very bit that produces its done state. -/
theorem position_run {m k : ℕ} (blank : Fin (k+1)) (remaining : Fin 3) (boundary : Bool)
    (t : ℕ) (s : Combined m (k+2)) (w : List Bool)
    (hstart : ¬ Section2LeftBoundary.movingTerminal s)
    (h : ∀ j, j < t → ¬ Section2LeftBoundary.movingTerminal
      (combinedRun Section2LeftBoundary.copyRule j (s,w)).1) :
    run blank t (.position remaining boundary s,w) =
      (afterMove remaining boundary (combinedRun Section2LeftBoundary.copyRule t (s,w)).1,
       (combinedRun Section2LeftBoundary.copyRule t (s,w)).2) := by
  induction t generalizing s w with
  | zero =>
    have hs : ¬ Section2LeftBoundary.movingTerminal s := hstart
    cases s with
    | writing | finding => rfl
    | shifting q st => cases st <;> simp_all [Section2LeftBoundary.movingTerminal, afterMove, run, combinedRun]
  | succ t ih =>
    cases w with
    | nil =>
      simp only [run, step, combinedRun, combinedStep]
      apply ih s [] hstart
      intro j hj
      exact h j (by omega)
    | cons b tail =>
      have ht : ∀ j, j < t → ¬ Section2LeftBoundary.movingTerminal
          (combinedRun Section2LeftBoundary.copyRule j
            (combinedStep Section2LeftBoundary.copyRule (s,b::tail))).1 := by
        intro j hj; exact h (j+1) (by omega)
      cases t with
      | zero =>
        simp only [run, step, table, combinedRun, combinedStep]
      | succ t =>
        have hp : ¬ Section2LeftBoundary.movingTerminal
            (combinedStep Section2LeftBoundary.copyRule (s,b::tail)).1 := h 1 (by omega)
        simp only [run, step, table, combinedRun, combinedStep]
        cases hs : (combinedTable Section2LeftBoundary.copyRule s b).1 with
        | writing st => exact ih _ _ (by simp [Section2LeftBoundary.movingTerminal]) (by simpa [combinedStep, hs] using ht)
        | finding q op st => exact ih _ _ (by simp [Section2LeftBoundary.movingTerminal]) (by simpa [combinedStep, hs] using ht)
        | shifting q st =>
          cases st with
          | done => simp [combinedStep, hs, Section2LeftBoundary.movingTerminal] at hp
          | boundary out carry => exact ih _ _ (by simp [Section2LeftBoundary.movingTerminal]) (by simpa [combinedStep, hs] using ht)
          | data marked out carry i d => exact ih _ _ (by simp [Section2LeftBoundary.movingTerminal]) (by simpa [combinedStep, hs] using ht)

def isReady {m n : ℕ} : Control m n → Prop
  | .ready _ => True
  | _ => False

theorem ready_stable {m k : ℕ} (blank : Fin (k+1)) (q : SourceState m) (t : ℕ) (w : List Bool) :
    (run blank t (.ready q,w)).1 = .ready q := by
  induction t generalizing w with
  | zero => rfl
  | succ t ih => cases w <;> simp [run, step, table, ih]

theorem no_ready_before {m k : ℕ} (blank : Fin (k+1)) (c : Control m (k+2) × List Bool)
    (t j : ℕ) (hjt : j ≤ t) (h : ¬ isReady (run blank t c).1) :
    ¬ isReady (run blank j c).1 := by
  intro hj
  cases hs : (run blank j c).1 with
  | ready q =>
    have he := run_add blank j (t-j) c
    rw [show j+(t-j)=t by omega] at he
    have hc : run blank j c = (.ready q,(run blank j c).2) := Prod.ext hs rfl
    rw [hc] at he
    have hh := congrArg Prod.fst he
    rw [ready_stable] at hh
    exact h (by rw [hh]; trivial)
  | classified | position | growing | landing => simp [hs, isReady] at hj

def passTime {n : ℕ} (xs : List (Fin (n+1))) : ℕ :=
  (n+2) + (xs.length+1)*(n+2) + (xs.length+1)*(n+2)

theorem passTime_pos {n : ℕ} (xs : List (Fin (n+1))) : 0 < passTime xs := by
  simp only [passTime]; omega

theorem copy_no_early {m n : ℕ} (q : SourceState m) (a : Fin (n+1))
    (xs : List (Fin (n+1))) (j : ℕ) (hj : j < passTime xs) :
    ¬ Section2LeftBoundary.movingTerminal
      (combinedRun (Section2LeftBoundary.copyRule (m := m) (n := n)) j
        (.writing ⟨q,q,false,.start⟩, frames (a::xs))).1 := by
  let c : Combined m n × List Bool := (.writing ⟨q,q,false,.start⟩, frames (a::xs))
  let pre := (n+2) + (xs.length+1)*(n+2)
  have hw := writer_handoff (Section2LeftBoundary.copyRule (m := m) (n := n)) q q a (frames xs)
  simp only [Section2LeftBoundary.copyRule, choose] at hw
  have hs := scan_handoff (Section2LeftBoundary.copyRule (m := m) (n := n)) q a a xs
  have ht : xs.length*(n+2)+(n+2) = (xs.length+1)*(n+2) := by simp [Nat.add_mul]
  rw [ht] at hs
  have hpre : combinedRun Section2LeftBoundary.copyRule pre c =
      (.shifting q (.boundary ((Section2LeftScan.lastAfter none xs).getD a) a),
        frames xs ++ (true :: code a)) := by
    dsimp [pre, c]
    rw [combinedRun_add]
    change combinedRun Section2LeftBoundary.copyRule _ (combinedRun Section2LeftBoundary.copyRule _
      (.writing ⟨q,q,false,.start⟩, frame a ++ frames xs)) = _
    rw [hw, hs]
  have hn : ¬ Section2LeftBoundary.movingTerminal (combinedRun Section2LeftBoundary.copyRule pre c).1 := by
    rw [hpre]; simp [Section2LeftBoundary.movingTerminal]
  by_cases hsmall : j ≤ pre
  · exact Section2LeftBoundary.moving_no_earlier Section2LeftBoundary.copyRule c pre j hsmall hn
  · have he : j = pre+(j-pre) := by omega
    rw [show (.writing ⟨q,q,false,.start⟩, frames (a::xs)) = c by rfl, he,
      combinedRun_add, hpre, shifting_run]
    have hp := Section2LeftBoundary.shift_frames_prefix xs a
      ((Section2LeftScan.lastAfter none xs).getD a) a [] (j-pre) (by dsimp [passTime, pre] at *; omega)
    simp only [List.append_nil] at hp
    cases hh : (Section2LeftShift.run (j-pre) (.boundary ((Section2LeftScan.lastAfter none xs).getD a) a,
      frames xs ++ (true :: code a))).1 <;> simp only [hh, Section2LeftBoundary.movingTerminal] at * <;> (first | contradiction | trivial)

theorem position_pass {m k : ℕ} (blank : Fin (k+1)) (remaining : Fin 3) (boundary : Bool)
    (q : SourceState m) (a : Symbol k) (xs : List (Symbol k)) :
    run blank (passTime xs) (.position remaining boundary (.writing ⟨q,q,false,.start⟩), frames (a::xs)) =
      (afterMove remaining boundary (.shifting q .done), frames (leftResult a xs)) := by
  rw [position_run blank remaining boundary _ _ _ (by simp [Section2LeftBoundary.movingTerminal])]
  · simpa [passTime, Nat.add_assoc] using congrArg (fun c =>
        (afterMove remaining boundary c.1, c.2))
        (left_move (Section2LeftBoundary.copyRule (m := m)) q q q a a xs rfl)
  · intro j hj; exact copy_no_early q a xs j hj

/-- Entry from the actual classifier consumes the first bit of a copy pass. -/
theorem classified_pass {m k : ℕ} (blank : Fin (k+1)) (act : Action m (k+2))
    (p : Option (Symbol k)) (boundary : Bool) (a : Symbol k) (xs : List (Symbol k)) :
    run blank (passTime xs) (.classified act p boundary, frames (a::xs)) =
      (afterMove 2 boundary (.shifting act.next .done), frames (leftResult a xs)) := by
  have hp := position_pass blank 2 boundary act.next a xs
  have ht : passTime xs = (passTime xs-1)+1 := by have := passTime_pos xs; omega
  rw [ht] at hp ⊢
  simpa [run, step, table, frames, frame, combinedTable, Section2StatefulWrites.step,
    Section2BinaryWrites.table, afterMove] using hp

/-- Three checked predecessor passes move from just after the anchor back to
    the predecessor. Each phase transition occurs on the final consumed bit. -/
theorem classified_position {m k : ℕ} (blank : Fin (k+1)) (act : Action m (k+2))
    (p written anchor : Symbol k) (xs : List (Symbol k)) (boundary : Bool) :
    ∃ t, 0 < t ∧
    run blank t (.classified act (some p) boundary, frames (xs ++ [p,written,anchor])) =
      (if boundary then .growing act.next .start else .ready act.next,
       frames (p::written::anchor::xs)) ∧
    ∀ j, j < t → ¬ isReady (run blank j
      (.classified act (some p) boundary, frames (xs ++ [p,written,anchor]))).1 := by
  let ys := xs ++ [p,written,anchor]
  let t := passTime ys.tail + passTime (xs ++ [p,written]) + passTime (anchor::xs ++ [p])
  refine ⟨t, by dsimp [t]; have := passTime_pos ys.tail; omega, ?_⟩
  constructor
  · dsimp [t]
    rw [run_add, run_add]
    have h1 : run blank (passTime ys.tail) (.classified act (some p) boundary, frames ys) =
        (.position 1 boundary (.writing ⟨act.next,act.next,false,.start⟩),
         frames (anchor::xs ++ [p,written])) := by
      cases xs with
      | nil =>
        simpa [ys, leftResult, afterMove] using
          classified_pass blank act (some p) boundary p [written,anchor]
      | cons x xs =>
        simpa [ys, leftResult, afterMove, List.append_assoc] using
          classified_pass blank act (some p) boundary x (xs ++ [p,written,anchor])
    rw [h1]
    have h2 := position_pass blank 1 boundary act.next anchor (xs ++ [p,written])
    simp [leftResult, afterMove, List.getLast?_append] at h2
    simp only [List.cons_append] at ⊢
    rw [h2]
    have h3 := position_pass blank 0 boundary act.next written (anchor::xs ++ [p])
    have he : anchor::xs ++ [p] = (anchor::xs) ++ [p] := rfl
    rw [he] at h3
    have hr : leftResult written ((anchor::xs) ++ [p]) = p::written::anchor::xs := by
      simp only [leftResult, List.getLast?_append, List.getLast?_singleton, Option.some_or, List.dropLast_append_cons, List.dropLast_singleton, List.append_nil]
    rw [hr] at h3
    simpa [afterMove, List.append_assoc] using h3
  · intro j hj
    let t1 := passTime ys.tail
    let t2 := passTime (xs ++ [p,written])
    have h1 : run blank t1 (.classified act (some p) boundary, frames ys) =
        (.position 1 boundary (.writing ⟨act.next,act.next,false,.start⟩),
         frames (anchor::xs ++ [p,written])) := by
      cases xs with
      | nil => simpa [ys, t1, leftResult, afterMove] using
          classified_pass blank act (some p) boundary p [written,anchor]
      | cons x xs => simpa [ys, t1, leftResult, afterMove, List.append_assoc] using
          classified_pass blank act (some p) boundary x (xs ++ [p,written,anchor])
    have h2 : run blank (t1+t2) (.classified act (some p) boundary, frames ys) =
        (.position 0 boundary (.writing ⟨act.next,act.next,false,.start⟩),
         frames (written::anchor::xs ++ [p])) := by
      rw [run_add, h1]
      have hh := position_pass blank 1 boundary act.next anchor (xs ++ [p,written])
      simpa [t2, leftResult, afterMove, List.getLast?_append, List.append_assoc] using hh
    change ¬ isReady (run blank j (.classified act (some p) boundary, frames ys)).1
    by_cases small : j ≤ t1+t2
    · apply no_ready_before blank _ (t1+t2) j small
      rw [h2]; simp [isReady]
    · have hj3 : j-(t1+t2) < passTime (anchor::xs ++ [p]) := by dsimp [t,t1,t2] at *; omega
      rw [show j = (t1+t2)+(j-(t1+t2)) by omega, run_add, h2]
      rw [position_run blank 0 boundary _ _ _ (by simp [Section2LeftBoundary.movingTerminal])]
      · have hn := copy_no_early act.next written (anchor::xs ++ [p]) _ hj3
        cases hs : (combinedRun Section2LeftBoundary.copyRule (j-(t1+t2))
          (.writing ⟨act.next,act.next,false,.start⟩, frames (written::anchor::xs ++ [p]))).1 with
        | writing | finding => simp [afterMove, isReady]
        | shifting q st => cases st <;> simp_all [afterMove, isReady, Section2LeftBoundary.movingTerminal]
      · intro l hl
        exact copy_no_early act.next written (anchor::xs ++ [p]) l (by omega)

/-- On the terminal consumed bit, landing enters ready without a reset. -/
theorem landing_run {m k : ℕ} (blank : Fin (k+1)) (t : ℕ)
    (s : Combined m (k+2)) (w : List Bool)
    (hstart : ¬ Section2LeftBoundary.movingTerminal s)
    (h : ∀ j, j < t → ¬ Section2LeftBoundary.movingTerminal
      (combinedRun Section2LeftBoundary.copyRule j (s,w)).1) :
    run blank t (.landing s,w) =
      (match (combinedRun Section2LeftBoundary.copyRule t (s,w)).1 with
       | .shifting q .done => .ready q
       | st => .landing st,
       (combinedRun Section2LeftBoundary.copyRule t (s,w)).2) := by
  induction t generalizing s w with
  | zero =>
    cases s with
    | writing | finding => rfl
    | shifting q st => cases st <;> simp_all [Section2LeftBoundary.movingTerminal, run, combinedRun]
  | succ t ih =>
    cases w with
    | nil =>
      simp only [run, step, combinedRun, combinedStep]
      apply ih s [] hstart
      intro j hj; exact h j (by omega)
    | cons b tail =>
      have ht : ∀ j, j < t → ¬ Section2LeftBoundary.movingTerminal
          (combinedRun Section2LeftBoundary.copyRule j
            (combinedStep Section2LeftBoundary.copyRule (s,b::tail))).1 := by
        intro j hj; exact h (j+1) (by omega)
      cases t with
      | zero =>
        simp only [run, step, table, combinedRun, combinedStep]
        cases (combinedTable Section2LeftBoundary.copyRule s b).1 with
        | writing | finding => rfl
        | shifting q st => cases st <;> rfl
      | succ t =>
        have hp : ¬ Section2LeftBoundary.movingTerminal
            (combinedStep Section2LeftBoundary.copyRule (s,b::tail)).1 := h 1 (by omega)
        simp only [run, step, table, combinedRun, combinedStep]
        cases hs : (combinedTable Section2LeftBoundary.copyRule s b).1 with
        | writing st => exact ih _ _ (by simp [Section2LeftBoundary.movingTerminal]) (by simpa [combinedStep, hs] using ht)
        | finding q op st => exact ih _ _ (by simp [Section2LeftBoundary.movingTerminal]) (by simpa [combinedStep, hs] using ht)
        | shifting q st =>
          cases st with
          | done => simp [combinedStep, hs, Section2LeftBoundary.movingTerminal] at hp
          | boundary out carry => exact ih _ _ (by simp [Section2LeftBoundary.movingTerminal]) (by simpa [combinedStep, hs] using ht)
          | data marked out carry i d => exact ih _ _ (by simp [Section2LeftBoundary.movingTerminal]) (by simpa [combinedStep, hs] using ht)

theorem landing_pass {m k : ℕ} (blank : Fin (k+1)) (q : SourceState m)
    (a : Symbol k) (xs : List (Symbol k)) :
    run blank (passTime xs) (.landing (.writing ⟨q,q,false,.start⟩), frames (a::xs)) =
      (.ready q, frames (leftResult a xs)) := by
  have hn : ∀ j, j < passTime xs → ¬ Section2LeftBoundary.movingTerminal
      (combinedRun (Section2LeftBoundary.copyRule (m := m) (n := k+2)) j
        (.writing ⟨q,q,false,.start⟩, frames (a::xs))).1 := by
    intro j hj; exact copy_no_early q a xs j hj
  have hp := landing_run blank (passTime xs) (.writing ⟨q,q,false,.start⟩)
    (frames (a::xs)) (by simp [Section2LeftBoundary.movingTerminal]) hn
  have hm : combinedRun (Section2LeftBoundary.copyRule (m := m) (n := k+2))
      (passTime xs) (.writing ⟨q,q,false,.start⟩, frames (a::xs)) =
      (.shifting q .done, frames (leftResult a xs)) := by
    simpa [passTime, Nat.add_assoc] using
      left_move (Section2LeftBoundary.copyRule (m := m)) q q q a a xs rfl
  rw [hm] at hp
  exact hp

theorem growing_run_before {m k : ℕ} (blank : Fin (k+1)) (q : SourceState m)
    (t : ℕ) (s : Section2BinaryWrites.State (k+2)) (w : List Bool)
    (h : ∀ j, j < t → (Section2BinaryWrites.run (choose (rule .left blank) q) j (s,w)).1 ≠ .done) :
    run blank t (.growing q s,w) =
      (.growing q (Section2BinaryWrites.run (choose (rule .left blank) q) t (s,w)).1,
       (Section2BinaryWrites.run (choose (rule .left blank) q) t (s,w)).2) := by
  induction t generalizing s w with
  | zero => rfl
  | succ t ih =>
    have h0 := h 0 (by omega)
    have ht : ∀ j, j < t → (Section2BinaryWrites.run (choose (rule .left blank) q) j
        (Section2BinaryWrites.step (choose (rule .left blank) q) (s,w))).1 ≠ .done := by
      intro j hj; exact h (j+1) (by omega)
    cases w with
    | nil => simp only [run, step, Section2BinaryWrites.run, Section2BinaryWrites.step]; exact ih s [] ht
    | cons b tail =>
      cases s with
      | done => simp [Section2BinaryWrites.run] at h0
      | start | scan | seek | skip | write =>
        simp only [run, step, table, Section2BinaryWrites.run, Section2BinaryWrites.step]
        exact ih _ _ ht

theorem grow {m k : ℕ} (blank : Fin (k+1)) (q : SourceState m)
    (xs : List (Symbol k)) :
    run blank ((k+4)+xs.length*(k+4)+(k+4))
      (.growing q .start, frames (leftEnd k::xs)) =
      (.growing q .done, frames (xs ++ [leftEnd k,cell blank])) := by
  rw [growing_run_before]
  · have hp := Section2BinaryWrites.transition_framed (choose (rule (m := m) .left blank) q) (leftEnd k) xs
    simpa [choose, rule, written, Nat.add_assoc] using congrArg (fun c => (Control.growing q c.1,c.2)) hp
  · intro j hj
    apply Section2LeftBoundary.writer_transition_no_early_done
    simpa [Nat.add_assoc] using hj

theorem grow_to_landing {m k : ℕ} (blank : Fin (k+1)) (q : SourceState m)
    (b : Bool) (tail : List Bool) (t : ℕ) :
    run blank (t+1) (.growing q .done,b::tail) =
      run blank (t+1) (.landing (.writing ⟨q,q,false,.start⟩),b::tail) := by
  simp [run, step, table, combinedTable, Section2StatefulWrites.step, Section2BinaryWrites.table]

theorem landing_no_early {m k : ℕ} (blank : Fin (k+1)) (q : SourceState m)
    (a : Symbol k) (xs : List (Symbol k)) (j : ℕ) (hj : j < passTime xs) :
    ¬ isReady (run blank j (.landing (.writing ⟨q,q,false,.start⟩), frames (a::xs))).1 := by
  rw [landing_run blank j _ _ (by simp [Section2LeftBoundary.movingTerminal])]
  · have hn := copy_no_early q a xs j hj
    cases hs : (combinedRun Section2LeftBoundary.copyRule j
      (.writing ⟨q,q,false,.start⟩,frames (a::xs))).1 with
    | writing | finding => simp [isReady]
    | shifting q st => cases st <;> simp_all [isReady, Section2LeftBoundary.movingTerminal]
  · intro i hi; exact copy_no_early q a xs i (by omega)

theorem boundary_finish {m k : ℕ} (blank written : Fin (k+1))
    (after : List (Fin (k+1))) (q : SourceState m) :
    ∃ t, 0 < t ∧ run blank t
      (.growing q .start, frames (leftEnd k::cell written::after.map cell ++ [rightEnd k])) =
      (.ready q, Section2ReadyInterface.readyQueue [] blank (written::after)) ∧
      ∀ j, j < t → ¬ isReady (run blank j
        (.growing q .start, frames (leftEnd k::cell written::after.map cell ++ [rightEnd k]))).1 := by
  let xs := cell written::after.map cell ++ [rightEnd k]
  let lt := after.map cell ++ [rightEnd k,leftEnd k,cell blank]
  let gt := (k+4)+xs.length*(k+4)+(k+4)
  refine ⟨gt + passTime lt, by dsimp [gt]; omega, ?_⟩
  constructor
  · dsimp [gt]
    rw [run_add]
    change run blank _ (run blank _ (.growing q .start, frames (leftEnd k::xs))) = _
    rw [grow]
    have hp := landing_pass blank q (cell written) lt
    have ht : passTime lt = (passTime lt-1)+1 := by have := passTime_pos lt; omega
    rw [ht] at hp ⊢
    have he : frames (xs ++ [leftEnd k,cell blank]) =
        false :: (code (cell written) ++ frames lt) := by
      simp [xs, lt, frames, frame, List.flatMap_append, List.append_assoc]
    rw [he, grow_to_landing]
    have hin : frames (cell written::lt) = false :: (code (cell written) ++ frames lt) := by
      simp [frames, frame]
    rw [← hin]
    rw [hp]
    have hr : leftResult (cell written) lt = cell blank::cell written::after.map cell ++ [rightEnd k,leftEnd k] := by
      dsimp [lt]
      simp [leftResult, List.getLast?_append]
    rw [hr, Section2ReadyInterface.left_endpoint]

  · intro j hj
    change ¬ isReady (run blank j (.growing q .start, frames (leftEnd k::xs))).1
    by_cases hs : j ≤ gt
    · apply no_ready_before blank _ gt j hs
      have hh := grow blank q xs
      change ¬ isReady (run blank gt (.growing q .start, frames (leftEnd k::xs))).1
      rw [hh]; simp [isReady]
    · have hj' : j-gt < passTime lt := by omega
      rw [show j = gt+(j-gt) by omega, run_add]
      have hh := grow blank q xs
      change ¬ isReady (run blank (j-gt) (run blank gt (.growing q .start, frames (leftEnd k::xs)))).1
      rw [hh]
      have he : frames (xs ++ [leftEnd k,cell blank]) =
          frames (cell written::lt) := by
        simp [xs, lt, frames, frame, List.flatMap_append, List.append_assoc]
      rw [he]
      cases hj0 : j-gt with
      | zero => simp [run, isReady]
      | succ v =>
        have heq : frames (cell written::lt) = false :: (code (cell written) ++ frames lt) := by simp [frames,frame]
        rw [heq, show v+1 = Nat.succ v by omega, grow_to_landing, ← heq]
        exact landing_no_early blank q (cell written) lt (v+1) (by omega)

/-- Continuation from the literal classified queue for an interior predecessor. -/
theorem interior_return {m k : ℕ} (blank written p : Fin (k+1))
    (before after : List (Fin (k+1))) (act : Action m (k+2)) :
    let anchor := match after with | [] => rightEnd k | b::_ => cell b
    let rest := match after with
      | [] => [leftEnd k] ++ before.map cell
      | _::bs => bs.map cell ++ [rightEnd k,leftEnd k] ++ before.map cell
    ∃ t, 0 < t ∧ run blank t
      (.classified act (some (cell p)) false, frames (rest ++ [cell p,cell written,anchor])) =
      (.ready act.next, Section2ReadyInterface.readyQueue before p (written::after)) ∧
      ∀ j, j < t → ¬ isReady (run blank j
        (.classified act (some (cell p)) false, frames (rest ++ [cell p,cell written,anchor]))).1 := by
  cases after with
  | nil =>
    obtain ⟨t, ht, h⟩ := classified_position blank act (cell p) (cell written) (rightEnd k)
      ([leftEnd k] ++ before.map cell) false
    refine ⟨t,ht,?_⟩
    simpa [Section2ReadyInterface.readyQueue, Section2ReadyInterface.readyFrames, List.append_assoc] using h
  | cons b bs =>
    obtain ⟨t, ht, h⟩ := classified_position blank act (cell p) (cell written) (cell b)
      (bs.map cell ++ [rightEnd k,leftEnd k] ++ before.map cell) false
    refine ⟨t,ht,?_⟩
    simpa [Section2ReadyInterface.readyQueue, Section2ReadyInterface.readyFrames, List.append_assoc] using h

/-- At L, the same positioning pass routes to real growth and landing. -/
theorem boundary_return {m k : ℕ} (blank written : Fin (k+1))
    (after : List (Fin (k+1))) (act : Action m (k+2)) :
    let anchor := match after with | [] => rightEnd k | b::_ => cell b
    let rest := match after with | [] => [] | _::bs => bs.map cell ++ [rightEnd k]
    ∃ t, 0 < t ∧ run blank t
      (.classified act (some (leftEnd k)) true, frames (rest ++ [leftEnd k,cell written,anchor])) =
      (.ready act.next, Section2ReadyInterface.readyQueue [] blank (written::after)) ∧
      ∀ j, j < t → ¬ isReady (run blank j
        (.classified act (some (leftEnd k)) true, frames (rest ++ [leftEnd k,cell written,anchor]))).1 := by
  cases after with
  | nil =>
    obtain ⟨t, ht, hp, hn⟩ := classified_position blank act (leftEnd k) (cell written) (rightEnd k) [] true
    obtain ⟨u, hu, hg, hm⟩ := boundary_finish blank written [] act.next
    refine ⟨t+u, by omega, ?_⟩
    constructor
    · rw [run_add]; simpa using hp ▸ hg
    · intro j hj
      by_cases hs : j < t
      · exact hn j hs
      · rw [show j = t+(j-t) by omega, run_add, hp]
        exact hm (j-t) (by omega)
  | cons b bs =>
    obtain ⟨t, ht, hp, hn⟩ := classified_position blank act (leftEnd k) (cell written) (cell b)
      (bs.map cell ++ [rightEnd k]) true
    obtain ⟨u, hu, hg, hm⟩ := boundary_finish blank written (b::bs) act.next
    refine ⟨t+u, by omega, ?_⟩
    constructor
    · rw [run_add, hp]; simpa [List.append_assoc] using hg
    · intro j hj
      by_cases hs : j < t
      · exact hn j hs
      · rw [show j = t+(j-t) by omega, run_add, hp]
        simpa [List.append_assoc] using hm (j-t) (by omega)

/-- Both branches of the checked classifier have an exact ready return. -/
theorem exact_left_return {m k : ℕ} (blank written : Fin (k+1))
    (before after : List (Fin (k+1))) (act : Action m (k+2)) :
    (∃ t, 0 < t ∧ run blank t
      (.classified act (some (leftEnd k)) true,
       frames ((match after with | [] => [] | _::bs => bs.map cell ++ [rightEnd k]) ++
        [leftEnd k,cell written,(match after with | [] => rightEnd k | b::_ => cell b)])) =
      (.ready act.next, Section2ReadyInterface.readyQueue [] blank (written::after))) ∧
    (∀ p, ∃ t, 0 < t ∧ run blank t
      (.classified act (some (cell p)) false,
       frames ((match after with | [] => [leftEnd k] ++ before.map cell | _::bs => bs.map cell ++ [rightEnd k,leftEnd k] ++ before.map cell) ++
        [cell p,cell written,(match after with | [] => rightEnd k | b::_ => cell b)])) =
      (.ready act.next, Section2ReadyInterface.readyQueue before p (written::after))) := by
  constructor
  · obtain ⟨t,ht,h,_⟩ := boundary_return blank written after act
    exact ⟨t,ht,h⟩
  · intro p
    obtain ⟨t,ht,h,_⟩ := interior_return blank written p before after act
    exact ⟨t,ht,h⟩

/-- A single finite machine containing the checked dispatch and continuation.
The switch from a classified state executes the first continuation row on the
current input bit; there is no empty transition. -/
inductive Unified (m n : ℕ) where
  | dispatch (s : Section2LeftDispatch.Control m n)
  | handoff (s : Control m n)
  | rightMove (boundary : Bool) (s : Combined m n)
  | restart (s : Section2RightRestart.Control m n)
  deriving DecidableEq, Fintype

def rightExit {m n : ℕ} (boundary : Bool) (s : Combined m n) : Unified m n :=
  match s with
  | .shifting q .done =>
    if boundary then .restart (.growing q .start) else .handoff (.ready q)
  | _ => .rightMove boundary s

def restartExit {m n : ℕ} (s : Section2RightRestart.Control m n) : Unified m n :=
  match s with
  | .ready q => .handoff (.ready q)
  | _ => .restart s

/-- Placeholder latch before the head has been decoded; the real rule replaces it. -/
def initialAction {m n : ℕ} (q : SourceState m) : Action m n := ⟨q, 0, false⟩

def unifiedTable {m k : ℕ} (δ : Section2OrdinaryLatch.Rule m (k+2)) (blank : Fin (k+1))
    (s : Unified m (k+2)) (b : Bool) : Unified m (k+2) × List Bool :=
  match s with
  | .dispatch (.right (.classified act boundary)) =>
    let r := combinedTable Section2LeftBoundary.copyRule
      (.writing ⟨act.next,act.next,false,.start⟩) b
    (rightExit boundary r.1, r.2)
  | .dispatch (.classified act p boundary) =>
    let r := table blank (.classified act p boundary) b
    (.handoff r.1, r.2)
  | .dispatch st =>
    let r := Section2LeftDispatch.table δ st b
    (.dispatch r.1, r.2)
  | .handoff (.ready q) =>
    let r := Section2LeftDispatch.table δ (.writing ⟨⟨q,q,false,.start⟩,initialAction q⟩) b
    (.dispatch r.1,r.2)
  | .handoff st =>
    let r := table blank st b
    (.handoff r.1,r.2)
  | .rightMove boundary st =>
    let r := combinedTable Section2LeftBoundary.copyRule st b
    (rightExit boundary r.1,r.2)
  | .restart st =>
    let r := Section2RightRestart.table (writerRule δ) blank st b
    (restartExit r.1,r.2)

def unifiedStep {m k : ℕ} (δ : Section2OrdinaryLatch.Rule m (k+2)) (blank : Fin (k+1))
    (c : Unified m (k+2) × List Bool) : Unified m (k+2) × List Bool :=
  match c.2 with
  | [] => c
  | b::tail => let r := unifiedTable δ blank c.1 b; (r.1,tail ++ r.2)

def unifiedRun {m k : ℕ} (δ : Section2OrdinaryLatch.Rule m (k+2)) (blank : Fin (k+1)) :
    ℕ → Unified m (k+2) × List Bool → Unified m (k+2) × List Bool
  | 0, c => c
  | t+1, c => unifiedRun δ blank t (unifiedStep δ blank c)

theorem unifiedRun_add {m k : ℕ} (δ : Section2OrdinaryLatch.Rule m (k+2)) (blank : Fin (k+1))
    (t u : ℕ) (c : Unified m (k+2) × List Bool) :
    unifiedRun δ blank (t+u) c = unifiedRun δ blank u (unifiedRun δ blank t c) := by
  induction t generalizing c with
  | zero => simp [unifiedRun]
  | succ t ih => simp only [Nat.succ_add, unifiedRun, ih]

theorem handoff_run {m k : ℕ} (δ : Section2OrdinaryLatch.Rule m (k+2)) (blank : Fin (k+1))
    (t : ℕ) (s : Control m (k+2)) (w : List Bool)
    (h : ∀ j, j < t → ¬ isReady (run blank j (s,w)).1) :
    unifiedRun δ blank t (.handoff s,w) =
      (.handoff (run blank t (s,w)).1, (run blank t (s,w)).2) := by
  induction t generalizing s w with
  | zero => rfl
  | succ t ih =>
    have h0 := h 0 (by omega)
    have ht : ∀ j, j < t → ¬ isReady (run blank j (step blank (s,w))).1 := by
      intro j hj; exact h (j+1) (by omega)
    cases w with
    | nil => simp only [unifiedRun, unifiedStep, run, step]; exact ih s [] ht
    | cons b tail =>
      cases s with
      | ready q => simp [run, isReady] at h0
      | classified | position | growing | landing =>
        simp only [unifiedRun, unifiedStep, unifiedTable, run, step]
        exact ih _ _ ht

theorem classified_handoff {m k : ℕ} (δ : Section2OrdinaryLatch.Rule m (k+2))
    (blank : Fin (k+1)) (t : ℕ) (act : Action m (k+2)) (p : Option (Symbol k))
    (boundary : Bool) (w : List Bool) (ht : 0 < t) (hw : w ≠ [])
    (h : ∀ j, j < t → ¬ isReady (run blank j (.classified act p boundary,w)).1) :
    unifiedRun δ blank t (.dispatch (.classified act p boundary), w) =
      (.handoff (run blank t (.classified act p boundary,w)).1,
       (run blank t (.classified act p boundary,w)).2) := by
  cases t with
  | zero => omega
  | succ t =>
    cases w with
    | nil => exact (hw rfl).elim
    | cons b tail =>
      simp only [unifiedRun, unifiedStep, unifiedTable, run, step]
      apply handoff_run δ blank t
      intro j hj
      exact h (j+1) (by omega)

theorem unified_exact_left_return {m k : ℕ} (δ : Section2OrdinaryLatch.Rule m (k+2))
    (blank written : Fin (k+1)) (before after : List (Fin (k+1))) (act : Action m (k+2)) :
    (∃ t, 0 < t ∧ unifiedRun δ blank t
      (.dispatch (.classified act (some (leftEnd k)) true),
       frames ((match after with | [] => [] | _::bs => bs.map cell ++ [rightEnd k]) ++
        [leftEnd k,cell written,(match after with | [] => rightEnd k | b::_ => cell b)])) =
      (.handoff (.ready act.next), Section2ReadyInterface.readyQueue [] blank (written::after))) ∧
    (∀ p, ∃ t, 0 < t ∧ unifiedRun δ blank t
      (.dispatch (.classified act (some (cell p)) false),
       frames ((match after with | [] => [leftEnd k] ++ before.map cell | _::bs => bs.map cell ++ [rightEnd k,leftEnd k] ++ before.map cell) ++
        [cell p,cell written,(match after with | [] => rightEnd k | b::_ => cell b)])) =
      (.handoff (.ready act.next), Section2ReadyInterface.readyQueue before p (written::after))) := by
  constructor
  · obtain ⟨t, ht, hr, hn⟩ := boundary_return blank written after act
    refine ⟨t, ht, ?_⟩
    rw [classified_handoff δ blank t act _ true _ ht]
    · rw [hr]
    · cases after <;> simp [frames, frame, List.flatMap_append]
    · exact hn
  · intro p
    obtain ⟨t, ht, hr, hn⟩ := interior_return blank written p before after act
    refine ⟨t, ht, ?_⟩
    rw [classified_handoff δ blank t act _ false _ ht]
    · rw [hr]
    · cases after <;> simp [frames, frame, List.flatMap_append]
    · exact hn

def isClassified {m n : ℕ} : Section2LeftDispatch.Control m n → Prop
  | .classified _ _ _ => True
  | .right (.classified _ _) => True
  | _ => False

theorem classified_stable {m k : ℕ} (δ : Section2OrdinaryLatch.Rule m (k+2))
    (t : ℕ) (act : Action m (k+2)) (p : Option (Symbol k)) (b : Bool) (w : List Bool) :
    (Section2LeftDispatch.run δ t (.classified act p b,w)).1 = .classified act p b := by
  induction t generalizing w with
  | zero => rfl
  | succ t ih => cases w <;> simp [Section2LeftDispatch.run, Section2LeftDispatch.step,
      Section2LeftDispatch.table, ih]

theorem no_classified_before {m k : ℕ} (δ : Section2OrdinaryLatch.Rule m (k+2))
    (c : Section2LeftDispatch.Control m (k+2) × List Bool) (t j : ℕ) (hjt : j ≤ t)
    (h : ¬ isClassified (Section2LeftDispatch.run δ t c).1) :
    ¬ isClassified (Section2LeftDispatch.run δ j c).1 := by
  intro hc
  have he := Section2LeftDispatch.run_add δ j (t-j) c
  rw [show j+(t-j)=t by omega] at he
  cases hs : (Section2LeftDispatch.run δ j c).1 with
  | classified act p b =>
    have hp : Section2LeftDispatch.run δ j c =
        (.classified act p b, (Section2LeftDispatch.run δ j c).2) := Prod.ext hs rfl
    rw [hp] at he
    have hf := congrArg Prod.fst he
    rw [classified_stable] at hf
    exact h (by rw [hf]; trivial)
  | right st =>
    cases st with
    | classified act b =>
      have hp : Section2LeftDispatch.run δ j c =
          (.right (.classified act b), (Section2LeftDispatch.run δ j c).2) := Prod.ext hs rfl
      rw [hp, Section2LeftDispatch.right_run] at he
      have stab : ∀ (u : ℕ) (w : List Bool),
          (Section2Dispatch.run u (.classified act b,w)).1 = .classified act b := by
        intro u
        induction u with
        | zero => intro; rfl
        | succ u iu =>
          intro w
          cases w <;> simp [Section2Dispatch.run, Section2Dispatch.step, Section2Dispatch.table, iu]
      have hr := stab (t-j) (Section2LeftDispatch.run δ j c).2
      have hf := congrArg Prod.fst he
      rw [hr] at hf
      exact h (by rw [hf]; trivial)
    | header | data => simp [isClassified, hs] at hc
  | writing | anchor | scan => simp [isClassified, hs] at hc

theorem dispatch_run_before {m k : ℕ} (δ : Section2OrdinaryLatch.Rule m (k+2))
    (blank : Fin (k+1)) (t : ℕ) (s : Section2LeftDispatch.Control m (k+2)) (w : List Bool)
    (h : ∀ j, j < t → ¬ isClassified (Section2LeftDispatch.run δ j (s,w)).1) :
    unifiedRun δ blank t (.dispatch s,w) =
      (.dispatch (Section2LeftDispatch.run δ t (s,w)).1, (Section2LeftDispatch.run δ t (s,w)).2) := by
  induction t generalizing s w with
  | zero => rfl
  | succ t ih =>
    have h0 := h 0 (by omega)
    have ht : ∀ j, j < t → ¬ isClassified
        (Section2LeftDispatch.run δ j (Section2LeftDispatch.step δ (s,w))).1 := by
      intro j hj; exact h (j+1) (by omega)
    cases w with
    | nil => simp only [unifiedRun, unifiedStep, Section2LeftDispatch.run, Section2LeftDispatch.step]; exact ih s [] ht
    | cons b tail =>
      cases s with
      | classified => simp [Section2LeftDispatch.run, isClassified] at h0
      | right st =>
        cases st with
        | classified => simp [Section2LeftDispatch.run, isClassified] at h0
        | header | data =>
          simp only [unifiedRun, unifiedStep, unifiedTable, Section2LeftDispatch.run, Section2LeftDispatch.step]
          exact ih _ _ ht
      | writing | anchor | scan =>
        simp only [unifiedRun, unifiedStep, unifiedTable, Section2LeftDispatch.run, Section2LeftDispatch.step]
        exact ih _ _ ht

/-- The classifier cannot finish until its marked anchor's final bit. -/
theorem scan_marked_before {m k : ℕ} (δ : Section2OrdinaryLatch.Rule m (k+2))
    (act : Action m (k+2)) (previous last : Option (Symbol k)) (a : Symbol k)
    (tail : List Bool) (j : ℕ) (hj : j < k+4) :
    ¬ isClassified (Section2LeftDispatch.run δ j
      (.scan act previous (.seek last), (true::code a) ++ tail)).1 := by
  cases j with
  | zero => simp [Section2LeftDispatch.run, isClassified]
  | succ j =>
    have hjw : j ≤ (code a).length := by simp; omega
    have hn : j ≤ k+2 := by omega
    have hs : code a = (code a).take j ++ (code a).drop j := (List.take_append_drop j _).symm
    have hh := Section2LeftDispatch.scan_data_prefix δ act ((code a).take j)
      ((code a).drop j ++ tail ++ [false]) 0 (by simp only [List.length_take, code_length]; omega)
      true previous last ((0,none) : Section2BinaryDecoder.Control (k+2))
    have hl : ((code a).take j).length = j := by simp only [List.length_take, code_length]; omega
    simp only [hl, zero_add, List.append_assoc] at hh
    have hz : (⟨0, by omega⟩ : Fin (k+4)) = 0 := rfl
    rw [hz] at hh
    simp only [Section2LeftDispatch.run, Section2LeftDispatch.step, Section2LeftDispatch.table,
      Section2LeftScan.table, List.cons_append]
    rw [hs]; simp only [List.append_assoc]; rw [hh]; simp [isClassified]

theorem find_no_early {m k : ℕ} (δ : Section2OrdinaryLatch.Rule m (k+2))
    (act : Action m (k+2)) (old : SourceState m) (anchor p written : Symbol k)
    (xs : List (Symbol k)) (hdir : act.dir = false) (j : ℕ)
    (hj : j < ((xs ++ [p,written]).length+2)*(k+4)) :
    ¬ isClassified (Section2LeftDispatch.run δ j
      (.writing ⟨⟨old,act.next,true,.done⟩,act⟩, frames (anchor::xs ++ [p,written]))).1 := by
  let c : Section2LeftDispatch.Control m (k+2) × List Bool :=
    (.writing ⟨⟨old,act.next,true,.done⟩,act⟩, frames (anchor::xs ++ [p,written]))
  let pre := (k+4) + (xs ++ [p,written]).length*(k+4)
  have hpre : Section2LeftDispatch.run δ pre c =
      (.scan act (some p) (.seek (some written)), (true::code anchor) ++ frames (xs ++ [p,written])) := by
    dsimp [pre,c]
    rw [Section2LeftDispatch.run_add]
    have hin : frames (anchor::(xs ++ [p,written])) = frame anchor ++ frames (xs ++ [p,written]) := by simp [frames]
    rw [hin, Section2LeftDispatch.anchor_frame δ _ rfl hdir, Section2LeftDispatch.scan_frames]
    have hh : Section2LeftDispatch.history none none (xs ++ [p,written]) = (some p,some written) := by
      rw [Section2LeftDispatch.history_append]; rfl
    rw [hh]
    rfl
  have hn : ¬ isClassified (Section2LeftDispatch.run δ pre c).1 := by rw [hpre]; simp [isClassified]
  by_cases hsmall : j ≤ pre
  · exact no_classified_before δ c pre j hsmall hn
  · have he : j = pre+(j-pre) := by omega
    rw [show (.writing ⟨⟨old,act.next,true,.done⟩,act⟩, frames (anchor::xs ++ [p,written])) = c by rfl,
      he, Section2LeftDispatch.run_add, hpre]
    exact scan_marked_before δ act (some p) (some written) anchor _ (j-pre)
      (by dsimp [pre] at *; simp only [Nat.add_mul] at hj; omega)

theorem write_find_no_early {m k : ℕ} (δ : Section2OrdinaryLatch.Rule m (k+2))
    (q r : SourceState m) (initial : Action m (k+2)) (a anchor p : Symbol k)
    (xs : List (Symbol k)) (hdir : (δ q a).dir = false) (j : ℕ)
    (hj : j < ((k+4) + (anchor::xs ++ [p]).length*(k+4) + (k+4)) +
      ((xs ++ [p,(δ q a).write]).length+2)*(k+4)) :
    ¬ isClassified (Section2LeftDispatch.run δ j
      (.writing ⟨⟨q,r,false,.start⟩,initial⟩, frames (a::anchor::xs ++ [p]))).1 := by
  let c : Section2LeftDispatch.Control m (k+2) × List Bool :=
    (.writing ⟨⟨q,r,false,.start⟩,initial⟩, frames (a::anchor::xs ++ [p]))
  let wt := (k+4) + (anchor::xs ++ [p]).length*(k+4) + (k+4)
  have hw : Section2LeftDispatch.run δ wt c =
      (.writing ⟨⟨q,(δ q a).next,true,.done⟩,δ q a⟩,
        frames (anchor::xs ++ [p,(δ q a).write])) := by
    dsimp [wt,c]
    rw [Section2LeftDispatch.writing_before]
    · have hp := Section2OrdinaryLatch.transition δ q r initial a (anchor::xs ++ [p])
      simpa [List.append_assoc] using congrArg (fun c => (Section2LeftDispatch.Control.writing c.1,c.2)) hp
    · intro i hi
      have hp := Section2OrdinaryLatch.run_project δ i
        (⟨⟨q,r,false,.start⟩,initial⟩, frames (a::(anchor::xs ++ [p])))
      have hp2 := Section2StatefulWrites.run_project (writerRule δ) i
        (⟨q,r,false,.start⟩, frames (a::(anchor::xs ++ [p])))
      have hn := Section2LeftBoundary.writer_transition_no_early_done
        (Section2StatefulWrites.choose (writerRule δ) q) a (anchor::xs ++ [p]) i (by simpa using hi)
      intro he
      apply hn
      have he1 := congrArg (fun c => c.1.inner) hp
      have he2 := congrArg Prod.fst hp2.2
      exact he2.symm.trans (he1.symm.trans he)
  have hn : ¬ isClassified (Section2LeftDispatch.run δ wt c).1 := by rw [hw]; simp [isClassified]
  by_cases hs : j ≤ wt
  · exact no_classified_before δ c wt j hs hn
  · have he : j = wt+(j-wt) := by omega
    rw [show (.writing ⟨⟨q,r,false,.start⟩,initial⟩, frames (a::anchor::xs ++ [p])) = c by rfl,
      he, Section2LeftDispatch.run_add, hw]
    exact find_no_early δ (δ q a) q anchor p (δ q a).write xs hdir (j-wt) (by dsimp [wt] at *; omega)

theorem unified_write_find {m k : ℕ} (δ : Section2OrdinaryLatch.Rule m (k+2)) (blank : Fin (k+1))
    (q r : SourceState m) (initial : Action m (k+2)) (a anchor p : Symbol k)
    (xs : List (Symbol k)) (hdir : (δ q a).dir = false) :
    let wt := (k+4) + (anchor::xs ++ [p]).length*(k+4) + (k+4)
    let ft := ((xs ++ [p,(δ q a).write]).length+2)*(k+4)
    unifiedRun δ blank (wt+ft)
      (.dispatch (.writing ⟨⟨q,r,false,.start⟩,initial⟩), frames (a::anchor::xs ++ [p])) =
      (.dispatch (.classified (δ q a) (some p) (some p == some (leftEnd k))),
       frames (xs ++ [p,(δ q a).write,anchor])) := by
  dsimp only
  rw [dispatch_run_before]
  · have hp := Section2LeftDispatch.write_and_find δ q r initial a anchor p xs hdir
    simpa [List.append_assoc] using congrArg (fun c => (Unified.dispatch c.1,c.2)) hp
  · intro j hj
    exact write_find_no_early δ q r initial a anchor p xs hdir j hj

/-- Full executable interior left return from the original writer entry. -/
theorem unified_left_interior {m k : ℕ} (δ : Section2OrdinaryLatch.Rule m (k+2))
    (blank a written p : Fin (k+1)) (before after : List (Fin (k+1)))
    (q r : SourceState m) (initial : Action m (k+2))
    (hd : (δ q (cell a)).dir = false) (hw : (δ q (cell a)).write = cell written) :
    ∃ t, 0 < t ∧ unifiedRun δ blank t
      (.dispatch (.writing ⟨⟨q,r,false,.start⟩,initial⟩),
        Section2ReadyInterface.readyQueue (before ++ [p]) a after) =
      (.handoff (.ready (δ q (cell a)).next), Section2ReadyInterface.readyQueue before p (written::after)) := by
  cases after with
  | nil =>
    let xs := [leftEnd k] ++ before.map cell
    let wt := (k+4) + (rightEnd k::xs ++ [cell p]).length*(k+4) + (k+4)
    let ft := ((xs ++ [cell p,(δ q (cell a)).write]).length+2)*(k+4)
    obtain ⟨u, hu, hr, hn⟩ := interior_return blank written p before [] (δ q (cell a))
    refine ⟨wt+ft+u, by dsimp [wt]; omega, ?_⟩
    rw [unifiedRun_add]
    have hf := unified_write_find δ blank q r initial (cell a) (rightEnd k) (cell p) xs hd
    simp only [hw, beq_eq_false_iff_ne.mpr (cell_ne_left p)] at hf
    have hin : Section2ReadyInterface.readyQueue (before ++ [p]) a [] =
        frames (cell a::rightEnd k::xs ++ [cell p]) := by
      simp [Section2ReadyInterface.readyQueue, Section2ReadyInterface.readyFrames, xs, List.map_append, List.append_assoc]
    dsimp [wt, ft] at ⊢
    try rw [hw] at ⊢
    simp only [List.cons_append, List.length_cons] at hf
    rw [hin]
    try simp only [List.cons_append] at ⊢
    try simp only [List.nil_append, List.length_cons, List.length_nil] at hf
    rw [hf]
    have hb : (some (cell p) == some (leftEnd k)) = false := by simp [cell_ne_left p]
    rw [hb, classified_handoff δ blank u _ _ false _ hu]
    · rw [hr]
    · simp [frames, frame, List.flatMap_append]
    · simpa [xs] using hn
  | cons b bs =>
    let xs := bs.map cell ++ [rightEnd k,leftEnd k] ++ before.map cell
    let wt := (k+4) + (cell b::xs ++ [cell p]).length*(k+4) + (k+4)
    let ft := ((xs ++ [cell p,(δ q (cell a)).write]).length+2)*(k+4)
    obtain ⟨u, hu, hr, hn⟩ := interior_return blank written p before (b::bs) (δ q (cell a))
    refine ⟨wt+ft+u, by dsimp [wt]; omega, ?_⟩
    rw [unifiedRun_add]
    have hf := unified_write_find δ blank q r initial (cell a) (cell b) (cell p) xs hd
    simp only [hw, beq_eq_false_iff_ne.mpr (cell_ne_left p)] at hf
    have hin : Section2ReadyInterface.readyQueue (before ++ [p]) a (b::bs) =
        frames (cell a::cell b::xs ++ [cell p]) := by
      simp [Section2ReadyInterface.readyQueue, Section2ReadyInterface.readyFrames, xs, List.map_append, List.append_assoc]
    dsimp [wt, ft] at ⊢
    try rw [hw] at ⊢
    simp only [List.cons_append, List.length_cons] at hf
    rw [hin]
    try simp only [List.cons_append] at ⊢
    try simp only [List.nil_append, List.length_cons, List.length_nil] at hf
    rw [hf]
    have hb : (some (cell p) == some (leftEnd k)) = false := by simp [cell_ne_left p]
    rw [hb, classified_handoff δ blank u _ _ false _ hu]
    · rw [hr]
    · simp [frames, frame, List.flatMap_append]
    · simpa [xs] using hn

theorem unified_left_boundary {m k : ℕ} (δ : Section2OrdinaryLatch.Rule m (k+2))
    (blank a written : Fin (k+1)) (after : List (Fin (k+1)))
    (q r : SourceState m) (initial : Action m (k+2))
    (hd : (δ q (cell a)).dir = false) (hw : (δ q (cell a)).write = cell written) :
    ∃ t, 0 < t ∧ unifiedRun δ blank t
      (.dispatch (.writing ⟨⟨q,r,false,.start⟩,initial⟩), Section2ReadyInterface.readyQueue [] a after) =
      (.handoff (.ready (δ q (cell a)).next), Section2ReadyInterface.readyQueue [] blank (written::after)) := by
  cases after with
  | nil =>
    let wt := (k+4) + ([rightEnd k,leftEnd k] : List (Symbol k)).length*(k+4) + (k+4)
    let ft := (([leftEnd k,(δ q (cell a)).write] : List (Symbol k)).length+2)*(k+4)
    obtain ⟨u, hu, hr, hn⟩ := boundary_return blank written [] (δ q (cell a))
    refine ⟨wt+ft+u, by dsimp [wt]; omega, ?_⟩
    rw [unifiedRun_add]
    have hf := unified_write_find δ blank q r initial (cell a) (rightEnd k) (leftEnd k) [] hd
    simp only [hw, beq_self_eq_true] at hf
    have hin : Section2ReadyInterface.readyQueue [] a [] = frames [cell a,rightEnd k,leftEnd k] := by
      simp [Section2ReadyInterface.readyQueue, Section2ReadyInterface.readyFrames]
    dsimp [wt, ft] at ⊢
    try rw [hw] at ⊢
    simp only [List.cons_append, List.length_cons] at hf
    rw [hin]
    try simp only [List.cons_append] at ⊢
    try simp only [List.nil_append, List.length_cons, List.length_nil] at hf
    rw [hf, classified_handoff δ blank u _ _ true _ hu]
    · simpa using congrArg (fun c => (Unified.handoff c.1,c.2)) hr
    · simp [frames, frame]
    · simpa using hn
  | cons b bs =>
    let xs := bs.map cell ++ [rightEnd k]
    let wt := (k+4) + (cell b::xs ++ [leftEnd k]).length*(k+4) + (k+4)
    let ft := ((xs ++ [leftEnd k,(δ q (cell a)).write]).length+2)*(k+4)
    obtain ⟨u, hu, hr, hn⟩ := boundary_return blank written (b::bs) (δ q (cell a))
    refine ⟨wt+ft+u, by dsimp [wt]; omega, ?_⟩
    rw [unifiedRun_add]
    have hf := unified_write_find δ blank q r initial (cell a) (cell b) (leftEnd k) xs hd
    simp only [hw, beq_self_eq_true] at hf
    have hin : Section2ReadyInterface.readyQueue [] a (b::bs) =
        frames (cell a::cell b::xs ++ [leftEnd k]) := by
      simp [Section2ReadyInterface.readyQueue, Section2ReadyInterface.readyFrames, xs, List.append_assoc]
    dsimp [wt, ft] at ⊢
    try rw [hw] at ⊢
    simp only [List.cons_append, List.length_cons] at hf
    rw [hin]
    try simp only [List.cons_append] at ⊢
    try simp only [List.nil_append, List.length_cons, List.length_nil] at hf
    rw [hf, classified_handoff δ blank u _ _ true _ hu]
    · rw [hr]
    · simp [frames, frame, List.flatMap_append]
    · simpa [xs] using hn

theorem table_length {m k : ℕ} (blank : Fin (k+1)) (s : Control m (k+2)) (b : Bool) :
    (table blank s b).2.length = 1 ∨ (table blank s b).2.length = 2 := by
  cases s with
  | classified act p boundary =>
    simpa [table] using combined_table_length (Section2LeftBoundary.copyRule (m := m) (n := k+2))
      (.writing ⟨act.next,act.next,false,.start⟩) b
  | position remaining boundary st =>
    simpa [table] using combined_table_length (Section2LeftBoundary.copyRule (m := m) (n := k+2)) st b
  | growing q st =>
    cases st with
    | done =>
      simpa [table] using combined_table_length (Section2LeftBoundary.copyRule (m := m) (n := k+2))
        (.writing ⟨q,q,false,.start⟩) b
    | start | scan | seek | skip | write =>
      simpa [table] using Section2BinaryWrites.table_output_length (choose (rule .left blank) q) _ b
  | landing st =>
    simpa [table] using combined_table_length (Section2LeftBoundary.copyRule (m := m) (n := k+2)) st b
  | ready => simp [table]

theorem unified_table_length {m k : ℕ} (δ : Section2OrdinaryLatch.Rule m (k+2))
    (blank : Fin (k+1)) (s : Unified m (k+2)) (b : Bool) :
    (unifiedTable δ blank s b).2.length = 1 ∨ (unifiedTable δ blank s b).2.length = 2 := by
  cases s with
  | handoff st =>
    cases st with
    | ready q => simp [unifiedTable, Section2LeftDispatch.table, Section2OrdinaryLatch.step,
        Section2StatefulWrites.step, Section2BinaryWrites.table]
    | classified | position | growing | landing => simpa [unifiedTable] using table_length blank _ b
  | rightMove boundary st =>
    simpa [unifiedTable] using combined_table_length (Section2LeftBoundary.copyRule (m := m) (n := k+2)) st b
  | restart st => simpa [unifiedTable] using Section2RightRestart.table_length (writerRule δ) blank st b
  | dispatch st =>
    cases st with
    | classified act p boundary => simpa [unifiedTable] using table_length blank (.classified act p boundary) b
    | right st =>
      cases st with
      | classified act boundary =>
        simpa [unifiedTable] using combined_table_length (Section2LeftBoundary.copyRule (m := m) (n := k+2)) (.writing ⟨act.next,act.next,false,.start⟩) b
      | header | data => simpa [unifiedTable] using Section2LeftDispatch.table_length δ _ b
    | writing | anchor | scan => simpa [unifiedTable] using Section2LeftDispatch.table_length δ _ b

theorem unified_run_nonempty {m k : ℕ} (δ : Section2OrdinaryLatch.Rule m (k+2))
    (blank : Fin (k+1)) (t : ℕ) (c : Unified m (k+2) × List Bool) (h : c.2 ≠ []) :
    (unifiedRun δ blank t c).2 ≠ [] := by
  induction t generalizing c with
  | zero => exact h
  | succ t ih =>
    apply ih
    rcases c with ⟨s,w⟩
    cases w with
    | nil => simp at h
    | cons b tail =>
      simp only [unifiedStep]
      intro he
      have hl := congrArg List.length he
      have ho := unified_table_length δ blank s b
      simp only [List.length_append, List.length_nil] at hl
      omega

end Section2LeftHandoff
