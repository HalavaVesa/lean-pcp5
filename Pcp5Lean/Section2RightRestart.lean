import Pcp5Lean.Section2Completion

/-! A right crossing with an executable delimiter-sensitive landing. -/
namespace Section2RightRestart
open Section2BinaryDecoder Section2BinaryWrites Section2StatefulWrites Section2Boundary
open Section2Completion Section2LeftShift Section2LeftComplete

/-- The growth writer is used exactly once; afterwards the detector and two
    clockwise predecessor passes position the head at the inserted blank. -/
inductive Control (m n : ℕ) where
  | writing (s : Section2StatefulWrites.State m n)
  | growing (q : SourceState m) (s : Section2BinaryWrites.State n)
  | detecting (q : SourceState m) (s : Detect n)
  | first (s : Combined m n)
  | second (s : Combined m n)
  | ready (q : SourceState m)
  deriving DecidableEq, Fintype

def exitDetect {m n : ℕ} (q : SourceState m) : Detect n → Control m n
  | .found => .first (.writing ⟨q, q, false, .start⟩)
  | s => .detecting q s

def exitFirst {m n : ℕ} : Combined m n → Control m n
  | .shifting q .done => .second (.writing ⟨q, q, false, .start⟩)
  | s => .first s

def exitSecond {m n : ℕ} : Combined m n → Control m n
  | .shifting q .done => .ready q
  | s => .second s

def table {m k : ℕ} (δ : Rule m (k + 2)) (blank : Fin (k + 1))
    (s : Control m (k + 2)) (b : Bool) : Control m (k + 2) × List Bool :=
  match s with
  | .writing st =>
    match st.inner with
    | .done =>
      let p := Section2BinaryWrites.table (choose (rule .right blank) st.next) .start b
      (.growing st.next p.1, p.2)
    | _ => let p := Section2StatefulWrites.step δ (st, [b]); (.writing p.1, p.2)
  | .growing q .done =>
    let p := detectTable (rightEnd k) .header b
    (exitDetect q p.1, p.2)
  | .growing q st =>
    let p := Section2BinaryWrites.table (choose (rule .right blank) q) st b
    (.growing q p.1, p.2)
  | .detecting q st => let p := detectTable (rightEnd k) st b; (exitDetect q p.1, p.2)
  | .first st => let p := combinedTable Section2LeftBoundary.copyRule st b; (exitFirst p.1, p.2)
  | .second st => let p := combinedTable Section2LeftBoundary.copyRule st b; (exitSecond p.1, p.2)
  | .ready q => let p := Section2StatefulWrites.step δ (⟨q, q, false, .start⟩, [b])
                (.writing p.1, p.2)

def step {m k : ℕ} (δ : Rule m (k + 2)) (blank : Fin (k + 1))
    (c : Control m (k + 2) × List Bool) : Control m (k + 2) × List Bool :=
  match c.2 with
  | [] => c
  | b :: tail => let p := table δ blank c.1 b; (p.1, tail ++ p.2)

def run {m k : ℕ} (δ : Rule m (k + 2)) (blank : Fin (k + 1)) :
    ℕ → Control m (k + 2) × List Bool → Control m (k + 2) × List Bool
  | 0, c => c
  | t + 1, c => run δ blank t (step δ blank c)

theorem run_add {m k : ℕ} (δ : Rule m (k + 2)) (blank : Fin (k + 1))
    (t u : ℕ) (c) : run δ blank (t + u) c = run δ blank u (run δ blank t c) := by
  induction t generalizing c with
  | zero => simp [run]
  | succ t ih => simp only [Nat.succ_add, run, ih]

/-- Restart begins with the real first writer bit, not a reset. -/
theorem ready_step {m k : ℕ} (δ : Rule m (k + 2)) (blank : Fin (k + 1))
    (q : SourceState m) (b : Bool) (tail : List Bool) :
    step δ blank (.ready q, b :: tail) =
      step δ blank (.writing ⟨q, q, false, .start⟩, b :: tail) := by
  rfl

/-- A writing prefix before completion is exactly the checked right writer. -/
theorem writing_before {m k : ℕ} (δ : Rule m (k + 2)) (blank : Fin (k + 1))
    (t : ℕ) (s : Section2StatefulWrites.State m (k + 2)) (w : List Bool)
    (h : ∀ j, j < t → (Section2StatefulWrites.run δ j (s,w)).1.inner ≠ .done) :
    run δ blank t (.writing s,w) =
      (.writing (Section2StatefulWrites.run δ t (s,w)).1,
        (Section2StatefulWrites.run δ t (s,w)).2) := by
  induction t generalizing s w with
  | zero => rfl
  | succ t ih =>
    have h0 := h 0 (by omega)
    have ht : ∀ j, j < t → (Section2StatefulWrites.run δ j
        (Section2StatefulWrites.step δ (s,w))).1.inner ≠ .done := by
      intro j hj; exact h (j+1) (by omega)
    cases w with
    | nil => simp only [run, step, Section2StatefulWrites.run, Section2StatefulWrites.step]; exact ih s [] ht
    | cons b tail =>
      cases hs : s.inner with
      | done => simp [Section2StatefulWrites.run, hs] at h0
      | start | scan | seek | skip | write =>
        simp only [run, step, table, hs, Section2StatefulWrites.run, Section2StatefulWrites.step]
        simp only [Section2StatefulWrites.step, hs] at ht
        exact ih _ _ ht

theorem writing_transition {m k : ℕ} (δ : Rule m (k + 2)) (blank : Fin (k + 1))
    (q r q' : SourceState m) (a b : Symbol k) (xs : List (Symbol k))
    (h : δ q a = (q', .one b)) :
    run δ blank ((k+4) + xs.length*(k+4) + (k+4))
      (.writing ⟨q,r,false,.start⟩, frames (a::xs)) =
      (.writing ⟨q,q',true,.done⟩, frames (xs ++ [b])) := by
  rw [writing_before]
  · have hp := Section2StatefulWrites.right_move δ q r q' a b xs h
    simpa using congrArg (fun x => (Control.writing x.1, x.2)) hp
  · intro j hj
    have hp := (Section2StatefulWrites.run_project δ j
      (⟨q,r,false,.start⟩, frames (a::xs))).2
    have hn := Section2LeftBoundary.writer_transition_no_early_done (choose δ q) a xs j (by simpa [Nat.add_assoc] using hj)
    intro he
    exact hn ((congrArg Prod.fst hp).symm.trans he)

theorem growing_before {m k : ℕ} (δ : Rule m (k + 2)) (blank : Fin (k + 1))
    (q : SourceState m) (t : ℕ) (s : Section2BinaryWrites.State (k + 2)) (w : List Bool)
    (h : ∀ j, j < t → (Section2BinaryWrites.run (choose (rule .right blank) q) j (s,w)).1 ≠ .done) :
    run δ blank t (.growing q s,w) =
      (.growing q (Section2BinaryWrites.run (choose (rule .right blank) q) t (s,w)).1,
        (Section2BinaryWrites.run (choose (rule .right blank) q) t (s,w)).2) := by
  induction t generalizing s w with
  | zero => rfl
  | succ t ih =>
    have h0 := h 0 (by omega)
    have ht : ∀ j, j < t → (Section2BinaryWrites.run (choose (rule .right blank) q) j
        (Section2BinaryWrites.step (choose (rule .right blank) q) (s,w))).1 ≠ .done := by
      intro j hj; exact h (j+1) (by omega)
    cases w with
    | nil => simp only [run, step, Section2BinaryWrites.run, Section2BinaryWrites.step]; exact ih s [] ht
    | cons b tail =>
      cases s with
      | done => simp [Section2BinaryWrites.run] at h0
      | start | scan | seek | skip | write =>
        simp only [run, step, table, Section2BinaryWrites.run, Section2BinaryWrites.step]
        exact ih _ _ ht

theorem grow_transition {m k : ℕ} (δ : Rule m (k+2)) (blank : Fin (k+1))
    (q : SourceState m) (xs : List (Symbol k)) :
    run δ blank ((k+4) + xs.length*(k+4) + (k+4))
      (.growing q .start, frames (rightEnd k :: xs)) =
      (.growing q .done, frames (xs ++ [cell blank, rightEnd k])) := by
  rw [growing_before]
  · have hp := Section2BinaryWrites.transition_framed (choose (rule .right blank) q) (rightEnd k) xs
    simpa [choose, rule, written] using congrArg (fun x => (Control.growing q x.1, x.2)) hp
  · intro j hj
    exact Section2LeftBoundary.writer_transition_no_early_done _ _ _ j (by simpa [Nat.add_assoc] using hj)

theorem detector_found_stable {n : ℕ} (target : Fin (n + 1)) (t : ℕ) (w : List Bool) :
    (detectRun target t (.found, w)).1 = .found := by
  induction t generalizing w with
  | zero => rfl
  | succ t ih =>
    cases w with
    | nil => simp [detectRun, detectStep, ih]
    | cons b tail => simp [detectRun, detectStep, detectTable, ih]

theorem detector_no_earlier {n : ℕ} (target : Fin (n+1)) (c : Detect n × List Bool)
    (t j : ℕ) (hj : j ≤ t) (h : (detectRun target t c).1 ≠ .found) :
    (detectRun target j c).1 ≠ .found := by
  intro he
  have eq := detectRun_add target j (t-j) c
  have htime : j + (t-j) = t := by omega
  rw [htime] at eq
  have hp : detectRun target j c = (.found, (detectRun target j c).2) := Prod.ext he rfl
  rw [hp] at eq
  have hq := congrArg Prod.fst eq
  rw [detector_found_stable] at hq
  exact h hq

/-- The detecting controller changes phase on the very bit that detects the target. -/
theorem detecting_prefix {m k : ℕ} (δ : Rule m (k+2)) (blank : Fin (k+1))
    (q : SourceState m) (t : ℕ) (s : Detect (k+2)) (w : List Bool)
    (h : ∀ j, j < t → (detectRun (rightEnd k) j (s,w)).1 ≠ .found)
    (hs : s ≠ .found) :
    run δ blank t (.detecting q s,w) =
      (exitDetect q (detectRun (rightEnd k) t (s,w)).1,
        (detectRun (rightEnd k) t (s,w)).2) := by
  induction t generalizing s w with
  | zero => cases s <;> simp_all [run, detectRun, exitDetect]
  | succ t ih =>
    have ht : ∀ j, j < t → (detectRun (rightEnd k) j (detectStep (rightEnd k) (s,w))).1 ≠ .found := by
      intro j hj; exact h (j+1) (by omega)
    cases w with
    | nil =>
      simp only [run, step, detectRun, detectStep]
      exact ih s [] ht hs
    | cons b tail =>
      simp only [run, step, table, detectRun, detectStep]
      cases he : (detectTable (rightEnd k) s b).1 with
      | found =>
        cases t with
        | zero => simp [run, detectRun, exitDetect]
        | succ t =>
          have hh := h 1 (by omega)
          simp [detectRun, detectStep, he] at hh
      | header =>
        simp only [exitDetect]
        apply ih
        · simpa [detectStep, he] using ht
        · simp
      | data i d =>
        simp only [exitDetect]
        apply ih
        · simpa [detectStep, he] using ht
        · simp

theorem detector_frame_no_early {n : ℕ} (target a : Fin (n+1)) (tail : List Bool)
    (j : ℕ) (hj : j < n+2) :
    (detectRun target j (.header, frame a ++ tail)).1 ≠ .found := by
  cases j with
  | zero => simp [detectRun]
  | succ j =>
    have hs : code a = (code a).take j ++ (code a).drop j := (List.take_append_drop j _).symm
    have hh := data_prefix target ((code a).take j)
      ((code a).drop j ++ tail ++ [false]) 0 (by simp only [List.length_take, code_length]; omega)
      ((0, none) : Section2BinaryDecoder.Control n)
    have hl : ((code a).take j).length = j := by simp only [List.length_take, code_length]; omega
    simp only [hl, zero_add, List.append_assoc] at hh
    have hz : (⟨0, by omega⟩ : Fin (n+2)) = 0 := rfl
    rw [hz] at hh
    simp only [detectRun, detectStep, detectTable, frame, List.cons_append]
    rw [hs]; simp only [List.append_assoc]; rw [hh]; simp

theorem detect_right {m k : ℕ} (δ : Rule m (k+2)) (blank : Fin (k+1))
    (q : SourceState m) (xs : List (Fin (k+1))) :
    run δ blank ((xs.length+3)*(k+4))
      (.detecting q .header, frames (leftEnd k :: xs.map cell ++ [cell blank, rightEnd k])) =
      (.first (.writing ⟨q,q,false,.start⟩),
       frames (leftEnd k :: xs.map cell ++ [cell blank, rightEnd k])) := by
  let pre := leftEnd k :: xs.map cell ++ [cell blank]
  have hpre : ∀ a ∈ pre, a ≠ rightEnd k := by
    intro a ha
    simp [pre] at ha
    rcases ha with rfl | ⟨x, _, rfl⟩ | rfl
    · exact left_ne_right k
    · exact cell_ne_right x
    · exact cell_ne_right blank
  have ht : (xs.length+3)*(k+4) = pre.length*(k+4)+(k+4) := by simp [pre, Nat.add_mul]; omega
  have hp : leftEnd k :: xs.map cell ++ [cell blank, rightEnd k] = pre ++ [rightEnd k] := by simp [pre, List.append_assoc]
  have he : frames (pre ++ [rightEnd k]) = frames pre ++ frame (rightEnd k) := by simp [frames, List.flatMap_append]
  have hbefore : ∀ j, j < (xs.length+3)*(k+4) →
      (detectRun (rightEnd k) j (.header, frames (leftEnd k :: xs.map cell ++ [cell blank, rightEnd k]))).1 ≠ .found := by
    intro j hj
    rw [hp, he]
    by_cases hjp : j ≤ pre.length*(k+4)
    · apply detector_no_earlier _ _ (pre.length*(k+4)) j hjp
      rw [detect_frames _ pre _ hpre]
      simp
    · have htime : j = pre.length*(k+4) + (j-pre.length*(k+4)) := by omega
      rw [htime, detectRun_add, detect_frames _ pre _ hpre]
      have hh := detector_frame_no_early (rightEnd k) (rightEnd k) (frames pre)
        (j-pre.length*(k+4)) (by rw [ht] at hj; omega)
      simpa using hh
  rw [detecting_prefix δ blank q _ _ _ hbefore (by simp)]
  rw [detect_unique_right]
  rfl

/-- On nonempty input the selected post-step phases are installed on the
    completion bit itself. -/
theorem first_project {m k : ℕ} (δ : Rule m (k+2)) (blank : Fin (k+1))
    (t : ℕ) (s : Combined m (k+2)) (w : List Bool)
    (h : ∀ j, j < t → ¬ Section2LeftBoundary.movingTerminal
      (combinedRun Section2LeftBoundary.copyRule j (s,w)).1)
    (hs : ¬ Section2LeftBoundary.movingTerminal s) :
    run δ blank t (.first s,w) =
      (exitFirst (combinedRun Section2LeftBoundary.copyRule t (s,w)).1,
        (combinedRun Section2LeftBoundary.copyRule t (s,w)).2) := by
  induction t generalizing s w with
  | zero => cases s with
    | writing st => rfl
    | finding q op st => rfl
    | shifting q st => cases st <;> simp_all [run, combinedRun, exitFirst, Section2LeftBoundary.movingTerminal]
  | succ t ih =>
    have ht : ∀ j, j < t → ¬ Section2LeftBoundary.movingTerminal
      (combinedRun Section2LeftBoundary.copyRule j (combinedStep Section2LeftBoundary.copyRule (s,w))).1 := by
      intro j hj; exact h (j+1) (by omega)
    cases w with
    | nil => simp only [run, step, combinedRun, combinedStep]; exact ih s [] ht hs
    | cons b tail =>
      simp only [run, step, table, combinedRun, combinedStep]
      cases he : (combinedTable Section2LeftBoundary.copyRule s b).1 with
      | writing st =>
        simp only [exitFirst]
        apply ih
        · simpa [combinedStep, he] using ht
        · simp [Section2LeftBoundary.movingTerminal]
      | finding q op st =>
        simp only [exitFirst]
        apply ih
        · simpa [combinedStep, he] using ht
        · simp [Section2LeftBoundary.movingTerminal]
      | shifting q st =>
        cases st with
        | done =>
          cases t with
          | zero => simp [run, combinedRun, exitFirst]
          | succ t =>
            have hh := h 1 (by omega)
            simp [combinedRun, combinedStep, he, Section2LeftBoundary.movingTerminal] at hh
        | boundary out carry =>
          simp only [exitFirst]
          apply ih
          · simpa [combinedStep, he] using ht
          · simp [Section2LeftBoundary.movingTerminal]
        | data marked out carry i d =>
          simp only [exitFirst]
          apply ih
          · simpa [combinedStep, he] using ht
          · simp [Section2LeftBoundary.movingTerminal]

theorem second_project {m k : ℕ} (δ : Rule m (k+2)) (blank : Fin (k+1))
    (t : ℕ) (s : Combined m (k+2)) (w : List Bool)
    (h : ∀ j, j < t → ¬ Section2LeftBoundary.movingTerminal
      (combinedRun Section2LeftBoundary.copyRule j (s,w)).1)
    (hs : ¬ Section2LeftBoundary.movingTerminal s) :
    run δ blank t (.second s,w) =
      (exitSecond (combinedRun Section2LeftBoundary.copyRule t (s,w)).1,
        (combinedRun Section2LeftBoundary.copyRule t (s,w)).2) := by
  induction t generalizing s w with
  | zero => cases s with
    | writing st => rfl
    | finding q op st => rfl
    | shifting q st => cases st <;> simp_all [run, combinedRun, exitSecond, Section2LeftBoundary.movingTerminal]
  | succ t ih =>
    have ht : ∀ j, j < t → ¬ Section2LeftBoundary.movingTerminal
      (combinedRun Section2LeftBoundary.copyRule j (combinedStep Section2LeftBoundary.copyRule (s,w))).1 := by
      intro j hj; exact h (j+1) (by omega)
    cases w with
    | nil => simp only [run, step, combinedRun, combinedStep]; exact ih s [] ht hs
    | cons b tail =>
      simp only [run, step, table, combinedRun, combinedStep]
      cases he : (combinedTable Section2LeftBoundary.copyRule s b).1 with
      | writing st =>
        simp only [exitSecond]
        apply ih
        · simpa [combinedStep, he] using ht
        · simp [Section2LeftBoundary.movingTerminal]
      | finding q op st =>
        simp only [exitSecond]
        apply ih
        · simpa [combinedStep, he] using ht
        · simp [Section2LeftBoundary.movingTerminal]
      | shifting q st =>
        cases st with
        | done =>
          cases t with
          | zero => simp [run, combinedRun, exitSecond]
          | succ t =>
            have hh := h 1 (by omega)
            simp [combinedRun, combinedStep, he, Section2LeftBoundary.movingTerminal] at hh
        | boundary out carry =>
          simp only [exitSecond]
          apply ih
          · simpa [combinedStep, he] using ht
          · simp [Section2LeftBoundary.movingTerminal]
        | data marked out carry i d =>
          simp only [exitSecond]
          apply ih
          · simpa [combinedStep, he] using ht
          · simp [Section2LeftBoundary.movingTerminal]

def passTime {n : ℕ} (xs : List (Fin (n+1))) : ℕ :=
  (n+2) + (xs.length+1)*(n+2) + (xs.length+1)*(n+2)

theorem copy_no_early {m n : ℕ} (q : SourceState m) (a : Fin (n+1))
    (xs : List (Fin (n+1))) (j : ℕ) (hj : j < passTime xs) :
    ¬ Section2LeftBoundary.movingTerminal
      (combinedRun (Section2LeftBoundary.copyRule : Rule m n) j
        (.writing ⟨q,q,false,.start⟩, frames (a::xs))).1 := by
  let δ : Rule m n := Section2LeftBoundary.copyRule
  let c : Combined m n × List Bool := (.writing ⟨q,q,false,.start⟩, frames (a::xs))
  let pre := (n+2) + (xs.length+1)*(n+2)
  have hw := writer_handoff δ q q a (frames xs)
  simp only [δ, Section2LeftBoundary.copyRule, choose] at hw
  have hs := scan_handoff δ q a a xs
  have ht : xs.length*(n+2)+(n+2) = (xs.length+1)*(n+2) := by simp [Nat.add_mul]
  rw [ht] at hs
  have hpre : combinedRun δ pre c =
      (.shifting q (.boundary ((Section2LeftScan.lastAfter none xs).getD a) a),
        frames xs ++ (true :: code a)) := by
    dsimp [pre, c]
    rw [combinedRun_add]
    change combinedRun δ _ (combinedRun δ _
      (.writing ⟨q,q,false,.start⟩, frame a ++ frames xs)) = _
    rw [hw, hs]
  have hn : ¬ Section2LeftBoundary.movingTerminal (combinedRun δ pre c).1 := by
    rw [hpre]; simp [Section2LeftBoundary.movingTerminal]
  have hpref : ∀ j, j ≤ pre → ¬ Section2LeftBoundary.movingTerminal (combinedRun δ j c).1 := by
    intro j hj
    exact Section2LeftBoundary.moving_no_earlier δ c pre j hj hn
  have hshift : ∀ j, j < (xs.length+1)*(n+2) →
      ¬ Section2LeftBoundary.movingTerminal (combinedRun δ (pre+j) c).1 := by
    intro j hj
    rw [combinedRun_add, hpre, shifting_run]
    have hp := Section2LeftBoundary.shift_frames_prefix xs a
      ((Section2LeftScan.lastAfter none xs).getD a) a [] j hj
    simp only [List.append_nil] at hp
    cases he : (Section2LeftShift.run j (.boundary ((Section2LeftScan.lastAfter none xs).getD a) a, frames xs ++ (true :: code a))).1 <;> simp_all [Section2LeftBoundary.movingTerminal]
  change ¬ Section2LeftBoundary.movingTerminal (combinedRun δ j c).1
  by_cases hjp : j ≤ pre
  · exact hpref j hjp
  · have he : j = pre + (j-pre) := by omega
    rw [he]
    apply hshift
    dsimp [passTime, pre] at hj ⊢
    omega

theorem first_copy {m k : ℕ} (δ : Rule m (k+2)) (blank : Fin (k+1))
    (q : SourceState m) (a : Symbol k) (xs : List (Symbol k)) :
    run δ blank (passTime xs) (.first (.writing ⟨q,q,false,.start⟩), frames (a::xs)) =
      (.second (.writing ⟨q,q,false,.start⟩), frames (leftResult a xs)) := by
  rw [first_project δ blank _ _ _ (fun j hj => copy_no_early q a xs j hj) (by simp [Section2LeftBoundary.movingTerminal])]
  have hp := left_move Section2LeftBoundary.copyRule q q q a a xs (by rfl)
  change combinedRun Section2LeftBoundary.copyRule (passTime xs) _ = _ at hp
  rw [hp]
  rfl

theorem second_copy {m k : ℕ} (δ : Rule m (k+2)) (blank : Fin (k+1))
    (q : SourceState m) (a : Symbol k) (xs : List (Symbol k)) :
    run δ blank (passTime xs) (.second (.writing ⟨q,q,false,.start⟩), frames (a::xs)) =
      (.ready q, frames (leftResult a xs)) := by
  rw [second_project δ blank _ _ _ (fun j hj => copy_no_early q a xs j hj) (by simp [Section2LeftBoundary.movingTerminal])]
  have hp := left_move Section2LeftBoundary.copyRule q q q a a xs (by rfl)
  change combinedRun Section2LeftBoundary.copyRule (passTime xs) _ = _ at hp
  rw [hp]
  rfl

theorem write_to_grow {m k : ℕ} (δ : Rule m (k+2)) (blank : Fin (k+1))
    (q r : SourceState m) (b : Bool) (tail : List Bool) (t : ℕ) :
    run δ blank (t+1) (.writing ⟨q,r,true,.done⟩, b::tail) =
      run δ blank (t+1) (.growing r .start, b::tail) := by
  simp [run, step, table]

theorem grow_to_detect {m k : ℕ} (δ : Rule m (k+2)) (blank : Fin (k+1))
    (q : SourceState m) (b : Bool) (tail : List Bool) (t : ℕ) :
    run δ blank (t+1) (.growing q .done, b::tail) =
      run δ blank (t+1) (.detecting q .header, b::tail) := by
  simp [run, step, table]

/-- A right crossing writes the old head, inserts exactly one blank, scans to
    R, then takes two physical predecessor passes to reach that blank. -/
theorem cross_right {m k : ℕ} (δ : Rule m (k+2))
    (blank a b : Fin (k+1)) (pre : List (Fin (k+1))) (q r q' : SourceState m)
    (h : δ q (cell a) = (q', .one (cell b))) :
    let old := pre ++ [b]
    let rest := rightEnd k :: leftEnd k :: pre.map cell
    let growTail := leftEnd k :: old.map cell
    let firstTime := (k+4) + rest.length*(k+4) + (k+4)
    let growTime := (k+4) + growTail.length*(k+4) + (k+4)
    let detectTime := (old.length+3)*(k+4)
    let xs1 := old.map cell ++ [cell blank, rightEnd k]
    let xs2 := leftEnd k :: old.map cell ++ [cell blank]
    run δ blank (firstTime + growTime + detectTime + passTime xs1 + passTime xs2)
      (.writing ⟨q,r,false,.start⟩, frames (cell a :: rest)) =
      (.ready q', frames ([cell blank, rightEnd k, leftEnd k] ++ old.map cell)) := by
  dsimp only
  rw [run_add, run_add, run_add, run_add]
  rw [writing_transition δ blank q r q' (cell a) (cell b)
    (rightEnd k :: leftEnd k :: pre.map cell) h]
  have he : frames ((rightEnd k :: leftEnd k :: pre.map cell) ++ [cell b]) =
      frames (rightEnd k :: leftEnd k :: (pre ++ [b]).map cell) := by simp
  rw [he]
  have hg := grow_transition δ blank q' (leftEnd k :: (pre ++ [b]).map cell)
  have hgtime : (k+4) + (leftEnd k :: (pre ++ [b]).map cell).length*(k+4) + (k+4) =
      ((k+4) + (leftEnd k :: (pre ++ [b]).map cell).length*(k+4) + (k+4)-1)+1 := by omega
  rw [hgtime] at hg ⊢
  have hw : frames (rightEnd k :: leftEnd k :: (pre ++ [b]).map cell) =
      false :: (code (rightEnd k) ++ frames (leftEnd k :: (pre ++ [b]).map cell)) := by simp [frames, frame]
  rw [hw, write_to_grow, ← hw, hg]
  have hd := detect_right δ blank q' (pre ++ [b])
  have hdtime : ((pre ++ [b]).length+3)*(k+4) = (((pre ++ [b]).length+3)*(k+4)-1)+1 := by
    have : 0 < ((pre ++ [b]).length+3)*(k+4) := by positivity
    omega
  rw [hdtime] at hd ⊢
  have hw2 : frames ((leftEnd k :: (pre ++ [b]).map cell) ++ [cell blank, rightEnd k]) =
      false :: (code (leftEnd k) ++ frames ((pre ++ [b]).map cell ++ [cell blank, rightEnd k])) := by
    simp [frames, frame, List.flatMap_append, List.append_assoc]
  rw [hw2, grow_to_detect, ← hw2]
  have he2 : (leftEnd k :: (pre ++ [b]).map cell) ++ [cell blank, rightEnd k] =
      leftEnd k :: (pre ++ [b]).map cell ++ [cell blank, rightEnd k] := by simp
  rw [he2, hd]
  have hf := first_copy δ blank q' (leftEnd k)
    ((pre ++ [b]).map cell ++ [cell blank, rightEnd k])
  simp [leftResult, List.getLast?_append, List.append_assoc] at hf
  simp only [List.cons_append, List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.nil_append] at hf ⊢
  rw [hf]
  have hs := second_copy δ blank q' (rightEnd k)
    (leftEnd k :: (pre ++ [b]).map cell ++ [cell blank])
  have hl : leftResult (rightEnd k) (leftEnd k :: (pre ++ [b]).map cell ++ [cell blank]) =
      cell blank :: rightEnd k :: leftEnd k :: (pre ++ [b]).map cell := by
    rw [leftResult, List.getLast?_append, List.dropLast_append_cons]
    simp
  rw [hl] at hs
  simpa [List.append_assoc] using hs

/-- Every table row writes one or two bits, including malformed controls. -/
theorem table_length {m k : ℕ} (δ : Rule m (k+2)) (blank : Fin (k+1))
    (s : Control m (k+2)) (b : Bool) :
    (table δ blank s b).2.length = 1 ∨ (table δ blank s b).2.length = 2 := by
  cases s with
  | writing st =>
    cases hs : st.inner with
    | done => simp [table, hs, Section2BinaryWrites.table]
    | start | scan | seek | skip | write =>
      have hp := Section2BinaryWrites.table_output_length (choose δ st.old) st.inner b
      simpa [table, hs, Section2StatefulWrites.step] using hp
  | growing q st =>
    cases st with
    | done => simp [table, detectTable]
    | start | scan | seek | skip | write =>
      simpa [table] using Section2BinaryWrites.table_output_length (choose (rule .right blank) q) _ b
  | detecting q st => simp [table, detect_output]
  | first st => simpa [table] using combined_table_length Section2LeftBoundary.copyRule st b
  | second st => simpa [table] using combined_table_length Section2LeftBoundary.copyRule st b
  | ready q => simp [table, Section2StatefulWrites.step, Section2BinaryWrites.table]

theorem step_nonempty {m k : ℕ} (δ : Rule m (k+2)) (blank : Fin (k+1))
    (c : Control m (k+2) × List Bool) (h : c.2 ≠ []) : (step δ blank c).2 ≠ [] := by
  rcases c with ⟨s,w⟩
  cases w with
  | nil => simp at h
  | cons b tail =>
    simp only [step]
    intro he
    have hl := congrArg List.length he
    have ho := table_length δ blank s b
    simp only [List.length_append, List.length_nil] at hl
    omega

theorem run_nonempty {m k : ℕ} (δ : Rule m (k+2)) (blank : Fin (k+1))
    (t : ℕ) (c : Control m (k+2) × List Bool) (h : c.2 ≠ []) :
    (run δ blank t c).2 ≠ [] := by
  induction t generalizing c with
  | zero => exact h
  | succ t ih => exact ih _ (step_nonempty δ blank c h)

/-- In the second landing pass no terminal state can occur before its final
    bit. In particular `.ready` cannot occur prematurely in that phase. -/
theorem second_no_false_ready {m k : ℕ} (δ : Rule m (k+2)) (blank : Fin (k+1))
    (q q' : SourceState m) (a : Symbol k) (xs : List (Symbol k)) (j : ℕ)
    (hj : j < passTime xs) :
    (run δ blank j (.second (.writing ⟨q,q,false,.start⟩), frames (a::xs))).1 ≠ .ready q' := by
  have hn := copy_no_early q a xs j hj
  rw [second_project δ blank j _ _ (fun i hi => copy_no_early q a xs i (by omega))
    (by simp [Section2LeftBoundary.movingTerminal])]
  cases he : (combinedRun Section2LeftBoundary.copyRule j
      (.writing ⟨q,q,false,.start⟩, frames (a::xs))).1 with
  | writing st => simp [exitSecond]
  | finding r op st => simp [exitSecond]
  | shifting r st =>
    cases st with
    | done => simp [he, Section2LeftBoundary.movingTerminal] at hn
    | boundary out carry => simp [exitSecond]
    | data marked out carry i d => simp [exitSecond]

/-- Detection cannot signal restart: its matching bit starts the first pass. -/
theorem detecting_no_false_ready {m k : ℕ} (δ : Rule m (k+2)) (blank : Fin (k+1))
    (q q' : SourceState m) (s : Detect (k+2)) (w : List Bool) (t : ℕ)
    (hs : s ≠ .found)
    (h : ∀ j, j < t → (detectRun (rightEnd k) j (s,w)).1 ≠ .found) :
    (run δ blank t (.detecting q s,w)).1 ≠ .ready q' := by
  rw [detecting_prefix δ blank q t s w h hs]
  cases (detectRun (rightEnd k) t (s,w)).1 <;> simp [exitDetect]

/-- The first predecessor pass hands off to the second, never to restart. -/
theorem first_no_false_ready {m k : ℕ} (δ : Rule m (k+2)) (blank : Fin (k+1))
    (q q' : SourceState m) (a : Symbol k) (xs : List (Symbol k)) (j : ℕ)
    (hj : j ≤ passTime xs) :
    (run δ blank j (.first (.writing ⟨q,q,false,.start⟩), frames (a::xs))).1 ≠ .ready q' := by
  rw [first_project δ blank j _ _ (fun i hi => copy_no_early q a xs i (by omega))
    (by simp [Section2LeftBoundary.movingTerminal])]
  cases he : (combinedRun Section2LeftBoundary.copyRule j
      (.writing ⟨q,q,false,.start⟩, frames (a::xs))).1 with
  | writing st => simp [exitFirst]
  | finding r op st => simp [exitFirst]
  | shifting r st => cases st <;> simp [exitFirst]

theorem writing_no_false_ready {m k : ℕ} (δ : Rule m (k+2)) (blank : Fin (k+1))
    (q r : SourceState m) (a : Symbol k) (xs : List (Symbol k)) (j : ℕ)
    (hj : j ≤ (k+4) + xs.length*(k+4) + (k+4))
    (z : SourceState m) :
    (run δ blank j (.writing ⟨q,r,false,.start⟩, frames (a::xs))).1 ≠ .ready z := by
  have hn : ∀ i, i < j → (Section2StatefulWrites.run δ i
      (⟨q,r,false,.start⟩, frames (a::xs))).1.inner ≠ .done := by
    intro i hi
    have hp := (Section2StatefulWrites.run_project δ i
      (⟨q,r,false,.start⟩, frames (a::xs))).2
    have hh := Section2LeftBoundary.writer_transition_no_early_done (choose δ q) a xs i (by simpa [show k+2+2 = k+4 by omega] using (show i < (k+4) + xs.length*(k+4) + (k+4) by omega))
    intro he
    exact hh ((congrArg Prod.fst hp).symm.trans he)
  rw [writing_before δ blank j _ _ hn]
  simp

theorem growing_no_false_ready {m k : ℕ} (δ : Rule m (k+2)) (blank : Fin (k+1))
    (q z : SourceState m) (xs : List (Symbol k)) (j : ℕ)
    (hj : j ≤ (k+4) + xs.length*(k+4) + (k+4)) :
    (run δ blank j (.growing q .start, frames (rightEnd k::xs))).1 ≠ .ready z := by
  have hn : ∀ i, i < j → (Section2BinaryWrites.run (choose (rule .right blank) q) i
      (.start, frames (rightEnd k::xs))).1 ≠ .done := by
    intro i hi
    exact Section2LeftBoundary.writer_transition_no_early_done _ _ _ i (by simpa [show k+2+2 = k+4 by omega] using (show i < (k+4) + xs.length*(k+4) + (k+4) by omega))
  rw [growing_before δ blank q j _ _ hn]
  simp

end Section2RightRestart
