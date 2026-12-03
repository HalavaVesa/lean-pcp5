import Pcp5Lean.Section2Boundary

/-! A literal finite left-boundary crossing with bit-consuming phase handoffs. -/
namespace Section2LeftBoundary
open Section2BinaryDecoder Section2BinaryWrites Section2StatefulWrites
open Section2LeftShift Section2LeftComplete Section2Boundary

inductive Control (m n : ℕ) where
  | moving (s : Combined m n)
  | growing (q : SourceState m) (s : Section2BinaryWrites.State n)
  | landing (s : Combined m n)
  deriving DecidableEq, Fintype

def copyRule {m n : ℕ} : Rule m n := fun q a => (q, .one a)

def table {m k : ℕ} (δ : Rule m (k + 2)) (blank : Fin (k + 1))
    (s : Control m (k + 2)) (b : Bool) : Control m (k + 2) × List Bool :=
  match s with
  | .moving (.shifting q .done) =>
      let p := Section2BinaryWrites.table (choose (rule .left blank) q) .start b
      (.growing q p.1, p.2)
  | .moving s => let p := combinedTable δ s b; (.moving p.1, p.2)
  | .growing q .done =>
      let p := combinedTable copyRule (.writing ⟨q, q, false, .start⟩) b
      (.landing p.1, p.2)
  | .growing q s =>
      let p := Section2BinaryWrites.table (choose (rule .left blank) q) s b
      (.growing q p.1, p.2)
  | .landing s => let p := combinedTable copyRule s b; (.landing p.1, p.2)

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

/-- The final controller exactly follows the fixed circular left controller. -/
theorem landing_run {m k : ℕ} (δ : Rule m (k + 2)) (blank : Fin (k + 1))
    (t : ℕ) (s : Combined m (k + 2)) (w : List Bool) :
    run δ blank t (.landing s, w) =
      (.landing (combinedRun copyRule t (s,w)).1, (combinedRun copyRule t (s,w)).2) := by
  induction t generalizing s w with
  | zero => rfl
  | succ t ih =>
    cases w with
    | nil => simp [run, step, combinedRun, combinedStep, ih]
    | cons b tail => simp only [run, step, table, combinedRun, combinedStep]; exact ih _ _

/-- A done state is stable under the standalone left machine. -/
theorem moving_done_stable {m n : ℕ} (δ : Rule m n) (q : SourceState m)
    (w : List Bool) : (combinedStep δ (.shifting q .done, w)).1 = .shifting q .done := by
  cases w <;> simp [combinedStep, combinedTable, Section2LeftShift.table]


theorem moving_done_run {m n : ℕ} (δ : Rule m n) (q : SourceState m)
    (t : ℕ) (w : List Bool) :
    (combinedRun δ t (.shifting q .done, w)).1 = .shifting q .done := by
  induction t generalizing w with
  | zero => rfl
  | succ t ih =>
    cases w with
    | nil => simp [combinedRun, combinedStep, ih]
    | cons b tail => simp [combinedRun, combinedStep, combinedTable, Section2LeftShift.table, ih]

def movingTerminal {m n : ℕ} : Combined m n → Prop
  | .shifting _ .done => True
  | _ => False

/-- A nonterminal later state certifies that no earlier state was terminal,
    because the original circular controller keeps its done state forever. -/
theorem moving_no_earlier {m n : ℕ} (δ : Rule m n) (c : Combined m n × List Bool)
    (t j : ℕ) (hj : j ≤ t) (h : ¬ movingTerminal (combinedRun δ t c).1) :
    ¬ movingTerminal (combinedRun δ j c).1 := by
  intro he
  have eq := combinedRun_add δ j (t-j) c
  have htime : j + (t-j) = t := by omega
  rw [htime] at eq
  cases hs : (combinedRun δ j c).1 with
  | shifting q s =>
    cases s with
    | done =>
      have hp : combinedRun δ j c = (.shifting q .done, (combinedRun δ j c).2) := by
        exact Prod.ext hs rfl
      rw [hp] at eq
      have hq := congrArg Prod.fst eq
      rw [moving_done_run] at hq
      exact h (by rw [hq]; trivial)
    | boundary => simp [movingTerminal, hs] at he
    | data => simp [movingTerminal, hs] at he
  | writing => simp [movingTerminal, hs] at he
  | finding => simp [movingTerminal, hs] at he

theorem moving_run_before {m k : ℕ} (δ : Rule m (k+2)) (blank : Fin (k+1))
    (t : ℕ) (s : Combined m (k+2)) (w : List Bool)
    (h : ∀ j, j < t → ¬ movingTerminal (combinedRun δ j (s,w)).1) :
    run δ blank t (.moving s,w) =
      (.moving (combinedRun δ t (s,w)).1, (combinedRun δ t (s,w)).2) := by
  induction t generalizing s w with
  | zero => rfl
  | succ t ih =>
    have h0 := h 0 (by omega)
    have ht : ∀ j, j < t → ¬ movingTerminal
        (combinedRun δ j (combinedStep δ (s,w))).1 := by
      intro j hj
      exact h (j+1) (by omega)
    cases w with
    | nil =>
      simp only [run, step, combinedRun, combinedStep]
      exact ih s [] ht
    | cons b tail =>
      cases s with
      | writing st =>
        simp only [run, step, table, combinedRun, combinedStep]
        exact ih _ _ ht
      | finding q op st =>
        simp only [run, step, table, combinedRun, combinedStep]
        exact ih _ _ ht
      | shifting q st =>
        cases st with
        | done => simp [combinedRun, movingTerminal] at h0
        | boundary out carry =>
          simp only [run, step, table, combinedRun, combinedStep]
          exact ih _ _ ht
        | data marked out carry i d =>
          simp only [run, step, table, combinedRun, combinedStep]
          exact ih _ _ ht


/-- Within a frame the shift cannot finish before consuming its last bit. -/
theorem shift_frame_prefix {n : ℕ} (w tail : List Bool) (hw : w.length = n+2)
    (out carry : Fin (n+1)) (j : ℕ) (hj : j < n+2) :
    (Section2LeftShift.run j (.boundary out carry, w ++ tail)).1 ≠ .done := by
  cases j with
  | zero => simp [Section2LeftShift.run]
  | succ j =>
    cases w with
    | nil => simp at hw
    | cons b w =>
      have hwlen : w.length = n+1 := by simp at hw; omega
      have hjw : j ≤ w.length := by omega
      have hn : j ≤ n := by omega
      have hsplit : w = w.take j ++ w.drop j := (List.take_append_drop j w).symm
      have hh := Section2LeftShift.data_prefix (w.take j) (w.drop j ++ tail ++ [false])
        0 (by simp only [List.length_take]; omega) b out carry ((0, none) : Section2BinaryDecoder.Control n)
      have hl : (w.take j).length = j := by simp only [List.length_take]; omega
      simp only [hl] at hh
      simp only [zero_add, List.append_assoc] at hh
      have hz : (⟨0, by omega⟩ : Fin (n+2)) = 0 := rfl
      rw [hz] at hh
      simp only [Section2LeftShift.run, Section2LeftShift.step, Section2LeftShift.table,
        List.cons_append]
      rw [hsplit]; simp only [List.append_assoc]; rw [hh]
      simp

/-- The shift must traverse all ordinary frames and the marked frame before done. -/
theorem shift_frames_prefix {n : ℕ} (xs : List (Fin (n+1)))
    (a out carry : Fin (n+1)) (tail : List Bool) (j : ℕ) (hj : j < (xs.length+1)*(n+2)) :
    (Section2LeftShift.run j (.boundary out carry, frames xs ++ ((true :: code a) ++ tail))).1 ≠ .done := by
  induction xs generalizing out carry tail j with
  | nil =>
    have h := shift_frame_prefix (true :: code a) tail (by simp) out carry j (by simpa using hj)
    simpa [frames] using h
  | cons x xs ih =>
    by_cases hsmall : j < n+2
    · have h := shift_frame_prefix (frame x) (frames xs ++ ((true :: code a) ++ tail))
        (by simp) out carry j hsmall
      simpa [frames, List.append_assoc] using h
    · have he : j = (n+2) + (j-(n+2)) := by omega
      rw [he, Section2LeftShift.run_add]
      have hp := Section2LeftShift.frame_pass x out carry (frames xs ++ ((true :: code a) ++ tail))
      simp only [frames, List.flatMap_cons, List.append_assoc] at hp ⊢
      rw [hp]
      have htail := ih carry x (tail ++ frame out) (j-(n+2)) (by simp only [List.length_cons] at hj; nlinarith)
      simpa [frames, List.append_assoc] using htail
/-- The copying predecessor pass, transported into the crossing controller. -/
theorem moving_left {m k : ℕ} (δ : Rule m (k+2)) (blank : Fin (k+1))
    (q r q' : SourceState m) (a b : Symbol k) (xs : List (Symbol k))
    (h : δ q a = (q', .one b)) :
    let t := (k+4) + (xs.length+1)*(k+4) + (xs.length+1)*(k+4)
    run δ blank t (.moving (.writing ⟨q,r,false,.start⟩), frames (a::xs)) =
      (.moving (.shifting q' .done), frames (leftResult b xs)) := by
  dsimp only
  have hp := left_move δ q r q' a b xs h
  let c : Combined m (k+2) × List Bool := (.writing ⟨q,r,false,.start⟩, frames (a::xs))
  let pre := (k+4) + (xs.length+1)*(k+4)
  have hw := writer_handoff δ q r a (frames xs)
  simp only [h, choose] at hw
  have hs := scan_handoff δ q' a b xs
  have ht : xs.length*(k+4)+(k+4) = (xs.length+1)*(k+4) := by simp [Nat.add_mul]
  rw [ht] at hs
  have hpre : combinedRun δ pre c =
      (.shifting q' (.boundary ((Section2LeftScan.lastAfter none xs).getD b) b),
        frames xs ++ (true :: code a)) := by
    dsimp [pre, c]
    rw [combinedRun_add]
    change combinedRun δ _ (combinedRun δ _
      (.writing ⟨q,r,false,.start⟩, frame a ++ frames xs)) = _
    rw [hw, hs]
  have hn : ¬ movingTerminal (combinedRun δ pre c).1 := by rw [hpre]; simp [movingTerminal]
  have hpref : ∀ j, j ≤ pre → ¬ movingTerminal (combinedRun δ j c).1 := by
    intro j hj
    exact moving_no_earlier δ c pre j hj hn
  have hshift : ∀ j, j < (xs.length+1)*(k+4) →
      ¬ movingTerminal (combinedRun δ (pre+j) c).1 := by
    intro j hj
    rw [combinedRun_add, hpre, shifting_run]
    have hp := shift_frames_prefix xs a ((Section2LeftScan.lastAfter none xs).getD b) b [] j hj
    simp only [List.append_nil] at hp
    cases he : (Section2LeftShift.run j (.boundary ((Section2LeftScan.lastAfter none xs).getD b) b, frames xs ++ (true :: code a))).1 <;> simp_all [movingTerminal]
  rw [moving_run_before]
  · simpa [Nat.add_assoc] using congrArg (fun x => (Control.moving x.1, x.2)) hp
  · intro j hj
    by_cases hjp : j ≤ pre
    · exact hpref j hjp
    · have : j = pre + (j-pre) := by omega
      rw [this]
      exact hshift (j-pre) (by omega)

/-- No writer completion while the initial frame is still being decoded. -/
theorem mark_prefix_no_done {n : ℕ} (f : Fin (n+1) → Write n)
    (a : Fin (n+1)) (tail : List Bool) (j : ℕ) (hj : j < n+2) :
    (Section2BinaryWrites.run f j (.start, frame a ++ tail)).1 ≠ .done := by
  cases j with
  | zero => simp [Section2BinaryWrites.run]
  | succ j =>
    have hjw : j ≤ (code a).length := by simp; omega
    have hn : j ≤ n := by omega
    have hs : code a = (code a).take j ++ (code a).drop j := (List.take_append_drop j _).symm
    have hh := Section2BinaryWrites.scan_prefix f ((code a).take j)
      ((code a).drop j ++ tail ++ [true]) 0 (by simp only [List.length_take, code_length]; omega)
      ((0, none) : Section2BinaryDecoder.Control n)
    have hl : ((code a).take j).length = j := by simp only [List.length_take, code_length]; omega
    simp only [hl, zero_add, List.append_assoc] at hh
    have hz : (⟨0, by omega⟩ : Fin (n+2)) = 0 := rfl
    rw [hz] at hh
    simp only [Section2BinaryWrites.run, Section2BinaryWrites.step, Section2BinaryWrites.table,
      frame, List.cons_append]
    rw [hs]; simp only [List.append_assoc]; rw [hh]; simp

/-- Seeking across an ordinary frame cannot finish the write. -/
theorem seek_prefix_no_done {n : ℕ} (f : Fin (n+1) → Write n)
    (op : Write n) (a : Fin (n+1)) (tail : List Bool) (j : ℕ) (hj : j < n+2) :
    (Section2BinaryWrites.run f j (.seek op, frame a ++ tail)).1 ≠ .done := by
  cases j with
  | zero => simp [Section2BinaryWrites.run]
  | succ j =>
    have hjw : j ≤ (code a).length := by simp; omega
    have hn : j ≤ n := by omega
    have hs : code a = (code a).take j ++ (code a).drop j := (List.take_append_drop j _).symm
    have hh := Section2BinaryWrites.skip_prefix f ((code a).take j)
      ((code a).drop j ++ tail ++ [false]) op 0 (by simp only [List.length_take, code_length]; omega)
    have hl : ((code a).take j).length = j := by simp only [List.length_take, code_length]; omega
    simp only [hl, zero_add, List.append_assoc] at hh
    have hz : (⟨0, by omega⟩ : Fin (n+2)) = 0 := rfl
    rw [hz] at hh
    simp only [Section2BinaryWrites.run, Section2BinaryWrites.step, Section2BinaryWrites.table,
      frame, List.cons_append, Bool.false_eq_true, ↓reduceIte]
    rw [hs]; simp only [List.append_assoc]; rw [hh]; simp

/-- Even after seeing the mark, completion occurs only on its final data bit. -/
theorem write_prefix_no_done {n : ℕ} (f : Fin (n+1) → Write n)
    (op : Write n) (a : Fin (n+1)) (tail : List Bool) (j : ℕ) (hj : j < n+2) :
    (Section2BinaryWrites.run f j (.seek op, (true :: code a) ++ tail)).1 ≠ .done := by
  cases j with
  | zero => simp [Section2BinaryWrites.run]
  | succ j =>
    have hjw : j ≤ (code a).length := by simp; omega
    have hn : 1 + j ≤ n+1 := by omega
    have hs : code a = (code a).take j ++ (code a).drop j := (List.take_append_drop j _).symm
    have hh := Section2BinaryWrites.write_prefix f ((code a).take j)
      ((code a).drop j ++ tail ++ emit op 0) op 1 (by simp only [List.length_take, code_length]; omega)
    have hl : ((code a).take j).length = j := by simp only [List.length_take, code_length]; omega
    simp only [hl, List.append_assoc] at hh
    have hz : (⟨1, by omega⟩ : Fin (n+2)) = 1 := by
      apply Fin.ext; simp
    rw [hz] at hh
    simp only [Section2BinaryWrites.run, Section2BinaryWrites.step, Section2BinaryWrites.table,
      List.cons_append, ↓reduceIte]
    rw [hs]; simp only [List.append_assoc]; rw [hh]; simp

theorem seeking_frames_no_done {n : ℕ} (f : Fin (n+1) → Write n)
    (op : Write n) (xs : List (Fin (n+1))) (a : Fin (n+1)) (tail : List Bool)
    (j : ℕ) (hj : j < (xs.length+1)*(n+2)) :
    (Section2BinaryWrites.run f j (.seek op, frames xs ++ ((true :: code a) ++ tail))).1 ≠ .done := by
  induction xs generalizing tail j with
  | nil => simpa [frames] using write_prefix_no_done f op a tail j (by simpa using hj)
  | cons x xs ih =>
    by_cases hsmall : j < n+2
    · have h := seek_prefix_no_done f op x (frames xs ++ ((true :: code a) ++ tail)) j hsmall
      simpa [frames, List.append_assoc] using h
    · have he : j = (n+2)+(j-(n+2)) := by omega
      rw [he, Section2BinaryWrites.run_add]
      have hp := Section2BinaryWrites.seek_frame f x (frames xs ++ ((true :: code a) ++ tail)) op
      simp only [frames, List.flatMap_cons, List.append_assoc] at hp ⊢
      rw [hp]
      have hh := ih (tail ++ frame x) (j-(n+2)) (by simp only [List.length_cons] at hj; nlinarith)
      simpa [frames, List.append_assoc] using hh

theorem writer_transition_no_early_done {n : ℕ} (f : Fin (n+1) → Write n)
    (a : Fin (n+1)) (xs : List (Fin (n+1))) (j : ℕ)
    (hj : j < (n+2) + xs.length*(n+2) + (n+2)) :
    (Section2BinaryWrites.run f j (.start, frames (a::xs))).1 ≠ .done := by
  by_cases hsmall : j < n+2
  · have hh := mark_prefix_no_done f a (frames xs) j hsmall
    simpa [frames] using hh
  · have he : j = (n+2)+(j-(n+2)) := by omega
    rw [he, Section2BinaryWrites.run_add]
    have hp := Section2BinaryWrites.mark_and_decode f a (frames xs)
    simp only [frames, List.flatMap_cons] at hp ⊢
    rw [hp]
    have hh := seeking_frames_no_done f (f a) xs a [] (j-(n+2)) (by simp [Nat.add_mul]; omega)
    simpa [frames] using hh

theorem growing_run_before {m k : ℕ} (δ : Rule m (k+2)) (blank : Fin (k+1))
    (q : SourceState m) (t : ℕ) (s : Section2BinaryWrites.State (k+2)) (w : List Bool)
    (h : ∀ j, j < t → (Section2BinaryWrites.run (choose (rule .left blank) q) j (s,w)).1 ≠ .done) :
    run δ blank t (.growing q s,w) =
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

theorem growing_transition {m k : ℕ} (δ : Rule m (k+2)) (blank : Fin (k+1))
    (q : SourceState m) (a : Symbol k) (xs : List (Symbol k)) :
    let f := choose (rule (m := m) .left blank) q
    let t := (k+4) + xs.length*(k+4) + (k+4)
    run δ blank t (.growing q .start, frames (a::xs)) =
      (.growing q .done, frames (xs ++ written (f a))) := by
  dsimp only
  rw [growing_run_before]
  · have hp := Section2BinaryWrites.transition_framed (choose (rule (m := m) .left blank) q) a xs
    simpa [Nat.add_assoc] using congrArg (fun x => (Control.growing q x.1, x.2)) hp
  · intro j hj
    apply writer_transition_no_early_done
    simpa [Nat.add_assoc] using hj

/-- The phase switches consume the current bit and produce exactly the first
bit of the next controller; neither switch changes the queue for free. -/
theorem move_to_growth {m k : ℕ} (δ : Rule m (k+2)) (blank : Fin (k+1))
    (q : SourceState m) (b : Bool) (tail : List Bool) (t : ℕ) :
    run δ blank (t+1) (.moving (.shifting q .done), b::tail) =
      run δ blank (t+1) (.growing q .start, b::tail) := by
  simp [run, step, table]

theorem growth_to_landing {m k : ℕ} (δ : Rule m (k+2)) (blank : Fin (k+1))
    (q : SourceState m) (b : Bool) (tail : List Bool) (t : ℕ) :
    run δ blank (t+1) (.growing q .done, b::tail) =
      run δ blank (t+1) (.landing (.writing ⟨q,q,false,.start⟩), b::tail) := by
  simp [run, step, table]

/-- The crossing may perform any one-symbol source write and latch any next
state. The physical marker order, including a one-cell tape, is explicit. -/
theorem cross_left {m k : ℕ} (δ : Rule m (k+2))
    (blank a b : Fin (k+1)) (tail : List (Fin (k+1))) (q r q' : SourceState m)
    (h : δ q (cell a) = (q', .one (cell b))) :
    let xs := tail.map cell ++ [rightEnd k, leftEnd k]
    let moveTime := (k+4) + (xs.length+1)*(k+4) + (xs.length+1)*(k+4)
    let growTail := cell b :: tail.map cell ++ [rightEnd k]
    let growTime := (k+4) + growTail.length*(k+4) + (k+4)
    let landingTail := tail.map cell ++ [rightEnd k, leftEnd k, cell blank]
    let landingTime := (k+4) + (landingTail.length+1)*(k+4) + (landingTail.length+1)*(k+4)
    run δ blank (moveTime + growTime + landingTime)
      (.moving (.writing ⟨q,r,false,.start⟩),
        frames (cell a :: tail.map cell ++ [rightEnd k, leftEnd k])) =
      (.landing (.shifting q' .done),
        frames (cell blank :: cell b :: tail.map cell ++ [rightEnd k, leftEnd k])) := by
  dsimp only
  rw [run_add δ blank
    ((k+4) + ((tail.map cell ++ [rightEnd k, leftEnd k]).length+1)*(k+4) +
      ((tail.map cell ++ [rightEnd k, leftEnd k]).length+1)*(k+4) +
      ((k+4) + (cell b :: tail.map cell ++ [rightEnd k]).length*(k+4) + (k+4)))]
  rw [run_add δ blank
    ((k+4) + ((tail.map cell ++ [rightEnd k, leftEnd k]).length+1)*(k+4) +
      ((tail.map cell ++ [rightEnd k, leftEnd k]).length+1)*(k+4))]
  have hm := moving_left δ blank q r q' (cell a) (cell b)
    (tail.map cell ++ [rightEnd k, leftEnd k]) h
  simp [leftResult, List.getLast?_append] at hm
  simp only [List.length_append, List.length_map, List.length_cons, List.length_nil, List.cons_append] at hm ⊢
  rw [hm]
  have hg := growing_transition δ blank q' (leftEnd k) (cell b :: tail.map cell ++ [rightEnd k])
  simp only [choose, rule, ↓reduceIte, written] at hg
  have hgt : (k+4) + (cell b :: tail.map cell ++ [rightEnd k]).length*(k+4) + (k+4) =
      (((k+4) + (cell b :: tail.map cell ++ [rightEnd k]).length*(k+4) + (k+4))-1)+1 := by omega
  simp only [List.length_append, List.length_map, List.length_cons, List.length_nil, List.cons_append] at hg hgt
  rw [hgt] at hg ⊢
  have hin : frames (leftEnd k :: cell b :: (tail.map cell ++ [rightEnd k])) =
      false :: (code (leftEnd k) ++ frames (cell b :: (tail.map cell ++ [rightEnd k]))) := by
    simp [frames, frame]
  rw [hin] at hg ⊢
  rw [move_to_growth, ← hin]
  rw [← hin] at hg
  rw [hg]
  have hl := left_move (copyRule (m := m) (n := k+2)) q' q' q' (cell b) (cell b)
    (tail.map cell ++ [rightEnd k, leftEnd k, cell blank]) rfl
  simp [leftResult, List.getLast?_append] at hl
  have hlt : (k+4) + ((tail.map cell ++ [rightEnd k, leftEnd k, cell blank]).length+1)*(k+4) +
      ((tail.map cell ++ [rightEnd k, leftEnd k, cell blank]).length+1)*(k+4) =
      (((k+4) + ((tail.map cell ++ [rightEnd k, leftEnd k, cell blank]).length+1)*(k+4) +
      ((tail.map cell ++ [rightEnd k, leftEnd k, cell blank]).length+1)*(k+4))-1)+1 := by omega
  simp only [List.length_append, List.length_map, List.length_cons, List.length_nil] at hl hlt
  rw [hlt] at hl ⊢
  have hin2 : frames (cell b :: (tail.map cell ++ [rightEnd k, leftEnd k, cell blank])) =
      false :: (code (cell b) ++ frames (tail.map cell ++ [rightEnd k, leftEnd k, cell blank])) := by
    simp [frames, frame]
  simp only [List.append_assoc, List.cons_append, List.nil_append] at ⊢
  rw [hin2] at hl ⊢
  rw [growth_to_landing, ← hin2]
  rw [← hin2] at hl
  rw [landing_run, hl]

/-- The endpoint has exactly one more complete frame than the input. -/
theorem cross_left_growth_bits {k : ℕ} (blank a b : Fin (k + 1))
    (tail : List (Fin (k + 1))) :
    (frames (cell blank :: cell b :: tail.map cell ++ [rightEnd k, leftEnd k])).length =
      (frames (cell a :: tail.map cell ++ [rightEnd k, leftEnd k])).length + (k + 4) := by
  simp only [frames_length, List.length_append, List.length_cons, List.length_nil,
    List.length_map]
  ring

/-- Every row of the combined finite crossing table emits one or two bits. -/
theorem table_length {m k : ℕ} (δ : Rule m (k+2)) (blank : Fin (k+1))
    (s : Control m (k+2)) (b : Bool) :
    (table δ blank s b).2.length = 1 ∨ (table δ blank s b).2.length = 2 := by
  cases s with
  | moving s =>
    cases s with
    | writing st => simpa [table] using combined_table_length δ (.writing st) b
    | finding q op st => simpa [table] using combined_table_length δ (.finding q op st) b
    | shifting q st =>
      cases st with
      | done => simp [table, Section2BinaryWrites.table]
      | boundary out carry => simpa [table] using combined_table_length δ (.shifting q (.boundary out carry)) b
      | data marked out carry i dec =>
        simpa [table] using combined_table_length δ (.shifting q (.data marked out carry i dec)) b
  | growing q s =>
    cases s with
    | done =>
      simpa [table] using (combined_table_length (copyRule (m := m) (n := k+2)) (.writing ⟨q,q,false,.start⟩) b)
    | start | scan | seek | skip | write =>
      simpa [table] using Section2BinaryWrites.table_output_length (choose (rule .left blank) q) _ b
  | landing s => simpa [table] using combined_table_length (copyRule (m := m) (n := k+2)) s b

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

theorem cross_left_nonempty {m k : ℕ} (δ : Rule m (k+2))
    (blank a : Fin (k+1)) (tail : List (Fin (k+1))) (q r : SourceState m) (j : ℕ) :
    (run δ blank j (.moving (.writing ⟨q,r,false,.start⟩),
      frames (cell a :: tail.map cell ++ [rightEnd k, leftEnd k]))).2 ≠ [] := by
  apply run_nonempty
  simp [frames, frame]

#print axioms cross_left
#print axioms cross_left_nonempty
end Section2LeftBoundary
