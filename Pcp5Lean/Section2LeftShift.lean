import Pcp5Lean.Section2LeftScan

/-! Finite delayed-output pass for a fixed framed circle. -/
namespace Section2LeftShift
open Section2BinaryDecoder Section2BinaryWrites

inductive State (n : ℕ) where
  | boundary (out carry : Fin (n + 1))
  | data (marked : Bool) (out carry : Fin (n + 1))
      (i : Fin (n + 2)) (decoder : Control n)
  | done
  deriving DecidableEq, Fintype

/-- At each boundary, emit the delimiter of `out`.  During data, emit its
one-hot bits, decode the input, and advance the two-symbol pipeline. -/
def table {n : ℕ} (s : State n) (b : Bool) : State n × List Bool :=
  match s with
  | .boundary out carry => (.data b out carry 0 (0, none), [false])
  | .data marked out carry i d =>
      let d' := update d b
      let chunk := emit (.one out) (i + 1)
      if i.val = n then
        (if marked then .done else .boundary carry (d'.2.getD 0), chunk)
      else (.data marked out carry (i + 1) d', chunk)
  | .done => (.done, [b])

def step {n : ℕ} (c : State n × List Bool) : State n × List Bool :=
  match c.2 with
  | [] => c
  | b :: tail => ((table c.1 b).1, tail ++ (table c.1 b).2)

def run {n : ℕ} : ℕ → State n × List Bool → State n × List Bool
  | 0, c => c
  | k + 1, c => run k (step c)

theorem run_add {n : ℕ} (k l : ℕ) (c : State n × List Bool) :
    run (k + l) c = run l (run k c) := by
  induction k generalizing c with
  | zero => simp [run]
  | succ k ih => simp only [Nat.succ_add, run, ih]

theorem data_prefix {n : ℕ} (w tail : List Bool) (j : ℕ)
    (h : j + w.length ≤ n) (marked : Bool) (out carry : Fin (n + 1))
    (d : Control n) :
    run w.length (.data marked out carry ⟨j, by omega⟩ d, w ++ tail) =
      (.data marked out carry ⟨j + w.length, by omega⟩ (w.foldl update d),
       tail ++ emitted (.one out) (j + 1) w.length) := by
  induction w generalizing j d tail with
  | nil => simp [run, emitted]
  | cons b w ih =>
    have hj : j ≠ n := by simp only [List.length_cons] at h; omega
    simp only [List.length_cons, List.cons_append, run, step, table, hj, ↓reduceIte]
    have hi : (⟨j, by omega⟩ : Fin (n + 2)) + 1 = ⟨j + 1, by omega⟩ := by
      apply Fin.ext
      simp only [Fin.val_add, Fin.val_one]
      rw [Nat.mod_eq_of_lt (by omega)]
    have hf : (⟨j, by omega⟩ : Fin (n + 2)) + 1 = Fin.ofNat (n + 2) (j + 1) := by
      rw [hi]
      apply Fin.ext
      simp [Fin.ofNat, Nat.mod_eq_of_lt (by omega : j + 1 < n + 2)]
    rw [hi, ← hi, hf, List.append_assoc]
    rw [← hf, hi, ih]
    · have hfin : (⟨j + 1, by omega⟩ : Fin (n + 2)) = Fin.ofNat (n + 2) (j + 1) := by
        apply Fin.ext
        simp [Fin.ofNat, Nat.mod_eq_of_lt (by omega : j + 1 < n + 2)]
      simp [List.foldl_cons, emitted_shift, List.append_assoc, hfin, Nat.add_comm,
        Nat.add_left_comm]
    · simp only [List.length_cons] at h
      omega

theorem data_full {n : ℕ} (w tail : List Bool) (h : w.length = n + 1)
    (marked : Bool) (out carry : Fin (n + 1)) (d : Control n) :
    run (n + 1) (.data marked out carry 0 d, w ++ tail) =
      (if marked then .done else .boundary carry ((w.foldl update d).2.getD 0),
       tail ++ emitted (.one out) 1 (n + 1)) := by
  induction w using List.reverseRecOn with
  | nil => simp at h
  | append_singleton p b ih =>
    have hp : p.length = n := by simp at h; omega
    have hs := data_prefix p (b :: tail) 0 (by simp [hp]) marked out carry d
    simp only [zero_add, hp] at hs
    have ha : n + 1 = p.length + 1 := by omega
    conv_lhs => rw [ha, run_add]
    rw [show (p ++ [b]) ++ tail = p ++ (b :: tail) by simp [List.append_assoc]]
    rw [hp]
    have hz : (⟨0, by omega⟩ : Fin (n + 2)) = 0 := rfl
    rw [hz] at hs
    rw [hs]
    have hf : (⟨n, by omega⟩ : Fin (n + 2)) + 1 = Fin.ofNat (n + 2) (1 + n) := by
      apply Fin.ext
      simp only [Fin.val_add, Fin.val_one, Fin.val_ofNat]
      simp [Nat.mod_eq_of_lt (by omega : n + 1 < n + 2), Nat.add_comm]
    simp only [run, step, List.cons_append, table, List.foldl_append, List.foldl_cons, List.foldl_nil,
      emitted_succ, hf, List.append_assoc, ↓reduceIte]

private theorem code_fold {n : ℕ} (a : Fin (n + 1)) :
    (code a).foldl update ((0, none) : Control n) = (0, some a) := by
  have hd := decode_block a []
  have hp := Section2BinaryDecoder.run_prefix (code a) [] ((0, none) : Control n)
  rw [code_length] at hp
  rw [hp] at hd
  exact congrArg Prod.fst hd

theorem emitted_data {n : ℕ} (out : Fin (n + 1)) :
    emitted (.one out) 1 (n + 1) = code out := by
  have h := emitted_exact (.one out)
  rw [show n + 2 = (n + 1) + 1 by omega, emitted_shift] at h
  simpa [emit, output, frame] using h

theorem frame_pass {n : ℕ} (a out carry : Fin (n + 1)) (tail : List Bool) :
    run (n + 2) (.boundary out carry, frame a ++ tail) =
      (.boundary carry a, tail ++ frame out) := by
  have h := data_full (code a) (tail ++ [false]) (code_length a) false out carry
    ((0, none) : Control n)
  rw [code_fold, emitted_data] at h
  simpa [frame, run, step, table, List.append_assoc] using h

theorem marked_pass {n : ℕ} (a out carry : Fin (n + 1)) (tail : List Bool) :
    run (n + 2) (.boundary out carry, (true :: code a) ++ tail) =
      (.done, tail ++ frame out) := by
  have h := data_full (code a) (tail ++ [false]) (code_length a) true out carry
    ((0, none) : Control n)
  rw [emitted_data] at h
  simpa [frame, run, step, table, List.append_assoc] using h

/-- Pipeline output for a sequence of ordinary frames. -/
def pipeline {n : ℕ} (out carry : Fin (n + 1)) :
    List (Fin (n + 1)) → List (Fin (n + 1)) × Fin (n + 1) × Fin (n + 1)
  | [] => ([], out, carry)
  | a :: xs => let r := pipeline carry a xs; (out :: r.1, r.2.1, r.2.2)

theorem frames_pass {n : ℕ} (xs : List (Fin (n + 1)))
    (out carry : Fin (n + 1)) (tail : List Bool) :
    run (xs.length * (n + 2)) (.boundary out carry, frames xs ++ tail) =
      (.boundary (pipeline out carry xs).2.1 (pipeline out carry xs).2.2,
       tail ++ frames (pipeline out carry xs).1) := by
  induction xs generalizing out carry tail with
  | nil => simp [pipeline, frames, run]
  | cons a xs ih =>
    have ht : (xs.length + 1) * (n + 2) = (n + 2) + xs.length * (n + 2) := by
      simp [Nat.add_mul, Nat.add_comm]
    simp only [List.length_cons, ht, frames, List.flatMap_cons, pipeline]
    rw [run_add (n + 2), List.append_assoc, frame_pass, List.append_assoc]
    change run _ (.boundary carry a, frames xs ++ (tail ++ frame out)) = _
    rw [ih]
    simp [frames, List.append_assoc]

/-- For at least two ordinary frames, the pipeline emits the previous frame,
then the earlier input frames, and retains the final two inputs. -/
theorem pipeline_two {n : ℕ} (out carry x y : Fin (n + 1))
    (xs : List (Fin (n + 1))) :
    pipeline out carry (xs ++ [x, y]) = (out :: carry :: xs, x, y) := by
  induction xs generalizing out carry with
  | nil => rfl
  | cons z xs ih =>
    simp only [List.cons_append, pipeline]
    rw [ih]

/-- Delay two frames, with a predecessor already known. The physical output
starts with that predecessor, the written cell, and the unchanged interior. -/
theorem shift_left_many {n : ℕ} (a b x p : Fin (n + 1))
    (xs : List (Fin (n + 1))) :
    run (((xs ++ [x, p]).length + 1) * (n + 2))
      (.boundary p b, frames (xs ++ [x, p]) ++ (true :: code a)) =
      (.done, frames (p :: b :: xs ++ [x])) := by
  have h := frames_pass (xs ++ [x, p]) p b (true :: code a)
  rw [pipeline_two] at h
  have hc : ((xs ++ [x, p]).length + 1) * (n + 2) =
      (xs ++ [x, p]).length * (n + 2) + (n + 2) := by
    simp [Nat.add_mul]
  rw [hc, run_add, h]
  have hm := marked_pass a x p (frames (p :: b :: xs))
  simpa [frames, List.flatMap_append, List.append_assoc] using hm

theorem shift_left_two {n : ℕ} (a b p : Fin (n + 1)) :
    run (2 * (n + 2)) (.boundary p b, frame p ++ (true :: code a)) =
      (.done, frames [p, b]) := by
  have h := frames_pass [p] p b (true :: code a)
  simp only [pipeline, List.length_singleton, one_mul] at h
  have ht : 2 * (n + 2) = (n + 2) + (n + 2) := by omega
  rw [ht, run_add]
  have h' : run (n + 2) (.boundary p b, frame p ++ (true :: code a)) =
      (.boundary b p, (true :: code a) ++ frame p) := by
    simpa [frames] using h
  rw [h']
  simpa [frames, frame, List.append_assoc] using marked_pass a b p (frames [p])

theorem shift_left_one {n : ℕ} (a b : Fin (n + 1)) :
    run (n + 2) (.boundary b b, true :: code a) = (.done, frames [b]) := by
  simpa [frames] using marked_pass a b b []

theorem step_nonempty {n : ℕ} (c : State n × List Bool) (h : c.2 ≠ []) :
    (step c).2 ≠ [] := by
  rcases c with ⟨s, w⟩
  cases w with
  | nil => simp at h
  | cons b w =>
    cases s with
    | boundary out carry => simp [step, table]
    | done => simp [step, table]
    | data marked out carry i d =>
      simp only [step, table]
      split <;> simp [emit]

theorem run_nonempty {n : ℕ} (k : ℕ) (c : State n × List Bool) (h : c.2 ≠ []) :
    (run k c).2 ≠ [] := by
  induction k generalizing c with
  | zero => exact h
  | succ k ih => exact ih _ (step_nonempty c h)

/-- Single executable controller: marking/decoding, a predecessor scan, and
then the delayed shift. The stored next state and write are finite. -/
inductive Combined (m n : ℕ) where
  | writing (s : Section2StatefulWrites.State m n)
  | finding (q : Section2StatefulWrites.SourceState m) (w : Write n)
      (s : Section2LeftScan.State n)
  | shifting (q : Section2StatefulWrites.SourceState m) (s : State n)
  deriving DecidableEq, Fintype

def combinedTable {m n : ℕ} (δ : Section2StatefulWrites.Rule m n)
    (s : Combined m n) (b : Bool) : Combined m n × List Bool :=
  match s with
  | .writing st =>
      let p := Section2StatefulWrites.step δ (st, [b])
      match p.1.inner with
      | .seek w => (.finding p.1.next w (.seek none), p.2)
      | _ => (.writing p.1, p.2)
  | .finding q w st =>
      match Section2LeftScan.table st b with
      | .done last =>
        let written := match w with | .one a => a | .two a _ => a
        let pred := last.getD written
        (.shifting q (.boundary pred written), [b])
      | t => (.finding q w t, [b])
  | .shifting q st => let p := table st b; (.shifting q p.1, p.2)

def combinedStep {m n : ℕ} (δ : Section2StatefulWrites.Rule m n)
    (c : Combined m n × List Bool) : Combined m n × List Bool :=
  match c.2 with
  | [] => c
  | b :: tail => let p := combinedTable δ c.1 b; (p.1, tail ++ p.2)

def combinedRun {m n : ℕ} (δ : Section2StatefulWrites.Rule m n) :
    ℕ → Combined m n × List Bool → Combined m n × List Bool
  | 0, c => c
  | k + 1, c => combinedRun δ k (combinedStep δ c)

theorem combinedRun_add {m n : ℕ} (δ : Section2StatefulWrites.Rule m n)
    (k l : ℕ) (c : Combined m n × List Bool) :
    combinedRun δ (k + l) c = combinedRun δ l (combinedRun δ k c) := by
  induction k generalizing c with
  | zero => simp [combinedRun]
  | succ k ih => simp only [Nat.succ_add, combinedRun, ih]

/-- Until a complete marked frame is consumed, the finding phase projects to
the standalone copy-and-decode scan. -/
theorem finding_prefix {m n : ℕ} (δ : Section2StatefulWrites.Rule m n)
    (k : ℕ) (q : Section2StatefulWrites.SourceState m) (w : Write n)
    (s : Section2LeftScan.State n) (t : List Bool)
    (h : ∀ j, j ≤ k → ∃ st, (Section2LeftScan.run j (s, t)).1 = .seek st ∨
      ∃ marked last i d, (Section2LeftScan.run j (s, t)).1 = .data marked last i d) :
    combinedRun δ k (.finding q w s, t) =
      (.finding q w (Section2LeftScan.run k (s, t)).1,
        (Section2LeftScan.run k (s, t)).2) := by
  induction k generalizing s t with
  | zero => rfl
  | succ k ih =>
    have h0 := h 0 (by omega)
    have ht : ∀ j, j ≤ k → ∃ st, (Section2LeftScan.run j (Section2LeftScan.step (s,t))).1 = .seek st ∨
        ∃ marked last i d, (Section2LeftScan.run j (Section2LeftScan.step (s,t))).1 = .data marked last i d := by
      intro j hj
      exact h (j + 1) (by omega)
    cases t with
    | nil =>
      simp only [combinedRun, combinedStep, Section2LeftScan.run, Section2LeftScan.step]
      exact ih s [] ht
    | cons bit tail =>
      have h1 := h 1 (by omega)
      simp only [Section2LeftScan.run, Section2LeftScan.step] at h1
      simp only [combinedRun, combinedStep, combinedTable, Section2LeftScan.run,
        Section2LeftScan.step]
      cases he : Section2LeftScan.table s bit with
      | seek last => simp only; exact ih _ _ (by simpa [Section2LeftScan.step, he] using ht)
      | data marked last i d => simp only; exact ih _ _ (by simpa [Section2LeftScan.step, he] using ht)
      | done last =>
        simp only [he] at h1
        rcases h1 with ⟨st, hh | ⟨marked, last', i, d, hh⟩⟩ <;> cases hh

/-- The delayed-output phase of the combined machine is exactly the standalone
legal bit machine, including malformed inputs. -/
theorem shifting_run {m n : ℕ} (δ : Section2StatefulWrites.Rule m n)
    (k : ℕ) (q : Section2StatefulWrites.SourceState m) (s : State n) (w : List Bool) :
    combinedRun δ k (.shifting q s, w) = (.shifting q (run k (s, w)).1, (run k (s, w)).2) := by
  induction k generalizing s w with
  | zero => rfl
  | succ k ih =>
    cases w with
    | nil => simp [combinedRun, combinedStep, run, step, ih]
    | cons b tail =>
      simp only [combinedRun, combinedStep, combinedTable, run, step]
      exact ih _ _

theorem combined_table_length {m n : ℕ} (δ : Section2StatefulWrites.Rule m n)
    (s : Combined m n) (b : Bool) :
    (combinedTable δ s b).2.length = 1 ∨ (combinedTable δ s b).2.length = 2 := by
  cases s with
  | writing st =>
    have h := Section2BinaryWrites.table_output_length
      (Section2StatefulWrites.choose δ st.old) st.inner b
    simp only [combinedTable, Section2StatefulWrites.step, List.nil_append]
    split <;> simpa using h
  | finding q w st =>
    simp only [combinedTable]
    split <;> simp
  | shifting q st =>
    cases st with
    | boundary out carry => simp [combinedTable, table]
    | done => simp [combinedTable, table]
    | data marked out carry i d =>
      simp only [combinedTable, table]
      split <;> simp [emit]

theorem combined_step_nonempty {m n : ℕ} (δ : Section2StatefulWrites.Rule m n)
    (c : Combined m n × List Bool) (h : c.2 ≠ []) : (combinedStep δ c).2 ≠ [] := by
  rcases c with ⟨s, w⟩
  cases w with
  | nil => simp at h
  | cons b tail =>
    simp only [combinedStep]
    intro he
    have hl := congrArg List.length he
    have ho := combined_table_length δ s b
    simp only [List.length_append, List.length_nil] at hl
    omega

theorem combined_run_nonempty {m n : ℕ} (δ : Section2StatefulWrites.Rule m n)
    (k : ℕ) (c : Combined m n × List Bool) (h : c.2 ≠ []) :
    (combinedRun δ k c).2 ≠ [] := by
  induction k generalizing c with
  | zero => exact h
  | succ k ih => exact ih _ (combined_step_nonempty δ c h)

theorem combined_shift_one {m n : ℕ} (δ : Section2StatefulWrites.Rule m n)
    (q : Section2StatefulWrites.SourceState m) (a b : Fin (n + 1)) :
    combinedRun δ (n + 2) (.shifting q (.boundary b b), true :: code a) =
      (.shifting q .done, frames [b]) := by
  rw [shifting_run, shift_left_one]

theorem combined_shift_two {m n : ℕ} (δ : Section2StatefulWrites.Rule m n)
    (q : Section2StatefulWrites.SourceState m) (a b p : Fin (n + 1)) :
    combinedRun δ (2 * (n + 2))
      (.shifting q (.boundary p b), frame p ++ (true :: code a)) =
      (.shifting q .done, frames [p, b]) := by
  rw [shifting_run, shift_left_two]

theorem combined_shift_many {m n : ℕ} (δ : Section2StatefulWrites.Rule m n)
    (q : Section2StatefulWrites.SourceState m) (a b x p : Fin (n + 1))
    (xs : List (Fin (n + 1))) :
    combinedRun δ (((xs ++ [x, p]).length + 1) * (n + 2))
      (.shifting q (.boundary p b), frames (xs ++ [x, p]) ++ (true :: code a)) =
      (.shifting q .done, frames (p :: b :: xs ++ [x])) := by
  rw [shifting_run, shift_left_many]

#print axioms shift_left_many
#print axioms frame_pass
#print axioms marked_pass
end Section2LeftShift
