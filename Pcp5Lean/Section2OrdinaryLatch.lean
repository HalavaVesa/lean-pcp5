import Pcp5Lean.Section2StatefulWrites

/-! A real bit-consuming writer that latches the complete ordinary TM rule row. -/
namespace Section2OrdinaryLatch
open Section2BinaryDecoder Section2BinaryWrites Section2StatefulWrites

/-- `false` denotes left and `true` denotes right. -/
abbrev Direction := Bool

/-- An ordinary source rule writes exactly one finite-alphabet symbol. -/
structure Action (m n : ℕ) where
  next : SourceState m
  write : Fin (n+1)
  dir : Direction
  deriving DecidableEq, Fintype

abbrev Rule (m n : ℕ) := SourceState m → Fin (n+1) → Action m n

def writerRule {m n : ℕ} (δ : Rule m n) : Section2StatefulWrites.Rule m n :=
  fun q a => ((δ q a).next, .one (δ q a).write)

/-- The whole selected row is retained in finite control, including the write
and direction after the underlying writer has reached `.done`. -/
structure State (m n : ℕ) where
  writer : Section2StatefulWrites.State m n
  action : Action m n
  deriving DecidableEq, Fintype

def step {m n : ℕ} (δ : Rule m n) (c : State m n × List Bool) : State m n × List Bool :=
  match c.2 with
  | [] => c
  | b :: tail =>
    let s := c.1.writer
    let fire := match s.inner with
      | .scan i _ => !s.locked && (i.val == n)
      | _ => false
    let action := match s.inner with
      | .scan _ d => if fire then δ s.old ((update d b).2.getD 0) else c.1.action
      | _ => c.1.action
    let p := Section2StatefulWrites.step (writerRule δ) (s, b :: tail)
    (⟨p.1, action⟩, p.2)

def run {m n : ℕ} (δ : Rule m n) : ℕ → State m n × List Bool → State m n × List Bool
  | 0, c => c
  | t+1, c => run δ t (step δ c)

theorem run_add {m n : ℕ} (δ : Rule m n) (t u : ℕ) (c) :
    run δ (t+u) c = run δ u (run δ t c) := by
  induction t generalizing c with
  | zero => simp [run]
  | succ t ih => simp only [Nat.succ_add, run, ih]

theorem step_project {m n : ℕ} (δ : Rule m n) (c : State m n × List Bool) :
    ((step δ c).1.writer, (step δ c).2) =
      Section2StatefulWrites.step (writerRule δ) (c.1.writer, c.2) := by
  rcases c with ⟨s,w⟩
  cases w <;> rfl

theorem run_project {m n : ℕ} (δ : Rule m n) (t : ℕ) (c : State m n × List Bool) :
    ((run δ t c).1.writer, (run δ t c).2) =
      Section2StatefulWrites.run (writerRule δ) t (c.1.writer, c.2) := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih =>
    simp only [run, Section2StatefulWrites.run]
    rw [ih, step_project]

/-- Before the final data bit no latch is changed. -/
theorem scan_prefix {m n : ℕ} (δ : Rule m n)
    (w tail : List Bool) (j : ℕ) (h : j + w.length ≤ n)
    (q r : SourceState m) (act : Action m n) (s : Control n) :
    run δ w.length (⟨⟨q,r,false,.scan ⟨j, by omega⟩ s⟩,act⟩, w ++ tail) =
      (⟨⟨q,r,false,.scan ⟨j+w.length, by omega⟩ (w.foldl update s)⟩,act⟩, tail ++ w) := by
  induction w generalizing j s tail with
  | nil => simp [run]
  | cons b w ih =>
    have hj : j ≠ n := by simp only [List.length_cons] at h; omega
    simp only [List.length_cons, List.cons_append, run, step, hj, ↓reduceIte,
      Section2StatefulWrites.step, Section2BinaryWrites.table]
    simp only [Bool.not_false, Bool.true_and, Bool.false_or, beq_iff_eq, hj, ↓reduceIte]
    have hb : (j == n) = false := by simp [hj]
    rw [hb]
    have hi : (⟨j, by omega⟩ : Fin (n+2)) + 1 = ⟨j+1, by omega⟩ := by
      apply Fin.ext
      simp only [Fin.val_add, Fin.val_one]
      rw [Nat.mod_eq_of_lt (by omega)]
    rw [hi, List.append_assoc, ih]
    · simp [List.foldl_cons, List.append_assoc, Nat.add_comm, Nat.add_left_comm]
    · simp only [List.length_cons] at h; omega

theorem scan_full {m n : ℕ} (δ : Rule m n)
    (w tail : List Bool) (h : w.length = n+1) (q r : SourceState m)
    (act : Action m n) (s : Control n) :
    run δ (n+1) (⟨⟨q,r,false,.scan 0 s⟩,act⟩, w ++ tail) =
      (⟨⟨q,(δ q ((w.foldl update s).2.getD 0)).next,true,
        .seek (.one (δ q ((w.foldl update s).2.getD 0)).write)⟩,
        δ q ((w.foldl update s).2.getD 0)⟩, tail ++ w) := by
  induction w using List.reverseRecOn with
  | nil => simp at h
  | append_singleton p b ih =>
    have hp : p.length = n := by simp at h; omega
    have hs := scan_prefix δ p (b::tail) 0 (by simp [hp]) q r act s
    simp only [zero_add, hp] at hs
    have ha : n+1 = p.length+1 := by omega
    conv_lhs => rw [ha, run_add]
    rw [show (p ++ [b]) ++ tail = p ++ (b::tail) by simp [List.append_assoc]]
    rw [hp]
    have hz : (⟨0, by omega⟩ : Fin (n+2)) = 0 := rfl
    rw [hz] at hs
    rw [hs]
    simp [run, step, Section2StatefulWrites.step, Section2BinaryWrites.table,
      writerRule, choose, List.foldl_append, List.append_assoc]

theorem mark_and_decode {m n : ℕ} (δ : Rule m n) (q r : SourceState m)
    (act : Action m n) (a : Fin (n+1)) (tail : List Bool) :
    run δ (n+2) (⟨⟨q,r,false,.start⟩,act⟩, frame a ++ tail) =
      (⟨⟨q,(δ q a).next,true,.seek (.one (δ q a).write)⟩,δ q a⟩,
        tail ++ (true :: code a)) := by
  have hs := scan_full δ (code a) (tail ++ [true]) (code_length a) q r act
    ((0, none) : Control n)
  have hd := decode_block a []
  have hp := Section2BinaryDecoder.run_prefix (code a) [] ((0, none) : Control n)
  rw [code_length] at hp
  rw [hp] at hd
  have hc : (code a).foldl update ((0, none) : Control n) = (0, some a) := congrArg Prod.fst hd
  rw [hc] at hs
  have ht : n+2 = (n+1)+1 := by omega
  rw [ht, run]
  simp only [frame, List.cons_append, step, Section2StatefulWrites.step,
    Section2BinaryWrites.table, Bool.or_false]
  rw [List.append_assoc]
  simpa only [List.append_assoc, List.singleton_append, Option.getD_some] using hs

theorem step_locked {m n : ℕ} (δ : Rule m n) (c : State m n × List Bool)
    (h : c.1.writer.locked = true) :
    (step δ c).1.writer.locked = true ∧ (step δ c).1.action = c.1.action := by
  have hw := Section2StatefulWrites.step_locked (writerRule δ) (c.1.writer, c.2) h
  have hp := congrArg Prod.fst (step_project δ c)
  constructor
  · change (step δ c).1.writer = _ at hp
    rw [hp]; exact hw.1
  · rcases c with ⟨⟨⟨q,r,locked,s⟩,act⟩,w⟩
    cases locked <;> simp_all [step]
    cases w with
    | nil => rfl
    | cons b w => cases s <;> simp [step]

theorem run_locked {m n : ℕ} (δ : Rule m n) (t : ℕ) (c : State m n × List Bool)
    (h : c.1.writer.locked = true) :
    (run δ t c).1.writer.locked = true ∧ (run δ t c).1.action = c.1.action := by
  induction t generalizing c with
  | zero => exact ⟨h,rfl⟩
  | succ t ih =>
    simp only [run]
    have hs := step_locked δ c h
    have ht := ih (step δ c) hs.1
    exact ⟨ht.1, ht.2.trans hs.2⟩

/-- Exact real writer execution: all three fields of the selected row survive
until the write has completed, and the queue is in the right-neighbor order. -/
theorem transition {m n : ℕ} (δ : Rule m n) (q r : SourceState m)
    (act : Action m n) (a : Fin (n+1)) (xs : List (Fin (n+1))) :
    run δ ((n+2) + xs.length*(n+2) + (n+2))
      (⟨⟨q,r,false,.start⟩,act⟩, frames (a::xs)) =
      (⟨⟨q,(δ q a).next,true,.done⟩,δ q a⟩,
        frames (xs ++ [(δ q a).write])) := by
  let t := xs.length*(n+2) + (n+2)
  let c : State m n × List Bool :=
    (⟨⟨q,(δ q a).next,true,.seek (.one (δ q a).write)⟩,δ q a⟩,
      frames xs ++ (true :: code a))
  have hd : run δ (n+2) (⟨⟨q,r,false,.start⟩,act⟩, frames (a::xs)) = c := by
    simpa [frames, c] using mark_and_decode δ q r act a (frames xs)
  have hp := run_project δ t c
  have hl := run_locked δ t c (by simp [c])
  have hw := Section2StatefulWrites.transition (writerRule δ) q r a xs
  rw [show (n+2) + xs.length*(n+2) + (n+2) = (n+2) + t by simp [t, Nat.add_assoc],
    Section2StatefulWrites.run_add] at hw
  change Section2StatefulWrites.run (writerRule δ) t
    (Section2StatefulWrites.run (writerRule δ) (n+2)
      (⟨q,r,false,.start⟩, frame a ++ frames xs)) = _ at hw
  rw [Section2StatefulWrites.mark_and_decode] at hw
  simp only [writerRule, choose, written] at hw
  change ((run δ t c).1.writer, (run δ t c).2) = _ at hp
  rw [hw] at hp
  have he : run δ t c = (⟨⟨q,(δ q a).next,true,.done⟩,δ q a⟩,
      frames (xs ++ [(δ q a).write])) := by
    rcases h : run δ t c with ⟨⟨wr, ac⟩, tape⟩
    simp only [h, Prod.mk.injEq] at hp hl
    rcases hp with ⟨rfl,rfl⟩
    simp only [c] at hl
    cases hl.2
    rfl
  rw [show (n+2) + xs.length*(n+2) + (n+2) = (n+2) + t by simp [t, Nat.add_assoc],
    run_add, hd, he]

theorem run_nonempty {m n : ℕ} (δ : Rule m n) (t : ℕ) (c : State m n × List Bool)
    (h : c.2 ≠ []) : (run δ t c).2 ≠ [] := by
  have hp := congrArg Prod.snd (run_project δ t c)
  have hn := Section2StatefulWrites.run_nonempty (writerRule δ) t (c.1.writer,c.2) h
  exact fun he => hn (hp.symm.trans he)

end Section2OrdinaryLatch
