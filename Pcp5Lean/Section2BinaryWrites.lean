import Pcp5Lean.Section2BinaryDecoder

/-! Executable framed binary clockwise writes. -/
namespace Section2BinaryWrites
open Section2BinaryDecoder

inductive Write (n : ℕ) where
  | one (a : Fin (n + 1))
  | two (a b : Fin (n + 1))
  deriving DecidableEq, Fintype

def frame {n : ℕ} (a : Fin (n + 1)) : List Bool := false :: code a

def output {n : ℕ} : Write n → List Bool
  | .one a => frame a
  | .two a b => frame a ++ frame b

def emit {n : ℕ} (w : Write n) (i : Fin (n + 2)) : List Bool :=
  match w with
  | .one _ => [(output w).getD i.val false]
  | .two _ _ => [(output w).getD (2 * i.val) false,
                   (output w).getD (2 * i.val + 1) false]

inductive State (n : ℕ) where
  | start
  | scan (i : Fin (n + 2)) (s : Control n)
  | seek (w : Write n)
  | skip (w : Write n) (i : Fin (n + 2))
  | write (w : Write n) (i : Fin (n + 2))
  | done
  deriving DecidableEq, Fintype

/-- Total table. Every row writes one or two bits; malformed inputs are total. -/
def table {n : ℕ} (choose : Fin (n + 1) → Write n) (q : State n) (b : Bool) :
    State n × List Bool :=
  match q with
  | .start => (.scan 0 (0, none), [true])
  | .scan i s =>
      let s' := update s b
      if i.val = n then
        (.seek (choose (s'.2.getD 0)), [b])
      else (.scan (i + 1) s', [b])
  | .seek w =>
      if b then (.write w 1, emit w 0) else (.skip w 0, [b])
  | .skip w i =>
      if i.val = n then (.seek w, [b]) else (.skip w (i + 1), [b])
  | .write w i =>
      if i.val = n + 1 then (.done, emit w i) else (.write w (i + 1), emit w i)
  | .done => (.scan 0 (0, none), [true])

def step {n : ℕ} (choose : Fin (n + 1) → Write n)
    (c : State n × List Bool) : State n × List Bool :=
  match c.2 with
  | [] => c
  | b :: tail => ((table choose c.1 b).1, tail ++ (table choose c.1 b).2)

def run {n : ℕ} (choose : Fin (n + 1) → Write n) :
    ℕ → State n × List Bool → State n × List Bool
  | 0, c => c
  | k + 1, c => run choose k (step choose c)

theorem run_add {n : ℕ} (choose : Fin (n + 1) → Write n) (k l : ℕ) (c) :
    run choose (k + l) c = run choose l (run choose k c) := by
  induction k generalizing c with
  | zero => simp [run]
  | succ k ih => simp only [Nat.succ_add, run, ih]

@[simp] theorem frame_length {n : ℕ} (a : Fin (n + 1)) : (frame a).length = n + 2 := by
  simp [frame]

/-- A non-final scan segment copies bits and accumulates the decoder control. -/
theorem scan_prefix {n : ℕ} (choose : Fin (n + 1) → Write n)
    (w tail : List Bool) (j : ℕ) (h : j + w.length ≤ n)
    (s : Control n) :
    run choose w.length (.scan ⟨j, by omega⟩ s, w ++ tail) =
      (.scan ⟨j + w.length, by omega⟩ (w.foldl update s), tail ++ w) := by
  induction w generalizing j s tail with
  | nil => simp [run]
  | cons b w ih =>
    have hj : j ≠ n := by simp only [List.length_cons] at h; omega
    simp only [List.length_cons, List.cons_append, run, step, table, hj, ↓reduceIte]
    have hi : (⟨j, by omega⟩ : Fin (n + 2)) + 1 = ⟨j + 1, by omega⟩ := by
      apply Fin.ext
      simp only [Fin.val_add, Fin.val_one]
      rw [Nat.mod_eq_of_lt (by omega)]
    rw [hi, List.append_assoc, ih]
    · simp [List.foldl_cons, List.append_assoc, Nat.add_comm, Nat.add_left_comm]
    · simp only [List.length_cons] at h
      omega

theorem scan_full {n : ℕ} (choose : Fin (n + 1) → Write n)
    (w tail : List Bool) (h : w.length = n + 1) (s : Control n) :
    run choose (n + 1) (.scan 0 s, w ++ tail) =
      (.seek (choose ((w.foldl update s).2.getD 0)), tail ++ w) := by
  induction w using List.reverseRecOn with
  | nil => simp at h
  | append_singleton p b ih =>
    have hp : p.length = n := by simp at h; omega
    have hs := scan_prefix choose p (b :: tail) 0 (by simp [hp]) s
    simp only [zero_add, hp] at hs
    have ha : n + 1 = p.length + 1 := by omega
    conv_lhs => rw [ha, run_add]
    rw [show (p ++ [b]) ++ tail = p ++ (b :: tail) by simp [List.append_assoc]]
    rw [hp]
    have hz : (⟨0, by omega⟩ : Fin (n + 2)) = 0 := rfl
    rw [hz] at hs
    rw [hs]
    simp [run, step, table, List.foldl_append, List.append_assoc]

/-- A complete framed scan first marks the delimiter, then decodes the data. -/
theorem mark_and_decode {n : ℕ} (choose : Fin (n + 1) → Write n)
    (a : Fin (n + 1)) (tail : List Bool) :
    run choose (n + 2) (.start, frame a ++ tail) =
      (.seek (choose a), tail ++ (true :: code a)) := by
  have hs := scan_full choose (code a) (tail ++ [true]) (code_length a) ((0, none) : Control n)
  have hd := decode_block a []
  have hp := run_prefix (code a) [] ((0, none) : Control n)
  rw [code_length] at hp
  rw [hp] at hd
  have hc : (code a).foldl update ((0, none) : Control n) = (0, some a) := by
    exact congrArg Prod.fst hd
  rw [hc] at hs
  simpa [frame, run, step, table, List.append_assoc] using hs

theorem skip_prefix {n : ℕ} (choose : Fin (n + 1) → Write n)
    (w tail : List Bool) (op : Write n) (j : ℕ) (h : j + w.length ≤ n) :
    run choose w.length (.skip op ⟨j, by omega⟩, w ++ tail) =
      (.skip op ⟨j + w.length, by omega⟩, tail ++ w) := by
  induction w generalizing j tail with
  | nil => simp [run]
  | cons b w ih =>
    have hj : j ≠ n := by simp only [List.length_cons] at h; omega
    simp only [List.length_cons, List.cons_append, run, step, table, hj, ↓reduceIte]
    have hi : (⟨j, by omega⟩ : Fin (n + 2)) + 1 = ⟨j + 1, by omega⟩ := by
      apply Fin.ext
      simp only [Fin.val_add, Fin.val_one]
      rw [Nat.mod_eq_of_lt (by omega)]
    rw [hi, List.append_assoc, ih]
    · simp [List.append_assoc, Nat.add_comm, Nat.add_left_comm]
    · simp only [List.length_cons] at h
      omega

theorem skip_full {n : ℕ} (choose : Fin (n + 1) → Write n)
    (w tail : List Bool) (op : Write n) (h : w.length = n + 1) :
    run choose (n + 1) (.skip op 0, w ++ tail) = (.seek op, tail ++ w) := by
  induction w using List.reverseRecOn with
  | nil => simp at h
  | append_singleton p b ih =>
    have hp : p.length = n := by simp at h; omega
    have hs := skip_prefix choose p (b :: tail) op 0 (by simp [hp])
    simp only [zero_add, hp] at hs
    have ha : n + 1 = p.length + 1 := by omega
    conv_lhs => rw [ha, run_add]
    rw [show (p ++ [b]) ++ tail = p ++ (b :: tail) by simp [List.append_assoc]]
    rw [hp]
    have hz : (⟨0, by omega⟩ : Fin (n + 2)) = 0 := rfl
    rw [hz] at hs
    rw [hs]
    simp [run, step, table, List.append_assoc]

theorem seek_frame {n : ℕ} (choose : Fin (n + 1) → Write n)
    (a : Fin (n + 1)) (tail : List Bool) (op : Write n) :
    run choose (n + 2) (.seek op, frame a ++ tail) =
      (.seek op, tail ++ frame a) := by
  have hs := skip_full choose (code a) (tail ++ [false]) op (code_length a)
  simpa [frame, run, step, table, List.append_assoc] using hs

def frames {n : ℕ} (xs : List (Fin (n + 1))) : List Bool := xs.flatMap frame

theorem seek_frames {n : ℕ} (choose : Fin (n + 1) → Write n)
    (xs : List (Fin (n + 1))) (tail : List Bool) (op : Write n) :
    run choose (xs.length * (n + 2)) (.seek op, frames xs ++ tail) =
      (.seek op, tail ++ frames xs) := by
  induction xs generalizing tail with
  | nil => simp [frames, run]
  | cons a xs ih =>
    simp only [List.length_cons, List.flatMap_cons, frames, List.flatMap_cons]
    have ht : (xs.length + 1) * (n + 2) = (n + 2) + xs.length * (n + 2) := by simp [Nat.add_mul, Nat.add_comm]
    rw [ht]
    rw [run_add]
    rw [List.append_assoc, seek_frame]
    rw [List.append_assoc]
    change run choose _ (.seek op, frames xs ++ (tail ++ frame a)) = _
    rw [ih]
    simp [frames, List.append_assoc]

def emitted {n : ℕ} (op : Write n) (j k : ℕ) : List Bool :=
  (List.range k).flatMap fun t => emit op (Fin.ofNat (n + 2) (j + t))

theorem emitted_succ {n : ℕ} (op : Write n) (j k : ℕ) :
    emitted op j (k + 1) = emitted op j k ++ emit op (Fin.ofNat (n + 2) (j + k)) := by
  simp [emitted, List.range_succ]

theorem emitted_shift {n : ℕ} (op : Write n) (j k : ℕ) :
    emitted op j (k + 1) = emit op (Fin.ofNat (n + 2) j) ++ emitted op (j + 1) k := by
  simp [emitted, List.range_succ_eq_map, List.flatMap_map, Nat.add_comm,
    Nat.add_left_comm]

theorem write_prefix {n : ℕ} (choose : Fin (n + 1) → Write n)
    (w tail : List Bool) (op : Write n) (j : ℕ) (h : j + w.length ≤ n + 1) :
    run choose w.length (.write op ⟨j, by omega⟩, w ++ tail) =
      (.write op ⟨j + w.length, by omega⟩, tail ++ emitted op j w.length) := by
  induction w generalizing j tail with
  | nil => simp [run, emitted]
  | cons b w ih =>
    have hj : j ≠ n + 1 := by simp only [List.length_cons] at h; omega
    simp only [List.length_cons, List.cons_append, run, step, table, hj, ↓reduceIte]
    have hi : (⟨j, by omega⟩ : Fin (n + 2)) + 1 = ⟨j + 1, by omega⟩ := by
      apply Fin.ext
      simp only [Fin.val_add, Fin.val_one]
      rw [Nat.mod_eq_of_lt (by omega)]
    have hjfin : (⟨j, by omega⟩ : Fin (n + 2)) = Fin.ofNat (n + 2) j := by
      apply Fin.ext
      simp [Fin.ofNat, Nat.mod_eq_of_lt (by omega : j < n + 2)]
    rw [hi, hjfin, List.append_assoc, ih]
    · simp [emitted_shift, List.append_assoc, Nat.add_comm, Nat.add_left_comm]
    · simp only [List.length_cons] at h
      omega

theorem write_full {n : ℕ} (choose : Fin (n + 1) → Write n)
    (w tail : List Bool) (op : Write n) (h : w.length = n + 2) :
    run choose (n + 2) (.write op 0, w ++ tail) =
      (.done, tail ++ emitted op 0 (n + 2)) := by
  induction w using List.reverseRecOn with
  | nil => simp at h
  | append_singleton p b ih =>
    have hp : p.length = n + 1 := by simp at h; omega
    have hs := write_prefix choose p (b :: tail) op 0 (by simp [hp])
    simp only [zero_add, hp] at hs
    have ha : n + 2 = p.length + 1 := by omega
    conv_lhs =>
      congr
      · skip
      · rw [ha]
      · skip
    rw [run_add]
    rw [show (p ++ [b]) ++ tail = p ++ (b :: tail) by simp [List.append_assoc]]
    rw [hp]
    have hz : (⟨0, by omega⟩ : Fin (n + 2)) = 0 := rfl
    rw [hz] at hs
    rw [hs]
    have hf : (⟨n + 1, by omega⟩ : Fin (n + 2)) = Fin.ofNat (n + 2) (n + 1) := by
      apply Fin.ext
      simp [Fin.ofNat, Nat.mod_eq_of_lt (by omega : n + 1 < n + 2)]
    simp [run, step, table, emitted_succ, hf, List.append_assoc]


theorem take_one_at (l : List Bool) (i : ℕ) (h : i < l.length) :
    l.take (i + 1) = l.take i ++ [l.getD i false] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h, List.getD_eq_getElem _ _ h]
  rfl

theorem take_two_at (l : List Bool) (i : ℕ) (h : i + 1 < l.length) :
    l.take (i + 2) = l.take i ++ [l.getD i false, l.getD (i + 1) false] := by
  have h0 : i < l.length := by omega
  have h1 := take_one_at l i h0
  have h2 := take_one_at l (i + 1) h
  rw [h1] at h2
  simpa only [show i + 1 + 1 = i + 2 by omega, List.append_assoc, List.singleton_append] using h2

theorem emitted_one_take {n : ℕ} (a : Fin (n + 1)) (k : ℕ) (hk : k ≤ n + 2) :
    emitted (.one a) 0 k = (frame a).take k := by
  induction k with
  | zero => simp [emitted]
  | succ k ih =>
    have hk' : k ≤ n + 2 := by omega
    have hf : (Fin.ofNat (n + 2) (0 + k)).val = k := by
      simp [Fin.ofNat, Nat.mod_eq_of_lt (by omega : k < n + 2)]
    rw [emitted_succ, ih hk']
    simp only [emit, output, hf]
    exact (take_one_at (frame a) k (by simp; omega)).symm

theorem emitted_two_take {n : ℕ} (a b : Fin (n + 1)) (k : ℕ) (hk : k ≤ n + 2) :
    emitted (.two a b) 0 k = (frame a ++ frame b).take (2 * k) := by
  induction k with
  | zero => simp [emitted]
  | succ k ih =>
    have hk' : k ≤ n + 2 := by omega
    have hf : (Fin.ofNat (n + 2) (0 + k)).val = k := by
      simp [Fin.ofNat, Nat.mod_eq_of_lt (by omega : k < n + 2)]
    rw [emitted_succ, ih hk']
    simp only [emit, output, hf]
    have hlen : 2 * k + 1 < (frame a ++ frame b).length := by simp; omega
    have ht := take_two_at (frame a ++ frame b) (2 * k) hlen
    simpa [Nat.mul_succ] using ht.symm

theorem emitted_exact {n : ℕ} (op : Write n) : emitted op 0 (n + 2) = output op := by
  cases op with
  | one a =>
    have h := emitted_one_take a (n + 2) (by omega)
    rw [← frame_length a, List.take_length] at h
    simpa [output] using h
  | two a b =>
    have h := emitted_two_take a b (n + 2) (by omega)
    have hl : 2 * (n + 2) = (frame a ++ frame b).length := by simp; omega
    rw [hl, List.take_length] at h
    simpa [output] using h

/-- The marker is consumed in the same step as the first output chunk. -/
theorem write_marked {n : ℕ} (choose : Fin (n + 1) → Write n)
    (a : Fin (n + 1)) (tail : List Bool) (op : Write n) :
    run choose (n + 2) (.seek op, (true :: code a) ++ tail) =
      (.done, tail ++ output op) := by
  have hw := write_full choose (true :: code a) tail op (by simp)
  rw [emitted_exact] at hw
  have ht : table choose (.seek op) true = table choose (.write op 0) true := by
    simp [table]
  simpa only [run, step, List.cons_append, ht] using hw

/-- End-to-end source transition: choose only after decoding; then traverse
all other framed blocks, return to the unique marker and overwrite it. -/
theorem transition {n : ℕ} (choose : Fin (n + 1) → Write n)
    (a : Fin (n + 1)) (xs : List (Fin (n + 1))) :
    run choose ((n + 2) + xs.length * (n + 2) + (n + 2))
      (.start, frame a ++ frames xs) =
      (.done, frames xs ++ output (choose a)) := by
  rw [run_add choose ((n + 2) + xs.length * (n + 2)) (n + 2)]
  rw [run_add choose (n + 2) (xs.length * (n + 2))]
  rw [mark_and_decode, seek_frames]
  exact write_marked choose a (frames xs) (choose a)

theorem emit_length {n : ℕ} (op : Write n) (i : Fin (n + 2)) :
    (emit op i).length = 1 ∨ (emit op i).length = 2 := by
  cases op <;> simp [emit]

theorem table_output_length {n : ℕ} (choose : Fin (n + 1) → Write n)
    (s : State n) (b : Bool) :
    (table choose s b).2.length = 1 ∨ (table choose s b).2.length = 2 := by
  cases s <;> simp only [table]
  all_goals try (split <;> simp_all [emit_length])
  all_goals simp_all

theorem step_nonempty {n : ℕ} (choose : Fin (n + 1) → Write n)
    (c : State n × List Bool) (h : c.2 ≠ []) : (step choose c).2 ≠ [] := by
  rcases c with ⟨s, w⟩
  cases w with
  | nil => simp at h
  | cons b w =>
    simp only [step]
    intro he
    have hl := congrArg List.length he
    have ho := table_output_length choose s b
    simp only [List.length_append, List.length_nil] at hl
    omega

theorem run_nonempty {n : ℕ} (choose : Fin (n + 1) → Write n)
    (k : ℕ) (c : State n × List Bool) (h : c.2 ≠ []) :
    (run choose k c).2 ≠ [] := by
  induction k generalizing c with
  | zero => exact h
  | succ k ih => exact ih _ (step_nonempty choose c h)

def written {n : ℕ} : Write n → List (Fin (n + 1))
  | .one a => [a]
  | .two a b => [a, b]

theorem output_framed {n : ℕ} (op : Write n) : output op = frames (written op) := by
  cases op <;> simp [output, frames, written]

theorem transition_framed {n : ℕ} (choose : Fin (n + 1) → Write n)
    (a : Fin (n + 1)) (xs : List (Fin (n + 1))) :
    run choose ((n + 2) + xs.length * (n + 2) + (n + 2))
      (.start, frames (a :: xs)) =
      (.done, frames (xs ++ written (choose a))) := by
  simpa [frames, output_framed, List.flatMap_append] using transition choose a xs

theorem transition_one {n : ℕ} (choose : Fin (n + 1) → Write n)
    (a b : Fin (n + 1)) (xs : List (Fin (n + 1))) (h : choose a = .one b) :
    run choose ((n + 2) + xs.length * (n + 2) + (n + 2))
      (.start, frames (a :: xs)) = (.done, frames (xs ++ [b])) := by
  simpa [h, written] using transition_framed choose a xs

theorem transition_two {n : ℕ} (choose : Fin (n + 1) → Write n)
    (a b c : Fin (n + 1)) (xs : List (Fin (n + 1))) (h : choose a = .two b c) :
    run choose ((n + 2) + xs.length * (n + 2) + (n + 2))
      (.start, frames (a :: xs)) = (.done, frames (xs ++ [b, c])) := by
  simpa [h, written] using transition_framed choose a xs

@[simp] theorem frames_length {n : ℕ} (xs : List (Fin (n + 1))) :
    (frames xs).length = xs.length * (n + 2) := by
  induction xs with
  | nil => simp [frames]
  | cons a xs ih =>
    change (frame a ++ frames xs).length = (xs.length + 1) * (n + 2)
    rw [List.length_append, frame_length, ih]
    simp [Nat.add_mul, Nat.add_comm]

/-- A boundary control restarts by a real marking step, not a zero-step reset. -/
theorem done_step_eq_start {n : ℕ} (choose : Fin (n + 1) → Write n)
    (b : Bool) (tail : List Bool) :
    step choose (.done, b :: tail) = step choose (.start, b :: tail) := by
  rfl

theorem transition_from_done {n : ℕ} (choose : Fin (n + 1) → Write n)
    (a : Fin (n + 1)) (xs : List (Fin (n + 1))) :
    run choose ((n + 2) + xs.length * (n + 2) + (n + 2))
      (.done, frames (a :: xs)) =
      (.done, frames (xs ++ written (choose a))) := by
  have he : frames (a :: xs) = false :: (code a ++ frames xs) := by
    simp [frames, frame]
  have ht := transition_framed choose a xs
  rw [he] at ht ⊢
  have htlen : (n + 2) + xs.length * (n + 2) + (n + 2) =
      ((n + 2) + xs.length * (n + 2) + (n + 1)) + 1 := by omega
  conv at ht =>
    lhs
    congr
    · skip
    · rw [htlen]
    · skip
  conv_lhs =>
    congr
    · skip
    · rw [htlen]
    · skip
  simpa only [run, done_step_eq_start] using ht

/-- Empty input still yields a single, properly framed blank symbol. -/
def seed {n : ℕ} (blank : Fin (n + 1)) (input : List (Fin (n + 1))) : List Bool :=
  frames (input ++ [blank])

theorem seed_ne_nil {n : ℕ} (blank : Fin (n + 1)) (input : List (Fin (n + 1))) :
    seed blank input ≠ [] := by
  intro h
  have hl := congrArg List.length h
  simp [seed] at hl

theorem seed_transition {n : ℕ} (choose : Fin (n + 1) → Write n)
    (blank : Fin (n + 1)) (input : List (Fin (n + 1))) :
    let a := (input ++ [blank]).headD blank
    let xs := (input ++ [blank]).drop 1
    run choose ((n + 2) + xs.length * (n + 2) + (n + 2)) (.start, seed blank input) =
      (.done, frames (xs ++ written (choose a))) := by
  cases input with
  | nil => simpa [seed] using transition_framed choose blank []
  | cons a xs =>
    simpa [seed] using transition_framed choose a (xs ++ [blank])

end Section2BinaryWrites
