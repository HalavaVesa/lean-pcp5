import Mathlib

/-!
An explicit component for a possible Section 2 binary recoding.  The source
asserts a constant-factor recoding but does not specify this encoding or
control.  Here a finite alphabet `Fin (n + 1)` uses fixed-width one-hot blocks.
A clockwise binary controller reads one block, rewrites every bit unchanged,
and records the first 1 and its offset in finite control.  It is total even
on malformed blocks.  This is not yet a compiler for writes or an ordinary TM.
-/
namespace Section2BinaryDecoder

/-- Phase and first marked position; both components are finite. -/
abbrev Control (n : ℕ) := Fin (n + 1) × Option (Fin (n + 1))

/-- Every input bit is written back. A later 1 never replaces the first. -/
def update {n : ℕ} (s : Control n) (b : Bool) : Control n :=
  (s.1 + 1, if b then s.2.orElse (fun _ => some s.1) else s.2)

/-- The executable finite transition table; every entry writes one bit. -/
def table {n : ℕ} (s : Control n) (b : Bool) : Bool × Control n :=
  (b, update s b)

/-- The explicit number of possible decoder controls. -/
theorem control_card (n : ℕ) : Fintype.card (Control n) = (n + 1) * (n + 2) := by
  simp [Control, Fintype.card_prod, Fintype.card_option]

/-- One literal clockwise step. Empty tapes are totalized as stationary;
all correctness results below start with a nonempty tape. -/
def step {n : ℕ} (c : Control n × List Bool) : Control n × List Bool :=
  match c.2 with
  | [] => c
  | b :: rest => ((table c.1 b).2, rest ++ [(table c.1 b).1])

def run {n : ℕ} : ℕ → Control n × List Bool → Control n × List Bool
  | 0, c => c
  | k + 1, c => run k (step c)

/-- The full physical circle, not a quotient by rotation: reading a prefix
moves precisely that prefix to the back and applies the finite controller. -/
theorem run_prefix {n : ℕ} (w tail : List Bool) (s : Control n) :
    run w.length (s, w ++ tail) = (w.foldl update s, tail ++ w) := by
  induction w generalizing s tail with
  | nil => simp [run]
  | cons b w ih =>
    simp only [List.length_cons, List.cons_append, run, step, table]
    rw [List.append_assoc, ih]
    simp [List.foldl_cons, List.append_assoc]

/-- Choice of block code: the symbol is the zero-based offset of its only 1. -/
def code {n : ℕ} (a : Fin (n + 1)) : List Bool :=
  List.replicate a.val false ++ [true] ++ List.replicate (n - a.val) false

@[simp] theorem code_length {n : ℕ} (a : Fin (n + 1)) :
    (code a).length = n + 1 := by
  simp [code]
  have := a.isLt
  omega

/-- At every proper prefix of a scan the queue still has the unread suffix.
Thus the empty-tape totalization is not used during a legal nonempty scan. -/
theorem run_prefix_queue_ne_nil {n : ℕ} (w tail : List Bool) (s : Control n)
    (k : ℕ) (hk : k < w.length) :
    (run k (s, w ++ tail)).2 ≠ [] := by
  have hp := run_prefix (w.take k) (w.drop k ++ tail) s
  have hlen : (w.take k).length = k := by simp [Nat.le_of_lt hk]
  rw [hlen, ← List.append_assoc, List.take_append_drop] at hp
  rw [hp]
  have hd : w.drop k ≠ [] := by
    intro he
    have hh := congrArg List.length he
    simp at hh
    omega
  simp [hd]

/-- A zero run only advances the phase, preserving the remembered symbol. -/
theorem fold_zeros {n : ℕ} (k : ℕ) (s : Control n) :
    (List.replicate k false).foldl update s = (s.1 + Fin.ofNat (n + 1) k, s.2) := by
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ, List.foldl_cons, update, Bool.false_eq_true,
      ↓reduceIte, ih]
    have h : Fin.ofNat (n + 1) (k + 1) = Fin.ofNat (n + 1) k + 1 := by
      apply Fin.ext
      simp only [Fin.val_add, Fin.val_ofNat]
      change (k + 1) % (n + 1) = (k % (n + 1) + 1 % (n + 1)) % (n + 1)
      exact (Nat.add_mod k 1 (n + 1))
    rw [h]
    simp [add_comm, add_left_comm]

/-- After one complete block the phase returns to zero and its unique
1 has been recorded. The arbitrary suffix remains before the unchanged block
in the literal physical FIFO. -/
theorem decode_block {n : ℕ} (a : Fin (n + 1)) (tail : List Bool) :
    run (n + 1) ((0, none), code a ++ tail) = ((0, some a), tail ++ code a) := by
  have hp := run_prefix (code a) tail ((0, none) : Control n)
  rw [code_length] at hp
  rw [hp]
  simp only [code, List.foldl_append, fold_zeros, List.foldl_cons, List.foldl_nil,
    update, ↓reduceIte, Option.orElse, zero_add]
  have h : Fin.ofNat (n + 1) a.val = a := by
    apply Fin.ext
    simp [Fin.ofNat, Nat.mod_eq_of_lt a.isLt]
  rw [h]
  have ha : a.val ≤ n := by have := a.isLt; omega
  have hsum : a.val + 1 + (n - a.val) = n + 1 := by omega
  have hf : a + 1 + Fin.ofNat (n + 1) (n - a.val) = 0 := by
    apply Fin.ext
    simp only [Fin.val_add, Fin.val_ofNat, Fin.val_zero]
    simp [hsum]
  rw [hf]

/-- Distinct source symbols have distinct binary blocks, derived from the
operational decoder rather than assumed of the code. -/
theorem code_injective {n : ℕ} : Function.Injective (@code n) := by
  intro a b hab
  have h := congrArg (fun w => run (n + 1) (((0, none) : Control n), w)) hab
  have ha := decode_block a []
  have hb := decode_block b []
  simp only [List.append_nil, List.nil_append] at ha hb
  rw [ha, hb] at h
  exact Option.some.inj (congrArg (fun c => c.1.2) h)

/-- Empty-input-safe seed for any word over the chosen finite alphabet. -/
def seed {n : ℕ} (blank : Fin (n + 1)) (input : List (Fin (n + 1))) : List Bool :=
  (input.flatMap code) ++ code blank

@[simp] theorem seed_ne_nil {n : ℕ} (blank : Fin (n + 1)) (input : List (Fin (n + 1))) :
    seed blank input ≠ [] := by
  intro h
  have := congrArg List.length h
  simp [seed] at this

/-- The seed begins at the first input symbol, or at a blank when input is
empty; after the block scan the physical order is exactly the rotated order. -/
theorem seed_first_scan {n : ℕ} (blank : Fin (n + 1)) (input : List (Fin (n + 1))) :
    let a := (input ++ [blank]).headD blank
    let rest := (input ++ [blank]).drop 1
    run (n + 1) ((0, none), seed blank input) =
      ((0, some a), rest.flatMap code ++ code a) := by
  cases input with
  | nil =>
    simp only [List.nil_append, List.headD_cons, List.drop_succ_cons, List.drop_zero,
      List.flatMap_nil, seed]
    have h := decode_block blank []
    simpa using h
  | cons a rest =>
    simp only [List.cons_append, List.headD_cons, List.drop_succ_cons, List.drop_zero,
      List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, seed,
      List.append_assoc]
    simpa [List.append_assoc] using decode_block a (rest.flatMap code ++ code blank)

end Section2BinaryDecoder
