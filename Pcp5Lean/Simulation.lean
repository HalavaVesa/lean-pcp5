import Mathlib

/-!
Independent infrastructure for Sections 2 and 3.1 of the source article.
These facts do not establish either claimed compiler. The binary track
boundary representation is defined below, but its preservation by actual
compiled tag runs is not yet proved.
-/

namespace Pcp5Lean.Simulation

/-- A cyclic program of positive period. -/
structure CyclicProgram where
  period : ℕ
  positive : 0 < period
  appendant : Fin period → List Bool

structure CyclicConfig (P : CyclicProgram) where
  pc : Fin P.period
  queue : List Bool

def advancePC (P : CyclicProgram) (i : Fin P.period) : Fin P.period :=
  ⟨(i.val + 1) % P.period, Nat.mod_lt _ P.positive⟩

/-- An actual cyclic step; empty queues have no outgoing step. -/
inductive CyclicStep (P : CyclicProgram) : CyclicConfig P → CyclicConfig P → Prop
  | read (i : Fin P.period) (bit : Bool) (tail : List Bool) :
      CyclicStep P ⟨i, bit :: tail⟩
        ⟨advancePC P i, tail ++ (if bit then P.appendant i else [])⟩

/-- Exactly `n` cyclic steps, in chronological order. -/
inductive CyclicRun (P : CyclicProgram) : ℕ → CyclicConfig P → CyclicConfig P → Prop
  | zero (c) : CyclicRun P 0 c c
  | cons {n c d e} : CyclicStep P c d → CyclicRun P n d e → CyclicRun P (n+1) c e

/-- Appended material cannot overtake an initial queue prefix. This works for
any program, including nonterminating computations and empty appendants. -/
theorem cyclic_run_preserves_unread_prefix (P : CyclicProgram) {n : ℕ}
    {c d : CyclicConfig P} (run : CyclicRun P n c d)
    (bound : n ≤ c.queue.length) :
    ∃ added, d.queue = c.queue.drop n ++ added := by
  induction run with
  | zero c => exact ⟨[], by simp⟩
  | @cons n c mid d st run ih =>
    cases st with
    | read i bit tail =>
      simp only at bound
      have h : n ≤ tail.length := by simp only [List.length_cons] at bound; omega
      obtain ⟨added, ha⟩ := ih (by simp only [List.length_append]; omega)
      refine ⟨(if bit then P.appendant i else []).drop (n - tail.length) ++ added, ?_⟩
      rw [ha]
      simp [List.drop_append, Nat.sub_eq_zero_of_le h, List.drop_succ_cons,
        List.append_assoc]

/-- The instruction marker advances once per actual step. -/
theorem cyclic_run_pc (P : CyclicProgram) {n : ℕ} {c d : CyclicConfig P}
    (run : CyclicRun P n c d) :
    d.pc.val = (c.pc.val + n) % P.period := by
  induction run with
  | zero c => simp [Nat.mod_eq_of_lt c.pc.isLt]
  | @cons n c mid d st run ih =>
    cases st with
    | read i bit tail =>
      simp only at ih ⊢
      rw [ih]
      simp only [advancePC]
      simp [Nat.add_mod, Nat.add_comm, Nat.add_left_comm]

/-- Actual firing uses the pre-step marker and reads a one. -/
def Fires (P : CyclicProgram) (h : Fin P.period) (c : CyclicConfig P) : Prop :=
  c.pc = h ∧ ∃ rest, c.queue = true :: rest

/-- The appended halt-state codeword lies behind the entire residual queue. -/
theorem firing_step_leaves_residual (P : CyclicProgram) (h : Fin P.period)
    (r : List Bool) : CyclicStep P ⟨h, true :: r⟩
      ⟨advancePC P h, r ++ P.appendant h⟩ := by
  simpa using CyclicStep.read h true r

/-- A check on the pre-existing queue is sufficient to rule out a halt
firing while that queue is consumed, regardless of what is appended. This is
conditional only on the explicit per-position marker test, not a compiler. -/
theorem no_firing_while_consuming (P : CyclicProgram) (h : Fin P.period)
    (i : Fin P.period) (r extra : List Bool)
    (safe : ∀ k < r.length, ∀ t, r.drop k = true :: t →
      (i.val + k) % P.period ≠ h.val)
    {k : ℕ} {d : CyclicConfig P}
    (run : CyclicRun P k ⟨i, r ++ extra⟩ d) (hk : k < r.length) :
    ¬ Fires P h d := by
  intro ⟨hpc, rest, hqueue⟩
  have ht := cyclic_run_preserves_unread_prefix P run (by simp; omega)
  obtain ⟨added, ha⟩ := ht
  have hdrop : (r.drop k).length > 0 := by simp; omega
  cases hr : r.drop k with
  | nil => simp [hr] at hdrop
  | cons a tail =>
    have ha' : d.queue = a :: (tail ++ extra ++ added) := by
      simpa [List.drop_append, Nat.sub_eq_zero_of_le (by omega : k ≤ r.length), hr,
        List.append_assoc] using ha
    have hbit : a = true := by
      rw [ha'] at hqueue
      cases hqueue
      rfl
    subst a
    have hne := safe k hk tail hr
    have hmark := cyclic_run_pc P run
    simp only at hmark
    apply hne
    rw [← hmark, hpc]

/-- The ordinary encoded blocks in the article, as words over b,c. -/
inductive Letter where | b | c deriving DecidableEq, Repr
open Letter

def shortE : List Letter := List.replicate 4 b ++ [c] ++ List.replicate 6 b
def short0 : List Letter := List.replicate 6 b ++ [c] ++ List.replicate 4 b
def short1 : List Letter := List.replicate 8 b ++ [c] ++ List.replicate 2 b

def morph (P : List Letter) (w : List Letter) : List Letter :=
  w.flatMap (fun x => if x = b then [b] else P)

def block (P : List Letter) (a : ℕ) : List Letter :=
  List.replicate a b ++ P ++ List.replicate (10-a) b

theorem short_encodings (P : List Letter) :
    shortE.length = 11 ∧ short0.length = 11 ∧ short1.length = 11 ∧
    morph P shortE = block P 4 ∧ morph P short0 = block P 6 ∧
    morph P short1 = block P 8 := by
  simp [shortE, short0, short1, morph, block, List.replicate_succ]

theorem block_length (P : List Letter) (a : ℕ) (ha : a ≤ 10) :
    (block P a).length = P.length + 10 := by
  simp [block]; omega

/-- A concrete threshold works for every later padding size in the specified
congruence class. This establishes availability, not compiler correctness. -/
theorem arbitrarily_large_allowed_padding (β B : ℕ) (hβ : 2 ≤ β) :
    ∃ s, B ≤ s ∧ s ≡ 1 [MOD β - 1] := by
  refine ⟨1 + B * (β - 1), ?_, ?_⟩
  · have : B ≤ B * (β - 1) := by
      calc
        B = B * 1 := by simp
        _ ≤ B * (β - 1) := Nat.mul_le_mul_left B (by omega)
    omega
  · unfold Nat.ModEq
    simp

/-- Index zero has offset one. -/
theorem offset_zero (p : ℕ) (hp : 0 < p) :
    (1 + 10 * p - 10*0) % (10 * p) = 1 := by
  simp [Nat.mod_eq_of_lt (by omega : 1 < 10 * p)]

/-- For a positive program index, the representative is explicitly odd and
is at least eleven. -/
theorem offset_positive (p m : ℕ) (hm : 0 < m) (hlt : m < p) :
    (1 + 10 * p - 10 * m) % (10 * p) = 1 + 10*(p-m) := by
  have heq : 1 + 10 * p - 10 * m = 1 + 10*(p-m) := by omega
  rw [heq, Nat.mod_eq_of_lt (by omega)]

/-- Distinct program indices have distinct normal offsets. -/
theorem offset_injective (p m n : ℕ) (hm : m < p) (hn : n < p)
    (heq : (1 + 10 * p - 10 * m) % (10 * p) =
      (1 + 10 * p - 10 * n) % (10 * p)) : m = n := by
  have hp : 0 < p := by omega
  by_cases hzero : m = 0
  · subst m
    by_cases hnzero : n = 0
    · simp [hnzero]
    · rw [offset_zero p hp, offset_positive p n (by omega) hn] at heq
      omega
  · by_cases hnzero : n = 0
    · subst n
      rw [offset_positive p m (by omega) hm, offset_zero p hp] at heq
      omega
    · rw [offset_positive p m (by omega) hm,
        offset_positive p n (by omega) hn] at heq
      omega

/-! Generic exact grouped traversal for deterministic tag systems. -/

section GenericTag
variable {α : Type}

def TagStep (β : ℕ) (prod : α → List α) (w v : List α) : Prop :=
  ∃ a rest, w = a :: rest ∧ β ≤ w.length ∧ v = w.drop β ++ prod a

inductive TagRun (β : ℕ) (prod : α → List α) : ℕ → List α → List α → Prop
  | zero (w) : TagRun β prod 0 w w
  | cons {n u v w} : TagStep β prod u v → TagRun β prod n v w →
      TagRun β prod (n+1) u w

def chunk {α : Type} (c : α × List α) : List α := c.1 :: c.2

def chunkWord {α : Type} (cs : List (α × List α)) : List α :=
  cs.flatMap chunk

def chunkOutput {α : Type} (prod : α → List α) (cs : List (α × List α)) : List α :=
  cs.flatMap (fun c => prod c.1)

/-- If the input is split into full deletion-sized chunks, exactly their
heads are read, in order. The waiting suffix stays ahead of all output.
No assumption on the length or content of productions is needed. -/
theorem traverse_full_chunks (β : ℕ) (prod : α → List α)
    (cs : List (α × List α)) (tail : List α)
    (size : ∀ c ∈ cs, (chunk c).length = β) :
    TagRun β prod cs.length (chunkWord cs ++ tail)
      (tail ++ chunkOutput prod cs) := by
  induction cs generalizing tail with
  | nil => simp [chunkWord, chunkOutput, TagRun.zero]
  | cons c cs ih =>
    have hc : (chunk c).length = β := size c (by simp)
    have hs : ∀ d ∈ cs, (chunk d).length = β := by
      intro d hd; exact size d (by simp [hd])
    have hstep : TagStep β prod (chunkWord (c :: cs) ++ tail)
        (chunkWord cs ++ (tail ++ prod c.1)) := by
      refine ⟨c.1, c.2 ++ chunkWord cs ++ tail, ?_, ?_, ?_⟩
      · simp [chunkWord, chunk, List.append_assoc]
      · simp only [chunkWord, List.flatMap_cons, List.length_append]
        omega
      · simp [chunkWord, hc, List.append_assoc]
    have ht := ih (tail ++ prod c.1) hs
    have ht' : TagRun β prod cs.length (chunkWord cs ++ (tail ++ prod c.1))
        (tail ++ chunkOutput prod (c :: cs)) := by
      simpa [chunkOutput, List.append_assoc] using ht
    exact TagRun.cons hstep ht'

end GenericTag

/-- Once only `b` remains, and its production is `b`, a deletion number
at least two guarantees eventual halt. The result allows any initial length
and does not presume a simulation invariant. -/
theorem all_b_eventually_short (β : ℕ) (prod : Letter → List Letter)
    (hβ : 2 ≤ β) (hb : prod b = [b]) (n : ℕ) :
    ∃ steps last, TagRun β prod steps (List.replicate n b) last ∧
      last.length < β := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hshort : n < β
    · exact ⟨0, List.replicate n b, TagRun.zero _, by simpa⟩
    · have hn : β ≤ n := by omega
      have hpos : 0 < n := by omega
      have heq : List.replicate n b = b :: List.replicate (n-1) b := by
        cases n with
        | zero => omega
        | succ n => simp [List.replicate_succ]
      have hnext : List.drop β (List.replicate n b) ++ prod b =
          List.replicate (n-β+1) b := by
        simp only [hb, List.drop_replicate]
        rw [List.replicate_add]
        rfl
      have hstep : TagStep β prod (List.replicate n b)
          (List.replicate (n-β+1) b) := by
        exact ⟨b, List.replicate (n-1) b, heq, by simpa, hnext.symm⟩
      have hlt : n-β+1 < n := by omega
      obtain ⟨k, last, run, short⟩ := ih (n-β+1) hlt
      exact ⟨k+1, last, TagRun.cons hstep run, short⟩

/-- Effective row-major realization of a table of tracks. The `k`-th
entry of track `j` is stored at position `k*β+j`. -/
def assembleTracks (β s : ℕ) (F : ℕ → ℕ → Letter) : List Letter :=
  (List.range (s*β)).map (fun n => F (n % β) (n / β))

@[simp] theorem assembleTracks_length (β s : ℕ) (F : ℕ → ℕ → Letter) :
    (assembleTracks β s F).length = s*β := by simp [assembleTracks]

theorem assembleTracks_entry (β s j k : ℕ) (F : ℕ → ℕ → Letter)
    (hβ : 0 < β) (hj : j < β) (hk : k < s) :
    ∃ hi : k*β+j < (assembleTracks β s F).length,
      (assembleTracks β s F)[k*β+j]'hi = F j k := by
  have hi : k*β+j < s*β := by nlinarith
  refine ⟨by simpa using hi, ?_⟩
  have hd : (k*β+j) / β = k := by
    rw [Nat.mul_comm k β, Nat.mul_add_div hβ, Nat.div_eq_of_lt hj, Nat.add_zero]
  simp [assembleTracks, Nat.add_mod, Nat.mod_eq_of_lt hj, hd]

/-- All positions read from an ordinary full block belong to distinct residue
classes for padding, zero, one and the neutral block respectively. -/
def trackIndex (p m a : ℕ) : ℕ := (1 + 10 * p - 10 * m + 10 * p - a) % (10 * p)

theorem track_residue (p m a : ℕ) (_hp : 0 < p) (hm : m < p)
    (ha : a ≤ 8) : trackIndex p m a % 10 = (11-a) % 10 := by
  unfold trackIndex
  rw [Nat.mod_mod_of_dvd _ (by omega : 10 ∣ 10 * p)]
  omega

theorem ordinary_track_classes (p m : ℕ) (hp : 0 < p) (hm : m < p) :
    trackIndex p m 0 % 10 = 1 ∧ trackIndex p m 4 % 10 = 7 ∧
    trackIndex p m 6 % 10 = 5 ∧ trackIndex p m 8 % 10 = 3 := by
  constructor
  · simpa using track_residue p m 0 hp hm (by omega)
  constructor
  · simpa using track_residue p m 4 hp hm (by omega)
  constructor
  · simpa using track_residue p m 6 hp hm (by omega)
  · simpa using track_residue p m 8 hp hm (by omega)

theorem distinct_track_classes (p m n a d : ℕ) (hp : 0 < p)
    (hm : m < p) (hn : n < p) (ha : a ∈ [0, 4, 6, 8])
    (hd : d ∈ [0, 4, 6, 8]) (hne : a ≠ d) :
    trackIndex p m a ≠ trackIndex p n d := by
  intro heq
  have h1 := track_residue p m a hp hm (by simp at ha; omega)
  have h2 := track_residue p n d hp hn (by simp at hd; omega)
  rw [heq] at h1
  have : (11-a) % 10 = (11-d) % 10 := h1.symm.trans h2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hd
  rcases ha with rfl | rfl | rfl | rfl <;>
    rcases hd with rfl | rfl | rfl | rfl <;> norm_num at *

/-! A concrete track table for the ordinary and exceptional prescriptions. -/

/-- Indices in any one of the four ordinary classes do not collide. -/
theorem trackIndex_injective (p m n a : ℕ) (hp : 0 < p)
    (hm : m < p) (hn : n < p) (ha : a ∈ [0, 4, 6, 8])
    (heq : trackIndex p m a = trackIndex p n a) : m = n := by
  have aux (x : ℕ) (hx : x < p) :
      trackIndex p x a =
        if x = 0 then (if a = 0 then 1 else 10*p+1-a)
        else 10*(p-x)+1-a := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl <;>
      by_cases hz : x = 0 <;>
      simp only [hz, ↓reduceIte, trackIndex, show (4 : ℕ) ≠ 0 by decide,
        show (6 : ℕ) ≠ 0 by decide, show (8 : ℕ) ≠ 0 by decide] <;>
      (first | rw [Nat.mod_eq_of_lt (by omega)] <;> omega
             | rw [show 1 + 10 * p - 10 * x + 10 * p - 0 =
                    (1 + 10 * p - 10 * x) + 10*p by omega,
                   Nat.add_mod_right, offset_positive p x (by omega) hx] <;> omega
             | rw [show 1 + 10 * p - 10 * x + 10 * p - 4 =
                    (1 + 10 * (p-x) - 4) + 10*p by omega,
                   Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] <;> omega
             | rw [show 1 + 10 * p - 10 * x + 10 * p - 6 =
                    (1 + 10 * (p-x) - 6) + 10*p by omega,
                   Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] <;> omega
             | rw [show 1 + 10 * p - 10 * x + 10 * p - 8 =
                    (1 + 10 * (p-x) - 8) + 10*p by omega,
                   Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] <;> omega
             | rw [show 1 + 10 * p - 10 * 0 + 10 * p - 0 = 1 + 10*p + 10*p by omega,
                   Nat.add_mod_right, Nat.add_mod_right,
                   Nat.mod_eq_of_lt (by omega)] <;> omega
             | rw [show 1 + 10 * p - 10 * 0 + 10 * p - 4 = (10*p+1-4) + 10*p by omega,
                   Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] <;> omega
             | rw [show 1 + 10 * p - 10 * 0 + 10 * p - 6 = (10*p+1-6) + 10*p by omega,
                   Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] <;> omega
             | rw [show 1 + 10 * p - 10 * 0 + 10 * p - 8 = (10*p+1-8) + 10*p by omega,
                   Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] <;> omega)
  have hm' := aux m hm
  have hn' := aux n hn
  rw [hm', hn'] at heq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl <;>
    by_cases hmz : m = 0 <;> by_cases hnz : n = 0 <;>
    simp_all <;> omega

/-- Finite enumeration of every program-index/block-kind assignment. -/
def trackAssignments (p : ℕ) : List (ℕ × ℕ) :=
  [0, 4, 6, 8].flatMap (fun a => (List.range p).map (fun m => (m, a)))

@[simp] theorem mem_trackAssignments (p m a : ℕ) :
    (m, a) ∈ trackAssignments p ↔ a ∈ [0, 4, 6, 8] ∧ m < p := by
  simp [trackAssignments, and_comm, eq_comm, and_or_left]

/-- Lookup is executable, and its key is unique even within each class. -/
def findAssignment (p j : ℕ) : Option (ℕ × ℕ) :=
  (trackAssignments p).find? (fun x => trackIndex p x.1 x.2 == j)

theorem findAssignment_spec (p m a : ℕ) (hp : 0 < p) (hm : m < p)
    (ha : a ∈ [0, 4, 6, 8]) :
    findAssignment p (trackIndex p m a) = some (m, a) := by
  unfold findAssignment
  have hmem : (m,a) ∈ trackAssignments p := by simp [ha, hm]
  cases hfind : (trackAssignments p).find?
      (fun x => trackIndex p x.1 x.2 == trackIndex p m a) with
  | none =>
    have hn := List.find?_eq_none.mp hfind (m,a) hmem
    simp at hn
  | some v =>
    have hv := List.mem_of_find?_eq_some hfind
    have hk := List.find?_some hfind
    obtain ⟨n, d⟩ := v
    simp only [mem_trackAssignments] at hv
    simp only [beq_iff_eq] at hk
    have hd : d = a := by
      by_contra hne
      exact distinct_track_classes p n m d a hp hv.2 hm hv.1 ha hne hk
    subst d
    have he : n = m := trackIndex_injective p n m a hp hv.2 hm ha hk
    simp [he]

/-- Short encodings of a bit queue, and the prescribed full ordinary read. -/
def shortBits (w : List Bool) : List Letter :=
  w.flatMap (fun bit => if bit then short1 else short0)

def ordinaryRead (p s m : ℕ) (v : List Bool) : List Letter :=
  (List.replicate p shortE).flatten ++ shortBits v ++
    List.replicate (s + (if m = 0 then 1 else 0) - 11*p - 11*v.length) c

def ordinaryRow (p s m : ℕ) (v : List Bool) : List Letter :=
  if m = 0 then (ordinaryRead p s m v).drop 1 else ordinaryRead p s m v

/-- The table implements G, padding, zero, one, and the exceptional row. -/
def assignedRow (p s h : ℕ) (app : ℕ → List Bool) (m a : ℕ) : List Letter :=
  if a = 0 then List.replicate s c
  else if a = 8 ∧ m = h then b :: List.replicate (s-1) c
  else ordinaryRow p s m (if a = 8 then app m else [])

def inputRow (p s : ℕ) (w : List Bool) : List Letter :=
  List.replicate (10*p-2) b ++ shortBits w ++
    List.replicate (s-(10*p-2)-11*w.length-11*p) c ++
    (List.replicate p shortE).flatten

/-- Concrete executable prescribed tracks, with defaults b. -/
def compiledTrack (p s h : ℕ) (app : ℕ → List Bool) (w : List Bool)
    (j : ℕ) : List Letter :=
  match findAssignment p j with
  | some (m, a) => assignedRow p s h app m a
  | none => if j = 10*p-1 then inputRow p s w else List.replicate s b

def compiledProduction (p s h : ℕ) (app : ℕ → List Bool) (w : List Bool) : List Letter :=
  assembleTracks (10*p) s (fun j k => (compiledTrack p s h app w j)[k]?.getD b)

theorem compiledTrack_assignment (p s h m a : ℕ) (app : ℕ → List Bool)
    (w : List Bool) (hp : 0 < p) (hm : m < p) (ha : a ∈ [0,4,6,8]) :
    compiledTrack p s h app w (trackIndex p m a) = assignedRow p s h app m a := by
  simp [compiledTrack, findAssignment_spec p m a hp hm ha]

theorem compiledProduction_length (p s h : ℕ) (app : ℕ → List Bool) (w : List Bool) :
    (compiledProduction p s h app w).length = s * (10*p) := by
  simp [compiledProduction]

/-- Every entry of every assigned row is actually stored in the production. -/
theorem compiledProduction_assignment_entry (p s h m a k : ℕ)
    (app : ℕ → List Bool) (w : List Bool) (hp : 0 < p) (hm : m < p)
    (ha : a ∈ [0,4,6,8]) (hk : k < s) :
    ∃ hi : k*(10*p) + trackIndex p m a < (compiledProduction p s h app w).length,
      (compiledProduction p s h app w)[k*(10*p) + trackIndex p m a]'hi =
        ((assignedRow p s h app m a)[k]?).getD b := by
  have hj : trackIndex p m a < 10*p := Nat.mod_lt _ (by omega)
  obtain ⟨hi, hv⟩ := assembleTracks_entry (10*p) s (trackIndex p m a) k
    (fun j k => (compiledTrack p s h app w j)[k]?.getD b) (by omega) hj hk
  refine ⟨hi, ?_⟩
  simpa [compiledProduction, compiledTrack_assignment p s h m a app w hp hm ha] using hv

/-- The input track and every even track are outside the four assigned classes. -/
theorem findAssignment_none_of_residue (p j : ℕ) (hp : 0 < p)
    (hr : j % 10 ∈ [0, 2, 4, 6, 8, 9]) : findAssignment p j = none := by
  unfold findAssignment
  apply List.find?_eq_none.mpr
  intro ⟨m,a⟩ hm
  simp only [mem_trackAssignments] at hm
  simp only [Bool.not_eq_true, beq_eq_false_iff_ne]
  intro heq
  have ht := track_residue p m a hp hm.2 (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm.1 with rfl | rfl | rfl | rfl <;> omega)
  rw [heq] at ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm hr
  rcases hm.1 with rfl | rfl | rfl | rfl <;>
    rcases hr with h | h | h | h | h | h <;> norm_num at ht <;> omega

theorem compiledTrack_input (p s h : ℕ) (app : ℕ → List Bool) (w : List Bool)
    (hp : 0 < p) : compiledTrack p s h app w (10*p-1) = inputRow p s w := by
  have hr : (10*p-1) % 10 = 9 := by
    have heq : 10*p-1 = 10*(p-1)+9 := by omega
    rw [heq, Nat.add_mod, Nat.mul_mod_right]
  simp [compiledTrack, findAssignment_none_of_residue p (10*p-1) hp (by simp [hr])]

theorem compiledTrack_even (p s h j : ℕ) (app : ℕ → List Bool) (w : List Bool)
    (hp : 0 < p) (heven : j % 2 = 0) :
    compiledTrack p s h app w j = List.replicate s b := by
  have hr : j % 10 ∈ [0,2,4,6,8,9] := by
    have hlt : j % 10 < 10 := Nat.mod_lt _ (by omega)
    have hm : j % 10 % 2 = 0 := by
      rw [Nat.mod_mod_of_dvd _ (by omega : 2 ∣ 10), heven]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  have hne : j ≠ 10*p-1 := by
    intro h; subst j
    have heq : 10*p-1 = 2*(5*p-1)+1 := by omega
    rw [heq] at heven
    simp at heven
  simp [compiledTrack, findAssignment_none_of_residue p j hp hr, hne]

@[simp] theorem shortBits_length (w : List Bool) : (shortBits w).length = 11*w.length := by
  induction w with
  | nil => simp [shortBits]
  | cons x xs ih =>
    cases x <;> simp [shortBits, short0, short1, List.replicate_succ] at ih ⊢ <;> omega

@[simp] theorem paddingShort_length (p : ℕ) :
    ((List.replicate p shortE).flatten).length = 11*p := by
  induction p with
  | zero => simp
  | succ p ih => simp [List.replicate_succ, shortE] at ih ⊢; omega

theorem ordinaryRead_length (p s m : ℕ) (v : List Bool)
    (hs : 11*p + 11*v.length ≤ s + (if m = 0 then 1 else 0)) :
    (ordinaryRead p s m v).length = s + (if m = 0 then 1 else 0) := by
  simp only [ordinaryRead, List.length_append, List.length_replicate,
    paddingShort_length, shortBits_length]
  omega

theorem ordinaryRow_length (p s m : ℕ) (v : List Bool)
    (hs : 11*p + 11*v.length ≤ s) : (ordinaryRow p s m v).length = s := by
  unfold ordinaryRow
  split
  · rename_i hm
    have hh := ordinaryRead_length p s m v (by omega)
    simp only [hm] at hh
    simp [hm, List.length_drop, hh]
  · rename_i hm
    simpa [hm] using ordinaryRead_length p s m v (by simp [hm]; omega)

theorem inputRow_length (p s : ℕ) (w : List Bool)
    (hs : (10*p-2) + 11*w.length + 11*p ≤ s) : (inputRow p s w).length = s := by
  simp only [inputRow, List.length_append, List.length_replicate,
    shortBits_length, paddingShort_length]
  omega

theorem inputRow_last (p s : ℕ) (w : List Bool) (hp : 0 < p) :
    (inputRow p s w).getLast? = some b := by
  have he : ((List.replicate p shortE).flatten).getLast? = some b := by
    cases p with
    | zero => omega
    | succ p =>
      rw [List.replicate_succ']
      simp [shortE, List.getLast?_append]
  simp [inputRow, List.getLast?_append, he]

theorem compiledProduction_input_entry (p s h k : ℕ)
    (app : ℕ → List Bool) (w : List Bool) (hp : 0 < p) (hk : k < s)
    (hs : (10*p-2) + 11*w.length + 11*p ≤ s) :
    ∃ hi : k*(10*p)+(10*p-1) < (compiledProduction p s h app w).length,
      (compiledProduction p s h app w)[k*(10*p)+(10*p-1)]'hi =
        (inputRow p s w)[k]'(by rw [inputRow_length p s w hs]; exact hk) := by
  have hj : 10*p-1 < 10*p := by omega
  obtain ⟨hi, hv⟩ := assembleTracks_entry (10*p) s (10*p-1) k
    (fun j k => (compiledTrack p s h app w j)[k]?.getD b) (by omega) hj hk
  refine ⟨hi, ?_⟩
  simpa [compiledProduction, compiledTrack_input p s h app w hp,
    List.getElem?_eq_getElem (by rw [inputRow_length p s w hs]; exact hk)] using hv

theorem compiledProduction_even_entry (p s h j k : ℕ)
    (app : ℕ → List Bool) (w : List Bool) (hp : 0 < p) (hj : j < 10*p)
    (heven : j % 2 = 0) (hk : k < s) :
    ∃ hi : k*(10*p)+j < (compiledProduction p s h app w).length,
      (compiledProduction p s h app w)[k*(10*p)+j]'hi = b := by
  obtain ⟨hi, hv⟩ := assembleTracks_entry (10*p) s j k
    (fun j k => (compiledTrack p s h app w j)[k]?.getD b) (by omega) hj hk
  refine ⟨hi, ?_⟩
  have hget : (List.replicate s b)[k]? = some b := by
    rw [List.getElem?_eq_getElem (l := List.replicate s b) (i := k) (by simpa using hk)]
    simp
  simpa [compiledProduction, compiledTrack_even p s h j app w hp heven, hget] using hv

/-- For every adequately padded input, the actual production ends in b. -/
theorem compiledProduction_last (p s h : ℕ) (app : ℕ → List Bool) (w : List Bool)
    (hp : 0 < p) (hs : (10*p-2) + 11*w.length + 11*p ≤ s) :
    (compiledProduction p s h app w).getLast? = some b := by
  have hspos : 0 < s := by omega
  have hj : 10*p-1 < 10*p := by omega
  obtain ⟨hi, hv⟩ := assembleTracks_entry (10*p) s (10*p-1) (s-1)
    (fun j k => (compiledTrack p s h app w j)[k]?.getD b) (by omega) hj (by omega)
  have hlast := inputRow_last p s w hp
  rw [List.getLast?_eq_getElem?, inputRow_length p s w hs] at hlast
  have hind : (s-1)*(10*p)+(10*p-1) = s*(10*p)-1 := by
    have h1 : s = (s-1)+1 := by omega
    conv_rhs => rw [h1]
    simp only [Nat.add_mul, one_mul]
    omega
  simp only [hind] at hi hv
  have hprod : (compiledProduction p s h app w)[s*(10*p)-1]? = some b := by
    rw [List.getElem?_eq_getElem (by simpa [compiledProduction] using hi)]
    change some ((assembleTracks (10*p) s
      (fun j k => (compiledTrack p s h app w j)[k]?.getD b))[s*(10*p)-1]'hi) = some b
    rw [hv, compiledTrack_input p s h app w hp, hlast]
    rfl
  simpa [List.getLast?_eq_getElem?, compiledProduction_length] using hprod

/-- The output has precisely the required Ub form; hence its designated input
is literally the suffix obtained by deleting the first β-1 letters. -/
theorem compiledProduction_suffix (p s h : ℕ) (app : ℕ → List Bool) (w : List Bool)
    (hp : 0 < p) (hs : (10*p-2) + 11*w.length + 11*p ≤ s) :
    ∃ U, compiledProduction p s h app w = U ++ [b] ∧
      (compiledProduction p s h app w).drop (10*p-1) = (U ++ [b]).drop (10*p-1) := by
  obtain ⟨U, hU⟩ := List.getLast?_eq_some_iff.mp (compiledProduction_last p s h app w hp hs)
  exact ⟨U, hU, by rw [hU]⟩

/-- Assigned row lengths are exact for all sufficiently large s, including
empty appendants and the exceptional halt row. -/
theorem assignedRow_length (p s h m a : ℕ) (app : ℕ → List Bool)
    (hs : 1 ≤ s) (ha : a ∈ [0,4,6,8])
    (hpad : 11*p + 11*(app m).length ≤ s) :
    (assignedRow p s h app m a).length = s := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · simp [assignedRow]
  · simpa [assignedRow] using ordinaryRow_length p s m [] (by simp; omega)
  · simpa [assignedRow] using ordinaryRow_length p s m [] (by simp; omega)
  · by_cases hmh : m = h
    · simp [assignedRow, hmh]; omega
    · simpa [assignedRow, hmh] using ordinaryRow_length p s m (app m) hpad

/-- The short description actually expands to the article's E/X blocks. -/
def bitBlocks (P : List Letter) (w : List Bool) : List Letter :=
  w.flatMap (fun bit => block P (if bit then 8 else 6))

@[simp] theorem morph_append (P u v : List Letter) :
    morph P (u ++ v) = morph P u ++ morph P v := by
  simp [morph]

@[simp] theorem morph_shortBits (P : List Letter) (w : List Bool) :
    morph P (shortBits w) = bitBlocks P w := by
  induction w with
  | nil => simp [morph, shortBits, bitBlocks]
  | cons bit w ih =>
    simp only [shortBits, bitBlocks] at ih
    cases bit <;>
      simp [shortBits, bitBlocks, morph_append, ih, (short_encodings P).2.2.2.2.1,
        (short_encodings P).2.2.2.2.2]

theorem morph_paddingShort (P : List Letter) (p : ℕ) :
    morph P ((List.replicate p shortE).flatten) =
      (List.replicate p (block P 4)).flatten := by
  induction p with
  | zero => simp [morph]
  | succ p ih =>
    simp [List.replicate_succ, ih, (short_encodings P).2.2.2.1]

theorem morph_replicate_c (P : List Letter) (n : ℕ) :
    morph P (List.replicate n c) = (List.replicate n P).flatten := by
  induction n with
  | zero => simp [morph]
  | succ n ih =>
    simp only [List.replicate_succ, List.flatten_cons]
    change P ++ morph P (List.replicate n c) = P ++ (List.replicate n P).flatten
    rw [ih]

/-- Exact output for the complete ordinary read word, including empty v. -/
theorem morph_ordinaryRead (P : List Letter) (p s m : ℕ) (v : List Bool) :
    morph P (ordinaryRead p s m v) =
      (List.replicate p (block P 4)).flatten ++ bitBlocks P v ++
      (List.replicate (s + (if m = 0 then 1 else 0) - 11*p - 11*v.length) P).flatten := by
  simp [ordinaryRead, morph_paddingShort, morph_replicate_c]

/-- An explicit effective lower bound suffices simultaneously for all rows.
There is no congruence restriction in this bound; it applies to every s above it. -/
def paddingBound (p : ℕ) (app : ℕ → List Bool) (w : List Bool) : ℕ :=
  2*(10*p)+3 + (10*p-2) + 11*w.length + 11*p +
    11 * ∑ m ∈ Finset.range p, (app m).length

theorem paddingBound_sufficient (p s : ℕ) (app : ℕ → List Bool) (w : List Bool)
    (hp : 0 < p) (hs : paddingBound p app w ≤ s) :
    2*(10*p)+3 ≤ s ∧ (10*p-2)+11*w.length+11*p ≤ s ∧
      ∀ m < p, 11*p+11*(app m).length ≤ s := by
  unfold paddingBound at hs
  refine ⟨by omega, by omega, ?_⟩
  intro m hm
  have hmle : (app m).length ≤ ∑ k ∈ Finset.range p, (app k).length :=
    Finset.single_le_sum (f := fun k => (app k).length) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hm)
  have hmle' := Nat.mul_le_mul_left 11 hmle
  omega

/-- A crossing deletion can legally consume the last part of a block and
spill into the material behind it, provided that material is long enough. -/
theorem crossing_step {α : Type} (β : ℕ) (prod : α → List α)
    (a : α) (rest waiting : List α)
    (hshort : (a :: rest).length ≤ β) (hlen : β ≤ (a :: rest ++ waiting).length) :
    TagStep β prod (a :: rest ++ waiting)
      (waiting.drop (β - (a :: rest).length) ++ prod a) := by
  refine ⟨a, rest ++ waiting, rfl, hlen, ?_⟩
  change waiting.drop (β - (a :: rest).length) ++ prod a =
    ((a :: rest) ++ waiting).drop β ++ prod a
  rw [List.drop_append, List.drop_eq_nil_of_le hshort]
  simp

/-! Residual safety for the concrete ordinary tape and counter encodings. -/

/-- A word with exactly one 1, at position `n`, and total length `len`,
provided `n < len`. -/
def spike (n len : ℕ) : List Bool :=
  List.replicate n false ++ true :: List.replicate (len - n - 1) false

lemma spike_length (n len : ℕ) (hn : n < len) : (spike n len).length = len := by
  simp [spike]; omega

lemma spike_true_index (n len k : ℕ) (hn : n < len)
    (hk : k < (spike n len).length) (ht : (spike n len)[k] = true) : k = n := by
  unfold spike at hk ht
  by_cases hkn : k < n
  · have hv : (List.replicate n false ++ true :: List.replicate (len - n - 1) false)[k] = false := by
      rw [List.getElem_append_left (by simpa using hkn)]
      simp
    rw [hv] at ht
    contradiction
  · by_cases he : k = n
    · exact he
    · have hnk : n + 1 ≤ k := by omega
      have hv : (List.replicate n false ++ true :: List.replicate (len - n - 1) false)[k] = false := by
        rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_replicate]
        have hkpos : 0 < k - n := by omega
        simp [List.getElem_cons, show k - n ≠ 0 by omega]
      rw [hv] at ht
      contradiction

/-- All ones occur in the first three positions modulo `z`, and the word
has a whole number of z-blocks. This includes arbitrary mixtures of tape and
counter words, not just a pre-selected counter length. -/
def ResidualObjects (z : ℕ) (w : List Bool) : Prop :=
  w.length % z = 0 ∧ ∀ k (hk : k < w.length), w[k] = true → k % z ≤ 2

lemma residualObjects_nil (z : ℕ) : ResidualObjects z [] := by
  simp [ResidualObjects]

lemma residualObjects_append (z : ℕ) {u v : List Bool}
    (hu : ResidualObjects z u) (hv : ResidualObjects z v) :
    ResidualObjects z (u ++ v) := by
  obtain ⟨huLen, huOne⟩ := hu
  obtain ⟨hvLen, hvOne⟩ := hv
  constructor
  · simp [List.length_append, Nat.add_mod, huLen, hvLen]
  · intro k hk ht
    by_cases hku : k < u.length
    · have ht' : u[k] = true := by
        simpa [List.getElem_append_left hku] using ht
      exact huOne k hku ht'
    · have hle : u.length ≤ k := by omega
      have hvk : k - u.length < v.length := by simp only [List.length_append] at hk; omega
      have ht' : v[k - u.length] = true := by
        simpa [List.getElem_append_right hle] using ht
      have hv' := hvOne (k - u.length) hvk ht'
      have heq : k = u.length + (k - u.length) := by omega
      rw [heq, Nat.add_mod, huLen, Nat.zero_add, Nat.mod_mod]
      exact hv'

lemma residualObjects_spike (z n : ℕ) (hz : 3 ≤ z) (hn : n ≤ 2)
    (mult : ℕ) (hm : 0 < mult) : ResidualObjects z (spike n (mult * z)) := by
  have hlt : n < mult * z := by nlinarith
  constructor
  · rw [spike_length n (mult * z) hlt]; simp
  · intro k hk ht
    have hkn := spike_true_index n (mult * z) k hlt hk ht
    rw [hkn, Nat.mod_eq_of_lt (by omega)]
    exact hn

/-- Ordinary tape symbols are p=2z long, while counter words are z long. -/
inductive ResidualObject where
  | tapeA | tapeB | counter
  deriving DecidableEq, Repr

def residualObjectWord (z : ℕ) : ResidualObject → List Bool
  | .tapeA => spike 1 (2 * z)
  | .tapeB => spike 2 (2 * z)
  | .counter => spike 0 z

def residualWord (z : ℕ) (objects : List ResidualObject) : List Bool :=
  objects.flatMap (residualObjectWord z)

theorem residualWord_safe (z : ℕ) (hz : 3 ≤ z) (objects : List ResidualObject) :
    ResidualObjects z (residualWord z objects) := by
  induction objects with
  | nil => exact residualObjects_nil z
  | cons obj objects ih =>
    apply residualObjects_append z _ ih
    cases obj with
    | tapeA => exact residualObjects_spike z 1 hz (by omega) 2 (by omega)
    | tapeB => exact residualObjects_spike z 2 hz (by omega) 2 (by omega)
    | counter => simpa [residualObjectWord] using residualObjects_spike z 0 hz (by omega) 1 (by omega)

/-- Every queue can be consumed for at least its original length: appended
bits stay behind it, including for empty appendants. -/
theorem cyclic_run_exists_through_prefix (P : CyclicProgram) (c : CyclicConfig P)
    (n : ℕ) (hn : n ≤ c.queue.length) : ∃ d, CyclicRun P n c d := by
  induction n generalizing c with
  | zero => exact ⟨c, CyclicRun.zero c⟩
  | succ n ih =>
    cases hc : c.queue with
    | nil => simp [hc] at hn
    | cons bit tail =>
      let d : CyclicConfig P := ⟨advancePC P c.pc,
        tail ++ (if bit then P.appendant c.pc else [])⟩
      have hstep : CyclicStep P c d := by
        cases c with
        | mk pc queue =>
          simp only at hc
          subst queue
          exact CyclicStep.read pc bit tail
      have hlen : n ≤ d.queue.length := by
        simp only [d, List.length_append]
        simp only [hc, List.length_cons] at hn
        omega
      obtain ⟨e, he⟩ := ih d hlen
      exact ⟨e, CyclicRun.cons hstep he⟩

/-- The old residual queue in the halt paragraph: the tail of the state
codeword followed by arbitrary complete tape/counter objects. -/
def haltResidual (z h : ℕ) (objects : List ResidualObject) : List Bool :=
  List.replicate (2 * z - h - 1) false ++ residualWord z objects

/-- For the actual encodings, the position test needed by the general
queue lemma follows from the state word and the tape/counter word lengths.
No property of the program appendants is required. -/
theorem haltResidual_position_safe (P : CyclicProgram) (h : Fin P.period)
    (z : ℕ) (objects : List ResidualObject) (hp : P.period = 2 * z)
    (hhlo : 2 < h.val) (hhhi : h.val < z) :
    ∀ k < (haltResidual z h.val objects).length, ∀ t,
      (haltResidual z h.val objects).drop k = true :: t →
      ((advancePC P h).val + k) % P.period ≠ h.val := by
  have hz : 3 ≤ z := by omega
  have hinc : (advancePC P h).val = h.val + 1 := by
    simp only [advancePC]
    apply Nat.mod_eq_of_lt
    omega
  let n := 2 * z - h.val - 1
  have hn : h.val + 1 + n = 2 * z := by dsimp [n]; omega
  intro k hk t hdrop heq
  have hbit : (haltResidual z h.val objects)[k] = true := by
    have hd := List.drop_eq_getElem_cons hk
    rw [hd] at hdrop
    exact (List.cons.inj hdrop).1
  unfold haltResidual at hk hbit
  by_cases hkn : k < n
  · have hf : (List.replicate (2 * z - h.val - 1) false ++ residualWord z objects)[k] = false := by
      rw [List.getElem_append_left (by simpa [n] using hkn)]
      simp
    rw [hf] at hbit
    contradiction
  · have hle : n ≤ k := by omega
    have hob : k - n < (residualWord z objects).length := by
      simp only [haltResidual, List.length_append, List.length_replicate] at hk
      omega
    have htrue : (residualWord z objects)[k - n] = true := by
      have ht := hbit
      rw [List.getElem_append_right (by simp [n]; omega)] at ht
      simpa [n] using ht
    have hsafe := (residualWord_safe z hz objects).2 (k - n) hob htrue
    have hmod : (k - n) % z = h.val := by
      have heq0 : (h.val + 1 + k) % (2 * z) = h.val := by
        simpa only [hinc, hp] using heq
      have heq' := congrArg (fun a : ℕ => a % z) heq0
      rw [Nat.mod_mod_of_dvd _ (by exact dvd_mul_left z 2 : z ∣ 2 * z),
        Nat.mod_eq_of_lt hhhi] at heq'
      have hkform : h.val + 1 + k = 2 * z + (k - n) := by omega
      rw [hkform] at heq'
      simpa [Nat.add_mod] using heq'
    omega

/-- After the halt-state bit fires, all of its old residual queue is
consumed by legal steps and none of the intervening pre-step configurations
fires the halt instruction, irrespective of the appendants. -/
theorem haltResidual_no_refiring (P : CyclicProgram) (h : Fin P.period)
    (z : ℕ) (objects : List ResidualObject) (hp : P.period = 2 * z)
    (hhlo : 2 < h.val) (hhhi : h.val < z) :
    let r := haltResidual z h.val objects
    ∃ d, CyclicRun P r.length ⟨advancePC P h, r ++ P.appendant h⟩ d ∧
      ∀ k < r.length, ∀ e,
        CyclicRun P k ⟨advancePC P h, r ++ P.appendant h⟩ e → ¬ Fires P h e := by
  dsimp only
  let r := haltResidual z h.val objects
  obtain ⟨d, hd⟩ := cyclic_run_exists_through_prefix P
    ⟨advancePC P h, r ++ P.appendant h⟩ r.length (by simp)
  refine ⟨d, hd, ?_⟩
  intro k hk e he
  exact no_firing_while_consuming P h (advancePC P h) r (P.appendant h)
    (haltResidual_position_safe P h z objects hp hhlo hhhi) he hk

/-- Advancing through a zero-only prefix does not depend on any appendant. -/
def shiftPC (P : CyclicProgram) (i : Fin P.period) (n : ℕ) : Fin P.period :=
  ⟨(i.val + n) % P.period, Nat.mod_lt _ P.positive⟩

lemma shiftPC_zero (P : CyclicProgram) (i : Fin P.period) : shiftPC P i 0 = i := by
  apply Fin.ext
  simp [shiftPC, Nat.mod_eq_of_lt i.isLt]

lemma shiftPC_advance (P : CyclicProgram) (i : Fin P.period) (n : ℕ) :
    shiftPC P (advancePC P i) n = shiftPC P i (n + 1) := by
  apply Fin.ext
  simp only [shiftPC, advancePC]
  simp [Nat.add_mod, Nat.add_comm, Nat.add_left_comm]

theorem cyclic_consume_zeros (P : CyclicProgram) (i : Fin P.period)
    (n : ℕ) (tail : List Bool) :
    CyclicRun P n ⟨i, List.replicate n false ++ tail⟩
      ⟨shiftPC P i n, tail⟩ := by
  induction n generalizing i with
  | zero => simpa [shiftPC_zero] using (CyclicRun.zero (⟨i, tail⟩ : CyclicConfig P))
  | succ n ih =>
    have hr := ih (advancePC P i)
    have hs : CyclicStep P ⟨i, false :: (List.replicate n false ++ tail)⟩
        ⟨advancePC P i, List.replicate n false ++ tail⟩ := by
      simpa using CyclicStep.read i false (List.replicate n false ++ tail)
    have hrun := CyclicRun.cons hs hr
    simpa [List.replicate_succ, shiftPC_advance] using hrun

/-- The numerical halt index and period in the Neary–Woods construction. -/
def nwZ (N : ℕ) : ℕ := 30 * N + 61
def nwH (N : ℕ) : ℕ := 30 * N + 20

theorem nw_halt_code_execution (P : CyclicProgram) (N : ℕ)
    (hp : P.period = 2 * nwZ N) (objects : List ResidualObject) :
    ∃ (h : Fin P.period), h.val = nwH N ∧
      CyclicRun P (nwH N)
        ⟨⟨0, P.positive⟩, spike (nwH N) P.period ++ residualWord (nwZ N) objects⟩
        ⟨h, true :: haltResidual (nwZ N) (nwH N) objects⟩ ∧
      (∀ k < nwH N, ∀ e,
        CyclicRun P k
          ⟨⟨0, P.positive⟩, spike (nwH N) P.period ++ residualWord (nwZ N) objects⟩ e →
        ¬ Fires P h e) ∧
      Fires P h ⟨h, true :: haltResidual (nwZ N) (nwH N) objects⟩ ∧
      CyclicStep P ⟨h, true :: haltResidual (nwZ N) (nwH N) objects⟩
        ⟨advancePC P h, haltResidual (nwZ N) (nwH N) objects ++ P.appendant h⟩ ∧
      ∃ d, CyclicRun P (haltResidual (nwZ N) (nwH N) objects).length
          ⟨advancePC P h,
            haltResidual (nwZ N) (nwH N) objects ++ P.appendant h⟩ d ∧
        ∀ k < (haltResidual (nwZ N) (nwH N) objects).length, ∀ e,
          CyclicRun P k ⟨advancePC P h,
            haltResidual (nwZ N) (nwH N) objects ++ P.appendant h⟩ e →
          ¬ Fires P h e := by
  have hh : nwH N < P.period := by rw [hp]; dsimp [nwH, nwZ]; omega
  let h : Fin P.period := ⟨nwH N, hh⟩
  have hshift : shiftPC P ⟨0, P.positive⟩ (nwH N) = h := by
    apply Fin.ext
    simp [shiftPC, h, Nat.mod_eq_of_lt hh]
  refine ⟨h, rfl, ?_, ?_, ⟨rfl, _, rfl⟩, ?_, ?_⟩
  · have hr := cyclic_consume_zeros P ⟨0, P.positive⟩ (nwH N)
      (true :: haltResidual (nwZ N) (nwH N) objects)
    simpa [spike, haltResidual, hp, hshift, List.append_assoc] using hr
  · intro k hk e run hf
    have hpc := cyclic_run_pc P run
    have hpc' : e.pc.val = k := by
      simpa [Nat.mod_eq_of_lt (show k < P.period by omega)] using hpc
    have := congrArg Fin.val hf.1
    simp only [h] at this
    omega
  · exact firing_step_leaves_residual P h _
  · have hr := haltResidual_no_refiring P h (nwZ N) objects hp
      (by dsimp [h, nwH]; omega) (by dsimp [h, nwH, nwZ]; omega)
    simpa [h] using hr

#print axioms cyclic_consume_zeros
#print axioms nw_halt_code_execution
#print axioms residualWord_safe
#print axioms haltResidual_position_safe
#print axioms haltResidual_no_refiring

#print axioms cyclic_run_preserves_unread_prefix
#print axioms short_encodings
#print axioms arbitrarily_large_allowed_padding
#print axioms offset_injective
#print axioms no_firing_while_consuming
#print axioms traverse_full_chunks
#print axioms all_b_eventually_short
#print axioms assembleTracks_entry
#print axioms distinct_track_classes
#print axioms trackIndex_injective
#print axioms findAssignment_spec
#print axioms compiledProduction_assignment_entry
#print axioms compiledProduction_input_entry
#print axioms compiledProduction_even_entry
#print axioms compiledProduction_last
#print axioms assignedRow_length
#print axioms paddingBound_sufficient
#print axioms morph_ordinaryRead
#print axioms crossing_step

/-! Boundary data for the article's ordinary, non-halt-firing simulation.
The list of units is finite: no extra infinite reservoir is postulated. -/

inductive PendingUnit where
  | neutral
  | paddingGroup
  | bit (value : Bool)
  deriving DecidableEq, Repr

def unitWord (P : List Letter) (p : ℕ) : PendingUnit → List Letter
  | .neutral => P
  | .paddingGroup => (List.replicate p (block P 4)).flatten
  | .bit v => block P (if v then 8 else 6)

def pendingWord (P : List Letter) (p : ℕ) (us : List PendingUnit) : List Letter :=
  us.flatMap (unitWord P p)

def pendingBits (us : List PendingUnit) : List Bool :=
  us.flatMap (fun u => match u with | .bit v => [v] | _ => [])

def phaseOffset (p m : ℕ) : ℕ := (1 + 10 * p - 10 * m) % (10 * p)

/-- At a unit boundary, the whole physical word is precisely the finite
pending unit list with the already-consumed prefix of its first unit removed.
The bound forbids an offset which silently eats more than the first unit.
Padding groups contain exactly p E blocks; no lower bound on their number
or on the number of neutral units is assumed. -/
def Represents (P : CyclicProgram) (prodWord : List Letter)
    (cfg : CyclicConfig P) (word : List Letter) : Prop :=
  ∃ first rest, pendingBits (first :: rest) = cfg.queue ∧
    phaseOffset P.period cfg.pc.val < (unitWord prodWord P.period first).length ∧
    word = (pendingWord prodWord P.period (first :: rest)).drop
      (phaseOffset P.period cfg.pc.val)

@[simp] theorem pendingBits_append (u v : List PendingUnit) :
    pendingBits (u ++ v) = pendingBits u ++ pendingBits v := by
  simp [pendingBits]

@[simp] theorem pendingWord_append (P : List Letter) (p : ℕ) (u v : List PendingUnit) :
    pendingWord P p (u ++ v) = pendingWord P p u ++ pendingWord P p v := by
  simp [pendingWord]

/-- Output length contributed by fully traversed chunks. -/
theorem chunkOutput_length_lower {α : Type} (prod : α → List α)
    (cs : List (α × List α)) (hnonempty : ∀ a, 1 ≤ (prod a).length) :
    cs.length ≤ (chunkOutput prod cs).length := by
  induction cs with
  | nil => simp [chunkOutput]
  | cons x xs ih =>
    simp only [chunkOutput, List.flatMap_cons, List.length_append, List.length_cons] at *
    have h := hnonempty x.1
    omega

/-- The final deletion is legal even if the original waiting suffix is empty:
all but the last sample have already produced at least one letter each.
The exact resulting word records the spill into the waiting suffix followed
by the accumulated output, and is therefore composable. -/
theorem traverse_self_funded_crossing {α : Type} (β : ℕ) (prod : α → List α)
    (cs : List (α × List α)) (a : α) (rest waiting : List α)
    (hβ : 1 ≤ β) (hsize : ∀ x ∈ cs, (chunk x).length = β)
    (hshort : (a :: rest).length ≤ β)
    (hcount : β - 1 ≤ cs.length)
    (hnonempty : ∀ x, 1 ≤ (prod x).length) :
    TagRun β prod (cs.length + 1) (chunkWord cs ++ ((a :: rest) ++ waiting))
      ((waiting ++ chunkOutput prod cs).drop (β - (a :: rest).length) ++ prod a) := by
  have hlen := chunkOutput_length_lower prod cs hnonempty
  have hlegal : β ≤ ((a :: rest) ++ (waiting ++ chunkOutput prod cs)).length := by
    simp only [List.length_append, List.length_cons] at *
    omega
  have hrun := traverse_full_chunks β prod cs ((a :: rest) ++ waiting) hsize
  have hstep := crossing_step β prod a rest (waiting ++ chunkOutput prod cs) hshort hlegal
  have hlast : TagRun β prod 1
      ((a :: rest) ++ (waiting ++ chunkOutput prod cs))
      ((waiting ++ chunkOutput prod cs).drop (β - (a :: rest).length) ++ prod a) :=
    TagRun.cons hstep (TagRun.zero _)
  have appendRun : ∀ {n u v w}, TagRun β prod n u v → TagRun β prod 1 v w →
      TagRun β prod (n + 1) u w := by
    intro n u v w r
    induction r with
    | zero => intro r; simpa using r
    | @cons n u v t st r ih =>
      intro rlast
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using TagRun.cons st (ih rlast)
  apply appendRun hrun
  simpa [List.append_assoc] using hlast

/-- The binary system used by the compiler. -/
def binaryProduction (word : List Letter) (x : Letter) : List Letter :=
  if x = b then [b] else word

theorem binaryProduction_nonempty (word : List Letter) (h : 1 ≤ word.length)
    (x : Letter) : 1 ≤ (binaryProduction word x).length := by
  cases x <;> simp [binaryProduction, h]

/-- The compiler padding alone finances a final crossing after at least
s samples; there is no hypothesis that a waiting block is present. -/
theorem compiler_self_funded_crossing (p s h : ℕ) (app : ℕ → List Bool)
    (input : List Bool) (hp : 0 < p) (hpad : paddingBound p app input ≤ s)
    (cs : List (Letter × List Letter)) (a : Letter) (rest waiting : List Letter)
    (hsize : ∀ x ∈ cs, (chunk x).length = 10 * p)
    (hshort : (a :: rest).length ≤ 10 * p)
    (hsamples : s - 1 ≤ cs.length) :
    TagRun (10 * p) (binaryProduction (compiledProduction p s h app input))
      (cs.length + 1) (chunkWord cs ++ ((a :: rest) ++ waiting))
      ((waiting ++ chunkOutput (binaryProduction (compiledProduction p s h app input)) cs).drop
        (10 * p - (a :: rest).length) ++
          binaryProduction (compiledProduction p s h app input) a) := by
  have hb := (paddingBound_sufficient p s app input hp hpad).1
  have hw : 1 ≤ (compiledProduction p s h app input).length := by
    rw [compiledProduction_length]
    have : 1 ≤ s := by omega
    nlinarith
  apply traverse_self_funded_crossing
  · omega
  · exact hsize
  · exact hshort
  · omega
  · exact binaryProduction_nonempty _ hw

/-- Advancing through one ten-letter-overhead block has the exact wrapped
phase prescribed by the construction, including period one. -/
theorem phaseOffset_advance (p m : ℕ) (hp : 0 < p) (hm : m < p) :
    (phaseOffset p ((m + 1) % p) + 10) % (10 * p) = phaseOffset p m := by
  by_cases hw : m + 1 = p
  · have hmnext : (m + 1) % p = 0 := by rw [hw, Nat.mod_self]
    rw [hmnext]
    by_cases hz : m = 0
    · subst m
      have : p = 1 := by omega
      subst p
      decide
    · have ho := offset_positive p m (by omega) hm
      simp only [phaseOffset, offset_zero p hp, ho]
      have heq : 1 + 10 * (p - m) = 11 := by omega
      rw [heq, Nat.mod_eq_of_lt (by omega)]
  · have hnext : (m + 1) % p = m + 1 := Nat.mod_eq_of_lt (by omega)
    rw [hnext]
    have ho := offset_positive p (m + 1) (by omega) (by omega)
    by_cases hz : m = 0
    · subst m
      change (phaseOffset p 1 + 10) % (10 * p) = phaseOffset p 0
      rw [show phaseOffset p 0 = 1 from offset_zero p hp]
      rw [phaseOffset, offset_positive p 1 (by omega) (by omega)]
      have heq : 1 + 10 * (p - 1) + 10 = 1 + 10 * p := by omega
      rw [heq, Nat.add_mod, Nat.mod_self]
      simp [Nat.mod_eq_of_lt (by omega : 1 < 10 * p)]
    · have hprev := offset_positive p m (by omega) hm
      simp only [phaseOffset, ho, hprev]
      have heq : 1 + 10 * (p - (m + 1)) + 10 = 1 + 10 * (p - m) := by omega
      rw [heq, Nat.mod_eq_of_lt (by omega)]

/-- The physically sampled positions of a row-major production. -/
def sampleTrack (word : List Letter) (β s j : ℕ) : List Letter :=
  (List.range s).map (fun k => (word[k * β + j]?).getD b)

/-- Sampling all positions of a compiler-assigned track recovers the
entire assigned row, not merely each entry separately. -/
theorem sample_compiled_assigned_track (p s h m a : ℕ)
    (app : ℕ → List Bool) (input : List Bool) (hp : 0 < p) (hm : m < p)
    (ha : a ∈ [0, 4, 6, 8]) (hpad : paddingBound p app input ≤ s) :
    sampleTrack (compiledProduction p s h app input) (10 * p) s (trackIndex p m a) =
      assignedRow p s h app m a := by
  have hb := paddingBound_sufficient p s app input hp hpad
  have hr : (assignedRow p s h app m a).length = s :=
    assignedRow_length p s h m a app (by omega) ha (hb.2.2 m hm)
  apply List.ext_getElem
  · simp [sampleTrack, hr]
  · intro k hk₁ hk₂
    have hk : k < s := by simpa [sampleTrack] using hk₁
    obtain ⟨hi, hv⟩ := compiledProduction_assignment_entry p s h m a k app input hp hm ha hk
    have hrow : k < (assignedRow p s h app m a).length := by omega
    simpa [sampleTrack, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hrow] using hv

/-- Every entry offset used in the ordinary construction leaves enough
original material for at least s sampled positions, for G and E/X blocks.
Consequently at least s-1 complete chunks precede the crossing. -/
theorem compiler_samples_lower_bound (p s h m a : ℕ)
    (app : ℕ → List Bool) (input : List Bool) (hp : 0 < p) (hm : m < p)
    (ha : a ∈ [0, 4, 6, 8]) (hpad : paddingBound p app input ≤ s) :
    let W := if a = 0 then compiledProduction p s h app input
      else block (compiledProduction p s h app input) a
    s ≤ ((W.length - phaseOffset p m - 1) / (10 * p)) + 1 := by
  have hb := (paddingBound_sufficient p s app input hp hpad).1
  have hz : phaseOffset p m < 10 * p := Nat.mod_lt _ (by omega)
  have hs : 1 ≤ s := by omega
  have hlen : s * (10 * p) ≤
      (if a = 0 then compiledProduction p s h app input
       else block (compiledProduction p s h app input) a).length := by
    by_cases h : a = 0
    · simp [h, compiledProduction_length]
    · have ha' : a ≤ 10 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; omega
      simp [h, block_length _ _ ha', compiledProduction_length]
  dsimp only
  have hn : (s - 1) * (10 * p) ≤
      (if a = 0 then compiledProduction p s h app input
       else block (compiledProduction p s h app input) a).length - phaseOffset p m - 1 := by
    have heq : (s - 1) * (10 * p) + 10 * p = s * (10 * p) := by
      rw [← Nat.succ_mul]; congr 1; omega
    omega
  have hd := (Nat.le_div_iff_mul_le (show 0 < 10 * p by omega)).2 hn
  omega

/-- The offset is strictly within every possible pending unit for a
sufficiently padded compiled production. -/
theorem compiled_unit_offset_bound (p s h m : ℕ) (app : ℕ → List Bool)
    (input : List Bool) (hp : 0 < p) (hpad : paddingBound p app input ≤ s)
    (u : PendingUnit) :
    phaseOffset p m < (unitWord (compiledProduction p s h app input) p u).length := by
  have hb := (paddingBound_sufficient p s app input hp hpad).1
  have hz : phaseOffset p m < 10 * p := Nat.mod_lt _ (by omega)
  have hw : 10 * p ≤ (compiledProduction p s h app input).length := by
    rw [compiledProduction_length]
    have hs : 1 ≤ s := by omega
    nlinarith
  cases u with
  | neutral => simpa [unitWord] using (lt_of_lt_of_le hz hw)
  | bit v =>
    have ha : (if v then 8 else 6) ≤ 10 := by cases v <;> decide
    simp only [unitWord, block_length _ _ ha]
    omega
  | paddingGroup =>
    have hblock : (block (compiledProduction p s h app input) 4).length =
        (compiledProduction p s h app input).length + 10 := block_length _ 4 (by omega)
    simp only [unitWord, List.length_flatten, List.map_replicate, List.sum_replicate,
      nsmul_eq_mul, hblock]
    nlinarith

/-- The output word of the ordinary track is itself a finite list of legal
padding units and encoded bits. This includes empty appendants. -/
theorem ordinary_output_units (word : List Letter) (p s m : ℕ) (v : List Bool) :
    morph word (ordinaryRead p s m v) =
      pendingWord word p
        ([.paddingGroup] ++ v.map PendingUnit.bit ++
          List.replicate (s + (if m = 0 then 1 else 0) - 11 * p - 11 * v.length)
            PendingUnit.neutral) := by
  rw [morph_ordinaryRead]
  simp only [pendingWord, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.nil_append, unitWord]
  congr 2 <;> simp [bitBlocks, List.flatMap_map, Function.comp_def,
    List.map_replicate, unitWord]

/-- Reconstructing a represented boundary from a nonempty finite unit list
is uniform at every program phase; compiler padding discharges the offset
bound for the first unit. -/
theorem compiled_represents_boundary (P : CyclicProgram) (s h : ℕ)
    (input : List Bool) (app : ℕ → List Bool) (cfg : CyclicConfig P)
    (first : PendingUnit) (rest : List PendingUnit)
    (hpad : paddingBound P.period app input ≤ s)
    (hdecode : pendingBits (first :: rest) = cfg.queue) :
    Represents P (compiledProduction P.period s h app input) cfg
      ((pendingWord (compiledProduction P.period s h app input) P.period
        (first :: rest)).drop (phaseOffset P.period cfg.pc.val)) := by
  exact ⟨first, rest, hdecode,
    compiled_unit_offset_bound P.period s h cfg.pc.val app input P.positive hpad first, rfl⟩

/-- The ordinary output's padding has no decoded bits; only the selected
cyclic appendant is retained, including the empty case. -/
theorem ordinary_output_decodes (p s m : ℕ) (v : List Bool) :
    pendingBits ([.paddingGroup] ++ v.map PendingUnit.bit ++
      List.replicate (s + (if m = 0 then 1 else 0) - 11 * p - 11 * v.length)
        PendingUnit.neutral) = v := by
  simp [pendingBits, List.flatMap_append, List.flatMap_map, Function.comp_def,
    List.flatMap_replicate]

#print axioms compiled_represents_boundary
#print axioms compiled_unit_offset_bound
#print axioms ordinary_output_decodes
#print axioms compiler_samples_lower_bound
#print axioms sample_compiled_assigned_track
#print axioms ordinary_output_units
#print axioms binaryProduction_nonempty
#print axioms compiler_self_funded_crossing
#print axioms phaseOffset_advance
#print axioms pendingBits_append
#print axioms traverse_self_funded_crossing

end Pcp5Lean.Simulation
