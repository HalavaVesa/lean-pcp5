import Mathlib

/-!
A formalization of the terminal invariant and both directions of the
five-tile PCP reduction in PCP5_complete_proof2, Sections 3 and 4.
The definitions use actual lists and the article's tag-system step;
no undecidability or external simulation result is assumed.
-/

namespace Pcp5Lean

inductive Letter where
  | b | c
  deriving DecidableEq, Repr

open Letter

/-- The production of the restricted binary tag system. -/
def production (U : List Letter) : Letter → List Letter
  | b => [b]
  | c => U ++ [b]

/-- One legal tag step, deleting `β` letters and appending the production
    of the first letter. -/
def Step (β : ℕ) (U : List Letter) (w w' : List Letter) : Prop :=
  ∃ a rest, w = a :: rest ∧ β ≤ w.length ∧
    w' = w.drop β ++ production U a

/-- The dataword prescribed in Lemma 9, a suffix of `Ub`. -/
def initial (β : ℕ) (U : List Letter) : List Letter :=
  (U ++ [b]).drop (β - 1)

/-- Finite reachability by legal tag steps. -/
inductive Reachable (β : ℕ) (U : List Letter) : List Letter → Prop
  | initial : Reachable β U (initial β U)
  | next {w w'} : Reachable β U w → Step β U w w' → Reachable β U w'

/-- A word ends in `b` exactly when it has this form. -/
def EndsB (w : List Letter) : Prop := ∃ v, w = v ++ [b]

lemma production_ends_b (U : List Letter) (a : Letter) : EndsB (production U a) := by
  cases a with
  | b => exact ⟨[], rfl⟩
  | c => exact ⟨U, rfl⟩

lemma initial_ends_b (β : ℕ) (U : List Letter) (h : β - 1 ≤ U.length) :
    EndsB (initial β U) := by
  refine ⟨U.drop (β - 1), ?_⟩
  simp [initial, List.drop_append, Nat.sub_eq_zero_of_le h]

lemma step_ends_b {β : ℕ} {U : List Letter} {w w' : List Letter}
    (h : Step β U w w') : EndsB w' := by
  obtain ⟨a, rest, _, _, rfl⟩ := h
  obtain ⟨v, hv⟩ := production_ends_b U a
  refine ⟨w.drop β ++ v, ?_⟩
  simp [hv, List.append_assoc]

lemma beta_mod (β : ℕ) (hβ : 2 ≤ β) : β ≡ 1 [MOD β - 1] := by
  unfold Nat.ModEq
  have h : β = (β - 1) + 1 := by omega
  conv_lhs => rw [h]
  simp

lemma production_mod (β s : ℕ) (U : List Letter) (hβ : 2 ≤ β)
    (hs : s ≡ 1 [MOD β - 1]) (hlen : (U ++ [b]).length = s * β)
    (a : Letter) : (production U a).length ≡ 1 [MOD β - 1] := by
  cases a with
  | b => simp [production, Nat.ModEq]
  | c =>
    simp only [production, hlen]
    simpa using (hs.mul (beta_mod β hβ))

lemma step_length_mod {β s : ℕ} {U : List Letter} {w w' : List Letter}
    (hβ : 2 ≤ β) (hs : s ≡ 1 [MOD β - 1])
    (hlen : (U ++ [b]).length = s * β) (h : Step β U w w') :
    w'.length ≡ w.length [MOD β - 1] := by
  obtain ⟨a, rest, hw, hsize, rfl⟩ := h
  have hm := (Nat.ModEq.refl w.length).sub hsize (by omega : 1 ≤ w.length)
    (beta_mod β hβ)
  have hp := production_mod β s U hβ hs hlen a
  have hadd := hm.add hp
  simp only [List.length_append, List.length_drop]
  convert hadd using 1; omega

lemma initial_length_mod (β s : ℕ) (U : List Letter) (hβ : 2 ≤ β)
    (hs : s ≡ 1 [MOD β - 1]) (hlen : (U ++ [b]).length = s * β)
    (hsize : β - 1 ≤ (U ++ [b]).length) :
    (initial β U).length ≡ 1 [MOD β - 1] := by
  have hm : (U ++ [b]).length ≡ β [MOD β - 1] := by
    rw [hlen]
    simpa using hs.mul_right β
  have hd := hm.sub hsize (by omega : β - 1 ≤ β)
    (Nat.ModEq.refl (β - 1))
  simp only [initial, List.length_drop]
  convert hd using 1; omega

/-- Lemma `terminal`: every reachable word ends in `b` and has length
    congruent to 1 modulo the deletion number minus one. -/
theorem reachable_invariant (β s : ℕ) (U : List Letter) (hβ : 2 ≤ β)
    (hs : s ≡ 1 [MOD β - 1]) (hlen : (U ++ [b]).length = s * β)
    (hsize : β - 1 ≤ U.length) {w : List Letter} (hw : Reachable β U w) :
    EndsB w ∧ w.length ≡ 1 [MOD β - 1] := by
  induction hw with
  | initial =>
    exact ⟨initial_ends_b β U hsize,
      initial_length_mod β s U hβ hs hlen (by simp; omega)⟩
  | next hr st ih =>
    exact ⟨step_ends_b st, (step_length_mod hβ hs hlen st).trans ih.2⟩

/-- Among reachable words, a word is too short for a tag step iff it is `b`. -/
theorem halts_iff_b (β s : ℕ) (U : List Letter) (hβ : 2 ≤ β)
    (hs : s ≡ 1 [MOD β - 1]) (hlen : (U ++ [b]).length = s * β)
    (hsize : β - 1 ≤ U.length) {w : List Letter} (hw : Reachable β U w) :
    w.length < β ↔ w = [b] := by
  have ⟨⟨v, hv⟩, hm⟩ := reachable_invariant β s U hβ hs hlen hsize hw
  constructor
  · intro hshort
    have hpos : 1 ≤ w.length := by rw [hv]; simp
    have heq : w.length = 1 := by
      unfold Nat.ModEq at hm
      have hlt : w.length < β - 1 ∨ w.length = β - 1 := by omega
      rcases hlt with hlt | heq
      · rw [Nat.mod_eq_of_lt hlt] at hm
        by_cases htwo : β - 1 = 1
        · simp [htwo] at hm
          omega
        · have : 1 < β - 1 := by omega
          rw [Nat.mod_eq_of_lt this] at hm
          exact hm
      · rw [heq, Nat.mod_self] at hm
        have : β - 1 = 1 := by
          by_contra hn
          have : 1 < β - 1 := by omega
          rw [Nat.mod_eq_of_lt this] at hm
          omega
        omega
    rw [hv] at heq
    have : v = [] := by simpa using heq
    simp [hv, this]
  · rintro rfl
    simp only [List.length_cons, List.length_nil]
    omega

/-! Section 3: binary encoding, tiles, and the forward simulation identities. -/

/-- The article's encoding sends `b` to 10^β1 and `c` to 1. -/
def codeLetter (β : ℕ) : Letter → List Bool
  | b => [true] ++ List.replicate β false ++ [true]
  | c => [true]

def encode (β : ℕ) (w : List Letter) : List Bool :=
  w.flatMap (codeLetter β)

@[simp] lemma encode_append (β : ℕ) (v w : List Letter) :
    encode β (v ++ w) = encode β v ++ encode β w := by
  simp [encode]

@[simp] lemma encode_cons (β : ℕ) (a : Letter) (w : List Letter) :
    encode β (a :: w) = codeLetter β a ++ encode β w := by
  simp [encode]

@[simp] lemma encode_nil (β : ℕ) : encode β [] = [] := by simp [encode]

/-- Z(xb) from the article, parameterized by x. -/
def clean (β : ℕ) (x : List Letter) : List Bool :=
  encode β x ++ [true] ++ List.replicate β false

inductive Tile where
  | A | Bplus | Bminus | Cminus | F
  deriving DecidableEq, Repr

/-- Upper and lower words of the five tiles in equation (1). -/
def upper (β L : ℕ) (_U : List Letter) : Tile → List Bool
  | .A => [true]
  | .Bplus | .Bminus => codeLetter β b
  | .Cminus => [true]
  | .F => [true] ++ List.replicate β false ++ List.replicate L true

def lower (β L : ℕ) (U : List Letter) : Tile → List Bool
  | .A => [true] ++ encode β U ++ [true, false]
  | .Bplus => [true, true, false]
  | .Bminus | .Cminus => [false]
  | .F => List.replicate L true

def top (β L : ℕ) (U : List Letter) (ts : List Tile) : List Bool :=
  ts.flatMap (upper β L U)

def bottom (β L : ℕ) (U : List Letter) (ts : List Tile) : List Bool :=
  ts.flatMap (lower β L U)

def deleteTile : Letter → Tile
  | b => .Bminus
  | c => .Cminus

def ruleTile : Letter → Tile
  | b => .Bplus
  | c => .A

/-- The part before the final `b` of a production. -/
def productionPrefix (U : List Letter) : Letter → List Letter
  | b => []
  | c => U

lemma production_eq (U : List Letter) (a : Letter) :
    production U a = productionPrefix U a ++ [b] := by cases a <;> rfl

lemma top_deletions (β L : ℕ) (U v : List Letter) :
    top β L U (v.map deleteTile) = encode β v := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    change upper β L U (deleteTile a) ++ top β L U (v.map deleteTile) =
      codeLetter β a ++ encode β v
    rw [ih]
    cases a <;> rfl

lemma bottom_deletions (β L : ℕ) (U v : List Letter) :
    bottom β L U (v.map deleteTile) = List.replicate v.length false := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    change lower β L U (deleteTile a) ++ bottom β L U (v.map deleteTile) =
      List.replicate (v.length + 1) false
    rw [ih, List.replicate_succ]
    cases a <;> rfl

/-- The initialization group has the overhang claimed by Lemma `init`.
The hypothesis expresses that `deleted` is the first β-1 letters of U. -/
theorem initialization_identity (β L : ℕ) (deleted tail : List Letter)
    (hlen : deleted.length + 1 = β) :
    top β L (deleted ++ tail) (.A :: deleted.map deleteTile) ++ clean β tail =
      bottom β L (deleted ++ tail) (.A :: deleted.map deleteTile) := by
  simp only [top, bottom, List.flatMap_cons, upper, lower]
  change [true] ++ top β L (deleted ++ tail) (deleted.map deleteTile) ++ clean β tail =
    ([true] ++ encode β (deleted ++ tail) ++ [true, false]) ++
      bottom β L (deleted ++ tail) (deleted.map deleteTile)
  rw [top_deletions, bottom_deletions, encode_append]
  simp only [clean, ← List.append_assoc]
  rw [← hlen, List.replicate_succ]
  simp [List.append_assoc]

/-- The exact word identity for one simulation group (Lemma `step`).
The current word is `a :: deleted ++ tail ++ [b]`; the deleted prefix
has length β, and the successor is `tail ++ [b] ++ production U a`. -/
theorem step_identity (β L : ℕ) (U : List Letter) (a : Letter)
    (deleted tail : List Letter) (hlen : deleted.length + 1 = β) :
    top β L U (ruleTile a :: deleted.map deleteTile) ++
        clean β (tail ++ [b] ++ productionPrefix U a) =
      clean β (a :: (deleted ++ tail)) ++
        bottom β L U (ruleTile a :: deleted.map deleteTile) := by
  simp only [top, bottom, List.flatMap_cons]
  change (upper β L U (ruleTile a) ++ top β L U (deleted.map deleteTile)) ++
      clean β (tail ++ [b] ++ productionPrefix U a) =
    clean β (a :: (deleted ++ tail)) ++
      (lower β L U (ruleTile a) ++ bottom β L U (deleted.map deleteTile))
  rw [top_deletions, bottom_deletions]
  cases a <;> simp [upper, lower, ruleTile, productionPrefix, clean, codeLetter,
    encode_append, ← hlen, List.replicate_succ, List.append_assoc]

/-- The closing tile balances the overhang representing b. -/
theorem closing_identity (β L : ℕ) (U : List Letter) :
    upper β L U .F = clean β [] ++ lower β L U .F := by
  simp [upper, lower, clean]

/-- The identities for a step also cover the boundary case where the final
letter is itself deleted; here the entire old suffix is split at β−1. -/
theorem step_identity_general (β L : ℕ) (U : List Letter) (a : Letter)
    (xs deleted tail : List Letter) (hlen : deleted.length + 1 = β)
    (hsplit : xs ++ [b] = deleted ++ tail) :
    top β L U (ruleTile a :: deleted.map deleteTile) ++
        clean β (tail ++ productionPrefix U a) =
      clean β (a :: xs) ++ bottom β L U (ruleTile a :: deleted.map deleteTile) := by
  simp only [top, bottom, List.flatMap_cons]
  change (upper β L U (ruleTile a) ++ top β L U (deleted.map deleteTile)) ++
      clean β (tail ++ productionPrefix U a) =
    clean β (a :: xs) ++
      (lower β L U (ruleTile a) ++ bottom β L U (deleted.map deleteTile))
  rw [top_deletions, bottom_deletions]
  have hc : encode β xs ++ codeLetter β b = encode β deleted ++ encode β tail := by
    have hc := congrArg (encode β) hsplit
    simpa [encode_append, encode, List.flatMap_cons] using hc
  have hc2 := congrArg (fun z : List Bool => z ++
    encode β (productionPrefix U a) ++ [true] ++ List.replicate β false) hc
  cases a <;> simp [upper, lower, ruleTile, productionPrefix, clean, codeLetter,
    encode_append, ← hlen, List.replicate_succ, List.append_assoc] at hc2 ⊢ <;>
    exact hc2.symm

/-- The tiles emitted for one genuine tag step satisfy the overhang identity. -/
theorem one_step_forward (β L : ℕ) (U : List Letter) (hβ : 2 ≤ β)
    {w w' : List Letter} (hend : EndsB w) (hstep : Step β U w w') :
    ∃ x x' ts, w = x ++ [b] ∧ w' = x' ++ [b] ∧ ts ≠ [] ∧
      top β L U ts ++ clean β x' = clean β x ++ bottom β L U ts := by
  obtain ⟨x, rfl⟩ := hend
  obtain ⟨a, rest, hw, hlen, hw'⟩ := hstep
  cases x with
  | nil =>
    simp only [List.nil_append, List.length_cons, List.length_nil] at hlen
    omega
  | cons x xs =>
    simp only [List.cons_append, List.cons.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    let deleted := (xs ++ [b]).take (β - 1)
    let tail := (xs ++ [b]).drop (β - 1)
    have hlenxs : β - 1 ≤ (xs ++ [b]).length := by
      simp only [List.cons_append, List.length_cons] at hlen
      omega
    have hdel : deleted.length + 1 = β := by
      simp only [deleted, List.length_take, Nat.min_eq_left hlenxs]
      omega
    have hsplit : xs ++ [b] = deleted ++ tail := by
      exact (List.take_append_drop _ _).symm
    have hdrop : (x :: xs ++ [b]).drop β = tail := by
      change (x :: (xs ++ [b])).drop β = tail
      rw [List.drop_cons (by omega : 0 < β)]
    have hw'form : w' = (tail ++ productionPrefix U x) ++ [b] := by
      rw [hw', hdrop, production_eq]
      simp [List.append_assoc]
    refine ⟨x :: xs, tail ++ productionPrefix U x,
      ruleTile x :: deleted.map deleteTile, rfl, hw'form, by simp, ?_⟩
    exact step_identity_general β L U x xs deleted tail hdel hsplit

@[simp] lemma top_append (β L : ℕ) (U : List Letter) (ts us : List Tile) :
    top β L U (ts ++ us) = top β L U ts ++ top β L U us := by
  simp [top]

@[simp] lemma bottom_append (β L : ℕ) (U : List Letter) (ts us : List Tile) :
    bottom β L U (ts ++ us) = bottom β L U ts ++ bottom β L U us := by
  simp [bottom]

/-- A solution to the actual five-tile instance. -/
def Solution (β L : ℕ) (U : List Letter) (ts : List Tile) : Prop :=
  ts ≠ [] ∧ top β L U ts = bottom β L U ts

/-- The forward direction of the PCP reduction: every terminating
restricted tag computation gives a solution to the five binary tiles.
Unlike the converse, this direction needs no bound on L. -/
theorem halting_implies_solution (β L : ℕ) (U : List Letter) (hβ : 2 ≤ β)
    (hsize : β - 1 ≤ U.length) (hhalt : Reachable β U [b]) :
    ∃ ts, Solution β L U ts := by
  have hforward : ∀ w, Reachable β U w →
      ∃ x ts, w = x ++ [b] ∧ ts ≠ [] ∧
        bottom β L U ts = top β L U ts ++ clean β x := by
    intro w hw
    induction hw with
    | initial =>
      let deleted := U.take (β - 1)
      let tail := U.drop (β - 1)
      have hsplit : U = deleted ++ tail := (List.take_append_drop _ _).symm
      have hdel : deleted.length + 1 = β := by
        simp only [deleted, List.length_take, Nat.min_eq_left hsize]
        omega
      have hinit : initial β U = tail ++ [b] := by
        simp [initial, List.drop_append, Nat.sub_eq_zero_of_le hsize, tail]
      refine ⟨tail, .A :: deleted.map deleteTile, hinit, by simp, ?_⟩
      have hid := initialization_identity β L deleted tail hdel
      rw [← hsplit] at hid
      exact hid.symm
    | @next w w' hr st ih =>
      obtain ⟨x, ts, hw, hne, hh⟩ := ih
      have hend : EndsB w := ⟨x, hw⟩
      obtain ⟨y, y', us, hy, hy', hune, hid⟩ :=
        one_step_forward β L U hβ hend st
      have heq : x = y := by
        rw [hw] at hy
        exact List.append_cancel_right hy
      subst y
      refine ⟨y', ts ++ us, hy', by simp [hne], ?_⟩
      rw [bottom_append, top_append, hh]
      calc
        (top β L U ts ++ clean β x) ++ bottom β L U us =
            top β L U ts ++ (clean β x ++ bottom β L U us) := by simp [List.append_assoc]
        _ = top β L U ts ++ (top β L U us ++ clean β y') := by rw [hid]
        _ = (top β L U ts ++ top β L U us) ++ clean β y' := by simp [List.append_assoc]
  obtain ⟨x, ts, hx, hne, hh⟩ := hforward [b] hhalt
  have hxnil : x = [] := by
    cases x with
    | nil => rfl
    | cons a xs => simp at hx
  subst x
  refine ⟨ts ++ [.F], ?_, ?_⟩
  · simp
  · rw [top_append, bottom_append, hh]
    simp only [top, bottom, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [closing_identity]
    simp [List.append_assoc]

/-- If the designated computation reaches a short word, then the
five-tile instance is solvable under the article's length assumptions. -/
theorem short_halt_implies_solution (β s L : ℕ) (U : List Letter) (hβ : 2 ≤ β)
    (hs : s ≡ 1 [MOD β - 1]) (hlen : (U ++ [b]).length = s * β)
    (hsize : β - 1 ≤ U.length) {w : List Letter} (hw : Reachable β U w)
    (hshort : w.length < β) : ∃ ts, Solution β L U ts := by
  have heq := (halts_iff_b β s U hβ hs hlen hsize hw).mp hshort
  subst w
  exact halting_implies_solution β L U hβ hsize hw

/-! Section 4: prerequisites for reasoning about arbitrary solution prefixes. -/

/-- At any cut of a solution the upper and lower prefixes are comparable. -/
theorem solution_prefix_comparable {β L : ℕ} {U : List Letter}
    {p q : List Tile} (h : Solution β L U (p ++ q)) :
    top β L U p <+: bottom β L U p ∨ bottom β L U p <+: top β L U p := by
  have heq := h.2
  rw [top_append, bottom_append, List.append_eq_append_iff] at heq
  rcases heq with ⟨xs, h1, h2⟩ | ⟨xs, h1, h2⟩
  · exact Or.inl ⟨xs, h1.symm⟩
  · exact Or.inr ⟨xs, h1.symm⟩

/-- Given a lower overhang at a cut, the next upper tile and the overhang
    followed by that tile's lower word must be prefix-comparable. -/
theorem solution_next_comparable {β L : ℕ} {U : List Letter}
    {p q : List Tile} {t : Tile} {z : List Bool}
    (h : Solution β L U (p ++ t :: q))
    (hz : bottom β L U p = top β L U p ++ z) :
    upper β L U t <+: z ++ lower β L U t ∨
      z ++ lower β L U t <+: upper β L U t := by
  have hcmp := solution_prefix_comparable (p := p ++ [t]) (q := q) (by
    simpa [List.append_assoc] using h)
  rw [top_append, bottom_append, hz] at hcmp
  simp only [show top β L U [t] = upper β L U t by simp [top],
    show bottom β L U [t] = lower β L U t by simp [bottom],
    List.append_assoc, List.prefix_append_right_inj] at hcmp
  exact hcmp

/-- All contiguous runs of `c` have length at most `N`. -/
def RunsBound (N : ℕ) (w : List Letter) : Prop :=
  ∀ n, List.replicate n c <:+: w → n ≤ N

lemma runsBound_infix {N : ℕ} {v w : List Letter}
    (hv : v <:+: w) (hw : RunsBound N w) : RunsBound N v := by
  intro n hn
  exact hw n (hn.trans hv)

lemma runsBound_length (w : List Letter) : RunsBound w.length w := by
  intro n h
  simpa using h.length_le

lemma endsB_no_c_suffix {w v : List Letter} (hw : EndsB w)
    (hv : v <:+ w) (hne : v ≠ []) : v ≠ List.replicate v.length c := by
  intro hc
  obtain ⟨x, rfl⟩ := hw
  obtain ⟨y, hy⟩ := List.suffix_iff_exists_eq_append.mp hv
  have hlast : v.getLast? = some b := by
    have he := congrArg List.getLast? hy
    simp only [List.getLast?_append] at he
    cases v with
    | nil => contradiction
    | cons a as =>
      simp only [List.getLast?_cons] at he ⊢
      simpa using he.symm
  rw [hc] at hlast
  cases hlen : v.length with
  | zero => simp [hlen] at hlast
  | succ n => simp [hlen, List.getLast?_replicate] at hlast

/-- Runs cannot straddle an append boundary when the left word ends in b. -/
lemma runsBound_append {N : ℕ} {v w : List Letter} (hv : RunsBound N v)
    (hw : RunsBound N w) (hend : EndsB v) : RunsBound N (v ++ w) := by
  intro n hn
  rcases List.infix_append_iff_ne_nil.mp hn with h | h | ⟨a, d, ha, hd, heq, has, hdp⟩
  · exact hv n h
  · exact hw n h
  · have hrep := List.replicate_eq_append_iff.mp heq
    exact False.elim (endsB_no_c_suffix hend has ha hrep.2.1)

/-- The article's bound: no run of c's in any reachable word is longer
    than U (equivalently, |Ub|-1). -/
theorem reachable_runs_bound (β : ℕ) (U : List Letter)
    (hsize : β - 1 ≤ U.length) {w : List Letter} (hw : Reachable β U w) :
    RunsBound U.length w := by
  have hb : RunsBound U.length (U ++ [b]) := by
    intro n hn
    have h := hn.countP_le (p := fun x => decide (x = c))
    have hu := List.countP_le_length (p := fun x : Letter => decide (x = c)) (l := U)
    simp [List.countP_replicate, List.countP_append] at h
    omega
  have hsingle : RunsBound U.length [b] :=
    runsBound_infix (List.infix_append_right : [b] <:+: U ++ [b]) hb
  induction hw with
  | initial =>
    exact runsBound_infix (List.drop_suffix _ _).isInfix hb
  | @next w w' hr st ih =>
    obtain ⟨a, rest, heq, hlen, rfl⟩ := st
    have hdrop : RunsBound U.length (w.drop β) :=
      runsBound_infix (List.drop_suffix _ _).isInfix ih
    by_cases hd : w.drop β = []
    · simp only [hd, List.nil_append]
      cases a <;> simp only [production] <;> assumption
    · apply runsBound_append hdrop ?_ ?_
      · cases a <;> simp only [production] <;> assumption
      · have he : EndsB w := by
          induction hr with
          | initial => exact initial_ends_b β U hsize
          | next _ st _ => exact step_ends_b st
        obtain ⟨x, hx⟩ := he
        have hlast : (w.drop β).getLast? = some b := by
          rw [List.getLast?_drop, hx]
          simp only [List.getLast?_append, List.getLast?_cons, List.getLast?_nil,
            Option.getD_none]
          split
          · rename_i h
            have : w.drop β = [] := List.drop_eq_nil_of_le (by simpa [hx] using h)
            exact (hd this).elim
          · rfl
        exact List.getLast?_eq_some_iff.mp hlast

/-- Before the first zero in a clean encoding there is one initial 1,
    preceded by exactly the code letters of an initial run of c's. -/
lemma clean_first_zero (β : ℕ) (hβ : 1 ≤ β) (xs : List Letter) :
    ∃ r rest, List.replicate r c <+: xs ∧
      clean β xs = List.replicate (r + 1) true ++ false :: rest := by
  induction xs with
  | nil =>
    refine ⟨0, List.replicate (β - 1) false, ?_, ?_⟩
    · simp
    · cases β with
      | zero => omega
      | succ β => simp [clean, List.replicate_succ]
  | cons a xs ih =>
    cases a with
    | b =>
      refine ⟨0, List.replicate (β - 1) false ++ [true] ++ clean β xs, ?_, ?_⟩
      · simp
      · cases β with
        | zero => omega
        | succ β => simp [clean, codeLetter, List.replicate_succ, List.append_assoc]
    | c =>
      obtain ⟨r, rest, hp, he⟩ := ih
      refine ⟨r + 1, rest, ?_, ?_⟩
      · rw [List.replicate_succ]; exact List.cons_prefix_cons.mpr ⟨rfl, hp⟩
      · change true :: clean β xs = _
        rw [he]
        simp [List.replicate_succ, Nat.add_assoc]

/-- A zero after fewer than L ones prevents either word from being a
    prefix of the other; arbitrary trailing words cannot repair it. -/
lemma ones_zero_not_comparable (n L : ℕ) (rest tail : List Bool) (h : n < L) :
    ¬ (List.replicate L true ++ tail <+: List.replicate n true ++ false :: rest ∨
       List.replicate n true ++ false :: rest <+: List.replicate L true ++ tail) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show n + 1 ≤ L by omega)
  subst L
  rw [show n + 1 + k = n + (k + 1) by omega, List.replicate_add,
    List.replicate_succ]
  simp only [List.append_assoc, List.prefix_append_right_inj]
  simp

/-- Lemma 7, for an arbitrary continuation after the closing tile. The
    comparison is made inside the existing overhang, not just at equality. -/
theorem solution_closing_forces_b (β L : ℕ) (U : List Letter)
    (hβ : 2 ≤ β) (hsize : β - 1 ≤ U.length) (hL : U.length + 2 < L)
    {p q : List Tile} {x : List Letter}
    (hsol : Solution β L U (p ++ .F :: q))
    (hz : bottom β L U p = top β L U p ++ clean β x)
    (hw : Reachable β U (x ++ [b])) : x = [] := by
  have hc := solution_next_comparable hsol hz
  have hb := reachable_runs_bound β U hsize hw
  cases x with
  | nil => rfl
  | cons a xs =>
    cases a with
    | c =>
      obtain ⟨r, rest, hp, he⟩ := clean_first_zero β (by omega) xs
      have hzform : clean β (c :: xs) = true :: true ::
          (List.replicate r true ++ false :: rest) := by
        change true :: clean β xs = _
        rw [he, List.replicate_succ]
        rfl
      rw [hzform] at hc
      cases β with
      | zero => omega
      | succ β =>
        simp [upper, lower, List.replicate_succ, List.append_assoc] at hc
    | b =>
      obtain ⟨r, rest, hp, he⟩ := clean_first_zero β (by omega) xs
      have hr : r ≤ U.length := by
        apply hb r
        exact hp.isInfix.trans ⟨[b], [b], rfl⟩
      have hbad := ones_zero_not_comparable (r + 2) L
        (rest ++ List.replicate L true) [] (by omega)
      have hzform : clean β (b :: xs) =
          ([true] ++ List.replicate β false) ++
            (List.replicate (r + 2) true ++ false :: rest) := by
        change (codeLetter β b ++ encode β xs) ++ [true] ++ List.replicate β false = _
        simp only [codeLetter]
        have ht : [true] ++ clean β xs = List.replicate (r + 2) true ++ false :: rest := by
          rw [he]
          simp [List.replicate_succ]
        simp only [clean] at ht
        simpa [List.append_assoc] using congrArg
          (fun z => ([true] ++ List.replicate β false) ++ z) ht
      rw [hzform] at hc
      simp only [upper, lower, List.append_assoc, List.prefix_append_right_inj] at hc
      exfalso
      apply hbad
      simpa only [List.append_nil, List.cons_append] using hc

/-- The first pair of an arbitrary solution is A. -/
theorem solution_starts_A (β L : ℕ) (U : List Letter)
    (hβ : 1 ≤ β) (hL : 2 ≤ L) {t : Tile} {q : List Tile}
    (h : Solution β L U (t :: q)) : t = .A := by
  have hc := solution_prefix_comparable (p := [t]) (q := q) (by simpa using h)
  cases β with
  | zero => omega
  | succ β =>
    cases L with
    | zero => omega
    | succ L =>
      cases L with
      | zero => omega
      | succ L =>
        cases t <;> simp_all [top, bottom, upper, lower, codeLetter,
          List.replicate_succ]

/-- The final pair of an arbitrary solution is F. -/
theorem solution_ends_F (β L : ℕ) (U : List Letter)
    (hL : 1 ≤ L) {p : List Tile} {t : Tile}
    (h : Solution β L U (p ++ [t])) : t = .F := by
  have hut : (upper β L U t).getLast? = some true := by
    apply List.getLast?_eq_some_iff.mpr
    cases t with
    | A => exact ⟨[], rfl⟩
    | Bplus | Bminus => exact ⟨[true] ++ List.replicate β false, rfl⟩
    | Cminus => exact ⟨[], rfl⟩
    | F =>
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L ≠ 0)
      refine ⟨([true] ++ List.replicate β false) ++ List.replicate k true, ?_⟩
      simp [upper, List.replicate_succ', List.append_assoc]
  have hlow : t ≠ .F → (lower β L U t).getLast? = some false := by
    intro ht
    apply List.getLast?_eq_some_iff.mpr
    cases t with
    | A => refine ⟨[true] ++ encode β U ++ [true], ?_⟩; simp [lower, List.append_assoc]
    | Bplus => exact ⟨[true, true], rfl⟩
    | Bminus | Cminus => exact ⟨[], rfl⟩
    | F => contradiction
  by_contra ht
  have hd := hlow ht
  have he := congrArg List.getLast? h.2
  rw [top_append, bottom_append] at he
  have ha : top β L U [t] = upper β L U t := by simp [top]
  have hb : bottom β L U [t] = lower β L U t := by simp [bottom]
  rw [ha, hb, List.getLast?_append, List.getLast?_append, hut, hd] at he
  simp at he

/-- A lower overhang beginning with 0 cannot occur at any cut of a
    solution: every nonempty upper tile word begins with 1. -/
theorem solution_no_zero_overhang (β L : ℕ) (U : List Letter)
    {p q : List Tile} {z : List Bool} (hsol : Solution β L U (p ++ q))
    (hz : bottom β L U p = top β L U p ++ false :: z) : False := by
  have he := hsol.2
  rw [top_append, bottom_append, hz, List.append_assoc] at he
  have he := List.append_cancel_left he
  cases q with
  | nil => simp [top, bottom] at he
  | cons t q =>
    cases t <;> simp [top, upper, codeLetter] at he

/-- A full encoded letter, followed by a 1, uniquely determines a
    deletion tile in any solution. The zero-overhang case looks beyond
    this tile, so the result applies to arbitrary continuations. -/
theorem deletion_tile_forced (β L : ℕ) (U : List Letter) (hβ : 1 ≤ β)
    {p q : List Tile} {t : Tile} {a : Letter} {z : List Bool}
    (hsol : Solution β L U (p ++ t :: q))
    (hz : bottom β L U p = top β L U p ++ codeLetter β a ++ true :: z)
    (ht : t = .Bminus ∨ t = .Cminus) : t = deleteTile a := by
  rcases ht with rfl | rfl <;> cases a
  · rfl
  · have hc := solution_next_comparable hsol (by simpa [List.append_assoc] using hz)
    cases β with
    | zero => omega
    | succ β => simp [upper, lower, codeLetter, List.replicate_succ] at hc
  · exfalso
    apply solution_no_zero_overhang β L U (p := p ++ [.Cminus]) (q := q)
      (z := List.replicate (β - 1) false ++ [true] ++ (true :: z) ++ [false])
    · simpa [List.append_assoc] using hsol
    · rw [top_append, bottom_append, hz]
      cases β with
      | zero => omega
      | succ β => simp [top, bottom, upper, lower, codeLetter, List.replicate_succ,
          List.append_assoc]
  · rfl

lemma encode_followed_by_one (β : ℕ) (xs : List Letter) (z : List Bool) :
    ∃ v, encode β xs ++ true :: z = true :: v := by
  cases xs with
  | nil => exact ⟨z, by simp⟩
  | cons a xs => cases a <;> simp [codeLetter, List.append_assoc]

/-- An arbitrary deletion group can only read the encoded letters in order.
    The overhang statement also tracks every zero added by that group. -/
theorem deletion_group_forced (β L : ℕ) (U : List Letter) (hβ : 1 ≤ β)
    (ds : List Tile) (xs : List Letter) {p q : List Tile} (z : List Bool)
    (hsol : Solution β L U (p ++ ds ++ q))
    (hz : bottom β L U p = top β L U p ++ (encode β xs ++ true :: z))
    (hlen : ds.length ≤ xs.length)
    (hdel : ∀ t ∈ ds, t = .Bminus ∨ t = .Cminus) :
    ds = (xs.take ds.length).map deleteTile ∧
    bottom β L U (p ++ ds) = top β L U (p ++ ds) ++
      (encode β (xs.drop ds.length) ++ true :: (z ++ List.replicate ds.length false)) := by
  induction ds generalizing xs p z with
  | nil => simp [hz]
  | cons t ds ih =>
    cases xs with
    | nil => simp at hlen
    | cons a xs =>
      obtain ⟨v, hv⟩ := encode_followed_by_one β xs z
      have hsol' : Solution β L U (p ++ t :: (ds ++ q)) := by
        simpa [List.append_assoc] using hsol
      have hz' : bottom β L U p = top β L U p ++ codeLetter β a ++ true :: v := by
        simpa [encode_cons, List.append_assoc, hv] using hz
      have ht := deletion_tile_forced β L U hβ hsol' hz' (hdel t (by simp))
      subst t
      have hnew : bottom β L U (p ++ [deleteTile a]) =
          top β L U (p ++ [deleteTile a]) ++
            (encode β xs ++ true :: (z ++ [false])) := by
        rw [bottom_append, top_append, hz]
        cases a <;> simp [top, bottom, upper, lower, deleteTile, codeLetter,
          encode_cons, List.append_assoc]
      have hsol'' : Solution β L U ((p ++ [deleteTile a]) ++ ds ++ q) := by
        simpa [List.append_assoc] using hsol
      have hdel' : ∀ t ∈ ds, t = .Bminus ∨ t = .Cminus := by
        intro t ht; exact hdel t (by simp [ht])
      have hr := ih xs (p := p ++ [deleteTile a]) (z := z ++ [false]) hsol'' hnew
        (by simpa using hlen) hdel'
      constructor
      · simpa using hr.1
      · simpa [List.append_assoc, List.replicate_succ] using hr.2

/-- Lemma 5 once the phase length and tile classes from Lemma 4 are known. -/
theorem solution_initial_group (β L : ℕ) (U : List Letter) (hβ : 2 ≤ β)
    (hsize : β - 1 ≤ U.length) {ds q : List Tile}
    (hsol : Solution β L U (.A :: ds ++ q))
    (hlen : ds.length = β - 1)
    (hdel : ∀ t ∈ ds, t = .Bminus ∨ t = .Cminus) :
    ds = (U.take (β - 1)).map deleteTile ∧
    bottom β L U (.A :: ds) = top β L U (.A :: ds) ++ clean β (U.drop (β - 1)) := by
  have hz : bottom β L U [.A] = top β L U [.A] ++ (encode β U ++ true :: [false]) := by
    simp [top, bottom, upper, lower]
  have hg := deletion_group_forced β L U (by omega) ds U (p := [.A]) (q := q)
    [false] (by simpa using hsol) hz (by omega) hdel
  constructor
  · simpa [hlen] using hg.1
  · have hr := hg.2
    rw [hlen] at hr
    have he : [false] ++ List.replicate (β - 1) false = List.replicate β false := by
      cases β with
      | zero => omega
      | succ β => simp [List.replicate_succ]
    simpa [clean, he] using hr

/-- At a nontrivial clean overhang, either production pair is forced
    by the first data letter, even with an arbitrary solution tail. -/
theorem rule_tile_forced (β L : ℕ) (U : List Letter) (hβ : 1 ≤ β)
    {p q : List Tile} {t : Tile} {a : Letter} {xs : List Letter}
    (hsol : Solution β L U (p ++ t :: q))
    (hz : bottom β L U p = top β L U p ++ clean β (a :: xs))
    (ht : t = .A ∨ t = .Bplus) : t = ruleTile a := by
  rcases ht with rfl | rfl <;> cases a
  · exfalso
    apply solution_no_zero_overhang β L U (p := p ++ [.A]) (q := q)
      (z := List.replicate (β - 1) false ++ [true] ++ clean β xs ++
        lower β L U .A)
    · simpa [List.append_assoc] using hsol
    · rw [top_append, bottom_append, hz]
      cases β with
      | zero => omega
      | succ β => simp [top, bottom, upper, lower, clean, codeLetter, List.replicate_succ,
          List.append_assoc]
  · rfl
  · rfl
  · have hc := solution_next_comparable hsol hz
    obtain ⟨r, rest, hp, he⟩ := clean_first_zero β hβ xs
    have hzform : clean β (c :: xs) = true :: true ::
        (List.replicate r true ++ false :: rest) := by
      change true :: clean β xs = _
      rw [he, List.replicate_succ]
      rfl
    rw [hzform] at hc
    cases β with
    | zero => omega
    | succ β => simp [upper, lower, codeLetter, List.replicate_succ] at hc

/-- Lemma 6, including deletion of the old final b, assuming the phase
    structure and that the current word is long enough for a step. -/
theorem solution_step_group (β L : ℕ) (U : List Letter) (hβ : 2 ≤ β)
    {p ds q : List Tile} {t : Tile} {a : Letter} {xs : List Letter}
    (hsol : Solution β L U (p ++ t :: ds ++ q))
    (hz : bottom β L U p = top β L U p ++ clean β (a :: xs))
    (hwlen : β ≤ (a :: xs ++ [b]).length)
    (ht : t = .A ∨ t = .Bplus)
    (hlen : ds.length = β - 1)
    (hdel : ∀ t ∈ ds, t = .Bminus ∨ t = .Cminus) :
    t = ruleTile a ∧ ds = ((xs ++ [b]).take (β - 1)).map deleteTile ∧
    ∃ x', Step β U (a :: xs ++ [b]) (x' ++ [b]) ∧
      bottom β L U (p ++ t :: ds) = top β L U (p ++ t :: ds) ++ clean β x' := by
  have hsol' : Solution β L U (p ++ t :: (ds ++ q)) := by
    simpa [List.append_assoc] using hsol
  have ht' := rule_tile_forced β L U (by omega) hsol' hz ht
  subst t
  let v := xs ++ [b] ++ productionPrefix U a
  have hnew : bottom β L U (p ++ [ruleTile a]) =
      top β L U (p ++ [ruleTile a]) ++ (encode β v ++ true :: [false]) := by
    rw [bottom_append, top_append, hz]
    cases a <;> simp [top, bottom, upper, lower, ruleTile, clean, codeLetter,
      productionPrefix, v, encode_append, List.append_assoc]
  have hsol'' : Solution β L U ((p ++ [ruleTile a]) ++ ds ++ q) := by
    simpa [List.append_assoc] using hsol
  have hvlen : ds.length ≤ v.length := by
    simp only [v, List.length_append, List.length_cons] at *
    omega
  have hg := deletion_group_forced β L U (by omega) ds v (p := p ++ [ruleTile a])
    (q := q) [false] hsol'' hnew hvlen hdel
  have hdlen : β - 1 ≤ (xs ++ [b]).length := by
    have hwlen' : β ≤ (xs ++ [b]).length + 1 := by simpa using hwlen
    omega
  have htake : v.take (β - 1) = (xs ++ [b]).take (β - 1) := by
    change ((xs ++ [b]) ++ productionPrefix U a).take (β - 1) = _
    rw [List.take_append, Nat.sub_eq_zero_of_le hdlen]
    simp
  have hdrop : v.drop (β - 1) = (xs ++ [b]).drop (β - 1) ++ productionPrefix U a := by
    change ((xs ++ [b]) ++ productionPrefix U a).drop (β - 1) = _
    rw [List.drop_append, Nat.sub_eq_zero_of_le hdlen]
    simp
  refine ⟨rfl, ?_, ?_⟩
  · simpa [hlen, htake] using hg.1
  · let x' := (xs ++ [b]).drop (β - 1) ++ productionPrefix U a
    refine ⟨x', ?_, ?_⟩
    · refine ⟨a, xs ++ [b], rfl, hwlen, ?_⟩
      have hdrop' : (a :: (xs ++ [b])).drop β = (xs ++ [b]).drop (β - 1) := by
        rw [List.drop_cons (by omega : 0 < β)]
      change x' ++ [b] = (a :: (xs ++ [b])).drop β ++ production U a
      rw [hdrop', production_eq]
      simp [x', List.append_assoc]
    · have he : [false] ++ List.replicate (β - 1) false = List.replicate β false := by
        cases β with
        | zero => omega
        | succ β => simp [List.replicate_succ]
      have hh := hg.2
      rw [hlen, hdrop] at hh
      simpa [clean, he, x', List.append_assoc] using hh

/-- The factorization claimed by Lemma 4 from a simulation boundary up
    through the first F. The suffix after F is completely unrestricted. -/
inductive Phased (β : ℕ) : List Tile → Prop
  | closing (q : List Tile) : Phased β (.F :: q)
  | group (t : Tile) (ds r : List Tile) :
      (t = .A ∨ t = .Bplus) → ds.length = β - 1 →
      (∀ d ∈ ds, d = .Bminus ∨ d = .Cminus) → Phased β r →
      Phased β (t :: ds ++ r)

/-- Once Lemma 4's phase factorization is supplied, the remaining converse
    follows for arbitrary tiles after the first F. -/
theorem phased_boundary_implies_halt (β s L : ℕ) (U : List Letter)
    (hβ : 2 ≤ β) (hs : s ≡ 1 [MOD β - 1])
    (hulen : (U ++ [b]).length = s * β) (hsize : β - 1 ≤ U.length)
    (hL : U.length + 2 < L) {r : List Tile} (hphase : Phased β r)
    {p : List Tile} {x : List Letter} (hsol : Solution β L U (p ++ r))
    (hz : bottom β L U p = top β L U p ++ clean β x)
    (hw : Reachable β U (x ++ [b])) : Reachable β U [b] := by
  induction hphase generalizing p x with
  | closing q =>
    have hx := solution_closing_forces_b β L U hβ hsize hL hsol hz hw
    simpa [hx] using hw
  | group t ds r ht hlen hdel hphase ih =>
    cases x with
    | nil => simpa using hw
    | cons a xs =>
      have hlong : β ≤ (a :: xs ++ [b]).length := by
        by_contra hn
        have he := (halts_iff_b β s U hβ hs hulen hsize hw).mp (by omega)
        simp at he
      have hs' : Solution β L U (p ++ t :: ds ++ r) := by
        simpa [List.append_assoc] using hsol
      have hg := solution_step_group β L U hβ hs' hz hlong ht hlen hdel
      obtain ⟨_, _, x', hstep, hz'⟩ := hg
      have hsol' : Solution β L U ((p ++ t :: ds) ++ r) := by
        simpa [List.append_assoc] using hsol
      exact ih hsol' hz' (Reachable.next hw hstep)

/-- A solution with the article's phase factorization implies halting.
    The factorization for every solution is established below. -/
theorem phased_solution_implies_halt (β s L : ℕ) (U : List Letter)
    (hβ : 2 ≤ β) (hs : s ≡ 1 [MOD β - 1])
    (hulen : (U ++ [b]).length = s * β) (hsize : β - 1 ≤ U.length)
    (hL : U.length + 2 < L) {ds r : List Tile}
    (hsol : Solution β L U (.A :: ds ++ r))
    (hlen : ds.length = β - 1)
    (hdel : ∀ d ∈ ds, d = .Bminus ∨ d = .Cminus) (hphase : Phased β r) :
    Reachable β U [b] := by
  have hg := solution_initial_group β L U hβ hsize hsol hlen hdel
  have hw : Reachable β U (U.drop (β - 1) ++ [b]) := by
    have hi := Reachable.initial (β := β) (U := U)
    simpa [initial, List.drop_append, Nat.sub_eq_zero_of_le hsize] using hi
  exact phased_boundary_implies_halt β s L U hβ hs hulen hsize hL hphase
    (p := .A :: ds) (by simpa [List.append_assoc] using hsol) hg.2 hw

/-- A scanner for the maximal zero blocks occurring in an upper word. -/
def zeroScan (β : ℕ) : ℕ → List Bool → Option ℕ
  | n, [] => some n
  | n, false :: w => zeroScan β (n + 1) w
  | n, true :: w => if n = 0 ∨ n = β then zeroScan β 0 w else none

lemma zeroScan_append (β n : ℕ) (v w : List Bool) :
    zeroScan β n (v ++ w) = (zeroScan β n v).bind (fun k => zeroScan β k w) := by
  induction v generalizing n with
  | nil => rfl
  | cons a v ih =>
    cases a <;> simp [zeroScan, ih]
    split <;> rfl

lemma zeroScan_zeros (β n k : ℕ) :
    zeroScan β n (List.replicate k false) = some (n + k) := by
  induction k generalizing n with
  | zero => simp [zeroScan]
  | succ k ih => simp [List.replicate_succ, zeroScan, ih, Nat.add_comm, Nat.add_left_comm]

lemma zeroScan_ones (β k : ℕ) : zeroScan β 0 (List.replicate k true) = some 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, zeroScan, ih]

lemma zeroScan_code (β : ℕ) (a : Letter) : zeroScan β 0 (codeLetter β a) = some 0 := by
  cases a <;> simp [codeLetter, zeroScan, zeroScan_append, zeroScan_zeros]

lemma zeroScan_encode (β : ℕ) (w : List Letter) : zeroScan β 0 (encode β w) = some 0 := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [encode_cons, zeroScan_append, zeroScan_code, ih]

lemma zeroScan_upper (β L : ℕ) (U : List Letter) (t : Tile) (hL : 1 ≤ L) :
    zeroScan β 0 (upper β L U t) = some 0 := by
  cases t <;> simp [upper, codeLetter, zeroScan, zeroScan_append, zeroScan_zeros]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L ≠ 0)
  simp [List.replicate_succ, zeroScan, zeroScan_ones]

/-- Equality forces the complete lower word to have the upper-word zero
    block structure. This is the global input to the phase argument. -/
theorem solution_zeroScan (β L : ℕ) (U : List Letter) {ts : List Tile}
    (hL : 1 ≤ L) (h : Solution β L U ts) : zeroScan β 0 (bottom β L U ts) = some 0 := by
  have ht : ∀ ts, zeroScan β 0 (top β L U ts) = some 0 := by
    intro ts
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      change zeroScan β 0 (upper β L U t ++ top β L U ts) = some 0
      simp [zeroScan_append, zeroScan_upper β L U t hL, ih]
  simpa [h.2] using ht ts

lemma zeroScan_lower_production (β L : ℕ) (U : List Letter) (r : List Bool)
    (t : Tile) (ht : t = .A ∨ t = .Bplus) :
    zeroScan β 0 (lower β L U t ++ r) = zeroScan β 1 r := by
  rcases ht with rfl | rfl
  · simp [lower, zeroScan, zeroScan_append, zeroScan_encode, List.append_assoc]
  · simp [lower, zeroScan]

lemma zeroScan_lower_deletion (β L n : ℕ) (U : List Letter) (r : List Bool)
    (t : Tile) (ht : t = .Bminus ∨ t = .Cminus) :
    zeroScan β n (lower β L U t ++ r) = zeroScan β (n + 1) r := by
  rcases ht with rfl | rfl <;> rfl

lemma zeroScan_non_deletion (β L n : ℕ) (U : List Letter) (r : List Bool)
    (t : Tile) (hL : 1 ≤ L) (ht : t = .A ∨ t = .Bplus ∨ t = .F)
    (hn : n ≠ 0) (hb : n ≠ β) : zeroScan β n (lower β L U t ++ r) = none := by
  rcases ht with rfl | rfl | rfl
  · simp [lower, zeroScan, hn, hb]
  · simp [lower, zeroScan, hn, hb]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L ≠ 0)
    simp [lower, List.replicate_succ, zeroScan, hn, hb]

lemma zeroScan_large (β L n : ℕ) (U : List Letter) (ts : List Tile)
    (hL : 1 ≤ L) (hn : β < n) : zeroScan β n (bottom β L U ts) ≠ some 0 := by
  induction ts generalizing n with
  | nil => simp [bottom, zeroScan]; omega
  | cons t ts ih =>
    change zeroScan β n (lower β L U t ++ bottom β L U ts) ≠ some 0
    cases t with
    | Bminus | Cminus =>
      rw [zeroScan_lower_deletion β L n U _ _ (by simp)]
      exact ih (n + 1) (by omega)
    | A | Bplus | F =>
      rw [zeroScan_non_deletion β L n U _ _ hL (by simp) (by omega) (by omega)]
      simp

/-- Scanner extraction of the β−1 deletion pairs after a production.
    F is included as a possible delimiter, so its first occurrence need
    not be the end of the solution. -/
theorem zeroScan_phase (β L : ℕ) (U : List Letter) (hβ : 1 ≤ β) (hL : 1 ≤ L)
    {ts : List Tile} (h : zeroScan β 1 (bottom β L U ts) = some 0) :
    ∃ ds r, ts = ds ++ r ∧ ds.length = β - 1 ∧
      (∀ d ∈ ds, d = .Bminus ∨ d = .Cminus) ∧
      ∃ t q, r = t :: q ∧ (t = .A ∨ t = .Bplus ∨ t = .F) ∧
        zeroScan β β (bottom β L U r) = some 0 := by
  have core : ∀ (ts : List Tile) (n : ℕ), 1 ≤ n →
      zeroScan β n (bottom β L U ts) = some 0 →
      ∃ ds r, ts = ds ++ r ∧ ds.length + n = β ∧
        (∀ d ∈ ds, d = .Bminus ∨ d = .Cminus) ∧
        ∃ t q, r = t :: q ∧ (t = .A ∨ t = .Bplus ∨ t = .F) ∧
          zeroScan β β (bottom β L U r) = some 0 := by
    intro ts
    induction ts with
    | nil =>
      intro n hn he
      simp [bottom, zeroScan] at he
      omega
    | cons t ts ih =>
      intro n hn he
      have hent : zeroScan β n (lower β L U t ++ bottom β L U ts) = some 0 := he
      by_cases hd : t = .Bminus ∨ t = .Cminus
      · rw [zeroScan_lower_deletion β L n U _ _ hd] at hent
        obtain ⟨ds, r, hs, hl, hds, hrest⟩ := ih (n + 1) (by omega) hent
        refine ⟨t :: ds, r, ?_, ?_, ?_, hrest⟩
        · simp [hs]
        · simp only [List.length_cons]; omega
        · intro d hd'
          simp only [List.mem_cons] at hd'
          rcases hd' with rfl | hd'
          · exact hd
          · exact hds d hd'
      · have ht : t = .A ∨ t = .Bplus ∨ t = .F := by cases t <;> simp_all
        have hnβ : n = β := by
          by_contra hne
          have hnone := zeroScan_non_deletion β L n U (bottom β L U ts) t hL ht (by omega) hne
          rw [hnone] at hent
          contradiction
        subst n
        exact ⟨[], t :: ts, by simp, by simp, by simp, t, ts, rfl, ht, he⟩
  obtain ⟨ds, r, he, hl, hd, hr⟩ := core ts 1 (by omega) h
  refine ⟨ds, r, he, by omega, hd, hr⟩

lemma zeroScan_delimiter_production (β L : ℕ) (U : List Letter) (r : List Tile)
    (t : Tile) (ht : t = .A ∨ t = .Bplus) :
    zeroScan β β (bottom β L U (t :: r)) = zeroScan β 1 (bottom β L U r) := by
  change zeroScan β β (lower β L U t ++ bottom β L U r) = _
  rcases ht with rfl | rfl
  · simp [lower, zeroScan, zeroScan_append, zeroScan_encode, List.append_assoc]
  · simp [lower, zeroScan]

/-- Extract every phase through the first F by induction on the remaining
    tile list, permitting an unrestricted suffix after that F. -/
theorem zeroScan_phased (β L : ℕ) (U : List Letter) (hβ : 1 ≤ β) (hL : 1 ≤ L)
    (r : List Tile) (h : zeroScan β β (bottom β L U r) = some 0)
    (hr : ∃ t q, r = t :: q ∧ (t = .A ∨ t = .Bplus ∨ t = .F)) : Phased β r := by
  induction r using (measure List.length).wf.induction with
  | h r ih =>
    obtain ⟨t, q, rfl, ht⟩ := hr
    rcases ht with ht | ht | ht
    · have hp : t = .A ∨ t = .Bplus := Or.inl ht
      have he : zeroScan β 1 (bottom β L U q) = some 0 := by
        rw [← zeroScan_delimiter_production β L U q t hp]
        exact h
      obtain ⟨ds, r, hq, hlen, hdel, hrest⟩ := zeroScan_phase β L U hβ hL he
      have hshort : r.length < (t :: q).length := by
        rw [hq, List.length_cons, List.length_append]
        omega
      obtain ⟨t', q', hr', ht', hscan⟩ := hrest
      have hphase := ih r hshort hscan ⟨t', q', hr', ht'⟩
      rw [hq]
      exact Phased.group t ds r hp hlen hdel hphase
    · have hp : t = .A ∨ t = .Bplus := Or.inr ht
      have he : zeroScan β 1 (bottom β L U q) = some 0 := by
        rw [← zeroScan_delimiter_production β L U q t hp]
        exact h
      obtain ⟨ds, r, hq, hlen, hdel, hrest⟩ := zeroScan_phase β L U hβ hL he
      have hshort : r.length < (t :: q).length := by
        rw [hq, List.length_cons, List.length_append]
        omega
      obtain ⟨t', q', hr', ht', hscan⟩ := hrest
      have hphase := ih r hshort hscan ⟨t', q', hr', ht'⟩
      rw [hq]
      exact Phased.group t ds r hp hlen hdel hphase
    · subst t
      exact Phased.closing q

/-- Lemma 4: every solution has the prescribed phase structure through
    its first F, while the suffix after that occurrence is arbitrary. -/
theorem solution_phase_factorization (β L : ℕ) (U : List Letter)
    (hβ : 2 ≤ β) (hL : 2 ≤ L) {ts : List Tile} (hsol : Solution β L U ts) :
    ∃ ds r, ts = .A :: ds ++ r ∧ ds.length = β - 1 ∧
      (∀ d ∈ ds, d = .Bminus ∨ d = .Cminus) ∧ Phased β r := by
  cases ts with
  | nil => exact (hsol.1 rfl).elim
  | cons t q =>
    have ht := solution_starts_A β L U (by omega) hL hsol
    subst t
    have hscan := solution_zeroScan β L U (by omega) hsol
    have hs : zeroScan β 1 (bottom β L U q) = some 0 := by
      change zeroScan β 0 (lower β L U .A ++ bottom β L U q) = some 0 at hscan
      rw [zeroScan_lower_production β L U _ .A (by simp)] at hscan
      exact hscan
    obtain ⟨ds, r, hq, hlen, hdel, t, q', hr, ht, hscan'⟩ :=
      zeroScan_phase β L U (by omega) (by omega) hs
    refine ⟨ds, r, ?_, hlen, hdel, ?_⟩
    · simp [hq]
    · exact zeroScan_phased β L U (by omega) (by omega) r hscan' ⟨t, q', hr, ht⟩

/-- The full converse, for every solution, at the article's exponent. -/
theorem solution_implies_halt (β s : ℕ) (U : List Letter)
    (hβ : 2 ≤ β) (hs : s ≡ 1 [MOD β - 1])
    (hulen : (U ++ [b]).length = s * β) (hsize : β - 1 ≤ U.length)
    {ts : List Tile} (hsol : Solution β ((U ++ [b]).length + 99) U ts) :
    Reachable β U [b] := by
  let L := (U ++ [b]).length + 99
  have hL : U.length + 2 < L := by simp [L]
  obtain ⟨ds, r, ht, hlen, hdel, hphase⟩ :=
    solution_phase_factorization β L U hβ (by omega) hsol
  apply phased_solution_implies_halt β s L U hβ hs hulen hsize hL (ds := ds) (r := r)
  · rw [ht] at hsol; exact hsol
  · exact hlen
  · exact hdel
  · exact hphase

/-- The five-tile instance is solvable iff the designated tag system
    reaches b, under the article's length and congruence hypotheses. -/
theorem solution_iff_halt (β s : ℕ) (U : List Letter)
    (hβ : 2 ≤ β) (hs : s ≡ 1 [MOD β - 1])
    (hulen : (U ++ [b]).length = s * β) (hsize : β - 1 ≤ U.length) :
    (∃ ts, Solution β ((U ++ [b]).length + 99) U ts) ↔ Reachable β U [b] := by
  constructor
  · rintro ⟨ts, hsol⟩
    exact solution_implies_halt β s U hβ hs hulen hsize hsol
  · exact halting_implies_solution β ((U ++ [b]).length + 99) U hβ hsize

end Pcp5Lean
