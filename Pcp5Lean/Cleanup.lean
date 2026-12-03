import Pcp5Lean.HTraversal

/-! Cleanup of the finite ordinary material behind the halt word. -/
namespace Pcp5Lean.Simulation
open Pcp5Lean.Simulation.Letter
set_option maxHeartbeats 800000

/-- All even positions of a finite physical word contain b. -/
def EvenB (xs : List Letter) : Prop :=
  ∀ i, i < xs.length → i % 2 = 0 → xs[i]? = some b

theorem evenB_replicate (n : ℕ) : EvenB (List.replicate n b) := by
  intro i hi _
  simp only [List.length_replicate] at hi
  simp [hi]

theorem evenB_append (xs ys : List Letter) (hx : EvenB xs) (hy : EvenB ys)
    (hlen : xs.length % 2 = 0) : EvenB (xs ++ ys) := by
  intro i hi he
  by_cases h : i < xs.length
  · rw [List.getElem?_append_left h]; exact hx i h he
  · rw [List.getElem?_append_right (by omega)]
    apply hy
    · simp only [List.length_append] at hi; omega
    · omega

theorem evenB_drop_even (xs : List Letter) (n : ℕ) (hx : EvenB xs)
    (hn : n % 2 = 0) : EvenB (xs.drop n) := by
  intro i hi he
  rw [List.getElem?_drop]
  apply hx
  · simp only [List.length_drop] at hi; omega
  · omega

theorem compiled_evenB (p s h : ℕ) (app : ℕ → List Bool) (input : List Bool)
    (hp : 0 < p) : EvenB (compiledProduction p s h app input) := by
  intro i hi he
  let β := 10 * p
  have hb : 0 < β := by dsimp [β]; omega
  let j := i % β
  let k := i / β
  have hj : j < β := Nat.mod_lt _ hb
  have hk : k < s := by
    have hh := Nat.div_lt_iff_lt_mul hb |>.2 (by simpa [compiledProduction_length, β] using hi)
    exact hh
  have hj2 : j % 2 = 0 := by
    dsimp [j, β]
    rw [Nat.mod_mod_of_dvd _ (by omega : 2 ∣ 10 * p)]
    exact he
  obtain ⟨hidx, hv⟩ := compiledProduction_even_entry p s h j k app input hp hj hj2 hk
  have eqi : k * (10 * p) + j = i := by
    dsimp [k, j, β]; simpa [Nat.mul_comm] using Nat.div_add_mod i (10 * p)
  have hv' : (compiledProduction p s h app input)[i]? = some b := by
    simpa only [eqi, List.getElem?_eq_getElem hi] using congrArg some hv
  exact hv'

theorem evenB_block (P : List Letter) (a : ℕ) (hP : EvenB P)
    (hp : P.length % 2 = 0) (_ha : a ≤ 10) (haeven : a % 2 = 0) :
    EvenB (block P a) := by
  unfold block
  apply evenB_append _ _ (evenB_append _ _ (evenB_replicate a) hP (by simp [haeven]))
    (evenB_replicate _)
  simp only [List.length_append, List.length_replicate]
  omega

theorem evenB_flatten_replicate (xs : List Letter) (n : ℕ) (hx : EvenB xs)
    (hlen : xs.length % 2 = 0) : EvenB (List.replicate n xs).flatten := by
  induction n with
  | zero => simp [EvenB]
  | succ n ih =>
    simp only [List.replicate_succ, List.flatten_cons]
    exact evenB_append _ _ hx ih hlen

theorem pendingWord_evenB (p s h : ℕ) (app : ℕ → List Bool) (input : List Bool)
    (hp : 0 < p) (us : List PendingUnit) :
    EvenB (pendingWord (compiledProduction p s h app input) p us) := by
  let W := compiledProduction p s h app input
  have hW := compiled_evenB p s h app input hp
  have hl : W.length % 2 = 0 := by simp [W, compiledProduction_length, Nat.mul_mod]
  have hu : ∀ u, EvenB (unitWord W p u) ∧ (unitWord W p u).length % 2 = 0 := by
    intro u
    cases u with
    | neutral => exact ⟨hW, hl⟩
    | paddingGroup =>
      have hb := evenB_block W 4 hW hl (by omega) (by omega)
      have hbl : (block W 4).length % 2 = 0 := by rw [block_length W 4 (by omega)]; omega
      exact ⟨evenB_flatten_replicate _ p hb hbl, by simp [unitWord, List.length_flatten, Nat.mul_mod, hbl]⟩
    | bit v =>
      cases v <;> simp only [unitWord, Bool.false_eq_true, ↓reduceIte] <;>
        constructor
      all_goals first
        | exact evenB_block W _ hW hl (by omega) (by omega)
        | rw [block_length W _ (by omega)]; omega
  induction us with
  | nil => simp [pendingWord, EvenB]
  | cons u us ih =>
    change EvenB (unitWord W p u ++ pendingWord W p us)
    exact evenB_append _ _ (hu u).1 ih (hu u).2
/-- A finite even-track word can be drained using a finite b reserve. Every
step reads b; no assumption on the existence of a next structured unit is made. -/
theorem drain_evenB (β : ℕ) (W xs : List Letter) (n : ℕ)
    (hβ : 0 < β) (hβeven : β % 2 = 0) (hx : EvenB xs) (hn : β ≤ n) :
    ∃ steps count, TagRun β (binaryProduction W) steps
      (xs ++ List.replicate n b) (List.replicate count b) := by
  induction xs using (measure List.length).wf.induction generalizing n with
  | h xs ih =>
    cases xs with
    | nil => exact ⟨0, n, by simpa using TagRun.zero (List.replicate n b)⟩
    | cons a rest =>
      have ha : a = b := by
        have hh := hx 0 (by simp) (by simp)
        simpa using hh
      subst a
      let xs := b :: rest
      by_cases hlong : β ≤ xs.length
      · have he : (xs ++ List.replicate n b).drop β ++ binaryProduction W b =
            xs.drop β ++ List.replicate (n + 1) b := by
          rw [List.drop_append, Nat.sub_eq_zero_of_le hlong]
          simp [binaryProduction, List.replicate_add, List.append_assoc]
        have st : TagStep β (binaryProduction W) (xs ++ List.replicate n b)
            (xs.drop β ++ List.replicate (n + 1) b) := by
          refine ⟨b, rest ++ List.replicate n b, rfl, ?_, he.symm⟩
          simp only [List.length_append]; omega
        have hshort : (xs.drop β).length < xs.length := by
          simp only [List.length_drop]; omega
        obtain ⟨k, count, run⟩ := ih (xs.drop β) hshort (n + 1)
          (evenB_drop_even xs β hx hβeven) (by omega)
        exact ⟨k + 1, count, TagRun.cons st run⟩
      · have he : (xs ++ List.replicate n b).drop β ++ binaryProduction W b =
            List.replicate (n - (β - xs.length) + 1) b := by
          rw [List.drop_append, List.drop_eq_nil_of_le (by omega : xs.length ≤ β)]
          simp [binaryProduction, List.replicate_add]
        have st : TagStep β (binaryProduction W) (xs ++ List.replicate n b)
            (List.replicate (n - (β - xs.length) + 1) b) := by
          refine ⟨b, rest ++ List.replicate n b, rfl, ?_, he.symm⟩
          simp only [List.length_append, List.length_replicate]; omega
        exact ⟨1, _, TagRun.cons st (TagRun.zero _)⟩

/-- Exact post-H word, including possible spill through an empty waiting list,
is legally drained to an all-b word. -/
theorem drain_post_H (p s h e : ℕ) (app : ℕ → List Bool) (input : List Bool)
    (us : List PendingUnit) (hp : 0 < p) (he : e < 10 * p) (heven : e % 2 = 0)
    (hpad : paddingBound p app input ≤ s) :
    let W := compiledProduction p s h app input
    ∃ steps count, TagRun (10 * p) (binaryProduction W) steps
      ((pendingWord W p us ++ List.replicate ((s - 1) * s) b).drop e)
      (List.replicate count b) := by
  dsimp only
  let W := compiledProduction p s h app input
  let xs := pendingWord W p us
  let N := (s - 1) * s
  have hb := (paddingBound_sufficient p s app input hp hpad).1
  have hreserve : 10 * p ≤ N - (e - xs.length) := by
    dsimp [N]
    have hs : 1 ≤ s := by omega
    have he' : e - xs.length < 10 * p := by omega
    have hm : s ≤ (s - 1) * s := by
      have := Nat.mul_le_mul_right s (show 1 ≤ s - 1 by omega)
      simpa using this
    have hprod : (s - 1) * s ≥ 2 * (10 * p) := by omega
    omega
  obtain ⟨steps, count, run⟩ := drain_evenB (10 * p) W (xs.drop e)
    (N - (e - xs.length)) (by omega) (by omega)
    (evenB_drop_even xs e (pendingWord_evenB p s h app input hp us) heven) hreserve
  refine ⟨steps, count, ?_⟩
  simpa [W, xs, N, List.drop_append] using run

/-- The exact post-H configuration drains by the original `Pcp5Lean.Step`.
This also covers an empty list of units and a drop spilling into the reserve. -/
theorem drain_post_H_basic (p s h e : ℕ) (app : ℕ → List Bool) (input : List Bool)
    (us : List PendingUnit) (U : List Pcp5Lean.Letter)
    (hp : 0 < p) (he : e < 10 * p) (heven : e % 2 = 0)
    (hpad : paddingBound p app input ≤ s)
    (hW : (compiledProduction p s h app input).map toBasicLetter =
      U ++ [Pcp5Lean.Letter.b]) :
    ∃ steps count, BasicRun (10 * p) U steps
      (((pendingWord (compiledProduction p s h app input) p us ++
        List.replicate ((s - 1) * s) b).drop e).map toBasicLetter)
      (List.replicate count Pcp5Lean.Letter.b) := by
  obtain ⟨steps, count, run⟩ := drain_post_H p s h e app input us hp he heven hpad
  refine ⟨steps, count, ?_⟩
  simpa [toBasicLetter] using tagRun_to_basic hW run

/-- Append two runs in the original step relation. -/
theorem basicRun_append {β : ℕ} {U : List Pcp5Lean.Letter} {n k : ℕ}
    {x y z : List Pcp5Lean.Letter} (r : BasicRun β U n x y)
    (t : BasicRun β U k y z) : BasicRun β U (n + k) x z := by
  induction r with
  | zero => simpa using t
  | cons st r ih =>
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using BasicRun.cons st (ih t)

/-- From the actual represented firing, with only the existing residual
no-refiring hypothesis, the original tag system reaches a short word. -/
theorem represents_halt_terminates_basic (P : CyclicProgram) (s h : ℕ)
    (app : ℕ → List Bool) (input : List Bool) (pc : Fin P.period)
    (tail : List Bool) (word : List Letter)
    (hh : 0 < h) (hpc : pc.val = h)
    (hpad : paddingBound P.period app input ≤ s)
    (hrep : Represents P (compiledProduction P.period s h app input) ⟨pc, true :: tail⟩ word)
    (hsafe : ∀ k < tail.length, ∀ t, tail.drop k = true :: t →
      (nextPhase P.period h + k) % P.period ≠ h) :
    let W := compiledProduction P.period s h app input
    ∃ U steps last,
      W.map toBasicLetter = U ++ [Pcp5Lean.Letter.b] ∧ 0 < steps ∧
      BasicRun (10 * P.period) U steps (word.map toBasicLetter) last ∧
      last.length < 10 * P.period := by
  dsimp only
  let W := compiledProduction P.period s h app input
  let m := (nextPhase P.period h + tail.length) % P.period
  let e := phaseOffset P.period m - 1
  obtain ⟨U, k, out, hW, hk, he, heven, first⟩ :=
    represents_halt_traverses_H_basic P s h app input pc tail word hh hpc hpad hrep hsafe
  obtain ⟨d, count, second⟩ := drain_post_H_basic P.period s h e app input out U
    P.positive he heven hpad hW
  obtain ⟨t, last, finish, hlast⟩ := all_b_eventually_short (10 * P.period)
    (binaryProduction W) (by have := P.positive; omega) (by simp [binaryProduction]) count
  have third := tagRun_to_basic hW finish
  refine ⟨U, (k + (s - 1) * s) + d + t, last.map toBasicLetter, hW, by omega, ?_, ?_⟩
  · apply basicRun_append (basicRun_append first second)
    simpa [toBasicLetter] using third
  · simpa using hlast

#print axioms pendingWord_evenB
#print axioms drain_evenB
#print axioms drain_post_H
#print axioms drain_post_H_basic
#print axioms represents_halt_terminates_basic
end Pcp5Lean.Simulation
