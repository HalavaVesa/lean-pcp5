import Pcp5Lean.Exceptional

/-! Legal traversal of H at the checked even-track boundary. -/
namespace Pcp5Lean.Simulation
open Pcp5Lean.Simulation.Letter
set_option maxHeartbeats 800000

/-- A G block at any even offset reads exactly s b's. The final deletion
is legal even if waiting is empty; the output is precisely s b's. -/
theorem traverse_compiled_even_G (p s h e : ℕ) (app : ℕ → List Bool)
    (input : List Bool) (waiting : List Letter) (hp : 0 < p)
    (he : e < 10 * p) (heven : e % 2 = 0)
    (hpad : paddingBound p app input ≤ s) :
    let W := compiledProduction p s h app input
    TagRun (10 * p) (binaryProduction W) s (W.drop e ++ waiting)
      ((waiting ++ List.replicate s b).drop e) := by
  dsimp only
  let W := compiledProduction p s h app input
  have hb := (paddingBound_sufficient p s app input hp hpad).1
  have hs : 1 ≤ s := by omega
  have hlen : W.length = s * (10 * p) := compiledProduction_length p s h app input
  have hmul : (s - 1) * (10 * p) + 10 * p = s * (10 * p) := by
    rw [← Nat.succ_mul]; congr 1; omega
  have hlo : (s - 1) * (10 * p) < (W.drop e).length := by simp only [List.length_drop, hlen]; omega
  have hhi : (W.drop e).length ≤ s * (10 * p) := by simp [hlen]
  have heq : s * (10 * p) = (W.drop e).length + e := by
    simp only [List.length_drop, hlen]; omega
  have heads : ∀ k < s, (W.drop e)[k * (10 * p)]? = some b := by
    have row := sample_compiled_even p s h e app input hp he heven
    intro k hk
    have hr := congrArg (fun xs : List Letter => xs[k]?) row
    simp only [sampleTrack, List.getElem?_map, List.getElem?_range hk, Option.map_some,
      List.getElem?_replicate, hk, ↓reduceIte] at hr
    have hi : k * (10 * p) + e < W.length := by rw [hlen]; nlinarith
    rw [List.getElem?_eq_getElem hi] at hr
    simp only [Option.getD_some] at hr
    simp only [List.getElem?_drop]
    rw [Nat.add_comm, List.getElem?_eq_getElem hi, hr]
  obtain ⟨cs, last, rest, hcs, hword, hsize, hshort, hread, hlast⟩ :=
    physical_chunks (10 * p) (s - 1) (W.drop e) (by omega) hlo
      (by simpa [Nat.sub_add_cancel hs] using hhi)
  have hcount : cs.length + 1 = s := by omega
  have hchunklen : ∀ (ds : List (Letter × List Letter)),
      (∀ x ∈ ds, (chunk x).length = 10 * p) →
      (chunkWord ds).length = ds.length * (10 * p) := by
    intro ds
    induction ds with
    | nil => simp [chunkWord]
    | cons x xs ih =>
      intro hsz
      have hx := hsz x (by simp)
      have hxs : ∀ y ∈ xs, (chunk y).length = 10 * p := by
        intro y hy; exact hsz y (by simp [hy])
      change (chunk x ++ chunkWord xs).length = (xs.length + 1) * (10 * p)
      rw [List.length_append, hx, ih hxs, Nat.add_mul, Nat.one_mul, Nat.add_comm]
  have hspill : 10 * p - (last :: rest).length = e := by
    rw [← hword, List.length_append, hchunklen cs hsize, ← hcount, Nat.succ_mul] at heq
    omega
  have hlastb : last = b := by
    have hh := heads (s - 1) (by omega)
    rw [← hlast] at hh
    exact Option.some.inj hh
  have hreadb : cs.map Prod.fst = List.replicate (s - 1) b := by
    apply List.ext_getElem?
    intro k
    by_cases hk : k < s - 1
    · rw [List.getElem?_map, hread k hk, heads k (by omega)]
      simp [hk]
    · have hkl : cs.length ≤ k := by omega
      simp [List.getElem?_eq_none hkl, hk]
  have hrun := compiler_self_funded_crossing p s h app input hp hpad cs last rest waiting
    hsize hshort (by omega)
  rw [hcount, hspill] at hrun
  have houtput : chunkOutput (binaryProduction W) cs ++ binaryProduction W last =
      List.replicate s b := by
    rw [chunkOutput_heads, hreadb, hlastb]
    simp only [morph, binaryProduction, List.flatMap_replicate]
    have he' : s - 1 + 1 = s := Nat.sub_add_cancel hs
    simpa [he'] using (List.replicate_add (s - 1) 1 b).symm
  have hdrop : e ≤ (waiting ++ chunkOutput (binaryProduction W) cs).length := by
    have hx := chunkOutput_length_lower (binaryProduction W) cs
      (by intro x; apply binaryProduction_nonempty; rw [hlen]; nlinarith)
    simp only [List.length_append]; omega
  rw [← List.drop_append_of_le_length hdrop, List.append_assoc, houtput] at hrun
  simpa only [← List.append_assoc, hword] using hrun

/-- Any finite number of G blocks, preserving the same even offset. -/
theorem traverse_even_Gs (p s h e n : ℕ) (app : ℕ → List Bool)
    (input : List Bool) (waiting : List Letter) (hp : 0 < p)
    (he : e < 10 * p) (heven : e % 2 = 0)
    (hpad : paddingBound p app input ≤ s) :
    let W := compiledProduction p s h app input
    TagRun (10 * p) (binaryProduction W) (n * s)
      (((List.replicate n W).flatten ++ waiting).drop e)
      ((waiting ++ List.replicate (n * s) b).drop e) := by
  dsimp only
  induction n generalizing waiting with
  | zero => simp [TagRun.zero]
  | succ n ih =>
    let W := compiledProduction p s h app input
    let rem := (List.replicate n W).flatten ++ waiting
    have hbound : e ≤ W.length := by
      rw [compiledProduction_length]
      have hb := (paddingBound_sufficient p s app input hp hpad).1
      nlinarith
    have first := traverse_compiled_even_G p s h e app input rem hp he heven hpad
    have first' : TagRun (10 * p) (binaryProduction W) s
        (((List.replicate (n + 1) W).flatten ++ waiting).drop e)
        (((List.replicate n W).flatten ++ (waiting ++ List.replicate s b)).drop e) := by
      simpa [W, rem, List.replicate_succ, List.append_assoc,
        List.drop_append_of_le_length hbound] using first
    have next := ih (waiting ++ List.replicate s b)
    have both := tagRun_append first' next
    have hout : List.replicate ((n + 1) * s) b =
        List.replicate s b ++ List.replicate (n * s) b := by
      rw [Nat.succ_mul, Nat.add_comm, List.replicate_add]
    rw [hout]
    simpa only [W, Nat.succ_mul, Nat.add_comm, List.append_assoc] using both

/-- H traversal from the exact boundary reached by residual traversal.
The waiting suffix is arbitrary, including empty. All s*(s-1) deletions are
legal, and their exact total output is b^(s*(s-1)). -/
theorem traverse_H (p s h m : ℕ) (app : ℕ → List Bool)
    (input : List Bool) (waiting : List Letter) (hp : 0 < p) (hm : m < p)
    (hpad : paddingBound p app input ≤ s) :
    let W := compiledProduction p s h app input
    let e := phaseOffset p m - 1
    e < 10 * p ∧ e % 2 = 0 ∧
    TagRun (10 * p) (binaryProduction W) ((s - 1) * s)
      ((haltWord W s ++ waiting).drop (phaseOffset p m))
      ((waiting ++ List.replicate ((s - 1) * s) b).drop e) := by
  dsimp only
  let W := compiledProduction p s h app input
  obtain ⟨hpos, hlt, _⟩ := phaseOffset_odd p m hp hm
  obtain ⟨hentry, heven⟩ := haltWord_entry p m s W hp hm
  have he : phaseOffset p m - 1 < 10 * p := by omega
  have hentry' : (haltWord W s ++ waiting).drop (phaseOffset p m) =
      ((List.replicate (s - 1) W).flatten ++ waiting).drop (phaseOffset p m - 1) := by
    have hoff : phaseOffset p m = (phaseOffset p m - 1) + 1 := by omega
    rw [hoff]
    simp [haltWord, pendingWord, List.flatMap_replicate, unitWord, List.drop_succ_cons]
  refine ⟨he, heven, ?_⟩
  rw [hentry']
  exact traverse_even_Gs p s h (phaseOffset p m - 1) (s - 1)
    app input waiting hp he heven hpad

/-- H traversal in the original Pcp5Lean.Step relation. -/
theorem traverse_H_basic (p s h m : ℕ) (app : ℕ → List Bool)
    (input : List Bool) (waiting : List Letter) (hp : 0 < p) (hm : m < p)
    (hpad : paddingBound p app input ≤ s) :
    let W := compiledProduction p s h app input
    let e := phaseOffset p m - 1
    ∃ U, W.map toBasicLetter = U ++ [Pcp5Lean.Letter.b] ∧
      e < 10 * p ∧ e % 2 = 0 ∧
      BasicRun (10 * p) U ((s - 1) * s)
        (((haltWord W s ++ waiting).drop (phaseOffset p m)).map toBasicLetter)
        (((waiting ++ List.replicate ((s - 1) * s) b).drop e).map toBasicLetter) := by
  dsimp only
  obtain ⟨V, hV, _⟩ := compiledProduction_suffix p s h app input hp
    (paddingBound_sufficient p s app input hp hpad).2.1
  have hW : (compiledProduction p s h app input).map toBasicLetter =
      V.map toBasicLetter ++ [Pcp5Lean.Letter.b] := by simp [hV, toBasicLetter]
  obtain ⟨he, heven, run⟩ := traverse_H p s h m app input waiting hp hm hpad
  exact ⟨V.map toBasicLetter, hW, he, heven, tagRun_to_basic hW run⟩

/-- Compose the checked residual traversal with H itself, using exactly its
computed entry phase and the actual remaining finite pending units. -/
theorem represents_halt_traverses_H_basic (P : CyclicProgram) (s h : ℕ)
    (app : ℕ → List Bool) (input : List Bool) (pc : Fin P.period)
    (tail : List Bool) (word : List Letter)
    (hh : 0 < h) (hpc : pc.val = h)
    (hpad : paddingBound P.period app input ≤ s)
    (hrep : Represents P (compiledProduction P.period s h app input) ⟨pc, true :: tail⟩ word)
    (hsafe : ∀ k < tail.length, ∀ t, tail.drop k = true :: t →
      (nextPhase P.period h + k) % P.period ≠ h) :
    let W := compiledProduction P.period s h app input
    let m := (nextPhase P.period h + tail.length) % P.period
    let e := phaseOffset P.period m - 1
    ∃ U steps out,
      W.map toBasicLetter = U ++ [Pcp5Lean.Letter.b] ∧ 0 < steps ∧
      e < 10 * P.period ∧ e % 2 = 0 ∧
      BasicRun (10 * P.period) U (steps + (s - 1) * s) (word.map toBasicLetter)
        (((pendingWord W P.period out ++ List.replicate ((s - 1) * s) b).drop e).map
          toBasicLetter) := by
  dsimp only
  let W := compiledProduction P.period s h app input
  let m := (nextPhase P.period h + tail.length) % P.period
  obtain ⟨n, out, hn, first⟩ :=
    represents_halt_reaches_H P s h app input pc tail word hh hpc hpad hrep hsafe
  obtain ⟨he, heven, second⟩ := traverse_H P.period s h m app input
    (pendingWord W P.period out) P.positive (Nat.mod_lt _ P.positive) hpad
  obtain ⟨V, hV, _⟩ := compiledProduction_suffix P.period s h app input P.positive
    (paddingBound_sufficient P.period s app input P.positive hpad).2.1
  have hW : W.map toBasicLetter = V.map toBasicLetter ++ [Pcp5Lean.Letter.b] := by
    simp [W, hV, toBasicLetter]
  exact ⟨V.map toBasicLetter, n, out, hW, hn, he, heven,
    tagRun_to_basic hW (tagRun_append first second)⟩

#print axioms traverse_compiled_even_G
#print axioms traverse_even_Gs
#print axioms traverse_H
#print axioms traverse_H_basic
#print axioms represents_halt_traverses_H_basic
end Pcp5Lean.Simulation
