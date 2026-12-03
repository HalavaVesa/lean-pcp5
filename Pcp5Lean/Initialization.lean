import Pcp5Lean.PaddingTraversal

/-! Initialization of the compiled binary tag system. -/

namespace Pcp5Lean.Simulation
open Letter
set_option maxHeartbeats 800000

/-- The designated suffix contains exactly the input-track samples. -/
theorem initial_suffix_geometry (p s h : ℕ) (app : ℕ → List Bool)
    (input : List Bool) (hp : 0 < p) (hpad : paddingBound p app input ≤ s) :
    let W := compiledProduction p s h app input
    let xs := W.drop (10 * p - 1)
    (s - 1) * (10 * p) < xs.length ∧ xs.length ≤ s * (10 * p) ∧
    s * (10 * p) = xs.length + (10 * p - 1) ∧
    (inputRow p s input).length = s ∧
    ∀ k < s, xs[k * (10 * p)]? = (inputRow p s input)[k]? := by
  dsimp only
  have hb := paddingBound_sufficient p s app input hp hpad
  have hs : 1 ≤ s := by omega
  have hβ : 0 < 10 * p := by omega
  have hprod := compiledProduction_length p s h app input
  have heq : (s - 1) * (10 * p) + 10 * p = s * (10 * p) := by
    rw [← Nat.succ_mul]; congr 1; omega
  refine ⟨?_, ?_, ?_, inputRow_length p s input hb.2.1, ?_⟩
  · simp only [List.length_drop, hprod]; omega
  · simp only [List.length_drop, hprod]; omega
  · simp only [List.length_drop, hprod]; omega
  · intro k hk
    have hi := compiledProduction_input_entry p s h k app input hp hk hb.2.1
    simp only [List.getElem?_drop]
    have hindex : 10 * p - 1 + k * (10 * p) = k * (10 * p) + (10 * p - 1) := by omega
    rw [hindex, List.getElem?_eq_getElem hi.1,
      List.getElem?_eq_getElem (by rw [inputRow_length p s input hb.2.1]; exact hk)]
    exact congrArg some hi.2

/-- All `s` reads of the actual initial suffix are legal, even with no waiting word.
The final deletion spills exactly `10*p-1` letters into the output. -/
theorem traverse_initial_suffix (p s h : ℕ) (app : ℕ → List Bool)
    (input : List Bool) (hp : 0 < p) (hpad : paddingBound p app input ≤ s) :
    let W := compiledProduction p s h app input
    TagRun (10 * p) (binaryProduction W) s (W.drop (10 * p - 1))
      ((morph W (inputRow p s input)).drop (10 * p - 1)) := by
  dsimp only
  let W := compiledProduction p s h app input
  let xs := W.drop (10 * p - 1)
  have hg := initial_suffix_geometry p s h app input hp hpad
  dsimp only at hg
  change (s - 1) * (10 * p) < xs.length ∧ xs.length ≤ s * (10 * p) ∧
    s * (10 * p) = xs.length + (10 * p - 1) ∧
    (inputRow p s input).length = s ∧
    ∀ k < s, xs[k * (10 * p)]? = (inputRow p s input)[k]? at hg
  obtain ⟨hlo, hhi, hlen, hrow, hreads⟩ := hg
  have hs : 1 ≤ s := by have hb := (paddingBound_sufficient p s app input hp hpad).1; omega
  obtain ⟨cs, last, rest, hcs, hword, hsize, hshort, hheads, hlast⟩ :=
    physical_chunks (10 * p) (s - 1) xs (by omega) hlo (by simpa [Nat.sub_add_cancel hs] using hhi)
  have hcount : cs.length + 1 = s := by omega
  have hchunklen_aux : ∀ (cs : List (Letter × List Letter)),
      (∀ x ∈ cs, (chunk x).length = 10 * p) →
      (chunkWord cs).length = cs.length * (10 * p) := by
    intro cs hsize
    induction cs with
    | nil => simp [chunkWord]
    | cons x xs ih =>
      have hx := hsize x (by simp)
      have hh : ∀ y ∈ xs, (chunk y).length = 10 * p := by
        intro y hy; exact hsize y (by simp [hy])
      change (chunk x ++ chunkWord xs).length = (xs.length + 1) * (10 * p)
      rw [List.length_append, hx, ih hh, Nat.add_mul, Nat.one_mul, Nat.add_comm]
  have hchunklen := hchunklen_aux cs hsize
  have hspill : 10 * p - (last :: rest).length = 10 * p - 1 := by
    have he := congrArg List.length hword
    simp only [List.length_append] at he
    rw [hchunklen] at he
    rw [← hword] at hlen
    simp only [List.length_append] at hlen
    rw [hchunklen, ← hcount, Nat.succ_mul] at hlen
    omega
  have hsample : cs.map Prod.fst ++ [last] = inputRow p s input := by
    apply List.ext_getElem?
    intro k
    by_cases hk : k < cs.length
    · rw [List.getElem?_append_left (by simpa using hk), List.getElem?_map,
        hheads k (by omega), hreads k (by omega)]
    · by_cases he : k = cs.length
      · subst k
        rw [List.getElem?_append_right (by simp), List.length_map, Nat.sub_self]
        simp only [List.getElem?_cons_zero]
        rw [hlast, hreads _ (by omega), ← hcs]
      · have hn : cs.length + 1 ≤ k := by omega
        rw [List.getElem?_eq_none (by simp [hn]), List.getElem?_eq_none (by omega)]
  have hr := compiler_self_funded_crossing p s h app input hp hpad cs last rest []
    hsize hshort (by omega)
  rw [hcount, hspill] at hr
  have hout : 10 * p - 1 ≤ (chunkOutput (binaryProduction W) cs).length := by
    have hn : ∀ x, 1 ≤ (binaryProduction W x).length := by
      apply binaryProduction_nonempty
      dsimp [W]; rw [compiledProduction_length]; nlinarith
    have hl := chunkOutput_length_lower (binaryProduction W) cs hn
    have hb := (paddingBound_sufficient p s app input hp hpad).1
    omega
  have hmorph : chunkOutput (binaryProduction W) cs ++ binaryProduction W last =
      morph W (inputRow p s input) := by
    rw [← hsample, morph_append, ← chunkOutput_heads]
    simp [morph, binaryProduction]
  have hfinal : (chunkOutput (binaryProduction W) cs).drop (10 * p - 1) ++
      binaryProduction W last = (morph W (inputRow p s input)).drop (10 * p - 1) := by
    rw [← hmorph, List.drop_append, Nat.sub_eq_zero_of_le hout]
    simp
  simpa [W, xs, hword, hfinal] using hr

/-- The exact finite pending units generated by the input track. -/
def initialUnits (p s : ℕ) (input : List Bool) : List PendingUnit :=
  input.map PendingUnit.bit ++
    List.replicate (s - (10 * p - 2) - 11 * input.length - 11 * p) PendingUnit.neutral ++
    [.paddingGroup]

@[simp] theorem initialUnits_bits (p s : ℕ) (input : List Bool) :
    pendingBits (initialUnits p s input) = input := by
  simp [initialUnits, pendingBits, List.flatMap_append, List.flatMap_map,
    List.flatMap_replicate]

theorem initialUnits_nonempty (p s : ℕ) (input : List Bool) :
    initialUnits p s input ≠ [] := by
  simp [initialUnits]

/-- After the `β-2` leading b's, the output is exactly the finite
encoded queue, neutral units, and the complete padding group. -/
theorem initial_row_output (W : List Letter) (p s : ℕ) (input : List Bool) :
    morph W (inputRow p s input) =
      List.replicate (10 * p - 2) b ++ pendingWord W p (initialUnits p s input) := by
  rw [inputRow, morph_append, morph_append, morph_append, morph_shortBits,
    morph_replicate_c, morph_paddingShort]
  have hb : morph W (List.replicate (10 * p - 2) b) =
      List.replicate (10 * p - 2) b := by
    generalize 10 * p - 2 = n
    induction n with
    | zero => simp [morph]
    | succ n ih => simpa [List.replicate_succ, morph] using ih
  rw [hb]
  simp [initialUnits, pendingWord, unitWord, bitBlocks, List.flatMap_append,
    List.flatMap_map, List.flatMap_replicate, List.append_assoc]

/-- Initialization establishes the existing representation, at the precise
phase-zero offset one, for every padding size above the explicit bound.
The statement does not require the article's congruence, so it applies in
particular to every sufficiently large permitted padding size. -/
theorem initialization_represents (P : CyclicProgram) (s h : ℕ)
    (app : ℕ → List Bool) (input : List Bool)
    (hpad : paddingBound P.period app input ≤ s) :
    let W := compiledProduction P.period s h app input
    let pc : Fin P.period := ⟨0, P.positive⟩
    ∃ final, TagRun (10 * P.period) (binaryProduction W) s
        (W.drop (10 * P.period - 1)) final ∧
      final = (pendingWord W P.period (initialUnits P.period s input)).drop 1 ∧
      phaseOffset P.period pc.val = 1 ∧ Represents P W ⟨pc, input⟩ final := by
  dsimp only
  let W := compiledProduction P.period s h app input
  let pc : Fin P.period := ⟨0, P.positive⟩
  have hoff : phaseOffset P.period pc.val = 1 := offset_zero P.period P.positive
  have hdrop : (morph W (inputRow P.period s input)).drop (10 * P.period - 1) =
      (pendingWord W P.period (initialUnits P.period s input)).drop 1 := by
    rw [initial_row_output, List.drop_append]
    have h : 10 * P.period - 2 ≤ 10 * P.period - 1 := by omega
    simp only [List.drop_replicate, List.length_replicate, Nat.sub_eq_zero_of_le h,
      List.replicate_zero, List.nil_append]
    congr 1
    have hp := P.positive
    omega
  have hr := traverse_initial_suffix P.period s h app input P.positive hpad
  change TagRun (10 * P.period) (binaryProduction W) s
    (W.drop (10 * P.period - 1))
    ((morph W (inputRow P.period s input)).drop (10 * P.period - 1)) at hr
  rw [hdrop] at hr
  obtain ⟨first, rest, heq⟩ := List.exists_cons_of_ne_nil
    (initialUnits_nonempty P.period s input)
  have hbits : pendingBits (first :: rest) = input := by
    rw [← heq, initialUnits_bits]
  have hrep := compiled_represents_boundary P s h input app ⟨pc, input⟩ first rest hpad hbits
  refine ⟨_, hr, rfl, hoff, ?_⟩
  simpa [← heq, hoff, W] using hrep

/-- The same initialization consists of actual `Pcp5Lean.Step` transitions,
with the article's designated input suffix and the compiled production `U ++ [b]`. -/
theorem initialization_represents_basic (P : CyclicProgram) (s h : ℕ)
    (app : ℕ → List Bool) (input : List Bool)
    (hpad : paddingBound P.period app input ≤ s) :
    let W := compiledProduction P.period s h app input
    let pc : Fin P.period := ⟨0, P.positive⟩
    ∃ U final, W.map toBasicLetter = U ++ [Pcp5Lean.Letter.b] ∧
      BasicRun (10 * P.period) U s
        ((U ++ [Pcp5Lean.Letter.b]).drop (10 * P.period - 1))
        (final.map toBasicLetter) ∧
      final = (pendingWord W P.period (initialUnits P.period s input)).drop 1 ∧
      phaseOffset P.period pc.val = 1 ∧ Represents P W ⟨pc, input⟩ final := by
  dsimp only
  obtain ⟨V, hV, _⟩ := compiledProduction_suffix P.period s h app input P.positive
    (paddingBound_sufficient P.period s app input P.positive hpad).2.1
  have hW : (compiledProduction P.period s h app input).map toBasicLetter =
      V.map toBasicLetter ++ [Pcp5Lean.Letter.b] := by simp [hV, toBasicLetter]
  obtain ⟨final, hr, he, hoff, hrep⟩ := initialization_represents P s h app input hpad
  refine ⟨V.map toBasicLetter, final, hW, ?_, he, hoff, hrep⟩
  have hb := tagRun_to_basic hW hr
  simpa [List.map_drop, hW] using hb

#print axioms initialization_represents_basic

end Pcp5Lean.Simulation
