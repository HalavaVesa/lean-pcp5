import Pcp5Lean.PaddingTraversal

/-! Exceptional halt-row traversal of the concrete compiled production. -/
namespace Pcp5Lean.Simulation
open Letter
set_option maxHeartbeats 800000

/-- The exceptional word appended by the distinguished 1-track. -/
def haltWord (W : List Letter) (s : ℕ) : List Letter :=
  [b] ++ pendingWord W 0 (List.replicate (s - 1) PendingUnit.neutral)

/-- The positive halt index matters: at phase zero an additional leading b
would be sampled, so the article's exceptional prescription uses h > 0. -/
theorem exceptional_block_read (p s h : ℕ) (app : ℕ → List Bool)
    (hh : 0 < h) :
    blockRead p s h h 8 app = b :: List.replicate (s - 1) c := by
  simp [blockRead, assignedRow, show h ≠ 0 by omega]

/-- Exact, legal traversal of the exceptional X₁ block. No waiting material
is needed to fund the final crossing. -/
theorem traverse_compiled_exceptional (p s h : ℕ) (app : ℕ → List Bool)
    (input : List Bool) (waiting : List Letter) (hp : 0 < p)
    (hh : 0 < h) (hhn : h < p) (hpad : paddingBound p app input ≤ s) :
    let W := compiledProduction p s h app input
    TagRun (10 * p) (binaryProduction W) s
      ((block W 8).drop (phaseOffset p h) ++ waiting)
      ((waiting ++ haltWord W s).drop (phaseOffset p (nextPhase p h))) := by
  dsimp only
  obtain ⟨cs, last, rest, hcount, hword, hsize, hshort, hspill, hreads, hrun⟩ :=
    traverse_compiled_ordinary_block p s h h 8 app input waiting hp hhn (by simp) hpad
  have hs : 1 ≤ s := by have := (paddingBound_sufficient p s app input hp hpad).1; omega
  have houtput : chunkOutput (binaryProduction (compiledProduction p s h app input)) cs ++
      binaryProduction (compiledProduction p s h app input) last =
      haltWord (compiledProduction p s h app input) s := by
    rw [chunkOutput_heads]
    have hl : binaryProduction (compiledProduction p s h app input) last =
        morph (compiledProduction p s h app input) [last] := by
      cases last <;> simp [binaryProduction, morph]
    rw [hl, ← morph_append, hreads, exceptional_block_read p s h app hh]
    simp [morph, haltWord, pendingWord, List.flatMap_replicate, unitWord]
  have hdrop : phaseOffset p ((h + 1) % p) ≤ (waiting ++ chunkOutput
      (binaryProduction (compiledProduction p s h app input)) cs).length := by
    have hx := chunkOutput_length_lower
      (binaryProduction (compiledProduction p s h app input)) cs
      (by intro x; apply binaryProduction_nonempty; rw [compiledProduction_length]; nlinarith)
    have hoff : phaseOffset p ((h + 1) % p) < 10 * p := Nat.mod_lt _ (by omega)
    have hb := (paddingBound_sufficient p s app input hp hpad).1
    simp only [List.length_append]; simp [show h ≠ 0 by omega] at hcount; omega
  rw [← List.drop_append_of_le_length hdrop, List.append_assoc, houtput] at hrun
  simpa [nextPhase, show h ≠ 0 by omega] using hrun

/-- From the existing representation, traverse the finite padding prefix and
then the exceptional block. The remaining old units precede the precise H;
the padding produced by that prefix is also recorded, in queue order. -/
theorem represents_exceptional (P : CyclicProgram) (s h : ℕ)
    (app : ℕ → List Bool) (input : List Bool) (pc : Fin P.period)
    (tail : List Bool) (word : List Letter)
    (hh : 0 < h) (hpc : pc.val = h)
    (hpad : paddingBound P.period app input ≤ s)
    (hrep : Represents P (compiledProduction P.period s h app input) ⟨pc, true :: tail⟩ word) :
    let W := compiledProduction P.period s h app input
    ∃ steps rest out,
      0 < steps ∧ pendingBits rest = tail ∧ pendingBits out = [] ∧
      TagRun (10 * P.period) (binaryProduction W) steps word
        ((pendingWord W P.period (rest ++ out) ++ haltWord W s).drop
          (phaseOffset P.period (nextPhase P.period h))) := by
  dsimp only
  let W := compiledProduction P.period s h app input
  obtain ⟨first, units, hbits, _, hword⟩ := hrep
  obtain ⟨pre, rest, heq, hpre, htail⟩ := pending_first_bit (first :: units) true tail hbits
  obtain ⟨n, out, hout, hrun⟩ := traverse_padding_prefix P.period s h h app input pre
    (pendingWord W P.period (.bit true :: rest)) P.positive (by rw [← hpc]; exact pc.isLt)
    hpad hpre
  have hoff : phaseOffset P.period h ≤ (block W 8).length := by
    have hb := compiled_unit_offset_bound P.period s h h app input P.positive hpad (.bit true)
    simpa [unitWord, W] using Nat.le_of_lt hb
  have hfirst : TagRun (10 * P.period) (binaryProduction W) n word
      ((block W 8 ++ pendingWord W P.period (rest ++ out)).drop (phaseOffset P.period h)) := by
    rw [hword, heq, hpc]
    simpa [W, pendingWord_append, pendingWord, unitWord, List.append_assoc] using hrun
  have hsecond := traverse_compiled_exceptional P.period s h app input
    (pendingWord W P.period (rest ++ out)) P.positive hh (by rw [← hpc]; exact pc.isLt) hpad
  have hsecond' : TagRun (10 * P.period) (binaryProduction W) s
      ((block W 8 ++ pendingWord W P.period (rest ++ out)).drop (phaseOffset P.period h))
      ((pendingWord W P.period (rest ++ out) ++ haltWord W s).drop
        (phaseOffset P.period (nextPhase P.period h))) := by
    simpa [W, List.drop_append_of_le_length hoff] using hsecond
  refine ⟨n + s, rest, out, ?_, htail, hout, tagRun_append hfirst hsecond'⟩
  have hb := (paddingBound_sufficient P.period s app input P.positive hpad).1
  omega

/-- The same exact cleanup boundary is reached in the original Step relation. -/
theorem represents_exceptional_basic (P : CyclicProgram) (s h : ℕ)
    (app : ℕ → List Bool) (input : List Bool) (pc : Fin P.period)
    (tail : List Bool) (word : List Letter)
    (hh : 0 < h) (hpc : pc.val = h)
    (hpad : paddingBound P.period app input ≤ s)
    (hrep : Represents P (compiledProduction P.period s h app input) ⟨pc, true :: tail⟩ word) :
    let W := compiledProduction P.period s h app input
    ∃ U steps rest out,
      W.map toBasicLetter = U ++ [Pcp5Lean.Letter.b] ∧ 0 < steps ∧
      pendingBits rest = tail ∧ pendingBits out = [] ∧
      BasicRun (10 * P.period) U steps (word.map toBasicLetter)
        (((pendingWord W P.period (rest ++ out) ++ haltWord W s).drop
          (phaseOffset P.period (nextPhase P.period h))).map toBasicLetter) := by
  dsimp only
  obtain ⟨V, hV, _⟩ := compiledProduction_suffix P.period s h app input P.positive
    (paddingBound_sufficient P.period s app input P.positive hpad).2.1
  have hW : (compiledProduction P.period s h app input).map toBasicLetter =
      V.map toBasicLetter ++ [Pcp5Lean.Letter.b] := by simp [hV, toBasicLetter]
  obtain ⟨n, rest, out, hn, hr, ho, run⟩ :=
    represents_exceptional P s h app input pc tail word hh hpc hpad hrep
  exact ⟨V.map toBasicLetter, n, rest, out, hW, hn, hr, ho, tagRun_to_basic hW run⟩

/-- A single residual bit can be processed in front of the H delimiter.
Only the explicit local no-refiring condition is assumed. H cannot be
overtaken: both prefix-padding and bit outputs are appended behind it. -/
theorem traverse_residual_bit (p s h m : ℕ) (app : ℕ → List Bool)
    (input : List Bool) (pre rest after : List PendingUnit) (bit : Bool)
    (hp : 0 < p) (hm : m < p) (hpad : paddingBound p app input ≤ s)
    (hpre : ∀ u ∈ pre, u = .neutral ∨ u = .paddingGroup)
    (hsafe : bit = true → m ≠ h) :
    let W := compiledProduction p s h app input
    let v := if bit then app m else []
    ∃ n padout,
      0 < n ∧ pendingBits padout = [] ∧
      TagRun (10 * p) (binaryProduction W) n
        ((pendingWord W p (pre ++ .bit bit :: rest) ++ haltWord W s ++
          pendingWord W p after).drop (phaseOffset p m))
        ((pendingWord W p rest ++ haltWord W s ++
          pendingWord W p (after ++ padout ++ ordinaryUnits p s m v)).drop
            (phaseOffset p (nextPhase p m))) := by
  dsimp only
  let W := compiledProduction p s h app input
  let a := if bit then 8 else 6
  have ha : a ∈ [4, 6, 8] := by dsimp [a]; cases bit <;> simp
  have ho : a = 8 → m ≠ h := by
    intro hh; cases bit with
    | false => simp [a] at hh
    | true => exact hsafe rfl
  obtain ⟨n, padout, hout, hfirst⟩ := traverse_padding_prefix p s h m app input pre
    (pendingWord W p (.bit bit :: rest) ++ haltWord W s ++ pendingWord W p after)
    hp hm hpad hpre
  have hoff : phaseOffset p m ≤ (block W a).length := by
    have hb := compiled_unit_offset_bound p s h m app input hp hpad (.bit bit)
    simpa [unitWord, a, W] using Nat.le_of_lt hb
  have hsecond := traverse_compiled_ordinary_exact p s h m a app input
    (pendingWord W p rest ++ haltWord W s ++ pendingWord W p (after ++ padout))
    hp hm ha ho hpad
  have hv : (if a = 8 then app m else []) = (if bit then app m else []) := by
    cases bit <;> rfl
  have hfirst' : TagRun (10 * p) (binaryProduction W) n
      ((pendingWord W p (pre ++ .bit bit :: rest) ++ haltWord W s ++
        pendingWord W p after).drop (phaseOffset p m))
      ((block W a ++ (pendingWord W p rest ++ haltWord W s ++
        pendingWord W p (after ++ padout))).drop (phaseOffset p m)) := by
    simpa [W, a, pendingWord_append, pendingWord, unitWord, List.append_assoc] using hfirst
  have hsecond' : TagRun (10 * p) (binaryProduction W) (s + (if m = 0 then 1 else 0))
      ((block W a ++ (pendingWord W p rest ++ haltWord W s ++
        pendingWord W p (after ++ padout))).drop (phaseOffset p m))
      ((pendingWord W p rest ++ haltWord W s ++
        pendingWord W p (after ++ padout ++ ordinaryUnits p s m (if bit then app m else []))).drop
          (phaseOffset p (nextPhase p m))) := by
    simpa [W, hv, nextPhase, pendingWord_append, List.append_assoc,
      List.drop_append_of_le_length hoff] using hsecond
  refine ⟨n + (s + (if m = 0 then 1 else 0)), padout, ?_, hout, tagRun_append hfirst' hsecond'⟩
  have hb := (paddingBound_sufficient p s app input hp hpad).1
  omega

/-- Consume all of the originally pending units before H. The hypothesis is
exactly the positional no-refiring check on their decoded bits; padding does
not advance the marker. No claim about successful traversal is assumed. -/
theorem traverse_residual_units (p s h m : ℕ) (app : ℕ → List Bool)
    (input : List Bool) (us after : List PendingUnit)
    (hp : 0 < p) (hm : m < p) (hpad : paddingBound p app input ≤ s)
    (hsafe : ∀ k < (pendingBits us).length, ∀ t,
      (pendingBits us).drop k = true :: t → (m + k) % p ≠ h) :
    let W := compiledProduction p s h app input
    ∃ n out,
      TagRun (10 * p) (binaryProduction W) n
        ((pendingWord W p us ++ haltWord W s ++ pendingWord W p after).drop
          (phaseOffset p m))
        ((haltWord W s ++ pendingWord W p out).drop
          (phaseOffset p ((m + (pendingBits us).length) % p))) := by
  dsimp only
  induction us generalizing m after with
  | nil =>
    refine ⟨0, after, ?_⟩
    simpa [pendingWord, pendingBits, Nat.mod_eq_of_lt hm] using
      (TagRun.zero ((haltWord (compiledProduction p s h app input) s ++
        pendingWord (compiledProduction p s h app input) p after).drop (phaseOffset p m)))
  | cons u us ih =>
    cases u with
    | neutral =>
      obtain ⟨n, out, hout, run⟩ := traverse_padding_prefix p s h m app input [.neutral]
        (pendingWord (compiledProduction p s h app input) p us ++
          haltWord (compiledProduction p s h app input) s ++
          pendingWord (compiledProduction p s h app input) p after)
        hp hm hpad (by simp)
      have safe' : ∀ k < (pendingBits us).length, ∀ t,
          (pendingBits us).drop k = true :: t → (m + k) % p ≠ h := by
        simpa [pendingBits] using hsafe
      obtain ⟨k, fin, hr⟩ := ih m (after ++ out) hm safe'
      refine ⟨n + k, fin, ?_⟩
      apply tagRun_append _ hr
      simpa [pendingWord_append, pendingWord, unitWord, List.append_assoc] using run
    | paddingGroup =>
      obtain ⟨n, out, hout, run⟩ := traverse_padding_prefix p s h m app input [.paddingGroup]
        (pendingWord (compiledProduction p s h app input) p us ++
          haltWord (compiledProduction p s h app input) s ++
          pendingWord (compiledProduction p s h app input) p after)
        hp hm hpad (by simp)
      have safe' : ∀ k < (pendingBits us).length, ∀ t,
          (pendingBits us).drop k = true :: t → (m + k) % p ≠ h := by
        simpa [pendingBits] using hsafe
      obtain ⟨k, fin, hr⟩ := ih m (after ++ out) hm safe'
      refine ⟨n + k, fin, ?_⟩
      apply tagRun_append _ hr
      simpa [pendingWord_append, pendingWord, unitWord, List.append_assoc] using run
    | bit bit =>
      have hbit : bit = true → m ≠ h := by
        intro hb heq
        have hh := hsafe 0 (by simp [pendingBits]) (pendingBits us) (by simp [pendingBits, hb])
        exact hh (by simpa [Nat.mod_eq_of_lt hm] using heq)
      obtain ⟨n, out, _, _, run⟩ := traverse_residual_bit p s h m app input [] us after bit
        hp hm hpad (by simp) hbit
      let m' := nextPhase p m
      have hm' : m' < p := Nat.mod_lt _ hp
      have safe' : ∀ k < (pendingBits us).length, ∀ t,
          (pendingBits us).drop k = true :: t → (m' + k) % p ≠ h := by
        intro k hk t ht
        have hlen : (pendingBits (.bit bit :: us)).length = (pendingBits us).length + 1 := by
          simp only [pendingBits, List.flatMap_cons, List.length_cons, List.length_nil, List.length_append]
          omega
        have hh := hsafe (k + 1) (by rw [hlen]; omega) t (by simpa [pendingBits] using ht)
        have heq : (m' + k) % p = (m + (k + 1)) % p := by
          dsimp [m', nextPhase]
          rw [Nat.mod_add_mod]
          congr 1
          omega
        rw [heq]
        exact hh
      obtain ⟨k, fin, hr⟩ := ih m' (after ++ out ++ ordinaryUnits p s m (if bit then app m else [])) hm' safe'
      have he : (m' + (pendingBits us).length) % p =
          (m + (pendingBits (.bit bit :: us)).length) % p := by
        have hlen : (pendingBits (.bit bit :: us)).length = (pendingBits us).length + 1 := by
          simp only [pendingBits, List.flatMap_cons, List.length_cons, List.length_nil, List.length_append]
          omega
        rw [hlen]
        dsimp [m', nextPhase]
        rw [Nat.mod_add_mod]
        congr 1
        omega
      rw [he] at hr
      refine ⟨n + k, fin, ?_⟩
      apply tagRun_append _ hr
      simpa using run

/-- From the actual represented firing state, consume precisely the old
residual bits and padding before H. The only external premise is Lemma 1's
positional no-refiring property of the old residual queue. -/
theorem represents_halt_reaches_H (P : CyclicProgram) (s h : ℕ)
    (app : ℕ → List Bool) (input : List Bool) (pc : Fin P.period)
    (tail : List Bool) (word : List Letter)
    (hh : 0 < h) (hpc : pc.val = h)
    (hpad : paddingBound P.period app input ≤ s)
    (hrep : Represents P (compiledProduction P.period s h app input) ⟨pc, true :: tail⟩ word)
    (hsafe : ∀ k < tail.length, ∀ t, tail.drop k = true :: t →
      (nextPhase P.period h + k) % P.period ≠ h) :
    let W := compiledProduction P.period s h app input
    ∃ steps out,
      0 < steps ∧
      TagRun (10 * P.period) (binaryProduction W) steps word
        ((haltWord W s ++ pendingWord W P.period out).drop
          (phaseOffset P.period ((nextPhase P.period h + tail.length) % P.period))) := by
  dsimp only
  obtain ⟨n, rest, out, hn, htail, hout, hr⟩ :=
    represents_exceptional P s h app input pc tail word hh hpc hpad hrep
  have hsafe' : ∀ k < (pendingBits (rest ++ out)).length, ∀ t,
      (pendingBits (rest ++ out)).drop k = true :: t →
        (nextPhase P.period h + k) % P.period ≠ h := by
    simpa [pendingBits_append, htail, hout] using hsafe
  obtain ⟨k, fin, hk⟩ := traverse_residual_units P.period s h (nextPhase P.period h)
    app input (rest ++ out) [] P.positive (Nat.mod_lt _ P.positive) hpad hsafe'
  refine ⟨n + k, fin, by omega, ?_⟩
  apply tagRun_append hr
  simpa [pendingBits_append, htail, hout, pendingWord] using hk

/-- The H-entry boundary is reached by the original binary tag Step. -/
theorem represents_halt_reaches_H_basic (P : CyclicProgram) (s h : ℕ)
    (app : ℕ → List Bool) (input : List Bool) (pc : Fin P.period)
    (tail : List Bool) (word : List Letter)
    (hh : 0 < h) (hpc : pc.val = h)
    (hpad : paddingBound P.period app input ≤ s)
    (hrep : Represents P (compiledProduction P.period s h app input) ⟨pc, true :: tail⟩ word)
    (hsafe : ∀ k < tail.length, ∀ t, tail.drop k = true :: t →
      (nextPhase P.period h + k) % P.period ≠ h) :
    let W := compiledProduction P.period s h app input
    ∃ U steps out,
      W.map toBasicLetter = U ++ [Pcp5Lean.Letter.b] ∧ 0 < steps ∧
      BasicRun (10 * P.period) U steps (word.map toBasicLetter)
        (((haltWord W s ++ pendingWord W P.period out).drop
          (phaseOffset P.period ((nextPhase P.period h + tail.length) % P.period))).map toBasicLetter) := by
  dsimp only
  obtain ⟨V, hV, _⟩ := compiledProduction_suffix P.period s h app input P.positive
    (paddingBound_sufficient P.period s app input P.positive hpad).2.1
  have hW : (compiledProduction P.period s h app input).map toBasicLetter =
      V.map toBasicLetter ++ [Pcp5Lean.Letter.b] := by simp [hV, toBasicLetter]
  obtain ⟨n, out, hn, run⟩ :=
    represents_halt_reaches_H P s h app input pc tail word hh hpc hpad hrep hsafe
  exact ⟨V.map toBasicLetter, n, out, hW, hn, tagRun_to_basic hW run⟩

/-- Every ordinary boundary offset is odd and strictly inside a deletion group. -/
theorem phaseOffset_odd (p m : ℕ) (hp : 0 < p) (hm : m < p) :
    0 < phaseOffset p m ∧ phaseOffset p m < 10 * p ∧ phaseOffset p m % 2 = 1 := by
  have hlt : phaseOffset p m < 10 * p := Nat.mod_lt _ (by omega)
  by_cases hz : m = 0
  · subst m
    have he : phaseOffset p 0 = 1 := offset_zero p hp
    rw [he]; omega
  · have he := offset_positive p m (by omega) hm
    change phaseOffset p m = 1 + 10 * (p - m) at he
    rw [he]
    refine ⟨by omega, by omega, ?_⟩
    omega

/-- On entering H at a normal offset, its leading b is skipped and the
first copy of G is entered at the explicitly even offset one less. -/
theorem haltWord_entry (p m s : ℕ) (W : List Letter)
    (hp : 0 < p) (hm : m < p) :
    (haltWord W s).drop (phaseOffset p m) =
      (pendingWord W 0 (List.replicate (s - 1) PendingUnit.neutral)).drop
        (phaseOffset p m - 1) ∧
    (phaseOffset p m - 1) % 2 = 0 := by
  obtain ⟨hpos, _, hodd⟩ := phaseOffset_odd p m hp hm
  constructor
  · have he : phaseOffset p m = (phaseOffset p m - 1) + 1 := by omega
    conv_lhs => rw [he]
    simp [haltWord, List.drop_succ_cons]
  · omega

/-- Every sampled letter of the actual compiled production at an even track
is b; this is the essential local fact for the cleanup phase. -/
theorem sample_compiled_even (p s h j : ℕ) (app : ℕ → List Bool)
    (input : List Bool) (hp : 0 < p) (hj : j < 10 * p) (heven : j % 2 = 0) :
    sampleTrack (compiledProduction p s h app input) (10 * p) s j = List.replicate s b := by
  apply List.ext_getElem?
  intro k
  by_cases hk : k < s
  · obtain ⟨hi, hv⟩ := compiledProduction_even_entry p s h j k app input hp hj heven hk
    simp only [sampleTrack, List.getElem?_map, List.getElem?_range hk, Option.map_some,
      List.getElem?_replicate, hk, ↓reduceIte, List.getElem?_eq_getElem hi, Option.getD_some, hv]
  · simp [sampleTrack, List.getElem?_replicate, hk]

#print axioms represents_halt_reaches_H
#print axioms represents_halt_reaches_H_basic
#print axioms traverse_residual_units
#print axioms traverse_residual_bit
#print axioms phaseOffset_odd
#print axioms haltWord_entry
#print axioms sample_compiled_even
#print axioms exceptional_block_read
#print axioms traverse_compiled_exceptional
#print axioms represents_exceptional
#print axioms represents_exceptional_basic
end Pcp5Lean.Simulation
