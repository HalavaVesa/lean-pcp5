import Pcp5Lean.BlockTraversal
import Pcp5Lean.Basic

namespace Pcp5Lean.Simulation
open Letter
set_option maxHeartbeats 800000

/-- Outputs are the morphism of the actual sampled heads. -/
theorem chunkOutput_heads (P : List Letter) (cs : List (Letter × List Letter)) :
    chunkOutput (binaryProduction P) cs = morph P (cs.map Prod.fst) := by
  simp [chunkOutput, morph, binaryProduction, List.flatMap_map]


/-- The G track samples exactly the neutral row, including phase zero. -/
theorem neutral_geometry (p s h m : ℕ) (app : ℕ → List Bool)
    (input : List Bool) (hp : 0 < p) (hm : m < p)
    (hpad : paddingBound p app input ≤ s) :
    let W := compiledProduction p s h app input
    let off := phaseOffset p m
    (s - 1) * (10 * p) < (W.drop off).length ∧
    (W.drop off).length ≤ s * (10 * p) ∧
    s * (10 * p) = (W.drop off).length + off ∧
    ∀ k < s, (W.drop off)[k * (10 * p)]? = some c := by
  dsimp only
  have hb := (paddingBound_sufficient p s app input hp hpad).1
  have hs : 1 ≤ s := by omega
  have hβ : 0 < 10 * p := by omega
  have hoff : phaseOffset p m < 10 * p := Nat.mod_lt _ hβ
  have hoffpos : 0 < phaseOffset p m := by
    by_cases hm0 : m = 0
    · rw [hm0, phaseOffset, offset_zero p hp]; omega
    · rw [phaseOffset, offset_positive p m (by omega) hm]; omega
  have hlen := compiledProduction_length p s h app input
  have hmul : (s - 1) * (10 * p) + 10 * p = s * (10 * p) := by
    rw [← Nat.succ_mul]; congr 1; omega
  have row := sample_compiled_assigned_track p s h m 0 app input hp hm (by simp) hpad
  have hj : trackIndex p m 0 = phaseOffset p m := by
    simp [trackIndex, phaseOffset, Nat.add_mod]
  simp only [List.length_drop, hlen]
  refine ⟨by omega, by omega, by omega, ?_⟩
  intro k hk
  have hr := congrArg (fun xs : List Letter => xs[k]?) row
  simp only [sampleTrack, List.getElem?_map, List.getElem?_range hk, Option.map_some,
    assignedRow, ite_true, List.getElem?_replicate, hk, ↓reduceIte] at hr
  have hi : k * (10 * p) + trackIndex p m 0 <
      (compiledProduction p s h app input).length := by rw [hlen]; nlinarith
  rw [List.getElem?_eq_getElem hi] at hr
  simp only [Option.getD_some] at hr
  simp only [List.getElem?_drop]
  rw [← hj, Nat.add_comm, List.getElem?_eq_getElem hi, hr]

/-- A complete neutral G traversal, with exact crossing and output. Waiting may be empty. -/
theorem traverse_compiled_neutral (p s h m : ℕ) (app : ℕ → List Bool)
    (input : List Bool) (waiting : List Letter) (hp : 0 < p) (hm : m < p)
    (hpad : paddingBound p app input ≤ s) :
    let W := compiledProduction p s h app input
    let off := phaseOffset p m
    TagRun (10 * p) (binaryProduction W) s
      (W.drop off ++ waiting)
      ((waiting ++ pendingWord W p (List.replicate s PendingUnit.neutral)).drop off) := by
  dsimp only
  have geom := neutral_geometry p s h m app input hp hm hpad
  dsimp only at geom
  obtain ⟨hlo, hhi, heq, hheads⟩ := geom
  have hs : 1 ≤ s := by have := (paddingBound_sufficient p s app input hp hpad).1; omega
  obtain ⟨cs, last, rest, hcs, hword, hsize, hshort, hread, hlast⟩ :=
    physical_chunks (10 * p) (s - 1)
      ((compiledProduction p s h app input).drop (phaseOffset p m))
      (by omega) hlo (by simpa [Nat.sub_add_cancel hs] using hhi)
  have hcount : cs.length + 1 = s := by omega
  have hspill : 10 * p - (last :: rest).length = phaseOffset p m := by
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
    have hl := hchunklen cs hsize
    rw [← hword, List.length_append, hl, ← hcount, Nat.succ_mul] at heq
    omega
  have hlastc : last = c := by
    have hh := hheads (s - 1) (by omega)
    rw [← hlast] at hh
    exact Option.some.inj hh
  have hreadc : cs.map Prod.fst = List.replicate (s - 1) c := by
    apply List.ext_getElem?
    intro k
    by_cases hk : k < s - 1
    · rw [List.getElem?_map, hread k hk, hheads k (by omega)]
      simp [List.getElem?_replicate, hk]
    · have hkl : cs.length ≤ k := by omega
      simp [List.getElem?_eq_none hkl, List.getElem?_replicate, hk]
  have hrun := compiler_self_funded_crossing p s h app input hp hpad cs last rest waiting
    hsize hshort (by omega)
  rw [hcount, hspill] at hrun
  have houtput : chunkOutput (binaryProduction (compiledProduction p s h app input)) cs ++
      binaryProduction (compiledProduction p s h app input) last =
      pendingWord (compiledProduction p s h app input) p (List.replicate s PendingUnit.neutral) := by
    rw [chunkOutput_heads, hreadc, hlastc]
    simp only [binaryProduction, reduceIte]
    rw [morph_replicate_c]
    simp only [pendingWord, List.flatMap_replicate, unitWord]
    have he : List.replicate s (compiledProduction p s h app input) =
        List.replicate (s - 1) (compiledProduction p s h app input) ++
          [compiledProduction p s h app input] := by
      simpa [Nat.sub_add_cancel hs] using (List.replicate_add (s - 1) 1 (compiledProduction p s h app input))
    rw [he, List.flatten_append]; simp
  have hdrop : phaseOffset p m ≤ (waiting ++ chunkOutput
      (binaryProduction (compiledProduction p s h app input)) cs).length := by
    have hx := chunkOutput_length_lower
      (binaryProduction (compiledProduction p s h app input)) cs
      (by intro x; apply binaryProduction_nonempty; rw [compiledProduction_length]; nlinarith)
    have hoff : phaseOffset p m < 10 * p := Nat.mod_lt _ (by omega)
    have hb := (paddingBound_sufficient p s app input hp hpad).1
    simp only [List.length_append]; omega
  rw [← List.drop_append_of_le_length hdrop, List.append_assoc, houtput] at hrun
  simpa only [← List.append_assoc, hword] using hrun



/-- The full ordinary read includes its leading b at phase zero. -/
theorem blockRead_ordinary (p s h m a : ℕ) (app : ℕ → List Bool)
    (hp : 0 < p) (ha : a ∈ [4, 6, 8]) (hordinary : a = 8 → m ≠ h) :
    blockRead p s h m a app = ordinaryRead p s m (if a = 8 then app m else []) := by
  have ha0 : a ≠ 0 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; omega
  have hex : ¬ (a = 8 ∧ m = h) := by
    intro hh; exact hordinary hh.1 hh.2
  simp only [blockRead, assignedRow, if_neg ha0, if_neg hex, ordinaryRow]
  by_cases hm : m = 0
  · subst m
    simp only [ite_true]
    have hp' : p = (p - 1) + 1 := by omega
    have he : ordinaryRead p s 0 (if a = 8 then app 0 else []) =
        b :: (ordinaryRead p s 0 (if a = 8 then app 0 else [])).drop 1 := by
      have hf : ordinaryRead p s 0 (if a = 8 then app 0 else []) =
          b :: (List.replicate 3 b ++ [c] ++ List.replicate 6 b ++
            (List.replicate (p - 1) shortE).flatten ++
            shortBits (if a = 8 then app 0 else []) ++
            List.replicate (s + 1 - 11 * p - 11 * (if a = 8 then app 0 else []).length) c) := by
        conv_lhs => rw [ordinaryRead]
        rw [hp', List.replicate_succ]
        simp [shortE, List.append_assoc]
      rw [hf]; rfl
    exact he.symm
  · simp [hm]

/-- The exact ordinary block output as pending units. -/
def ordinaryUnits (p s m : ℕ) (v : List Bool) : List PendingUnit :=
  [.paddingGroup] ++ v.map PendingUnit.bit ++
    List.replicate (s + (if m = 0 then 1 else 0) - 11 * p - 11 * v.length)
      PendingUnit.neutral

theorem traverse_compiled_ordinary_exact (p s h m a : ℕ) (app : ℕ → List Bool)
    (input : List Bool) (waiting : List Letter) (hp : 0 < p) (hm : m < p)
    (ha : a ∈ [4, 6, 8]) (hordinary : a = 8 → m ≠ h)
    (hpad : paddingBound p app input ≤ s) :
    let W := compiledProduction p s h app input
    let count := s + (if m = 0 then 1 else 0)
    let next := phaseOffset p ((m + 1) % p)
    TagRun (10 * p) (binaryProduction W) count
      ((block W a).drop (phaseOffset p m) ++ waiting)
      ((waiting ++ pendingWord W p (ordinaryUnits p s m (if a = 8 then app m else []))).drop next) := by
  dsimp only
  obtain ⟨cs, last, rest, hcount, hword, hsize, hshort, hspill, hreads, hrun⟩ :=
    traverse_compiled_ordinary_block p s h m a app input waiting hp hm ha hpad
  have houtput : chunkOutput (binaryProduction (compiledProduction p s h app input)) cs ++
      binaryProduction (compiledProduction p s h app input) last =
      pendingWord (compiledProduction p s h app input) p
        (ordinaryUnits p s m (if a = 8 then app m else [])) := by
    rw [chunkOutput_heads]
    have hl : binaryProduction (compiledProduction p s h app input) last =
        morph (compiledProduction p s h app input) [last] := by
      cases last <;> simp [binaryProduction, morph]
    rw [hl, ← morph_append, hreads, blockRead_ordinary p s h m a app hp ha hordinary]
    simpa [morph, binaryProduction, ordinaryUnits] using
      ordinary_output_units (compiledProduction p s h app input) p s m
        (if a = 8 then app m else [])
  have hdrop : phaseOffset p ((m + 1) % p) ≤ (waiting ++ chunkOutput
      (binaryProduction (compiledProduction p s h app input)) cs).length := by
    have hx := chunkOutput_length_lower
      (binaryProduction (compiledProduction p s h app input)) cs
      (by intro x; apply binaryProduction_nonempty; rw [compiledProduction_length];
          have := (paddingBound_sufficient p s app input hp hpad).1; nlinarith)
    have hoff : phaseOffset p ((m + 1) % p) < 10 * p := Nat.mod_lt _ (by omega)
    have hb := (paddingBound_sufficient p s app input hp hpad).1
    simp only [List.length_append]; split at hcount <;> omega
  rw [← List.drop_append_of_le_length hdrop, List.append_assoc, houtput] at hrun
  exact hrun


theorem tagRun_append {α : Type} {β : ℕ} {prod : α → List α}
    {n k : ℕ} {u v w : List α} (h : TagRun β prod n u v)
    (g : TagRun β prod k v w) : TagRun β prod (n + k) u w := by
  induction h with
  | zero => simpa using g
  | cons step run ih => simpa [Nat.succ_add] using TagRun.cons step (ih g)

def nextPhase (p m : ℕ) : ℕ := (m + 1) % p

theorem traverse_E_prefix (p s h m n : ℕ) (app : ℕ → List Bool)
    (input : List Bool) (waiting : List Letter) (hp : 0 < p) (hm : m < p)
    (hpad : paddingBound p app input ≤ s) :
    let W := compiledProduction p s h app input
    ∃ steps out,
      pendingBits out = [] ∧
      TagRun (10 * p) (binaryProduction W) steps
        (((List.replicate n (block W 4)).flatten ++ waiting).drop (phaseOffset p m))
        ((waiting ++ pendingWord W p out).drop (phaseOffset p ((m + n) % p))) := by
  dsimp only
  induction n generalizing m waiting with
  | zero =>
    refine ⟨0, [], by simp [pendingBits], ?_⟩
    simpa [Nat.mod_eq_of_lt hm, pendingWord] using
      (TagRun.zero (((List.replicate 0 (block (compiledProduction p s h app input) 4)).flatten ++ waiting).drop
        (phaseOffset p m)))
  | succ n ih =>
    let W := compiledProduction p s h app input
    let output := ordinaryUnits p s m []
    let rem := (List.replicate n (block W 4)).flatten ++ waiting
    have hbound : phaseOffset p m ≤ (block W 4).length := by
      have ht := compiled_unit_offset_bound p s h m app input hp hpad (.bit false)
      simpa [unitWord, W, block_length] using Nat.le_of_lt ht
    have first := traverse_compiled_ordinary_exact p s h m 4 app input rem hp hm (by simp)
      (by simp) hpad
    have hfirst : TagRun (10 * p) (binaryProduction W)
        (s + (if m = 0 then 1 else 0))
        (((List.replicate (n + 1) (block W 4)).flatten ++ waiting).drop (phaseOffset p m))
        ((rem ++ pendingWord W p output).drop (phaseOffset p (nextPhase p m))) := by
      simpa [W, output, rem, nextPhase, List.replicate_succ, List.append_assoc,
        List.drop_append_of_le_length hbound] using first
    have hn : nextPhase p m < p := Nat.mod_lt _ hp
    obtain ⟨steps, out, hbits, hrest⟩ := ih (nextPhase p m) (waiting ++ pendingWord W p output) hn
    have hrest' : TagRun (10 * p) (binaryProduction W) steps
        ((rem ++ pendingWord W p output).drop (phaseOffset p (nextPhase p m)))
        ((waiting ++ pendingWord W p (output ++ out)).drop (phaseOffset p ((m + (n+1)) % p))) := by
      have hphase : (nextPhase p m + n) % p = (m + (n+1)) % p := by
        simp [nextPhase, Nat.add_mod, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      simpa [W, rem, pendingWord_append, List.append_assoc, hphase] using hrest
    refine ⟨_, output ++ out, ?_, tagRun_append hfirst hrest'⟩
    rw [pendingBits_append, hbits, List.append_nil]
    exact ordinary_output_decodes p s m []


/-- Traversing a whole padding group returns to the same phase. -/
theorem traverse_padding_group (p s h m : ℕ) (app : ℕ → List Bool)
    (input : List Bool) (waiting : List Letter) (hp : 0 < p) (hm : m < p)
    (hpad : paddingBound p app input ≤ s) :
    let W := compiledProduction p s h app input
    ∃ steps out, pendingBits out = [] ∧
      TagRun (10 * p) (binaryProduction W) steps
        ((unitWord W p .paddingGroup ++ waiting).drop (phaseOffset p m))
        ((waiting ++ pendingWord W p out).drop (phaseOffset p m)) := by
  obtain ⟨steps, out, hb, hr⟩ := traverse_E_prefix p s h m p app input waiting hp hm hpad
  refine ⟨steps, out, hb, ?_⟩
  simpa [unitWord, Nat.add_mod, Nat.mod_eq_of_lt hm] using hr

/-- All finite interleavings of G and complete E^p groups can be crossed.
The physical queue, including appended output and the spill, is exact. -/
theorem traverse_padding_prefix (p s h m : ℕ) (app : ℕ → List Bool)
    (input : List Bool) (pre : List PendingUnit) (waiting : List Letter)
    (hp : 0 < p) (hm : m < p) (hpad : paddingBound p app input ≤ s)
    (hprefix : ∀ u ∈ pre, u = .neutral ∨ u = .paddingGroup) :
    let W := compiledProduction p s h app input
    ∃ steps out, pendingBits out = [] ∧
      TagRun (10 * p) (binaryProduction W) steps
        ((pendingWord W p pre ++ waiting).drop (phaseOffset p m))
        ((waiting ++ pendingWord W p out).drop (phaseOffset p m)) := by
  dsimp only
  induction pre generalizing waiting with
  | nil =>
    refine ⟨0, [], by simp [pendingBits], ?_⟩
    simpa [pendingWord] using TagRun.zero (waiting.drop (phaseOffset p m))
  | cons u us ih =>
    let W := compiledProduction p s h app input
    have hunit := hprefix u (by simp)
    have htail : ∀ v ∈ us, v = .neutral ∨ v = .paddingGroup := by
      intro v hv; exact hprefix v (by simp [hv])
    obtain ⟨n, output, houtput, hfirst⟩ :
        ∃ n output, pendingBits output = [] ∧
          TagRun (10 * p) (binaryProduction W) n
            ((unitWord W p u ++ (pendingWord W p us ++ waiting)).drop (phaseOffset p m))
            ((pendingWord W p us ++ waiting ++ pendingWord W p output).drop (phaseOffset p m)) := by
      rcases hunit with rfl | rfl
      · let output := List.replicate s PendingUnit.neutral
        have hoff : phaseOffset p m ≤ W.length := Nat.le_of_lt
          (compiled_unit_offset_bound p s h m app input hp hpad .neutral)
        refine ⟨s, output, ?_, ?_⟩
        · simp [output, pendingBits, List.flatMap_replicate]
        · simpa [unitWord, W, output, List.drop_append_of_le_length hoff] using
            traverse_compiled_neutral p s h m app input (pendingWord W p us ++ waiting) hp hm hpad
      · exact traverse_padding_group p s h m app input (pendingWord W p us ++ waiting) hp hm hpad
    obtain ⟨k, out, hout, hrest⟩ := ih (waiting ++ pendingWord W p output) htail
    have hrest' : TagRun (10 * p) (binaryProduction W) k
        ((pendingWord W p us ++ waiting ++ pendingWord W p output).drop (phaseOffset p m))
        ((waiting ++ pendingWord W p (output ++ out)).drop (phaseOffset p m)) := by
      simpa [W, pendingWord_append, List.append_assoc] using hrest
    refine ⟨n + k, output ++ out, ?_, ?_⟩
    · rw [pendingBits_append, houtput, hout]; rfl
    · simpa [W, pendingWord, List.append_assoc] using tagRun_append hfirst hrest'


/-- A finite padding prefix followed by a bit simulates the actual ordinary
cyclic successor. The remainder explicitly includes both rounds of appended
units, so it also covers an empty original tail. -/
theorem traverse_prefix_and_bit (P : CyclicProgram) (s h : ℕ)
    (app : ℕ → List Bool) (input : List Bool) (pc : Fin P.period)
    (pre rest : List PendingUnit) (bit : Bool)
    (hpad : paddingBound P.period app input ≤ s)
    (happ : app pc.val = P.appendant pc)
    (hpre : ∀ u ∈ pre, u = .neutral ∨ u = .paddingGroup)
    (hordinary : bit = true → pc.val ≠ h) :
    let W := compiledProduction P.period s h app input
    let cfg : CyclicConfig P := ⟨pc, bit :: pendingBits rest⟩
    let successor : CyclicConfig P :=
      ⟨advancePC P pc, pendingBits rest ++ (if bit then P.appendant pc else [])⟩
    ∃ steps final, 0 < steps ∧ CyclicStep P cfg successor ∧
      TagRun (10 * P.period) (binaryProduction W) steps
        ((pendingWord W P.period (pre ++ .bit bit :: rest)).drop
          (phaseOffset P.period pc.val)) final ∧
      Represents P W successor final := by
  dsimp only
  let p := P.period
  let m := pc.val
  let W := compiledProduction p s h app input
  let a := if bit then 8 else 6
  let v := if bit then app m else []
  have hbit : unitWord W p (.bit bit) = block W a := rfl
  have hm : m < p := pc.isLt
  obtain ⟨n, out, hout, hrun⟩ :=
    traverse_padding_prefix p s h m app input pre (pendingWord W p (.bit bit :: rest))
      P.positive hm hpad hpre
  have hoff : phaseOffset p m ≤ (block W a).length := by
    rw [← hbit]
    exact Nat.le_of_lt (compiled_unit_offset_bound p s h m app input P.positive hpad (.bit bit))
  have ha : a ∈ [4, 6, 8] := by dsimp [a]; cases bit <;> simp
  have ho : a = 8 → m ≠ h := by
    intro hh; cases bit with
    | false => simp [a] at hh
    | true => exact hordinary rfl
  have hblock := traverse_compiled_ordinary_exact p s h m a app input
    (pendingWord W p (rest ++ out)) P.positive hm ha ho hpad
  have hv : (if a = 8 then app m else []) = v := by cases bit <;> rfl
  let output := ordinaryUnits p s m v
  have hfirst : TagRun (10 * p) (binaryProduction W) n
      ((pendingWord W p (pre ++ .bit bit :: rest)).drop (phaseOffset p m))
      ((block W a ++ pendingWord W p (rest ++ out)).drop (phaseOffset p m)) := by
    simpa [W, p, m, pendingWord_append, pendingWord, hbit, List.append_assoc] using hrun
  have hsecond : TagRun (10 * p) (binaryProduction W)
      (s + (if m = 0 then 1 else 0))
      ((block W a ++ pendingWord W p (rest ++ out)).drop (phaseOffset p m))
      ((pendingWord W p (rest ++ out ++ output)).drop (phaseOffset p (nextPhase p m))) := by
    simpa [W, p, m, output, hv, nextPhase, pendingWord_append,
      List.drop_append_of_le_length hoff] using hblock
  let units := rest ++ out ++ output
  have hunits : units ≠ [] := by
    dsimp [units, output, ordinaryUnits]
    simp
  obtain ⟨first, tail, heq⟩ := List.exists_cons_of_ne_nil hunits
  have hdecode : pendingBits units = pendingBits rest ++ (if bit then P.appendant pc else []) := by
    rw [show units = rest ++ out ++ output by rfl, pendingBits_append, pendingBits_append, hout]
    have hh : pendingBits output = v := ordinary_output_decodes p s m v
    rw [hh]
    simp only [List.append_nil]
    simp [v, m, happ]
  refine ⟨n + (s + (if m = 0 then 1 else 0)),
    (pendingWord W p units).drop (phaseOffset p (nextPhase p m)), ?_, ?_, ?_, ?_⟩
  · have hh := (paddingBound_sufficient p s app input P.positive hpad).1
    omega
  · exact CyclicStep.read pc bit (pendingBits rest)
  · exact tagRun_append hfirst hsecond
  · rw [heq] at hdecode ⊢
    apply compiled_represents_boundary P s h input app
    · exact hpad
    · exact hdecode


/-- The first decoded bit is preceded by precisely a finite padding prefix. -/
theorem pending_first_bit (us : List PendingUnit) (bit : Bool) (tail : List Bool)
    (hbits : pendingBits us = bit :: tail) :
    ∃ pre rest, us = pre ++ .bit bit :: rest ∧
      (∀ u ∈ pre, u = .neutral ∨ u = .paddingGroup) ∧ pendingBits rest = tail := by
  induction us with
  | nil => simp [pendingBits] at hbits
  | cons u us ih =>
    cases u with
    | neutral =>
      have hh : pendingBits us = bit :: tail := by simpa [pendingBits] using hbits
      obtain ⟨pre, rest, heq, hp, hr⟩ := ih hh
      refine ⟨.neutral :: pre, rest, ?_, ?_, hr⟩
      · simp [heq]
      · intro v hv; simp only [List.mem_cons] at hv; rcases hv with rfl | hv
        · exact Or.inl rfl
        · exact hp v hv
    | paddingGroup =>
      have hh : pendingBits us = bit :: tail := by simpa [pendingBits] using hbits
      obtain ⟨pre, rest, heq, hp, hr⟩ := ih hh
      refine ⟨.paddingGroup :: pre, rest, ?_, ?_, hr⟩
      · simp [heq]
      · intro v hv; simp only [List.mem_cons] at hv; rcases hv with rfl | hv
        · exact Or.inr rfl
        · exact hp v hv
    | bit value =>
      have hh : value = bit ∧ pendingBits us = tail := by simpa [pendingBits] using hbits
      obtain ⟨rfl, hr⟩ := hh
      exact ⟨[], us, rfl, by simp, hr⟩

/-- Preservation from the existing invariant itself, not just an explicitly
presented prefix. A one at the distinguished halt row is excluded. -/
theorem represents_ordinary_successor (P : CyclicProgram) (s h : ℕ)
    (app : ℕ → List Bool) (input : List Bool) (pc : Fin P.period)
    (bit : Bool) (tail : List Bool) (word : List Letter)
    (hpad : paddingBound P.period app input ≤ s)
    (happ : app pc.val = P.appendant pc)
    (hordinary : bit = true → pc.val ≠ h)
    (hrep : Represents P (compiledProduction P.period s h app input) ⟨pc, bit :: tail⟩ word) :
    let W := compiledProduction P.period s h app input
    let successor : CyclicConfig P :=
      ⟨advancePC P pc, tail ++ (if bit then P.appendant pc else [])⟩
    ∃ steps final, 0 < steps ∧ CyclicStep P ⟨pc, bit :: tail⟩ successor ∧
      TagRun (10 * P.period) (binaryProduction W) steps word final ∧
      Represents P W successor final := by
  obtain ⟨first, rest, hbits, _, hword⟩ := hrep
  obtain ⟨pre, remaining, heq, hpre, htail⟩ := pending_first_bit (first :: rest) bit tail hbits
  obtain ⟨steps, final, hpositive, hcyclic, hrun, hfinal⟩ :=
    traverse_prefix_and_bit P s h app input pc pre remaining bit hpad happ hpre hordinary
  refine ⟨steps, final, hpositive, ?_, ?_, ?_⟩
  · simpa [htail] using hcyclic
  · rw [hword, heq]; exact hrun
  · simpa [htail] using hfinal

/-- The independent simulation alphabet embeds exactly into the binary alphabet
used by the five-tile development. -/
def toBasicLetter : Letter → Pcp5Lean.Letter
  | .b => .b
  | .c => .c

inductive BasicRun (β : ℕ) (U : List Pcp5Lean.Letter) : ℕ →
    List Pcp5Lean.Letter → List Pcp5Lean.Letter → Prop
  | zero (word) : BasicRun β U 0 word word
  | cons {n x y z} : Pcp5Lean.Step β U x y → BasicRun β U n y z →
      BasicRun β U (n + 1) x z

theorem tagRun_to_basic {β n : ℕ} {U : List Pcp5Lean.Letter} {W x y : List Letter}
    (hW : W.map toBasicLetter = U ++ [Pcp5Lean.Letter.b])
    (run : TagRun β (binaryProduction W) n x y) :
    BasicRun β U n (x.map toBasicLetter) (y.map toBasicLetter) := by
  induction run with
  | zero => exact BasicRun.zero _
  | @cons n x y z step run ih =>
    apply BasicRun.cons _ ih
    obtain ⟨a, rest, hx, hlen, hy⟩ := step
    refine ⟨toBasicLetter a, rest.map toBasicLetter, ?_, ?_, ?_⟩
    · simp [hx]
    · simpa using hlen
    · rw [hy, List.map_append, List.map_drop]
      congr 1
      cases a <;> simp [binaryProduction, toBasicLetter, Pcp5Lean.production, hW]

/-- The preserved invariant can be advanced by a nonempty run of the
actual `Pcp5Lean.Step`, using the concrete compiler's U ++ [b] production. -/
theorem represents_ordinary_successor_basic (P : CyclicProgram) (s h : ℕ)
    (app : ℕ → List Bool) (input : List Bool) (pc : Fin P.period)
    (bit : Bool) (tail : List Bool) (word : List Letter)
    (hpad : paddingBound P.period app input ≤ s)
    (happ : app pc.val = P.appendant pc)
    (hordinary : bit = true → pc.val ≠ h)
    (hrep : Represents P (compiledProduction P.period s h app input) ⟨pc, bit :: tail⟩ word) :
    ∃ U steps final,
      (compiledProduction P.period s h app input).map toBasicLetter = U ++ [Pcp5Lean.Letter.b] ∧
      0 < steps ∧
      CyclicStep P ⟨pc, bit :: tail⟩
        ⟨advancePC P pc, tail ++ (if bit then P.appendant pc else [])⟩ ∧
      BasicRun (10 * P.period) U steps (word.map toBasicLetter) (final.map toBasicLetter) ∧
      Represents P (compiledProduction P.period s h app input)
        ⟨advancePC P pc, tail ++ (if bit then P.appendant pc else [])⟩ final := by
  obtain ⟨V, hV, _⟩ := compiledProduction_suffix P.period s h app input P.positive
    (paddingBound_sufficient P.period s app input P.positive hpad).2.1
  have hW : (compiledProduction P.period s h app input).map toBasicLetter =
      V.map toBasicLetter ++ [Pcp5Lean.Letter.b] := by simp [hV, toBasicLetter]
  obtain ⟨n, final, hn, hcyclic, hr, hfinal⟩ :=
    represents_ordinary_successor P s h app input pc bit tail word hpad happ hordinary hrep
  exact ⟨V.map toBasicLetter, n, final, hW, hn, hcyclic, tagRun_to_basic hW hr, hfinal⟩

#print axioms represents_ordinary_successor_basic
#print axioms represents_ordinary_successor
#print axioms traverse_prefix_and_bit
#print axioms traverse_padding_prefix
#print axioms traverse_compiled_neutral
#print axioms traverse_compiled_ordinary_exact
end Pcp5Lean.Simulation
