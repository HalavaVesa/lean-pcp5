import Pcp5Lean.Simulation

namespace Pcp5Lean.Simulation

open Letter
set_option maxHeartbeats 800000

/-- Split a nonempty word into all its complete deletion chunks and its
final nonempty (possibly deletion-sized) chunk. The heads are indexed in
the original word, not in any subsequently appended output. -/
theorem physical_chunks {α : Type} (β n : ℕ) (xs : List α)
    (hβ : 0 < β) (hlo : n * β < xs.length)
    (hhi : xs.length ≤ (n + 1) * β) :
    ∃ (cs : List (α × List α)) (a : α) (rest : List α),
      cs.length = n ∧ chunkWord cs ++ (a :: rest) = xs ∧
      (∀ x ∈ cs, (chunk x).length = β) ∧ (a :: rest).length ≤ β ∧
      (∀ k, k < n → (cs[k]?).map Prod.fst = xs[k * β]?) ∧
      some a = xs[n * β]? := by
  induction n generalizing xs with
  | zero =>
    cases xs with
    | nil => simp at hlo
    | cons a rest =>
      refine ⟨[], a, rest, by simp, by simp [chunkWord], by simp, ?_, ?_, ?_⟩
      · simpa using hhi
      · intro k hk; omega
      · simp
  | succ n ih =>
    have hfirst : β ≤ xs.length := by nlinarith
    have htail : n * β < (xs.drop β).length := by
      simp only [List.length_drop, Nat.succ_mul] at *; omega
    have htailhi : (xs.drop β).length ≤ (n + 1) * β := by simp; nlinarith
    obtain ⟨cs, a, rest, hlen, hword, hsize, hshort, hheads, hlast⟩ :=
      ih (xs.drop β) htail htailhi
    have htlen : (xs.take β).length = β := by simp [Nat.min_eq_left hfirst]
    have htne : xs.take β ≠ [] := by
      intro he; rw [he] at htlen; simp at htlen; omega
    obtain ⟨x, tail, heq⟩ := List.exists_cons_of_ne_nil htne
    refine ⟨(x, tail) :: cs, a, rest, by simp [hlen], ?_, ?_, hshort, ?_, ?_⟩
    · simp only [chunkWord, List.flatMap_cons, chunk, List.append_assoc]
      change (x :: tail) ++ (chunkWord cs ++ (a :: rest)) = xs
      rw [hword, ← heq, List.take_append_drop]
    · intro y hy
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hy
      · simpa [chunk, ← heq] using htlen
      · exact hsize y hy
    · intro k hk
      cases k with
      | zero =>
        have hx : some x = xs[0]? := by
          have hh := congrArg (fun l : List α => l[0]?) heq
          simpa [List.getElem?_take, hβ] using hh.symm
        simpa using hx
      | succ k =>
        have hk' : k < n := by omega
        have hh := hheads k hk'
        simpa [List.getElem?_drop, Nat.succ_mul, Nat.add_comm] using hh
    · simpa [List.getElem?_drop, Nat.succ_mul, Nat.add_comm] using hlast

/-- The physical samples of an ordinary E/0/1 block: at phase zero the
first head is the leading b, followed by the assigned row. -/
def blockRead (p s h m a : ℕ) (app : ℕ → List Bool) : List Letter :=
  (if m = 0 then [b] else []) ++ assignedRow p s h app m a

theorem ordinary_block_geometry (p s h m a : ℕ) (app : ℕ → List Bool)
    (input : List Bool) (hp : 0 < p) (hm : m < p)
    (ha : a ∈ [4, 6, 8]) (hpad : paddingBound p app input ≤ s) :
    let β := 10 * p
    let P := compiledProduction p s h app input
    let off := phaseOffset p m
    let count := s + (if m = 0 then 1 else 0)
    let next := phaseOffset p ((m + 1) % p)
    (count - 1) * β < ((block P a).drop off).length ∧
    ((block P a).drop off).length ≤ count * β ∧
    count * β = ((block P a).drop off).length + next ∧
    (blockRead p s h m a app).length = count ∧
    ∀ k < count, ((block P a).drop off)[k * β]? = (blockRead p s h m a app)[k]? := by
  dsimp only
  have ha' : a ≤ 10 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; omega
  have ha4 : 4 ≤ a := by simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; omega
  have hβ : 0 < 10 * p := by omega
  have hs : 1 ≤ s := by have := (paddingBound_sufficient p s app input hp hpad).1; omega
  have hpl := compiledProduction_length p s h app input
  have hbl := block_length (compiledProduction p s h app input) a ha'
  have row := sample_compiled_assigned_track p s h m a app input hp hm (by simp only [List.mem_cons, List.not_mem_nil, or_false] at *; omega) hpad
  have hrow : (assignedRow p s h app m a).length = s := by
    have he := congrArg List.length row
    simpa [sampleTrack] using he.symm
  by_cases hm0 : m = 0
  · subst m
    have hoff : phaseOffset p 0 = 1 := offset_zero p hp
    have hn : phaseOffset p ((0 + 1) % p) = 10 * p - 9 := by
      by_cases hp1 : p = 1
      · subst p; decide
      · have hmod : (0 + 1) % p = 1 := Nat.mod_eq_of_lt (by omega)
        rw [hmod, phaseOffset, offset_positive p 1 (by omega) (by omega)]
        omega
    have hj : trackIndex p 0 a = 10 * p + 1 - a := by
      unfold trackIndex
      have he : 1 + 10 * p - 10 * 0 + 10 * p - a =
          (10 * p + 1 - a) + 10 * p := by omega
      rw [he, Nat.add_mod, Nat.mod_self, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
    simp only [hoff, hn, ↓reduceIte, List.length_drop, hbl, hpl, blockRead,
      List.length_append, List.length_cons, List.length_nil, hrow]
    refine ⟨?_, ?_, ?_, by omega, ?_⟩
    · simp
    · simp [Nat.add_mul]; omega
    · simp [Nat.add_mul]; omega
    intro k hk
    cases k with
    | zero =>
      simp only [block, List.append_assoc, List.getElem?_drop, zero_mul, Nat.add_zero, List.getElem?_cons_zero]
      rw [List.getElem?_append_left (by simp only [List.length_replicate]; omega)]
      simp [List.getElem?_replicate]; omega
    | succ k =>
      have hk' : k < s := by omega
      have hr := congrArg (fun xs : List Letter => xs[k]?) row
      simp only [sampleTrack, List.getElem?_map, List.getElem?_range hk', Option.map_some] at hr
      have hjlt : trackIndex p 0 a < 10 * p := Nat.mod_lt _ hβ
      have hi : k * (10 * p) + trackIndex p 0 a <
          (compiledProduction p s h app input).length := by rw [hpl]; nlinarith
      have he : (compiledProduction p s h app input)[k * (10 * p) + trackIndex p 0 a]? =
          (assignedRow p s h app 0 a)[k]? := by
        rw [List.getElem?_eq_getElem hi] at hr ⊢
        simp only [Option.getD_some, Option.some.injEq] at hr
        exact hr
      simp only [block, List.append_assoc, List.getElem?_drop, List.cons_append,
        List.nil_append, List.getElem?_cons_succ]
      rw [List.getElem?_append_right (by simp only [List.length_replicate]; nlinarith)]
      have hind : 1 + (k + 1) * (10 * p) - a = k * (10 * p) + trackIndex p 0 a := by rw [hj, Nat.succ_mul]; omega
      simp only [List.length_replicate]
      rw [hind]
      rw [List.getElem?_append_left (by simpa [hpl] using hi)]
      exact he
  · have hoff : phaseOffset p m = 1 + 10 * (p - m) := offset_positive p m (by omega) hm
    have ho : 11 ≤ phaseOffset p m := by rw [hoff]; omega
    have hot : phaseOffset p m < 10 * p := Nat.mod_lt _ hβ
    have hn : phaseOffset p ((m + 1) % p) = phaseOffset p m - 10 := by
      have hnext := phaseOffset_advance p m hp hm
      have hnlt : phaseOffset p ((m + 1) % p) < 10 * p := Nat.mod_lt _ hβ
      by_cases hw : phaseOffset p ((m + 1) % p) + 10 < 10 * p
      · rw [Nat.mod_eq_of_lt hw] at hnext; omega
      · rw [Nat.mod_eq_sub_mod (by omega)] at hnext
        have hh : phaseOffset p ((m + 1) % p) + 10 - 10 * p < 10 * p := by omega
        rw [Nat.mod_eq_of_lt hh] at hnext
        omega
    have hj : trackIndex p m a = phaseOffset p m - a := by
      unfold trackIndex phaseOffset at *
      rw [offset_positive p m (by omega) hm] at *
      have he : 1 + 10 * p - 10 * m + 10 * p - a =
          (1 + 10 * (p - m) - a) + 10 * p := by omega
      rw [he, Nat.add_mod, Nat.mod_self, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
    simp only [hn, if_neg hm0, Nat.add_zero, List.length_drop, hbl, hpl, blockRead,
      List.nil_append, hrow]
    refine ⟨?_, ?_, ?_, trivial, ?_⟩
    · have hsprod : (s - 1) * (10 * p) + 10 * p = s * (10 * p) := by
        rw [← Nat.succ_mul]; congr 1; omega
      omega
    · omega
    · have hlong : phaseOffset p m ≤ s * (10 * p) + 10 := by
        have hh : 10 * p ≤ s * (10 * p) := by nlinarith
        omega
      omega
    intro k hk
    have hr := congrArg (fun xs : List Letter => xs[k]?) row
    simp only [sampleTrack, List.getElem?_map, List.getElem?_range hk, Option.map_some] at hr
    have hjlt : trackIndex p m a < 10 * p := Nat.mod_lt _ hβ
    have hi : k * (10 * p) + trackIndex p m a <
        (compiledProduction p s h app input).length := by rw [hpl]; nlinarith
    have he : (compiledProduction p s h app input)[k * (10 * p) + trackIndex p m a]? =
        (assignedRow p s h app m a)[k]? := by
      rw [List.getElem?_eq_getElem hi] at hr ⊢
      simp only [Option.getD_some] at hr
      exact hr
    simp only [block, List.append_assoc, List.getElem?_drop]
    rw [List.getElem?_append_right (by simp only [List.length_replicate]; nlinarith)]
    have hind : phaseOffset p m + k * (10 * p) - a = k * (10 * p) + trackIndex p m a := by
      rw [hj]; omega
    simp only [List.length_replicate]
    rw [hind, List.getElem?_append_left (by simpa [hpl] using hi)]
    exact he

/-- One ordinary E/0/1 block is traversed by legal compiled tag steps.
The final spill is exactly the next phase offset; `waiting` is arbitrary,
including empty. The listed heads are the actual heads of the full chunks
and the crossing chunk, in order. -/
theorem traverse_compiled_ordinary_block (p s h m a : ℕ) (app : ℕ → List Bool)
    (input : List Bool) (waiting : List Letter) (hp : 0 < p) (hm : m < p)
    (ha : a ∈ [4, 6, 8]) (hpad : paddingBound p app input ≤ s) :
    let β := 10 * p
    let P := compiledProduction p s h app input
    let count := s + (if m = 0 then 1 else 0)
    let next := phaseOffset p ((m + 1) % p)
    ∃ (cs : List (Letter × List Letter)) (last : Letter) (rest : List Letter),
      cs.length + 1 = count ∧
      chunkWord cs ++ (last :: rest) = (block P a).drop (phaseOffset p m) ∧
      (∀ x ∈ cs, (chunk x).length = β) ∧
      (last :: rest).length ≤ β ∧
      β - (last :: rest).length = next ∧
      cs.map Prod.fst ++ [last] = blockRead p s h m a app ∧
      TagRun β (binaryProduction P) count
        ((block P a).drop (phaseOffset p m) ++ waiting)
        ((waiting ++ chunkOutput (binaryProduction P) cs).drop next ++
          binaryProduction P last) := by
  dsimp only
  have geom := ordinary_block_geometry p s h m a app input hp hm ha hpad
  dsimp only at geom
  obtain ⟨hlo, hhi, hnext, hreadlen, hread⟩ := geom
  have hc : 1 ≤ s + (if m = 0 then 1 else 0) := by
    have hh := (paddingBound_sufficient p s app input hp hpad).1
    omega
  obtain ⟨cs, last, rest, hcs, hword, hsize, hshort, hheads, hlast⟩ :=
    physical_chunks (10 * p) (s + (if m = 0 then 1 else 0) - 1)
      ((block (compiledProduction p s h app input) a).drop (phaseOffset p m))
      (by omega) hlo (by simpa [Nat.sub_add_cancel hc] using hhi)
  have hcount : cs.length + 1 = s + (if m = 0 then 1 else 0) := by omega
  have hspill : 10 * p - (last :: rest).length = phaseOffset p ((m + 1) % p) := by
    have hwlen := congrArg List.length hword
    simp only [List.length_append, List.length_cons] at hwlen
    have hchunklen : ∀ (ds : List (Letter × List Letter)),
        (∀ x ∈ ds, (chunk x).length = 10 * p) →
        (chunkWord ds).length = ds.length * (10 * p) := by
      intro ds
      induction ds with
      | nil => simp [chunkWord]
      | cons x xs ih =>
        intro hsz
        have hx : (chunk x).length = 10 * p := hsz x (by simp)
        have hxs : ∀ y ∈ xs, (chunk y).length = 10 * p := by
          intro y hy; exact hsz y (by simp [hy])
        change (chunk x ++ chunkWord xs).length = (xs.length + 1) * (10 * p)
        rw [List.length_append, hx, ih hxs, Nat.add_mul, Nat.one_mul, Nat.add_comm]
    have hl := hchunklen cs hsize
    simp only [List.length_cons] at hshort ⊢
    rw [hl] at hwlen
    have hn' : (cs.length + 1) * (10 * p) =
        (chunkWord cs).length + (1 + rest.length) + phaseOffset p ((m + 1) % p) := by
      rw [hcount]
      rw [← hword] at hnext
      simpa only [List.length_append, List.length_cons, Nat.add_comm] using hnext
    rw [hl, Nat.succ_mul] at hn'
    omega
  have hreads : cs.map Prod.fst ++ [last] = blockRead p s h m a app := by
    apply List.ext_getElem?
    intro k
    by_cases hk : k < cs.length
    · rw [List.getElem?_append_left (by simpa using hk), List.getElem?_map]
      rw [hheads k (by omega), hread k (by omega)]
    · by_cases he : k = cs.length
      · subst k
        rw [List.getElem?_append_right (by simp), List.length_map, Nat.sub_self]
        simp only [List.getElem?_cons_zero]
        rw [hlast, hread _ (by omega), ← hcs]
      · have hnone : cs.length + 1 ≤ k := by omega
        rw [List.getElem?_eq_none (by simp [hnone]), List.getElem?_eq_none (by omega)]
  have hrun := compiler_self_funded_crossing p s h app input hp hpad cs last rest waiting
    hsize hshort (by omega)
  refine ⟨cs, last, rest, hcount, hword, hsize, hshort, hspill, hreads, ?_⟩
  rw [hcount, hspill] at hrun
  simpa only [← List.append_assoc, hword] using hrun

#print axioms traverse_compiled_ordinary_block

end Pcp5Lean.Simulation
