import Pcp5Lean.GrowthClosure

/-! Physical growth boundary closure, with explicit capacity and FIFO cuts. -/
namespace Pcp5Lean.Simulation.Stage32
open Pcp5Lean.Simulation Pcp5Lean.Simulation.Stage1 Pcp5Lean.Simulation.Stage2
open Pcp5Lean.Simulation.Stage3

/-- At the cut immediately after consuming the tape prefix, all tape and
counter words have been restored to their ordinary, live encodings. -/
def freshInter (left right : List Bool) (n : ℕ) : InterData :=
  ⟨false, false, initialKeys left, List.replicate n true, initialKeys right⟩

theorem freshInter_facts (left right : List Bool) (n : ℕ)
    (pos : 0 < n) (lo : left.length + right.length ≤ n)
    (hi : n < 2 * (left.length + right.length)) :
    interValid (freshInter left right n) ∧
    InterCapacityInvariant (freshInter left right n) ∧
    liveCount (freshInter left right n).counters = n ∧
    (freshInter left right n).left.map keySymbol = left ∧
    (freshInter left right n).right.map keySymbol = right := by
  have valid : ∀ xs : List Bool, ∀ k ∈ initialKeys xs, 1 ≤ k ∧ k ≤ 4 := by
    intro xs k hk
    simp only [initialKeys, List.mem_map] at hk
    obtain ⟨b, _, rfl⟩ := hk
    cases b <;> simp
  have syms : ∀ xs : List Bool, (initialKeys xs).map keySymbol = xs := by
    intro xs
    induction xs with
    | nil => rfl
    | cons b xs ih =>
      change keySymbol (if b then 2 else 1) :: (initialKeys xs).map keySymbol = b :: xs
      rw [ih]
      cases b <;> rfl
  have count : unmarkedCount (initialKeys left ++ initialKeys right) = left.length + right.length := by
    have h : initialKeys left ++ initialKeys right = initialKeys (left ++ right) := by
      simp [initialKeys]
    rw [h, initialKeys_count, List.length_append]
  simp only [freshInter, interValid, InterCapacityInvariant, interTapeCount] at *
  refine ⟨⟨valid left, valid right⟩, ?_⟩
  simp [count, liveCount, pos, lo, hi, syms]

/-- The offset D and the tape before the next state are traversed by actual
cyclic steps. The state-first cut preserves the cyclic order across the
physical counter block; no permutation of the queue is assumed. -/
theorem offset_doubling_to_fresh (N k n : ℕ) (rules : Rules)
    (pre before middle after : List Bool) (hk : 1 ≤ k ∧ k ≤ N)
    (even : n % 2 = 0) :
    SafeRun (program N rules) (halt N rules)
      (pre.length * p N + ((p N + 40) + before.length * p N + p N + middle.length * p N +
        n * z N + (after ++ pre).length * p N + (p N - 40)) + before.length * p N)
      ⟨Stage1.marker N false, symbols N pre ++ doubleMarker N ++ symbols N before ++
        state1 N k false ++ symbols N middle ++ counters N n ++ symbols N after⟩
      (interConfig N k rules (freshInter middle (after ++ pre ++ before) (2*n))) := by
  have hd := table32_after_tape_prefix N k n rules pre before middle after hk even
  have ht := transport_symbols_zero N rules before
    (state1 N k false ++ symbols N middle ++ counters N (2*n) ++ symbols N (after ++ pre))
  have all := safe_append _ _ hd (by simpa [List.append_assoc] using ht)
  have keys (xs : List Bool) : tapes N (initialKeys xs) = symbols N xs := by
    simp only [tapes, initialKeys, symbols, List.flatMap_map]
    rfl
  simpa [interConfig, freshInter, keys, mixedWords, counters, List.flatMap_replicate,
    symbols, List.flatMap_append, List.append_assoc] using all

/-- Composed unflagged two-write and doubling, starting from the actual
isolated Stage 3 queue. Capacity assumptions are explicit, not inferred
from the flag. -/
theorem isolated_two_write_to_fresh (N i : ℕ) (rules : Rules) (e : InterData)
    (read a b : Bool) (rest : List ℕ)
    (hi : 1 ≤ i ∧ i ≤ N) (one : liveCount e.counters = 1) (lower : e.phase = false)
    (head : e.left = (if read then 2 else 1) :: rest)
    (hr : ∀ k ∈ rest, 3 ≤ k ∧ k ≤ 4) (hq : ∀ k ∈ e.right, 3 ≤ k ∧ k ≤ 4)
    (hw : (rules i read).write = .two a b) (flag : reentryFlag e.flag e.phase = false)
    (ht : 1 ≤ (rules i read).target ∧ (rules i read).target ≤ N)
    (even : e.counters.length % 2 = 0) :
    ∃ time, SafeRun (program N rules) (halt N rules) time
      ⟨Stage1.marker10 N true, state3 N i (reentryFlag e.flag e.phase) ++
        testObjects N (e.left ++ mixedKeys e.counters e.phase ++ e.right) true⟩
      (interConfig N (rules i read).target rules
        (freshInter (rest.map keySymbol) (e.right.map keySymbol ++ [a,b]) (2 * e.counters.length))) := by
  have w := interleaved_isolated_two_write N i rules e read a b rest hi one lower head hr hq hw
  rw [flag] at w
  have d := offset_doubling_to_fresh N (rules i read).target e.counters.length rules
    [] [a,b] (rest.map keySymbol) (e.right.map keySymbol) ht even
  have all := safe_append _ _ w (by simpa [symbols, List.append_assoc] using d)
  exact ⟨_, by simpa [flag, symbols, List.append_assoc] using all⟩

/-- A complete concrete offset-D growth transition and the next physical
iteration, with the clean-cut invariant at its end. -/
theorem growth_actual_to_next_entry (N i : ℕ) (rules : Rules) (a b : Bool)
    (hi : 1 ≤ i ∧ i ≤ N) (hn : i ≠ N)
    (ht : 1 ≤ (rules i false).target ∧ (rules i false).target ≤ N)
    (htn : (rules i false).target ≠ N) (hw : (rules i false).write = .two a b) :
    (∃ time, SafeRun (program N rules) (halt N rules) time
      (interConfig N i rules growthStart)
      (interConfig N (rules i false).target rules (growthNext a b))) ∧
    interValid (growthNext a b) ∧ InterCapacityInvariant (growthNext a b) ∧
    liveCount (growthNext a b).counters = 2 ^ 1 ∧ interTapeCount (growthNext a b) = 2 := by
  obtain ⟨t, first⟩ := growth_through_doubling N i rules a b hi hn ht hw
  obtain ⟨u, second⟩ := growth_boundary_to_next_cut N (rules i false).target rules a b ht htn
  exact ⟨⟨t + u, safe_append _ _ first second⟩, growth_next_clean_cut a b⟩

/-- Exact capacity premises imply the entry invariant at the physical
state-first cut; the symbol-order equations identify the clockwise tape. -/
theorem isolated_two_write_entry_closure (N i : ℕ) (rules : Rules) (e : InterData)
    (read a b : Bool) (rest : List ℕ)
    (hi : 1 ≤ i ∧ i ≤ N) (one : liveCount e.counters = 1) (lower : e.phase = false)
    (head : e.left = (if read then 2 else 1) :: rest)
    (hr : ∀ k ∈ rest, 3 ≤ k ∧ k ≤ 4) (hq : ∀ k ∈ e.right, 3 ≤ k ∧ k ≤ 4)
    (hw : (rules i read).write = .two a b) (flag : reentryFlag e.flag e.phase = false)
    (ht : 1 ≤ (rules i read).target ∧ (rules i read).target ≤ N)
    (even : e.counters.length % 2 = 0)
    (pos : 0 < 2 * e.counters.length)
    (lo : rest.length + (e.right.length + 2) ≤ 2 * e.counters.length)
    (slack : 2 * e.counters.length < 2 * (rest.length + (e.right.length + 2))) :
    let d := freshInter (rest.map keySymbol) (e.right.map keySymbol ++ [a,b]) (2 * e.counters.length)
    (∃ time, SafeRun (program N rules) (halt N rules) time
      ⟨Stage1.marker10 N true, state3 N i (reentryFlag e.flag e.phase) ++
        testObjects N (e.left ++ mixedKeys e.counters e.phase ++ e.right) true⟩
      (interConfig N (rules i read).target rules d)) ∧
    interValid d ∧ InterCapacityInvariant d ∧ liveCount d.counters = 2 * e.counters.length ∧
    d.left.map keySymbol = rest.map keySymbol ∧
    d.right.map keySymbol = e.right.map keySymbol ++ [a,b] := by
  dsimp only
  refine ⟨isolated_two_write_to_fresh N i rules e read a b rest hi one lower head hr hq hw flag ht even, ?_⟩
  apply freshInter_facts
  · exact pos
  · simpa using lo
  · simpa using slack

/-- The count invariant alone does not constrain the physical tape length:
marked objects contribute zero to its unmarked count. Thus the arithmetic
premises in the growth closure cannot be dropped on that basis. -/
theorem clean_cut_not_physical_capacity :
    let d : InterData := ⟨false, false, [1,3,3,3,3], [true], []⟩
    interValid d ∧ InterCapacityInvariant d ∧
      liveCount d.counters = 1 ∧ d.left.length + d.right.length = 5 := by
  simp [interValid, InterCapacityInvariant, interTapeCount, unmarkedCount, liveCount]

/-- A local clean cut whose unmarked count is small but whose physical
counter block cannot accommodate all restored tape objects. -/
def overgrownCut : InterData := ⟨false, false, [1,3,3,3,3,3], [true,false], []⟩

theorem overgrownCut_facts : interValid overgrownCut ∧ InterCapacityInvariant overgrownCut ∧
    liveCount overgrownCut.counters = 2 ^ 0 ∧
    reentryFlag overgrownCut.flag overgrownCut.phase = false := by
  simp [overgrownCut, interValid, InterCapacityInvariant, interTapeCount, unmarkedCount,
    liveCount, reentryFlag]

/-- This is an actual local execution from that clean cut, not a free
rotation. Doubling two physical counters produces four, but the seven-cell
restored tape fails the next clean-cut bound. This does not assert that the
starting cut is reachable from the prescribed initialization. -/
theorem overgrown_local_growth_fails (N i : ℕ) (rules : Rules) (a b : Bool)
    (hi : 1 ≤ i ∧ i ≤ N) (hn : i ≠ N)
    (ht : 1 ≤ (rules i false).target ∧ (rules i false).target ≤ N)
    (hw : (rules i false).write = .two a b) :
    let d := freshInter [false,false,false,false,false] [a,b] 4
    (∃ time, SafeRun (program N rules) (halt N rules) time
      (interConfig N i rules overgrownCut) (interConfig N (rules i false).target rules d)) ∧
    ¬ InterCapacityInvariant d := by
  dsimp only
  have pass := interleaved_table12 N i rules overgrownCut.flag overgrownCut.phase
    overgrownCut.left overgrownCut.right overgrownCut.counters hi hn (by
      simp [overgrownCut]) (by simp [overgrownCut])
  have w := isolated_two_write_to_fresh N i rules overgrownCut false a b [3,3,3,3,3]
    hi (by decide) (by decide) (by decide) (by
      intro k hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; omega)
    (by simp [overgrownCut]) hw (by decide) ht (by decide)
  obtain ⟨t, w⟩ := w
  have all := safe_append _ _ (by
    simpa [overgrownCut, interConfig, testPhase, mixedPhase, mixedKeys, reentryFlag] using pass) w
  refine ⟨⟨interPassTime N [1,3,3,3,3,3] [] [true,false] false + t, ?_⟩, ?_⟩
  · simpa [overgrownCut, interConfig, keySymbol, List.append_assoc] using all
  · cases a <;> cases b <;>
      simp [freshInter, InterCapacityInvariant, interTapeCount, initialKeys, unmarkedCount, liveCount]

/-- Exact arithmetic characterization of the fresh physical cut. -/
theorem freshInter_capacity_iff (left right : List Bool) (n : ℕ) :
    InterCapacityInvariant (freshInter left right n) ↔
      0 < n ∧ left.length + right.length ≤ n ∧ n < 2 * (left.length + right.length) := by
  have h : initialKeys left ++ initialKeys right = initialKeys (left ++ right) := by
    simp [initialKeys]
  simp [InterCapacityInvariant, interTapeCount, freshInter, h, initialKeys_count, liveCount]

/-- Targeted local repair: bound the restored physical tape, rather than only
its unmarked sublist. With four physical counters and four tape objects,
the same literal transition establishes the new entry invariant. -/
theorem physical_capacity_local_repair (N i : ℕ) (rules : Rules) (a b : Bool)
    (hi : 1 ≤ i ∧ i ≤ N) (hn : i ≠ N)
    (ht : 1 ≤ (rules i false).target ∧ (rules i false).target ≤ N)
    (hw : (rules i false).write = .two a b) :
    let old : InterData := ⟨false, false, [1,3,3,3], [true,false,false,false], []⟩
    let next := freshInter [false,false,false] [a,b] 8
    (∃ time, SafeRun (program N rules) (halt N rules) time
      (interConfig N i rules old) (interConfig N (rules i false).target rules next)) ∧
    interValid next ∧ InterCapacityInvariant next ∧ liveCount next.counters = 8 := by
  dsimp only
  let old : InterData := ⟨false, false, [1,3,3,3], [true,false,false,false], []⟩
  have pass := interleaved_table12 N i rules old.flag old.phase old.left old.right old.counters
    hi hn (by simp [old]) (by simp [old])
  obtain ⟨t, w⟩ := isolated_two_write_to_fresh N i rules old false a b [3,3,3]
    hi (by decide) (by decide) (by decide) (by
      intro k hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; omega)
    (by simp [old]) hw (by decide) ht (by decide)
  have all := safe_append _ _ (by
    simpa [old, interConfig, testPhase, mixedPhase, mixedKeys, reentryFlag] using pass) w
  refine ⟨⟨interPassTime N [1,3,3,3] [] [true,false,false,false] false + t, ?_⟩, ?_⟩
  · simpa [old, interConfig, keySymbol, List.append_assoc] using all
  · have h := freshInter_facts [false,false,false] [a,b] 8 (by decide) (by simp) (by simp)
    exact ⟨h.1, h.2.1, h.2.2.1⟩

end Pcp5Lean.Simulation.Stage32
