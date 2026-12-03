import Pcp5Lean.GrowthEntry
import Pcp5Lean.StructuralFifo

/-! Physical capacity at state-first interleaved cuts. Marked tape objects count. -/
namespace Pcp5Lean.Simulation.Stage32
open Pcp5Lean.Simulation Pcp5Lean.Simulation.Stage1 Pcp5Lean.Simulation.Stage2
set_option maxRecDepth 4096
open Pcp5Lean.Simulation.Stage3
open Section2StructuralNumbered Section2Halting

/-- The physical tape includes marked and unmarked cells on both sides of the
counter block. The old loop invariant is retained separately: it refers to
live counters and unmarked cells, not physical size. -/
def physicalTapeCount (d : InterData) : ℕ := d.left.length + d.right.length

def PhysicalCapacityInvariant (d : InterData) : Prop :=
  InterCapacityInvariant d ∧ physicalTapeCount d ≤ d.counters.length ∧
  d.counters.length < 2 * physicalTapeCount d ∧
  ∃ n, d.counters.length = 2 ^ n

theorem markedKeys_physical_length (xs : List ℕ) (phase : Bool) :
    (markedKeys xs phase).length = xs.length := by
  induction xs generalizing phase with
  | nil => rfl
  | cons x xs ih => simp [markedKeys, ih]

theorem interAdvance_physical (d : InterData) :
    physicalTapeCount (interAdvance d) = physicalTapeCount d ∧
      (interAdvance d).counters.length = d.counters.length := by
  simp [physicalTapeCount, interAdvance, markedKeys_physical_length, nextCounters_length]

theorem physicalCapacity_step (d : InterData) (inv : PhysicalCapacityInvariant d)
    (even : liveCount d.counters % 2 = 0) : PhysicalCapacityInvariant (interAdvance d) := by
  obtain ⟨h, lo, hi, power⟩ := inv
  obtain ⟨tape, cs⟩ := interAdvance_physical d
  refine ⟨interCapacity_step d h even, ?_, ?_, ?_⟩
  · simpa only [tape, cs] using lo
  · simpa only [tape, cs] using hi
  · simpa only [cs] using power

theorem physicalCapacity_reentries (N : ℕ) (d e : InterData) (t : ℕ)
    (inv : PhysicalCapacityInvariant d) (run : InterReentries N d t e) :
    PhysicalCapacityInvariant e ∧ physicalTapeCount e = physicalTapeCount d ∧
      e.counters.length = d.counters.length := by
  induction run with
  | refl => exact ⟨inv, rfl, rfl⟩
  | @step d e t even run ih =>
    obtain ⟨h, ht, hc⟩ := ih (physicalCapacity_step d inv even)
    obtain ⟨ht', hc'⟩ := interAdvance_physical d
    exact ⟨h, ht.trans ht', hc.trans hc'⟩

/-- Ordinary initial symbols with all physical counters live, at marker zero. -/
theorem physicalCapacity_fresh_initial (input : List Bool) (hne : input ≠ []) :
    interValid (freshInter input [] (initialCapacity input)) ∧
      PhysicalCapacityInvariant (freshInter input [] (initialCapacity input)) ∧
      liveCount (freshInter input [] (initialCapacity input)).counters = initialCapacity input := by
  have old := initial_capacity_loop_invariant input hne
  have strict : initialCapacity input < 2 * input.length := by
    simpa [CapacityLoopInvariant, initialData, initialKeys_count, liveCount] using old.2.2.1
  have f := freshInter_facts input [] (initialCapacity input)
    (initialCapacity_spec input).2.1 (by simpa using (initialCapacity_spec input).1)
    (by simpa using strict)
  refine ⟨f.1, ⟨f.2.1, ?_, ?_, ?_⟩, f.2.2.1⟩
  · simpa [physicalTapeCount, freshInter, initialKeys] using (initialCapacity_spec input).1
  · simpa [physicalTapeCount, freshInter, initialKeys] using strict
  · exact ⟨Nat.clog 2 input.length, by simp [freshInter, initialCapacity]⟩

/-- The actual structural compiler seed initiates the invariant at its literal
entry state, not at an arbitrary assumed reachable cut. -/
theorem structural_seed_physical_capacity {m k : ℕ} (H : HaltingMachine m k)
    (input : List (Fin (k + 1))) :
    let seed := (compile H input).seed
    let d := freshInter seed [] (initialCapacity seed)
    seed ≠ [] ∧ interValid d ∧ PhysicalCapacityInvariant d ∧
      liveCount d.counters = initialCapacity seed ∧
      (∃ n, liveCount d.counters = 2 ^ n) := by
  dsimp only
  have hne : (compile H input).seed ≠ [] := Section2Initialization.seed_nonempty H.machine input
  have h := physicalCapacity_fresh_initial (compile H input).seed hne
  exact ⟨hne, h.1, h.2.1, h.2.2, ⟨_, by simpa [initialCapacity] using h.2.2⟩⟩

/-- Every finite even re-entry is an actual safe compiled five-table run. The
statement retains the exact state-first placement and does not rotate the cut. -/
theorem structural_seed_physical_loop {m k : ℕ} (H : HaltingMachine m k)
    (input : List (Fin (k + 1))) (t : ℕ) (e : InterData)
    (run : InterReentries (StructuralFifo.N m k)
      (freshInter (compile H input).seed [] (initialCapacity (compile H input).seed)) t e) :
    let d := freshInter (compile H input).seed [] (initialCapacity (compile H input).seed)
    SafeRun (program (StructuralFifo.N m k) (StructuralFifo.rulesOf H))
      (halt (StructuralFifo.N m k) (StructuralFifo.rulesOf H)) t
      (interConfig (StructuralFifo.N m k) (number (entry : Number m k)) (StructuralFifo.rulesOf H) d)
      (interConfig (StructuralFifo.N m k) (number (entry : Number m k)) (StructuralFifo.rulesOf H) e) ∧
    interValid e ∧ PhysicalCapacityInvariant e ∧
    physicalTapeCount e = (compile H input).seed.length ∧
    e.counters.length = initialCapacity (compile H input).seed := by
  dsimp only
  let d := freshInter (compile H input).seed [] (initialCapacity (compile H input).seed)
  have init := structural_seed_physical_capacity H input
  have hi : 1 ≤ number (entry : Number m k) ∧ number (entry : Number m k) ≤ StructuralFifo.N m k :=
    numbering entry
  have hn : number (entry : Number m k) ≠ StructuralFifo.N m k := by
    have h := numbering (final : Number m k)
    simp [number, entry, StructuralFifo.N, count] at *
  have facts := physicalCapacity_reentries _ d e t init.2.2.1 run
  refine ⟨interReentries_run _ _ _ d e t hi hn init.2.1 run,
    interReentries_valid _ d e t init.2.1 run, facts.1, ?_, ?_⟩
  · simpa [d, physicalTapeCount, freshInter, initialKeys] using facts.2.1
  · simpa [d, freshInter] using facts.2.2

/-- Physical capacity is the least power of two covering the physical tape,
including cells that the current marking pass has already marked. -/
theorem physicalCapacity_least (d : InterData) (inv : PhysicalCapacityInvariant d) :
    ∀ n, physicalTapeCount d ≤ 2 ^ n → d.counters.length ≤ 2 ^ n := by
  obtain ⟨_, lo, hi, ⟨k, hk⟩⟩ := inv
  intro n hn
  by_contra h
  have hnk : n < k := by
    have hpow : 2 ^ n < 2 ^ k := by omega
    exact (Nat.pow_lt_pow_iff_right (by omega)).mp hpow
  have hp : 2 ^ k ≥ 2 * 2 ^ n := by
    have hpow := Nat.pow_le_pow_right (n := 2) (by omega) (show n + 1 ≤ k by omega)
    rw [pow_succ] at hpow
    omega
  omega

/-- A fresh cut with a physical least-capacity interval carries both the
unmarked/live invariant and the physical invariant. -/
theorem fresh_physical_capacity (left right : List Bool) (n : ℕ)
    (pos : 0 < n) (lo : left.length + right.length ≤ n)
    (hi : n < 2 * (left.length + right.length)) (power : ∃ k, n = 2 ^ k) :
    interValid (freshInter left right n) ∧ PhysicalCapacityInvariant (freshInter left right n) ∧
      liveCount (freshInter left right n).counters = n := by
  have h := freshInter_facts left right n pos lo hi
  refine ⟨h.1, ⟨h.2.1, ?_, ?_, ?_⟩, h.2.2.1⟩
  · simpa [physicalTapeCount, freshInter, initialKeys] using lo
  · simpa [physicalTapeCount, freshInter, initialKeys] using hi
  · simpa [freshInter] using power

/-- A one-write successor from an interleaved state-first cut. The written
symbol is really traversed before the target state; counters stay between the
same two tape segments. All physical cells, not just unmarked ones, determine
capacity. -/
theorem physical_one_write_successor (N i : ℕ) (rules : Rules) (d : InterData)
    (exponent : ℕ) (read written : Bool) (tail : List ℕ)
    (hi : 1 ≤ i ∧ i ≤ N) (hn : i ≠ N) (valid : interValid d)
    (inv : PhysicalCapacityInvariant d) (power : liveCount d.counters = 2 ^ exponent)
    (head : d.left = (if read then 2 else 1) :: tail)
    (hw : (rules i read).write = .one written) :
    let next := freshInter (tail.map keySymbol) (d.right.map keySymbol ++ [written]) d.counters.length
    (∃ time, SafeRun (program N rules) (halt N rules) time
      (interConfig N i rules d) (interConfig N (rules i read).target rules next)) ∧
    interValid next ∧ PhysicalCapacityInvariant next ∧
      liveCount next.counters = d.counters.length ∧
      physicalTapeCount next = physicalTapeCount d := by
  dsimp only
  obtain ⟨t, e, rest, run, one, lower, he, hr, hq, write⟩ :=
    interCapacity_through_one_write N i rules d exponent read written tail hi hn valid inv.1 power head hw
  have transit := transport_symbols_zero N rules [written]
    (state1 N (rules i read).target false ++ symbols N (tail.map keySymbol) ++
      counters N d.counters.length ++ symbols N (d.right.map keySymbol))
  have joined := safe_append _ _ write (by simpa [symbols] using transit)
  have lo : (tail.map keySymbol).length + (d.right.map keySymbol ++ [written]).length ≤
      d.counters.length := by
    have h := inv.2.1
    simp only [physicalTapeCount, head, List.length_cons] at h
    simp only [List.length_append, List.length_map, List.length_cons, List.length_nil] ; omega
  have upper : d.counters.length <
      2 * ((tail.map keySymbol).length + (d.right.map keySymbol ++ [written]).length) := by
    have h := inv.2.2.1
    simp only [physicalTapeCount, head, List.length_cons] at h
    simp only [List.length_append, List.length_map, List.length_cons, List.length_nil] ; omega
  have pos : 0 < d.counters.length := by
    have h := inv.1.1
    have hc : liveCount d.counters ≤ d.counters.length := List.length_filter_le _ _
    omega
  have fresh := fresh_physical_capacity (tail.map keySymbol) (d.right.map keySymbol ++ [written])
    d.counters.length pos lo upper inv.2.2.2
  have keys (xs : List Bool) : tapes N (initialKeys xs) = symbols N xs := by
    simp only [tapes, initialKeys, symbols, List.flatMap_map]
    rfl
  refine ⟨⟨t + interPassTime N e.left e.right e.counters e.phase +
    (stateLen N i (reentryFlag e.flag e.phase) +
      (e.left ++ mixedKeys e.counters e.phase ++ e.right).length * p N +
      padding N i (reentryFlag e.flag e.phase)) + p N, ?_⟩, fresh.1, fresh.2.1, fresh.2.2, ?_⟩
  · simpa [interConfig, freshInter, keys, mixedWords, counters, List.flatMap_replicate,
      symbols, List.flatMap_append, List.append_assoc] using joined
  · simp [physicalTapeCount, freshInter, initialKeys, head]
    omega

/-- Marker and accumulated flag remember whether the original physical tape
was strictly smaller than the physical counter block. -/
def PhysicalFlagMemory (d : InterData) : Prop :=
  (d.flag = true ∨ d.phase = true ∨ interTapeCount d < liveCount d.counters) ↔
    physicalTapeCount d < d.counters.length

theorem physicalFlagMemory_step (d : InterData) (inv : PhysicalCapacityInvariant d)
    (mem : PhysicalFlagMemory d) (even : liveCount d.counters % 2 = 0) :
    PhysicalFlagMemory (interAdvance d) := by
  have h : (interAdvance d).flag = true ∨ (interAdvance d).phase = true ∨
      interTapeCount (interAdvance d) < liveCount (interAdvance d).counters ↔
      d.flag = true ∨ d.phase = true ∨ interTapeCount d < liveCount d.counters := by
    rw [interAdvance_count, interAdvance_marker]
    simp only [reentryFlag, interAdvance, nextCounters_even_count d.counters d.phase even]
    cases d.flag <;> cases d.phase <;> simp
    have bound := inv.1.2.1
    omega
  unfold PhysicalFlagMemory at *
  rw [(interAdvance_physical d).1, (interAdvance_physical d).2]
  exact h.trans mem

theorem physicalFlagMemory_reentries (N : ℕ) (d e : InterData) (t : ℕ)
    (inv : PhysicalCapacityInvariant d) (mem : PhysicalFlagMemory d)
    (run : InterReentries N d t e) : PhysicalFlagMemory e := by
  induction run with
  | refl => exact mem
  | step even run ih =>
    exact ih (physicalCapacity_step _ inv even) (physicalFlagMemory_step _ inv mem even)

theorem fresh_physical_flag (left right : List Bool) (n : ℕ) :
    PhysicalFlagMemory (freshInter left right n) := by
  have h : initialKeys left ++ initialKeys right = initialKeys (left ++ right) := by
    simp [initialKeys]
  have cnt : unmarkedCount (initialKeys left ++ initialKeys right) = left.length + right.length := by
    rw [h, initialKeys_count, List.length_append]
  have len (xs : List Bool) : (initialKeys xs).length = xs.length := by simp [initialKeys]
  simp [PhysicalFlagMemory, physicalTapeCount, interTapeCount, freshInter, cnt,
    len, liveCount]


/-- At a lower singleton, the actual Stage 3 flag is precisely the strict
physical capacity comparison. -/
theorem physical_exit_flag (N : ℕ) (d e : InterData) (t : ℕ)
    (inv : PhysicalCapacityInvariant d) (mem : PhysicalFlagMemory d)
    (run : InterReentries N d t e) (one : liveCount e.counters = 1) :
    (reentryFlag e.flag e.phase = true ↔ physicalTapeCount d < d.counters.length) := by
  have he := physicalCapacity_reentries N d e t inv run
  have em := physicalFlagMemory_reentries N d e t inv mem run
  have lower := (interCapacity_singleton_restores N d e t inv.1 run one).1
  have count : interTapeCount e = 1 := by
    have h := he.1.1
    unfold InterCapacityInvariant at h
    rw [one] at h
    omega
  simp [PhysicalFlagMemory, lower, one, count] at em
  simpa [reentryFlag, lower, he.2.1, he.2.2] using em

/-- A flagged two-write uses no D. The exit flag is derived from the physical
slack memory, and the two written cells are actually traversed to reach the
next state-first cut. -/
theorem physical_two_write_slack (N i : ℕ) (rules : Rules) (d : InterData)
    (exponent : ℕ) (read a b : Bool) (tail : List ℕ)
    (hi : 1 ≤ i ∧ i ≤ N) (hn : i ≠ N) (valid : interValid d)
    (inv : PhysicalCapacityInvariant d) (mem : PhysicalFlagMemory d)
    (power : liveCount d.counters = 2 ^ exponent)
    (head : d.left = (if read then 2 else 1) :: tail)
    (slack : physicalTapeCount d < d.counters.length)
    (hw : (rules i read).write = .two a b) :
    let next := freshInter (tail.map keySymbol) (d.right.map keySymbol ++ [a,b]) d.counters.length
    (∃ time, SafeRun (program N rules) (halt N rules) time
      (interConfig N i rules d) (interConfig N (rules i read).target rules next)) ∧
    interValid next ∧ PhysicalCapacityInvariant next ∧ PhysicalFlagMemory next ∧
      liveCount next.counters = d.counters.length ∧
      physicalTapeCount next = physicalTapeCount d + 1 := by
  dsimp only
  obtain ⟨t, e, run, one, lower, keys, restored, safe⟩ :=
    interCapacity_to_stage3 N i rules d exponent hi hn valid inv.1 power
  obtain ⟨rest, he, hr, hq, hs, hqorder⟩ :=
    interCapacity_isolated N d e t read tail valid inv.1 head run one
  have flag := (physical_exit_flag N d e t inv mem run one).2 slack
  have write := interleaved_isolated_two_write N i rules e read a b rest hi one lower he hr hq hw
  rw [flag, hs, hqorder, interReentries_length N d e t run] at write
  have first := safe_append _ _ safe (by simpa [flag] using write)
  have transit := transport_symbols_zero N rules [a,b]
    (state1 N (rules i read).target false ++ symbols N (tail.map keySymbol) ++
      counters N d.counters.length ++ symbols N (d.right.map keySymbol))
  have joined := safe_append _ _ (by simpa using first) (by simpa [symbols] using transit)
  have lo : (tail.map keySymbol).length + (d.right.map keySymbol ++ [a,b]).length ≤
      d.counters.length := by
    simp only [physicalTapeCount, head, List.length_cons] at slack
    simp only [List.length_append, List.length_map, List.length_cons, List.length_nil]
    omega
  have upper : d.counters.length <
      2 * ((tail.map keySymbol).length + (d.right.map keySymbol ++ [a,b]).length) := by
    have h := inv.2.2.1
    simp only [physicalTapeCount, head, List.length_cons] at h
    simp only [List.length_append, List.length_map, List.length_cons, List.length_nil]
    omega
  have pos : 0 < d.counters.length := by
    have h := inv.1.1
    have hc : liveCount d.counters ≤ d.counters.length := List.length_filter_le _ _
    omega
  have fresh := fresh_physical_capacity (tail.map keySymbol) (d.right.map keySymbol ++ [a,b])
    d.counters.length pos lo upper inv.2.2.2
  have keyeq (xs : List Bool) : tapes N (initialKeys xs) = symbols N xs := by
    simp only [tapes, initialKeys, symbols, List.flatMap_map]
    rfl
  refine ⟨⟨t + interPassTime N e.left e.right e.counters e.phase +
    (stateLen N i (reentryFlag e.flag e.phase) +
      (e.left ++ mixedKeys e.counters e.phase ++ e.right).length * p N +
      padding N i (reentryFlag e.flag e.phase)) + 2 * p N, ?_⟩,
    fresh.1, fresh.2.1, fresh_physical_flag _ _ _, fresh.2.2, ?_⟩
  · simpa [flag, interConfig, freshInter, keyeq, mixedWords, counters, List.flatMap_replicate,
      symbols, List.flatMap_append, List.append_assoc] using joined
  · simp [physicalTapeCount, freshInter, initialKeys, head]
    omega

/-- Full physical capacity selects D. The checked doubling traversal requires
an even physical counter block; in particular a one-counter full cut is not
covered by this theorem. -/
theorem physical_two_write_full (N i : ℕ) (rules : Rules) (d : InterData)
    (exponent : ℕ) (read a b : Bool) (tail : List ℕ)
    (hi : 1 ≤ i ∧ i ≤ N) (hn : i ≠ N) (valid : interValid d)
    (inv : PhysicalCapacityInvariant d) (mem : PhysicalFlagMemory d)
    (power : liveCount d.counters = 2 ^ exponent)
    (head : d.left = (if read then 2 else 1) :: tail)
    (full : physicalTapeCount d = d.counters.length)
    (even : d.counters.length % 2 = 0)
    (ht : 1 ≤ (rules i read).target ∧ (rules i read).target ≤ N)
    (hw : (rules i read).write = .two a b) :
    let next := freshInter (tail.map keySymbol) (d.right.map keySymbol ++ [a,b]) (2 * d.counters.length)
    (∃ time, SafeRun (program N rules) (halt N rules) time
      (interConfig N i rules d) (interConfig N (rules i read).target rules next)) ∧
    interValid next ∧ PhysicalCapacityInvariant next ∧ PhysicalFlagMemory next ∧
      liveCount next.counters = 2 * d.counters.length ∧
      physicalTapeCount next = physicalTapeCount d + 1 := by
  dsimp only
  obtain ⟨t, e, run, one, lower, keys, restored, safe⟩ :=
    interCapacity_to_stage3 N i rules d exponent hi hn valid inv.1 power
  obtain ⟨rest, he, hr, hq, hs, hqorder⟩ :=
    interCapacity_isolated N d e t read tail valid inv.1 head run one
  have flag : reentryFlag e.flag e.phase = false := by
    cases h : reentryFlag e.flag e.phase with
    | false => rfl
    | true =>
      have hlt := (physical_exit_flag N d e t inv mem run one).1 h
      omega
  have evenE : e.counters.length % 2 = 0 := by
    rw [interReentries_length N d e t run]; exact even
  obtain ⟨u, write⟩ := isolated_two_write_to_fresh N i rules e read a b rest hi one lower he hr hq hw flag ht evenE
  rw [hs, hqorder, interReentries_length N d e t run] at write
  have joined := safe_append _ _ safe write
  have lo : (tail.map keySymbol).length + (d.right.map keySymbol ++ [a,b]).length ≤
      2 * d.counters.length := by
    simp only [physicalTapeCount, head, List.length_cons] at full
    simp only [List.length_append, List.length_map, List.length_cons, List.length_nil]
    omega
  have upper : 2 * d.counters.length <
      2 * ((tail.map keySymbol).length + (d.right.map keySymbol ++ [a,b]).length) := by
    simp only [physicalTapeCount, head, List.length_cons] at full
    simp only [List.length_append, List.length_map, List.length_cons, List.length_nil]
    omega
  have pos : 0 < 2 * d.counters.length := by
    have h := inv.1.1
    have hc : liveCount d.counters ≤ d.counters.length := List.length_filter_le _ _
    omega
  obtain ⟨n, hp⟩ := inv.2.2.2
  have power2 : ∃ n, 2 * d.counters.length = 2 ^ n := by
    refine ⟨n + 1, ?_⟩
    rw [hp, pow_succ]; omega
  have fresh := fresh_physical_capacity (tail.map keySymbol) (d.right.map keySymbol ++ [a,b])
    (2 * d.counters.length) pos lo upper power2
  refine ⟨⟨t + interPassTime N e.left e.right e.counters e.phase + u, joined⟩,
    fresh.1, fresh.2.1, fresh_physical_flag _ _ _, fresh.2.2, ?_⟩
  simp [physicalTapeCount, freshInter, initialKeys, head]
  omega

/-- The maintained physical counter length is exactly the least power of two
of the physical tape length, independently of how many cells are marked. -/
theorem physicalCapacity_exact_least (d : InterData) (inv : PhysicalCapacityInvariant d) :
    d.counters.length = initialCapacity (List.replicate (physicalTapeCount d) false) := by
  obtain ⟨k, hk⟩ := inv.2.2.2
  apply Nat.le_antisymm
  · simp only [initialCapacity, List.length_replicate]
    apply physicalCapacity_least d inv (Nat.clog 2 (physicalTapeCount d))
    exact Nat.le_pow_clog (by omega) _
  · rw [hk]
    apply (initialCapacity_spec (List.replicate (physicalTapeCount d) false)).2.2 k
    simpa [hk] using inv.2.1

/-- After one-write closure the physical flag memory is re-established, since
the real target cut contains only ordinary tape and live counters. -/
theorem physical_one_write_successor_with_memory (N i : ℕ) (rules : Rules) (d : InterData)
    (exponent : ℕ) (read written : Bool) (tail : List ℕ)
    (hi : 1 ≤ i ∧ i ≤ N) (hn : i ≠ N) (valid : interValid d)
    (inv : PhysicalCapacityInvariant d) (power : liveCount d.counters = 2 ^ exponent)
    (head : d.left = (if read then 2 else 1) :: tail)
    (hw : (rules i read).write = .one written) :
    let next := freshInter (tail.map keySymbol) (d.right.map keySymbol ++ [written]) d.counters.length
    (∃ time, SafeRun (program N rules) (halt N rules) time
      (interConfig N i rules d) (interConfig N (rules i read).target rules next)) ∧
    interValid next ∧ PhysicalCapacityInvariant next ∧ PhysicalFlagMemory next ∧
      liveCount next.counters = d.counters.length ∧
      physicalTapeCount next = physicalTapeCount d := by
  have h := physical_one_write_successor N i rules d exponent read written tail hi hn valid inv power head hw
  exact ⟨h.1, h.2.1, h.2.2.1, fresh_physical_flag _ _ _, h.2.2.2⟩

/-- The structural seed's actual even loop carries the physical flag memory as
well as both capacity invariants; the flag therefore remains usable at exit. -/
theorem structural_seed_loop_with_memory {m k : ℕ} (H : HaltingMachine m k)
    (input : List (Fin (k + 1))) (t : ℕ) (e : InterData)
    (run : InterReentries (StructuralFifo.N m k)
      (freshInter (compile H input).seed [] (initialCapacity (compile H input).seed)) t e) :
    let d := freshInter (compile H input).seed [] (initialCapacity (compile H input).seed)
    SafeRun (program (StructuralFifo.N m k) (StructuralFifo.rulesOf H))
      (halt (StructuralFifo.N m k) (StructuralFifo.rulesOf H)) t
      (interConfig (StructuralFifo.N m k) (number (entry : Number m k)) (StructuralFifo.rulesOf H) d)
      (interConfig (StructuralFifo.N m k) (number (entry : Number m k)) (StructuralFifo.rulesOf H) e) ∧
    interValid e ∧ PhysicalCapacityInvariant e ∧ PhysicalFlagMemory e ∧
    physicalTapeCount e = (compile H input).seed.length ∧
    e.counters.length = initialCapacity (compile H input).seed := by
  have h := structural_seed_physical_loop H input t e run
  have init := structural_seed_physical_capacity H input
  have memory := physicalFlagMemory_reentries _ _ e t init.2.2.1 (fresh_physical_flag _ _ _) run
  exact ⟨h.1, h.2.1, h.2.2.1, memory, h.2.2.2⟩

end Pcp5Lean.Simulation.Stage32
