import Pcp5Lean.RotatedPhysical
import Pcp5Lean.EvenCapacity

/-! Actual split-counter FIFO handoff. No rotation of a configuration is used. -/
namespace Pcp5Lean.Simulation.Stage32
open Pcp5Lean.Simulation Pcp5Lean.Simulation.Stage1 Pcp5Lean.Simulation.Stage2
open Pcp5Lean.Simulation.Stage3

theorem nextCounters_append_split (xs ys : List Bool) (phase : Bool) :
    nextCounters (xs ++ ys) phase =
      nextCounters xs phase ++ nextCounters ys (mixedPhase xs phase) := by
  induction xs generalizing phase with
  | nil => rfl
  | cons b xs ih => simp [nextCounters, mixedPhase, ih]

/-- The even split is traversed physically. After that first pass the exact
queue, marker, state flag, and cyclic order equal a state-first interAdvance. -/
theorem split_fresh_first_pass (N i front back : ℕ) (rules : Rules)
    (pre post : List Bool) (hi : 1 ≤ i ∧ i ≤ N) (hn : i ≠ N)
    (hf : front % 2 = 0) (hb : back % 2 = 0) :
    ∃ t, SafeRun (program N rules) (halt N rules) t
      ⟨Stage1.marker N false, counters N front ++ symbols N pre ++ state1 N i false ++
        symbols N post ++ counters N back⟩
      (interConfig N i rules (interAdvance (freshInter post pre (back + front)))) := by
  have valid (xs : List Bool) : ∀ k ∈ initialKeys xs, 1 ≤ k ∧ k ≤ 4 := by
    intro k hk
    simp only [initialKeys, List.mem_map] at hk
    obtain ⟨b, _, rfl⟩ := hk
    cases b <;> simp
  have hp := valid pre
  have hq := valid post
  have f := even_counter_prefix_iteration N i rules false (initialKeys pre) (initialKeys post)
    (List.replicate front true) (List.replicate back true) hi hn
    (by intro k hk; have := hp k hk; omega)
    (by intro k hk; have := hq k hk; omega)
    (by simpa [liveCount] using hf) (by simpa [liveCount] using hb)
  simp only [outputs_markedKeys N _ false hq,
    outputs_markedKeys N _ (endPhase (initialKeys post) false) hp] at f
  have ph : mixedPhase (List.replicate back true) false = false := by
    simp [mixedPhase_parity, liveCount, hb]
  have split : nextCounters (List.replicate (back + front) true) false =
      nextCounters (List.replicate back true) false ++
      nextCounters (List.replicate front true) false := by
    rw [List.replicate_add, nextCounters_append_split, ph]
  have keys (xs : List Bool) : tapes N (initialKeys xs) = symbols N xs := by
    simp only [tapes, initialKeys, symbols, List.flatMap_map]
    rfl
  refine ⟨mixedTime N (List.replicate front true) + (initialKeys pre).length * p N + p N +
    (initialKeys post).length * p N + mixedTime N (List.replicate back true) +
    (mixedKeys (List.replicate front true) false).length * p N + (initialKeys pre).length * p N +
    (p N + 10 + (initialKeys post ++ mixedKeys (List.replicate back true) false ++
      mixedKeys (List.replicate front true) false ++ initialKeys pre).length * p N) +
    (p N + 10 + totalSize N (initialKeys post ++ mixedKeys (List.replicate back true) false ++
      mixedKeys (List.replicate front true) false ++ initialKeys pre) + (p N - 20)), ?_⟩
  simpa [interConfig, interAdvance, freshInter, reentryFlag, split, keys, mixedWords,
    counters, List.flatMap_replicate, List.flatMap_append, List.append_assoc] using f

/-- All hypotheses for the later loop are inherited from the real split pass,
including flag memory and the head at the beginning of the post-state tape. -/
theorem split_fresh_handoff (N i front back exponent : ℕ) (rules : Rules)
    (pre : List Bool) (read : Bool) (tail : List Bool)
    (hi : 1 ≤ i ∧ i ≤ N) (hn : i ≠ N)
    (hf : front % 2 = 0) (hb : back % 2 = 0)
    (lo : (read :: tail).length + pre.length ≤ back + front)
    (upper : back + front < 2 * ((read :: tail).length + pre.length))
    (power : back + front = 2 ^ exponent) :
    let d := interAdvance (freshInter (read :: tail) pre (back + front))
    (∃ t, SafeRun (program N rules) (halt N rules) t
      ⟨Stage1.marker N false, counters N front ++ symbols N pre ++ state1 N i false ++
        symbols N (read :: tail) ++ counters N back⟩ (interConfig N i rules d)) ∧
    interValid d ∧ PhysicalCapacityInvariant d ∧ PhysicalFlagMemory d ∧
    (∃ k, liveCount d.counters = 2 ^ k) ∧
    d.left = (if read then 2 else 1) :: markedKeys (initialKeys tail) true ∧
    (markedKeys (initialKeys tail) true).map keySymbol = tail ∧
    d.right.map keySymbol = pre ∧ d.counters.length = back + front ∧
    physicalTapeCount d = (read :: tail).length + pre.length := by
  dsimp only
  let base := freshInter (read :: tail) pre (back + front)
  have pos : 0 < back + front := by rw [power]; positivity
  have fresh := fresh_physical_capacity (read :: tail) pre (back + front) pos lo upper ⟨exponent, power⟩
  have ev : liveCount base.counters % 2 = 0 := by
    simp [base, freshInter, liveCount]
    omega
  have adv := physicalCapacity_step base fresh.2.1 ev
  have mem := physicalFlagMemory_step base fresh.2.1 (fresh_physical_flag _ _ _) ev
  have padv : ∃ k, liveCount (interAdvance base).counters = 2 ^ k := by
    cases exponent with
    | zero => simp at power; omega
    | succ k =>
      refine ⟨k, ?_⟩
      change liveCount (nextCounters base.counters base.phase) = 2 ^ k
      rw [nextCounters_even_count _ _ ev]
      have hc : liveCount base.counters = back + front := fresh.2.2
      rw [hc, power, pow_succ]
      omega
  have hk : (if read then 2 else 1) = 1 ∨ (if read then 2 else 1) = 2 := by
    cases read <;> simp
  have head : (interAdvance base).left = (if read then 2 else 1) ::
      markedKeys (initialKeys tail) true := by
    change markedKeys ((if read then 2 else 1) :: initialKeys tail) false = _
    exact markedKeys_head _ _ hk
  have syms (xs : List Bool) : (initialKeys xs).map keySymbol = xs := by
    induction xs with
    | nil => rfl
    | cons b xs ih =>
      change keySymbol (if b then 2 else 1) :: (initialKeys xs).map keySymbol = b :: xs
      rw [ih]
      cases b <;> rfl
  have ht : ∀ k ∈ initialKeys tail, 1 ≤ k ∧ k ≤ 4 := by
    intro k hk
    apply fresh.1.1 k
    change k ∈ (if read then 2 else 1) :: initialKeys tail
    exact List.mem_cons_of_mem _ hk
  have htail : (markedKeys (initialKeys tail) true).map keySymbol = tail := by
    rw [markedKeys_symbols _ _ ht, syms]
  have hpre : (interAdvance base).right.map keySymbol = pre := by
    change (markedKeys (initialKeys pre) (endPhase (initialKeys (read :: tail)) false)).map keySymbol = pre
    have hp : ∀ k ∈ initialKeys pre, 1 ≤ k ∧ k ≤ 4 := fresh.1.2
    rw [markedKeys_symbols _ _ hp, syms]
  have len : (interAdvance base).counters.length = back + front := by
    simp [base, interAdvance, freshInter, nextCounters_length]
  have tape : physicalTapeCount (interAdvance base) = (read :: tail).length + pre.length := by
    rw [(interAdvance_physical base).1]
    simp [base, physicalTapeCount, freshInter, initialKeys]
  exact ⟨split_fresh_first_pass N i front back rules pre (read :: tail) hi hn hf hb,
    interAdvance_valid base fresh.1, adv, mem, padv, head, htail, hpre, len, tape⟩

/-- One simulated write, starting from an actual split-counter physical cut. -/
theorem split_fresh_one_write (N i front back exponent : ℕ) (rules : Rules)
    (pre : List Bool) (read written : Bool) (tail : List Bool)
    (hi : 1 ≤ i ∧ i ≤ N) (hn : i ≠ N)
    (hf : front % 2 = 0) (hb : back % 2 = 0)
    (lo : (read :: tail).length + pre.length ≤ back + front)
    (upper : back + front < 2 * ((read :: tail).length + pre.length))
    (power : back + front = 2 ^ exponent)
    (hw : (rules i read).write = .one written) :
    let next := freshInter tail (pre ++ [written]) (back + front)
    (∃ time, SafeRun (program N rules) (halt N rules) time
      ⟨Stage1.marker N false, counters N front ++ symbols N pre ++ state1 N i false ++
        symbols N (read :: tail) ++ counters N back⟩
      (interConfig N (rules i read).target rules next)) ∧
    interValid next ∧ PhysicalCapacityInvariant next ∧ PhysicalFlagMemory next ∧
    liveCount next.counters = back + front ∧
    physicalTapeCount next = (read :: tail).length + pre.length := by
  dsimp only
  have h := split_fresh_handoff N i front back exponent rules pre read tail hi hn hf hb lo upper power
  obtain ⟨first, valid, inv, mem, ⟨k, pow⟩, head, htail, hpre, len, tape⟩ := h
  have succ := physical_one_write_successor_with_memory N i rules
    (interAdvance (freshInter (read :: tail) pre (back + front))) k read written
    (markedKeys (initialKeys tail) true) hi hn valid inv pow head hw
  rw [htail, hpre, len, tape] at succ
  obtain ⟨t, first⟩ := first
  obtain ⟨u, second⟩ := succ.1
  exact ⟨⟨t + u, safe_append _ _ first second⟩, succ.2⟩

/-- Two-symbol write with spare physical capacity: no doubling is emitted. -/
theorem split_fresh_two_slack (N i front back exponent : ℕ) (rules : Rules)
    (pre : List Bool) (read a b : Bool) (tail : List Bool)
    (hi : 1 ≤ i ∧ i ≤ N) (hn : i ≠ N)
    (hf : front % 2 = 0) (hb : back % 2 = 0)
    (slack : (read :: tail).length + pre.length < back + front)
    (upper : back + front < 2 * ((read :: tail).length + pre.length))
    (power : back + front = 2 ^ exponent)
    (hw : (rules i read).write = .two a b) :
    let next := freshInter tail (pre ++ [a,b]) (back + front)
    (∃ time, SafeRun (program N rules) (halt N rules) time
      ⟨Stage1.marker N false, counters N front ++ symbols N pre ++ state1 N i false ++
        symbols N (read :: tail) ++ counters N back⟩
      (interConfig N (rules i read).target rules next)) ∧
    interValid next ∧ PhysicalCapacityInvariant next ∧ PhysicalFlagMemory next ∧
    liveCount next.counters = back + front ∧
    physicalTapeCount next = (read :: tail).length + pre.length + 1 := by
  dsimp only
  have h := split_fresh_handoff N i front back exponent rules pre read tail hi hn hf hb
    (by omega) upper power
  obtain ⟨first, valid, inv, mem, ⟨k, pow⟩, head, htail, hpre, len, tape⟩ := h
  have sl : physicalTapeCount (interAdvance (freshInter (read :: tail) pre (back + front))) <
      (interAdvance (freshInter (read :: tail) pre (back + front))).counters.length := by
    rw [tape, len]; exact slack
  have succ := physical_two_write_slack N i rules
    (interAdvance (freshInter (read :: tail) pre (back + front))) k read a b
    (markedKeys (initialKeys tail) true) hi hn valid inv mem pow head sl hw
  rw [htail, hpre, len, tape] at succ
  obtain ⟨t, first⟩ := first
  obtain ⟨u, second⟩ := succ.1
  exact ⟨⟨t + u, safe_append _ _ first second⟩, succ.2⟩

/-- Full capacity selects the actual doubling pass. The split parity makes the
physical counter count even, independently of the live-loop marker. -/
theorem split_fresh_two_full (N i front back exponent : ℕ) (rules : Rules)
    (pre : List Bool) (read a b : Bool) (tail : List Bool)
    (hi : 1 ≤ i ∧ i ≤ N) (hn : i ≠ N)
    (hf : front % 2 = 0) (hb : back % 2 = 0)
    (full : (read :: tail).length + pre.length = back + front)
    (power : back + front = 2 ^ exponent)
    (ht : 1 ≤ (rules i read).target ∧ (rules i read).target ≤ N)
    (hw : (rules i read).write = .two a b) :
    let next := freshInter tail (pre ++ [a,b]) (2 * (back + front))
    (∃ time, SafeRun (program N rules) (halt N rules) time
      ⟨Stage1.marker N false, counters N front ++ symbols N pre ++ state1 N i false ++
        symbols N (read :: tail) ++ counters N back⟩
      (interConfig N (rules i read).target rules next)) ∧
    interValid next ∧ PhysicalCapacityInvariant next ∧ PhysicalFlagMemory next ∧
    liveCount next.counters = 2 * (back + front) ∧
    physicalTapeCount next = (read :: tail).length + pre.length + 1 := by
  dsimp only
  have upper : back + front < 2 * ((read :: tail).length + pre.length) := by
    simp only [List.length_cons] at full ⊢
    omega
  have h := split_fresh_handoff N i front back exponent rules pre read tail hi hn hf hb
    (by omega) upper power
  obtain ⟨first, valid, inv, mem, ⟨k, pow⟩, head, htail, hpre, len, tape⟩ := h
  have eq : physicalTapeCount (interAdvance (freshInter (read :: tail) pre (back + front))) =
      (interAdvance (freshInter (read :: tail) pre (back + front))).counters.length := by
    rw [tape, len]; exact full
  have ev : (interAdvance (freshInter (read :: tail) pre (back + front))).counters.length % 2 = 0 := by
    rw [len]; omega
  have succ := physical_two_write_full N i rules
    (interAdvance (freshInter (read :: tail) pre (back + front))) k read a b
    (markedKeys (initialKeys tail) true) hi hn valid inv mem pow head eq ev ht hw
  rw [htail, hpre, len, tape] at succ
  obtain ⟨t, first⟩ := first
  obtain ⟨u, second⟩ := succ.1
  exact ⟨⟨t + u, safe_append _ _ first second⟩, succ.2⟩

/-- If the counter block precedes the read, the empty left segment stays empty
through every actual marking re-entry, and the right head remains the read. -/
theorem interReentries_right_head (N : ℕ) (d e : InterData) (t k : ℕ) (tail : List ℕ)
    (left : d.left = []) (head : d.right = k :: tail) (hk : k = 1 ∨ k = 2)
    (run : InterReentries N d t e) :
    e.left = [] ∧ ∃ tail', e.right = k :: tail' := by
  induction run generalizing tail with
  | refl => exact ⟨left, tail, head⟩
  | @step d e t even run ih =>
    apply ih (markedKeys tail true)
    · simp [interAdvance, left, markedKeys]
    · change markedKeys d.right (endPhase d.left false) = _
      rw [left, head]
      simpa [endPhase] using markedKeys_head k tail hk

/-- At the lower singleton the read after the counter block is unique; both
symbol order and all physical counter positions are retained. -/
theorem interCapacity_right_isolated (N : ℕ) (d e : InterData) (t : ℕ)
    (read : Bool) (tail : List ℕ) (valid : interValid d) (inv : InterCapacityInvariant d)
    (left : d.left = []) (head : d.right = (if read then 2 else 1) :: tail)
    (run : InterReentries N d t e) (one : liveCount e.counters = 1) :
    e.left = [] ∧ ∃ rest, e.right = (if read then 2 else 1) :: rest ∧
      (∀ k ∈ rest, 3 ≤ k ∧ k ≤ 4) ∧ rest.map keySymbol = tail.map keySymbol := by
  have hk : (if read then 2 else 1) = 1 ∨ (if read then 2 else 1) = 2 := by
    cases read <;> simp
  obtain ⟨le, rest, he⟩ := interReentries_right_head N d e t _ tail left head hk run
  have ve := interReentries_valid N d e t valid run
  have bound := (interCapacity_reentries N d e t inv run).2.1
  rw [one] at bound
  have zero : unmarkedCount rest = 0 := by
    unfold interTapeCount at bound
    rw [le, he] at bound
    simp [unmarkedCount] at bound
    omega
  have vt : ∀ k ∈ rest, 1 ≤ k ∧ k ≤ 4 := by
    intro k h
    apply ve.2 k
    rw [he]
    exact List.mem_cons_of_mem _ h
  have marked := unmarked_tail rest zero vt
  have sym := (interReentries_symbols N d e t valid run).2
  rw [he, head] at sym
  exact ⟨le, rest, he, marked, (List.cons.inj sym).2⟩

/-- The real Table 3.1 pass when the counter block is before the read. -/
theorem interleaved_right_one_write (N i : ℕ) (rules : Rules) (e : InterData)
    (read written : Bool) (rest : List ℕ)
    (hi : 1 ≤ i ∧ i ≤ N) (one : liveCount e.counters = 1) (lower : e.phase = false)
    (left : e.left = []) (head : e.right = (if read then 2 else 1) :: rest)
    (hr : ∀ k ∈ rest, 3 ≤ k ∧ k ≤ 4)
    (hw : (rules i read).write = .one written) :
    SafeRun (program N rules) (halt N rules)
      (stateLen N i (reentryFlag e.flag e.phase) +
        (e.left ++ mixedKeys e.counters e.phase ++ e.right).length * p N +
        padding N i (reentryFlag e.flag e.phase))
      ⟨Stage1.marker10 N true, state3 N i (reentryFlag e.flag e.phase) ++
        testObjects N (e.left ++ mixedKeys e.counters e.phase ++ e.right) true⟩
      ⟨Stage1.marker N false, counters N e.counters.length ++ symbol N written ++
        state1 N (rules i read).target false ++ symbols N (rest.map keySymbol)⟩ := by
  have keys : mixedKeys e.counters e.phase = List.replicate e.counters.length 5 := by
    rw [lower]; exact mixedKeys_one_lower _ (by omega)
  have valid : ∀ k ∈ e.left ++ mixedKeys e.counters e.phase ++ e.right, 1 ≤ k ∧ k ≤ 6 := by
    rw [left, head, keys]
    intro k hk
    simp only [List.nil_append, List.mem_append, List.mem_cons, List.mem_replicate] at hk
    rcases hk with h | rfl | h
    · omega
    · cases read <;> simp
    · have := hr k h; omega
  have sweep := table31_sweep_extended N i rules (reentryFlag e.flag e.phase)
    (e.left ++ mixedKeys e.counters e.phase ++ e.right) hi valid
  rw [left, head, keys] at sweep
  simp only [List.nil_append] at sweep
  rw [outputs_unique_selected] at sweep
  have vb : ∀ k ∈ List.replicate e.counters.length 5, 3 ≤ k ∧ k ≤ 6 := by
    intro k hk; simp only [List.mem_replicate] at hk; omega
  have va : ∀ k ∈ rest, 3 ≤ k ∧ k ≤ 6 := by
    intro k hk; have := hr k hk; omega
  rw [restored_outputs N i rules (reentryFlag e.flag e.phase) _ vb,
    restored_outputs N i rules (reentryFlag e.flag e.phase) _ va,
    one_write_action N i rules (reentryFlag e.flag e.phase) read written hw,
    restored_symbols N rest hr] at sweep
  simpa [left, head, keys, restoredObjects, restoredObject, counters,
    List.flatMap_replicate, List.append_assoc] using sweep

/-- A state-first cut with counters before the read executes a complete
one-write and yields an even counter-prefix cut, without rotating the queue. -/
theorem physical_right_one_write (N i : ℕ) (rules : Rules) (d : InterData)
    (exponent : ℕ) (read written : Bool) (tail : List ℕ)
    (hi : 1 ≤ i ∧ i ≤ N) (hn : i ≠ N) (valid : interValid d)
    (inv : PhysicalCapacityInvariant d) (power : liveCount d.counters = 2 ^ exponent)
    (left : d.left = []) (head : d.right = (if read then 2 else 1) :: tail)
    (hw : (rules i read).write = .one written) :
    ∃ time, SafeRun (program N rules) (halt N rules) time (interConfig N i rules d)
      ⟨Stage1.marker N false, counters N d.counters.length ++ symbol N written ++
        state1 N (rules i read).target false ++ symbols N (tail.map keySymbol)⟩ := by
  obtain ⟨t, e, run, one, lower, keys, restored, safe⟩ :=
    interCapacity_to_stage3 N i rules d exponent hi hn valid inv.1 power
  obtain ⟨le, rest, he, hr, hs⟩ :=
    interCapacity_right_isolated N d e t read tail valid inv.1 left head run one
  have write := interleaved_right_one_write N i rules e read written rest hi one lower le he hr hw
  rw [hs, interReentries_length N d e t run] at write
  exact ⟨_, safe_append _ _ safe write⟩

/-- Two-symbol Table 3.1 action with a restored counter block before the read. -/
theorem interleaved_right_two_write (N i : ℕ) (rules : Rules) (e : InterData)
    (read a b : Bool) (rest : List ℕ)
    (hi : 1 ≤ i ∧ i ≤ N) (one : liveCount e.counters = 1) (lower : e.phase = false)
    (left : e.left = []) (head : e.right = (if read then 2 else 1) :: rest)
    (hr : ∀ k ∈ rest, 3 ≤ k ∧ k ≤ 4)
    (hw : (rules i read).write = .two a b) :
    SafeRun (program N rules) (halt N rules)
      (stateLen N i (reentryFlag e.flag e.phase) +
        (e.left ++ mixedKeys e.counters e.phase ++ e.right).length * p N +
        padding N i (reentryFlag e.flag e.phase))
      ⟨Stage1.marker10 N true, state3 N i (reentryFlag e.flag e.phase) ++
        testObjects N (e.left ++ mixedKeys e.counters e.phase ++ e.right) true⟩
      ⟨Stage1.marker N false, counters N e.counters.length ++
        (if reentryFlag e.flag e.phase then [] else doubleMarker N) ++ symbol N a ++ symbol N b ++
        state1 N (rules i read).target false ++ symbols N (rest.map keySymbol)⟩ := by
  have keys : mixedKeys e.counters e.phase = List.replicate e.counters.length 5 := by
    rw [lower]; exact mixedKeys_one_lower _ (by omega)
  have valid : ∀ k ∈ e.left ++ mixedKeys e.counters e.phase ++ e.right, 1 ≤ k ∧ k ≤ 6 := by
    rw [left, head, keys]
    intro k hk
    simp only [List.nil_append, List.mem_append, List.mem_cons, List.mem_replicate] at hk
    rcases hk with h | rfl | h
    · omega
    · cases read <;> simp
    · have := hr k h; omega
  have sweep := table31_sweep_extended N i rules (reentryFlag e.flag e.phase)
    (e.left ++ mixedKeys e.counters e.phase ++ e.right) hi valid
  rw [left, head, keys] at sweep
  simp only [List.nil_append] at sweep
  rw [outputs_unique_selected] at sweep
  have vb : ∀ k ∈ List.replicate e.counters.length 5, 3 ≤ k ∧ k ≤ 6 := by
    intro k hk; simp only [List.mem_replicate] at hk; omega
  have va : ∀ k ∈ rest, 3 ≤ k ∧ k ≤ 6 := by
    intro k hk; have := hr k hk; omega
  rw [restored_outputs N i rules (reentryFlag e.flag e.phase) _ vb,
    restored_outputs N i rules (reentryFlag e.flag e.phase) _ va,
    two_write_action N i rules (reentryFlag e.flag e.phase) read a b hw,
    restored_symbols N rest hr] at sweep
  simpa [left, head, keys, restoredObjects, restoredObject, counters,
    List.flatMap_replicate, List.append_assoc] using sweep

/-- Slack selects the flagged write, leaving the counter block before the state. -/
theorem physical_right_two_slack (N i : ℕ) (rules : Rules) (d : InterData)
    (exponent : ℕ) (read a b : Bool) (tail : List ℕ)
    (hi : 1 ≤ i ∧ i ≤ N) (hn : i ≠ N) (valid : interValid d)
    (inv : PhysicalCapacityInvariant d) (mem : PhysicalFlagMemory d)
    (power : liveCount d.counters = 2 ^ exponent)
    (left : d.left = []) (head : d.right = (if read then 2 else 1) :: tail)
    (slack : physicalTapeCount d < d.counters.length)
    (hw : (rules i read).write = .two a b) :
    ∃ time, SafeRun (program N rules) (halt N rules) time (interConfig N i rules d)
      ⟨Stage1.marker N false, counters N d.counters.length ++ symbols N [a,b] ++
        state1 N (rules i read).target false ++ symbols N (tail.map keySymbol)⟩ := by
  obtain ⟨t, e, run, one, lower, keys, restored, safe⟩ :=
    interCapacity_to_stage3 N i rules d exponent hi hn valid inv.1 power
  obtain ⟨le, rest, he, hr, hs⟩ :=
    interCapacity_right_isolated N d e t read tail valid inv.1 left head run one
  have flag := (physical_exit_flag N d e t inv mem run one).2 slack
  have write := interleaved_right_two_write N i rules e read a b rest hi one lower le he hr hw
  rw [flag, hs, interReentries_length N d e t run] at write
  have joined := safe_append _ _ safe (by simpa [flag] using write)
  exact ⟨_, by simpa [flag, symbols, List.append_assoc] using joined⟩

/-- At full capacity, Table 3.1 emits D *after* the counters when the
selected read follows the counter block. This is an actual FIFO configuration. -/
theorem physical_right_two_full_to_D (N i : ℕ) (rules : Rules) (d : InterData)
    (exponent : ℕ) (read a b : Bool) (tail : List ℕ)
    (hi : 1 ≤ i ∧ i ≤ N) (hn : i ≠ N) (valid : interValid d)
    (inv : PhysicalCapacityInvariant d) (mem : PhysicalFlagMemory d)
    (power : liveCount d.counters = 2 ^ exponent)
    (left : d.left = []) (head : d.right = (if read then 2 else 1) :: tail)
    (full : physicalTapeCount d = d.counters.length)
    (hw : (rules i read).write = .two a b) :
    ∃ time, SafeRun (program N rules) (halt N rules) time (interConfig N i rules d)
      ⟨Stage1.marker N false, counters N d.counters.length ++ doubleMarker N ++
        symbols N [a,b] ++ state1 N (rules i read).target false ++
        symbols N (tail.map keySymbol)⟩ := by
  obtain ⟨t, e, run, one, lower, keys, restored, safe⟩ :=
    interCapacity_to_stage3 N i rules d exponent hi hn valid inv.1 power
  obtain ⟨le, rest, he, hr, hs⟩ :=
    interCapacity_right_isolated N d e t read tail valid inv.1 left head run one
  have flag : reentryFlag e.flag e.phase = false := by
    cases h : reentryFlag e.flag e.phase with
    | false => rfl
    | true => have hlt := (physical_exit_flag N d e t inv mem run one).1 h; omega
  have write := interleaved_right_two_write N i rules e read a b rest hi one lower le he hr hw
  rw [flag, hs, interReentries_length N d e t run] at write
  have joined := safe_append _ _ safe (by simpa [flag] using write)
  exact ⟨_, by simpa [flag, symbols, List.append_assoc] using joined⟩

/-- Literal Table 3.2 behavior when two live counters physically precede D:
they are first transformed to long keys 5,6 by the real initial traversal;
the doubling sweep then emits four long, inert counter objects, not four μs. -/
theorem two_counters_before_D_inert (N k : ℕ) (rules : Rules)
    (before after : List Bool) (hk : 1 ≤ k ∧ k ≤ N) :
    ∃ time, SafeRun (program N rules) (halt N rules) time
      ⟨Stage1.marker N false, counters N 2 ++ doubleMarker N ++ symbols N before ++
        state1 N k false ++ symbols N after⟩
      ⟨Stage1.marker N false, symbols N before ++ state1 N k false ++ symbols N after ++
        tape N 5 ++ tape N 6 ++ tape N 5 ++ tape N 6⟩ := by
  have first := extended_mixed_traverse N rules [true,true] false
    (doubleMarker N ++ symbols N before ++ state1 N k false ++ symbols N after)
  have sweep := table32_block_sweep N k rules before after [.marked, .prime] hk
  have joined := safe_append _ _ first (by
    simpa [mixedWords, mixedPhase, mixedKeys, tapes, blockInput, blockIn,
      counters, List.append_assoc] using sweep)
  exact ⟨_, by simpa [mixedWords, mixedPhase, mixedKeys, tapes, blockOutput, blockOut,
    counters, List.append_assoc] using joined⟩

/-- A reachable two-cell trace: two one-writes move the block before the
next read, then a full two-write sends both counters ahead of D. This holds
for any literal rules satisfying the three displayed rows, not just a
postulated intermediate configuration. -/
theorem reachable_two_counter_inert_growth (N i : ℕ) (rules : Rules)
    (x y u v a b : Bool)
    (hi : 1 ≤ i ∧ i ≤ N) (hn : i ≠ N)
    (h1 : (rules i x).write = .one u)
    (ht1 : 1 ≤ (rules i x).target ∧ (rules i x).target ≤ N)
    (hn1 : (rules i x).target ≠ N)
    (h2 : (rules (rules i x).target y).write = .one v)
    (ht2 : 1 ≤ (rules (rules i x).target y).target ∧
      (rules (rules i x).target y).target ≤ N)
    (hn2 : (rules (rules i x).target y).target ≠ N)
    (h3 : (rules (rules (rules i x).target y).target u).write = .two a b)
    (ht3 : 1 ≤ (rules (rules (rules i x).target y).target u).target ∧
      (rules (rules (rules i x).target y).target u).target ≤ N) :
    ∃ time, SafeRun (program N rules) (halt N rules) time
      (interConfig N i rules (freshInter [x,y] [] 2))
      ⟨Stage1.marker N false, symbols N [a,b] ++
        state1 N (rules (rules (rules i x).target y).target u).target false ++
        symbols N [v] ++ tape N 5 ++ tape N 6 ++ tape N 5 ++ tape N 6⟩ := by
  let d0 := freshInter [x,y] [] 2
  let d1 := freshInter [y] [u] 2
  let d2 := freshInter [] [u,v] 2
  have f0 := fresh_physical_capacity [x,y] [] 2 (by omega) (by simp) (by simp) ⟨1, by decide⟩
  have p0 : liveCount d0.counters = 2 ^ 1 := by simpa [d0] using f0.2.2
  have head0 : d0.left = (if x then 2 else 1) :: initialKeys [y] := rfl
  have s0 := physical_one_write_successor_with_memory N i rules d0 1 x u (initialKeys [y])
    hi hn f0.1 f0.2.1 p0 head0 h1
  have s0' : (∃ t, SafeRun (program N rules) (halt N rules) t
      (interConfig N i rules d0) (interConfig N (rules i x).target rules d1)) ∧
      interValid d1 ∧ PhysicalCapacityInvariant d1 ∧ PhysicalFlagMemory d1 ∧
      liveCount d1.counters = 2 := by
    cases y <;> simpa [d0, d1, freshInter, initialKeys, keySymbol] using ⟨s0.1, s0.2.1, s0.2.2.1, s0.2.2.2.1, s0.2.2.2.2.1⟩
  have p1 : liveCount d1.counters = 2 ^ 1 := by simpa using s0'.2.2.2.2
  have head1 : d1.left = (if y then 2 else 1) :: [] := rfl
  have s1 := physical_one_write_successor_with_memory N (rules i x).target rules d1 1 y v []
    ht1 hn1 s0'.2.1 s0'.2.2.1 p1 head1 h2
  have s1' : (∃ t, SafeRun (program N rules) (halt N rules) t
      (interConfig N (rules i x).target rules d1)
      (interConfig N (rules (rules i x).target y).target rules d2)) ∧
      interValid d2 ∧ PhysicalCapacityInvariant d2 ∧ PhysicalFlagMemory d2 ∧
      liveCount d2.counters = 2 := by
    cases u <;> simpa [d1, d2, freshInter, initialKeys, keySymbol] using ⟨s1.1, s1.2.1, s1.2.2.1, s1.2.2.2.1, s1.2.2.2.2.1⟩
  have p2 : liveCount d2.counters = 2 ^ 1 := by simpa using s1'.2.2.2.2
  have left : d2.left = [] := rfl
  have head2 : d2.right = (if u then 2 else 1) :: initialKeys [v] := rfl
  have full : physicalTapeCount d2 = d2.counters.length := by simp [d2, physicalTapeCount, freshInter, initialKeys]
  have s2 := physical_right_two_full_to_D N (rules (rules i x).target y).target rules d2 1 u a b
    (initialKeys [v]) ht2 hn2 s1'.2.1 s1'.2.2.1 s1'.2.2.2.1 p2 left head2 full h3
  have s2' : ∃ t, SafeRun (program N rules) (halt N rules) t
      (interConfig N (rules (rules i x).target y).target rules d2)
      ⟨Stage1.marker N false, counters N 2 ++ doubleMarker N ++ symbols N [a,b] ++
        state1 N (rules (rules (rules i x).target y).target u).target false ++ symbols N [v]⟩ := by
    cases v <;> simpa [d2, freshInter, initialKeys, keySymbol] using s2
  obtain ⟨t0, r0⟩ := s0'.1
  obtain ⟨t1, r1⟩ := s1'.1
  obtain ⟨t2, r2⟩ := s2'
  obtain ⟨t3, r3⟩ := two_counters_before_D_inert N _ rules [a,b] [v] ht3
  exact ⟨_, safe_append _ _ (safe_append _ _ (safe_append _ _ r0 r1) r2) r3⟩

end Pcp5Lean.Simulation.Stage32
