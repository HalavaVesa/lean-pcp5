import Pcp5Lean.PhysicalCapacity
import Pcp5Lean.RotatedTrace

/-! Physical-capacity closure from a literal tape-prefix cut. -/
namespace Pcp5Lean.Simulation.Stage32
open Pcp5Lean.Simulation Pcp5Lean.Simulation.Stage1 Pcp5Lean.Simulation.Stage2
open Pcp5Lean.Simulation.Stage3

/-- A tape-only prefix is consumed by the real first pass.  When the suffix
has a head and the physical counter count is even, that pass produces exactly
`interAdvance` of the corresponding fresh state-first data.  The remaining
marking loop and write are then the existing physical successor, not a rotation. -/
theorem tape_prefix_physical_one_write (N i n exponent : ℕ) (rules : Rules)
    (pre : List Bool) (read written : Bool) (tail : List Bool)
    (hi : 1 ≤ i ∧ i ≤ N) (hn : i ≠ N)
    (lo : (read :: tail).length + pre.length ≤ n)
    (upper : n < 2 * ((read :: tail).length + pre.length))
    (power : n = 2 ^ exponent) (even : n % 2 = 0)
    (hw : (rules i read).write = .one written) :
    let next := freshInter tail (pre ++ [written]) n
    (∃ time, SafeRun (program N rules) (halt N rules) time
      ⟨Stage1.marker N false, symbols N pre ++ state1 N i false ++
        symbols N (read :: tail) ++ counters N n⟩
      (interConfig N (rules i read).target rules next)) ∧
    interValid next ∧ PhysicalCapacityInvariant next ∧ PhysicalFlagMemory next ∧
    liveCount next.counters = n ∧
    physicalTapeCount next = (read :: tail).length + pre.length := by
  dsimp only
  let d := freshInter (read :: tail) pre n
  have pos : 0 < n := by rw [power]; positivity
  have fresh := fresh_physical_capacity (read :: tail) pre n pos lo upper ⟨exponent, power⟩
  have ev : liveCount d.counters % 2 = 0 := by simpa [d, freshInter, liveCount] using even
  have adv := physicalCapacity_step d fresh.2.1 ev
  have vadv := interAdvance_valid d fresh.1
  have padv : ∃ k, liveCount (interAdvance d).counters = 2 ^ k := by
    cases exponent with
    | zero => simp at power; omega
    | succ k =>
      refine ⟨k, ?_⟩
      change liveCount (nextCounters d.counters d.phase) = 2 ^ k
      rw [nextCounters_even_count _ _ ev]
      have hc : liveCount d.counters = n := fresh.2.2
      rw [hc, power, pow_succ]
      omega
  have hp : ∀ k ∈ initialKeys pre, 1 ≤ k ∧ k ≤ 4 := fresh.1.2
  have hq : ∀ k ∈ initialKeys (read :: tail), 1 ≤ k ∧ k ≤ 4 := fresh.1.1
  have hfirst := tape_prefix_even_iteration N i rules false (initialKeys pre)
    (initialKeys (read :: tail)) (List.replicate n true) hi hn
    (by intro k hk; have := hp k hk; omega)
    (by intro k hk; have := hq k hk; omega) (by simpa [liveCount] using even)
  simp only [outputs_markedKeys N _ false hq,
    outputs_markedKeys N _ (endPhase (initialKeys (read :: tail)) false) hp] at hfirst
  have hk : (if read then 2 else 1) = 1 ∨ (if read then 2 else 1) = 2 := by
    cases read <;> simp
  have head : (interAdvance d).left = (if read then 2 else 1) ::
      markedKeys (initialKeys tail) true := by
    change markedKeys (initialKeys (read :: tail)) false = _
    change markedKeys ((if read then 2 else 1) :: initialKeys tail) false = _
    exact markedKeys_head _ _ hk
  obtain ⟨k, pow⟩ := padv
  have succ := physical_one_write_successor_with_memory N i rules (interAdvance d) k read written
    (markedKeys (initialKeys tail) true) hi hn vadv adv pow head hw
  have syms (xs : List Bool) : (initialKeys xs).map keySymbol = xs := by
    induction xs with
    | nil => rfl
    | cons b xs ih =>
      change keySymbol (if b then 2 else 1) :: (initialKeys xs).map keySymbol = b :: xs
      rw [ih]
      cases b <;> rfl
  have htail : ∀ k ∈ initialKeys tail, 1 ≤ k ∧ k ≤ 4 := by
    intro k hk
    apply hq k
    change k ∈ (if read then 2 else 1) :: initialKeys tail
    exact List.mem_cons_of_mem _ hk
  have stail : (markedKeys (initialKeys tail) true).map keySymbol = tail := by
    rw [markedKeys_symbols _ _ htail, syms]
  have spre : (interAdvance d).right.map keySymbol = pre := by
    change (markedKeys (initialKeys pre) (endPhase (initialKeys (read :: tail)) false)).map keySymbol = pre
    rw [markedKeys_symbols _ _ hp]
    exact syms pre
  have clen : (interAdvance d).counters.length = n := by
    simp [d, interAdvance, freshInter, nextCounters_length]
  have keyeq (xs : List Bool) : tapes N (initialKeys xs) = symbols N xs := by
    simp only [tapes, initialKeys, symbols, List.flatMap_map]
    rfl
  have first : ∃ t, SafeRun (program N rules) (halt N rules) t
      ⟨Stage1.marker N false, symbols N pre ++ state1 N i false ++
        symbols N (read :: tail) ++ counters N n⟩
      (interConfig N i rules (interAdvance d)) := by
    refine ⟨(initialKeys pre).length * p N + p N +
      (initialKeys (read :: tail)).length * p N + mixedTime N (List.replicate n true) +
      (initialKeys pre).length * p N +
      (p N + 10 + (initialKeys (read :: tail) ++ mixedKeys (List.replicate n true) false ++
        initialKeys pre).length * p N) +
      (p N + 10 + totalSize N (initialKeys (read :: tail) ++
        mixedKeys (List.replicate n true) false ++ initialKeys pre) + (p N - 20)), ?_⟩
    simpa [d, interConfig, interAdvance, freshInter, reentryFlag, keyeq, mixedWords, counters,
      List.flatMap_replicate, List.append_assoc] using hfirst
  rw [stail, spre, clen] at succ
  obtain ⟨t, first⟩ := first
  obtain ⟨u, second⟩ := succ.1
  refine ⟨⟨t + u, safe_append _ _ first second⟩, succ.2.1, succ.2.2.1,
    succ.2.2.2.1, succ.2.2.2.2.1, ?_⟩
  simp [physicalTapeCount, freshInter, initialKeys]
  omega

/-- The prefix is generated by a previous actual one-write from a clean
state-first cut. Both writes are executed in the same five-table program;
the second one reaches the reusable fresh physical invariant. -/
theorem two_actual_one_writes_tape_prefix (N i n exponent : ℕ) (rules : Rules)
    (firstRead secondRead firstWritten secondWritten : Bool) (tail : List Bool)
    (hi : 1 ≤ i ∧ i ≤ N) (hn : i ≠ N)
    (ht : 1 ≤ (rules i firstRead).target ∧ (rules i firstRead).target ≤ N)
    (htn : (rules i firstRead).target ≠ N)
    (lo : (firstRead :: secondRead :: tail).length ≤ n)
    (upper : n < 2 * (firstRead :: secondRead :: tail).length)
    (power : n = 2 ^ exponent) (even : n % 2 = 0)
    (hw1 : (rules i firstRead).write = .one firstWritten)
    (hw2 : (rules (rules i firstRead).target secondRead).write = .one secondWritten) :
    let start := freshInter (firstRead :: secondRead :: tail) [] n
    let finish := freshInter tail [firstWritten, secondWritten] n
    (∃ t u, SafeRun (program N rules) (halt N rules) t (interConfig N i rules start)
      ⟨Stage1.marker N false, symbols N [firstWritten] ++
        state1 N (rules i firstRead).target false ++ symbols N (secondRead :: tail) ++
        counters N n⟩ ∧
      SafeRun (program N rules) (halt N rules) u
        ⟨Stage1.marker N false, symbols N [firstWritten] ++
          state1 N (rules i firstRead).target false ++ symbols N (secondRead :: tail) ++
          counters N n⟩
        (interConfig N (rules (rules i firstRead).target secondRead).target rules finish)) ∧
    interValid finish ∧ PhysicalCapacityInvariant finish ∧ PhysicalFlagMemory finish ∧
    liveCount finish.counters = n ∧ physicalTapeCount finish = (firstRead :: secondRead :: tail).length := by
  dsimp only
  let d := freshInter (firstRead :: secondRead :: tail) [] n
  have pos : 0 < n := by rw [power]; positivity
  have ini := fresh_physical_capacity (firstRead :: secondRead :: tail) [] n pos
    (by simpa using lo) (by simpa using upper) ⟨exponent, power⟩
  have pow : liveCount d.counters = 2 ^ exponent := by simpa [d] using ini.2.2.trans power
  have head : d.left = (if firstRead then 2 else 1) :: initialKeys (secondRead :: tail) := by
    rfl
  obtain ⟨t, e, rest, run, one, lower, he, hr, hq, first⟩ :=
    interCapacity_through_one_write N i rules d exponent firstRead firstWritten
      (initialKeys (secondRead :: tail)) hi hn ini.1 ini.2.1.1 pow head hw1
  have syms (xs : List Bool) : (initialKeys xs).map keySymbol = xs := by
    induction xs with
    | nil => rfl
    | cons b xs ih =>
      change keySymbol (if b then 2 else 1) :: (initialKeys xs).map keySymbol = b :: xs
      rw [ih]
      cases b <;> rfl
  have first' : ∃ t, SafeRun (program N rules) (halt N rules) t (interConfig N i rules d)
      ⟨Stage1.marker N false, symbols N [firstWritten] ++
        state1 N (rules i firstRead).target false ++ symbols N (secondRead :: tail) ++
        counters N n⟩ := by
    refine ⟨(t + interPassTime N e.left e.right e.counters e.phase) +
      (stateLen N i (reentryFlag e.flag e.phase) +
        (e.left ++ mixedKeys e.counters e.phase ++ e.right).length * p N +
        padding N i (reentryFlag e.flag e.phase)), ?_⟩
    simpa [d, freshInter, syms, symbols, List.append_assoc] using first
  have next := tape_prefix_physical_one_write N (rules i firstRead).target n exponent rules
    [firstWritten] secondRead secondWritten tail ht htn (by simpa using lo)
    (by simpa using upper) power even hw2
  obtain ⟨a, aRun⟩ := first'
  obtain ⟨b, bRun⟩ := next.1
  refine ⟨⟨a, b, aRun, bRun⟩, next.2.1, next.2.2.1,
    next.2.2.2.1, next.2.2.2.2.1, ?_⟩
  simpa using next.2.2.2.2.2

/-- The two-write result starts at the literal least-capacity initialization,
not merely at a numerically plausible cut. Thus its intermediate tape-prefix
cut is reached by the previous write. -/
theorem initialized_two_one_writes (N i : ℕ) (rules : Rules)
    (firstRead secondRead firstWritten secondWritten : Bool) (tail : List Bool)
    (hi : 1 ≤ i ∧ i ≤ N) (hn : i ≠ N)
    (ht : 1 ≤ (rules i firstRead).target ∧ (rules i firstRead).target ≤ N)
    (htn : (rules i firstRead).target ≠ N)
    (hw1 : (rules i firstRead).write = .one firstWritten)
    (hw2 : (rules (rules i firstRead).target secondRead).write = .one secondWritten) :
    let input := firstRead :: secondRead :: tail
    let n := initialCapacity input
    let finish := freshInter tail [firstWritten, secondWritten] n
    (∃ t u, SafeRun (program N rules) (halt N rules) t
      (interConfig N i rules (freshInter input [] n))
      ⟨Stage1.marker N false, symbols N [firstWritten] ++
        state1 N (rules i firstRead).target false ++ symbols N (secondRead :: tail) ++
        counters N n⟩ ∧
      SafeRun (program N rules) (halt N rules) u
        ⟨Stage1.marker N false, symbols N [firstWritten] ++
          state1 N (rules i firstRead).target false ++ symbols N (secondRead :: tail) ++
          counters N n⟩
        (interConfig N (rules (rules i firstRead).target secondRead).target rules finish)) ∧
    interValid finish ∧ PhysicalCapacityInvariant finish ∧ PhysicalFlagMemory finish ∧
    liveCount finish.counters = n ∧ physicalTapeCount finish = input.length := by
  dsimp only
  let input := firstRead :: secondRead :: tail
  let n := initialCapacity input
  have ini := physicalCapacity_fresh_initial input (by simp [input])
  have lo : input.length ≤ n := (initialCapacity_spec input).1
  have upper : n < 2 * input.length := by
    have h := ini.2.1.2.2.1
    simpa [n, physicalTapeCount, freshInter, initialKeys] using h
  let exponent := Nat.clog 2 input.length
  have power : n = 2 ^ exponent := rfl
  have exPos : 0 < exponent := by
    by_contra h
    have ez : exponent = 0 := by omega
    rw [ez] at power
    simp only [pow_zero] at power
    simp [input] at lo
    omega
  have even : n % 2 = 0 := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : exponent ≠ 0)
    rw [power, hk]
    simp [pow_succ]
  exact two_actual_one_writes_tape_prefix N i n exponent rules firstRead secondRead
    firstWritten secondWritten tail hi hn ht htn lo upper power even hw1 hw2

/-- The smallest excluded odd-capacity tape-prefix cut is generated by a
real previous write. Its next write puts the live counter before the state,
and the literal rows then enter a positive inert-counter cycle. -/
theorem one_counter_prefix_actual_obstruction (N : ℕ) (hN : 2 ≤ N) :
    initialCapacity [false] = 1 ∧
    ∃ a b c d e loop, 0 < loop ∧
      SafeRun (program N oneCellRules) (halt N oneCellRules) a
        ⟨Stage1.marker N false, S N ++ B N ++ C N⟩
        ⟨Stage1.marker N false, B N ++ S N ++ C N⟩ ∧
      SafeRun (program N oneCellRules) (halt N oneCellRules) b
        ⟨Stage1.marker N false, B N ++ S N ++ C N⟩
        ⟨Stage1.marker10 N true, state3 N 1 false ++ tape N 5 ++ B N⟩ ∧
      SafeRun (program N oneCellRules) (halt N oneCellRules) c
        ⟨Stage1.marker10 N true, state3 N 1 false ++ tape N 5 ++ B N⟩
        ⟨Stage1.marker N false, C N ++ B N ++ S N⟩ ∧
      SafeRun (program N oneCellRules) (halt N oneCellRules) d
        ⟨Stage1.marker N false, C N ++ B N ++ S N⟩
        ⟨Stage1.marker10 N false, state2 N 1 true ++ tape N 5 ++ tapePrime N 1⟩ ∧
      SafeRun (program N oneCellRules) (halt N oneCellRules) e
        ⟨Stage1.marker10 N false, state2 N 1 true ++ tape N 5 ++ tapePrime N 1⟩
        ⟨Stage1.marker N true, state1 N 1 true ++ tape N 5 ++ B N⟩ ∧
      SafeRun (program N oneCellRules) (halt N oneCellRules) loop
        ⟨Stage1.marker N true, state1 N 1 true ++ tape N 5 ++ B N⟩
        ⟨Stage1.marker N true, state1 N 1 true ++ tape N 5 ++ B N⟩ :=
  reachable_inert_counter_cycle N hN

end Pcp5Lean.Simulation.Stage32
