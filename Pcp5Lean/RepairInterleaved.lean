import Pcp5Lean.RepairEarlierPhase
import Pcp5Lean.SplitPhysical

/-! The interleaved marking loop and Stage 3.1 write executed directly in the
repaired program, preserving the literal physical position of the counters. -/
namespace Pcp5Lean.Simulation.DoublingRepair
open Pcp5Lean.Simulation Pcp5Lean.Simulation.Stage1 Pcp5Lean.Simulation.Stage2
open Pcp5Lean.Simulation.Stage3 Pcp5Lean.Simulation.Stage32
theorem interleaved_table12_repaired (N i : ℕ) (rules : Rules) (flag phase : Bool)
    (left right : List ℕ) (cs : List Bool)
    (hi : 1 ≤ i ∧ i ≤ N) (hn : i ≠ N)
    (hl : ∀ k ∈ left, 1 ≤ k ∧ k ≤ 6)
    (hr : ∀ k ∈ right, 1 ≤ k ∧ k ≤ 6) :
    SafeRun (program N rules) (halt N rules) (interPassTime N left right cs phase)
      ⟨Stage1.marker N phase,
        state1 N i flag ++ tapes N left ++ mixedWords N cs ++ tapes N right⟩
      ⟨Stage1.marker10 N (testPhase cs phase),
        (if testPhase cs phase then state3 N i (reentryFlag flag phase)
         else state2 N i (reentryFlag flag phase)) ++
          testObjects N (left ++ mixedKeys cs phase ++ right) (testPhase cs phase)⟩ := by
  let pref := if phase then List.replicate (z N) false else []
  let f := reentryFlag flag phase
  have hs := stage11_state_repaired N i rules flag phase
    (tapes N left ++ mixedWords N cs ++ tapes N right) hi hn
  have hs' : SafeRun (program N rules) (halt N rules) (p N)
      ⟨Stage1.marker N phase, state1 N i flag ++ (tapes N left ++ mixedWords N cs ++ tapes N right)⟩
      ⟨Stage1.marker N phase, tapes N left ++ mixedWords N cs ++ tapes N right ++
        (pref ++ state1prime N i f)⟩ := by
    cases phase <;> simpa [pref, f, reentryFlag, List.append_assoc] using hs
  have ht := stage11_fixed_many_repaired N rules left phase
    (mixedWords N cs ++ tapes N right ++ (pref ++ state1prime N i f)) hl
  have hm := stage11_mixed_repaired N rules cs phase
    (tapes N right ++ pref ++ state1prime N i f ++ tapes N left)
  have ht' := stage11_fixed_many_repaired N rules right (mixedPhase cs phase)
    (pref ++ state1prime N i f ++ tapes N left ++ tapes N (mixedKeys cs phase)) hr
  have hall := safe_append _ _ (safe_append _ _ (safe_append _ _ hs'
    (by simpa [List.append_assoc] using ht)) (by simpa [List.append_assoc] using hm))
    (by simpa [List.append_assoc] using ht')
  have h11 : SafeRun (program N rules) (halt N rules)
      (p N + left.length * p N + mixedTime N cs + right.length * p N + prefixTime N phase)
      ⟨Stage1.marker N phase, state1 N i flag ++ tapes N left ++ mixedWords N cs ++ tapes N right⟩
      ⟨Stage1.marker N (testPhase cs phase), state1prime N i (reentryFlag flag phase) ++
        tapes N (left ++ mixedKeys cs phase ++ right)⟩ := by
    cases phase with
    | false =>
      simpa [pref, f, reentryFlag, testPhase, prefixTime, tapes, List.flatMap_append,
        List.append_assoc] using hall
    | true =>
      have hz := stage11_half_zeros_repaired N rules (mixedPhase cs true)
        (state1prime N i f ++ tapes N left ++ tapes N (mixedKeys cs true) ++ tapes N right)
      have all := safe_append _ _ hall (by simpa [pref, List.append_assoc] using hz)
      simpa [pref, f, reentryFlag, testPhase, prefixTime, tapes, List.flatMap_append,
        List.append_assoc] using all
  have hv : ∀ k ∈ left ++ mixedKeys cs phase ++ right, 1 ≤ k ∧ k ≤ 6 := by
    intro k hk
    simp only [List.mem_append] at hk
    rcases hk with (hk | hk) | hk
    · exact hl k hk
    · exact mixedKeys_valid cs phase k hk
    · exact hr k hk
  have h12 := stage12_sweep_repaired N i rules (reentryFlag flag phase) (testPhase cs phase)
    (left ++ mixedKeys cs phase ++ right) hi hn hv
  simpa [interPassTime] using safe_append _ _ h11 h12

/-- One actual even iteration, retaining the counter block's position and exact marker. -/
theorem interleaved_even_repaired (N i : ℕ) (rules : Rules) (flag phase : Bool)
    (left right : List ℕ) (cs : List Bool)
    (hi : 1 ≤ i ∧ i ≤ N) (hn : i ≠ N)
    (hl : ∀ k ∈ left, 1 ≤ k ∧ k ≤ 4)
    (hr : ∀ k ∈ right, 1 ≤ k ∧ k ≤ 4) (he : liveCount cs % 2 = 0) :
    SafeRun (program N rules) (halt N rules) (interIterationTime N left right cs phase)
      ⟨Stage1.marker N phase, state1 N i flag ++ tapes N left ++ mixedWords N cs ++ tapes N right⟩
      ⟨Stage1.marker N (endPhase (left ++ right) false),
        state1 N i (reentryFlag flag phase) ++ tapes N (markedKeys left false) ++
          mixedWords N (nextCounters cs phase) ++ tapes N (markedKeys right (endPhase left false))⟩ := by
  have hl6 : ∀ k ∈ left, 1 ≤ k ∧ k ≤ 6 := by intro k hk; have := hl k hk; omega
  have hr6 : ∀ k ∈ right, 1 ≤ k ∧ k ≤ 6 := by intro k hk; have := hr k hk; omega
  have hv : ∀ k ∈ left ++ mixedKeys cs phase ++ right, 1 ≤ k ∧ k ≤ 6 := by
    intro k hk
    simp only [List.mem_append] at hk
    rcases hk with (hk | hk) | hk
    · exact hl6 k hk
    · exact mixedKeys_valid cs phase k hk
    · exact hr6 k hk
  have h1 := interleaved_table12_repaired N i rules flag phase left right cs hi hn hl6 hr6
  simp only [testPhase_parity, he, ↓reduceIte] at h1
  have h2 := stage21_sweep_repaired N i rules (reentryFlag flag phase)
    (left ++ mixedKeys cs phase ++ right) hi hv
  have all := safe_append _ _ h1 h2
  simpa [interIterationTime, outputs_append, endPhase_append,
    (restore_mixed N cs phase (endPhase left false)).1,
    (restore_mixed N cs phase (endPhase left false)).2,
    outputs_markedKeys N left false hl,
    outputs_markedKeys N right (endPhase left false) hr, List.append_assoc] using all


def repairedInterConfig (N i : ℕ) (rules : Rules) (d : InterData) : CyclicConfig (program N rules) :=
  ⟨(interConfig N i rules d).pc, (interConfig N i rules d).queue⟩

theorem interReentries_repaired (N i : ℕ) (rules : Rules) (d e : InterData) (t : ℕ)
    (hi : 1 ≤ i ∧ i ≤ N) (hn : i ≠ N) (hv : interValid d)
    (h : InterReentries N d t e) :
    SafeRun (program N rules) (halt N rules) t
      (repairedInterConfig N i rules d) (repairedInterConfig N i rules e) := by
  induction h with
  | refl => exact SafeRun.zero _
  | @step d e t he h ih =>
    have first := interleaved_even_repaired N i rules d.flag d.phase d.left d.right d.counters
      hi hn hv.1 hv.2 he
    exact safe_append _ _ (by simpa [repairedInterConfig, interConfig, interAdvance] using first)
      (ih (interAdvance_valid d hv))

theorem interCapacity_stage3_repaired (N i : ℕ) (rules : Rules) (d : InterData) (exponent : ℕ)
    (hi : 1 ≤ i ∧ i ≤ N) (hn : i ≠ N) (valid : interValid d)
    (inv : InterCapacityInvariant d) (power : liveCount d.counters = 2 ^ exponent) :
    ∃ t e, InterReentries N d t e ∧ liveCount e.counters = 1 ∧ e.phase = false ∧
      mixedKeys e.counters e.phase = List.replicate d.counters.length 5 ∧
      restoredObjects N (mixedKeys e.counters e.phase) = counters N d.counters.length ∧
      SafeRun (program N rules) (halt N rules)
        (t + interPassTime N e.left e.right e.counters e.phase)
        (repairedInterConfig N i rules d)
        ⟨Stage1.marker10 N true, state3 N i (reentryFlag e.flag e.phase) ++
          testObjects N (e.left ++ mixedKeys e.counters e.phase ++ e.right) true⟩ := by
  obtain ⟨t, e, run, one, lower, keys, restored, _⟩ :=
    interCapacity_to_stage3 N i rules d exponent hi hn valid inv power
  have ve := interReentries_valid N d e t valid run
  have hl : ∀ k ∈ e.left, 1 ≤ k ∧ k ≤ 6 := by intro k hk; have := ve.1 k hk; omega
  have hr : ∀ k ∈ e.right, 1 ≤ k ∧ k ≤ 6 := by intro k hk; have := ve.2 k hk; omega
  have pass := interleaved_table12_repaired N i rules e.flag e.phase e.left e.right e.counters
    hi hn hl hr
  have odd : liveCount e.counters % 2 ≠ 0 := by rw [one]; decide
  simp only [testPhase_parity, odd, ↓reduceIte] at pass
  exact ⟨t, e, run, one, lower, keys, restored,
    safe_append _ _ (interReentries_repaired N i rules d e t hi hn valid run)
      (by simpa [repairedInterConfig, interConfig] using pass)⟩


theorem interleaved_right_two_repaired (N i : ℕ) (rules : Rules) (e : InterData)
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
  have sweep := stage31_sweep_repaired N i rules (reentryFlag e.flag e.phase)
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


theorem physical_right_two_full_to_D_repaired (N i : ℕ) (rules : Rules) (d : InterData)
    (exponent : ℕ) (read a b : Bool) (tail : List ℕ)
    (hi : 1 ≤ i ∧ i ≤ N) (hn : i ≠ N) (valid : interValid d)
    (inv : PhysicalCapacityInvariant d) (mem : PhysicalFlagMemory d)
    (power : liveCount d.counters = 2 ^ exponent)
    (left : d.left = []) (head : d.right = (if read then 2 else 1) :: tail)
    (full : physicalTapeCount d = d.counters.length)
    (hw : (rules i read).write = .two a b) :
    ∃ time, 0 < time ∧ SafeRun (program N rules) (halt N rules) time (repairedInterConfig N i rules d)
      ⟨Stage1.marker N false, counters N d.counters.length ++ doubleMarker N ++
        symbols N [a,b] ++ state1 N (rules i read).target false ++
        symbols N (tail.map keySymbol)⟩ := by
  obtain ⟨t, e, run, one, lower, keys, restored, safe⟩ :=
    interCapacity_stage3_repaired N i rules d exponent hi hn valid inv.1 power
  obtain ⟨le, rest, he, hr, hs⟩ :=
    interCapacity_right_isolated N d e t read tail valid inv.1 left head run one
  have flag : reentryFlag e.flag e.phase = false := by
    cases h : reentryFlag e.flag e.phase with
    | false => rfl
    | true => have hlt := (physical_exit_flag N d e t inv mem run one).1 h; omega
  have write := interleaved_right_two_repaired N i rules e read a b rest hi one lower le he hr hw
  rw [flag, hs, interReentries_length N d e t run] at write
  have joined := safe_append _ _ safe (by simpa [flag] using write)
  refine ⟨_, ?_, by simpa [flag, symbols, List.append_assoc] using joined⟩
  simp only [interPassTime, p, z, nwZ]
  omega


theorem interleaved_isolated_two_repaired (N i : ℕ) (rules : Rules) (e : InterData)
    (read a b : Bool) (rest : List ℕ)
    (hi : 1 ≤ i ∧ i ≤ N) (one : liveCount e.counters = 1) (lower : e.phase = false)
    (head : e.left = (if read then 2 else 1) :: rest)
    (hr : ∀ k ∈ rest, 3 ≤ k ∧ k ≤ 4) (hq : ∀ k ∈ e.right, 3 ≤ k ∧ k ≤ 4)
    (hw : (rules i read).write = .two a b) :
    SafeRun (program N rules) (halt N rules)
      (stateLen N i (reentryFlag e.flag e.phase) +
        (e.left ++ mixedKeys e.counters e.phase ++ e.right).length * p N +
        padding N i (reentryFlag e.flag e.phase))
      ⟨Stage1.marker10 N true, state3 N i (reentryFlag e.flag e.phase) ++
        testObjects N (e.left ++ mixedKeys e.counters e.phase ++ e.right) true⟩
      ⟨Stage1.marker N false, (if reentryFlag e.flag e.phase then [] else doubleMarker N) ++
        symbol N a ++ symbol N b ++ state1 N (rules i read).target false ++
        symbols N (rest.map keySymbol) ++ counters N e.counters.length ++
        symbols N (e.right.map keySymbol)⟩ := by
  have keys : mixedKeys e.counters e.phase = List.replicate e.counters.length 5 := by
    rw [lower]; exact mixedKeys_one_lower _ (by omega)
  have valid : ∀ k ∈ e.left ++ mixedKeys e.counters e.phase ++ e.right, 1 ≤ k ∧ k ≤ 6 := by
    rw [head, keys]
    intro k hk
    simp only [List.mem_append, List.mem_cons, List.mem_replicate] at hk
    rcases hk with ((h | h) | h) | h
    · cases read <;> simp_all
    · have := hr k h; omega
    · omega
    · have := hq k h; omega
  have sweep := stage31_sweep_repaired N i rules (reentryFlag e.flag e.phase)
    (e.left ++ mixedKeys e.counters e.phase ++ e.right) hi valid
  rw [head, keys] at sweep
  have marked : ∀ k ∈ rest ++ List.replicate e.counters.length 5 ++ e.right, 3 ≤ k ∧ k ≤ 6 := by
    intro k hk
    simp only [List.mem_append, List.mem_replicate] at hk
    rcases hk with (h | h) | h
    · have := hr k h; omega
    · omega
    · have := hq k h; omega
  have out : objectOutputs N rules i (reentryFlag e.flag e.phase)
      ((if read then 2 else 1) :: (rest ++ List.replicate e.counters.length 5 ++ e.right)) =
      (if reentryFlag e.flag e.phase then [] else doubleMarker N) ++
        symbol N a ++ symbol N b ++ state1 N (rules i read).target false ++
        symbols N (rest.map keySymbol) ++ counters N e.counters.length ++
        symbols N (e.right.map keySymbol) := by
    rw [show (if read then 2 else 1) :: (rest ++ List.replicate e.counters.length 5 ++ e.right) =
      [] ++ (if read then 2 else 1) :: (rest ++ List.replicate e.counters.length 5 ++ e.right) by rfl,
      outputs_unique_selected, restored_outputs _ _ _ _ _ marked, two_write_action _ _ _ _ _ _ _ hw]
    simp only [objectOutputs, List.flatMap_nil, List.nil_append, restoredObjects, List.flatMap_append]
    change _ ++ (restoredObjects N rest ++ restoredObjects N (List.replicate e.counters.length 5) ++
      restoredObjects N e.right) = _
    rw [restored_symbols N rest hr, restored_symbols N e.right hq]
    simp [restoredObjects, restoredObject, counters, List.flatMap_replicate, List.append_assoc]
  simp only [List.cons_append] at sweep
  rw [out] at sweep
  simpa [head, keys, List.cons_append] using sweep

/-- Physical Stage 1 tape traversal used to position a D pass. -/
theorem symbols_zero_repaired (N : ℕ) (rules : Rules) (bs : List Bool) (waiting : List Bool) :
    SafeRun (program N rules) (halt N rules) (bs.length * p N)
      ⟨Stage1.marker N false, symbols N bs ++ waiting⟩
      ⟨Stage1.marker N false, waiting ++ symbols N bs⟩ := by
  have h := stage11_fixed_many_repaired N rules (initialKeys bs) false waiting (by
    intro k hk; simp only [initialKeys, List.mem_map] at hk
    obtain ⟨b, _, rfl⟩ := hk
    cases b <;> simp)
  have eq : tapes N (initialKeys bs) = symbols N bs := by
    simp only [tapes, initialKeys, symbols, List.flatMap_map]
    rfl
  rw [eq] at h
  simpa [initialKeys] using h

/-- D sweep with an even live block physically between the two tape segments. -/
theorem interleaved_D_repaired (N k n : ℕ) (rules : Rules) (before middle after : List Bool)
    (hk : 1 ≤ k ∧ k ≤ N) (even : n % 2 = 0) :
    ∃ time, SafeRun (program N rules) (halt N rules) time
      ⟨Stage1.marker N false, doubleMarker N ++ symbols N before ++ state1 N k false ++
        symbols N middle ++ counters N n ++ symbols N after⟩
      ⟨Stage1.marker N false, symbols N before ++ state1 N k false ++ symbols N middle ++
        counters N (2*n) ++ symbols N after⟩ := by
  obtain ⟨half, hh⟩ : ∃ half, n = 2*half := ⟨n/2, by omega⟩
  subst n
  let pad := List.replicate (p N - 40) false
  have hd := repaired_D N rules (symbols N before ++ state1 N k false ++
    symbols N middle ++ counters N (2*half) ++ symbols N after)
  have hb := repaired_symbols N rules before (state1 N k false ++ symbols N middle ++
    counters N (2*half) ++ symbols N after ++ pad)
  have hs := repaired_state N k rules (symbols N middle ++ counters N (2*half) ++
    symbols N after ++ pad ++ symbols N before) hk
  have hm := repaired_symbols N rules middle (counters N (2*half) ++ symbols N after ++
    pad ++ symbols N before ++ state1 N k false)
  have hc := repaired_blocks N rules (List.replicate half CounterBlock.livePair)
    (symbols N after ++ pad ++ symbols N before ++ state1 N k false ++ symbols N middle)
  have ha := repaired_symbols N rules after (pad ++ symbols N before ++ state1 N k false ++
    symbols N middle ++ counters N (2*(2*half)))
  have hp := repaired_padding N rules (symbols N before ++ state1 N k false ++
    symbols N middle ++ counters N (2*(2*half)) ++ symbols N after)
  rw [livePair_blocks, repairedBlockOutput, livePair_blocks_count] at hc
  have all := safe_append _ _ (safe_append _ _ (safe_append _ _ (safe_append _ _
    (safe_append _ _ hd (by simpa [pad, List.append_assoc] using hb))
    (by simpa [pad, List.append_assoc] using hs)) (by simpa [pad, List.append_assoc] using hm))
    (by simpa [pad, List.append_assoc] using hc)) (by simpa [pad, List.append_assoc] using ha)
  exact ⟨_, by simpa [pad, List.append_assoc] using
    safe_append _ _ all (by simpa [pad, List.append_assoc] using hp)⟩

/-- Actual D traversal and ensuing written-symbol traversal reach fresh state-first form. -/
theorem isolated_two_full_repaired (N i : ℕ) (rules : Rules) (e : InterData)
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
      (repairedInterConfig N (rules i read).target rules
        (freshInter (rest.map keySymbol) (e.right.map keySymbol ++ [a,b]) (2 * e.counters.length))) := by
  have w := interleaved_isolated_two_repaired N i rules e read a b rest hi one lower head hr hq hw
  rw [flag] at w
  obtain ⟨t, d⟩ := interleaved_D_repaired N (rules i read).target e.counters.length rules
    [a,b] (rest.map keySymbol) (e.right.map keySymbol) ht even
  have joined := safe_append _ _ w (by simpa [symbols, List.append_assoc] using d)
  have tr := symbols_zero_repaired N rules [a,b] (state1 N (rules i read).target false ++
    symbols N (rest.map keySymbol) ++ counters N (2*e.counters.length) ++
    symbols N (e.right.map keySymbol))
  have all := safe_append _ _ joined (by simpa [symbols, List.append_assoc] using tr)
  have keys (xs : List Bool) : tapes N (initialKeys xs) = symbols N xs := by
    simp only [tapes, initialKeys, symbols, List.flatMap_map]
    rfl
  exact ⟨_, by simpa [repairedInterConfig, interConfig, freshInter, keys, mixedWords,
    counters, List.flatMap_replicate, symbols, List.flatMap_append, List.append_assoc, flag] using all⟩


theorem physical_two_slack_repaired (N i : ℕ) (rules : Rules) (d : InterData)
    (exponent : ℕ) (read a b : Bool) (tail : List ℕ)
    (hi : 1 ≤ i ∧ i ≤ N) (hn : i ≠ N) (valid : interValid d)
    (inv : PhysicalCapacityInvariant d) (mem : PhysicalFlagMemory d)
    (power : liveCount d.counters = 2 ^ exponent)
    (head : d.left = (if read then 2 else 1) :: tail)
    (slack : physicalTapeCount d < d.counters.length)
    (hw : (rules i read).write = .two a b) :
    let next := freshInter (tail.map keySymbol) (d.right.map keySymbol ++ [a,b]) d.counters.length
    (∃ time, 0 < time ∧ SafeRun (program N rules) (halt N rules) time
      (repairedInterConfig N i rules d) (repairedInterConfig N (rules i read).target rules next)) ∧
    interValid next ∧ PhysicalCapacityInvariant next ∧ PhysicalFlagMemory next ∧
      liveCount next.counters = d.counters.length ∧
      physicalTapeCount next = physicalTapeCount d + 1 := by
  dsimp only
  obtain ⟨t, e, run, one, lower, keys, restored, safe⟩ :=
    interCapacity_stage3_repaired N i rules d exponent hi hn valid inv.1 power
  obtain ⟨rest, he, hr, hq, hs, hqorder⟩ :=
    interCapacity_isolated N d e t read tail valid inv.1 head run one
  have flag := (physical_exit_flag N d e t inv mem run one).2 slack
  have write := interleaved_isolated_two_repaired N i rules e read a b rest hi one lower he hr hq hw
  rw [flag, hs, hqorder, interReentries_length N d e t run] at write
  have first := safe_append _ _ safe (by simpa [flag] using write)
  have transit := symbols_zero_repaired N rules [a,b]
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
      padding N i (reentryFlag e.flag e.phase)) + 2 * p N, ?_, ?_⟩,
    fresh.1, fresh.2.1, fresh_physical_flag _ _ _, fresh.2.2, ?_⟩
  · simp only [p, z, nwZ]; omega
  · simpa [flag, repairedInterConfig, interConfig, freshInter, keyeq, mixedWords, counters, List.flatMap_replicate,
      symbols, List.flatMap_append, List.append_assoc] using joined
  · simp [physicalTapeCount, freshInter, initialKeys, head]
    omega

/-- Full physical capacity selects D. The checked doubling traversal requires
an even physical counter block; in particular a one-counter full cut is not
covered by this theorem. -/
theorem physical_two_full_repaired (N i : ℕ) (rules : Rules) (d : InterData)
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
    (∃ time, 0 < time ∧ SafeRun (program N rules) (halt N rules) time
      (repairedInterConfig N i rules d) (repairedInterConfig N (rules i read).target rules next)) ∧
    interValid next ∧ PhysicalCapacityInvariant next ∧ PhysicalFlagMemory next ∧
      liveCount next.counters = 2 * d.counters.length ∧
      physicalTapeCount next = physicalTapeCount d + 1 := by
  dsimp only
  obtain ⟨t, e, run, one, lower, keys, restored, safe⟩ :=
    interCapacity_stage3_repaired N i rules d exponent hi hn valid inv.1 power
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
  obtain ⟨u, write⟩ := isolated_two_full_repaired N i rules e read a b rest hi one lower he hr hq hw flag ht evenE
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
  refine ⟨⟨t + interPassTime N e.left e.right e.counters e.phase + u, ?_, joined⟩,
    fresh.1, fresh.2.1, fresh_physical_flag _ _ _, fresh.2.2, ?_⟩
  · simp only [interPassTime, p, z, nwZ]; omega
  · simp [physicalTapeCount, freshInter, initialKeys, head]
    omega


theorem tape_prefix_table12_repaired (N i : ℕ) (rules : Rules) (flag : Bool)
    (pre post : List ℕ) (cs : List Bool)
    (hi : 1 ≤ i ∧ i ≤ N) (hn : i ≠ N)
    (hp : ∀ k ∈ pre, 1 ≤ k ∧ k ≤ 6)
    (hq : ∀ k ∈ post, 1 ≤ k ∧ k ≤ 6) :
    SafeRun (program N rules) (halt N rules)
      (pre.length * p N + p N + post.length * p N + mixedTime N cs +
        pre.length * p N + (p N + 10 + (post ++ mixedKeys cs false ++ pre).length * p N))
      ⟨Stage1.marker N false, tapes N pre ++ state1 N i flag ++ tapes N post ++ mixedWords N cs⟩
      ⟨Stage1.marker10 N (testPhase cs false),
        (if testPhase cs false then state3 N i flag else state2 N i flag) ++
          testObjects N (post ++ mixedKeys cs false ++ pre) (testPhase cs false)⟩ := by
  have a := stage11_fixed_many_repaired N rules pre false
    (state1 N i flag ++ tapes N post ++ mixedWords N cs) hp
  have b := stage11_state_repaired N i rules flag false
    (tapes N post ++ mixedWords N cs ++ tapes N pre) hi hn
  have c := stage11_fixed_many_repaired N rules post false
    (mixedWords N cs ++ tapes N pre ++ state1prime N i flag) hq
  have d := stage11_mixed_repaired N rules cs false
    (tapes N pre ++ state1prime N i flag ++ tapes N post)
  have e := stage11_fixed_many_repaired N rules pre (mixedPhase cs false)
    (state1prime N i flag ++ tapes N post ++ tapes N (mixedKeys cs false)) hp
  have ab := safe_append _ _ a (by simpa [List.append_assoc] using b)
  have abc := safe_append _ _ ab (by simpa [List.append_assoc] using c)
  have abcd := safe_append _ _ abc (by simpa [List.append_assoc] using d)
  have abcde := safe_append _ _ abcd (by simpa [List.append_assoc] using e)
  have hv : ∀ k ∈ post ++ mixedKeys cs false ++ pre, 1 ≤ k ∧ k ≤ 6 := by
    intro k hk
    simp only [List.mem_append] at hk
    rcases hk with (hk | hk) | hk
    · exact hq k hk
    · exact mixedKeys_valid cs false k hk
    · exact hp k hk
  have f := stage12_sweep_repaired N i rules flag (mixedPhase cs false)
    (post ++ mixedKeys cs false ++ pre) hi hn hv
  have all := safe_append _ _ abcde (by
    simpa [tapes, List.flatMap_append, List.append_assoc] using f)
  simpa [testPhase, tapes, List.flatMap_append, List.append_assoc] using all

/-- With even live count this pass really enters Stage 2 and performs its
whole sweep, with exact residual counter words and marker. -/
theorem tape_prefix_even_repaired (N i : ℕ) (rules : Rules) (flag : Bool)
    (pre post : List ℕ) (cs : List Bool)
    (hi : 1 ≤ i ∧ i ≤ N) (hn : i ≠ N)
    (hp : ∀ k ∈ pre, 1 ≤ k ∧ k ≤ 6)
    (hq : ∀ k ∈ post, 1 ≤ k ∧ k ≤ 6)
    (he : liveCount cs % 2 = 0) :
    SafeRun (program N rules) (halt N rules)
      (pre.length * p N + p N + post.length * p N + mixedTime N cs +
        pre.length * p N + (p N + 10 + (post ++ mixedKeys cs false ++ pre).length * p N) +
        (p N + 10 + totalSize N (post ++ mixedKeys cs false ++ pre) + (p N - 20)))
      ⟨Stage1.marker N false, tapes N pre ++ state1 N i flag ++ tapes N post ++ mixedWords N cs⟩
      ⟨Stage1.marker N (endPhase (post ++ pre) false),
        state1 N i flag ++ outputs N post false ++ mixedWords N (nextCounters cs false) ++
          outputs N pre (endPhase post false)⟩ := by
  have hv : ∀ k ∈ post ++ mixedKeys cs false ++ pre, 1 ≤ k ∧ k ≤ 6 := by
    intro k hk
    simp only [List.mem_append] at hk
    rcases hk with (hk | hk) | hk
    · exact hq k hk
    · exact mixedKeys_valid cs false k hk
    · exact hp k hk
  have h1 := tape_prefix_table12_repaired N i rules flag pre post cs hi hn hp hq
  simp only [testPhase_parity, he, ↓reduceIte] at h1
  have h2 := stage21_sweep_repaired N i rules flag (post ++ mixedKeys cs false ++ pre) hi hv
  have all := safe_append _ _ h1 h2
  simpa [outputs_append, endPhase_append, (restore_mixed N cs false (endPhase post false)).1,
    (restore_mixed N cs false (endPhase post false)).2, List.append_assoc] using all

/-- Literal tape-prefix first pass, with all data needed by the continuation. -/
theorem tape_prefix_handoff_repaired (N i n exponent : ℕ) (rules : Rules)
    (pre : List Bool) (read : Bool) (tail : List Bool)
    (hi : 1 ≤ i ∧ i ≤ N) (hn : i ≠ N)
    (lo : (read :: tail).length + pre.length ≤ n)
    (upper : n < 2 * ((read :: tail).length + pre.length))
    (power : n = 2 ^ exponent) (even : n % 2 = 0) :
    let d := interAdvance (freshInter (read :: tail) pre n)
    (∃ t, SafeRun (program N rules) (halt N rules) t
      ⟨Stage1.marker N false, symbols N pre ++ state1 N i false ++
        symbols N (read :: tail) ++ counters N n⟩ (repairedInterConfig N i rules d)) ∧
    interValid d ∧ PhysicalCapacityInvariant d ∧ PhysicalFlagMemory d ∧
    (∃ k, liveCount d.counters = 2 ^ k) ∧
    d.left = (if read then 2 else 1) :: markedKeys (initialKeys tail) true ∧
    (markedKeys (initialKeys tail) true).map keySymbol = tail ∧
    d.right.map keySymbol = pre ∧ d.counters.length = n ∧
    physicalTapeCount d = (read :: tail).length + pre.length := by
  dsimp only
  let d := freshInter (read :: tail) pre n
  have pos : 0 < n := by rw [power]; positivity
  have fresh := fresh_physical_capacity (read :: tail) pre n pos lo upper ⟨exponent, power⟩
  have ev : liveCount d.counters % 2 = 0 := by simpa [d, freshInter, liveCount] using even
  have adv := physicalCapacity_step d fresh.2.1 ev
  have mem := physicalFlagMemory_step d fresh.2.1 (fresh_physical_flag _ _ _) ev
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
  have hfirst := tape_prefix_even_repaired N i rules false (initialKeys pre)
    (initialKeys (read :: tail)) (List.replicate n true) hi hn
    (by intro k hk; have := hp k hk; omega)
    (by intro k hk; have := hq k hk; omega) (by simpa [liveCount] using even)
  simp only [outputs_markedKeys N _ false hq,
    outputs_markedKeys N _ (endPhase (initialKeys (read :: tail)) false) hp] at hfirst
  have hk : (if read then 2 else 1) = 1 ∨ (if read then 2 else 1) = 2 := by cases read <;> simp
  have head : (interAdvance d).left = (if read then 2 else 1) ::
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
      (repairedInterConfig N i rules (interAdvance d)) := by
    refine ⟨(initialKeys pre).length * p N + p N +
      (initialKeys (read :: tail)).length * p N + mixedTime N (List.replicate n true) +
      (initialKeys pre).length * p N +
      (p N + 10 + (initialKeys (read :: tail) ++ mixedKeys (List.replicate n true) false ++
        initialKeys pre).length * p N) +
      (p N + 10 + totalSize N (initialKeys (read :: tail) ++
        mixedKeys (List.replicate n true) false ++ initialKeys pre) + (p N - 20)), ?_⟩
    simpa [d, repairedInterConfig, interConfig, interAdvance, freshInter, reentryFlag, keyeq, mixedWords, counters,
      List.flatMap_replicate, List.append_assoc] using hfirst

  have tape : physicalTapeCount (interAdvance d) = (read :: tail).length + pre.length := by
    rw [(interAdvance_physical d).1]
    simp [d, physicalTapeCount, freshInter, initialKeys]
  exact ⟨first, vadv, adv, mem, padv, head, stail, spre, clen, tape⟩


theorem interleaved_isolated_one_repaired (N i : ℕ) (rules : Rules) (e : InterData)
    (read written : Bool) (rest : List ℕ)
    (hi : 1 ≤ i ∧ i ≤ N) (one : liveCount e.counters = 1) (lower : e.phase = false)
    (head : e.left = (if read then 2 else 1) :: rest)
    (hr : ∀ k ∈ rest, 3 ≤ k ∧ k ≤ 4) (hq : ∀ k ∈ e.right, 3 ≤ k ∧ k ≤ 4)
    (hw : (rules i read).write = .one written) :
    SafeRun (program N rules) (halt N rules)
      (stateLen N i (reentryFlag e.flag e.phase) +
        (e.left ++ mixedKeys e.counters e.phase ++ e.right).length * p N +
        padding N i (reentryFlag e.flag e.phase))
      ⟨Stage1.marker10 N true, state3 N i (reentryFlag e.flag e.phase) ++
        testObjects N (e.left ++ mixedKeys e.counters e.phase ++ e.right) true⟩
      ⟨Stage1.marker N false, symbol N written ++ state1 N (rules i read).target false ++
        symbols N (rest.map keySymbol) ++ counters N e.counters.length ++
        symbols N (e.right.map keySymbol)⟩ := by
  have keys : mixedKeys e.counters e.phase = List.replicate e.counters.length 5 := by
    rw [lower]; exact mixedKeys_one_lower _ (by omega)
  have valid : ∀ k ∈ e.left ++ mixedKeys e.counters e.phase ++ e.right, 1 ≤ k ∧ k ≤ 6 := by
    rw [head, keys]
    intro k hk
    simp only [List.mem_append, List.mem_cons, List.mem_replicate] at hk
    rcases hk with ((h | h) | h) | h
    · cases read <;> simp_all
    · have := hr k h; omega
    · omega
    · have := hq k h; omega
  have sweep := stage31_sweep_repaired N i rules (reentryFlag e.flag e.phase)
    (e.left ++ mixedKeys e.counters e.phase ++ e.right) hi valid
  rw [head, keys] at sweep
  have marked : ∀ k ∈ rest ++ List.replicate e.counters.length 5 ++ e.right, 3 ≤ k ∧ k ≤ 6 := by
    intro k hk
    simp only [List.mem_append, List.mem_replicate] at hk
    rcases hk with (h | h) | h
    · have := hr k h; omega
    · omega
    · have := hq k h; omega
  have out : objectOutputs N rules i (reentryFlag e.flag e.phase)
      ((if read then 2 else 1) :: (rest ++ List.replicate e.counters.length 5 ++ e.right)) =
      symbol N written ++ state1 N (rules i read).target false ++
        symbols N (rest.map keySymbol) ++ counters N e.counters.length ++ symbols N (e.right.map keySymbol) := by
    rw [show (if read then 2 else 1) :: (rest ++ List.replicate e.counters.length 5 ++ e.right) =
      [] ++ (if read then 2 else 1) :: (rest ++ List.replicate e.counters.length 5 ++ e.right) by rfl,
      outputs_unique_selected, restored_outputs _ _ _ _ _ marked, one_write_action _ _ _ _ _ _ hw]
    simp only [objectOutputs, List.flatMap_nil, List.nil_append, restoredObjects, List.flatMap_append]
    change _ ++ (restoredObjects N rest ++ restoredObjects N (List.replicate e.counters.length 5) ++
      restoredObjects N e.right) = _
    rw [restored_symbols N rest hr, restored_symbols N e.right hq]
    simp [restoredObjects, restoredObject, counters, List.flatMap_replicate, List.append_assoc]
  have out' := out
  simp only [List.cons_append] at sweep
  rw [out'] at sweep
  simpa [head, keys, List.cons_append] using sweep


theorem interCapacity_one_repaired (N i : ℕ) (rules : Rules) (d : InterData)
    (exponent : ℕ) (read written : Bool) (tail : List ℕ)
    (hi : 1 ≤ i ∧ i ≤ N) (hn : i ≠ N) (valid : interValid d)
    (inv : InterCapacityInvariant d) (power : liveCount d.counters = 2 ^ exponent)
    (head : d.left = (if read then 2 else 1) :: tail)
    (hw : (rules i read).write = .one written) :
    ∃ t e rest, InterReentries N d t e ∧ liveCount e.counters = 1 ∧ e.phase = false ∧
      e.left = (if read then 2 else 1) :: rest ∧
      (∀ k ∈ rest, 3 ≤ k ∧ k ≤ 4) ∧ (∀ k ∈ e.right, 3 ≤ k ∧ k ≤ 4) ∧
      SafeRun (program N rules) (halt N rules)
        ((t + interPassTime N e.left e.right e.counters e.phase) +
          (stateLen N i (reentryFlag e.flag e.phase) +
            (e.left ++ mixedKeys e.counters e.phase ++ e.right).length * p N +
            padding N i (reentryFlag e.flag e.phase)))
        (repairedInterConfig N i rules d)
        ⟨Stage1.marker N false, symbol N written ++ state1 N (rules i read).target false ++
          symbols N (tail.map keySymbol) ++ counters N d.counters.length ++
          symbols N (d.right.map keySymbol)⟩ := by
  obtain ⟨t, e, run, one, lower, keys, restored, safe⟩ :=
    interCapacity_stage3_repaired N i rules d exponent hi hn valid inv power
  obtain ⟨rest, he, hr, hq, hs, hqorder⟩ :=
    interCapacity_isolated N d e t read tail valid inv head run one
  have write := interleaved_isolated_one_repaired N i rules e read written rest hi one lower he hr hq hw
  rw [hs, hqorder, interReentries_length N d e t run] at write
  exact ⟨t, e, rest, run, one, lower, he, hr, hq, safe_append _ _ safe write⟩


theorem physical_one_repaired (N i : ℕ) (rules : Rules) (d : InterData)
    (exponent : ℕ) (read written : Bool) (tail : List ℕ)
    (hi : 1 ≤ i ∧ i ≤ N) (hn : i ≠ N) (valid : interValid d)
    (inv : PhysicalCapacityInvariant d) (power : liveCount d.counters = 2 ^ exponent)
    (head : d.left = (if read then 2 else 1) :: tail)
    (hw : (rules i read).write = .one written) :
    let next := freshInter (tail.map keySymbol) (d.right.map keySymbol ++ [written]) d.counters.length
    (∃ time, 0 < time ∧ SafeRun (program N rules) (halt N rules) time
      (repairedInterConfig N i rules d) (repairedInterConfig N (rules i read).target rules next)) ∧
    interValid next ∧ PhysicalCapacityInvariant next ∧
      liveCount next.counters = d.counters.length ∧
      physicalTapeCount next = physicalTapeCount d := by
  dsimp only
  obtain ⟨t, e, rest, run, one, lower, he, hr, hq, write⟩ :=
    interCapacity_one_repaired N i rules d exponent read written tail hi hn valid inv.1 power head hw
  have transit := symbols_zero_repaired N rules [written]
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
      padding N i (reentryFlag e.flag e.phase)) + p N, ?_, ?_⟩, fresh.1, fresh.2.1, fresh.2.2, ?_⟩
  · simp only [p, z, nwZ]; omega
  · simpa [repairedInterConfig, interConfig, freshInter, keys, mixedWords, counters, List.flatMap_replicate,
      symbols, List.flatMap_append, List.append_assoc] using joined
  · simp [physicalTapeCount, freshInter, initialKeys, head]
    omega


theorem interleaved_right_one_repaired (N i : ℕ) (rules : Rules) (e : InterData)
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
  have sweep := stage31_sweep_repaired N i rules (reentryFlag e.flag e.phase)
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
theorem physical_right_one_repaired (N i : ℕ) (rules : Rules) (d : InterData)
    (exponent : ℕ) (read written : Bool) (tail : List ℕ)
    (hi : 1 ≤ i ∧ i ≤ N) (hn : i ≠ N) (valid : interValid d)
    (inv : PhysicalCapacityInvariant d) (power : liveCount d.counters = 2 ^ exponent)
    (left : d.left = []) (head : d.right = (if read then 2 else 1) :: tail)
    (hw : (rules i read).write = .one written) :
    ∃ time, 0 < time ∧ SafeRun (program N rules) (halt N rules) time (repairedInterConfig N i rules d)
      ⟨Stage1.marker N false, counters N d.counters.length ++ symbol N written ++
        state1 N (rules i read).target false ++ symbols N (tail.map keySymbol)⟩ := by
  obtain ⟨t, e, run, one, lower, keys, restored, safe⟩ :=
    interCapacity_stage3_repaired N i rules d exponent hi hn valid inv.1 power
  obtain ⟨le, rest, he, hr, hs⟩ :=
    interCapacity_right_isolated N d e t read tail valid inv.1 left head run one
  have write := interleaved_right_one_repaired N i rules e read written rest hi one lower le he hr hw
  rw [hs, interReentries_length N d e t run] at write
  refine ⟨_, ?_, safe_append _ _ safe write⟩
  simp only [interPassTime, p, z, nwZ]
  omega


theorem physical_right_slack_repaired (N i : ℕ) (rules : Rules) (d : InterData)
    (exponent : ℕ) (read a b : Bool) (tail : List ℕ)
    (hi : 1 ≤ i ∧ i ≤ N) (hn : i ≠ N) (valid : interValid d)
    (inv : PhysicalCapacityInvariant d) (mem : PhysicalFlagMemory d)
    (power : liveCount d.counters = 2 ^ exponent)
    (left : d.left = []) (head : d.right = (if read then 2 else 1) :: tail)
    (slack : physicalTapeCount d < d.counters.length)
    (hw : (rules i read).write = .two a b) :
    ∃ time, 0 < time ∧ SafeRun (program N rules) (halt N rules) time (repairedInterConfig N i rules d)
      ⟨Stage1.marker N false, counters N d.counters.length ++ symbols N [a,b] ++
        state1 N (rules i read).target false ++ symbols N (tail.map keySymbol)⟩ := by
  obtain ⟨t, e, run, one, lower, keys, restored, safe⟩ :=
    interCapacity_stage3_repaired N i rules d exponent hi hn valid inv.1 power
  obtain ⟨le, rest, he, hr, hs⟩ :=
    interCapacity_right_isolated N d e t read tail valid inv.1 left head run one
  have flag := (physical_exit_flag N d e t inv mem run one).2 slack
  have write := interleaved_right_two_repaired N i rules e read a b rest hi one lower le he hr hw
  rw [flag, hs, interReentries_length N d e t run] at write
  have joined := safe_append _ _ safe (by simpa [flag] using write)
  refine ⟨_, ?_, by simpa [flag, symbols, List.append_assoc] using joined⟩
  simp only [interPassTime, p, z, nwZ]
  omega


theorem even_counter_prefix_table12_repaired (N i : ℕ) (rules : Rules) (flag : Bool)
    (pre post : List ℕ) (front back : List Bool)
    (hi : 1 ≤ i ∧ i ≤ N) (hn : i ≠ N)
    (hp : ∀ k ∈ pre, 1 ≤ k ∧ k ≤ 6)
    (hq : ∀ k ∈ post, 1 ≤ k ∧ k ≤ 6)
    (he : liveCount front % 2 = 0) :
    SafeRun (program N rules) (halt N rules)
      (mixedTime N front + pre.length * p N + p N + post.length * p N +
        mixedTime N back + (mixedKeys front false).length * p N + pre.length * p N +
        (p N + 10 + (post ++ mixedKeys back false ++ mixedKeys front false ++ pre).length * p N))
      ⟨Stage1.marker N false,
        mixedWords N front ++ tapes N pre ++ state1 N i flag ++ tapes N post ++ mixedWords N back⟩
      ⟨Stage1.marker10 N (testPhase back false),
        (if testPhase back false then state3 N i flag else state2 N i flag) ++
          testObjects N (post ++ mixedKeys back false ++ mixedKeys front false ++ pre)
            (testPhase back false)⟩ := by
  have ph : mixedPhase front false = false := by simp [mixedPhase_parity, he]
  have a := stage11_mixed_repaired N rules front false
    (tapes N pre ++ state1 N i flag ++ tapes N post ++ mixedWords N back)
  rw [ph] at a
  have b := stage11_fixed_many_repaired N rules pre false
    (state1 N i flag ++ tapes N post ++ mixedWords N back ++ tapes N (mixedKeys front false)) hp
  have c := stage11_state_repaired N i rules flag false
    (tapes N post ++ mixedWords N back ++ tapes N (mixedKeys front false) ++ tapes N pre) hi hn
  have d := stage11_fixed_many_repaired N rules post false
    (mixedWords N back ++ tapes N (mixedKeys front false) ++ tapes N pre ++ state1prime N i flag) hq
  have e := stage11_mixed_repaired N rules back false
    (tapes N (mixedKeys front false) ++ tapes N pre ++ state1prime N i flag ++ tapes N post)
  have f := stage11_fixed_many_repaired N rules (mixedKeys front false) (mixedPhase back false)
    (tapes N pre ++ state1prime N i flag ++ tapes N post ++ tapes N (mixedKeys back false))
    (mixedKeys_valid front false)
  have g := stage11_fixed_many_repaired N rules pre (mixedPhase back false)
    (state1prime N i flag ++ tapes N post ++ tapes N (mixedKeys back false) ++
      tapes N (mixedKeys front false)) hp
  have ab := safe_append _ _ a (by simpa [List.append_assoc] using b)
  have abc := safe_append _ _ ab (by simpa [List.append_assoc] using c)
  have abcd := safe_append _ _ abc (by simpa [List.append_assoc] using d)
  have abcde := safe_append _ _ abcd (by simpa [List.append_assoc] using e)
  have abcdef := safe_append _ _ abcde (by simpa [List.append_assoc] using f)
  have abcdefg := safe_append _ _ abcdef (by simpa [List.append_assoc] using g)
  have hv : ∀ k ∈ post ++ mixedKeys back false ++ mixedKeys front false ++ pre,
      1 ≤ k ∧ k ≤ 6 := by
    intro k hk
    simp only [List.mem_append] at hk
    rcases hk with ((hk | hk) | hk) | hk
    · exact hq k hk
    · exact mixedKeys_valid back false k hk
    · exact mixedKeys_valid front false k hk
    · exact hp k hk
  have h := stage12_sweep_repaired N i rules flag (mixedPhase back false)
    (post ++ mixedKeys back false ++ mixedKeys front false ++ pre) hi hn hv
  have all := safe_append _ _ abcdefg (by
    simpa [tapes, List.flatMap_append, List.append_assoc] using h)
  simpa [testPhase, tapes, List.flatMap_append, List.append_assoc] using all

/-- Stage 2 re-entry from the even/even case, including both counter blocks. -/
theorem even_counter_prefix_iteration_repaired (N i : ℕ) (rules : Rules) (flag : Bool)
    (pre post : List ℕ) (front back : List Bool)
    (hi : 1 ≤ i ∧ i ≤ N) (hn : i ≠ N)
    (hp : ∀ k ∈ pre, 1 ≤ k ∧ k ≤ 6)
    (hq : ∀ k ∈ post, 1 ≤ k ∧ k ≤ 6)
    (hf : liveCount front % 2 = 0) (hb : liveCount back % 2 = 0) :
    SafeRun (program N rules) (halt N rules)
      (mixedTime N front + pre.length * p N + p N + post.length * p N +
        mixedTime N back + (mixedKeys front false).length * p N + pre.length * p N +
        (p N + 10 + (post ++ mixedKeys back false ++ mixedKeys front false ++ pre).length * p N) +
        (p N + 10 + totalSize N (post ++ mixedKeys back false ++ mixedKeys front false ++ pre) + (p N - 20)))
      ⟨Stage1.marker N false,
        mixedWords N front ++ tapes N pre ++ state1 N i flag ++ tapes N post ++ mixedWords N back⟩
      ⟨Stage1.marker N (endPhase (post ++ pre) false),
        state1 N i flag ++ outputs N post false ++ mixedWords N (nextCounters back false) ++
          mixedWords N (nextCounters front false) ++ outputs N pre (endPhase post false)⟩ := by
  have hv : ∀ k ∈ post ++ mixedKeys back false ++ mixedKeys front false ++ pre,
      1 ≤ k ∧ k ≤ 6 := by
    intro k hk
    simp only [List.mem_append] at hk
    rcases hk with ((hk | hk) | hk) | hk
    · exact hq k hk
    · exact mixedKeys_valid back false k hk
    · exact mixedKeys_valid front false k hk
    · exact hp k hk
  have h1 := even_counter_prefix_table12_repaired N i rules flag pre post front back hi hn hp hq hf
  simp only [testPhase_parity, hb, ↓reduceIte] at h1
  have h2 := stage21_sweep_repaired N i rules flag
    (post ++ mixedKeys back false ++ mixedKeys front false ++ pre) hi hv
  have all := safe_append _ _ h1 h2
  simpa [outputs_append, endPhase_append,
    (restore_mixed N back false (endPhase post false)).1,
    (restore_mixed N back false (endPhase post false)).2,
    (restore_mixed N front false (endPhase post false)).1,
    (restore_mixed N front false (endPhase post false)).2, List.append_assoc] using all


theorem split_fresh_first_repaired (N i front back : ℕ) (rules : Rules)
    (pre post : List Bool) (hi : 1 ≤ i ∧ i ≤ N) (hn : i ≠ N)
    (hf : front % 2 = 0) (hb : back % 2 = 0) :
    ∃ t, SafeRun (program N rules) (halt N rules) t
      ⟨Stage1.marker N false, counters N front ++ symbols N pre ++ state1 N i false ++
        symbols N post ++ counters N back⟩
      (repairedInterConfig N i rules (interAdvance (freshInter post pre (back + front)))) := by
  have valid (xs : List Bool) : ∀ k ∈ initialKeys xs, 1 ≤ k ∧ k ≤ 4 := by
    intro k hk
    simp only [initialKeys, List.mem_map] at hk
    obtain ⟨b, _, rfl⟩ := hk
    cases b <;> simp
  have hp := valid pre
  have hq := valid post
  have f := even_counter_prefix_iteration_repaired N i rules false (initialKeys pre) (initialKeys post)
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
  simpa [repairedInterConfig, interConfig, interAdvance, freshInter, reentryFlag, split, keys, mixedWords,
    counters, List.flatMap_replicate, List.flatMap_append, List.append_assoc] using f

/-- All hypotheses for the later loop are inherited from the real split pass,
including flag memory and the head at the beginning of the post-state tape. -/
theorem split_fresh_handoff_repaired (N i front back exponent : ℕ) (rules : Rules)
    (pre : List Bool) (read : Bool) (tail : List Bool)
    (hi : 1 ≤ i ∧ i ≤ N) (hn : i ≠ N)
    (hf : front % 2 = 0) (hb : back % 2 = 0)
    (lo : (read :: tail).length + pre.length ≤ back + front)
    (upper : back + front < 2 * ((read :: tail).length + pre.length))
    (power : back + front = 2 ^ exponent) :
    let d := interAdvance (freshInter (read :: tail) pre (back + front))
    (∃ t, SafeRun (program N rules) (halt N rules) t
      ⟨Stage1.marker N false, counters N front ++ symbols N pre ++ state1 N i false ++
        symbols N (read :: tail) ++ counters N back⟩ (repairedInterConfig N i rules d)) ∧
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
  exact ⟨split_fresh_first_repaired N i front back rules pre (read :: tail) hi hn hf hb,
    interAdvance_valid base fresh.1, adv, mem, padv, head, htail, hpre, len, tape⟩

end Pcp5Lean.Simulation.DoublingRepair
