import Pcp5Lean.Stage32Loop

/-! A four-state halting one-cell machine and its literal cyclic trace. -/

namespace Pcp5Lean.Simulation.Stage32
open Pcp5Lean.Simulation Pcp5Lean.Simulation.Stage1 Pcp5Lean.Simulation.Stage2 Pcp5Lean.Simulation.Stage3

/-- Four-state machine: write a, advance q₁→q₂→q₃→q₄, and complete the table. -/
def haltingRules : Rules := fun i _ => ⟨.one false, if i = 1 then 2 else if i = 2 then 3 else 4⟩

def clockA (N : ℕ) : List Bool := symbol N false
def clockS (N i : ℕ) : List Bool := state1 N i false
def clockC (N : ℕ) : List Bool := mu N

/-- Genuine equation (3) initialization, with one a and the least capacity one,
through the first ordinary write in the combined program. -/
theorem halting_first_write (N : ℕ) (hN : 4 ≤ N) :
    ∃ t, SafeRun (program N haltingRules) (halt N haltingRules) t
      ⟨Stage1.marker N false, clockS N 1 ++ clockA N ++ clockC N⟩
      ⟨Stage1.marker N false, clockA N ++ clockS N 2 ++ clockC N⟩ := by
  have a := transport_state1 N 1 haltingRules false false (clockA N ++ clockC N) (by omega) (by omega)
  have b := transport_fixed N 1 haltingRules false (clockC N ++ state1prime N 1 false) (by omega)
  have c := transport_mu N haltingRules false (state1prime N 1 false ++ clockA N)
  have d := transport_state1prime N 1 haltingRules false true (clockA N ++ tape N 5) (by omega) (by omega)
  have e := transport_test_fixed N 1 haltingRules true (tape N 5 ++ state3 N 1 false) (by omega)
  have f := transport_test_fixed N 5 haltingRules true (state3 N 1 false ++ clockA N) (by omega)
  have g := table31_sweep_extended N 1 haltingRules false [1,5] (by omega) (by simp)
  have ab := safe_append _ _ a (by simpa [clockA,clockS,clockC,symbol,List.append_assoc] using b)
  have abc := safe_append _ _ ab (by simpa [clockA,clockS,clockC,symbol,List.append_assoc] using c)
  have abcd := safe_append _ _ abc (by simpa [clockA,clockS,clockC,symbol,List.append_assoc] using d)
  have abcde := safe_append _ _ abcd (by simpa [clockA,clockS,clockC,symbol,testObject,List.append_assoc] using e)
  have abcdef := safe_append _ _ abcde (by simpa [clockA,clockS,clockC,symbol,testObject,List.append_assoc] using f)
  have all := safe_append _ _ abcdef (by simpa [clockA,clockS,clockC,symbol,testObjects,testObject,
    tapes,List.append_assoc] using g)
  exact ⟨_, by simpa [clockA,clockS,clockC,symbol,objectOutputs,objectOutput,action,haltingRules,writeWord,
    List.append_assoc] using all⟩

/-- The next complete Stage 1 and test, starting with the written cell before the state. -/
theorem halting_second_entry (N : ℕ) (hN : 4 ≤ N) :
    ∃ t, SafeRun (program N haltingRules) (halt N haltingRules) t
      ⟨Stage1.marker N false, clockA N ++ clockS N 2 ++ clockC N⟩
      ⟨Stage1.marker10 N true, state3 N 2 false ++ tape N 5 ++ clockA N⟩ := by
  have a := transport_fixed N 1 haltingRules false (clockS N 2 ++ clockC N) (by omega)
  have b := transport_state1 N 2 haltingRules false false (clockC N ++ clockA N) (by omega) (by omega)
  have c := transport_mu N haltingRules false (clockA N ++ state1prime N 2 false)
  have d := transport_fixed N 1 haltingRules true (state1prime N 2 false ++ tape N 5) (by omega)
  have e := transport_state1prime N 2 haltingRules false true (tape N 5 ++ clockA N) (by omega) (by omega)
  have f := transport_test_fixed N 5 haltingRules true (clockA N ++ state3 N 2 false) (by omega)
  have g := transport_test_fixed N 1 haltingRules true (state3 N 2 false ++ tape N 5) (by omega)
  have ab := safe_append _ _ a (by simpa [clockA, clockS, clockC, symbol, List.append_assoc] using b)
  have abc := safe_append _ _ ab (by simpa [clockA, clockS, clockC, symbol, List.append_assoc] using c)
  have abcd := safe_append _ _ abc (by simpa [clockA, clockS, clockC, symbol, List.append_assoc] using d)
  have abcde := safe_append _ _ abcd (by simpa [clockA, clockS, clockC, symbol, List.append_assoc] using e)
  have abcdef := safe_append _ _ abcde (by simpa [clockA, clockS, clockC, symbol, testObject, List.append_assoc] using f)
  have all := safe_append _ _ abcdef (by simpa [clockA, clockS, clockC, symbol, testObject, List.append_assoc] using g)
  exact ⟨_, by simpa [clockA, clockS, clockC, symbol, testObject, List.append_assoc] using all⟩

/-- The next actual write leaves the short counter at the front, ahead of the state. -/
theorem halting_second_write (N : ℕ) (hN : 4 ≤ N) :
    ∃ t, SafeRun (program N haltingRules) (halt N haltingRules) t
      ⟨Stage1.marker10 N true, state3 N 2 false ++ tape N 5 ++ clockA N⟩
      ⟨Stage1.marker N false, clockC N ++ clockA N ++ clockS N 3⟩ := by
  have h := table31_sweep_extended N 2 haltingRules false [5,1] (by omega) (by simp)
  refine ⟨stateLen N 2 false + [5,1].length * p N + padding N 2 false, ?_⟩
  simpa [testObjects, testObject, tapes, objectOutputs, objectOutput, action,
    haltingRules, writeWord, clockA, clockS, clockC, symbol, List.append_assoc] using h

/-- Starting at the next boundary, the leading short counter is consumed before
    the state. The test takes Stage 2, despite the one-cell tape. -/
theorem halting_third_enters_stage2 (N : ℕ) (hN : 4 ≤ N) :
    ∃ t, SafeRun (program N haltingRules) (halt N haltingRules) t
      ⟨Stage1.marker N false, clockC N ++ clockA N ++ clockS N 3⟩
      ⟨Stage1.marker10 N false, state2 N 3 true ++ tape N 5 ++ tapePrime N 1⟩ := by
  have a := transport_mu N haltingRules false (clockA N ++ clockS N 3)
  have b := transport_fixed N 1 haltingRules true (clockS N 3 ++ tape N 5) (by omega)
  have c := transport_state1 N 3 haltingRules false true (tape N 5 ++ clockA N) (by omega) (by omega)
  have d := transport_fixed N 5 haltingRules true (clockA N ++ List.replicate (z N) false ++ state1prime N 3 true) (by omega)
  have e := transport_fixed N 1 haltingRules true (List.replicate (z N) false ++ state1prime N 3 true ++ tape N 5) (by omega)
  have f := extended_consume_half_zeros N haltingRules true (state1prime N 3 true ++ tape N 5 ++ clockA N)
  have g := transport_state1prime N 3 haltingRules true false (tape N 5 ++ clockA N) (by omega) (by omega)
  have h := transport_test_fixed N 5 haltingRules false (clockA N ++ state2 N 3 true) (by omega)
  have j := transport_test_fixed N 1 haltingRules false (state2 N 3 true ++ tape N 5) (by omega)
  have ab := safe_append _ _ a (by simpa [clockA,clockS,clockC,symbol,List.append_assoc] using b)
  have abc := safe_append _ _ ab (by simpa [clockA,clockS,clockC,symbol,List.append_assoc] using c)
  have abcd := safe_append _ _ abc (by simpa [clockA,clockS,clockC,symbol,List.append_assoc] using d)
  have abcde := safe_append _ _ abcd (by simpa [clockA,clockS,clockC,symbol,List.append_assoc] using e)
  have abcdef := safe_append _ _ abcde (by simpa [clockA,clockS,clockC,symbol,List.append_assoc] using f)
  have abcdefg := safe_append _ _ abcdef (by simpa [clockA,clockS,clockC,symbol,List.append_assoc] using g)
  have abcdefgh := safe_append _ _ abcdefg (by simpa [clockA,clockS,clockC,symbol,testObject,List.append_assoc] using h)
  have all := safe_append _ _ abcdefgh (by simpa [clockA,clockS,clockC,symbol,testObject,List.append_assoc] using j)
  exact ⟨_, by simpa [clockA,clockS,clockC,symbol,testObject,List.append_assoc] using all⟩

/-- An exact Stage 2 sweep, with the inert counter before the tape. -/
theorem halting_third_stage2_return (N : ℕ) (hN : 4 ≤ N) :
    ∃ t, SafeRun (program N haltingRules) (halt N haltingRules) t
      ⟨Stage1.marker10 N false, state2 N 3 true ++ tape N 5 ++ tapePrime N 1⟩
      ⟨Stage1.marker N true, state1 N 3 true ++ tape N 5 ++ clockA N⟩ := by
  have h := extended_table21_sweep N 3 haltingRules true [5,1] (by omega) (by simp)
  exact ⟨_, by simpa [testObjects,testObject, outputs,objectOut, endPhase,next, clockA,symbol,
    List.append_assoc] using h⟩

/-- The malformed boundary is a genuine nonhalting Stage 1/2 loop: it has no
    live counter and returns to the identical physical queue and upper marker. -/
theorem halting_inert_counter_cycle (N : ℕ) (hN : 4 ≤ N) :
    ∃ t, 0 < t ∧ SafeRun (program N haltingRules) (halt N haltingRules) t
      ⟨Stage1.marker N true, state1 N 3 true ++ tape N 5 ++ clockA N⟩
      ⟨Stage1.marker N true, state1 N 3 true ++ tape N 5 ++ clockA N⟩ := by
  have a := extended_mixed_table12 N 3 haltingRules true true [5,1] [] (by omega) (by omega) (by simp)
  have a' : SafeRun (program N haltingRules) (halt N haltingRules)
      (p N + [5,1].length * p N + mixedTime N [] + prefixTime N true +
        (p N + 10 + ([5,1] ++ mixedKeys [] true).length * p N))
      ⟨Stage1.marker N true, state1 N 3 true ++ tape N 5 ++ clockA N⟩
      ⟨Stage1.marker10 N false, state2 N 3 true ++ tape N 5 ++ tapePrime N 1⟩ := by
    simpa [mixedWords,mixedKeys,testPhase,mixedPhase,prefixTime,tapes,testObjects,testObject,
      clockA,symbol,reentryFlag,List.append_assoc] using a
  obtain ⟨t, b'⟩ := halting_third_stage2_return N hN
  have all := safe_append _ _ a' b'
  refine ⟨_, ?_, all⟩
  simp [p,z,nwZ,mixedTime,prefixTime]

/-- One globally reachable counterexample, including both real write boundaries,
    the erroneous Stage 2 entry, and the actual positive loop. -/
theorem halting_reachable_inert_counter_cycle (N : ℕ) (hN : 4 ≤ N) :
    initialCapacity [false] = 1 ∧
    ∃ a b c d e loop, 0 < loop ∧
      SafeRun (program N haltingRules) (halt N haltingRules) a
        ⟨Stage1.marker N false, clockS N 1 ++ clockA N ++ clockC N⟩
        ⟨Stage1.marker N false, clockA N ++ clockS N 2 ++ clockC N⟩ ∧
      SafeRun (program N haltingRules) (halt N haltingRules) b
        ⟨Stage1.marker N false, clockA N ++ clockS N 2 ++ clockC N⟩
        ⟨Stage1.marker10 N true, state3 N 2 false ++ tape N 5 ++ clockA N⟩ ∧
      SafeRun (program N haltingRules) (halt N haltingRules) c
        ⟨Stage1.marker10 N true, state3 N 2 false ++ tape N 5 ++ clockA N⟩
        ⟨Stage1.marker N false, clockC N ++ clockA N ++ clockS N 3⟩ ∧
      SafeRun (program N haltingRules) (halt N haltingRules) d
        ⟨Stage1.marker N false, clockC N ++ clockA N ++ clockS N 3⟩
        ⟨Stage1.marker10 N false, state2 N 3 true ++ tape N 5 ++ tapePrime N 1⟩ ∧
      SafeRun (program N haltingRules) (halt N haltingRules) e
        ⟨Stage1.marker10 N false, state2 N 3 true ++ tape N 5 ++ tapePrime N 1⟩
        ⟨Stage1.marker N true, state1 N 3 true ++ tape N 5 ++ clockA N⟩ ∧
      SafeRun (program N haltingRules) (halt N haltingRules) loop
        ⟨Stage1.marker N true, state1 N 3 true ++ tape N 5 ++ clockA N⟩
        ⟨Stage1.marker N true, state1 N 3 true ++ tape N 5 ++ clockA N⟩ := by
  obtain ⟨a,ha⟩ := halting_first_write N hN
  obtain ⟨b,hb⟩ := halting_second_entry N hN
  obtain ⟨c,hc⟩ := halting_second_write N hN
  obtain ⟨d,hd⟩ := halting_third_enters_stage2 N hN
  obtain ⟨e,he⟩ := halting_third_stage2_return N hN
  obtain ⟨loop,hpos,hl⟩ := halting_inert_counter_cycle N hN
  exact ⟨by decide, a,b,c,d,e,loop,hpos,ha,hb,hc,hd,he,hl⟩

/-- Repeating the checked positive cycle yields arbitrarily many legal steps,
    all free of the distinguished halt firing. -/
theorem halting_inert_counter_unbounded (N : ℕ) (hN : 4 ≤ N) :
    ∃ period, 0 < period ∧ ∀ n, SafeRun (program N haltingRules) (halt N haltingRules)
      (n * period)
      ⟨Stage1.marker N true, state1 N 3 true ++ tape N 5 ++ clockA N⟩
      ⟨Stage1.marker N true, state1 N 3 true ++ tape N 5 ++ clockA N⟩ := by
  obtain ⟨period,hpos,cycle⟩ := halting_inert_counter_cycle N hN
  refine ⟨period,hpos,?_⟩
  intro n
  induction n with
  | zero => simpa using (SafeRun.zero (P := program N haltingRules) (h := halt N haltingRules) ⟨Stage1.marker N true, state1 N 3 true ++ tape N 5 ++ clockA N⟩)
  | succ n ih => simpa [Nat.succ_mul] using safe_append _ _ ih cycle

/-- Every actual finite prefix from the loop avoids the reserved halt firing. -/
theorem halting_inert_cycle_never_fires (N : ℕ) (hN : 4 ≤ N) (k : ℕ)
    (c : CyclicConfig (program N haltingRules))
    (r : CyclicRun (program N haltingRules) k
      ⟨Stage1.marker N true, state1 N 3 true ++ tape N 5 ++ clockA N⟩ c) :
    ¬ Fires (program N haltingRules) (halt N haltingRules) c := by
  obtain ⟨period,hpos,cycles⟩ := halting_inert_counter_unbounded N hN
  have lt : k < (k+1) * period := by
    have : k+1 ≤ (k+1) * period := by
      simpa using Nat.mul_le_mul_left (k+1) hpos
    omega
  exact safe_prefix_no_firing _ _ (cycles (k+1)) k lt c r

/-- A genuinely finite transition table: `Fin 4` numbers q₁,…,q₄ by 0,…,3.
The total entries of q₄ are semantically unused: execution stops on entry. -/
def finiteRule (q : Fin 4) (_read : Bool) : Bool × Fin 4 :=
  (false, if q.val = 0 then 1 else if q.val = 1 then 2 else 3)

/-- The natural-number compiler completion agrees with the finite table at
all four states and both binary reads, including unused final entries. -/
theorem finite_compiler_agreement (q : Fin 4) (read : Bool) :
    (haltingRules (q.val + 1) read).write = .one (finiteRule q read).1 ∧
    (haltingRules (q.val + 1) read).target = (finiteRule q read).2.val + 1 := by
  fin_cases q <;> cases read <;> decide

structure ClockConfig where
  state : Fin 4
  tape : List Bool
  deriving DecidableEq

/-- Actual clockwise overwrite and advance: `head :: tail` becomes
`tail ++ [written]`. Empty tapes and transitions from q₄ have no step. -/
inductive ClockStep : ClockConfig → ClockConfig → Prop
  | step (q : Fin 4) (read : Bool) (tail : List Bool) (nonfinal : q ≠ 3) :
      ClockStep ⟨q, read :: tail⟩
        ⟨(finiteRule q read).2, tail ++ [(finiteRule q read).1]⟩

/-- The actual one-cell circular computation takes exactly these three steps. -/
theorem finite_machine_halts :
    ClockStep ⟨0, [false]⟩ ⟨1, [false]⟩ ∧
    ClockStep ⟨1, [false]⟩ ⟨2, [false]⟩ ∧
    ClockStep ⟨2, [false]⟩ ⟨3, [false]⟩ ∧
    (∀ d, ¬ ClockStep ⟨3, [false]⟩ d) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ClockStep.step 0 false [] (by decide)
  · exact ClockStep.step 1 false [] (by decide)
  · exact ClockStep.step 2 false [] (by decide)
  · intro d h
    cases h with
    | step q read tail hn => exact hn rfl

/-- Arbitrarily long safe runs start at the original initial queue, not merely
at the cycle. This implies every deterministic finite prefix avoids firing. -/
theorem halting_initial_unbounded (N : ℕ) (hN : 4 ≤ N) :
    ∀ k, ∃ n, k < n ∧ ∃ c,
      SafeRun (program N haltingRules) (halt N haltingRules) n
        ⟨Stage1.marker N false, clockS N 1 ++ clockA N ++ clockC N⟩ c := by
  obtain ⟨_, a,b,c,d,e,loop,hpos,ha,hb,hc,hd,he,hl⟩ :=
    halting_reachable_inert_counter_cycle N hN
  obtain ⟨period,hperiod,cycles⟩ := halting_inert_counter_unbounded N hN
  intro k
  have start := safe_append _ _ (safe_append _ _ (safe_append _ _
    (safe_append _ _ ha hb) hc) hd) he
  have all := safe_append _ _ start (cycles (k+1))
  refine ⟨_, ?_, _, all⟩
  have h : k+1 ≤ (k+1)*period := by
    simpa using Nat.mul_le_mul_left (k+1) hperiod
  omega

/-- No distinguished halt firing at any actually reachable configuration,
including the starting configuration and every cycle repetition. -/
theorem halting_initial_never_fires (N : ℕ) (hN : 4 ≤ N) (k : ℕ)
    (c : CyclicConfig (program N haltingRules))
    (r : CyclicRun (program N haltingRules) k
      ⟨Stage1.marker N false, clockS N 1 ++ clockA N ++ clockC N⟩ c) :
    ¬ Fires (program N haltingRules) (halt N haltingRules) c := by
  obtain ⟨n, hn, d, run⟩ := halting_initial_unbounded N hN k
  exact safe_prefix_no_firing _ _ run k hn c r

/-- Every finite prefix can be extended, so no reachable queue is empty. -/
theorem halting_initial_never_empty (N : ℕ) (hN : 4 ≤ N) (k : ℕ)
    (c : CyclicConfig (program N haltingRules))
    (r : CyclicRun (program N haltingRules) k
      ⟨Stage1.marker N false, clockS N 1 ++ clockA N ++ clockC N⟩ c) :
    c.queue ≠ [] := by
  obtain ⟨n, hn, d, run⟩ := halting_initial_unbounded N hN k
  have long := safe_to_run _ _ run
  have extend : ∀ {n : ℕ} {a b : CyclicConfig (program N haltingRules)},
      CyclicRun (program N haltingRules) n a b → ∀ k, k < n →
      ∀ c, CyclicRun (program N haltingRules) k a c → c.queue ≠ [] := by
    intro n a b path
    induction path with
    | zero => intro k hk; omega
    | @cons n a mid b step tail ih =>
      intro k hk c pref
      cases pref with
      | zero => cases step; simp
      | @cons k a mid' c step' pref =>
        have eq := cyclic_step_unique _ step step'
        subst mid'
        exact ih k (by omega) c pref
  exact extend long k hn c r

/-- The concrete 1-bit lookups used by the two writes, the failed test and
one inert cycle. These are lookups of the *combined* five-table program. -/
theorem concrete_selected_rows :
    let R := program 4 haltingRules
    R.appendant ⟨0, by decide⟩ = tape 4 5 ∧
    R.appendant ⟨1, by decide⟩ = clockA 4 ∧
    R.appendant ⟨182, by decide⟩ = clockA 4 ∧
    R.appendant ⟨186, by decide⟩ = tape 4 5 ∧
    R.appendant ⟨50, by decide⟩ = state1prime 4 1 false ∧
    R.appendant ⟨80, by decide⟩ = state1prime 4 2 false ∧
    R.appendant ⟨291, by decide⟩ = List.replicate (z 4) false ++ state1prime 4 3 true ∧
    R.appendant ⟨296, by decide⟩ = List.replicate (z 4) false ++ state1prime 4 3 true ∧
    R.appendant ⟨192, by decide⟩ = clockA 4 ∧
    R.appendant ⟨196, by decide⟩ = tape 4 5 ∧
    R.appendant ⟨232, by decide⟩ = state3 4 1 false ∧
    R.appendant ⟨262, by decide⟩ = state3 4 2 false ∧
    R.appendant ⟨116, by decide⟩ = state2 4 3 true ∧
    R.appendant ⟨15, by decide⟩ = tape 4 5 ∧
    R.appendant ⟨11, by decide⟩ = tapePrime 4 1 ∧
    R.appendant ⟨117, by decide⟩ = List.replicate (p 4 - 20) false ++ state1 4 3 true ∧
    R.appendant ⟨25, by decide⟩ = tape 4 5 ∧
    R.appendant ⟨27, by decide⟩ = clockA 4 ∧
    R.appendant ⟨235, by decide⟩ = List.replicate (p 4 - 60) false ∧
    R.appendant ⟨265, by decide⟩ = List.replicate (p 4 - 90) false ∧
    R.appendant ⟨61, by decide⟩ = clockA 4 ++ clockS 4 2 ∧
    R.appendant ⟨91, by decide⟩ = clockA 4 ++ clockS 4 3 ∧
    R.appendant ⟨65, by decide⟩ = clockC 4 ∧
    R.appendant ⟨95, by decide⟩ = clockC 4 := by
  dsimp only
  repeat' (first | apply And.intro | rfl)

#print axioms concrete_selected_rows
#print axioms finite_compiler_agreement
#print axioms finite_machine_halts
#print axioms halting_initial_unbounded
#print axioms halting_initial_never_fires
#print axioms halting_initial_never_empty
#print axioms halting_first_write
#print axioms halting_second_entry
#print axioms halting_second_write
#print axioms halting_third_enters_stage2
#print axioms halting_third_stage2_return
#print axioms halting_inert_counter_cycle
#print axioms halting_reachable_inert_counter_cycle
#print axioms halting_inert_counter_unbounded
#print axioms halting_inert_cycle_never_fires
end Pcp5Lean.Simulation.Stage32
