import Pcp5Lean.Stage32Loop

namespace Pcp5Lean.Simulation.Stage32
open Pcp5Lean.Simulation Pcp5Lean.Simulation.Stage1 Pcp5Lean.Simulation.Stage2 Pcp5Lean.Simulation.Stage3

/-- One-cell machine, every transition writes a single a and stays in state 1. -/
def oneCellRules : Rules := fun _ _ => ⟨.one false, 1⟩

def B (N : ℕ) : List Bool := symbol N false
def S (N : ℕ) : List Bool := state1 N 1 false
def C (N : ℕ) : List Bool := mu N

/-- Genuine equation (3) initialization, with one a and the least capacity one,
through the first ordinary write in the combined program. -/
theorem first_write (N : ℕ) (hN : 2 ≤ N) :
    ∃ t, SafeRun (program N oneCellRules) (halt N oneCellRules) t
      ⟨Stage1.marker N false, S N ++ B N ++ C N⟩
      ⟨Stage1.marker N false, B N ++ S N ++ C N⟩ := by
  have a := transport_state1 N 1 oneCellRules false false (B N ++ C N) (by omega) (by omega)
  have b := transport_fixed N 1 oneCellRules false (C N ++ state1prime N 1 false) (by omega)
  have c := transport_mu N oneCellRules false (state1prime N 1 false ++ B N)
  have d := transport_state1prime N 1 oneCellRules false true (B N ++ tape N 5) (by omega) (by omega)
  have e := transport_test_fixed N 1 oneCellRules true (tape N 5 ++ state3 N 1 false) (by omega)
  have f := transport_test_fixed N 5 oneCellRules true (state3 N 1 false ++ B N) (by omega)
  have g := table31_sweep_extended N 1 oneCellRules false [1,5] (by omega) (by simp)
  have ab := safe_append _ _ a (by simpa [B,S,C,symbol,List.append_assoc] using b)
  have abc := safe_append _ _ ab (by simpa [B,S,C,symbol,List.append_assoc] using c)
  have abcd := safe_append _ _ abc (by simpa [B,S,C,symbol,List.append_assoc] using d)
  have abcde := safe_append _ _ abcd (by simpa [B,S,C,symbol,testObject,List.append_assoc] using e)
  have abcdef := safe_append _ _ abcde (by simpa [B,S,C,symbol,testObject,List.append_assoc] using f)
  have all := safe_append _ _ abcdef (by simpa [B,S,C,symbol,testObjects,testObject,
    tapes,List.append_assoc] using g)
  exact ⟨_, by simpa [B,S,C,symbol,objectOutputs,objectOutput,action,oneCellRules,writeWord,
    List.append_assoc] using all⟩

/-- The next complete Stage 1 and test, starting with the written cell before the state. -/
theorem second_entry (N : ℕ) (hN : 2 ≤ N) :
    ∃ t, SafeRun (program N oneCellRules) (halt N oneCellRules) t
      ⟨Stage1.marker N false, B N ++ S N ++ C N⟩
      ⟨Stage1.marker10 N true, state3 N 1 false ++ tape N 5 ++ B N⟩ := by
  have a := transport_fixed N 1 oneCellRules false (S N ++ C N) (by omega)
  have b := transport_state1 N 1 oneCellRules false false (C N ++ B N) (by omega) (by omega)
  have c := transport_mu N oneCellRules false (B N ++ state1prime N 1 false)
  have d := transport_fixed N 1 oneCellRules true (state1prime N 1 false ++ tape N 5) (by omega)
  have e := transport_state1prime N 1 oneCellRules false true (tape N 5 ++ B N) (by omega) (by omega)
  have f := transport_test_fixed N 5 oneCellRules true (B N ++ state3 N 1 false) (by omega)
  have g := transport_test_fixed N 1 oneCellRules true (state3 N 1 false ++ tape N 5) (by omega)
  have ab := safe_append _ _ a (by simpa [B, S, C, symbol, List.append_assoc] using b)
  have abc := safe_append _ _ ab (by simpa [B, S, C, symbol, List.append_assoc] using c)
  have abcd := safe_append _ _ abc (by simpa [B, S, C, symbol, List.append_assoc] using d)
  have abcde := safe_append _ _ abcd (by simpa [B, S, C, symbol, List.append_assoc] using e)
  have abcdef := safe_append _ _ abcde (by simpa [B, S, C, symbol, testObject, List.append_assoc] using f)
  have all := safe_append _ _ abcdef (by simpa [B, S, C, symbol, testObject, List.append_assoc] using g)
  exact ⟨_, by simpa [B, S, C, symbol, testObject, List.append_assoc] using all⟩

/-- The next actual write leaves the short counter at the front, ahead of the state. -/
theorem second_write (N : ℕ) (hN : 2 ≤ N) :
    ∃ t, SafeRun (program N oneCellRules) (halt N oneCellRules) t
      ⟨Stage1.marker10 N true, state3 N 1 false ++ tape N 5 ++ B N⟩
      ⟨Stage1.marker N false, C N ++ B N ++ S N⟩ := by
  have h := table31_sweep_extended N 1 oneCellRules false [5,1] (by omega) (by simp)
  refine ⟨stateLen N 1 false + [5,1].length * p N + padding N 1 false, ?_⟩
  simpa [testObjects, testObject, tapes, objectOutputs, objectOutput, action,
    oneCellRules, writeWord, B, S, C, symbol, List.append_assoc] using h

/-- Starting at the next boundary, the leading short counter is consumed before
    the state. The test takes Stage 2, despite the one-cell tape. -/
theorem third_enters_stage2 (N : ℕ) (hN : 2 ≤ N) :
    ∃ t, SafeRun (program N oneCellRules) (halt N oneCellRules) t
      ⟨Stage1.marker N false, C N ++ B N ++ S N⟩
      ⟨Stage1.marker10 N false, state2 N 1 true ++ tape N 5 ++ tapePrime N 1⟩ := by
  have a := transport_mu N oneCellRules false (B N ++ S N)
  have b := transport_fixed N 1 oneCellRules true (S N ++ tape N 5) (by omega)
  have c := transport_state1 N 1 oneCellRules false true (tape N 5 ++ B N) (by omega) (by omega)
  have d := transport_fixed N 5 oneCellRules true (B N ++ List.replicate (z N) false ++ state1prime N 1 true) (by omega)
  have e := transport_fixed N 1 oneCellRules true (List.replicate (z N) false ++ state1prime N 1 true ++ tape N 5) (by omega)
  have f := extended_consume_half_zeros N oneCellRules true (state1prime N 1 true ++ tape N 5 ++ B N)
  have g := transport_state1prime N 1 oneCellRules true false (tape N 5 ++ B N) (by omega) (by omega)
  have h := transport_test_fixed N 5 oneCellRules false (B N ++ state2 N 1 true) (by omega)
  have j := transport_test_fixed N 1 oneCellRules false (state2 N 1 true ++ tape N 5) (by omega)
  have ab := safe_append _ _ a (by simpa [B,S,C,symbol,List.append_assoc] using b)
  have abc := safe_append _ _ ab (by simpa [B,S,C,symbol,List.append_assoc] using c)
  have abcd := safe_append _ _ abc (by simpa [B,S,C,symbol,List.append_assoc] using d)
  have abcde := safe_append _ _ abcd (by simpa [B,S,C,symbol,List.append_assoc] using e)
  have abcdef := safe_append _ _ abcde (by simpa [B,S,C,symbol,List.append_assoc] using f)
  have abcdefg := safe_append _ _ abcdef (by simpa [B,S,C,symbol,List.append_assoc] using g)
  have abcdefgh := safe_append _ _ abcdefg (by simpa [B,S,C,symbol,testObject,List.append_assoc] using h)
  have all := safe_append _ _ abcdefgh (by simpa [B,S,C,symbol,testObject,List.append_assoc] using j)
  exact ⟨_, by simpa [B,S,C,symbol,testObject,List.append_assoc] using all⟩

/-- An exact Stage 2 sweep, with the inert counter before the tape. -/
theorem third_stage2_return (N : ℕ) (hN : 2 ≤ N) :
    ∃ t, SafeRun (program N oneCellRules) (halt N oneCellRules) t
      ⟨Stage1.marker10 N false, state2 N 1 true ++ tape N 5 ++ tapePrime N 1⟩
      ⟨Stage1.marker N true, state1 N 1 true ++ tape N 5 ++ B N⟩ := by
  have h := extended_table21_sweep N 1 oneCellRules true [5,1] (by omega) (by simp)
  exact ⟨_, by simpa [testObjects,testObject, outputs,objectOut, endPhase,next, B,symbol,
    List.append_assoc] using h⟩

/-- The malformed boundary is a genuine nonhalting Stage 1/2 loop: it has no
    live counter and returns to the identical physical queue and upper marker. -/
theorem inert_counter_cycle (N : ℕ) (hN : 2 ≤ N) :
    ∃ t, 0 < t ∧ SafeRun (program N oneCellRules) (halt N oneCellRules) t
      ⟨Stage1.marker N true, state1 N 1 true ++ tape N 5 ++ B N⟩
      ⟨Stage1.marker N true, state1 N 1 true ++ tape N 5 ++ B N⟩ := by
  have a := extended_mixed_table12 N 1 oneCellRules true true [5,1] [] (by omega) (by omega) (by simp)
  have a' : SafeRun (program N oneCellRules) (halt N oneCellRules)
      (p N + [5,1].length * p N + mixedTime N [] + prefixTime N true +
        (p N + 10 + ([5,1] ++ mixedKeys [] true).length * p N))
      ⟨Stage1.marker N true, state1 N 1 true ++ tape N 5 ++ B N⟩
      ⟨Stage1.marker10 N false, state2 N 1 true ++ tape N 5 ++ tapePrime N 1⟩ := by
    simpa [mixedWords,mixedKeys,testPhase,mixedPhase,prefixTime,tapes,testObjects,testObject,
      B,symbol,reentryFlag,List.append_assoc] using a
  obtain ⟨t, b'⟩ := third_stage2_return N hN
  have all := safe_append _ _ a' b'
  refine ⟨_, ?_, all⟩
  simp [p,z,nwZ,mixedTime,prefixTime]

/-- One globally reachable counterexample, including both real write boundaries,
    the erroneous Stage 2 entry, and the actual positive loop. -/
theorem reachable_inert_counter_cycle (N : ℕ) (hN : 2 ≤ N) :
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
        ⟨Stage1.marker N true, state1 N 1 true ++ tape N 5 ++ B N⟩ := by
  obtain ⟨a,ha⟩ := first_write N hN
  obtain ⟨b,hb⟩ := second_entry N hN
  obtain ⟨c,hc⟩ := second_write N hN
  obtain ⟨d,hd⟩ := third_enters_stage2 N hN
  obtain ⟨e,he⟩ := third_stage2_return N hN
  obtain ⟨loop,hpos,hl⟩ := inert_counter_cycle N hN
  exact ⟨by decide, a,b,c,d,e,loop,hpos,ha,hb,hc,hd,he,hl⟩

/-- Repeating the checked positive cycle yields arbitrarily many legal steps,
    all free of the distinguished halt firing. -/
theorem inert_counter_unbounded (N : ℕ) (hN : 2 ≤ N) :
    ∃ period, 0 < period ∧ ∀ n, SafeRun (program N oneCellRules) (halt N oneCellRules)
      (n * period)
      ⟨Stage1.marker N true, state1 N 1 true ++ tape N 5 ++ B N⟩
      ⟨Stage1.marker N true, state1 N 1 true ++ tape N 5 ++ B N⟩ := by
  obtain ⟨period,hpos,cycle⟩ := inert_counter_cycle N hN
  refine ⟨period,hpos,?_⟩
  intro n
  induction n with
  | zero => simpa using (SafeRun.zero (P := program N oneCellRules) (h := halt N oneCellRules) ⟨Stage1.marker N true, state1 N 1 true ++ tape N 5 ++ B N⟩)
  | succ n ih => simpa [Nat.succ_mul] using safe_append _ _ ih cycle

/-- Every actual finite prefix from the loop avoids the reserved halt firing. -/
theorem inert_cycle_never_fires (N : ℕ) (hN : 2 ≤ N) (k : ℕ)
    (c : CyclicConfig (program N oneCellRules))
    (r : CyclicRun (program N oneCellRules) k
      ⟨Stage1.marker N true, state1 N 1 true ++ tape N 5 ++ B N⟩ c) :
    ¬ Fires (program N oneCellRules) (halt N oneCellRules) c := by
  obtain ⟨period,hpos,cycles⟩ := inert_counter_unbounded N hN
  have lt : k < (k+1) * period := by
    have : k+1 ≤ (k+1) * period := by
      simpa using Nat.mul_le_mul_left (k+1) hpos
    omega
  exact safe_prefix_no_firing _ _ (cycles (k+1)) k lt c r

#print axioms first_write
#print axioms second_entry
#print axioms second_write
#print axioms third_enters_stage2
#print axioms third_stage2_return
#print axioms inert_counter_cycle
#print axioms reachable_inert_counter_cycle
#print axioms inert_counter_unbounded
#print axioms inert_cycle_never_fires
end Pcp5Lean.Simulation.Stage32
