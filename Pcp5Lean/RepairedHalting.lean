import Pcp5Lean.RepairedReachableCuts

/-! Exact first halt firing at reached final cuts of the repaired FIFO program. -/
namespace Pcp5Lean.Simulation.RepairedHalting
open Pcp5Lean.Simulation Pcp5Lean.Simulation.Stage1 Pcp5Lean.Simulation.Stage2
open Pcp5Lean.Simulation.Stage3 Pcp5Lean.Simulation.Stage32
open Pcp5Lean.Simulation.StructuralFifo Pcp5Lean.Simulation.StructuralPrefixInvariant
open Pcp5Lean.Simulation.StructuralWrapHandoff Pcp5Lean.Simulation.StructuralRepairedBoundary
open Pcp5Lean.Simulation.RepairedReachableCuts Pcp5Lean.Simulation.DoublingRepair
open Section2StructuralNumbered Section2Halting

/-- A literal final state at the front reaches its firing bit, safely and
at exactly the reserved halt offset, for arbitrary waiting queue. -/
theorem final_state_fire (N : ℕ) (rules : Rules) (waiting : List Bool) :
    ∃ d, SafeRun (DoublingRepair.program N rules) (DoublingRepair.halt N rules) (nwH N)
      ⟨Stage1.marker N false, state1 N N false ++ waiting⟩ d ∧
      Fires (DoublingRepair.program N rules) (DoublingRepair.halt N rules) d := by
  let rest := List.replicate (p N - nwH N - 1) false ++ waiting
  have hp : shiftPC (DoublingRepair.program N rules) (Stage1.marker N false) (nwH N) =
      DoublingRepair.halt N rules := by
    apply Fin.ext
    change (shiftPC (Stage1.program N) (Stage1.marker N false) (nwH N)).val = nwH N
    simpa using selected_pc N (nwH N) false (by dsimp [nwH, z, nwZ]; omega)
  have run := cyclic_consume_zeros (DoublingRepair.program N rules) (Stage1.marker N false)
    (nwH N) (true :: rest)
  rw [hp] at run
  have run' : CyclicRun (DoublingRepair.program N rules) (nwH N)
      ⟨Stage1.marker N false, state1 N N false ++ waiting⟩
      ⟨DoublingRepair.halt N rules, true :: rest⟩ := by
    simpa [state1, Stage1.word, spike, nwH, rest, List.append_assoc] using run
  refine ⟨_, safe_of_prefix _ _ run' ?_, ⟨rfl, rest, rfl⟩⟩
  intro j hj d pref fire
  have pc := cyclic_run_pc _ pref
  have eq := congrArg Fin.val fire.1
  change d.pc.val = nwH N at eq
  have small : j < p N := by dsimp [p,z,nwZ,nwH] at *; omega
  have hv : d.pc.val = j := by
    change d.pc.val = (0 + j) % p N at pc
    simpa [Nat.mod_eq_of_lt small] using pc
  omega

/-- Each of the three admitted literal final layouts reaches the exact halt
row by consuming its actual FIFO prefix, with no earlier halt firing. -/
theorem final_cut_fire {m k : ℕ} (H : HaltingMachine m k) (x : Cut m k)
    (valid : Valid x) (finalState : (numbered x).1 = final) :
    ∃ t d, SafeRun (DoublingRepair.program (N m k) (rulesOf H))
      (DoublingRepair.halt (N m k) (rulesOf H)) t (configOf H x) d ∧
      Fires (DoublingRepair.program (N m k) (rulesOf H))
        (DoublingRepair.halt (N m k) (rulesOf H)) d := by
  cases x with
  | old x =>
    cases x with
    | stateFirst x =>
      cases x with
      | mk q left right c =>
        change q = final at finalState
        subst q
        obtain ⟨d, run, fire⟩ := final_state_fire (N m k) (rulesOf H)
          (tapes (N m k) (initialKeys left) ++ mixedWords (N m k) (List.replicate c true) ++
            tapes (N m k) (initialKeys right))
        refine ⟨nwH (N m k), d, ?_, fire⟩
        simpa [configOf, StructuralReachableCuts.queueConfig, config, data, interConfig, freshInter, N] using run
    | counterPrefix x =>
      cases x with
      | mk q left right c =>
        change q = final at finalState
        subst q
        have even : c % 2 = 0 := by
          have ev := physical_capacity_even (data ⟨final, left, right, c⟩)
            valid.1.2.1 valid.1.2.2.2.2
          simpa [data, freshInter] using ev
        have count := stage11_mixed_repaired (N m k) (rulesOf H) (List.replicate c true) false
          (symbols (N m k) right ++ state1 (N m k) (N m k) false ++ symbols (N m k) left)
        have outphase : mixedPhase (List.replicate c true) false = false := by
          simp [mixedPhase_parity, liveCount, even]
        rw [outphase] at count
        have preRun := symbols_zero_repaired (N m k) (rulesOf H) right
          (state1 (N m k) (N m k) false ++ symbols (N m k) left ++
            tapes (N m k) (mixedKeys (List.replicate c true) false))
        obtain ⟨d, last, fire⟩ := final_state_fire (N m k) (rulesOf H)
          (symbols (N m k) left ++ tapes (N m k) (mixedKeys (List.replicate c true) false) ++
            symbols (N m k) right)
        have joined := safe_append _ _ count (by simpa [List.append_assoc] using preRun)
        have all := safe_append _ _ joined (by simpa [List.append_assoc] using last)
        refine ⟨mixedTime (N m k) (List.replicate c true) + right.length * p (N m k) +
          nwH (N m k), d, ?_, fire⟩
        simpa [configOf, StructuralReachableCuts.queueConfig, prefixConfig, mixedWords,
          List.flatMap_replicate, counters, N, List.append_assoc] using all
  | tapePrefix x =>
    cases x with
    | mk q left right c =>
      change q = final at finalState
      subst q
      have first := symbols_zero_repaired (N m k) (rulesOf H) right
        (state1 (N m k) (N m k) false ++ symbols (N m k) left ++ counters (N m k) c)
      obtain ⟨d, last, fire⟩ := final_state_fire (N m k) (rulesOf H)
        (symbols (N m k) left ++ counters (N m k) c ++ symbols (N m k) right)
      refine ⟨right.length * p (N m k) + nwH (N m k), d, ?_, fire⟩
      have all := safe_append _ _ first (by simpa [List.append_assoc] using last)
      simpa [configOf, tapePrefixConfig, N, List.append_assoc] using all

/-- A reached final numbered cut yields an actual first halt firing from seed. -/
theorem reachable_final_fire {m k : ℕ} (H : HaltingMachine m k)
    (input : List (Fin (k+1))) {n : ℕ} {x : Cut m k}
    (reach : Reachable H input n x) (fin : (numbered x).1 = final) :
    ∃ t d, SafeRun (DoublingRepair.program (N m k) (rulesOf H))
      (DoublingRepair.halt (N m k) (rulesOf H)) t
      (configOf H (.old (.stateFirst (seedLayout H input)))) d ∧
      Fires (DoublingRepair.program (N m k) (rulesOf H))
        (DoublingRepair.halt (N m k) (rulesOf H)) d := by
  obtain ⟨valid, _, t, first⟩ := reachable_sound H input reach
  obtain ⟨u, d, last, fire⟩ := final_cut_fire H x valid fin
  exact ⟨t+u, d, safe_append _ _ first last, fire⟩

/-- Source termination implies an actual first repaired cyclic halt firing. -/
theorem source_halt_fires {m k : ℕ} (H : HaltingMachine m k)
    (input : List (Fin (k+1)))
    (h : ∃ n d, Section2TerminalReachability.sourceRun H n
      (Section2Initialization.ordinaryStart H.machine input) = some d ∧
      Section2Halting.sourceNext H d = none) :
    ∃ t d, SafeRun (DoublingRepair.program (N m k) (rulesOf H))
      (DoublingRepair.halt (N m k) (rulesOf H)) t
      (configOf H (.old (.stateFirst (seedLayout H input)))) d ∧
      Fires (DoublingRepair.program (N m k) (rulesOf H))
        (DoublingRepair.halt (N m k) (rulesOf H)) d := by
  obtain ⟨n, target, run, stop⟩ := (Section2StructuralNumbered.compiler_correct H input).2.2.1.mp h
  obtain ⟨x, reach, eq⟩ := reachable_of_numbered H input n target run
  have nonempty : target.2 ≠ [] := run_nonempty H n _ _ (start_nonempty H input) run
  have fin : target.1 = final := (next_none_iff H target nonempty).1 stop
  exact reachable_final_fire H input reach (by simpa [eq] using fin)

/-- The old residual queue following an ordinary final-state bit is
positionally safe whenever its waiting material consists of ordinary tape
and counter words. -/
theorem final_residual_safe (N : ℕ) (rules : Rules) (objects : List ResidualObject) :
    let P := DoublingRepair.program N rules
    let h := DoublingRepair.halt N rules
    let r := haltResidual (z N) (nwH N) objects
    ∃ d, CyclicRun P r.length ⟨advancePC P h, r ++ P.appendant h⟩ d ∧
      ∀ j < r.length, ∀ e,
        CyclicRun P j ⟨advancePC P h, r ++ P.appendant h⟩ e → ¬ Fires P h e := by
  dsimp only
  simpa [p, z, DoublingRepair.halt, Stage32.halt, Stage3.halt, Stage2.halt, Stage1.halt] using haltResidual_no_refiring (DoublingRepair.program N rules)
    (DoublingRepair.halt N rules) (z N) objects rfl
    (by change 2 < nwH N; dsimp [nwH]; omega)
    (by change nwH N < z N; dsimp [nwH,z,nwZ]; omega)

end Pcp5Lean.Simulation.RepairedHalting
