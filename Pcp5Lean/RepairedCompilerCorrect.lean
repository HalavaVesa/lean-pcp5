import Pcp5Lean.RepairedPositiveEdges

/-! Unconditional correctness of the actual repaired FIFO compiler.
The residual guarantee is exactly the interval needed before the exceptional
track reaches the replacement for the halt appendant. -/
namespace Pcp5Lean.Simulation.RepairedCompilerCorrect
open Pcp5Lean.Simulation Pcp5Lean.Simulation.Stage1 Pcp5Lean.Simulation.Stage2
open Pcp5Lean.Simulation.Stage3 Pcp5Lean.Simulation.Stage32
open Pcp5Lean.Simulation.DoublingRepair Pcp5Lean.Simulation.StructuralFifo
open Pcp5Lean.Simulation.StructuralPrefixInvariant Pcp5Lean.Simulation.RepairedReachableCuts
open Pcp5Lean.Simulation.RepairedHalting Pcp5Lean.Simulation.RepairedResidual
open Pcp5Lean.Simulation.RepairedResidualCompletion Pcp5Lean.Simulation.RepairedPositiveEdges
open Section2StructuralNumbered Section2Halting

/-- FIFO output generated while consuming the old residual cannot overtake
any fixed suffix already behind it, even at the consumption endpoint. -/
theorem residual_suffix_preserved (P : CyclicProgram) (i : Fin P.period)
    (r suffix : List Bool) {j : ℕ} {d : CyclicConfig P}
    (run : CyclicRun P j ⟨i, r ++ suffix⟩ d) (hj : j ≤ r.length) :
    ∃ added, d.queue = r.drop j ++ suffix ++ added := by
  obtain ⟨added, h⟩ := cyclic_run_preserves_unread_prefix P run (by simp; omega)
  refine ⟨added, ?_⟩
  simpa [List.drop_append, Nat.sub_eq_zero_of_le hj, List.append_assoc] using h

/-- Until the old residual is exhausted, changing the rear suffix does not
change the instruction or the bit read. In particular, its action is unchanged. -/
theorem residual_actions_independent (P : CyclicProgram) (i : Fin P.period)
    (r suffix₁ suffix₂ : List Bool) {j : ℕ} {a b : CyclicConfig P}
    (ra : CyclicRun P j ⟨i, r ++ suffix₁⟩ a)
    (rb : CyclicRun P j ⟨i, r ++ suffix₂⟩ b) (hj : j < r.length) :
    a.pc = b.pc ∧ ∃ bit tail₁ tail₂,
      a.queue = bit :: tail₁ ∧ b.queue = bit :: tail₂ := by
  have pa := cyclic_run_pc P ra
  have pb := cyclic_run_pc P rb
  obtain ⟨extra₁, qa⟩ := residual_suffix_preserved P i r suffix₁ ra (by omega)
  obtain ⟨extra₂, qb⟩ := residual_suffix_preserved P i r suffix₂ rb (by omega)
  have nonempty : r.drop j ≠ [] := by
    have len : 0 < (r.drop j).length := by simp; omega
    intro he
    simp [he] at len
  cases hd : r.drop j with
  | nil => exact (nonempty hd).elim
  | cons bit rest =>
    refine ⟨Fin.ext (pa.trans pb.symm), bit, rest ++ suffix₁ ++ extra₁,
      rest ++ suffix₂ ++ extra₂, ?_, ?_⟩
    · simpa [hd, List.append_assoc] using qa
    · simpa [hd, List.append_assoc] using qb

/-- Safety while consuming a fixed old prefix is independent of the suffix
behind it, in particular of the replacement of the firing appendant. -/
theorem residual_safety_any_suffix (P : CyclicProgram) (h i : Fin P.period)
    (r original replacement : List Bool)
    (safe : ∀ j < r.length, ∀ d, CyclicRun P j ⟨i, r ++ original⟩ d → ¬ Fires P h d) :
    ∀ j < r.length, ∀ d, CyclicRun P j ⟨i, r ++ replacement⟩ d → ¬ Fires P h d := by
  have pos : ∀ j < r.length, ∀ tail, r.drop j = true :: tail →
      (i.val + j) % P.period ≠ h.val := by
    intro j hj tail hd hp
    obtain ⟨d, run⟩ := cyclic_run_exists_through_prefix P ⟨i, r ++ original⟩ j (by simp; omega)
    obtain ⟨added, queue⟩ := residual_suffix_preserved P i r original run (by omega)
    have pc := cyclic_run_pc P run
    have fire : Fires P h d := by
      constructor
      · apply Fin.ext
        simpa [hp] using pc
      · refine ⟨tail ++ original ++ added, ?_⟩
        simpa [hd, List.append_assoc] using queue
    exact (safe j hj d run) fire
  intro j hj d run
  exact no_firing_while_consuming P h i r replacement pos run hj

/-- First firings are unique, including their time and literal queue. -/
theorem first_firing_unique (P : CyclicProgram) (h : Fin P.period)
    (seed : CyclicConfig P) {t u : ℕ} {a b : CyclicConfig P}
    (ra : SafeRun P h t seed a) (fa : Fires P h a)
    (rb : SafeRun P h u seed b) (fb : Fires P h b) : t = u ∧ a = b := by
  have htu : t ≤ u := by
    by_contra hn
    exact (safe_prefix_no_firing P h ra u (by omega) b (safe_to_run P h rb)) fb
  have hut : u ≤ t := by
    by_contra hn
    exact (safe_prefix_no_firing P h rb t (by omega) a (safe_to_run P h ra)) fa
  have eq : t = u := by omega
  subst u
  exact ⟨rfl, Stage2.run_unique P (safe_to_run P h ra) (safe_to_run P h rb)⟩

/-- Every first firing, not merely a selected witness, has the required
old-residual safety and a legal run consuming that residual. -/
theorem every_first_firing_residual {m k : ℕ} (H : HaltingMachine m k)
    (input : List (Fin (k + 1))) (t : ℕ) (r : List Bool)
    (first : SafeRun (DoublingRepair.program (N m k) (rulesOf H))
      (DoublingRepair.halt (N m k) (rulesOf H)) t
      (configOf H (.old (.stateFirst (seedLayout H input))))
      ⟨DoublingRepair.halt (N m k) (rulesOf H), true :: r⟩) :
    let P := DoublingRepair.program (N m k) (rulesOf H)
    let h := DoublingRepair.halt (N m k) (rulesOf H)
    (∀ j < r.length, ∀ d, CyclicRun P j ⟨advancePC P h, r ++ P.appendant h⟩ d →
      ¬ Fires P h d) ∧
    (∃ d, SafeRun P h r.length ⟨advancePC P h, r ++ P.appendant h⟩ d ∧
      ∃ added, d.queue = P.appendant h ++ added) := by
  dsimp only
  let P := DoublingRepair.program (N m k) (rulesOf H)
  let h := DoublingRepair.halt (N m k) (rulesOf H)
  have fire : Fires P h ⟨h, true :: r⟩ := ⟨rfl, r, rfl⟩
  have hs := (source_halts_iff_actual_firing H input).mpr
    ⟨t, _, safe_to_run P h first, fire⟩
  obtain ⟨u, s, canonical, safe⟩ := source_halt_with_safe_residual H input hs
  have unique := first_firing_unique P h _ first fire canonical ⟨rfl, s, rfl⟩
  have rs : r = s := by
    have q := congrArg CyclicConfig.queue unique.2
    exact List.cons.inj q |>.2
  subst s
  constructor
  · exact safe
  · obtain ⟨d, run⟩ := cyclic_run_exists_through_prefix P
      ⟨advancePC P h, r ++ P.appendant h⟩ r.length (by simp)
    have ⟨added, eq⟩ := residual_suffix_preserved P (advancePC P h) r (P.appendant h)
      run (by omega)
    exact ⟨d, safe_of_prefix P h run safe, added, by simpa using eq⟩

/-- The literal seed is nonempty and starts at marker zero; the reserved
instruction lies strictly inside the period. -/
theorem seed_and_halt_bounds {m k : ℕ} (H : HaltingMachine m k)
    (input : List (Fin (k + 1))) :
    let P := DoublingRepair.program (N m k) (rulesOf H)
    let h := DoublingRepair.halt (N m k) (rulesOf H)
    let seed := configOf H (.old (.stateFirst (seedLayout H input)))
    seed.pc.val = 0 ∧ seed.queue ≠ [] ∧ 0 < h.val ∧ h.val < P.period := by
  dsimp only
  refine ⟨config_marker_zero H _, ?_, ?_, (DoublingRepair.halt (N m k) (rulesOf H)).isLt⟩
  · have len := seed_queue_long H input
    have pos : 0 < p (N m k) := by dsimp [p, z, nwZ]; omega
    intro he
    simp [he] at len
    omega
  · change 0 < nwH (N m k)
    dsimp [nwH]
    omega

/-- Literal repaired program and seed satisfy the source-halting iff actual
firing, no-refiring until old residual consumption for any first firing, and
physical progress with halt avoidance at every time in the nonhalting case. -/
theorem compiler_correct {m k : ℕ} (H : HaltingMachine m k)
    (input : List (Fin (k + 1))) :
    let P := DoublingRepair.program (N m k) (rulesOf H)
    let h := DoublingRepair.halt (N m k) (rulesOf H)
    let seed := configOf H (.old (.stateFirst (seedLayout H input)))
    (seed.pc.val = 0 ∧ seed.queue ≠ [] ∧ 0 < h.val ∧ h.val < P.period) ∧
    ((∃ n d, Section2TerminalReachability.sourceRun H n
      (Section2Initialization.ordinaryStart H.machine input) = some d ∧
      Section2Halting.sourceNext H d = none) ↔
      ∃ t d, CyclicRun P t seed d ∧ Fires P h d) ∧
    (∀ t r, SafeRun P h t seed ⟨h, true :: r⟩ →
      (∀ suffix j, j < r.length → ∀ d, CyclicRun P j ⟨advancePC P h, r ++ suffix⟩ d →
        ¬ Fires P h d) ∧
      ∃ d, SafeRun P h r.length ⟨advancePC P h, r ++ P.appendant h⟩ d ∧
        ∃ added, d.queue = P.appendant h ++ added) ∧
    ((∀ n, ∃ d, Section2TerminalReachability.sourceRun H n
      (Section2Initialization.ordinaryStart H.machine input) = some d) →
      (∀ j, ∃ d, SafeRun P h j seed d) ∧
      (∀ j d, CyclicRun P j seed d → ¬ Fires P h d)) := by
  dsimp only
  refine ⟨seed_and_halt_bounds H input, source_halts_iff_actual_firing H input, ?_,
    source_nonhalting_physical_progress H input⟩
  intro t r first
  obtain ⟨safe, consumed⟩ := every_first_firing_residual H input t r first
  refine ⟨?_, consumed⟩
  intro suffix
  exact residual_safety_any_suffix _ _ _ r _ suffix safe

end Pcp5Lean.Simulation.RepairedCompilerCorrect
