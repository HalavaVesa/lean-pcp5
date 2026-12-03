import Pcp5Lean.StructuralRepairedTwoWrites
import Pcp5Lean.StructuralDirectEdges

/-! Inductive boundary for the repaired program, with direct physical traces
for all admitted edge shapes. -/
namespace Pcp5Lean.Simulation.RepairedReachableCuts
open Pcp5Lean.Simulation Pcp5Lean.Simulation.Stage1 Pcp5Lean.Simulation.Stage2
open Pcp5Lean.Simulation.Stage3 Pcp5Lean.Simulation.Stage32
open Pcp5Lean.Simulation.StructuralFifo Pcp5Lean.Simulation.StructuralPrefixInvariant
open Pcp5Lean.Simulation.StructuralRepairedBoundary
open Pcp5Lean.Simulation.StructuralRepairedTwoWrites
open Pcp5Lean.Simulation.StructuralDirectWrap
open Pcp5Lean.Simulation.StructuralDirectEdges
open Pcp5Lean.Simulation.DoublingRepair Section2StructuralNumbered Section2Halting


def AvoidRun {m k : ℕ} (H : HaltingMachine m k)
    (a b : CyclicConfig (Stage32.program (N m k) (rulesOf H))) : Prop :=
  ∀ t, SafeRun (Stage32.program (N m k) (rulesOf H))
    (Stage32.halt (N m k) (rulesOf H)) t a b →
    ∀ j < t, ∀ s, CyclicRun (Stage32.program (N m k) (rulesOf H)) j a s →
      (s.pc.val = 45 ∨ s.pc.val = 46) → ¬ ∃ xs, s.queue = true :: xs

def PreDAvoid {m k : ℕ} (H : HaltingMachine m k) (q : Number m k)
    (read a b : Bool) (tail : List Bool) (c : ℕ) : Prop :=
  ∀ t, ∀ d, SafeRun (Stage32.program (N m k) (rulesOf H))
    (Stage32.halt (N m k) (rulesOf H)) t (config H ⟨q, [], read :: tail, c⟩) d →
    d.queue = counters (N m k) c ++ doubleMarker (N m k) ++
      symbols (N m k) [a,b] ++ state1 (N m k) (number (row H q read).1) false ++
      symbols (N m k) tail →
    ∀ j < t, ∀ s, CyclicRun (Stage32.program (N m k) (rulesOf H)) j
      (config H ⟨q, [], read :: tail, c⟩) s →
      (s.pc.val = 45 ∨ s.pc.val = 46) → ¬ ∃ xs, s.queue = true :: xs

def PrefixAvoid {m k : ℕ} (H : HaltingMachine m k) (q : Number m k)
    (pre : List Bool) (read a : Bool) (tail : List Bool) (c : ℕ) : Prop :=
  ∀ t, SafeRun (Stage32.program (N m k) (rulesOf H))
    (Stage32.halt (N m k) (rulesOf H)) t
    ⟨Stage1.marker (N m k) false, symbols (N m k) pre ++
      state1 (N m k) (number q) false ++ symbols (N m k) (read :: tail) ++
      counters (N m k) c⟩ (config H ⟨(row H q read).1, tail, pre ++ [a], c⟩) →
    ∀ j < t, ∀ s, CyclicRun (Stage32.program (N m k) (rulesOf H)) j
      ⟨Stage1.marker (N m k) false, symbols (N m k) pre ++
        state1 (N m k) (number q) false ++ symbols (N m k) (read :: tail) ++
        counters (N m k) c⟩ s →
      (s.pc.val = 45 ∨ s.pc.val = 46) → ¬ ∃ xs, s.queue = true :: xs

inductive Cut (m k : ℕ) where
  | old (x : Pcp5Lean.Simulation.StructuralReachableCuts.Cut m k)
  | tapePrefix (x : Layout m k)

def configOf {m k : ℕ} (H : HaltingMachine m k) : Cut m k →
    CyclicConfig (DoublingRepair.program (N m k) (rulesOf H))
  | .old x => ⟨(Pcp5Lean.Simulation.StructuralReachableCuts.queueConfig H x).pc, (Pcp5Lean.Simulation.StructuralReachableCuts.queueConfig H x).queue⟩
  | .tapePrefix x => tapePrefixConfig H x

def numbered {m k : ℕ} : Cut m k → Number m k × List Bool
  | .old x => Pcp5Lean.Simulation.StructuralReachableCuts.numbered x
  | .tapePrefix x => (x.state, x.left ++ x.right)

def Valid {m k : ℕ} : Cut m k → Prop
  | .old x => Pcp5Lean.Simulation.StructuralReachableCuts.Valid x
  | .tapePrefix x => Good x ∧ x.left ≠ []

inductive Step {m k : ℕ} (H : HaltingMachine m k) : Cut m k → Cut m k → Prop
  | old {x y : Pcp5Lean.Simulation.StructuralReachableCuts.Cut m k} : Pcp5Lean.Simulation.StructuralReachableCuts.CutStep H x y → Step H (.old x) (.old y)
  | fullWrap (q : Number m k) (read a b : Bool) (tail : List Bool) (c : ℕ)
      (nf : q ≠ final) (wr : (row H q read).2 = [a,b])
      (full : (read :: tail).length = c) :
      Step H (.old (.stateFirst ⟨q, [], read :: tail, c⟩))
        (.tapePrefix ⟨(row H q read).1, tail, [a,b], 2*c⟩)
  | prefixOne (q : Number m k) (pre : List Bool) (read a : Bool) (tail : List Bool) (c : ℕ)
      (nf : q ≠ final) (wr : (row H q read).2 = [a])
      :
      Step H (.tapePrefix ⟨q, read :: tail, pre, c⟩)
        (.old (.stateFirst ⟨(row H q read).1, tail, pre ++ [a], c⟩))

  | prefixTwo (q : Number m k) (pre : List Bool) (read a b : Bool)
      (tail : List Bool) (c : ℕ) (nf : q ≠ final) (wr : (row H q read).2 = [a,b])
      :
      Step H (.tapePrefix ⟨q, read :: tail, pre, c⟩)
        (.old (.stateFirst ⟨(row H q read).1, tail, pre ++ [a,b],
          if (read :: tail).length + pre.length < c then c else 2*c⟩))

theorem step_sound_positive {m k : ℕ} (H : HaltingMachine m k) {x y : Cut m k}
    (step : Step H x y) (valid : Valid x) :
    next H (numbered x) = some (numbered y) ∧ Valid y ∧
      ∃ t, 0 < t ∧ SafeRun (DoublingRepair.program (N m k) (rulesOf H))
        (DoublingRepair.halt (N m k) (rulesOf H)) t (configOf H x) (configOf H y) := by
  cases step with
  | old step =>
    obtain ⟨hn, ⟨t, run⟩, good⟩ := Pcp5Lean.Simulation.StructuralReachableCuts.cutStep_sound H step valid
    exact ⟨hn, good, old_cut_repaired H step valid⟩
  | fullWrap q read a b tail c nf wr full =>
    obtain ⟨good, ne, hn, t, ht, run⟩ :=
      full_wrap_boundary H q read a b tail c valid nf full wr
    exact ⟨hn, ⟨good, ne⟩, t, ht, run⟩
  | prefixOne q pre read a tail c nf wr =>
    obtain ⟨good, hn, t, ht, run⟩ := tape_prefix_one H q pre read a tail c
      valid.1 nf wr
    exact ⟨hn, good, t, ht, run⟩
  | prefixTwo q pre read a b tail c nf wr =>
    obtain ⟨good, hn, t, ht, run⟩ := tape_prefix_two H q pre read a b tail c
      valid.1 nf wr
    exact ⟨hn, good, t, ht, run⟩

theorem step_sound {m k : ℕ} (H : HaltingMachine m k) {x y : Cut m k}
    (step : Step H x y) (valid : Valid x) :
    next H (numbered x) = some (numbered y) ∧ Valid y ∧
      ∃ t, SafeRun (DoublingRepair.program (N m k) (rulesOf H))
        (DoublingRepair.halt (N m k) (rulesOf H)) t (configOf H x) (configOf H y) := by
  obtain ⟨hn, good, t, _, run⟩ := step_sound_positive H step valid
  exact ⟨hn, good, t, run⟩

/-- Every valid nonfinal literal cut has an admitted successor. The old full
wrap frontier is closed by the direct repaired D execution. -/
theorem progress {m k : ℕ} (H : HaltingMachine m k) (x : Cut m k)
    (valid : Valid x) (nf : (numbered x).1 ≠ final) : ∃ y, Step H x y := by
  cases x with
  | old x =>
    rcases Pcp5Lean.Simulation.StructuralReachableCuts.progress_or_full_wrap H x valid nf with
      ⟨y, step⟩ | ⟨q, read, tail, c, a, b, eq, wr, full⟩
    · exact ⟨.old y, Step.old step⟩
    · subst x
      exact ⟨_, Step.fullWrap q read a b tail c nf wr full⟩
  | tapePrefix x =>
    cases x with
    | mk q left pre c =>
      cases left with
      | nil => exact (valid.2 rfl).elim
      | cons read tail =>
        have lawful := row_lawful H q read
        cases wr : (row H q read).2 with
        | nil => simp [wr] at lawful
        | cons a rest =>
          cases rest with
          | nil => exact ⟨_, Step.prefixOne q pre read a tail c nf wr⟩
          | cons b rest =>
            cases rest with
            | nil => exact ⟨_, Step.prefixTwo q pre read a b tail c nf wr⟩
            | cons z rest => simp [wr] at lawful

private theorem run_append_one {m k : ℕ} (H : HaltingMachine m k) (n : ℕ)
    (c : Number m k × List Bool) :
    run H (n + 1) c = (run H n c).bind (next H) := by
  induction n generalizing c with
  | zero => simp [run]
  | succ n ih =>
    change (next H c).bind (run H (n + 1)) =
      ((next H c).bind (run H n)).bind (next H)
    cases h : next H c with
    | none => rfl
    | some d => exact ih d

inductive Reachable {m k : ℕ} (H : HaltingMachine m k)
    (input : List (Fin (k + 1))) : ℕ → Cut m k → Prop
  | seed : Reachable H input 0 (.old (.stateFirst (seedLayout H input)))
  | next {n x y} : Reachable H input n x → Step H x y → Reachable H input (n+1) y

/-- Every admitted repaired edge composes physically and matches the exact
numbered prefix. -/
theorem reachable_sound {m k : ℕ} (H : HaltingMachine m k)
    (input : List (Fin (k + 1))) {n : ℕ} {x : Cut m k}
    (reach : Reachable H input n x) :
    Valid x ∧ run H n (start H input) = some (numbered x) ∧
      ∃ t, SafeRun (DoublingRepair.program (N m k) (rulesOf H))
        (DoublingRepair.halt (N m k) (rulesOf H)) t
        (configOf H (.old (.stateFirst (seedLayout H input)))) (configOf H x) := by
  induction reach with
  | seed =>
    refine ⟨seed_good H input, ?_, 0, SafeRun.zero _⟩
    simp [run, start, seedLayout, compile, numbered, Pcp5Lean.Simulation.StructuralReachableCuts.numbered]
  | @next n x y reach step ih =>
    obtain ⟨valid, numberedRun, t, physical⟩ := ih
    obtain ⟨succ, valid', u, more⟩ := step_sound H step valid
    refine ⟨valid', ?_, t + u, safe_append _ _ physical more⟩
    rw [run_append_one, numberedRun]
    simp [succ]

/-- Every successful numbered prefix has a literal repaired FIFO boundary. -/
theorem reachable_of_numbered {m k : ℕ} (H : HaltingMachine m k)
    (input : List (Fin (k + 1))) (n : ℕ) (target : Number m k × List Bool)
    (hr : run H n (start H input) = some target) :
    ∃ x, Reachable H input n x ∧ numbered x = target := by
  induction n generalizing target with
  | zero =>
    simp only [run, Option.some.injEq] at hr
    refine ⟨.old (.stateFirst (seedLayout H input)), Reachable.seed, ?_⟩
    simpa [numbered, Pcp5Lean.Simulation.StructuralReachableCuts.numbered,
      seedLayout, start, compile] using hr
  | succ n ih =>
    have extract : ∃ mid, run H n (start H input) = some mid ∧ next H mid = some target := by
      rw [run_append_one] at hr
      cases h : run H n (start H input) with
      | none => simp [h] at hr
      | some mid => exact ⟨mid, rfl, by simpa [h] using hr⟩
    obtain ⟨mid, pref, succ⟩ := extract
    obtain ⟨x, reach, eq⟩ := ih mid pref
    have valid := (reachable_sound H input reach).1
    have nf : (numbered x).1 ≠ final := by
      intro h
      rw [← eq] at succ
      simp [Section2StructuralNumbered.next, h] at succ
    obtain ⟨y, step⟩ := progress H x valid nf
    have hn := (step_sound H step valid).1
    rw [eq, succ] at hn
    exact ⟨y, Reachable.next reach step, Option.some.inj hn.symm⟩

/-- From a nonhalting source every numbered prefix reaches an exact physical
repaired cut; this is repeatable FIFO simulation at the cut boundaries. -/
theorem source_infinite_repaired_prefixes {m k : ℕ} (H : HaltingMachine m k)
    (input : List (Fin (k + 1)))
    (source : ∀ n, ∃ d, Section2TerminalReachability.sourceRun H n
      (Section2Initialization.ordinaryStart H.machine input) = some d) :
    ∀ n, ∃ x t, Reachable H input n x ∧
      SafeRun (DoublingRepair.program (N m k) (rulesOf H))
        (DoublingRepair.halt (N m k) (rulesOf H)) t
        (configOf H (.old (.stateFirst (seedLayout H input)))) (configOf H x) := by
  have all := (Section2StructuralNumbered.compiler_correct H input).2.2.2.mp source
  intro n
  obtain ⟨target, hr⟩ := all n
  obtain ⟨x, reach, _⟩ := reachable_of_numbered H input n target hr
  obtain ⟨_, _, t, physical⟩ := reachable_sound H input reach
  exact ⟨x, t, reach, physical⟩

/-- Every literal boundary is at the lower marker. -/
theorem config_marker_zero {m k : ℕ} (H : HaltingMachine m k) (x : Cut m k) :
    (configOf H x).pc.val = 0 := by
  cases x with
  | old x => cases x <;> simp [configOf, Pcp5Lean.Simulation.StructuralReachableCuts.queueConfig,
      config, data, interConfig, freshInter, StructuralWrapHandoff.prefixConfig, Stage1.marker]
  | tapePrefix x => simp [configOf, tapePrefixConfig, Stage1.marker]

/-- All seed boundaries contain at least one full state word. -/
theorem seed_queue_long {m k : ℕ} (H : HaltingMachine m k) (input : List (Fin (k+1))) :
    p (N m k) ≤ (configOf H (.old (.stateFirst (seedLayout H input)))).queue.length := by
  have bound : 30 * number (entry : Number m k) + 20 < p (N m k) := by
    simp [number_entry, p, z, nwZ, N]
    omega
  have len : (state1 (N m k) (number (entry : Number m k)) false).length = p (N m k) := by
    simpa [state1, Stage1.word] using spike_length (30 * number (entry : Number m k) + 20) (p (N m k)) bound
  simp only [configOf, Pcp5Lean.Simulation.StructuralReachableCuts.queueConfig, config, data,
    interConfig, freshInter, seedLayout, List.length_append, len]
  omega

/-- Every admitted literal cut contains the full one-hot state word. -/
theorem config_queue_long {m k : ℕ} (H : HaltingMachine m k) (x : Cut m k) :
    p (N m k) ≤ (configOf H x).queue.length := by
  have stateLen (q : Number m k) : (state1 (N m k) (number q) false).length = p (N m k) := by
    have bound : 30 * number q + 20 < p (N m k) := by
      have h := (numbering q).2
      dsimp [N, p, z, nwZ]
      omega
    simpa [state1, Stage1.word] using spike_length (30 * number q + 20) (p (N m k)) bound
  cases x with
  | old x =>
    cases x with
    | stateFirst x =>
      cases x with
      | mk q left right c =>
        simp only [configOf, Pcp5Lean.Simulation.StructuralReachableCuts.queueConfig, config, data,
          interConfig, freshInter, List.length_append, stateLen]
        omega
    | counterPrefix x =>
      cases x with
      | mk q left right c =>
        simp only [configOf, Pcp5Lean.Simulation.StructuralReachableCuts.queueConfig,
          StructuralWrapHandoff.prefixConfig, List.length_append, stateLen]
        omega
  | tapePrefix x =>
    cases x with
    | mk q left right c =>
      simp only [configOf, tapePrefixConfig, List.length_append, stateLen]
      omega


end Pcp5Lean.Simulation.RepairedReachableCuts
