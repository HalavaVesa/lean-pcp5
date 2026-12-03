import Pcp5Lean.RepairedCompilerCorrect
import Pcp5Lean.Nonhalting

/-! Composition of the actual repaired compiler, cyclic-to-binary tracks,
    and the five-tile PCP construction. -/
namespace Pcp5Lean.EndToEnd
open Pcp5Lean.Simulation Pcp5Lean.Simulation.Stage1
open Pcp5Lean.Simulation.RepairedCompilerCorrect
open Pcp5Lean.Simulation.RepairedHalting
open Pcp5Lean.Simulation.RepairedReachableCuts
open Pcp5Lean.Simulation.StructuralFifo Pcp5Lean.Simulation.StructuralPrefixInvariant
open Section2Halting Section2StructuralNumbered

/-- Total extension of the actual finite cyclic program, used by the track compiler. -/
def app (P : CyclicProgram) (n : ℕ) : List Bool :=
  if h : n < P.period then P.appendant ⟨n, h⟩ else []

theorem app_correct (P : CyclicProgram) (pc : Fin P.period) :
    app P pc.val = P.appendant pc := by
  simp [app, pc.isLt]

/-- Convert the run-based residual safety to the positional premise of the
binary exceptional-track theorem, including an arbitrary replacement suffix. -/
theorem residual_positions (P : CyclicProgram) (h : Fin P.period) (r : List Bool)
    (safe : ∀ j < r.length, ∀ d,
      CyclicRun P j ⟨advancePC P h, r⟩ d → ¬ Fires P h d) :
    ∀ j < r.length, ∀ tail, r.drop j = true :: tail →
      (nextPhase P.period h.val + j) % P.period ≠ h.val := by
  intro j hj tail hd hp
  obtain ⟨d, run⟩ := cyclic_run_exists_through_prefix P ⟨advancePC P h, r⟩ j (by simp; omega)
  obtain ⟨added, eq⟩ := cyclic_run_preserves_unread_prefix P run (by simp; omega)
  have pc := cyclic_run_pc P run
  have fire : Fires P h d := by
    constructor
    · apply Fin.ext
      simpa [advancePC, nextPhase, Nat.add_mod] using pc.trans hp
    · refine ⟨tail ++ added, ?_⟩
      simpa [hd] using eq
  exact safe j hj d run fire

/-- Last-step decomposition for actual cyclic runs. -/
theorem cyclic_run_split_last (P : CyclicProgram) {n : ℕ} {a b : CyclicConfig P}
    (run : CyclicRun P (n+1) a b) :
    ∃ c, CyclicRun P n a c ∧ CyclicStep P c b := by
  induction n generalizing a with
  | zero =>
    cases run with
    | cons st rest => cases rest; exact ⟨_, CyclicRun.zero _, st⟩
  | succ n ih =>
    cases run with
    | cons st rest =>
      obtain ⟨c, pref, last⟩ := ih rest
      exact ⟨c, CyclicRun.cons st pref, last⟩

/-- All finite safe prefixes give one coherent infinite physical path. -/
theorem path_of_safe_prefixes (P : CyclicProgram) (h : Fin P.period) (seed : CyclicConfig P)
    (prefixes : ∀ n, ∃ d, SafeRun P h n seed d)
    (never : ∀ n d, CyclicRun P n seed d → ¬ Fires P h d) :
    ∃ cfg : ℕ → CyclicConfig P, cfg 0 = seed ∧
      (∀ n, CyclicStep P (cfg n) (cfg (n+1))) ∧ ∀ n, ¬ Fires P h (cfg n) := by
  classical
  let cfg n := Classical.choose (prefixes n)
  have run (n : ℕ) : CyclicRun P n seed (cfg n) :=
    safe_to_run P h (Classical.choose_spec (prefixes n))
  have start : cfg 0 = seed := Pcp5Lean.Simulation.Stage2.run_unique P (run 0) (CyclicRun.zero seed)
  have step (n : ℕ) : CyclicStep P (cfg n) (cfg (n+1)) := by
    obtain ⟨mid, pref, last⟩ := cyclic_run_split_last P (run (n+1))
    have eq := Pcp5Lean.Simulation.Stage2.run_unique P pref (run n)
    simpa [eq] using last
  exact ⟨cfg, start, step, fun n => never n (cfg n) (run n)⟩

/-- Finite basic runs from the designated initial word induce the repository's
reachability predicate. -/
theorem basicRun_reachable {β : ℕ} {U : List Pcp5Lean.Letter} {n : ℕ} {w : List Pcp5Lean.Letter}
    (run : BasicRun β U n (Pcp5Lean.initial β U) w) : Pcp5Lean.Reachable β U w := by
  have gen : ∀ {n x y}, BasicRun β U n x y → Pcp5Lean.Reachable β U x → Pcp5Lean.Reachable β U y := by
    intro n x y r
    induction r with
    | zero => intro h; exact h
    | cons st r ih => intro h; exact ih (Pcp5Lean.Reachable.next h st)
  exact gen run Pcp5Lean.Reachable.initial

/-- The exact concrete compiled production satisfies all length requirements
of both directions of the five-tile construction. -/
theorem compiled_bounds (P : CyclicProgram) (h : Fin P.period)
    (input : List Bool) (s : ℕ) (hpad : paddingBound P.period (app P) input ≤ s) :
    let U := compiledU P s h (app P) input
    2 ≤ 10 * P.period ∧
    (U ++ [Pcp5Lean.Letter.b]).length = s * (10 * P.period) ∧
    10 * P.period - 1 ≤ U.length := by
  dsimp only
  obtain ⟨U, word, he, hr, eq, phase, rep⟩ :=
    initialization_represents_basic P s h.val (app P) input hpad
  have hU : U = compiledU P s h (app P) input := by simp [compiledU, he]
  subst U
  have len : (compiledU P s h (app P) input ++ [Pcp5Lean.Letter.b]).length =
      s * (10 * P.period) := by
    rw [← he, List.length_map, compiledProduction_length]
  have hs := (paddingBound_sufficient P.period s (app P) input P.positive hpad).1
  refine ⟨by have := P.positive; omega, len, ?_⟩
  simp only [List.length_append, List.length_cons, List.length_nil] at len
  have prod : 10 * P.period ≤ s * (10 * P.period) := by
    calc
      10 * P.period = 1 * (10 * P.period) := by simp
      _ ≤ s * (10 * P.period) := Nat.mul_le_mul_right _ (by omega)
  omega

/-- Every bounded, congruent padding works for an actual safe first firing. -/
theorem cyclic_halt_to_pcp (P : CyclicProgram) (h : Fin P.period) (input : List Bool)
    (hh : 0 < h.val) (n : ℕ) (r : List Bool)
    (run : SafeRun P h n ⟨⟨0, P.positive⟩, input⟩ ⟨h, true :: r⟩)
    (safe : ∀ j < r.length, ∀ d, CyclicRun P j ⟨advancePC P h, r⟩ d → ¬ Fires P h d)
    (s : ℕ) (hpad : paddingBound P.period (app P) input ≤ s)
    (hs : s ≡ 1 [MOD 10 * P.period - 1]) :
    ∃ ts, Pcp5Lean.Solution (10 * P.period)
      ((compiledU P s h (app P) input ++ [Pcp5Lean.Letter.b]).length + 99)
      (compiledU P s h (app P) input) ts := by
  have bounds := compiled_bounds P h input s hpad
  obtain ⟨steps, last, hr, short⟩ := cyclic_first_halt_terminates_basic P h (app P) input
    (app_correct P) hh n r (safe_to_run P h run) (safe_prefix_no_firing P h run)
    (residual_positions P h r safe) s hpad
  exact Pcp5Lean.short_halt_implies_solution _ _ _ _ bounds.1 hs bounds.2.1 bounds.2.2
    (basicRun_reachable hr) short

/-- An infinite nonfiring physical path rules out every PCP solution, not just
solutions following a chosen phase schedule. -/
theorem cyclic_nonhalt_no_pcp (P : CyclicProgram) (h : Fin P.period) (input : List Bool)
    (cfg : ℕ → CyclicConfig P) (start : cfg 0 = ⟨⟨0, P.positive⟩, input⟩)
    (step : ∀ n, CyclicStep P (cfg n) (cfg (n+1)))
    (never : ∀ n, ¬ Fires P h (cfg n))
    (s : ℕ) (hpad : paddingBound P.period (app P) input ≤ s)
    (hs : s ≡ 1 [MOD 10 * P.period - 1]) :
    ¬ ∃ ts, Pcp5Lean.Solution (10 * P.period)
      ((compiledU P s h (app P) input ++ [Pcp5Lean.Letter.b]).length + 99)
      (compiledU P s h (app P) input) ts := by
  intro sol
  have bounds := compiled_bounds P h input s hpad
  have reach := (Pcp5Lean.solution_iff_halt _ _ _ bounds.1 hs bounds.2.1 bounds.2.2).mp sol
  have long := cyclic_nonhalting_no_short_reachable P h (app P) input (app_correct P)
    cfg start step never s hpad reach
  simp only [List.length_cons, List.length_nil] at long
  omega

/-- Repaired cyclic program and literal seed used in the source compiler. -/
def program {m k : ℕ} (H : HaltingMachine m k) : CyclicProgram :=
  Pcp5Lean.Simulation.DoublingRepair.program (N m k) (rulesOf H)

def halt {m k : ℕ} (H : HaltingMachine m k) : Fin (program H).period :=
  Pcp5Lean.Simulation.DoublingRepair.halt (N m k) (rulesOf H)

def seed {m k : ℕ} (H : HaltingMachine m k) (input : List (Fin (k+1))) : CyclicConfig (program H) :=
  configOf H (.old (.stateFirst (seedLayout H input)))

/-- Computable padding in the required congruence class, above the track bound. -/
def padding {m k : ℕ} (H : HaltingMachine m k) (input : List (Fin (k+1))) : ℕ :=
  1 + paddingBound (program H).period (app (program H)) (seed H input).queue *
    (10 * (program H).period - 1)

theorem padding_spec {m k : ℕ} (H : HaltingMachine m k) (input : List (Fin (k+1))) :
    paddingBound (program H).period (app (program H)) (seed H input).queue ≤ padding H input ∧
    padding H input ≡ 1 [MOD 10 * (program H).period - 1] := by
  have hp := (program H).positive
  constructor
  · unfold padding
    have q : 1 ≤ 10 * (program H).period - 1 := by omega
    have := Nat.mul_le_mul_left (paddingBound (program H).period (app (program H))
      (seed H input).queue) q
    simp only [mul_one] at this
    omega
  · unfold padding Nat.ModEq
    simp

def word {m k : ℕ} (H : HaltingMachine m k) (input : List (Fin (k+1))) : List Pcp5Lean.Letter :=
  compiledU (program H) (padding H input) (halt H) (app (program H)) (seed H input).queue

def sourceHalts {m k : ℕ} (H : HaltingMachine m k) (input : List (Fin (k+1))) : Prop :=
  ∃ n d, Section2TerminalReachability.sourceRun H n
    (Section2Initialization.ordinaryStart H.machine input) = some d ∧ sourceNext H d = none

/-- End-to-end equivalence for the literal constructed track word and indexed
five-tile PCP instance. -/
theorem source_halts_iff_indexed_pcp {m k : ℕ} (H : HaltingMachine m k)
    (input : List (Fin (k+1))) :
    sourceHalts H input ↔
      ∃ ts, Pcp5Lean.Solution (10 * (program H).period)
        ((word H input ++ [Pcp5Lean.Letter.b]).length + 99) (word H input) ts := by
  let P := program H
  let h := halt H
  let c := seed H input
  have bounds := seed_and_halt_bounds H input
  have marker : c.pc = ⟨0, P.positive⟩ := Fin.ext bounds.1
  have seed_eq : c = ⟨⟨0, P.positive⟩, c.queue⟩ := by
    cases hc : c with
    | mk pc q =>
      have hm : pc = ⟨0, P.positive⟩ := by simpa [hc] using marker
      subst pc
      rfl
  have ps := padding_spec H input
  constructor
  · intro hs
    obtain ⟨t, d, run, fire⟩ := source_halt_fires H input hs
    obtain ⟨hpc, r, hqueue⟩ := fire
    have deq : d = ⟨h, true :: r⟩ := by
      cases d with
      | mk pc q =>
        change pc = h at hpc
        change q = true :: r at hqueue
        subst pc; subst q; rfl
    subst d
    have run' : SafeRun P h t ⟨⟨0, P.positive⟩, c.queue⟩ ⟨h, true :: r⟩ := by
      change SafeRun P h t c ⟨h, true :: r⟩ at run
      rw [seed_eq] at run
      exact run
    have rs := (Pcp5Lean.Simulation.RepairedCompilerCorrect.compiler_correct H input).2.2.1 t r run
    have safe := rs.1 []
    change ∀ j < r.length, ∀ d, CyclicRun P j ⟨advancePC P h, r ++ []⟩ d → ¬ Fires P h d at safe
    have safe' : ∀ j < r.length, ∀ d, CyclicRun P j ⟨advancePC P h, r⟩ d → ¬ Fires P h d := by
      intro j hj d rd
      apply safe j hj d
      simpa only [List.append_nil] using rd
    exact cyclic_halt_to_pcp P h c.queue bounds.2.2.1 t r run' safe' (padding H input) ps.1 ps.2
  · intro sol
    by_contra nh
    have all := (Section2GlobalHalting.source_all_prefixes_iff_no_halt H input).mpr nh
    have progress := (Pcp5Lean.Simulation.RepairedCompilerCorrect.compiler_correct H input).2.2.2 all
    obtain ⟨cfg, start, step, never⟩ := path_of_safe_prefixes P h c progress.1 progress.2
    have start' : cfg 0 = ⟨⟨0, P.positive⟩, c.queue⟩ := start.trans seed_eq
    exact cyclic_nonhalt_no_pcp P h c.queue cfg start' step never (padding H input) ps.1 ps.2 sol

/-- The explicit five indices for the five tiles; repeated indices are allowed
in a solution. -/
def tileOf : Fin 5 → Pcp5Lean.Tile :=
  ![.A, .Bplus, .Bminus, .Cminus, .F]

def tileIndex : Pcp5Lean.Tile → Fin 5
  | .A => 0
  | .Bplus => 1
  | .Bminus => 2
  | .Cminus => 3
  | .F => 4

theorem tileOf_index (t : Pcp5Lean.Tile) : tileOf (tileIndex t) = t := by
  cases t <;> rfl

theorem index_tileOf (i : Fin 5) : tileIndex (tileOf i) = i := by
  fin_cases i <;> rfl

/-- The concrete list of binary pairs in the PCP instance, in tile order. -/
def pairs {m k : ℕ} (H : HaltingMachine m k) (input : List (Fin (k+1))) :
    List (List Bool × List Bool) :=
  let β := 10 * (program H).period
  let U := word H input
  let L := (U ++ [Pcp5Lean.Letter.b]).length + 99
  List.ofFn (fun i => (Pcp5Lean.upper β L U (tileOf i), Pcp5Lean.lower β L U (tileOf i)))

theorem pairs_length {m k : ℕ} (H : HaltingMachine m k) (input : List (Fin (k+1))) :
    (pairs H input).length = 5 := by simp [pairs]

theorem pairs_get {m k : ℕ} (H : HaltingMachine m k) (input : List (Fin (k+1)))
    (i : Fin 5) :
    (pairs H input).get ⟨i.val, by rw [pairs_length]; exact i.isLt⟩ =
      (Pcp5Lean.upper (10 * (program H).period)
        ((word H input ++ [Pcp5Lean.Letter.b]).length + 99) (word H input) (tileOf i),
       Pcp5Lean.lower (10 * (program H).period)
        ((word H input ++ [Pcp5Lean.Letter.b]).length + 99) (word H input) (tileOf i)) := by
  fin_cases i <;> rfl

/-- A nonempty sequence of indices into the constructed five pairs, with
matching concatenated upper and lower binary words. -/
def HasSolution {m k : ℕ} (H : HaltingMachine m k) (input : List (Fin (k+1))) : Prop :=
  ∃ indices : List (Fin 5), indices ≠ [] ∧
    (indices.flatMap fun i => ((pairs H input).get ⟨i.val, by rw [pairs_length]; exact i.isLt⟩).1) =
    (indices.flatMap fun i => ((pairs H input).get ⟨i.val, by rw [pairs_length]; exact i.isLt⟩).2)

theorem indexed_solution_iff {m k : ℕ} (H : HaltingMachine m k) (input : List (Fin (k+1))) :
    HasSolution H input ↔
      ∃ ts, Pcp5Lean.Solution (10 * (program H).period)
        ((word H input ++ [Pcp5Lean.Letter.b]).length + 99) (word H input) ts := by
  constructor
  · rintro ⟨is, ne, eq⟩
    refine ⟨is.map tileOf, ?_, ?_⟩
    · simpa using ne
    · simp only [pairs_get] at eq
      simpa [Pcp5Lean.top, Pcp5Lean.bottom, List.flatMap_map] using eq
  · rintro ⟨ts, ne, eq⟩
    refine ⟨ts.map tileIndex, ?_, ?_⟩
    · simpa using ne
    · simp only [pairs_get]
      simpa [Pcp5Lean.top, Pcp5Lean.bottom, List.flatMap_map, tileOf_index] using eq

/-- The actual, explicitly listed binary PCP instance has exactly five pairs
and has a solution if and only if the source machine halts. -/
theorem source_halts_iff_pcp5 {m k : ℕ} (H : HaltingMachine m k)
    (input : List (Fin (k+1))) :
    (pairs H input).length = 5 ∧ (sourceHalts H input ↔ HasSolution H input) := by
  exact ⟨pairs_length H input, (source_halts_iff_indexed_pcp H input).trans
    (indexed_solution_iff H input).symm⟩

end Pcp5Lean.EndToEnd
