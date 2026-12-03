import Pcp5Lean.SplitPhysical

/-! Diagnostic repair of the two Table 3.2 marked-counter rows. -/
namespace Pcp5Lean.Simulation.DoublingRepair
open Pcp5Lean.Simulation Pcp5Lean.Simulation.Stage1 Pcp5Lean.Simulation.Stage2
open Pcp5Lean.Simulation.Stage3 Pcp5Lean.Simulation.Stage32

/-- Only the lower-half Table 3.2 keys 5 and 6 are changed. -/
def program (N : ℕ) (rules : Rules) : CyclicProgram where
  period := p N
  positive := (Stage32.program N rules).positive
  appendant pc := if pc.val = 45 ∨ pc.val = 46 then mu N ++ mu N
    else (Stage32.program N rules).appendant pc

def halt (N : ℕ) (rules : Rules) : Fin (program N rules).period := Stage32.halt N rules

theorem unchanged (N : ℕ) (rules : Rules) (pc : Fin (p N))
    (h45 : pc.val ≠ 45) (h46 : pc.val ≠ 46) :
    (program N rules).appendant pc = (Stage32.program N rules).appendant pc := by
  simp [program, h45, h46]

theorem selected_repair (N : ℕ) (rules : Rules) (k : ℕ) (hk : k = 5 ∨ k = 6) :
    (program N rules).appendant (shiftPC (program N rules) (marker40 N false) k) =
      mu N ++ mu N := by
  have hv : (shiftPC (program N rules) (marker40 N false) k).val = 40 + k := by
    change (shiftPC (Stage1.program N) (shiftPC (Stage1.program N)
      (Stage1.marker N false) 40) k).val = _
    rw [shift_add, selected_pc N _ false (by dsimp [z,nwZ]; omega)]
    simp
  change (if (shiftPC (program N rules) (marker40 N false) k).val = 45 ∨
      (shiftPC (program N rules) (marker40 N false) k).val = 46 then _ else _) = _
  rw [hv]
  rcases hk with rfl | rfl <;> simp

/-- A real FIFO traversal, safe up to and including the selected row: either
long counter is replaced by two live short counters. -/
theorem traverse_repaired (N : ℕ) (rules : Rules) (k : ℕ) (waiting : List Bool)
    (hk : k = 5 ∨ k = 6) :
    SafeRun (program N rules) (halt N rules) (p N)
      ⟨marker40 N false, tape N k ++ waiting⟩
      ⟨marker40 N false, waiting ++ (mu N ++ mu N)⟩ := by
  have off : k < p N := by rcases hk with rfl | rfl <;> dsimp [p,z,nwZ] <;> omega
  have hs : 40+k < z N := by rcases hk with rfl | rfl <;> dsimp [z,nwZ] <;> omega
  have no : 40+k ≠ nwH N := by rcases hk with rfl | rfl <;> dsimp [nwH] <;> omega
  have selected : shiftPC (program N rules) (marker40 N false) k ≠ halt N rules := by
    intro eq
    have hv := congrArg Fin.val eq
    have hp : (shiftPC (program N rules) (marker40 N false) k).val = 40+k := by
      change (shiftPC (Stage1.program N) (shiftPC (Stage1.program N)
        (Stage1.marker N false) 40) k).val = _
      rw [shift_add, selected_pc N _ false hs]
      simp
    rw [hp] at hv
    change 40+k = nwH N at hv
    exact no hv
  apply safe_of_prefix
  · have run := traverse_spike (program N rules) (marker40 N false) k (p N) off waiting
    rw [selected_repair N rules k hk,
      show shiftPC (program N rules) (marker40 N false) (p N) = marker40 N false from
        marker40_full N rules false] at run
    simpa [tape, word] using run
  · simpa [tape, word] using
      (spike_no_halt (program N rules) (marker40 N false) (halt N rules) k (p N) off waiting selected)

/-- Generic one-hot transfer: all zero steps are genuine, and the unique
selected appendant is checked rather than assuming whole-program equivalence. -/
theorem transport_spike (N off len : ℕ) (rules : Rules)
    (pc : Fin (p N)) (waiting : List Bool) (hoff : off < len)
    (agree : (program N rules).appendant (shiftPC (program N rules) pc off) =
      (Stage32.program N rules).appendant (shiftPC (Stage32.program N rules) pc off))
    (endpc : Fin (p N)) (endqueue : List Bool)
    (old : SafeRun (Stage32.program N rules) (Stage32.halt N rules) len
      ⟨pc, spike off len ++ waiting⟩ ⟨endpc, endqueue⟩) :
    SafeRun (program N rules) (halt N rules) len
      ⟨pc, spike off len ++ waiting⟩ ⟨endpc, endqueue⟩ := by
  have hn : shiftPC (program N rules) pc off ≠ halt N rules := by
    intro he
    have hr := cyclic_consume_zeros (Stage32.program N rules) pc off
      (true :: (List.replicate (len - off - 1) false ++ waiting))
    have hr' : CyclicRun (Stage32.program N rules) off ⟨pc, spike off len ++ waiting⟩
        ⟨shiftPC (Stage32.program N rules) pc off,
          true :: (List.replicate (len - off - 1) false ++ waiting)⟩ := by
      simpa [spike, List.append_assoc] using hr
    have hs := safe_prefix_no_firing _ _ old off hoff _ hr'
    apply hs
    exact ⟨he, _, rfl⟩
  have ht := traverse_spike (Stage32.program N rules) pc off len hoff waiting
  have eq := Stage2.run_unique (Stage32.program N rules) (safe_to_run _ _ old) ht
  cases eq
  apply safe_of_prefix
  · have htnew := traverse_spike (program N rules) pc off len hoff waiting
    rw [agree] at htnew
    exact htnew
  · exact spike_no_halt (program N rules) pc (halt N rules) off len hoff waiting hn

/-- The finite change does not touch the real Stage 2 halving rows. -/
theorem halving_untouched (N : ℕ) (rules : Rules) (phase : Bool) (k : ℕ)
    (hk : k = 5 ∨ k = 6) :
    (program N rules).appendant (shiftPC (program N rules) (Stage2.marker20 N phase) k) =
      (Stage32.program N rules).appendant
        (shiftPC (Stage32.program N rules) (Stage2.marker20 N phase) k) := by
  have hv : (shiftPC (program N rules) (Stage2.marker20 N phase) k).val =
      (if phase then z N else 0) + 20 + k := by
    change (shiftPC (Stage1.program N) (shiftPC (Stage1.program N)
      (Stage1.marker N phase) 20) k).val = _
    rw [shift_add, selected_pc N (20+k) phase (by dsimp [z,nwZ]; omega)]
    omega
  apply unchanged
  · rw [hv]; rcases hk with rfl | rfl <;> cases phase <;> simp [z, nwZ]
  · rw [hv]; rcases hk with rfl | rfl <;> cases phase <;> simp [z, nwZ]

/-- The repaired sweep converts the literal inert pair produced by the
counter-before-D traversal into four live counter words, by real steps. -/
theorem repaired_pair (N : ℕ) (rules : Rules) (waiting : List Bool) :
    SafeRun (program N rules) (halt N rules) (2 * p N)
      ⟨marker40 N false, tape N 5 ++ tape N 6 ++ waiting⟩
      ⟨marker40 N false, waiting ++ counters N 4⟩ := by
  have h1 := traverse_repaired N rules 5 (tape N 6 ++ waiting) (Or.inl rfl)
  have h2 := traverse_repaired N rules 6 (waiting ++ (mu N ++ mu N)) (Or.inr rfl)
  have run := safe_append _ _ h1 (by simpa [List.append_assoc] using h2)
  simpa [counters, List.append_assoc, two_mul] using run

/-- A check that the repaired marked rows are genuinely different from the
original rows, rather than an unproved reinterpretation of their outputs. -/
theorem changed_rows (N : ℕ) (rules : Rules) :
    (program N rules).appendant ⟨45, by change 45 < p N; dsimp [p,z,nwZ]; omega⟩ = mu N ++ mu N ∧
    (program N rules).appendant ⟨46, by change 46 < p N; dsimp [p,z,nwZ]; omega⟩ = mu N ++ mu N := by
  simp [program]

theorem selected40_unchanged (N : ℕ) (rules : Rules) (off : ℕ)
    (h : off ≠ 5 ∧ off ≠ 6) (range : 40 + off < z N) :
    (program N rules).appendant (shiftPC (program N rules) (marker40 N false) off) =
      (Stage32.program N rules).appendant
        (shiftPC (Stage32.program N rules) (marker40 N false) off) := by
  have hv : (shiftPC (program N rules) (marker40 N false) off).val = 40 + off := by
    change (shiftPC (Stage1.program N) (shiftPC (Stage1.program N)
      (Stage1.marker N false) 40) off).val = _
    rw [shift_add, selected_pc N _ false range]
    simp
  apply unchanged <;> rw [hv] <;> omega

theorem repaired_D (N : ℕ) (rules : Rules) (waiting : List Bool) :
    SafeRun (program N rules) (halt N rules) (p N + 40)
      ⟨Stage1.marker N false, doubleMarker N ++ waiting⟩
      ⟨marker40 N false, waiting ++ List.replicate (p N - 40) false⟩ := by
  have hv : (shiftPC (program N rules) (Stage1.marker N false) 39).val = 39 :=
    selected_pc N 39 false (by dsimp [z,nwZ]; omega)
  have agree : (program N rules).appendant (shiftPC (program N rules) (Stage1.marker N false) 39) =
      (Stage32.program N rules).appendant
        (shiftPC (Stage32.program N rules) (Stage1.marker N false) 39) := by
    apply unchanged <;> rw [hv] <;> omega
  have old := Stage32.traverse_D N rules waiting
  exact transport_spike N 39 (p N + 40) rules (Stage1.marker N false) waiting
    (by dsimp [p,z,nwZ]; omega) agree _ _ (by simpa [doubleMarker] using old)

theorem repaired_tape (N : ℕ) (rules : Rules) (b : Bool) (waiting : List Bool) :
    SafeRun (program N rules) (halt N rules) (p N)
      ⟨marker40 N false, symbol N b ++ waiting⟩
      ⟨marker40 N false, waiting ++ symbol N b⟩ := by
  cases b <;> simp only [symbol, Bool.false_eq_true, ↓reduceIte]
  · have old := Stage32.traverse_tape N rules false waiting
    exact transport_spike N 1 (p N) rules (marker40 N false) waiting
      (by dsimp [p,z,nwZ]; omega)
      (selected40_unchanged N rules 1 (by omega) (by dsimp [z,nwZ]; omega)) _ _
      (by simpa [symbol, tape, word] using old)
  · have old := Stage32.traverse_tape N rules true waiting
    exact transport_spike N 2 (p N) rules (marker40 N false) waiting
      (by dsimp [p,z,nwZ]; omega)
      (selected40_unchanged N rules 2 (by omega) (by dsimp [z,nwZ]; omega)) _ _
      (by simpa [symbol, tape, word] using old)

theorem repaired_state (N k : ℕ) (rules : Rules) (waiting : List Bool)
    (hk : 1 ≤ k ∧ k ≤ N) :
    SafeRun (program N rules) (halt N rules) (p N)
      ⟨marker40 N false, state1 N k false ++ waiting⟩
      ⟨marker40 N false, waiting ++ state1 N k false⟩ := by
  have old := Stage32.traverse_state N k rules waiting hk
  exact transport_spike N (30*k+20) (p N) rules (marker40 N false) waiting
    (by dsimp [p,z,nwZ]; omega)
    (selected40_unchanged N rules (30*k+20) (by omega) (by dsimp [z,nwZ]; omega)) _ _
    (by simpa [state1, word] using old)

theorem repaired_symbols (N : ℕ) (rules : Rules) (bs : List Bool) (waiting : List Bool) :
    SafeRun (program N rules) (halt N rules) (bs.length * p N)
      ⟨marker40 N false, symbols N bs ++ waiting⟩
      ⟨marker40 N false, waiting ++ symbols N bs⟩ := by
  induction bs generalizing waiting with
  | nil => simpa [symbols] using
      (SafeRun.zero (P := program N rules) (h := halt N rules) ⟨marker40 N false, waiting⟩)
  | cons b bs ih =>
    have h1 := repaired_tape N rules b (symbols N bs ++ waiting)
    have h2 := ih (waiting ++ symbol N b)
    have h := safe_append _ _ h1 (by simpa [List.append_assoc] using h2)
    simpa [symbols, List.flatMap_cons, List.append_assoc, Nat.succ_mul, Nat.add_comm] using h

theorem repaired_padding (N : ℕ) (rules : Rules) (waiting : List Bool) :
    SafeRun (program N rules) (halt N rules) (p N - 40)
      ⟨marker40 N false, List.replicate (p N - 40) false ++ waiting⟩
      ⟨Stage1.marker N false, waiting⟩ := by
  apply safe_of_prefix
  · have hp : shiftPC (program N rules) (marker40 N false) (p N - 40) = Stage1.marker N false :=
      marker40_padding N rules false
    simpa [hp] using cyclic_consume_zeros (program N rules)
      (marker40 N false) (p N - 40) waiting
  · intro k hk c run
    apply no_firing_while_consuming (program N rules) (halt N rules) (marker40 N false)
      (List.replicate (p N - 40) false) waiting ?_ run (by simpa using hk)
    intro j hj t ht
    simp only [List.drop_replicate] at ht
    cases h : p N - 40 - j with
    | zero => simp [h] at ht
    | succ n => simp [h, List.replicate_succ] at ht

/-- Complete genuine repaired Table 3.2 pass for the problematic marked pair. -/
theorem repaired_pair_sweep (N k : ℕ) (rules : Rules) (before after : List Bool)
    (hk : 1 ≤ k ∧ k ≤ N) :
    SafeRun (program N rules) (halt N rules)
      ((p N + 40) + before.length * p N + p N + after.length * p N +
        2 * p N + (p N - 40))
      ⟨Stage1.marker N false, doubleMarker N ++ symbols N before ++ state1 N k false ++
        symbols N after ++ tape N 5 ++ tape N 6⟩
      ⟨Stage1.marker N false, symbols N before ++ state1 N k false ++
        symbols N after ++ counters N 4⟩ := by
  let pad := List.replicate (p N - 40) false
  have d := repaired_D N rules (symbols N before ++ state1 N k false ++
    symbols N after ++ tape N 5 ++ tape N 6)
  have b := repaired_symbols N rules before (state1 N k false ++ symbols N after ++
    tape N 5 ++ tape N 6 ++ pad)
  have st := repaired_state N k rules (symbols N after ++ tape N 5 ++ tape N 6 ++
    pad ++ symbols N before) hk
  have a := repaired_symbols N rules after (tape N 5 ++ tape N 6 ++ pad ++
    symbols N before ++ state1 N k false)
  have c := repaired_pair N rules (pad ++ symbols N before ++ state1 N k false ++ symbols N after)
  have p := repaired_padding N rules (symbols N before ++ state1 N k false ++
    symbols N after ++ counters N 4)
  have db := safe_append _ _ d (by simpa [pad, List.append_assoc] using b)
  have dbs := safe_append _ _ db (by simpa [pad, List.append_assoc] using st)
  have dbsa := safe_append _ _ dbs (by simpa [pad, List.append_assoc] using a)
  have dbsac := safe_append _ _ dbsa (by simpa [pad, List.append_assoc] using c)
  simpa [pad, List.append_assoc] using safe_append _ _ dbsac (by simpa [pad, List.append_assoc] using p)

theorem repaired_preD_mu (N : ℕ) (rules : Rules) (phase : Bool) (waiting : List Bool) :
    SafeRun (program N rules) (halt N rules) (z N)
      ⟨Stage1.marker N phase, mu N ++ waiting⟩
      ⟨Stage1.marker N (!phase), waiting ++ tape N (if phase then 6 else 5)⟩ := by
  have hv : (shiftPC (program N rules) (Stage1.marker N phase) 0).val =
      (if phase then z N else 0) := by
    change (shiftPC (Stage1.program N) (Stage1.marker N phase) 0).val = _
    rw [selected_pc N 0 phase (by dsimp [z,nwZ]; omega)]
    simp
  have agree : (program N rules).appendant (shiftPC (program N rules) (Stage1.marker N phase) 0) =
      (Stage32.program N rules).appendant
        (shiftPC (Stage32.program N rules) (Stage1.marker N phase) 0) := by
    apply unchanged <;> rw [hv] <;> cases phase <;> simp [z,nwZ]
  have old := Stage32.extended_mixed_traverse N rules [true] phase waiting
  have old' : SafeRun (Stage32.program N rules) (Stage32.halt N rules) (z N)
      ⟨Stage1.marker N phase, mu N ++ waiting⟩
      ⟨Stage1.marker N (!phase), waiting ++ tape N (if phase then 6 else 5)⟩ := by
    cases phase <;> simpa [mixedTime, mixedWords, mixedPhase, mixedKeys, tapes] using old
  exact transport_spike N 0 (z N) rules (Stage1.marker N phase) waiting
    (by dsimp [z,nwZ]; omega) agree _ _ (by simpa [mu, word] using old')

/-- Complete repair of the two-counters-before-D execution, including their
actual initial traversal, D sweep, tape and state transport, and zero padding. -/
theorem repaired_two_counters_before_D (N k : ℕ) (rules : Rules)
    (before after : List Bool) (hk : 1 ≤ k ∧ k ≤ N) :
    ∃ time, SafeRun (program N rules) (halt N rules) time
      ⟨Stage1.marker N false, counters N 2 ++ doubleMarker N ++ symbols N before ++
        state1 N k false ++ symbols N after⟩
      ⟨Stage1.marker N false, symbols N before ++ state1 N k false ++
        symbols N after ++ counters N 4⟩ := by
  have first := repaired_preD_mu N rules false (mu N ++ doubleMarker N ++ symbols N before ++
    state1 N k false ++ symbols N after)
  have second := repaired_preD_mu N rules true (doubleMarker N ++ symbols N before ++
    state1 N k false ++ symbols N after ++ tape N 5)
  have firsts := safe_append _ _ first (by simpa [List.append_assoc] using second)
  have sweep := repaired_pair_sweep N k rules before after hk
  have all := safe_append _ _ firsts (by simpa [List.append_assoc] using sweep)
  exact ⟨_, by simpa [counters, List.append_assoc] using all⟩

end Pcp5Lean.Simulation.DoublingRepair
