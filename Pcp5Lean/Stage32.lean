import Pcp5Lean.Stage3Loop

/-! Table 3.2 extends the actual Table 3.1 program. State numbers are positive,
    as in the previous fragments; this is not the complete compiler. -/
namespace Pcp5Lean.Simulation.Stage32
open Pcp5Lean.Simulation Pcp5Lean.Simulation.Stage1 Pcp5Lean.Simulation.Stage3

def lower4 (N : ℕ) (rules : Rules) (k : ℕ) : List Bool :=
  if k = 39 then List.replicate (p N - 40) false else
  if k = 40 then mu N ++ mu N else
  if k = 41 then tape N 1 else
  if k = 42 then tape N 2 else
  if k = 45 ∨ k = 46 then tape N 5 ++ tape N 6 else
  if k % 30 = 0 ∧ 3 ≤ k / 30 ∧ k / 30 ≤ N + 2 then
    state1 N (k / 30 - 2) false else lower3 N rules k

def upper4 (N k : ℕ) : List Bool :=
  if k = 40 then mu N ++ mu N else upper3 N k

def program (N : ℕ) (rules : Rules) : CyclicProgram where
  period := p N
  positive := (Stage3.program N rules).positive
  appendant pc := if pc.val < z N then lower4 N rules pc.val else upper4 N (pc.val - z N)

def halt (N : ℕ) (rules : Rules) : Fin (program N rules).period := Stage3.halt N rules

theorem table32_fixed_rows (N : ℕ) (rules : Rules) :
    lower4 N rules 39 = List.replicate (p N - 40) false ∧
    lower4 N rules 40 = mu N ++ mu N ∧ upper4 N 40 = mu N ++ mu N ∧
    lower4 N rules 41 = tape N 1 ∧ lower4 N rules 42 = tape N 2 ∧
    lower4 N rules 45 = tape N 5 ++ tape N 6 ∧
    lower4 N rules 46 = tape N 5 ++ tape N 6 := by
  simp [lower4, upper4]

theorem table32_state_row (N k : ℕ) (rules : Rules) (hk : 1 ≤ k ∧ k ≤ N) :
    lower4 N rules (30*k+60) = state1 N k false := by
  have hd : (30*k+60)/30 = k+2 := by omega
  simp [lower4, Nat.add_mod, hd, show 30*k+60 ≠ 39 by omega,
    show 30*k+60 ≠ 40 by omega, show 30*k+60 ≠ 41 by omega,
    show 30*k+60 ≠ 42 by omega, show 30*k+60 ≠ 45 by omega,
    show 30*k+60 ≠ 46 by omega, show 3 ≤ k+2 by omega,
    show k+2 ≤ N+2 by omega]

/-- Outside the literal new indices the old table is unchanged. -/
theorem row_agreement (N k : ℕ) (rules : Rules)
    (h39 : k ≠ 39) (h40 : k ≠ 40) (h41 : k ≠ 41) (h42 : k ≠ 42)
    (h45 : k ≠ 45) (h46 : k ≠ 46) (hm : k % 30 ≠ 0) :
    lower4 N rules k = lower3 N rules k ∧ upper4 N k = upper3 N k := by
  simp [lower4, upper4, h39, h40, h41, h42, h45, h46, hm]

theorem old_fixed_agreement (N k : ℕ) (rules : Rules) (hk : k ≤ 28) :
    lower4 N rules k = lower3 N rules k ∧ upper4 N k = upper3 N k := by
  simp [lower4, upper4, show k ≠ 39 by omega, show k ≠ 40 by omega,
    show k ≠ 41 by omega, show k ≠ 42 by omega, show k ≠ 45 by omega,
    show k ≠ 46 by omega, show ¬ 3 ≤ k / 30 by omega]

theorem old_state_agreement (N i r : ℕ) (rules : Rules)
    (hr : r = 20 ∨ r = 21 ∨ r = 22 ∨ r = 24 ∨ r = 25 ∨ r = 26 ∨
      r = 27 ∨ r = 29) :
    lower4 N rules (30*i+r) = lower3 N rules (30*i+r) ∧
    upper4 N (30*i+r) = upper3 N (30*i+r) := by
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    apply row_agreement <;> simp [Nat.add_mod] <;> omega

theorem old_object_agreement (N i r : ℕ) (rules : Rules) (hi : 1 ≤ i)
    (hr : r = 31 ∨ r = 32 ∨ r = 33 ∨ r = 34 ∨ r = 35 ∨ r = 36 ∨
      r = 41 ∨ r = 42 ∨ r = 43 ∨ r = 44 ∨ r = 45 ∨ r = 46) :
    lower4 N rules (30*i+r) = lower3 N rules (30*i+r) ∧
    upper4 N (30*i+r) = upper3 N (30*i+r) := by
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    apply row_agreement <;> simp [Nat.add_mod] <;> omega

def marker40 (N : ℕ) (phase : Bool) : Fin (p N) :=
  shiftPC (Stage1.program N) (Stage1.marker N phase) 40

lemma marker40_val (N : ℕ) (phase : Bool) :
    (marker40 N phase).val = (if phase then z N else 0) + 40 := by
  exact selected_pc N 40 phase (by dsimp [z, nwZ]; omega)

lemma selected40 (N off : ℕ) (rules : Rules) (phase : Bool) (hoff : 40 + off < z N) :
    (program N rules).appendant (shiftPC (program N rules) (marker40 N phase) off) =
      if phase then upper4 N (40+off) else lower4 N rules (40+off) := by
  have hv : (shiftPC (program N rules) (marker40 N phase) off).val =
      (if phase then z N else 0) + (40+off) := by
    change (shiftPC (Stage1.program N) (shiftPC (Stage1.program N)
      (Stage1.marker N phase) 40) off).val = _
    rw [shift_add, selected_pc N _ phase hoff]
  change (if (shiftPC (program N rules) (marker40 N phase) off).val < z N then _ else _) = _
  rw [hv]
  cases phase <;> simp [hoff]

lemma marker40_full (N : ℕ) (rules : Rules) (phase : Bool) :
    shiftPC (program N rules) (marker40 N phase) (p N) = marker40 N phase := by
  apply Fin.ext
  simp only [shiftPC, marker40_val, program]
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt]
  dsimp [p, z, nwZ]; split <;> omega

lemma marker40_half (N : ℕ) (rules : Rules) (phase : Bool) :
    shiftPC (program N rules) (marker40 N phase) (z N) = marker40 N (!phase) := by
  apply Fin.ext
  cases phase <;> simp only [shiftPC, marker40_val, program, Bool.false_eq_true,
    Bool.not_false, Bool.not_true, ↓reduceIte]
  · rw [show 0 + 40 + z N = z N + 40 by omega]
    apply Nat.mod_eq_of_lt
    dsimp [p, z, nwZ]; omega
  · have he : z N + 40 + z N = p N + 40 := by simp [p]; omega
    rw [he, Nat.add_mod_left]
    apply Nat.mod_eq_of_lt
    dsimp [p, z, nwZ]; omega

/-- A Table 3.2 one-hot row is safe whenever its selected index is not halt. -/
theorem safe_spike (N off len : ℕ) (rules : Rules) (phase : Bool) (waiting : List Bool)
    (hoff : off < len) (hs : 40 + off < z N) (hno : 40 + off ≠ nwH N) :
    SafeRun (program N rules) (halt N rules) len
      ⟨marker40 N phase, spike off len ++ waiting⟩
      ⟨shiftPC (program N rules) (marker40 N phase) len,
        waiting ++ (program N rules).appendant (shiftPC (program N rules) (marker40 N phase) off)⟩ := by
  apply safe_of_prefix
  · exact traverse_spike (program N rules) (marker40 N phase) off len hoff waiting
  · apply spike_no_halt _ _ _ _ _ hoff
    intro he
    have hv := congrArg Fin.val he
    have hx : (shiftPC (program N rules) (marker40 N phase) off).val =
        (if phase then z N else 0) + (40+off) := by
      change (shiftPC (Stage1.program N) (shiftPC (Stage1.program N)
        (Stage1.marker N phase) 40) off).val = _
      rw [shift_add, selected_pc N _ phase hs]
    rw [hx] at hv
    change (if phase then z N else 0) + (40+off) = nwH N at hv
    cases phase
    · simp at hv; exact hno hv
    · simp [z, nwZ, nwH] at hv; omega

theorem traverse_tape (N : ℕ) (rules : Rules) (b : Bool) (waiting : List Bool) :
    SafeRun (program N rules) (halt N rules) (p N)
      ⟨marker40 N false, symbol N b ++ waiting⟩
      ⟨marker40 N false, waiting ++ symbol N b⟩ := by
  cases b <;> simp only [symbol, Bool.false_eq_true, ↓reduceIte]
  all_goals
    first
    | have h := safe_spike N 1 (p N) rules false waiting (by dsimp [p,z,nwZ]; omega)
        (by dsimp [z,nwZ]; omega) (by dsimp [nwH]; omega)
      rw [marker40_full, selected40 N 1 rules false (by dsimp [z,nwZ]; omega)] at h
      simpa [tape, word, lower4] using h
    | have h := safe_spike N 2 (p N) rules false waiting (by dsimp [p,z,nwZ]; omega)
        (by dsimp [z,nwZ]; omega) (by dsimp [nwH]; omega)
      rw [marker40_full, selected40 N 2 rules false (by dsimp [z,nwZ]; omega)] at h
      simpa [tape, word, lower4] using h

theorem traverse_state (N k : ℕ) (rules : Rules) (waiting : List Bool)
    (hk : 1 ≤ k ∧ k ≤ N) :
    SafeRun (program N rules) (halt N rules) (p N)
      ⟨marker40 N false, state1 N k false ++ waiting⟩
      ⟨marker40 N false, waiting ++ state1 N k false⟩ := by
  have h := safe_spike N (30*k+20) (p N) rules false waiting
    (by dsimp [p,z,nwZ]; omega) (by dsimp [z,nwZ]; omega)
    (by dsimp [nwH]; omega)
  rw [marker40_full, selected40 N (30*k+20) rules false (by dsimp [z,nwZ]; omega)] at h
  have he : 40 + (30*k+20) = 30*k+60 := by omega
  simp only [Bool.false_eq_true, ↓reduceIte, he, table32_state_row N k rules hk] at h
  simpa [state1, word] using h

theorem traverse_mu (N : ℕ) (rules : Rules) (phase : Bool) (waiting : List Bool) :
    SafeRun (program N rules) (halt N rules) (z N)
      ⟨marker40 N phase, mu N ++ waiting⟩
      ⟨marker40 N (!phase), waiting ++ (mu N ++ mu N)⟩ := by
  have h := safe_spike N 0 (z N) rules phase waiting
    (by dsimp [z,nwZ]; omega) (by dsimp [z,nwZ]; omega)
    (by dsimp [nwH]; omega)
  rw [marker40_half, selected40 N 0 rules phase (by dsimp [z,nwZ]; omega)] at h
  cases phase <;> simpa [mu, word, lower4, upper4] using h

theorem traverse_counter_pair (N : ℕ) (rules : Rules) (waiting : List Bool) :
    SafeRun (program N rules) (halt N rules) (p N)
      ⟨marker40 N false, mu N ++ mu N ++ waiting⟩
      ⟨marker40 N false, waiting ++ (mu N ++ mu N ++ mu N ++ mu N)⟩ := by
  have h1 := traverse_mu N rules false (mu N ++ waiting)
  have h2 := traverse_mu N rules true (waiting ++ (mu N ++ mu N))
  simpa [p, two_mul, List.append_assoc] using safe_append _ _ h1 (by simpa [List.append_assoc] using h2)

theorem traverse_marked (N k : ℕ) (rules : Rules) (waiting : List Bool)
    (hk : k = 5 ∨ k = 6) :
    SafeRun (program N rules) (halt N rules) (p N)
      ⟨marker40 N false, tape N k ++ waiting⟩
      ⟨marker40 N false, waiting ++ (tape N 5 ++ tape N 6)⟩ := by
  rcases hk with rfl | rfl
  all_goals
    first
    | have h := safe_spike N 5 (p N) rules false waiting (by dsimp [p,z,nwZ]; omega)
        (by dsimp [z,nwZ]; omega) (by dsimp [nwH]; omega)
      rw [marker40_full, selected40 N 5 rules false (by dsimp [z,nwZ]; omega)] at h
      simpa [tape, word, lower4] using h
    | have h := safe_spike N 6 (p N) rules false waiting (by dsimp [p,z,nwZ]; omega)
        (by dsimp [z,nwZ]; omega) (by dsimp [nwH]; omega)
      rw [marker40_full, selected40 N 6 rules false (by dsimp [z,nwZ]; omega)] at h
      simpa [tape, word, lower4] using h

def symbols (N : ℕ) (bs : List Bool) : List Bool := bs.flatMap (symbol N)
def counters (N n : ℕ) : List Bool := (List.replicate n (mu N)).flatten

theorem traverse_symbols (N : ℕ) (rules : Rules) (bs : List Bool) (waiting : List Bool) :
    SafeRun (program N rules) (halt N rules) (bs.length * p N)
      ⟨marker40 N false, symbols N bs ++ waiting⟩
      ⟨marker40 N false, waiting ++ symbols N bs⟩ := by
  induction bs generalizing waiting with
  | nil => simpa [symbols] using
      (SafeRun.zero ⟨marker40 N false, waiting⟩ : SafeRun (program N rules) (halt N rules) 0 _ _)
  | cons b bs ih =>
    have h1 := traverse_tape N rules b (symbols N bs ++ waiting)
    have h2 := ih (waiting ++ symbol N b)
    have h := safe_append _ _ h1 (by simpa [List.append_assoc] using h2)
    simpa [symbols, List.flatMap_cons, List.append_assoc, Nat.succ_mul, Nat.add_comm] using h

def counterPhase (n : ℕ) (phase : Bool) : Bool := if n % 2 = 0 then phase else !phase

lemma counterPhase_succ (n : ℕ) (phase : Bool) :
    counterPhase n (!phase) = counterPhase (n+1) phase := by
  by_cases h : n % 2 = 0
  · have h2 : (n+1) % 2 ≠ 0 := by omega
    simp [counterPhase, h, h2]
  · have h2 : (n+1) % 2 = 0 := by omega
    simp [counterPhase, h, h2]

theorem traverse_counters (N n : ℕ) (rules : Rules) (phase : Bool) (waiting : List Bool) :
    SafeRun (program N rules) (halt N rules) (n * z N)
      ⟨marker40 N phase, counters N n ++ waiting⟩
      ⟨marker40 N (counterPhase n phase), waiting ++ counters N (2*n)⟩ := by
  induction n generalizing phase waiting with
  | zero => simpa [counters, counterPhase] using
      (SafeRun.zero ⟨marker40 N phase, waiting⟩ : SafeRun (program N rules) (halt N rules) 0 _ _)
  | succ n ih =>
    have h1 := traverse_mu N rules phase (counters N n ++ waiting)
    have h2 := ih (!phase) (waiting ++ (mu N ++ mu N))
    have h := safe_append _ _ h1 (by simpa [List.append_assoc] using h2)
    have hc : counters N (2*(n+1)) = (mu N ++ mu N) ++ counters N (2*n) := by
      simp [counters, show 2*(n+1) = 2+2*n by omega, List.replicate_add,
        List.append_assoc]
    rw [hc]
    simpa only [counters, List.replicate_succ, List.flatten_cons, List.append_assoc,
      Nat.succ_mul, Nat.add_comm, counterPhase_succ] using h

lemma marker40_padding (N : ℕ) (rules : Rules) (phase : Bool) :
    shiftPC (program N rules) (marker40 N phase) (p N - 40) = Stage1.marker N phase := by
  apply Fin.ext
  change ((marker40 N phase).val + (p N - 40)) % p N = (Stage1.marker N phase).val
  rw [marker40_val, marker_val]
  have hp : 40 ≤ p N := by dsimp [p,z,nwZ]; omega
  cases phase
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    rw [Nat.add_sub_of_le hp, Nat.mod_self]
  · simp only [↓reduceIte]
    have he : z N + 40 + (p N - 40) = p N + z N := by omega
    rw [he, Nat.add_mod_left, Nat.mod_eq_of_lt]
    dsimp [p,z,nwZ]; omega

theorem consume_padding (N : ℕ) (rules : Rules) (phase : Bool) (waiting : List Bool) :
    SafeRun (program N rules) (halt N rules) (p N - 40)
      ⟨marker40 N phase, List.replicate (p N - 40) false ++ waiting⟩
      ⟨Stage1.marker N phase, waiting⟩ := by
  apply safe_of_prefix
  · simpa [marker40_padding] using cyclic_consume_zeros (program N rules)
      (marker40 N phase) (p N - 40) waiting
  · intro k hk c run
    apply no_firing_while_consuming (program N rules) (halt N rules) (marker40 N phase)
      (List.replicate (p N - 40) false) waiting ?_ run (by simpa using hk)
    intro j hj t ht
    simp only [List.drop_replicate] at ht
    cases h : p N - 40 - j with
    | zero => simp [h] at ht
    | succ n => simp [h, List.replicate_succ] at ht

theorem traverse_D (N : ℕ) (rules : Rules) (waiting : List Bool) :
    SafeRun (program N rules) (halt N rules) (p N + 40)
      ⟨Stage1.marker N false, doubleMarker N ++ waiting⟩
      ⟨marker40 N false, waiting ++ List.replicate (p N - 40) false⟩ := by
  have hv : (shiftPC (program N rules) (Stage1.marker N false) 39).val = 39 := by
    exact selected_pc N 39 false (by dsimp [z,nwZ]; omega)
  have ha : (program N rules).appendant (shiftPC (program N rules) (Stage1.marker N false) 39) =
      List.replicate (p N - 40) false := by
    change (if (shiftPC (program N rules) (Stage1.marker N false) 39).val < z N then
      lower4 N rules (shiftPC (program N rules) (Stage1.marker N false) 39).val else
      upper4 N ((shiftPC (program N rules) (Stage1.marker N false) 39).val - z N)) = _
    rw [hv]
    simp [lower4, show 39 < z N by dsimp [z,nwZ]; omega]
  have he : shiftPC (program N rules) (Stage1.marker N false) (p N + 40) = marker40 N false := by
    change shiftPC (Stage1.program N) (Stage1.marker N false) (p N + 40) = _
    rw [← shift_add, marker_full]
    rfl
  have hn : shiftPC (program N rules) (Stage1.marker N false) 39 ≠ halt N rules := by
    intro h
    have hv' := congrArg Fin.val h
    rw [hv] at hv'
    change 39 = nwH N at hv'
    dsimp [nwH] at hv'; omega
  apply safe_of_prefix
  · have h := traverse_spike (program N rules) (Stage1.marker N false) 39 (p N + 40)
      (by dsimp [p,z,nwZ]; omega) waiting
    simpa [doubleMarker, he, ha] using h
  · simpa [doubleMarker] using spike_no_halt (program N rules) (Stage1.marker N false)
      (halt N rules) 39 (p N + 40) (by dsimp [p,z,nwZ]; omega) waiting hn

/-- Complete D-headed Table 3.2 sweep. Tape on either side of the state is
unchanged; each of the n short counter words becomes two, in place. The
marker is zero for even n and z for odd n. -/
theorem table32_sweep (N k n : ℕ) (rules : Rules) (before after : List Bool)
    (hk : 1 ≤ k ∧ k ≤ N) :
    SafeRun (program N rules) (halt N rules)
      ((p N + 40) + before.length * p N + p N + after.length * p N +
        n * z N + (p N - 40))
      ⟨Stage1.marker N false, doubleMarker N ++ symbols N before ++ state1 N k false ++
        symbols N after ++ counters N n⟩
      ⟨Stage1.marker N (counterPhase n false), symbols N before ++ state1 N k false ++
        symbols N after ++ counters N (2*n)⟩ := by
  let pad := List.replicate (p N - 40) false
  have hD := traverse_D N rules (symbols N before ++ state1 N k false ++ symbols N after ++ counters N n)
  have hB := traverse_symbols N rules before (state1 N k false ++ symbols N after ++ counters N n ++ pad)
  have hS := traverse_state N k rules (symbols N after ++ counters N n ++ pad ++ symbols N before) hk
  have hA := traverse_symbols N rules after (counters N n ++ pad ++ symbols N before ++ state1 N k false)
  have hC := traverse_counters N n rules false (pad ++ symbols N before ++ state1 N k false ++ symbols N after)
  have hP := consume_padding N rules (counterPhase n false)
    (symbols N before ++ state1 N k false ++ symbols N after ++ counters N (2*n))
  have hDB := safe_append _ _ hD (by simpa [pad, List.append_assoc] using hB)
  have hDBS := safe_append _ _ hDB (by simpa [pad, List.append_assoc] using hS)
  have hDBSA := safe_append _ _ hDBS (by simpa [pad, List.append_assoc] using hA)
  have hDBSAC := safe_append _ _ hDBSA (by simpa [pad, List.append_assoc] using hC)
  simpa [pad, List.append_assoc] using safe_append _ _ hDBSAC (by simpa [pad, List.append_assoc] using hP)

theorem table32_no_firing (N k n : ℕ) (rules : Rules) (before after : List Bool)
    (hk : 1 ≤ k ∧ k ≤ N) :
    ∀ j < (p N + 40) + before.length * p N + p N + after.length * p N +
        n * z N + (p N - 40), ∀ c,
      CyclicRun (program N rules) j
        ⟨Stage1.marker N false, doubleMarker N ++ symbols N before ++ state1 N k false ++
          symbols N after ++ counters N n⟩ c → ¬ Fires (program N rules) (halt N rules) c :=
  safe_prefix_no_firing _ _ (table32_sweep N k n rules before after hk)

/-- Full-period counter blocks, admitting either two live short counters or
one of the two full-sized counter codes. -/
inductive CounterBlock where
  | livePair | marked | prime
  deriving DecidableEq

def blockIn (N : ℕ) : CounterBlock → List Bool
  | .livePair => mu N ++ mu N
  | .marked => tape N 5
  | .prime => tape N 6

def blockOut (N : ℕ) : CounterBlock → List Bool
  | .livePair => mu N ++ mu N ++ mu N ++ mu N
  | .marked | .prime => tape N 5 ++ tape N 6

def blockInput (N : ℕ) (bs : List CounterBlock) : List Bool := bs.flatMap (blockIn N)
def blockOutput (N : ℕ) (bs : List CounterBlock) : List Bool := bs.flatMap (blockOut N)

def blockCount : CounterBlock → ℕ
  | .livePair => 2
  | .marked | .prime => 1

theorem traverse_blocks (N : ℕ) (rules : Rules) (bs : List CounterBlock) (waiting : List Bool) :
    SafeRun (program N rules) (halt N rules) (bs.length * p N)
      ⟨marker40 N false, blockInput N bs ++ waiting⟩
      ⟨marker40 N false, waiting ++ blockOutput N bs⟩ := by
  induction bs generalizing waiting with
  | nil => simpa [blockInput, blockOutput] using
      (SafeRun.zero (P := program N rules) (h := halt N rules) ⟨marker40 N false, waiting⟩)
  | cons b bs ih =>
    have h1 : SafeRun (program N rules) (halt N rules) (p N)
        ⟨marker40 N false, blockIn N b ++ (blockInput N bs ++ waiting)⟩
        ⟨marker40 N false, (blockInput N bs ++ waiting) ++ blockOut N b⟩ := by
      cases b with
      | livePair => simpa [blockIn, blockOut, List.append_assoc] using
          traverse_counter_pair N rules (blockInput N bs ++ waiting)
      | marked => simpa [blockIn, blockOut] using
          traverse_marked N 5 rules (blockInput N bs ++ waiting) (Or.inl rfl)
      | prime => simpa [blockIn, blockOut] using
          traverse_marked N 6 rules (blockInput N bs ++ waiting) (Or.inr rfl)
    have h2 := ih (waiting ++ blockOut N b)
    have h := safe_append _ _ h1 (by simpa [List.append_assoc] using h2)
    simpa [blockInput, blockOutput, List.flatMap_cons, List.append_assoc,
      Nat.succ_mul, Nat.add_comm] using h

/-- Each live pair contains two counters and produces four; each full-sized
counter produces two full-sized counter objects. -/
theorem block_object_counts (b : CounterBlock) :
    (match b with | .livePair => 4 | .marked | .prime => 2) = 2 * blockCount b := by
  cases b <;> rfl

theorem table32_block_sweep (N k : ℕ) (rules : Rules) (before after : List Bool)
    (bs : List CounterBlock) (hk : 1 ≤ k ∧ k ≤ N) :
    SafeRun (program N rules) (halt N rules)
      ((p N + 40) + before.length * p N + p N + after.length * p N +
        bs.length * p N + (p N - 40))
      ⟨Stage1.marker N false, doubleMarker N ++ symbols N before ++ state1 N k false ++
        symbols N after ++ blockInput N bs⟩
      ⟨Stage1.marker N false, symbols N before ++ state1 N k false ++
        symbols N after ++ blockOutput N bs⟩ := by
  let pad := List.replicate (p N - 40) false
  have hD := traverse_D N rules (symbols N before ++ state1 N k false ++ symbols N after ++ blockInput N bs)
  have hB := traverse_symbols N rules before (state1 N k false ++ symbols N after ++ blockInput N bs ++ pad)
  have hS := traverse_state N k rules (symbols N after ++ blockInput N bs ++ pad ++ symbols N before) hk
  have hA := traverse_symbols N rules after (blockInput N bs ++ pad ++ symbols N before ++ state1 N k false)
  have hC := traverse_blocks N rules bs (pad ++ symbols N before ++ state1 N k false ++ symbols N after)
  have hP := consume_padding N rules false
    (symbols N before ++ state1 N k false ++ symbols N after ++ blockOutput N bs)
  have hDB := safe_append _ _ hD (by simpa [pad, List.append_assoc] using hB)
  have hDBS := safe_append _ _ hDB (by simpa [pad, List.append_assoc] using hS)
  have hDBSA := safe_append _ _ hDBS (by simpa [pad, List.append_assoc] using hA)
  have hDBSAC := safe_append _ _ hDBSA (by simpa [pad, List.append_assoc] using hC)
  simpa [pad, List.append_assoc] using safe_append _ _ hDBSAC (by simpa [pad, List.append_assoc] using hP)

theorem table32_block_no_firing (N k : ℕ) (rules : Rules) (before after : List Bool)
    (bs : List CounterBlock) (hk : 1 ≤ k ∧ k ≤ N) :
    ∀ j < (p N + 40) + before.length * p N + p N + after.length * p N +
        bs.length * p N + (p N - 40), ∀ c,
      CyclicRun (program N rules) j
        ⟨Stage1.marker N false, doubleMarker N ++ symbols N before ++ state1 N k false ++
          symbols N after ++ blockInput N bs⟩ c → ¬ Fires (program N rules) (halt N rules) c :=
  safe_prefix_no_firing _ _ (table32_block_sweep N k rules before after bs hk)

def totalBlockCount (bs : List CounterBlock) : ℕ := (bs.map blockCount).sum
def totalOutputCount (bs : List CounterBlock) : ℕ :=
  (bs.map fun b => match b with | .livePair => 4 | .marked | .prime => 2).sum

theorem total_block_doubling (bs : List CounterBlock) :
    totalOutputCount bs = 2 * totalBlockCount bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [totalOutputCount, totalBlockCount, List.map_cons, List.sum_cons] at *
    rw [block_object_counts, ih, Nat.mul_add]

theorem final_marker_no_firing (N : ℕ) (rules : Rules) (phase : Bool) (queue : List Bool) :
    ¬ Fires (program N rules) (halt N rules) ⟨Stage1.marker N phase, queue⟩ := by
  intro h
  rcases h with ⟨he, _, _⟩
  have hv := congrArg Fin.val he
  change (if phase then z N else 0) = nwH N at hv
  cases phase <;> simp [z, nwZ, nwH] at hv <;> omega

/-- The formerly unassigned state-zero μ′ index is the Table 3.2 fixed row. -/
theorem state_zero_collision (N : ℕ) (rules : Rules) :
    30*0+46 = 46 ∧ lower3 N rules 46 = [] ∧
      lower4 N rules (30*0+46) = tape N 5 ++ tape N 6 := by
  have hn : 46 ≠ nwH N := by dsimp [nwH]; omega
  simp [lower4, lower3, Stage2.lower2, Stage1.lower, hn]

/-- Transport an already checked Table 3.1 one-hot traversal when its
selected row is unchanged in the combined program. -/
theorem transport_spike (N off len : ℕ) (rules : Rules)
    (pc : Fin (program N rules).period) (waiting : List Bool) (hoff : off < len)
    (agree : (program N rules).appendant (shiftPC (program N rules) pc off) =
      (Stage3.program N rules).appendant (shiftPC (Stage3.program N rules) pc off))
    (endpc : Fin (program N rules).period) (endqueue : List Bool)
    (old : SafeRun (Stage3.program N rules) (Stage3.halt N rules) len
      ⟨pc, spike off len ++ waiting⟩ ⟨endpc, endqueue⟩) :
    SafeRun (program N rules) (halt N rules) len
      ⟨pc, spike off len ++ waiting⟩ ⟨endpc, endqueue⟩ := by
  have hn : shiftPC (program N rules) pc off ≠ halt N rules := by
    intro he
    have hr := cyclic_consume_zeros (Stage3.program N rules) pc off
      (true :: (List.replicate (len - off - 1) false ++ waiting))
    have hr' : CyclicRun (Stage3.program N rules) off ⟨pc, spike off len ++ waiting⟩
        ⟨shiftPC (Stage3.program N rules) pc off,
          true :: (List.replicate (len - off - 1) false ++ waiting)⟩ := by
      simpa [spike, List.append_assoc] using hr
    have hs := safe_prefix_no_firing _ _ old off hoff _ hr'
    apply hs
    exact ⟨he, _, rfl⟩
  have ht := traverse_spike (Stage3.program N rules) pc off len hoff waiting
  have eq := Stage2.run_unique (Stage3.program N rules) (safe_to_run _ _ old) ht
  cases eq
  apply safe_of_prefix
  · have htnew := traverse_spike (program N rules) pc off len hoff waiting
    rw [agree] at htnew
    exact htnew
  · exact spike_no_halt (program N rules) pc (halt N rules) off len hoff waiting hn

theorem transport_state31 (N i : ℕ) (rules : Rules) (flag : Bool) (waiting : List Bool)
    (hi : 1 ≤ i ∧ i ≤ N) :
    SafeRun (program N rules) (halt N rules) (stateLen N i flag)
      ⟨Stage1.marker10 N true, state3 N i flag ++ waiting⟩
      ⟨objectPC N rules i flag, waiting ++ List.replicate (padding N i flag) false⟩ := by
  have hoff : stateOff i flag < stateLen N i flag := by
    dsimp [stateOff, stateLen, z, nwZ]; split <;> omega
  have hv : (shiftPC (program N rules) (Stage1.marker10 N true) (stateOff i flag)).val =
      z N + (10 + stateOff i flag) := by
    change (shiftPC (Stage1.program N) (Stage1.marker10 N true) (stateOff i flag)).val = _
    rw [Stage1.marker10, shift_add, selected_pc N _ true (by dsimp [stateOff,z,nwZ]; split <;> omega)]
    simp
  have ha : (program N rules).appendant (shiftPC (program N rules) (Stage1.marker10 N true) (stateOff i flag)) =
      (Stage3.program N rules).appendant (shiftPC (Stage3.program N rules) (Stage1.marker10 N true) (stateOff i flag)) := by
    change (if (shiftPC (program N rules) (Stage1.marker10 N true) (stateOff i flag)).val < z N then _ else _) =
      (if (shiftPC (program N rules) (Stage1.marker10 N true) (stateOff i flag)).val < z N then _ else _)
    have hvold : (shiftPC (Stage3.program N rules) (Stage1.marker10 N true) (stateOff i flag)).val =
      z N + (10 + stateOff i flag) := hv
    rw [hv, hvold]
    simp only [show ¬ z N + (10 + stateOff i flag) < z N by omega, ↓reduceIte, Nat.add_sub_cancel_left]
    cases flag <;> simp [stateOff, upper4, show 10 + (30*i+14) ≠ 40 by omega,
      show 10 + (30*i+19) ≠ 40 by omega]
  have old := Stage3.traverse_state N i rules flag waiting hi
  cases flag <;> simpa [state3, stateOff, stateLen, word] using
    transport_spike N (stateOff i _) (stateLen N i _) rules (Stage1.marker10 N true)
      waiting hoff ha (objectPC N rules i _) (waiting ++ List.replicate (padding N i _) false)
      (by simpa [state3, stateOff, stateLen, word] using old)

theorem transport_object31 (N i k : ℕ) (rules : Rules) (flag : Bool) (waiting : List Bool)
    (hi : 1 ≤ i ∧ i ≤ N) (hk : 1 ≤ k ∧ k ≤ 6) :
    SafeRun (program N rules) (halt N rules) (p N)
      ⟨objectPC N rules i flag, tape N k ++ waiting⟩
      ⟨objectPC N rules i flag, waiting ++ objectOutput N rules i flag k⟩ := by
  have hoff : k < p N := by dsimp [p,z,nwZ]; omega
  have hb : base i flag + k < z N := by dsimp [base,z,nwZ]; split <;> omega
  have hv : (shiftPC (program N rules) (objectPC N rules i flag) k).val = base i flag+k := by
    change (shiftPC (Stage1.program N) (shiftPC (Stage1.program N) (Stage1.marker N false)
      (base i flag)) k).val = _
    rw [shift_add, selected_pc N _ false hb]; simp
  have ha : (program N rules).appendant (shiftPC (program N rules) (objectPC N rules i flag) k) =
      (Stage3.program N rules).appendant (shiftPC (Stage3.program N rules) (objectPC N rules i flag) k) := by
    change (if (shiftPC (program N rules) (objectPC N rules i flag) k).val < z N then _ else _) =
      (if (shiftPC (program N rules) (objectPC N rules i flag) k).val < z N then _ else _)
    have hvold : (shiftPC (Stage3.program N rules) (objectPC N rules i flag) k).val = base i flag+k := hv
    rw [hv, hvold, if_pos hb, if_pos hb]
    have he : lower4 N rules (base i flag+k) = lower3 N rules (base i flag+k) := by
      have h := old_object_agreement N i (if flag then 40+k else 30+k) rules hi.1 (by
        rcases hk with ⟨a,b⟩; interval_cases k <;> cases flag <;> simp)
      cases flag <;> simpa [base, Nat.add_assoc] using h.1
    exact he
  have old := Stage3.traverse_object N i k rules flag waiting hi hk
  simpa [tape, word] using transport_spike N k (p N) rules (objectPC N rules i flag)
    waiting hoff ha (objectPC N rules i flag) (waiting ++ objectOutput N rules i flag k)
    (by simpa [tape, word] using old)

theorem transport_objects31 (N i : ℕ) (rules : Rules) (flag : Bool) (ks : List ℕ)
    (waiting : List Bool) (hi : 1 ≤ i ∧ i ≤ N) (hk : ∀ k ∈ ks, 1 ≤ k ∧ k ≤ 6) :
    SafeRun (program N rules) (halt N rules) (ks.length * p N)
      ⟨objectPC N rules i flag, tapes N ks ++ waiting⟩
      ⟨objectPC N rules i flag, waiting ++ objectOutputs N rules i flag ks⟩ := by
  induction ks generalizing waiting with
  | nil => simpa [tapes, objectOutputs] using
      (SafeRun.zero (P := program N rules) (h := halt N rules)
        ⟨objectPC N rules i flag, waiting⟩)
  | cons k ks ih =>
    have h1 := transport_object31 N i k rules flag (tapes N ks ++ waiting) hi (hk k (by simp))
    have h2 := ih (waiting ++ objectOutput N rules i flag k) (by
      intro x hx; exact hk x (by simp [hx]))
    have hall := safe_append _ _ h1 (by simpa [List.append_assoc] using h2)
    simpa [tapes, objectOutputs, List.flatMap_cons, List.append_assoc, Nat.succ_mul, Nat.add_comm] using hall

theorem consume_padding31 (N i : ℕ) (rules : Rules) (flag : Bool) (waiting : List Bool) (hi : i ≤ N) :
    SafeRun (program N rules) (halt N rules) (padding N i flag)
      ⟨objectPC N rules i flag, List.replicate (padding N i flag) false ++ waiting⟩
      ⟨Stage1.marker N false, waiting⟩ := by
  apply safe_of_prefix
  · have he : shiftPC (program N rules) (objectPC N rules i flag) (padding N i flag) =
        Stage1.marker N false := Stage3.padding_end N i rules flag hi
    simpa [he] using cyclic_consume_zeros (program N rules)
      (objectPC N rules i flag) (padding N i flag) waiting
  · intro k hk c run
    apply no_firing_while_consuming (program N rules) (halt N rules) (objectPC N rules i flag)
      (List.replicate (padding N i flag) false) waiting ?_ run (by simpa using hk)
    intro j hj t ht
    simp only [List.drop_replicate] at ht
    cases h : padding N i flag - j with
    | zero => simp [h] at ht
    | succ n => simp [h, List.replicate_succ] at ht

theorem table31_sweep_extended (N i : ℕ) (rules : Rules) (flag : Bool) (ks : List ℕ)
    (hi : 1 ≤ i ∧ i ≤ N) (hk : ∀ k ∈ ks, 1 ≤ k ∧ k ≤ 6) :
    SafeRun (program N rules) (halt N rules)
      (stateLen N i flag + ks.length * p N + padding N i flag)
      ⟨Stage1.marker10 N true, state3 N i flag ++ testObjects N ks true⟩
      ⟨Stage1.marker N false, objectOutputs N rules i flag ks⟩ := by
  have h1 := transport_state31 N i rules flag (tapes N ks) hi
  have h2 := transport_objects31 N i rules flag ks (List.replicate (padding N i flag) false) hi hk
  have h3 := consume_padding31 N i rules flag (objectOutputs N rules i flag ks) hi.2
  have hall := safe_append _ _ (safe_append _ _ h1 (by simpa [List.append_assoc] using h2)) h3
  simpa [testObjects, testObject, tapes] using hall

/-- Connect the checked Table 3.1 doubling case to the complete 3.2 sweep.
The explicit output-shape hypothesis identifies the counter block rather than
assuming that an arbitrary mixed Stage 3 entry preserves counters. -/
theorem table31_then_table32 (N i k n : ℕ) (rules : Rules) (read a b : Bool)
    (rest : List ℕ) (before after : List Bool)
    (hi : 1 ≤ i ∧ i ≤ N) (hk : 1 ≤ k ∧ k ≤ N)
    (hr : ∀ x ∈ rest, 3 ≤ x ∧ x ≤ 6)
    (hw : (rules i read).write = .two a b) (ht : (rules i read).target = k)
    (shape : symbol N a ++ symbol N b ++ state1 N k false ++ objectOutputs N rules i false rest =
      symbols N before ++ state1 N k false ++ symbols N after ++ counters N n) :
    SafeRun (program N rules) (halt N rules)
      ((stateLen N i false + ((if read then 2 else 1) :: rest).length * p N + padding N i false) +
       ((p N + 40) + before.length * p N + p N + after.length * p N + n * z N + (p N - 40)))
      ⟨Stage1.marker10 N true, state3 N i false ++ testObjects N ((if read then 2 else 1) :: rest) true⟩
      ⟨Stage1.marker N (counterPhase n false), symbols N before ++ state1 N k false ++
        symbols N after ++ counters N (2*n)⟩ := by
  have valid : ∀ x ∈ (if read then 2 else 1) :: rest, 1 ≤ x ∧ x ≤ 6 := by
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · cases read <;> simp
    · have h := hr x hx; omega
  have h31 := table31_sweep_extended N i rules false ((if read then 2 else 1) :: rest) hi valid
  have he : objectOutputs N rules i false ((if read then 2 else 1) :: rest) =
      doubleMarker N ++ symbols N before ++ state1 N k false ++ symbols N after ++ counters N n := by
    rw [show (if read then 2 else 1) :: rest = [] ++ (if read then 2 else 1) :: rest by simp,
      outputs_unique_selected, two_write_action N i rules false read a b hw, ht]
    simpa [objectOutputs, List.append_assoc] using congrArg (List.append (doubleMarker N)) shape
  rw [he] at h31
  exact safe_append _ _ h31 (table32_sweep N k n rules before after hk)

#print axioms final_marker_no_firing
#print axioms total_block_doubling
#print axioms table32_block_no_firing
#print axioms state_zero_collision
#print axioms table32_block_sweep
#print axioms table32_fixed_rows
#print axioms table32_state_row
#print axioms old_object_agreement
#print axioms table31_sweep_extended
#print axioms table31_then_table32
#print axioms table32_sweep
#print axioms table32_no_firing
end Pcp5Lean.Simulation.Stage32
