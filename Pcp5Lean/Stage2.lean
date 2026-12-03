import Pcp5Lean.Stage1Sweep

/-! Table 2.1 extends the Stage 1 fragment. Positive state numbers avoid the collision between zero-state and fixed-object
entries in the existing fragment. -/
namespace Pcp5Lean.Simulation.Stage2
open Pcp5Lean.Simulation Pcp5Lean.Simulation.Stage1

def lower2 (N k : ℕ) : List Bool :=
  if k = 23 then tape N 3 else if k = 24 then tape N 4 else
  if k = 25 then tape N 5 else if k = 26 then mu N else
  if k = 27 then tape N 1 else if k = 28 then tape N 2 else
  if k % 30 = 22 ∧ 1 ≤ k / 30 ∧ k / 30 ≤ N then
    List.replicate (p N - 20) false ++ state1 N (k / 30) false else
  if k % 30 = 27 ∧ 1 ≤ k / 30 ∧ k / 30 ≤ N then
    List.replicate (p N - 20) false ++ state1 N (k / 30) true else
  lower N k

def upper2 (N k : ℕ) : List Bool :=
  if k = 23 then tape N 3 else if k = 24 then tape N 4 else
  if k = 25 then tape N 5 else if k = 26 then mu N else
  if k = 27 then tape N 3 else if k = 28 then tape N 4 else upper N k

def program (N : ℕ) : CyclicProgram where
  period := p N
  positive := (Stage1.program N).positive
  appendant pc := if pc.val < z N then lower2 N pc.val else upper2 N (pc.val - z N)

def marker (N : ℕ) (phase : Bool) : Fin (program N).period := Stage1.marker N phase
def marker10 (N : ℕ) (phase : Bool) : Fin (program N).period := Stage1.marker10 N phase
def marker20 (N : ℕ) (phase : Bool) : Fin (program N).period :=
  shiftPC (program N) (marker N phase) 20
def halt (N : ℕ) : Fin (program N).period := Stage1.halt N

lemma selected (N off : ℕ) (phase : Bool) (hoff : off < z N) :
    (program N).appendant (shiftPC (program N) (marker N phase) off) =
      if phase then upper2 N off else lower2 N off := by
  have hv : (shiftPC (program N) (marker N phase) off).val =
      (if phase then z N else 0) + off := selected_pc N off phase hoff
  change (if (shiftPC (program N) (marker N phase) off).val < z N then
    lower2 N (shiftPC (program N) (marker N phase) off).val else
    upper2 N ((shiftPC (program N) (marker N phase) off).val - z N)) = _
  rw [hv]
  cases phase <;> simp [hoff]

theorem shared_fixed_agreement (N k : ℕ) (hk : k ≤ 16) :
    lower2 N k = lower N k ∧ upper2 N k = upper N k := by
  have hm22 : k % 30 ≠ 22 := by omega
  have hm27 : k % 30 ≠ 27 := by omega
  simp [lower2, upper2, hm22, hm27, show k ≠ 23 by omega,
    show k ≠ 24 by omega, show k ≠ 25 by omega, show k ≠ 26 by omega,
    show k ≠ 27 by omega, show k ≠ 28 by omega]

theorem table21_fixed_rows (N : ℕ) :
    lower2 N 23 = tape N 3 ∧ upper2 N 23 = tape N 3 ∧
    lower2 N 24 = tape N 4 ∧ upper2 N 24 = tape N 4 ∧
    lower2 N 25 = tape N 5 ∧ upper2 N 25 = tape N 5 ∧
    lower2 N 26 = mu N ∧ upper2 N 26 = mu N ∧
    lower2 N 27 = tape N 1 ∧ upper2 N 27 = tape N 3 ∧
    lower2 N 28 = tape N 2 ∧ upper2 N 28 = tape N 4 := by simp [lower2, upper2]

theorem table21_state_rows (N i : ℕ) (hi : 1 ≤ i ∧ i ≤ N) :
    lower2 N (30*i+22) = List.replicate (p N-20) false ++ state1 N i false ∧
    lower2 N (30*i+27) = List.replicate (p N-20) false ++ state1 N i true := by
  have hd22 : (30*i+22)/30 = i := by omega
  have hd27 : (30*i+27)/30 = i := by omega
  simp [lower2, Nat.add_mod, hd22, hd27, hi.1, hi.2, show i ≠ 0 by omega,
    show 30*i+22 ≠ 23 by omega, show 30*i+22 ≠ 24 by omega,
    show 30*i+22 ≠ 25 by omega, show 30*i+22 ≠ 26 by omega,
    show 30*i+22 ≠ 27 by omega, show 30*i+22 ≠ 28 by omega,
    show 30*i+27 ≠ 23 by omega, show 30*i+27 ≠ 24 by omega,
    show 30*i+27 ≠ 25 by omega, show 30*i+27 ≠ 26 by omega,
    show 30*i+27 ≠ 27 by omega, show 30*i+27 ≠ 28 by omega]


/-- All Stage 1 state rows for positive-numbered states are unchanged. -/
theorem shared_state_agreement (N i : ℕ) (hi : 1 ≤ i ∧ i ≤ N) :
    (∀ k ∈ [30*i+20, 30*i+25, 30*i+21, 30*i+26],
      lower2 N k = lower N k ∧ upper2 N k = upper N k) := by
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl <;>
    simp [lower2, upper2, Nat.add_mod, show i ≠ 0 by omega,
      show 30*i+20 ≠ 23 by omega, show 30*i+20 ≠ 24 by omega,
      show 30*i+20 ≠ 25 by omega, show 30*i+20 ≠ 26 by omega,
      show 30*i+20 ≠ 27 by omega, show 30*i+20 ≠ 28 by omega,
      show 30*i+25 ≠ 23 by omega, show 30*i+25 ≠ 24 by omega,
      show 30*i+25 ≠ 25 by omega, show 30*i+25 ≠ 26 by omega,
      show 30*i+25 ≠ 27 by omega, show 30*i+25 ≠ 28 by omega,
      show 30*i+21 ≠ 23 by omega, show 30*i+21 ≠ 24 by omega,
      show 30*i+21 ≠ 25 by omega, show 30*i+21 ≠ 26 by omega,
      show 30*i+21 ≠ 27 by omega, show 30*i+21 ≠ 28 by omega,
      show 30*i+26 ≠ 23 by omega, show 30*i+26 ≠ 24 by omega,
      show 30*i+26 ≠ 25 by omega, show 30*i+26 ≠ 26 by omega,
      show 30*i+26 ≠ 27 by omega, show 30*i+26 ≠ 28 by omega]


/-- Agreement at every appendant actually selected by a positive-state Stage 1 sweep. -/
theorem stage1_selected_agreement (N off : ℕ) (phase : Bool) (hoff : off < z N)
    (h : off ≤ 16 ∨ ∃ i, 1 ≤ i ∧ i ≤ N ∧
      off ∈ [30*i+20, 30*i+25, 30*i+21, 30*i+26]) :
    (program N).appendant (shiftPC (program N) (marker N phase) off) =
      (Stage1.program N).appendant (shiftPC (Stage1.program N) (Stage1.marker N phase) off) := by
  rw [selected N off phase hoff, selected_appendant N off phase hoff]
  have he : lower2 N off = lower N off ∧ upper2 N off = upper N off := by
    rcases h with h | ⟨i, hi, hn, hm⟩
    · exact shared_fixed_agreement N off h
    · exact shared_state_agreement N i ⟨hi, hn⟩ off hm
  cases phase <;> simp [he.1, he.2]

lemma marker20_val (N : ℕ) (phase : Bool) :
    (marker20 N phase).val = (if phase then z N else 0) + 20 := by
  exact selected_pc N 20 phase (by simp [z, nwZ])

lemma selected20 (N k : ℕ) (phase : Bool) (hk : k ≤ 8) :
    (program N).appendant (shiftPC (program N) (marker20 N phase) k) =
      if phase then upper2 N (20+k) else lower2 N (20+k) := by
  rw [marker20, shift_add, selected N (20+k) phase (by dsimp [z, nwZ]; omega)]

lemma marker20_full (N : ℕ) (phase : Bool) :
    shiftPC (program N) (marker20 N phase) (p N) = marker20 N phase := by
  apply Fin.ext
  simp only [shiftPC, marker20_val, program]
  rw [Nat.add_mod_right]
  apply Nat.mod_eq_of_lt
  dsimp [p, z, nwZ]
  split <;> omega

lemma marker20_half (N : ℕ) (phase : Bool) :
    shiftPC (program N) (marker20 N phase) (z N) = marker20 N (!phase) := by
  apply Fin.ext
  cases phase <;> simp only [shiftPC, marker20_val, program, Bool.false_eq_true,
    Bool.not_false, Bool.not_true, ↓reduceIte]
  · rw [show 0 + 20 + z N = z N + 20 by omega]
    apply Nat.mod_eq_of_lt
    dsimp [p, z, nwZ]; omega
  · have he : z N + 20 + z N = p N + 20 := by simp [p]; omega
    rw [he, Nat.add_mod_left]
    apply Nat.mod_eq_of_lt
    dsimp [p, z, nwZ]; omega

lemma object_no_halt (N off len : ℕ) (phase : Bool) (waiting : List Bool)
    (hoff : 1 ≤ off ∧ off ≤ 8) (hlen : off < len) :
    ∀ j < len, ∀ c, CyclicRun (program N) j
      ⟨marker20 N phase, spike off len ++ waiting⟩ c → ¬ Fires (program N) (halt N) c := by
  apply spike_no_halt _ _ _ _ _ hlen
  intro he
  have hv := congrArg Fin.val he
  have hs : (shiftPC (program N) (marker20 N phase) off).val =
      (if phase then z N else 0) + (20 + off) := by
    rw [marker20, shift_add]
    exact selected_pc N (20 + off) phase (by dsimp [z, nwZ]; omega)
  rw [hs] at hv
  change (if phase then z N else 0) + (20 + off) = nwH N at hv
  cases phase <;> simp [z, nwZ, nwH] at hv <;> omega

def objectIn (N k : ℕ) : List Bool := testObject N k false

def objectOut (N k : ℕ) (phase : Bool) : List Bool :=
  if k = 1 then tape N (if phase then 3 else 1) else
  if k = 2 then tape N (if phase then 4 else 2) else
  if k = 6 then mu N else tape N k

def next (k : ℕ) (phase : Bool) : Bool := if k = 1 ∨ k = 2 then !phase else phase

def size (N k : ℕ) : ℕ := if k = 1 ∨ k = 2 then z N else p N

theorem traverse_object (N k : ℕ) (phase : Bool) (waiting : List Bool)
    (hk : 1 ≤ k ∧ k ≤ 6) :
    SafeRun (program N) (halt N) (size N k)
      ⟨marker20 N phase, objectIn N k ++ waiting⟩
      ⟨marker20 N (next k phase), waiting ++ objectOut N k phase⟩ := by
  rcases hk with ⟨ha, hb⟩
  interval_cases k <;> cases phase <;>
    simp only [objectIn, testObject, Bool.not_false, Bool.true_and, decide_true,
      decide_false, Bool.true_or, Bool.false_or, ↓reduceIte, size, next, objectOut]
  all_goals
    apply safe_of_prefix
    · first
      | have h := traverse_spike (program N) (marker20 N false) 7 (z N) (by dsimp [p, z, nwZ]; omega) waiting
        rw [selected20 N 7 false (by omega), marker20_half] at h
        simpa [tapePrime, tape, word, lower2, upper2] using h
      | have h := traverse_spike (program N) (marker20 N true) 7 (z N) (by dsimp [p, z, nwZ]; omega) waiting
        rw [selected20 N 7 true (by omega), marker20_half] at h
        simpa [tapePrime, tape, word, lower2, upper2] using h
      | have h := traverse_spike (program N) (marker20 N false) 8 (z N) (by dsimp [p, z, nwZ]; omega) waiting
        rw [selected20 N 8 false (by omega), marker20_half] at h
        simpa [tapePrime, tape, word, lower2, upper2] using h
      | have h := traverse_spike (program N) (marker20 N true) 8 (z N) (by dsimp [p, z, nwZ]; omega) waiting
        rw [selected20 N 8 true (by omega), marker20_half] at h
        simpa [tapePrime, tape, word, lower2, upper2] using h
      | have h := traverse_spike (program N) (marker20 N false) 3 (p N) (by dsimp [p, z, nwZ]; omega) waiting
        rw [selected20 N 3 false (by omega), marker20_full] at h
        simpa [tapePrime, tape, word, lower2, upper2] using h
      | have h := traverse_spike (program N) (marker20 N true) 3 (p N) (by dsimp [p, z, nwZ]; omega) waiting
        rw [selected20 N 3 true (by omega), marker20_full] at h
        simpa [tapePrime, tape, word, lower2, upper2] using h
      | have h := traverse_spike (program N) (marker20 N false) 4 (p N) (by dsimp [p, z, nwZ]; omega) waiting
        rw [selected20 N 4 false (by omega), marker20_full] at h
        simpa [tapePrime, tape, word, lower2, upper2] using h
      | have h := traverse_spike (program N) (marker20 N true) 4 (p N) (by dsimp [p, z, nwZ]; omega) waiting
        rw [selected20 N 4 true (by omega), marker20_full] at h
        simpa [tapePrime, tape, word, lower2, upper2] using h
      | have h := traverse_spike (program N) (marker20 N false) 5 (p N) (by dsimp [p, z, nwZ]; omega) waiting
        rw [selected20 N 5 false (by omega), marker20_full] at h
        simpa [tapePrime, tape, word, lower2, upper2] using h
      | have h := traverse_spike (program N) (marker20 N true) 5 (p N) (by dsimp [p, z, nwZ]; omega) waiting
        rw [selected20 N 5 true (by omega), marker20_full] at h
        simpa [tapePrime, tape, word, lower2, upper2] using h
      | have h := traverse_spike (program N) (marker20 N false) 6 (p N) (by dsimp [p, z, nwZ]; omega) waiting
        rw [selected20 N 6 false (by omega), marker20_full] at h
        simpa [tapePrime, tape, word, lower2, upper2] using h
      | have h := traverse_spike (program N) (marker20 N true) 6 (p N) (by dsimp [p, z, nwZ]; omega) waiting
        rw [selected20 N 6 true (by omega), marker20_full] at h
        simpa [tapePrime, tape, word, lower2, upper2] using h
    · first
      | simpa [tapePrime, tape, word] using object_no_halt N 7 (z N) false waiting (by omega) (by dsimp [p, z, nwZ]; omega)
      | simpa [tapePrime, tape, word] using object_no_halt N 7 (z N) true waiting (by omega) (by dsimp [p, z, nwZ]; omega)
      | simpa [tapePrime, tape, word] using object_no_halt N 8 (z N) false waiting (by omega) (by dsimp [p, z, nwZ]; omega)
      | simpa [tapePrime, tape, word] using object_no_halt N 8 (z N) true waiting (by omega) (by dsimp [p, z, nwZ]; omega)
      | simpa [tapePrime, tape, word] using object_no_halt N 3 (p N) false waiting (by omega) (by dsimp [p, z, nwZ]; omega)
      | simpa [tapePrime, tape, word] using object_no_halt N 3 (p N) true waiting (by omega) (by dsimp [p, z, nwZ]; omega)
      | simpa [tapePrime, tape, word] using object_no_halt N 4 (p N) false waiting (by omega) (by dsimp [p, z, nwZ]; omega)
      | simpa [tapePrime, tape, word] using object_no_halt N 4 (p N) true waiting (by omega) (by dsimp [p, z, nwZ]; omega)
      | simpa [tapePrime, tape, word] using object_no_halt N 5 (p N) false waiting (by omega) (by dsimp [p, z, nwZ]; omega)
      | simpa [tapePrime, tape, word] using object_no_halt N 5 (p N) true waiting (by omega) (by dsimp [p, z, nwZ]; omega)
      | simpa [tapePrime, tape, word] using object_no_halt N 6 (p N) false waiting (by omega) (by dsimp [p, z, nwZ]; omega)
      | simpa [tapePrime, tape, word] using object_no_halt N 6 (p N) true waiting (by omega) (by dsimp [p, z, nwZ]; omega)

def inputs (N : ℕ) (ks : List ℕ) : List Bool := ks.flatMap (objectIn N)
def outputs (N : ℕ) : List ℕ → Bool → List Bool
  | [], _ => []
  | k :: ks, phase => objectOut N k phase ++ outputs N ks (next k phase)
def endPhase : List ℕ → Bool → Bool
  | [], phase => phase
  | k :: ks, phase => endPhase ks (next k phase)
def totalSize (N : ℕ) : List ℕ → ℕ
  | [] => 0
  | k :: ks => size N k + totalSize N ks

theorem traverse_objects (N : ℕ) (ks : List ℕ) (phase : Bool) (waiting : List Bool)
    (hk : ∀ k ∈ ks, 1 ≤ k ∧ k ≤ 6) :
    SafeRun (program N) (halt N) (totalSize N ks)
      ⟨marker20 N phase, inputs N ks ++ waiting⟩
      ⟨marker20 N (endPhase ks phase), waiting ++ outputs N ks phase⟩ := by
  induction ks generalizing phase waiting with
  | nil => simpa [inputs, outputs, totalSize, endPhase] using
      (SafeRun.zero ⟨marker20 N phase, waiting⟩ : SafeRun (program N) (halt N) 0 _ _)
  | cons k ks ih =>
    have hfirst := traverse_object N k phase (inputs N ks ++ waiting) (hk k (by simp))
    have htail := ih (next k phase) (waiting ++ objectOut N k phase) (by
      intro x hx; exact hk x (by simp [hx]))
    have htail' : SafeRun (program N) (halt N) (totalSize N ks)
        ⟨marker20 N (next k phase), (inputs N ks ++ waiting) ++ objectOut N k phase⟩
        ⟨marker20 N (endPhase ks (next k phase)),
          (waiting ++ objectOut N k phase) ++ outputs N ks (next k phase)⟩ := by
      simpa [List.append_assoc] using htail
    simpa [inputs, outputs, endPhase, totalSize, List.flatMap_cons, List.append_assoc] using
      safe_append _ _ hfirst htail'

lemma marker10_to20 (N : ℕ) :
    shiftPC (program N) (marker10 N false) (p N + 10) = marker20 N false := by
  change shiftPC (Stage1.program N) (Stage1.marker10 N false) (p N + 10) = _
  rw [← shift_add, Stage1.marker10_full]
  rfl

theorem traverse_state2 (N i : ℕ) (flag : Bool) (waiting : List Bool)
    (hi : 1 ≤ i ∧ i ≤ N) :
    SafeRun (program N) (halt N) (p N + 10)
      ⟨marker10 N false, state2 N i flag ++ waiting⟩
      ⟨marker20 N false, waiting ++ List.replicate (p N - 20) false ++ state1 N i flag⟩ := by
  let off := 30 * i + if flag then 17 else 12
  have hoff : 10 + off < z N := by dsimp [off, z, nwZ]; split <;> omega
  have hlen : off < p N + 10 := by dsimp [off, p, z, nwZ]; split <;> omega
  have he : (program N).appendant (shiftPC (program N) (marker10 N false) off) =
      List.replicate (p N - 20) false ++ state1 N i flag := by
    change (program N).appendant (shiftPC (program N)
      (shiftPC (program N) (marker N false) 10) off) = _
    rw [shift_add, selected N (10 + off) false hoff]
    have hr := table21_state_rows N i hi
    cases flag
    · simpa [off, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, show 10 + (12 + 30 * i) = 22 + 30 * i by omega] using hr.1
    · simpa [off, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, show 10 + (17 + 30 * i) = 27 + 30 * i by omega] using hr.2
  have hs : shiftPC (program N) (marker10 N false) off ≠ halt N := by
    intro h
    have hv := congrArg Fin.val h
    change (shiftPC (Stage1.program N) (Stage1.marker10 N false) off).val = nwH N at hv
    rw [Stage1.marker10, shift_add, selected_pc N (10+off) false hoff] at hv
    dsimp [off, nwH] at hv
    cases flag <;> simp at hv <;> omega
  apply safe_of_prefix
  · have ht := traverse_spike (program N) (marker10 N false) off (p N + 10) hlen waiting
    rw [he, marker10_to20] at ht
    simpa [state2, word, off, List.append_assoc] using ht
  · simpa [state2, word, off] using spike_no_halt (program N) (marker10 N false)
      (halt N) off (p N + 10) hlen waiting hs


lemma return_marker (N : ℕ) (phase : Bool) :
    shiftPC (program N) (marker20 N phase) (p N - 20) = marker N phase := by
  apply Fin.ext
  simp only [shiftPC, marker20_val, marker, Stage1.marker_val, program]
  have hp : 20 ≤ p N := by dsimp [p, z, nwZ]; omega
  have he : (if phase then z N else 0) + 20 + (p N - 20) =
      (if phase then z N else 0) + p N := by omega
  rw [he, Nat.add_mod_right]
  apply Nat.mod_eq_of_lt
  dsimp [p, z, nwZ]; split <;> omega

theorem consume_return_zeros (N : ℕ) (phase : Bool) (waiting : List Bool) :
    SafeRun (program N) (halt N) (p N - 20)
      ⟨marker20 N phase, List.replicate (p N - 20) false ++ waiting⟩
      ⟨marker N phase, waiting⟩ := by
  apply safe_of_prefix
  · simpa [return_marker] using cyclic_consume_zeros (program N) (marker20 N phase)
      (p N - 20) waiting
  · intro k hk c run
    apply no_firing_while_consuming (program N) (halt N) (marker20 N phase)
      (List.replicate (p N - 20) false) waiting ?_ run (by simpa using hk)
    intro j hj t ht
    simp only [List.drop_replicate] at ht
    cases h : p N - 20 - j with
    | zero => simp [h] at ht
    | succ n => simp [h, List.replicate_succ] at ht

lemma inputs_eq_testObjects (N : ℕ) (ks : List ℕ) :
    inputs N ks = testObjects N ks false := by
  rfl

/-- Complete ordinary Table 2.1 sweep, including the zero prefix and the
precise marker on return. The list consists of the same objects emitted by
Stage 1's lower-half test sweep, in queue order. -/
theorem table21_sweep (N i : ℕ) (flag : Bool) (ks : List ℕ)
    (hi : 1 ≤ i ∧ i ≤ N) (hk : ∀ k ∈ ks, 1 ≤ k ∧ k ≤ 6) :
    SafeRun (program N) (halt N) (p N + 10 + totalSize N ks + (p N - 20))
      ⟨marker10 N false, state2 N i flag ++ testObjects N ks false⟩
      ⟨marker N (endPhase ks false), state1 N i flag ++ outputs N ks false⟩ := by
  have hs := traverse_state2 N i flag (inputs N ks) hi
  have ho := traverse_objects N ks false
    (List.replicate (p N - 20) false ++ state1 N i flag) hk
  have ho' : SafeRun (program N) (halt N) (totalSize N ks)
      ⟨marker20 N false, inputs N ks ++
        (List.replicate (p N - 20) false ++ state1 N i flag)⟩
      ⟨marker20 N (endPhase ks false), List.replicate (p N - 20) false ++
        (state1 N i flag ++ outputs N ks false)⟩ := by
    simpa [List.append_assoc] using ho
  have hz := consume_return_zeros N (endPhase ks false)
    (state1 N i flag ++ outputs N ks false)
  have hs' : SafeRun (program N) (halt N) (p N + 10)
      ⟨marker10 N false, state2 N i flag ++ inputs N ks⟩
      ⟨marker20 N false, inputs N ks ++
        (List.replicate (p N - 20) false ++ state1 N i flag)⟩ := by
    simpa [List.append_assoc] using hs
  have h := safe_append _ _ (safe_append _ _ hs' ho') hz
  simpa [inputs_eq_testObjects, List.append_assoc] using h



/-- On an even counter, Stage 1's verified exit queue is exactly the input
of the Stage 2 sweep. -/
theorem stage1_exit_is_stage2_entry (N i n : ℕ) (ks : List ℕ) (he : n % 2 = 0) :
    (if n % 2 = 0 then state2 N i false else state3 N i false) ++
        testObjects N ks (if n % 2 = 0 then false else true) ++ counterOutput N n false =
      state2 N i false ++ testObjects N (ks ++ counterKeys n false) false := by
  simp [he, testObjects_append, test_counterKeys, List.append_assoc]

theorem outputs_append (N : ℕ) (xs ys : List ℕ) (phase : Bool) :
    outputs N (xs ++ ys) phase = outputs N xs phase ++ outputs N ys (endPhase xs phase) := by
  induction xs generalizing phase with
  | nil => rfl
  | cons k ks ih => simp [outputs, endPhase, ih, List.append_assoc]

theorem endPhase_append (xs ys : List ℕ) (phase : Bool) :
    endPhase (xs ++ ys) phase = endPhase ys (endPhase xs phase) := by
  induction xs generalizing phase with
  | nil => rfl
  | cons k ks ih => simp [endPhase, ih]

def restoredCounters (N : ℕ) : ℕ → Bool → List Bool
  | 0, _ => []
  | n + 1, phase => (if phase then mu N else tape N 5) ++ restoredCounters N n (!phase)

theorem restore_counterKeys (N n : ℕ) (sourcePhase phase : Bool) :
    outputs N (counterKeys n sourcePhase) phase = restoredCounters N n sourcePhase ∧
    endPhase (counterKeys n sourcePhase) phase = phase := by
  induction n generalizing sourcePhase with
  | zero => simp [counterKeys, outputs, endPhase, restoredCounters]
  | succ n ih =>
    cases sourcePhase <;> simp [counterKeys, outputs, endPhase, next, objectOut,
      restoredCounters, ih]

def unmarkedCount : List ℕ → ℕ
  | [] => 0
  | k :: ks => (if k = 1 ∨ k = 2 then 1 else 0) + unmarkedCount ks

theorem endPhase_parity (ks : List ℕ) (phase : Bool) :
    endPhase ks phase = if unmarkedCount ks % 2 = 0 then phase else !phase := by
  induction ks generalizing phase with
  | nil => simp [endPhase, unmarkedCount]
  | cons k ks ih =>
    by_cases h : k = 1 ∨ k = 2
    · simp only [endPhase, next, h, ↓reduceIte, unmarkedCount, ih]
      have hflip : ((1 + unmarkedCount ks) % 2 = 0) ↔ ¬ unmarkedCount ks % 2 = 0 := by omega
      by_cases hp : unmarkedCount ks % 2 = 0 <;> cases phase <;> simp [hp, hflip]
    · simp [endPhase, next, h, unmarkedCount, ih]


/-- In particular, even unmarked-tape parity returns to the actual index zero. -/
theorem table21_return_zero (N i : ℕ) (flag : Bool) (ks : List ℕ)
    (hi : 1 ≤ i ∧ i ≤ N) (hk : ∀ k ∈ ks, 1 ≤ k ∧ k ≤ 6)
    (heven : unmarkedCount ks % 2 = 0) :
    SafeRun (program N) (halt N) (p N + 10 + totalSize N ks + (p N - 20))
      ⟨marker10 N false, state2 N i flag ++ testObjects N ks false⟩
      ⟨marker N false, state1 N i flag ++ outputs N ks false⟩ := by
  simpa [endPhase_parity, heven] using table21_sweep N i flag ks hi hk

/-- Sweep specialized to the Stage 1 counter block, exposing exact restored
counter order and the final tape-dependent phase. -/
theorem table21_from_stage1_exit (N i n : ℕ) (ks : List ℕ)
    (hi : 1 ≤ i ∧ i ≤ N) (hk : ∀ k ∈ ks, 1 ≤ k ∧ k ≤ 6) :
    SafeRun (program N) (halt N)
      (p N + 10 + totalSize N (ks ++ counterKeys n false) + (p N - 20))
      ⟨marker10 N false, state2 N i false ++ testObjects N ks false ++ counterOutput N n false⟩
      ⟨marker N (endPhase ks false), state1 N i false ++ outputs N ks false ++
        restoredCounters N n false⟩ := by
  have hv : ∀ k ∈ ks ++ counterKeys n false, 1 ≤ k ∧ k ≤ 6 := by
    intro k h
    rcases List.mem_append.mp h with h | h
    · exact hk k h
    · exact counterKeys_valid n false k h
  have hr := table21_sweep N i false (ks ++ counterKeys n false) hi hv
  simpa [testObjects_append, test_counterKeys, outputs_append, endPhase_append,
    (restore_counterKeys N n false (endPhase ks false)).1,
    (restore_counterKeys N n false (endPhase ks false)).2, List.append_assoc] using hr

/-- Expanded entries: only unmarked tape letters toggle the half-marker;
marked letters remain marked and counter 6 is restored to mu. -/
theorem marking_rows (N : ℕ) (phase : Bool) :
    objectOut N 1 phase = tape N (if phase then 3 else 1) ∧
    objectOut N 2 phase = tape N (if phase then 4 else 2) ∧
    objectOut N 3 phase = tape N 3 ∧ objectOut N 4 phase = tape N 4 ∧
    objectOut N 5 phase = tape N 5 ∧ objectOut N 6 phase = mu N ∧
    next 1 phase = !phase ∧ next 2 phase = !phase ∧
    next 3 phase = phase ∧ next 4 phase = phase ∧
    next 5 phase = phase ∧ next 6 phase = phase := by simp [objectOut, next]

theorem sweep_no_firing (N i : ℕ) (flag : Bool) (ks : List ℕ)
    (hi : 1 ≤ i ∧ i ≤ N) (hk : ∀ k ∈ ks, 1 ≤ k ∧ k ≤ 6) :
    ∀ j < p N + 10 + totalSize N ks + (p N - 20), ∀ c,
      CyclicRun (program N) j
        ⟨marker10 N false, state2 N i flag ++ testObjects N ks false⟩ c →
      ¬ Fires (program N) (halt N) c :=
  safe_prefix_no_firing _ _ (table21_sweep N i flag ks hi hk)

#print axioms table21_return_zero
#print axioms table21_from_stage1_exit
#print axioms stage1_selected_agreement
#print axioms table21_sweep
#print axioms sweep_no_firing
#print axioms restore_counterKeys
#print axioms endPhase_parity
#print axioms marking_rows
#print axioms traverse_object
#print axioms table21_state_rows

end Pcp5Lean.Simulation.Stage2
